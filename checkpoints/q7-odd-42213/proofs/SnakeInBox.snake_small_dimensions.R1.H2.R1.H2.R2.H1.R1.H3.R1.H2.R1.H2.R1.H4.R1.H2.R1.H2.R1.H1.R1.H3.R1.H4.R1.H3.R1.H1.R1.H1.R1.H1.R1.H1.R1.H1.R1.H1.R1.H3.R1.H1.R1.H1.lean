import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85772107743256) (lf 57349) (lf 57349)) (lf 101716168335525) (lf 53331750395977) (lf 2023603)) (node (node (lf 92919001325701) (lf 123159664394326) (lf 92919001325701) (lf 92919001325701)) (lf 97318457409680) (lf 16846135515) (lf 141304358953199)) (node (lf 99516071190675) (lf 21475344432) (lf 123710025195735) (lf 3195179)) (node (lf 103914654638235) (lf 1477224663142154248) (lf 8781695141208057757862) (lf 3342691))) (node (node (node (lf 13221568645) (lf 109961632350236) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 941365585509941392) (lf 3080313)) (node (node (lf 918828891648401540) (lf 138553901154406) (lf 918828891648401540) (lf 918828891648401540)) (lf 103916265447603) (lf 53332555702301) (lf 141304291852512)) (node (lf 7822122132367603810436) (lf 11953940565911115702276) (lf 193520556818512) (lf 3473729)) (node (lf 123705863938193) (lf 1695949) (lf 1941613) (lf 3285391))) (node (node (node (lf 10134560903) (lf 138549740404776) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 1531274456545771588) (lf 8523833403)) (node (lf 1543675923) (lf 101716906541208) (lf 139103053766813) (lf 3547567)) (node (lf 1253401) (lf 56630151028807) (lf 194620404039779) (lf 3539273)) (node (lf 10773348923201055662084) (lf 14027432077) (lf 8523735143) (lf 3473785))) (node (node (node (lf 22541666230281) (lf 2080894) (lf 22541666230281) (lf 22541666230281)) (lf 1450033) (lf 1540282755446358086) (lf 141304224653533)) (node (lf 29139004465171) (lf 139100905971869) (lf 53332690034775) (lf 3522845)) (node (lf 828750302635278472) (lf 127007083520135) (lf 1044961022799544484) (lf 3424599)) (node (lf 1324083581899038726) (lf 7449731087) (lf 7315529777) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 109961363914776) (lf 1204357) (lf 1204357)) (lf 101716705222821) (lf 6510223433) (lf 1859795)) (node (node (lf 110511187435657) (lf 138552827412566) (lf 110511187435657) (lf 110511187435657)) (lf 1378133375302656018) (lf 9224371956933029675162) (lf 9445881521099734106334)) (node (lf 117110136283283) (lf 21475344432) (lf 140202833862863) (lf 3309875)) (node (lf 103914654638221) (lf 110514274869385) (lf 136904835916005) (lf 3457381))) (node (node (node (lf 13221666949) (lf 125354795368476) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 6107603027) (lf 136905775456441)) (node (node (lf 113809185431687) (lf 139654889193596) (lf 113809185431687) (lf 113809185431687)) (lf 103916265447573) (lf 68725718556701) (lf 3195139)) (node (lf 47830433718291) (lf 125908377215173) (lf 141302345490593) (lf 3178821)) (node (lf 123156108116112) (lf 1679437) (lf 8389501005) (lf 3441009))) (node (node (node (lf 11208351879) (lf 123157382692916) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 1531274456545656852) (lf 17114816731)) (node (lf 10403094675) (lf 4228341787) (lf 139103322218701) (lf 3522833)) (node (lf 153933305790484) (lf 56630687948871) (lf 55531981545509) (lf 3260747)) (node (lf 125906229469349) (lf 15906611405) (lf 8523735087) (lf 3219847))) (node (node (node (lf 79790579942186610048679940) (lf 125357748158536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 401455) (lf 135804653068439) (lf 1153060609606910172)) (node (lf 29139004497941) (lf 1135011022429913244) (lf 69825498701911) (lf 3309861)) (node (lf 6107144219) (lf 127008023044231) (lf 61029808136231) (lf 3178845)) (node (lf 127004935774343) (lf 16040730831) (lf 202317522141232) (lf 85771570872336)))) (node (node (node (node (lf 1409359877) (lf 125354526933016) (lf 1409359877) (lf 1409359877)) (lf 8560118009301034123428) (lf 123709085573321) (lf 17114800375)) (node (node (lf 1155085) (lf 136354475212896) (lf 1155085) (lf 1155085)) (lf 102266662445202) (lf 53332555816989) (lf 9445881518900173848766)) (node (lf 99516071190661) (lf 55530505183301) (lf 1144037465621479630) (lf 3473717)) (node (lf 8117414155484147122316) (lf 1044949476249747652) (lf 136904835915945) (lf 3408231))) (node (node (node (lf 1543577607) (lf 139648446742556) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 14430150867) (lf 140754200477880)) (node (lf 114910844690577) (lf 846777897163571348) (lf 105181121531399715726917660) (lf 3260675)) (node (lf 5838659603) (lf 117111747289221) (lf 1153045214564942032) (lf 3227975)) (node (lf 29139809902597) (lf 5436448781) (lf 13429788191944442740780) (lf 3539313))) (node (node (node (lf 13356032135) (lf 1638472) (lf 13356032135) (lf 13356032135)) (lf 11879702671) (lf 121510330671253) (lf 68727732019293)) (node (lf 12013723795) (lf 12550824091) (lf 121510330736797) (lf 3408153)) (node (lf 101715094462613) (lf 12027664488512367419398) (lf 1603336999258325028) (lf 3375445)) (node (lf 125906229436549) (lf 1695823) (lf 140203773255855) (lf 3441021))) (node (node (node (lf 92918464454791) (lf 139651399532616) (lf 92918464454791) (lf 92918464454791)) (lf 401453) (lf 1108003719927611542) (lf 1153060608667254972)) (node (lf 46732801155093) (lf 516155) (lf 8523620447) (lf 3326247)) (node (lf 102265051635858) (lf 1646665) (lf 1612349146650951718) (lf 3318163)) (node (lf 126455515504774) (lf 14966972559) (lf 1007667) (lf 116557896908816)))) (node (node (node (node (lf 4630683653) (lf 139648178307096) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034107016) (lf 114912724066449) (lf 17114783959)) (node (node (lf 86321394720901) (lf 136354743648356) (lf 86321394720901) (lf 86321394720901)) (lf 169328347856916) (lf 53332555767885) (lf 141304358969569)) (node (lf 117108525670533) (lf 55531042086981) (lf 1585320401457348688) (lf 3350935)) (node (lf 1288081174635429910) (lf 1044949476249747592) (lf 128108474212521) (lf 3539303))) (node (node (node (lf 2617434119) (lf 123156577386536) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 14430134419) (lf 8523849851)) (node (lf 7674638256168252850316) (lf 101716973658265) (lf 139103322218715) (lf 3416479)) (node (lf 83573018345606) (lf 1026932878649892996) (lf 1153045214564843680) (lf 3408201)) (node (lf 55528894341157) (lf 7315628109) (lf 139104127393965) (lf 3375481))) (node (node (node (lf 40133852209159) (lf 1867876) (lf 40133852209159) (lf 40133852209159)) (lf 16040452263) (lf 990909030104334484) (lf 1711436586065690716)) (node (lf 1220629) (lf 139100906021045) (lf 8265136760400524181660) (lf 3522841)) (node (lf 6789122479188201341064) (lf 127007486189767) (lf 128108474179749) (lf 3490133)) (node (lf 1026919682631049348) (lf 6375989319) (lf 139654017433774) (lf 3359103))) (node (node (node (lf 110512261111943) (lf 126458065109076) (lf 110512261111943) (lf 110512261111943)) (lf 401425) (lf 6376104027) (lf 1720444884831944766)) (node (lf 46732801122309) (lf 1040447) (lf 69825364418639) (lf 3457321)) (node (lf 51129237069845) (lf 1477224663142154308) (lf 127008828350631) (lf 3473761)) (node (lf 1333091880732508196) (lf 53331750412361) (lf 1666398938913718322) (lf 126453501706256))))) (node (node (node (node (node (lf 155655) (lf 92369177608216) (lf 155655) (lf 155655)) (lf 128104447402149) (lf 5436448841) (lf 2056419)) (node (node (lf 110511187370117) (lf 125358687682646) (lf 110511187370117) (lf 110511187370117)) (lf 1466419) (lf 14832853147) (lf 141304358887647)) (node (lf 117108257235091) (lf 21475344432) (lf 140202833862875) (lf 3244331)) (node (lf 88521223348365) (lf 1477224663142137864) (lf 9076843046387410583718) (lf 3375461))) (node (node (node (lf 11074117765) (lf 116558702215196) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 1008921229322190992) (lf 3080313)) (node (node (lf 918828892453707908) (lf 139653412798566) (lf 918828892453707908) (lf 918828892453707908)) (lf 101716973740197) (lf 68725987057693) (lf 141304157634784)) (node (lf 7822230220957683957892) (lf 117111747322053) (lf 193520556802128) (lf 3506497)) (node (lf 123705863905425) (lf 1794253) (lf 8389501029) (lf 3309935))) (node (node (node (lf 11208302727) (lf 139649252048936) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 1531274456545771540) (lf 17114833147)) (node (lf 1812127763) (lf 136351858458792) (lf 123709890928845) (lf 3383707)) (node (lf 13745439023113) (lf 56630687899719) (lf 15504023779) (lf 3162443)) (node (lf 99517413531813) (lf 14832738501) (lf 7449927759) (lf 3506553))) (node (node (node (lf 40133852274697) (lf 116561655005256) (lf 40133852274697) (lf 40133852274697)) (lf 3288719401) (lf 1540282755446358038) (lf 141304224653501)) (node (lf 46731190509587) (lf 139100905906333) (lf 69825498701915) (lf 3359007)) (node (lf 828750302635262088) (lf 127008023109831) (lf 1062975421309026468) (lf 3473751)) (node (lf 1324114368627269638) (lf 100949364644900102929432590) (lf 202317522370640) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 116558433779736) (lf 1204359) (lf 1204359)) (lf 101716168319113) (lf 53331750363153) (lf 1859763)) (node (node (lf 110512261177481) (lf 139652339056726) (lf 110512261177481) (lf 110512261177481)) (lf 12550840499) (lf 1810525) (lf 9445881521099734106302)) (node (lf 86321931657349) (lf 2621488) (lf 140202699612375) (lf 3375413)) (node (lf 121506840682637) (lf 128107132035271) (lf 128108608659657) (lf 3506533))) (node (node (node (lf 13221798021) (lf 126454307012636) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 5704933395) (lf 141303956185273)) (node (lf 113261375774854) (lf 101716973625493) (lf 68725718491165) (lf 3219847)) (node (lf 1677910023) (lf 117111478853765) (lf 123709890896033) (lf 3227973)) (node (lf 1351717) (lf 5436448837) (lf 8389500973) (lf 3457393))) (node (node (node (lf 13355835527) (lf 125356405981236) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 121510330785989) (lf 17114816699)) (node (lf 12013707411) (lf 11585104751532957909018) (lf 123709890863261) (lf 3178773)) (node (lf 1261021641035644936) (lf 47834057990151) (lf 59930162274341) (lf 3293515)) (node (lf 125905424130181) (lf 14832738445) (lf 13503584176538181550126) (lf 3375485))) (node (node (node (lf 79791760533807327459983364) (lf 126457259802696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288703017) (lf 1108007568553951430) (lf 1153060609606910140)) (node (lf 46731190542357) (lf 1135011022429847708) (lf 6510338135) (lf 3211559)) (node (lf 10404369013426366930962) (lf 963883583378350214) (lf 1612349146651181126) (lf 3195229)) (node (lf 127005338427527) (lf 14966972615) (lf 202317387923504) (lf 92368640737296)))) (node (node (node (node (lf 2483101701) (lf 126454038577176) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 114912858284177) (lf 16712130791)) (node (node (lf 15944059559941) (lf 138553498501216) (lf 15944059559941) (lf 15944059559941)) (lf 1482805) (lf 68725718605909) (lf 9408965512754617893054)) (node (lf 117108257235077) (lf 55531042054213) (lf 1144036915530088654) (lf 3506485)) (node (lf 8117414157133615890572) (lf 936859236700815496) (lf 128108608430249) (lf 3424615))) (node (node (node (lf 2617319431) (lf 1376296) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 14698586323) (lf 136905708339384)) (node (lf 6493974569610265067656) (lf 828761849185206420) (lf 105181121517887267174711324) (lf 3293443)) (node (lf 5838659591) (lf 125907840311429) (lf 1013431976714698912) (lf 3293511)) (node (lf 55528894308389) (lf 6241755205) (lf 139104127590605) (lf 3359091))) (node (node (node (lf 7305658333200028598407) (lf 1736788) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040468655) (lf 120960574963908) (lf 1711436586065690716)) (node (lf 14161207443) (lf 16845856923) (lf 139103053717661) (lf 3424537)) (node (lf 101715631349911) (lf 12027736546106405347334) (lf 1603340847750348836) (lf 3391829)) (node (lf 810742502202318980) (lf 5436465223) (lf 139654017630414) (lf 3473789))) (node (node (node (lf 110510650499207) (lf 117661971955796) (lf 110510650499207) (lf 110510650499207)) (lf 3288670225) (lf 1108007568553853078) (lf 2089087)) (node (lf 29139004465157) (lf 8523341883) (lf 69825364451415) (lf 3375401)) (node (lf 119859250954395) (lf 44535120453701) (lf 128108608643271) (lf 3375457)) (node (lf 1384489) (lf 16040714383) (lf 811091) (lf 117657408552976)))) (node (node (node (node (lf 4630814725) (lf 92369446043676) (lf 4630814725) (lf 4630814725)) (lf 483375) (lf 123709085556881) (lf 16577781975)) (node (node (lf 95118293082253) (lf 138553766936676) (lf 95118293082253) (lf 95118293082253)) (lf 1387137825643986964) (lf 68725987057749) (lf 141304224751841)) (node (lf 117110136348821) (lf 55531042021381) (lf 1585320401457348688) (lf 3375425)) (node (lf 1288081174635429902) (lf 1044949476249731208) (lf 136904835670185) (lf 3309933))) (node (node (node (lf 4764917767) (lf 125355600674856) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 14698569875) (lf 8389615707)) (node (lf 7674638256168252850312) (lf 136901614280873) (lf 123709890977949) (lf 3449251)) (node (lf 117657945956498) (lf 1026937276964839556) (lf 1153045214430625952) (lf 3424585)) (node (lf 55528357404677) (lf 14027432133) (lf 130307430383788) (lf 3408249))) (node (node (node (lf 40134925950983) (lf 1884262) (lf 40134925950983) (lf 40134925950983)) (lf 12819226767) (lf 120960574849172) (lf 208915598770268)) (node (lf 15944596496403) (lf 139100906021021) (lf 9298167940976811278492) (lf 3326235)) (node (lf 720660063086346376) (lf 113812943986823) (lf 130307497435301) (lf 3539285)) (node (lf 1368103) (lf 7449731143) (lf 7449976913) (lf 3383707))) (node (node (node (lf 84122371432581) (lf 136353669906516) (lf 84122371432581) (lf 84122371432581)) (lf 97318524493969) (lf 6241869851) (lf 1720444884026638398)) (node (lf 83417800140907063963435012) (lf 12819316910) (lf 6376054863) (lf 3506473)) (node (lf 1279072873654468628) (lf 12101424440460528091144) (lf 131407143297191) (lf 3490145)) (node (lf 1333088032240467976) (lf 5436465225) (lf 2056439) (lf 136349106503696))))) (node (node (node (node (node (lf 141838207991812) (lf 98966247473176) (lf 141838207991812) (lf 141838207991812)) (lf 101716705222823) (lf 6510223437) (lf 2056403)) (node (node (lf 110512261111941) (lf 126458199326806) (lf 110512261111941) (lf 110512261111941)) (lf 3959857203) (lf 16846151899) (lf 141304358887615)) (node (lf 99516339626131) (lf 2621502) (lf 123710025162959) (lf 3309867)) (node (lf 103914654638229) (lf 114912455614661) (lf 9076870068535266164902) (lf 3391845))) (node (node (node (lf 13221601413) (lf 117658213859356) (lf 13221601413) (lf 13221601413)) (lf 12483674284) (lf 1728595) (lf 3080313)) (node (node (lf 5301739535) (lf 138555109113976) (lf 5301739535) (lf 5301739535)) (lf 101716973740181) (lf 68725718556749) (lf 3162371)) (node (lf 1237015) (lf 125907840344261) (lf 141302345490653) (lf 3522881)) (node (lf 88521156264080) (lf 1794255) (lf 7315693645) (lf 3375473))) (node (node (node (lf 13355786375) (lf 1474612) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 1531270608053633044) (lf 16980599003)) (node (lf 5570224147) (lf 136351858458776) (lf 139103322218709) (lf 3178761)) (node (lf 1261021641035644936) (lf 47833655336967) (lf 15436906723) (lf 3195211)) (node (lf 125905692598437) (lf 15906480325) (lf 7449927727) (lf 3539321))) (node (node (node (lf 40134926016521) (lf 117661166649416) (lf 40134926016521) (lf 40134926016521)) (lf 3288719401) (lf 1540278906820018198) (lf 141304224522429)) (node (lf 46732801122323) (lf 851282596235411612) (lf 6510338139) (lf 3178789)) (node (lf 1946378259) (lf 118211393151111) (lf 1062977070777794724) (lf 3490135)) (node (lf 96218610196615) (lf 14027448519) (lf 202317522370608) (lf 3539327)))) (node (node (node (node (lf 9798992004) (lf 117657945423896) (lf 9798992004) (lf 9798992004)) (lf 128104447385737) (lf 5436416017) (lf 1728691)) (node (node (lf 110512261243017) (lf 125359358771296) (lf 110512261243017) (lf 110512261243017)) (lf 12148170899) (lf 53332555817045) (lf 9445881521099733975230)) (node (lf 99516339658901) (lf 1613893) (lf 140202699579599) (lf 3391797)) (node (lf 121508719763613) (lf 114912455614601) (lf 128108608659625) (lf 3539301))) (node (node (node (lf 7231862348606289805445) (lf 136349911810076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315234853) (lf 6107619411) (lf 140754200477928)) (node (lf 44533509398537) (lf 103915996881045) (lf 105180088500219139439820828) (lf 3227907)) (node (lf 5838675991) (lf 125907571875973) (lf 141302345474209) (lf 3342661)) (node (lf 29140078370853) (lf 6241787981) (lf 68726792429645) (lf 3482023))) (node (node (node (lf 11208417415) (lf 126455917625396) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 121510330785941) (lf 1144052860663316666)) (node (lf 14161191059) (lf 12819341499) (lf 139103322218653) (lf 3277077)) (node (lf 153933305790472) (lf 56630151012359) (lf 1603340847750594628) (lf 3342667)) (node (lf 125906229502117) (lf 15906480269) (lf 140203773452495) (lf 3391869))) (node (node (node (lf 79791760605864921497911300) (lf 136352864600136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703017) (lf 999917328870719638) (lf 1153060609606779068)) (node (lf 29138736029701) (lf 1135011022027194524) (lf 69825498701903) (lf 3227943)) (node (lf 102814874558611) (lf 1035941177416278150) (lf 1612349146651181094) (lf 3277149)) (node (lf 95668787273862) (lf 16040714439) (lf 1007715) (lf 1179664)))) (node (node (node (node (lf 4630585349) (lf 136349643374616) (lf 4630585349) (lf 4630585349)) (lf 8560118005452542083208) (lf 123709085573265) (lf 16712130775)) (node (node (lf 24740957921293) (lf 139653010145376) (lf 24740957921293) (lf 24740957921293)) (lf 29140480991253) (lf 51133398294557) (lf 141304359002361)) (node (lf 117110136316053) (lf 46734143692805) (lf 1843297) (lf 3522869)) (node (lf 6375858203) (lf 8560226109437932765320) (lf 136904835899593) (lf 3457383))) (node (node (node (lf 4764803079) (lf 109962437656616) (lf 4764803079) (lf 4764803079)) (lf 12684992677) (lf 14295916691) (lf 140754200363192)) (node (lf 7674566190327676371080) (lf 846776247694688404) (lf 105181121531399715324264476) (lf 3326211)) (node (lf 118207768879251) (lf 125908377182341) (lf 1153045214564941984) (lf 3342663)) (node (lf 55528088969221) (lf 7315497029) (lf 139104127590573) (lf 3391859))) (node (node (node (lf 1122313) (lf 1753174) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 120960574963860) (lf 208915598884972)) (node (lf 12013756563) (lf 9224227824150620029082) (lf 139103053652125) (lf 3473689)) (node (lf 88520954912905) (lf 12027736550504854511622) (lf 130307766132933) (lf 3424597)) (node (lf 1026919682631073957) (lf 6376005711) (lf 139654017630382) (lf 3506557))) (node (node (node (lf 92919001325703) (lf 123159530176596) (lf 92919001325703) (lf 92919001325703)) (lf 401449) (lf 9076798001593970114710) (lf 1720444884832075870)) (node (lf 46731190509573) (lf 516143) (lf 6376087639) (lf 3408169)) (node (lf 119859250946194) (lf 44535120453641) (lf 131407277777095) (lf 3408225)) (node (lf 22542605918217) (lf 8781650092566125265038) (lf 811059) (lf 123154966773776)))) (node (node (node (node (lf 10000343173) (lf 98966515908636) (lf 10000343173) (lf 10000343173)) (lf 163831125229612) (lf 123709085524113) (lf 2039929)) (node (node (lf 112710479126669) (lf 139653278580836) (lf 112710479126669) (lf 112710479126669)) (lf 1387137825643986964) (lf 53332555767837) (lf 141304291885304)) (node (lf 117110136283269) (lf 11953868503918762827780) (lf 193520556818524) (lf 3408193)) (node (lf 88521223381137) (lf 745549) (lf 1117020816129425576) (lf 3342701))) (node (node (node (lf 4765048839) (lf 126455112319016) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 1744981) (lf 8389615675)) (node (lf 7674638256168252833928) (lf 136901614280857) (lf 139103053766869) (lf 3482023)) (node (lf 117657945956486) (lf 1630279) (lf 1859683) (lf 3457353)) (node (lf 55528894275589) (lf 14832771277) (lf 138554371571884) (lf 3424633))) (node (node (node (lf 22541666164741) (lf 2031736) (lf 22541666164741) (lf 22541666164741)) (lf 16040583343) (lf 1761367) (lf 141304224768237)) (node (lf 29138736029715) (lf 103915996946589) (lf 9298154428528259072156) (lf 3391773)) (node (lf 828750302635278484) (lf 127008023060679) (lf 1062977070778040516) (lf 3359063)) (node (lf 56628003282983) (lf 5302181903) (lf 7449976881) (lf 3408255))) (node (node (node (lf 92918464454789) (lf 138552693194836) (lf 92918464454789) (lf 92918464454789)) (lf 97318390276241) (lf 14967087323) (lf 141304358985967)) (node (lf 83418980840616371454885892) (lf 17047216314) (lf 8523604055) (lf 3522857)) (node (lf 1279072873654419468) (lf 12101424440460528091144) (lf 9076870068535266394310) (lf 3514795)) (node (lf 1333091880732508168) (lf 6510223439) (lf 2023651) (lf 138548129792016))))) (node (node (node (node (node (lf 1106053) (lf 1245208) (lf 1106053) (lf 1106053)) (lf 101716168335497) (lf 53331750395921) (lf 2056371)) (node (node (lf 92919001391241) (lf 136353804124246) (lf 92919001391241) (lf 92919001391241)) (lf 3557187603) (lf 14967070875) (lf 141304358756543)) (node (lf 117108525670547) (lf 21475344432) (lf 140202833862871) (lf 3326251)) (node (lf 121506840682645) (lf 128106595147973) (lf 9076870067985174806694) (lf 3424613))) (node (node (node (lf 11074183301) (lf 123155772080156) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 5839167571) (lf 3080313)) (node (node (lf 96216999387271) (lf 139654620758136) (lf 96216999387271) (lf 96216999387271)) (lf 103916265447589) (lf 51132995575837) (lf 3187075)) (node (lf 1677910035) (lf 112713432342661) (lf 141302345490641) (lf 3547567)) (node (lf 123156108116120) (lf 14631420108) (lf 7315693613) (lf 3408241))) (node (node (node (lf 10134610055) (lf 109963242962996) (lf 10134610055) (lf 10134610055)) (lf 4228243495) (lf 12544200348022960848916) (lf 16980598971)) (node (lf 10134659219) (lf 136351858360472) (lf 123709890928797) (lf 3211529)) (node (lf 1261021641035644936) (lf 56629748359175) (lf 1876069) (lf 3244363)) (node (lf 99517145063557) (lf 13758931085) (lf 8523735119) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 123158724870216) (lf 40134926082057) (lf 40134926082057)) (lf 3288719377) (lf 1540282755446259734) (lf 139104127525053)) (node (lf 15944596496389) (lf 1135011022429913260) (lf 53332690001999) (lf 3227941)) (node (lf 3959660571) (lf 127007486173319) (lf 1892455) (lf 3539287)) (node (lf 127005338443943) (lf 14966989007) (lf 1657385143260282928) (lf 83572547584016)))) (node (node (node (node (lf 872488965) (lf 123155503644696) (lf 872488965) (lf 872488965)) (lf 6789194545579406164104) (lf 6510223377) (lf 1126035161941164210)) (node (node (lf 7379454317793297612932) (lf 126458870415456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12550824083) (lf 68725987057755) (lf 9445881521099197104318)) (node (lf 117108525703317) (lf 46734412161093) (lf 1008928926708973774) (lf 3424565)) (node (lf 8117288054694580748428) (lf 128106595131529) (lf 136904835915977) (lf 3359079))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 5839151123) (lf 1153058410315186360)) (node (lf 10035389090457605750792) (lf 846777897163571364) (lf 105181121531399715726983196) (lf 3252619)) (node (lf 47830433718279) (lf 125908377247941) (lf 141302345375905) (lf 3211591)) (node (lf 55528357437477) (lf 7315529805) (lf 68726792429613) (lf 3506545))) (node (node (node (lf 13355901063) (lf 136351522422836) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 117112149942421) (lf 2072701)) (node (lf 10403111059) (lf 12685107355) (lf 139103053717709) (lf 3375385)) (node (lf 153933305774088) (lf 56630687883271) (lf 1603340847750594596) (lf 3359055)) (node (lf 125905692565637) (lf 8707854109071898083468) (lf 140203773452463) (lf 3416479))) (node (node (node (lf 79791760605869319544422404) (lf 138551887888456) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 3288702993) (lf 1108007568553951382) (lf 1139548160517701820)) (node (lf 46730922074117) (lf 1564735) (lf 6510338127) (lf 3309863)) (node (lf 120407060603027) (lf 1035945575865442438) (lf 1612345298024710182) (lf 3342685)) (node (lf 126455515512999) (lf 16040845519) (lf 1007699) (lf 109960827043856)))) (node (node (node (node (lf 2483200005) (lf 138548666662936) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123400) (lf 123709085556937) (lf 17114783975)) (node (node (lf 42333143965709) (lf 126459138850916) (lf 42333143965709) (lf 42333143965709)) (lf 169328347856932) (lf 68725718605853) (lf 141304359002337)) (node (lf 99516339626117) (lf 55530236715013) (lf 53332690051153) (lf 3391803)) (node (lf 6375858199) (lf 1044945627757707400) (lf 136904835899561) (lf 3506535))) (node (node (node (lf 1543626759) (lf 117659019165736) (lf 1543626759) (lf 1543626759)) (lf 11611185293) (lf 14698602707) (lf 2056315)) (node (lf 7674638247921714299016) (lf 846777897163456660) (lf 123709890978005) (lf 3350935)) (node (lf 118207768879239) (lf 954875284611965060) (lf 9445746397716005126304) (lf 3375433)) (node (lf 29140078338053) (lf 5167947789) (lf 130307497500845) (lf 3252619))) (node (node (node (lf 22541666164743) (lf 1835104) (lf 22541666164743) (lf 22541666164743)) (lf 11745419407) (lf 117112082825364) (lf 208915598884956)) (node (lf 7748434236364146507923) (lf 103916399665309) (lf 9298167940976811344076) (lf 3490073)) (node (lf 101715631349909) (lf 118211393167559) (lf 130307766132901) (lf 3473749)) (node (lf 1026915284316102788) (lf 7449747535) (lf 131407076245678) (lf 3539325))) (node (node (node (lf 110511187370119) (lf 125358553464916) (lf 110511187370119) (lf 110511187370119)) (lf 3288670225) (lf 1794139) (lf 1720444884832075838)) (node (lf 46732801187861) (lf 8523341871) (lf 8523604059) (lf 3424553)) (node (lf 1286173) (lf 44535120437257) (lf 128108608413863) (lf 3440993)) (node (lf 10920688686960707141640) (lf 1712209) (lf 679987) (lf 125353990062096)))) (node (node (node (node (lf 11074084997) (lf 1277980) (lf 11074084997) (lf 11074084997)) (lf 1433773) (lf 1008921229322191048) (lf 3080313)) (node (node (lf 112710479093893) (lf 136354877866086) (lf 112710479093893) (lf 112710479093893)) (lf 169328347742228) (lf 68725987057741) (lf 141304291885280)) (node (lf 6641530511650192507012) (lf 11953940561512800755716) (lf 1585320401457348688) (lf 3440961)) (node (lf 123705863938201) (lf 181425459019852) (lf 1049465172316979368) (lf 3211631))) (node (node (node (lf 9597689991) (lf 136350717116456) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 51132995510293) (lf 8523833435)) (node (lf 1204243) (lf 136901614182553) (lf 121510733455517) (lf 3514795)) (node (lf 117657878806662) (lf 47834058006599) (lf 6913040483) (lf 3490121)) (node (lf 10773132750418941878276) (lf 15906513101) (lf 1957999) (lf 3449251))) (node (node (node (lf 40133852209157) (lf 2064508) (lf 40133852209157) (lf 40133852209157)) (lf 16040452239) (lf 52232641372183) (lf 141304224768221)) (node (lf 46730922074131) (lf 139100905971885) (lf 1826911) (lf 3490077)) (node (lf 828746454143238280) (lf 118210990497927) (lf 1062977070778040484) (lf 3408215)) (node (lf 56627600613383) (lf 7449862223) (lf 7449747505) (lf 3441023))) (node (node (node (lf 110510650499205) (lf 139652204838996) (lf 110510650499205) (lf 110510650499205)) (lf 97318457409704) (lf 14832853203) (lf 141304358985951)) (node (lf 86321931657363) (lf 17047216302) (lf 8523604047) (lf 3162411)) (node (lf 88521223397525) (lf 1477220814650114056) (lf 9076870068535266394278) (lf 3539297)) (node (lf 1333091880732491784) (lf 5436465169) (lf 2023635) (lf 139647641436176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1182455c34308c1 0x1dda456c34909ce 0x22c636988af8f7e 0x22ce08b81c7056d) (w 0x118a45ac6390cf1 0x17bc22048b7884e 0x1f443ab88b98ca6 0x1e1c3c486bb0d7a)) (q (w 0x1af62d183130aa6 0xe5245dc5ef0cf1 0x20c00648bd8b26 0x1f3c3c248bf80ee) (w 0x119a461c7a71183 0x231636786c30eba 0x232627588c7829a 0xa62465c4eb08cd))) (q (q (w 0x143423548cd81e2 0x1f6c3ae48cf8c32 0x1f32469c73711a3 0x235e3ba88d58f9e) (w 0x1246cc51d0ca6 0x15fa46dc05700ba 0x19da46ec6010c16 0x70c2dd48df8b82)) (q (w 0x113c1e282b50392 0x2a405b444f8c1a 0x1a22470c3a70146 0x5c2471c5ff0c0a) (w 0x5d20bfc17f0192 0x23960c78193059e 0x118c473c8d10d9d 0x23ae2fb846291d3)))) (q (q (q (w 0xa4476c1070019 0x1152477c45308aa 0x19a2478c6690c0a 0x109c22148f38c86) (w 0x23de30c846e91eb 0x23e608081110019 0x11b4237861b06d9 0x23f63ed87d891f7)) (q (w 0x195c33c88ff8f96 0x11ca480c63909fa 0xd5c236c46d0bfe 0xcac22b44738a0a) (w 0x23543d34903823a 0x241e2f18653120b 0x24262fb80e90531 0x23ca465c12d1195))) (q (q (w 0x17ec334490b8d2a 0x243e29f856a921b 0x1ee236ec7cf0db9 0x244631187d90fb6) (w 0x18d2489c11508a9 0x1f6c3a849158b36 0x1f3c38e49178eba 0x246e321866c9233)) (q (w 0x1f6448ec7db0ee5 0x1112490c521123f 0x1ecc2fc4923922e 0xb7c33647b38d86) (w 0x18b2492c6970c86 0x1efc38749278d2a 0x24ae1af80529253 0x24b63ca87ad0ec5))))) (q (q (q (q (w 0x1d4a497c5f30aa1 0x24ce3ba89318f9e 0x202440885951029 0x24de2cc855c926b) (w 0x24e635d87bd0c45 0x146c48ec91d0eb9 0x24f61ae85829277 0x1c8c49fc77d0ef5)) (q (w 0xc1c4a1c5211283 0x251e48c870c928b 0x24fc28f49498602 0x147a4a6c7e31297) (w 0xd74238494f8eea 0x254e3df875492a3 0x11844aac5ef0ce9 0x1124499851a92af))) (q (q (w 0x256e191845292b3 0x11b24aec6430cd5 0x1f6c38d495f86be 0x258e34b891a92c3) (w 0xa7a4b2c7db0f95 0x259e180871f1252 0xac24b4c1c30449 0xc8c22d496b8c02)) (q (w 0x25be1e6866e92db 0x25c624585a10cdd 0x214a4b9c7db0f49 0x15424bac845022a) (w 0x181c33549778bda 0x25ee35f86de92f3 0x1dec31186bf0f85 0x25fe3b9852092fb)))) (q (q (q (w 0xe7c38287710e95 0x18543184981843a 0x261614682b09307 0x42400649878212) (w 0xf741f089569313 0x255e2cd863287c3 0x1c1a4c5c35f0019 0x1152383c21d0d6e)) (q (w 0x1dd4291498d8862 0x26462fa8550931f 0xc224c9c2e10cd9 0x134c22a499585de) (w 0x12fc26883a6932f 0x211415c88329333 0xe5c1dd83989337 0x267e3e7870c933b))) (q (q (w 0x1c4a4d0c2bf10b9 0x111414d87590efa 0x1e243d687569347 0x269e2a88445134b) (w 0x116a4d4c9330a45 0x26ae19184d1020e 0x1f643a988bb0889 0x1dcc3ba86c30d72)) (q (w 0x25864b087d8935b 0x251c18549af8612 0x26ce4d484489363 0x18ba4dac77d0eb1) (w 0x18ba4dbc6110d2a 0x1efc3de49b98576 0x18844dec71f1377 0x1eea4e0c309137f)))))) (q (q (q (q (q (w 0x14044af49c39262 0x27163ed878e92bf 0x12224e3c63f0cf1 0x13041d349c98c8a) (w 0x27362fb84449397 0x18c2382c7050439 0x13144b149cf8c22 0x25ce4b987d893a3)) (q (w 0x7a410b49d38cee 0x264a4ebc59313ab 0xf0c1d349d9899a 0x12224eec47d13b7) (w 0x187a0b7c43b02de 0x258446f443b9386 0x278609a800c93bf 0x128c0be49e3826e))) (q (q (w 0x13c44d6852093cb 0x279e49487d0935b 0x3a425186570532 0x23be4cc88ee93d3) (w 0x26224f5c7bf0fa1 0x26c414f49ed823a 0x196a4f7c1b304ea 0x128c32b49f18b46)) (q (w 0xe6c00f82b493e7 0x116c26783bd05d6 0x10d41d3800d0646 0x183a4fac60d0866) (w 0x341d3828d0902 0x115c22a832b0646 0x116a4fac9ed13ea 0x3426883230232)))) (q (q (q (w 0x23bc2198435074e 0x27e6268896c93ef 0x116a4fdc433074e 0x22fc191839b077a) (w 0x27f62198435074e 0x12044ffc6930d3d 0xc8c1d3847d097a 0x27f64fe845708aa)) (q (w 0x44c500c1030019 0xa624fec9fd1407 0x2240ad4a05928e 0x282613a830a940f) (w 0x23bc198848109b5 0x1152505c45708aa 0x280c4eec45713ba 0x121433f864c941b))) (q (q (w 0x2834237467f8446 0x282c4f14a0f8862 0x21124f1c43102a2 0x28464038a0b857a) (w 0x1154148865f0c1d 0x10c45078151026a 0x246648c87cc9427 0x1f3c37a4a15860a)) (q (w 0x9e41854a178e1a 0x286e08581629433 0x287637b87bf0e3d 0x27f250fc3c50b79) (w 0x15ec2bb805106b2 0x2816502830a93fb 0xe9a510c3290ac1 0x46c4fd4a238866))))) (q (q (q (q (w 0x87c11189f511de 0x27d631982bb03da 0x324fdc5f70531 0x10c44774a25818e) (w 0x1d82513c05106d6 0x28a63ef87618f7e 0xbe41844a2b88c2 0x28be3df873a945b)) (q (w 0x14841c08a318eee 0x28d632186889467 0x1ab251bc0650fcd 0x143818a398f6e) (w 0x158411c85bc9477 0x8e410c4a3d8aba 0x89251fc5bd0466 0x1efc37b4a4185be))) (q (q (w 0x290616c8a409487 0x1aec522c7770a41 0x29261bc8a478e76 0xe7c0028a390e8d) (w 0x292e49f85209473 0x293635c87cd0cad 0x148c527c8d70cad 0x294e3db874694a3)) (q (w 0x118252ac5ed0a9d 0x1f3c39c4a5789d2 0x16cc2ae4a598ea6 0x29762d9855e94b7) (w 0xa3e14786470c1d 0xccc0e2800d044a 0x297e2d9855d0abe 0x892530c71f1459)))) (q (q (q (w 0x272a531c2db05c6 0x95c05549cb89aa 0x299e0d9855094cb 0x1484534c91f0cf1) (w 0x1ad2535c2f909e2 0xa3406b46b58d6e 0x15841198a1e81af 0xaec0e4855f0432)) (q (w 0x29b62f9854c8d6f 0x1ae43a987850882 0x29c63ba851c94df 0x14723b2c77d0ec9) (w 0x29d624d8a738ee6 0x29de361875d08c1 0x29d619e842714ea 0x29d2151c2a30581))) (q (q (w 0x4144c24a7589d6 0x29e6459800d130b 0x29ca53dc1b303f1 0x1184539c75d0d86) (w 0x29fe31c865294fb 0x110a540c6450c1d 0x892541c49d01ee 0x191432383a70b72)) (q (w 0x272c53186710cda 0x2a1e46b8522950b 0xa4c1604a898ca6 0x2a36309862c9517) (w 0x168c42c4a8f8aee 0x2a4e50a86569523 0x2a5614c89470609 0x147254bc4090a45))))))) (q (q (q (q (q (q (w 0x29cc4654a4f949e 0x2a6e13a83089533 0x2a76126820503d9 0x195254fc64b0449) (w 0x2a8e1858aa19232 0x1bec552c27503f9 0x10241c0873f0d7e 0x232a554c067154f)) (q (w 0xe0439b86c30eba 0xcf4555c40900ce 0x2abe2d58654955b 0x1cfa464c12d1191) (w 0x2ace37d8ab18efa 0x53c36cc6c10db1 0x2ade2d18aa2956b 0x19c1c04ab984ea))) (q (q (w 0x2af620785209577 0x207255fc3130881 0x254c3e8481d81d6 0xc3432984491583) (w 0x2b0e2af85610b42 0x1d6432b85ef0885 0x1c4c35d86bf0fa2 0x1ab4002470f8e1e)) (q (w 0x1d542214ac58d5e 0xa643e885f70d76 0x53a563c70f0cae 0x295a564c6b90da2) (w 0x2b2e2138443122e 0x194a566c5f70885 0x1aec3e88acf8b46 0x2aa441d47558eaa)))) (q (q (q (w 0x10242d18a8895a3 0x168c2a64a898c72 0x1e1422085f315a7 0x1ce43c2c6b90ea6) (w 0x295a56ac06706fe 0x21a2539c4e914e6 0x1840a64ad78b46 0x2b6e01581d295b3)) (q (w 0x212a56ec06706fd 0x2b1a56fc8470626 0x4940a44ae181e2 0x2164189885095c7) (w 0x2b9e1da865295cb 0x22be29188af0ded 0xdea37ec6c10df9 0x321bdc5231462))) (q (q (w 0x79c1124ae9851a 0x2bb628a869e95d7 0x19cc5478aef8c9e 0x2bce204838095e3) (w 0x1b0438a4af580ce 0x28ee51d821c95ef 0x8457cc3c5066d 0x72435b855f0ac2)) (q (w 0x193411181ec95f7 0x10e414683a30c1e 0x157c015800d066e 0x148a326c0510aba) (w 0x22bc0fb4afd9462 0x1fbc13a8061081e 0x18c1bd41f79552 0x7dc41a87eb0812))))) (q (q (q (q (w 0x89412b824d016e 0xf1c307864d0c96 0x23c21c828d0776 0x7240e6800d066e) (w 0x157c186802b0356 0x1440ed833d0aba 0x148c204883486f7 0x95c12680b703ee)) (q (w 0x16f411283cd077e 0x210a326c1db0c96 0x1dd4326887115ea 0x194c3e686b90e72) (w 0x10e4146860f0c6e 0x7340e8800d011e 0x193c028833d0356 0x87c2de464d8b42))) (q (q (w 0x19342b083c503da 0x193c028837b15f6 0x1936387829886f7 0x2b8407888af8be2) (w 0x211457dc49b15c3 0x184c578837b15ff 0x10f440385790aee 0xde21bdc49b06ba)) (q (w 0x2b844034b018812 0x10244d94b038936 0x1c0e381821c960b 0x126c2048ae51365) (w 0x2c261778692960f 0x194c585cac10885 0x2c3e2f78652961b 0x2c1e1ae8b0710a1)))) (q (q (q (w 0xe7a588c5ed0a99 0xdec5834b138e8e 0xb7416b8224960f 0xac40e38ae8962b) (w 0x246432d4ae9856e 0x2ba458a881e962f 0x2c6602881e70576 0x110458dc5ef0cad)) (q (w 0x2c7635c87530f9a 0xc242f2824b0b95 0x1f3435c871d0f4e 0x10141cf863b0ca6) (w 0x1aa4355879f07fa 0x1aae35686af0e8e 0x1de4356c7ad0f55 0x1d1e29185eb0d5f))) (q (q (w 0xbbc3d5c4df0d25 0x194c184851d0c6e 0x1aec3e6871f0eee 0x7f437a86f70d72) (w 0x9d43a386ab11b6 0x2bca355c83515ae 0x1bde20486bb95fa 0x28c41bc48db80ce)) (q (w 0x10241898afd8a46 0x236c590c83b163f 0x76c30985670d56 0xc4c56a46ab8936) (w 0x1aac438889d1086 0xd742bd833d1632 0x3ac06f80d90936 0x2b7c2048afc8d57)))))) (q (q (q (q (q (w 0x2c1c57886ab108e 0xcf424d837b1606 0xde21bdc35d100e 0x181c15a46ab8626) (w 0x2b56170899311b7 0x1aaa56fc22105f5 0x1a544304af18812 0x2c1e547885f1607)) (q (w 0x1b42582c49d1609 0x74a58cc70d0f9e 0x8041514b23846a 0x2c9646087388547) (w 0x8d40ea4b278aa6 0x9d453d41d5854e 0x21442048a6a9653 0x15e4309860f0c6e))) (q (q (w 0xd74151837b160e 0x2c8659088349657 0x272c22180eb1041 0x7e437a87cf0ea6) (w 0xcf45908aa904ea 0x15740ea866f0916 0x181421c800d0056 0x15dc0288b2b084a)) (q (w 0x6ac10083630af2 0x7560ed880706ba 0x10241898b270d55 0x1b043d84ad195a2) (w 0x2142360c7250bd6 0x10dc1d385b315a2 0x7542d0865d0c1e 0x184c19e82010546)))) (q (q (q (w 0xd8c1ae857903b6 0x75654781ab100e 0x20ca151c01f011d 0x76c19e8ad19552) (w 0x2c9e11a82b09643 0x15dc30981d50c65 0x2cae078829a83ab 0x207c42c849d163d)) (q (w 0x1eb439e4b2d90a2 0x2072597c6d50e7b 0x354148481d81e2 0x26b617c89ac81ab) (w 0x122430782d10449 0xe9c330865d0b6a 0x53a52fca5f0abe 0x15dc3194b31965e))) (q (q (w 0x2cbc0a44b338c26 0x216420480f10d56 0x49452f8851108a 0x26ca47dc33d11f6) (w 0x29642224a5f861a 0x297442c8ae50d56 0x211420483a701e2 0x23ec212843710a2)) (q (w 0x15e42bb8051067a 0x23ee0f3836306ba 0x21642048a470d55 0x137c1ae833d10a2) (w 0x102420787ee966b 0x2ac40e80b7135a 0xe9c01484870322 0xc3419b8025083e))))) (q (q (q (q (w 0x158452e86630cc2 0xaec47d8b350abe 0x14545998205040e 0xd7421e857900a2) (w 0x15dc0f381d506c6 0x201c1bd8b070c26 0x158424e8a5e890f 0x102440e8b2d103e)) (q (w 0x121c4dc8851150a 0x15dc309833d03ce 0x201c1b1835d0af2 0x1c7c18441d583aa) (w 0x7545908806890f 0x19c5988af283ab 0x53c458852291f7 0x297e2da855e935b))) (q (q (w 0x2a162b0830d0889 0x7561ae81d510a1 0x1b42583c5f10cf1 0x12642204b219262) (w 0x1a9c3528004965b 0x29e615d8a789663 0x7561bd81d510bd 0x1be21bdc71d0615)) (q (w 0x2cde36a8b358f5a 0x1a9c3948b29063d 0x17409480050d4a 0x53c0a4844500ae) (w 0x109c36786f30ea2 0x147259cc49901e2 0x2bdc5954b3b893a 0x2a662758a98967b)))) (q (q (q (w 0x195c28e86370f55 0x1ae435f87cd0ef6 0x1eae185871d0e46 0x2cfe19e849b1531) (w 0x2d062218b210291 0x29c635c84df14e1 0x75442f8b3f10a9 0x2b2c42a4b3f900e)) (q (w 0x222a565c0f1067a 0x1a5419e8acb1532 0x2ce4207806c9597 0x1435286a70d8a) (w 0x4a4097801506ee 0x5240a784450a42 0x1b0c36787510ee6 0x2c0c2748a570eba))) (q (q (w 0x3c40ed833d084e 0x1efc36946a59596 0x524369c71f0d4f 0x215259cc3091597) (w 0xbe454d46a58d4a 0x1b0c38d88611066 0xb8453c88cb0eba 0x2114028833d103e)) (q (w 0x75459f86950d4a 0x127454c46a5900e 0x2154403833d0d4a 0x190c34541d583aa) (w 0x184c0ea862c8d4b 0x109c52b41d58aee 0x2a6624e881e94f3 0x2cfe076805f029d)))))))) (q (q (q (q (q (q (q (w 0xe9a5a1c1d510a5 0x11541e18b45897a 0x133c5a24b4788ae 0x20dc55488649693) (w 0x29262048a489553 0x191432f895b074d 0xfdc1cd465f8c1e 0x197e511865e9697)) (q (w 0x1dd418585df0a41 0x19d438686b90e3a 0x1f6452b85ef1212 0xc8c1cd47d98eba) (w 0x148414183f70cbe 0x1b0c38587730532 0x207c42280e90fb2 0xd644fb8855067a))) (q (q (w 0x15dc028861306ba 0xc1232fc4f10af2 0x1afc39187d985f2 0x214420485210ef6) (w 0x18cc103865f09e2 0x18cc16085770c26 0x2a3c5a185770c26 0x1c3414c465f900e)) (q (w 0x197c5814a238d72 0x2904574465f951e 0x27d2574c1e70576 0x15dc028861306b2) (w 0x10c45a349f58af2 0x2ab44284b4786d6 0x76c19e81f31552 0x27b44fa8b4706c6)))) (q (q (q (w 0x201c5a1865f00a2 0x27d456888349553 0x2aa457481db067a 0x1445a1865f13da) (w 0x10d4006465f900e 0x184c15d86329553 0x1440f64aad8aee 0x2ba6556883295a3)) (q (w 0x27fa5a3c3350ac1 0x2aac42a49ff8c0e 0x2ba4403833d10a2 0x23bc1754aab93ea) (w 0x14455583630862 0x23be111821f0cbe 0x1204307828d0271 0x115c23783c3074e))) (q (q (w 0xd8c21889dd08aa 0x1444f685790c26 0x2aae015800c93bb 0x116c3068435056a) (w 0x23bc02889ed08aa 0x2ec0c580b6969b 0xad40d582a303ee 0x122c26d862d13fe)) (q (w 0x76c309833d169a 0x27b4403857b0aee 0x2ba428a865f155a 0x23bc126825504ae) (w 0xfac1f283a50742 0x1444fa89dd06d6 0x7de369814c8317 0x144556818b03d9))))) (q (q (q (q (w 0x194a0c5c1d510a6 0x53a0eac6b90f9a 0x27dc1b542a381da 0x19cc57648ef80a2) (w 0xcf446549dd8cbe 0x13ac29049f590aa 0x1d74361877313ef 0x1b0e204885513ea)) (q (w 0x27d614c85f10cad 0x27fe35c870d0f9a 0xd8c1ac86c310a1 0xbbc38e83048d87) (w 0x18dc38686930d72 0x27a607489e90532 0xfdc04880b70fd9 0x279402a80ad04c2))) (q (q (w 0x1b7c0a7830b0a46 0x1afc368871d0eea 0x128c3e687d50d72 0x27a4538870c8123) (w 0x2b625180e90532 0x17c432b8a650121 0x24607484a3015a 0x207c477835d144d)) (q (w 0x217c43086c30122 0x201c2bd80510c26 0x2464ee8b430cbe 0x2b6233891d0a41) (w 0x116a32fcb2f0299 0x24442246b9866a 0x1dfa048ca8f0316 0x62e28e80d9156a)))) (q (q (q (w 0x1df435fc7231411 0x17c414c46c38ef6 0x1f5438989f48dbf 0x184c50886328e1b) (w 0x1f3604881410aee 0x29ca477c4090159 0x1cdc35549dd893a 0x289e0328aa693d3)) (q (w 0x2974538cadb0ab9 0xcdc2b04a5d8b66 0x183c148800903a6 0x2ab652e83a70c8a) (w 0x2ab455ac437074d 0x2bc44284a5d94ba 0x2ca437d877d0e7e 0x297419e81db10b2))) (q (q (w 0x87c111862d1426 0x18cc15f805103da 0x1f6c379473f8526 0x284c39f885294bb) (w 0x1440f682230c5a 0x20cc1498633057e 0x184c1b18633057e 0x1f3404885790aee)) (q (w 0x1cfe15f86328af3 0x1f3604885770c26 0x214420482f91289 0x2154509c27509d2) (w 0x15e62bc87cd1066 0x184c2bc8b030c59 0x2af43f645798aee 0x2ab61ae88548f9b)))))) (q (q (q (q (q (w 0x1d743ed871b1459 0x9d4556885314f2 0x27f4430833d1066 0x1440f682550a2a) (w 0x18b431982bf0d2a 0x2442bc85770c26 0x12744d48a828af3 0x15e442f49a9884e)) (q (w 0x193607b864c8af3 0x11ba556c2f90cf1 0xd8c5074adb8862 0xb4c168860e941f) (w 0x2ba6577857885a7 0x1d663ac877d0e19 0x15e2576c4eb14f9 0xb9a53ac85514ea))) (q (q (w 0x2340b142e7859e 0xc1a578c2bf15df 0x1c8c1854b2f84f2 0x1dee3bd877d1687) (w 0x9cc1854b4d8a46 0x55c26d8454969f 0x1fb402a80bb033a 0xe841f28a27154e)) (q (w 0x1814324836b10a2 0x95c12a869313fa 0x2a7442981ed1066 0x184c0ed8b33057e) (w 0x14542bd8051067a 0x2ba42bc864f0122 0x27f4429425794ea 0x1a1c53a85150c26)))) (q (q (q (w 0x95c1f5836b15d2 0x1eaa12bc09100a2 0x20cc0f6827504aa 0x14424d8633057e) (w 0x28344f186928d0f 0xafc0f68255141e 0x14430986330862 0x193c28a857b0aee)) (q (w 0x1eae1b180910af2 0x95c3d5868710a5 0x15ec2bb861315d2 0x18ca048c5790122) (w 0x1f545674257857a 0xba411082ec8af3 0x15dc048862c85d3 0x2b243a940918c26))) (q (q (w 0x1eb436a814e85db 0x74a2bbc1fd0df2 0xc3422d46878b6e 0x196c56084408f57) (w 0x7e24fec31313c7 0x1b540a64a0d8dfa 0xc2a37cc6f90f5a 0x1a6442b4a0f9596)) (q (w 0x289e0488a8f10c2 0x193253ac43108ad 0x1f6c3c1464d8952 0x2a7627e8aac951f) (w 0xa6c556c5f50a9d 0x1c9c3df87150f0e 0x195a38ac7d70fa2 0x3dc25488f51582))))) (q (q (q (q (w 0x15de03385769593 0x1792565c06703f9 0x17cc2b549d393a6 0x207a599c46515d3) (w 0x8bc1574b5181d6 0x2d4e119866b0c0e 0x110a5aac5c10ce9 0x5a44c04b578952)) (q (w 0x25cc2f44b5982ce 0x2d6e590814692e7 0x160a5aec7bf0fbd 0x2d7e30985890a86) (w 0x11125b0c5cf0449 0x27ac3c34b5b96b6 0x2d962a9865516c7 0x11aa5b3c50508d5))) (q (q (w 0x11c25b4c4370a02 0x24bc2224b6b8872 0x29743ae492f8626 0x19c03087ee96db) (w 0x51e36c814696df 0x15b432a89650f1d 0x18ca4b2c53f0b46 0x2c2c32b4b718b2a)) (q (w 0x1e425b9c4a91617 0x13742984b758f9e 0x2dde1f685d889bb 0x64a5bccb2506fd) (w 0x17cc2b74b7b846e 0x2dfe2c7863296fb 0x17a25c0c7bf0f51 0x17044b24b838f4a)))) (q (q (q (w 0x7c15949658c72 0x17925c2c11102c6 0x17b42b54b879186 0x2e2e20b853a9713) (w 0x2b0432c4b8d8992 0xc642d68b8f888e 0x1e1e3df87869723 0x19aa5c9c9a50a99)) (q (w 0x2d743c94b958b42 0x1e563d6879496bb 0x14ea3a9cb750ea5 0x12ec29a4b758996) (w 0x29743c74b978a02 0x286e0418a1a8f1f 0x2d9252ec5a30ca9 0x1e225b2c3130b46))) (q (q (w 0x162431947898f5a 0x43415b47ad8c26 0x1cee5c0873a9733 0x19420683830bd6) (w 0x19b430382b09703 0x1104222848b01b2 0x181c5ca85529737 0x2e5615b82b10356)) (q (w 0x195c3dec9eb0f79 0x23443dc49eb8c3e 0x2e7e30f8463173b 0x270c2214ba1884e) (w 0x1340f649c38c3e 0x170443c425584aa 0x21e421388849747 0x1544547875c974b))))))) (q (q (q (q (q (q (w 0x14fc1a1831308ca 0x2a3e02285828ebb 0x17aa5d3c11508ad 0x1a2a5d4c653120a) (w 0x2eae30b85870c06 0xe0a5d6c60b055d 0x182c1594baf881a 0x2ece2188ba69763)) (q (w 0x125dac3bf0a75 0x2545ac46b58d6a 0x2ea204ac17b02fa 0x141c2364ba98c72) (w 0x2ee61198562976f 0x24025ddc0650705 0x12a432b490185f2 0x2efe11182ea977b))) (q (q (w 0xaca5e0c4a90cb5 0x258433d4bc383a2 0x2f1e2e08bc5860e 0x2d5a5e4c53f0ad9) (w 0xd841cc4bcb8876 0x2c9e59382b2979b 0x4fa47bc50711ed 0x2f1a5e7c009000e)) (q (w 0x2f4e27e8bd185f2 0x24025eac5c10bc9 0x1c9c3924bd78952 0x17aa183c3070e4b) (w 0x14fc2b74bd9881a 0x28a42314bdb8686 0x2f7631c84fd153a 0x75a5efc6390cad)))) (q (q (q (w 0x2c09d4be18652 0x2d7433d413b827a 0x4f61a185c10ae2 0x11523c9c7bf0f25) (w 0xc3401647bf898a 0x2f9607b8b5697c7 0x2a725f3c6390ced 0xbe44e04be98c72)) (q (w 0xe7c529872a97d7 0x26ba5f6c31f14a7 0x158a5f7cbe905f2 0x17ec3484bf18c06) (w 0xa3409f468f8d1e 0x8c11b81d68d23 0x1260248a6497e7 0x352532c6150c59))) (q (q (w 0x1e44eb40d585a2 0x275e3098b7e85a3 0x2e4216fc2df16a5 0x13e41f04b53894a) (w 0x2e0613b8b8087c3 0x12359c6b30009 0x1ac400246a98d52 0x1ac637f821c800b)) (q (w 0xa2210ec7010439 0x1c5c16542898e12 0x1bfe3a1839e8597 0xe7a380c745073d) (w 0x1d2c1cf47098e92 0xe7e3a6839e8e2f 0x15021f1c74f07c5 0x1ed42fc45418f02))))) (q (q (q (q (w 0x1b8e3ed86e28bf3 0xb2a1f1c7db07c5 0x1f3c2fc42cb8f9e 0x1b5e3be86d68bf3) (w 0x1b22370c7270dc1 0x1f1c35846c98e4e 0x1bfe3e386fe8d63 0x1aa2393c7c90ed5)) (q (w 0x1f2410e46a98f92 0x1c063e48700843b 0x1bb2373c7b70dcd 0x1edc39546ed8f6e) (w 0x1cc63db87308e57 0x1c22002c7a10009 0x1dc439947098f42 0x1ace3b886b28e67))) (q (q (w 0x1b6a38bc7710e2d 0x1c6437846db8e32 0x1ade2cb86b68de3 0x158a38cc00711c1) (w 0x18243a1c65b0b42 0x1d1622d84570916 0x154a3a4c9bf0615 0x264414b474b8366)) (q (w 0xcac006474d8366 0x115422d84350e9f 0x1d645f2476b898a 0x28ea3acc0f70952) (w 0x6c43b8c287050a 0x75a3bec29f0532 0x1e061598b27003e 0x1d364cf88c10e99)))) (q (q (q (w 0x1c743d0c8c10a9d 0x168c55c830b0bda 0x27fc38e47b58366 0x3dc254830b0f6f) (w 0x1f2628483a68f8f 0x8ec33647cf8a06 0x1814470c5bb0fb7 0x23c422a845b078a)) (q (w 0xa341594991898a 0x26f418249bf8392 0x2e4617c89bd8c46 0x2f625fac1130019) (w 0xbea5ecc2790b46 0x190c51a868d04ba 0x10bc1a28ac497ef 0x1c5a5fcc46308ce))) (q (q (w 0x21c25fdc4fb09ea 0x21825fec89d0626 0x9e44e04bff85f2 0x30060e382b29383) (w 0xf14470c8e10cd1 0x23cc3218c0388a6 0x26c414b4c05898a 0x1ed613a87b49363)) (q (w 0x301e30c82fb0d49 0x6d4604c7290639 0xff42a7854d0dfe 0x18ec24d849f0812) (w 0x297432d85eb0bda 0x1c8446088d50d5a 0x9d42d1830b0e3a 0x153c2f686529817)))))) (q (q (q (q (q (w 0x28e2606c8c111aa 0xe0a607c42b0852 0x3ac4d94c118812 0x235c54b4c13893a) (w 0x2c842244c158cb6 0x1bf40ff4b21829e 0x16942028746982f 0xadc0d585509833)) (q (w 0x112422080d90be6 0x307611c85ba9837 0x306e49888c11835 0x19b415783c91839) (w 0x307e2fd86010cd6 0x267c49889cd0531 0x22be4578ac6939b 0x2b1e0ee81df1475))) (q (q (w 0x1792610c6430d19 0x138c4e34c238b7e 0xff4202839e984b 0x30a6303866e984f) (w 0x17aa615c0e7029d 0x14724b8c52312e2 0x137c3444c2d89ca 0x1b643d84c2f8b7e)) (q (w 0x1c5c3cd85b09863 0x30ce09586b48f37 0x53c0a680ef01be 0x30de271851c986b) (w 0x18646104c39891a 0x30f62468c2c9877 0x30fe06f81270291 0xe9a620c3c90b75)))) (q (q (q (w 0x126460c4c438a16 0x1600286cc988b 0x28b2366c491186d 0x1c941854c378e4a) (w 0x1152624c7c5188f 0xe4a625c4d30236 0xf243364c4d86b6 0x31461ab88ce989f)) (q (w 0xe0a629c4cf12b5 0x30dc3bf4c558e76 0x315e3a4885c986f 0x15aa62cc0db0d65) (w 0x148a62dc53f0b82 0x152c2f54c5d87fa 0xc4c1c14c5f83fe 0x1fc05e4c6180ce))) (q (q (w 0x10142914c638132 0x15c095814c98cb 0x315e13a8c5698cf 0x2972634c49b0a45) (w 0x1c1c6134c6b8c72 0x168c24d8c0c98db 0x27c646a89f0981b 0x1c945044c6f8936)) (q (w 0x31ce31387c518e3 0xc2263ac0d908a9 0x18f432b4c7785ea 0x31ee30c869298f3) (w 0x31f630d835d08d5 0x6418e86b50e59 0x3206625883098ff 0x16b62d6831914dd))))) (q (q (q (q (w 0x3f2641cb110ca5 0xec2b74005800a 0x9141208bc881fb 0x174077814e990b) (w 0x32263c487c0990f 0x110c2248319181d 0x32361ef856a9917 0xe407e4c8f87b2)) (q (w 0x324636c87c481fb 0xc72649c625029a 0x14fc2a64c958756 0xecc1dc8552992f) (w 0x37c06d84b29933 0x2c4c3848ac50eda 0xad4303866c9937 0xbcc3208678993b))) (q (q (w 0x32866488626993f 0x19a2651c35d0af9 0xf5c33a4ca58b42 0x1952653c4ed0a42) (w 0x2c4432a4ca98b5e 0x32ae06080049623 0xc12656c98d10a5 0x29546544caf85e2)) (q (w 0x31422145af8b5e 0x8ac32d40c581be 0x32ce351868c9963 0x32d60da805d03fd) (w 0x32b265bc43112a1 0x32e640f88530236 0x7fa65dc6d70291 0x154a59bc14f166e)))) (q (q (q (w 0x190433b4cbd8356 0xeac1d788b8997f 0x319c61f8a389983 0xe62661cc87187a) (w 0x30fc51d4cc587ee 0x1b646578c8718ce 0x331e13582630e4a 0x31e466083d51301)) (q (w 0x1f5c291851d187a 0x98c663875b0efe 0x1472660c49b04d6 0x331e24d877b8ef6) (w 0xe0a664c8b10299 0xc2a518c5211462 0x330c665c6a70e3e 0xc2450e81fc999b))) (q (q (w 0x33463928304999f 0xc12669c4290881 0x53a66ac6a70e3e 0x191c33746d38da6) (w 0x33663c781fc99af 0xe9a18bc31706fd 0x2d8c2a64cdb8c8a 0x31f62188c7c99bb)) (q (w 0x331a66fc35d0731 0xf0c19c4cc19982 0x424663c45508ae 0x28545ef4ce18012) (w 0x11ac0278138942b 0x321c5624ce388de 0xdfa633cc67187e 0x18e45274ce5861a))))))))) (q (q (q (q (q (q (q (q (w 0x115c245818a99cf 0x276c22b418b88a6 0x128c54949db88aa 0x33a655083049527) (w 0x33ae27684e30e2d 0x25720c5c4310315 0x24fc6614ced8d2a 0x171c38f87230d4e)) (q (w 0x2142677cbc50612 0x1cf457a4cf180ce 0xcf4092814d0daa 0x1854218846b08de) (w 0x532679c85110a6 0x1c9436c8309032e 0xc4c6308a310e82 0x33d642c840904ea))) (q (q (w 0x315c6788cf310a2 0x62c1868a3099e7 0x33c442888530812 0x137c678885119ea) (w 0x168c2f5418b99e6 0x33ce1f6869299e3 0x147267ac49b0a39 0xcf423a4cf78946)) (q (w 0x22c42904cf9824a 0x217a67ec14f19f7 0x126c3c24cff8936 0x3406460854c8f0b) (w 0x32e2681c357074d 0x32e621e881f1332 0x320e46088d51905 0x32e62188c511971)))) (q (q (q (w 0x145465c8c810d3d 0x312c40f4c818862 0x10c464086730d3e 0x1b646334c818a2a) (w 0x13bc6668b130efe 0x9d460c8cc109ca 0x214c42c885f0936 0x33ba65cc6951833)) (q (w 0x21645ff8275188a 0x32e443084f110a6 0x315c0c58c81188b 0x32e6605885e9903) (w 0x1a0c2c24cc190b2 0x3302666c35d18fa 0x6bc51d4cef8d2a 0x7e40b3816500ae))) (q (q (w 0x4940ed8199199e 0xd7465a84710b0a 0x1c7c42d86e31486 0x16fc2e085c90e36) (w 0x13c413a8bc50612 0x33bc430885917fe 0x311431586150862 0x28ee62b818b1902)) (q (w 0xe6a481c4311205 0x311620c8327864e 0x2c5e2d58b170615 0xe5a640c9190615) (w 0x7b2682c99d0676 0x341e2c1857d04b2 0x3112243c6a7090d 0x33bc62b4c4580fe))))) (q (q (q (q (w 0x34261f3839899df 0x342e1cc80210721 0x2f12686c33b0721 0x9d42e08bff09e2) (w 0x344642d8d0f90c2 0x28ec319858f19de 0x28ee0c58c570c2a 0x110a677c10908ad)) (q (w 0x345628e8d139266 0x190c6298b4511c1 0x2d162188c511982 0x30660c58a3b1832) (w 0x16ec10f85d7180d 0xa84676866d0792 0x3064321860f0516 0x163c2a2863118a2))) (q (q (w 0x315c30a8a3b0c5a 0x9742eb42a18316 0x330661d8a35180f 0x1472627cc4f19d9) (w 0x1c8c24e8d17927e 0x313c170830b103e 0x18541d38cc109be 0x346e02083929a33)) (q (w 0xcec51a846d07d2 0xd7c68c83a10a1a 0x214c316858f001a 0x4e42364d1d8c2a) (w 0x1c68c850d06ae 0x10e421b8c191a3a 0x214c13a82a10c0a 0x1854316858f0282)))) (q (q (q (w 0x315c0c58a3b168a 0x2d162dd8cec8543 0x277e31c89df0611 0x122c24e8993103d) (w 0x18b42c78d109833 0x62c62b86151476 0x10e4006418b8542 0x147448f86748543)) (q (w 0x28ee19d8392923f 0x2f1262bc6390ce9 0x34662788d1185f2 0x183a0c5c18b10a9) (w 0xfa42ec447f88fe 0x347e02c814c9a3b 0x147263bc26718ed 0x25f42914d2192fa))) (q (q (w 0x349664283089a47 0xce2693c33d08d5 0x323c2904d29878a 0xd4601e8350991f) (w 0x34ae3c589b50881 0x15aa696c0550425 0x323c697c3d707a6 0x34c6137830a991f)) (q (w 0x11aa699c4ef0a41 0x8b40df4d358a16 0x34e63dd86229a6f 0x34ee18d80ef0891) (w 0x15fa69ec5ef13d5 0x19cc2be8a27944e 0xfb41b64d3f8c22 0x1f0a6a1c5751a83)))))) (q (q (q (q (q (w 0x4341584d45927e 0x352620885389a8f 0x241e2e08639120d 0x18c26a5c5f90fb9) (w 0x2240b14d4d8d36 0xbf411182fe9a9f 0xbfe34c89ce85fb 0x273e2d1863913a5)) (q (w 0x116a4e1c4271385 0x155447049d3898a 0x354e35685e29aa3 0x35561898b1d1a71) (w 0x2f626abc6ad0bd1 0x2c4262ac40d18aa 0x17cc5c74d598b46 0x26d42234b8f8bda))) (q (q (w 0x19642a685ef0f16 0x350c3444659971e 0x2a3e0218a8e9a87 0x147a6adc3431465) (w 0x17bc2314d5d91ae 0x168c66e865a9abf 0x358648e846299bb 0x16842a64d638a3a)) (q (w 0x187c6a285209acb 0x1ec0b14d678812 0x35a620785ea80f7 0x1d1a6b5c4eb1ac5) (w 0xdb26b6c279081e 0x11c46b7c46f07d6 0x15aa6b8c6150872 0x19ea6b9c5c30682)))) (q (q (q (w 0xbe42788d758b82 0x17a435785229aef 0x35ee18989b29af3 0x75a6bec13702c1) (w 0x196a6bfc02b0ab2 0x1040b14d8196c6 0x17bc6b14d8382ba 0xcac5f04d85949e)) (q (w 0x2cc4394831e97c3 0x2a1e543865a9b0f 0x2c9c0eb4d89881e 0x26026c6c2b31b17) (w 0x19e41ed85c90c82 0x234447e84610cf6 0x2df65be88aa9b1f 0x326c8c6130c5d))) (q (q (w 0x2442bf4d938216 0x150c2ae40918afa 0x10c42384d958b12 0x3666082800c9b2f) (w 0x366e4c186651319 0x14725f0cbe108b5 0x150c0484a6994d2 0x19d26cec6130b12)) (q (w 0x4bc35a4d9f8b8e 0xf841f14da18252 0x23f446885c7067e 0xf8e496856a87c3) (w 0xe42496c53f15a5 0xc342294ad386ba 0x369621884529b47 0x35fa6d3c6111841))))) (q (q (q (q (w 0xc4c4d34d7f964e 0xca42294da98a7e 0x36b60318bae9b57 0x2cce46889c51665) (w 0x19c26d7c3f70bd1 0x2e4c2224db1898a 0x36d618984489b67 0x36626dbc53f0a9d)) (q (w 0x235c32d4117822e 0x127c2d48c149b33 0x32c6658830a982b 0x187a6dccb9d0c45) (w 0x150c3074dbb9912 0x32ee65d87129b7b 0x36fe229802908a9 0x11026e0c23b05d5))) (q (q (w 0xa345554dc39262 0x1122555c2b70562 0x2cea6e2c0eb093a 0xcac22d4dc789d2) (w 0x32242a64dc98232 0x36e42324c898c42 0x17341ac857c9b97 0x36e42304dcd8c2e)) (q (w 0xae40e482b69b9f 0x27e04f88e49ba3 0x374e28284110a65 0x1eea6eac61b1945) (w 0xa626e1c6231b86 0x186c2384dd781ee 0x376e11c81d29bb3 0x11624a8c61b12a1)))) (q (q (q (w 0xca422b4ddd8ab6 0x3786269866e9bbf 0x1592686cd0b1a19 0xafc4ab4de38652) (w 0x2836506878c9bcb 0x14e26f3c69b13b1 0x2bdc3c64de9882a 0x11bc1f584709bd7)) (q (w 0x37be30a846e9bdb 0xac26e2c9331b89 0x133c4c64df1857a 0x369e34a8da69be7) (w 0x115a6fac58f1519 0x15426fbc4550786 0x1dd26fcc7110f12 0x233a6fdca9713e2))) (q (q (w 0x14346f74dfd86c6 0x24c43ba8a969bff 0xd742c7899c9c03 0x3816392878c9c07) (w 0x116a703c5891519 0x18443164e098986 0x3362706c6991c17 0x13c2374cd980ce)) (q (w 0xf142dd4e0f88d6 0x18542188e0e9c23 0x7ac1f785d89c27 0x2ad270ac5830afa) (w 0x2674238846d07ce 0x10c02686150732 0x2edc70a846c8087 0x18541b48583009a))))))) (q (q (q (q (q (q (w 0x38562e782fa956b 0x385e2a688c30bc5 0x274c2ff85550c59 0x301c3464e1991e2) (w 0x386e3088c078d12 0x314a70ec1ef00a5 0x43c4cb4e1f8862 0xe5a711c4311c43)) (q (w 0x18147074e2586c2 0x6043364e278bf6 0x38ae5da86709c53 0xe4a716c4170a65) (w 0x116a717c417064a 0x38ce08a8e318652 0x257e239895f074d 0x257a71ac43508a9))) (q (q (w 0x1dc09b835f1c5e 0x38de11e85bc9c5f 0x158271cc4351bbd 0x14044e44e3b8a86) (w 0x140c32484889393 0xf9c1f4868e9c7b 0x114c30286689c7f 0xe4a720c3bb077e)) (q (w 0x10342f44e438106 0x8ec2de4e4584f2 0x392621b8e0e9c8f 0x1c7a725c5910c65) (w 0x9d42f44e4d945e 0x39463ea865a9c9f 0x185468380430b05 0x19ea021c58f06ba)))) (q (q (q (w 0x150c0214e539242 0x395e04687809cab 0x159272cc10f1319 0xbbc1824e5b8356) (w 0x1dc1f383929cbb 0x147272fc13708da 0xdb42354e6189d6 0x399608a898c9cc7)) (q (w 0x7f2733c3291b49 0x10dc2374e6983b6 0x15846ed855c9cd7 0x40c71c4ddb8c12) (w 0x39be03b81609cdb 0x3292738c6950c61 0x17e2652c54d0916 0x9cc0ff4e73852a))) (q (q (w 0x39de26284529ceb 0x39e6262869711e5 0x57a73dc1150565 0x144273ec0210052) (w 0x9e462445118746 0x4041594c498c4e 0x395c0af4e7f8392 0x8de11b81d29caf)) (q (w 0xa82740c07f0725 0x186c236846f06d2 0x3a0e12985d88543 0x3a160e4828b055d) (w 0xcea53cc34914f1 0x15f2743c02908a2 0x7d41bf4e898c2e 0xe7a0facbdb0686))))) (q (q (q (q (w 0x32da745c3b908f2 0x9240f04cb78c36 0x3222746c56b0ade 0x298c66b4c898b46) (w 0x3e435a4cd7844a 0x126c58e4e8f81ca 0x10d408480d69d23 0x12e421b89c881af)) (q (w 0x3a4e20b83a69393 0xb341124e958822 0x3a5e33686690476 0xa9606582a50521) (w 0x34d23b8c7710531 0x27ca69ac619086e 0x130c4ad49f38c72 0x8b6116865a92b7))) (q (q (w 0x3a6612f83f30bad 0x23544cf822d052d 0x118c48888ba845b 0x22ee27e82f91b72) (w 0x1d72488cca10291 0x128c527475d884e 0x335666a81489943 0x232603383431191)) (q (w 0x36e605d8183016d 0x2442600c11d1801 0xc4c2a84e9b824a 0x188c648814e9d3b) (w 0x22ee09688ba9923 0x118a74fc2ef1379 0x1840a7495592aa 0x3a8e2628e649d43)))) (q (q (q (w 0x297a752c60d0565 0x7cc1634ea7839a 0x3aa62188dde858f 0x260a651c5431945) (w 0x137c5aa4eab857a 0x184434c862e9d5b 0x1e863d086f49d5f 0x39ea758c2bd0c61)) (q (w 0x23d2759c6330c02 0xfb41b54eb58936 0x160a75cc57f1d6f 0x157275dc1e906c2) (w 0x8f42dd4ebd877e 0x12646324ebf879a 0x3b0e266866c9d83 0x56a3d5c0d90f55))) (q (q (w 0xf9c29d4ec5811a 0x3b261d684b29d8f 0x329c1e985ef14ad 0x3b2e2838534994f) (w 0x1efa715c4c91c55 0x2d745aa4ecd8862 0x38de1e68e3696bb 0x37ba743c3c31d0d)) (q (w 0x18447384def8862 0x24630980909ce3 0x39026ffc4311bfd 0xae473f4e41877a) (w 0x3ace15e8eb29cff 0x313a6b8c00b1ae1 0x1a5c6024c4f8c86 0x330630c8cc0980b)))))) (q (q (q (q (q (w 0x16ba666c61b1999 0x9c458b45af8452 0xf8627c83e0962f 0x1612659c6171965) (w 0x39fa2c0c5810bfa 0x10d46704585851a 0x313e34a8c4e99c3 0x34121f0c3fb07c1)) (q (w 0x2daa73fc3970052 0x12641cf4b6b818e 0x14fc5334ecf891a 0x31660738c5894cf) (w 0x19c464e86051bb9 0x46c17084d30cda 0x8e470884589bbb 0x264c64e86710c0a))) (q (q (w 0x3b46269811b05c2 0x28de5b78a371011 0x64a5b7ce730889 0x3b563388ed39d7e) (w 0x28d276bc1bd0535 0x240ba4ed98d2e 0x5d65f981d70322 0x3b6e32284c11325)) (q (w 0x1cf43c481f50aa1 0x2afc3a88757138a 0x19c276ec53f084e 0x35fc73d4edf878a) (w 0x18c42ff8601174e 0x14ea6bfc2bd022a 0x3a3c7674ee1883a 0x3b9655f84451dc7)))) (q (q (q (w 0x3b9e217812908c9 0x37e414d4ee98686 0x52447388b69bf3 0x195c5608b5691cf) (w 0xce2775c5f10bee 0x15aa2acc02b0ab2 0x3bbe29f8eed8686 0x3bc625c84c9074d)) (q (w 0x351a779c03303c1 0x4a42314d478572 0x3bde1a48a389deb 0x3be645b84610252) (w 0x153277dc34308c9 0x3bf62f983110b4a 0x24c42528ae70881 0x1b2c07d4ae791aa))) (q (q (w 0xae40ae40fb9662 0x1ee088807a8d97 0x3bfe09a810102b9 0x362e08a8d8b1cf5) (w 0x3c0627884eb1115 0x183a781c5cf0b01 0x2972340c6810cfa 0x36046db4a5594aa)) (q (w 0x185c5b085869b03 0x3b1e763853496c3 0x19ba782c6951469 0x9242f44f07899a) (w 0x17bc6cf42418482 0x104428485369b3f 0x17a4115879a9e13 0x24845aa4f0b8bc6))))) (q (q (q (q (w 0x134028846c9243 0x104022846c9e1b 0x25ce4b9867a9e1f 0x153c1da85a71301) (w 0xd745b44f118aa2 0xcac7404f138c36 0x1c0398a3a9d03 0x18fc27986749477)) (q (w 0x4b427a84629e2b 0x3c6639a83529e2f 0x3c6e27984f91301 0x233278ec3070fad) (w 0x10541d34f1f850a 0x16d433444158836 0x182422c4f2191c2 0x3c96096814c9e47))) (q (q (w 0x3c9e29083ad0a39 0x216a794c3f91301 0x1fb2795c6330c26 0x2c1c54a4f2d810e) (w 0x1db2797c2f909e2 0x3cce7648f318e12 0x6640cd80370d69 0x5e6079817901c2)) (q (w 0x5ac0cc80370335 0x5e476480e51d1e 0xe7c37f86db0ed2 0x14742908f2707ae) (w 0x1c8c49f871b0dc6 0x5ae2c58ca2806f 0x22d433d80370609 0x13c433c8641184a)))) (q (q (q (w 0x78201bcf2f05f2 0x3f435981798dde 0xd1c2b741998182 0x166c04682188337) (w 0xdc66887e48db7 0x2cc4362403785f2 0x782612c06d0dc7 0x3c12651c7030dda)) (q (w 0x218442f8cd18c22 0x3cd620485e89e5f 0x3cde270848d1a29 0x228a79cc07502c1) (w 0xde279dc6110c26 0x3b7a79ec3f9067e 0x6cc14d43c38786 0x2b242f8864c9dbf))) (q (q (w 0x8f411d81929e7f 0x2de65bc854c9e83 0x3d0e09b8f0f02b5 0x4dc7868f0f1255) (w 0x1bfc3b484ac9257 0x4b4473447b88f6 0x87c11182e4895b 0x7a41b485828ed3)) (q (w 0x30407d4f0d8c36 0x139c2708b1281f7 0x12a407b89f49e8b 0x14ca4fac8d5133e) (w 0x28e27a3c3c9077e 0x44c22d4f49861e 0x4b42314f4b8656 0x7fa7a7c4fd1e9b)))))))) (q (q (q (q (q (q (q (w 0x1442be4f518366 0x1cc41a94f538afe 0x31c0b147319626 0x103c6914f5582c2) (w 0x3d6631c88de9eaf 0x398a7adc61516e1 0x3d7630a8e130862 0x18d27afc5ab1301)) (q (w 0x28342a74f618b2a 0x3b761898edc941b 0xa7a7b1c34306f1 0x3d9e5f68f658036) (w 0x3c627b4c6170d15 0x29c42af4f198d6a 0xa4064800c94e3 0x3dae2188e768193))) (q (q (w 0x3db626284311b7d 0x2df2667c067199d 0x1b8c0354b7d8686 0x18ec249865280d7) (w 0x1aac2ed8eee8dc7 0x3dc630082ae9edf 0x2df27b9c06703fd 0x26025bec8d1138a)) (q (w 0x1e3c5e44f758b8a 0x18e432a4f7794f6 0x3dee08a82b09ef3 0x1dcc2f689c51dd9) (w 0x170420485211242 0x9c44c04f7d89d2 0x3e062d38db69eff 0x1dd27c1c8d11df5)))) (q (q (q (w 0x1bba7c2ca970f0a 0x3e267468f878d66 0x15327c5c48b152d 0x17cc7764f8d8f12) (w 0x13a428c4f8f9156 0x235452e4f918812 0x27327c9c6390f22 0x2c941bc4f9581e2)) (q (w 0x126c7c24f978a9a 0x143c70d4f858626 0x169c2d289809f33 0x1b4e369830a9f37) (w 0x2d52560cac1157d 0x3e4c62d4a2b9456 0x17cc3c98eec9f27 0x17045aa8a2b0fbe))) (q (q (w 0x6cc14b47938686 0xc2c50e81fe9f3b 0x3e7e1898444943b 0x15326aac49b1aa9) (w 0xa5a69bc5511a6e 0x646554fa1850a 0x1ad439683209957 0xc4c2498cd29f47)) (q (w 0x3e96563856e99a7 0x3e9e0d7826b03fd 0x32fa7d4c0df0295 0x19c1c14fab85e6) (w 0x3ebe20e85329f5b 0x2b127d8c2750bd5 0x123c6134fb3885e 0x19527dac51d0a42))))) (q (q (q (q (w 0x18e45aa4fb78c7a 0x14fc1898c889f73 0x3eee1dc85e29913 0x26027dec4990a45) (w 0x168c2f14fbf84d2 0x3f0e35186889f83 0x3f1617b82f30e09 0x1ae27e3cb8911bd)) (q (w 0x43436546b98232 0x3f2613987488d97 0x2d547e5c5ed0ad9 0xff47674fcd8b82) (w 0x3f46270839e9f9f 0x3f4e123824b0ad9 0x2a0a60dc3131835 0x2b127eacdd70bee))) (q (q (w 0xf542f44fd781f2 0xec07d4fd987be 0x3f7609689109fb7 0x11927efc6971841) (w 0x3f866d086b5069e 0x323256ac4cd15a9 0x315a646cef90692 0x3f8e27c846107b6)) (q (w 0x109c5628c8d1625 0x12c2646c9c511a2 0x532258c7090eda 0x27aa384c12f00ae) (w 0x2c4a3b6c4930c76 0x3c9c28e83d3091a 0x3f96213852108c2 0x1cd41cf8cd306a5)))) (q (q (q (w 0x1840ff43538d6a 0x3fa601e81fa9fcf 0x3fae33786370ce9 0x17aa7f6c015029d) (w 0x6cc14f4fef84f2 0xa2635982889fe3 0x3fce76783d30a41 0x3f727fac1b9053d)) (q (w 0x23f454e4ff781e2 0x3fee28183a69ff3 0x3ff618a833f1471 0x3d424a84a71471) (w 0x4400b81fe9473 0x207c34b89d8802f 0x178a7ffc64310ae 0xa7a800c3d307b6))) (q (q (w 0x18fc1cf5003835a 0x401633d867907b6 0x150635a83530a81 0x2c4a803c26d0e0d) (w 0x20a2804c4a50926 0x2082805c88d099a 0x1c0a806c867099a 0xc04807c2f105ea)) (q (w 0x404680783048603 0x110c22283b31b0d 0x40561da865aa027 0x110423080191fb5) (w 0x1eec3dc893111a2 0x3f6e213861f1742 0x3ff618783451ff9 0xe7c23281331d1d)))))) (q (q (q (q (q (w 0x394213830f1ffa 0x3fa280bc4fb09ea 0x3fa60998465006a 0x8da80cc3b50bd5) (w 0x406e2b182378046 0x40666139019073d 0x15b280ec13308c9 0xa1c142901f958e)) (q (w 0x133429a50218bea 0x3e480b8beca047 0x3a3c27d839ea02f 0xd1402d837ea04b) (w 0x2fb41a2901ca04f 0x38c51c40018002 0x28e62da81d281c7 0x17ac122c2450b95))) (q (q (w 0x38c2224bed8bc6 0x19a420b85baa03b 0x1a5c32189250a62 0x40ae2e08e4ea053) (w 0xa24377821b03c1 0x243c2b6834f0d66 0x14fc4e287b30a7e 0x1eec46a865a83c3)) (q (w 0xde210dc5a30c3e 0x3bea144c3d907aa 0x2ec43a1502d922e 0xa2c5fb502f8392) (w 0x3c440350318c02 0x1c1281ac8452067 0x3a3281bcc791962 0x90c182503981fa)))) (q (q (q (w 0x217a81bd0370e92 0xd4232503b8cb6 0x37c6d0814d0d6a 0x40bc42c503d884e) (w 0x17c414b502f90be 0x40f41d5839ea07f 0x23443e286d91a46 0x24c422080190f72)) (q (w 0x270c213861f0f76 0xe7c81e8806a083 0x24c4220801909f6 0x23443e286d90f76) (w 0x270c213861f0f72 0x169c2f544f589ea 0x86c817504384e2 0x270c06c8c731066))) (q (q (w 0x24c4220830d11aa 0x86e213861f0f76 0x40da817c0870fdd 0x86c42f50378d66) (w 0x31cc4cd84f48437 0x235480a821b0526 0x187c3dd89310882 0x163471d421b884e)) (q (w 0x86e10d885e89eb 0x15942b5858d10b5 0x405c42c83d907be 0x17b414b81ab0a96) (w 0x168432b876d0be2 0x31cc41988452076 0x234446a87c515ee 0xc3422187b9138a))))) (q (q (q (q (w 0x187c3dd89310882 0x40ea10dc4270436 0x110446a821b076a 0x109c30f87bb1262) (w 0x40f41cf421b90be 0xf660cf8aee876b 0x212640780f11091 0x270a71dd03f0cad)) (q (w 0x1384820501781b2 0x3ffc10d503b89ce 0x1eec498844301d6 0x201c81d84270c4a) (w 0x31cc419503b90c2 0x41161a28464a083 0x4941c9833d1b95 0x2bbc814815f0a56))) (q (q (w 0x215c4308ae5011a 0x14ae15c830d084e 0x13ac10d84df01b2 0x270c81d85472082) (w 0x372e29f85509387 0x270e21389c31b85 0x411e0e490310565 0x266c42c8697202e)) (q (w 0x31cc430883310ae 0x137c27589c30526 0x20124e1d03b0436 0x201640e880101ee) (w 0x207642580f11021 0x1eec49890350885 0x212e21389c30c4a 0x19bc04d809d0b75)))) (q (q (q (w 0x67c811409b8326 0x3dc34b881f2047 0x110c26f884510ae 0x270c31287bb1262) (w 0x13ac10d884b084e 0x20e434b90228437 0x86e10d88609097 0x206a4e1ca631235)) (q (w 0x3bc81e484b9096 0x1b6446883b4a047 0x3f743e287b901de 0x13ec10d84790c4a) (w 0x86c2528807076b 0x354c3e0503b90be 0x129c1da4d538b42 0x86c81d88071ffe))) (q (q (w 0x13ac42b43b589d6 0x21645488cbca077 0x14ca65ecdd1056e 0x32f281ec19f07ee) (w 0x216265ecdd115ca 0x3c0c2e5858d1f82 0xb7458a8aeb047e 0x2bbc81e8cbd05ae)) (q (w 0x216c19e819f021a 0x109c09284651df6 0x20cc0868aef10a2 0x23443dd88c118e6) (w 0x187c3e086ad0f72 0x2f6442c42d7833e 0x1d43f6800d0b0a 0xb5c0ac8081010e))))))) (q (q (q (q (q (q (w 0x214430f87c10d5a 0x207c086819f15de 0xb5e63988331336 0x3e5a2e5c1c909e9) (w 0xb5a577c3430a7e 0x12a42528bfb0f46 0x40ec26f848b09f6 0x214216bc21b076a)) (q (w 0x21640d5875d2052 0x1e8e34b90470566 0x83c1d3824f1c7d 0x93e71e81e5077e) (w 0xab40bf800d0a62 0x32f6080811102aa 0x4cc29f80e3134d 0x1e8c42c852b0356))) (q (q (w 0x13ec21390470566 0x40c47ff8c731066 0xb645fb861710b6 0x137c10d848b12c6) (w 0x1d412740e38d2e 0x32f400681710a6e 0x38c0808111055a 0xb645208bf70bfe)) (q (w 0x1a5c4b181770cd2 0x266c42f86431ffe 0x122c26f8c731066 0x40ec1da84eb0436) (w 0x2340af40e385ae 0xb5e34b89c2849f 0x522071c0e31089 0x152c00043b5825a)))) (q (q (q (w 0x8a417a89808003 0xa7c3a489bd050a 0x187c3e28af71bae 0x3fdc071452b81ee) (w 0x13ec29547a3900e 0x270e0cf881e8a57 0x33c0698e3d074d 0xe6409f899d0822)) (q (w 0x216c0468ec50b26 0xcf41a2834f10a2 0x4094017813308ca 0x34e213845d01b2) (w 0x6c32a80010d69 0xa6414f85f1050e 0x13ec1cf80d3088a 0x11e42458427094a))) (q (q (w 0x235449887c515ee 0x18943dc88d10f76 0x38c81d87a31386 0x663988330436) (w 0x442f86970a69 0x1e8c4e1848b09be 0x14aa000c21b2076 0x425380e308f2)) (q (w 0x117478040018436 0x6000886081a7 0xadc30381c90135 0x111204dc2e10562) (w 0x109c8118da11fda 0x24fc23088071fe6 0x1f0c36c893111a2 0x2e843e287bb0f72))))) (q (q (q (q (w 0x42138d210c3e 0x4fe1f6868881c7 0x308435283ef0a1d 0x1b2c0ce87cc8437) (w 0x20cc40f8125108a 0x187c3e1893f18e6 0x38c690849d1742 0x3d9422240e38002)) (q (w 0x3f946138ac51d1e 0x1f1457b89f70262 0x1f0c49f87bb1262 0x1ee446884610076) (w 0x12345d084270c3e 0x38e00080e31a42 0x1a92295cb51100d 0x290433646cb8b9e))) (q (q (w 0x2e8409688068f47 0xefc1ca47cd8002 0x30407a9036997b 0x235449884270886) (w 0x187c3e287250f76 0x24c40a084431fb6 0x2344230803b0f76 0x2e84213861f0f72)) (q (w 0x5642068f2c9a43 0x214440f8383033e 0x3ec0088833049e 0xec0a080d9087e) (w 0x494639899b0952 0x173c2c6857c81f7 0x216c5d88b150c2e 0x207c1a181c91ba2)))) (q (q (q (w 0xcf4127885115ca 0x207a796cc731066 0x3ec2228f2d021a 0x49463984271336) (w 0x1eec49888570952 0x234423087c31562 0x2e84213861f0f72 0x158207dc8451a42)) (q (w 0x72442d8bb10b1a 0xc344288ae50686 0x234422084611a43 0x187c3dd87b91262) (w 0x31cc4cd824f084e 0x2e848209017024a 0x3cb642280010f9a 0x40727b2c76508c1))) (q (q (w 0x2344230833f1a42 0x1eec3dc81331262 0x217c7ff88510c3e 0x4948208427049e) (w 0x38c07d8f2d1742 0x31cc3e6899b0002 0x14c19e8dce849f 0x1d40f2820f04a2)) (q (w 0x258c1568a41001a 0x93c080811110be 0x266c8208ba1024a 0x215c2458c73084e) (w 0x38c3e680fb1e5a 0x3ff480e40fb8002 0x93e24a8427067e 0x404a07dc0fb1089)))))) (q (q (q (q (q (w 0x152c8094d218036 0xa1c00d8ffd0caa 0xa6414f84450be2 0x215a6e7c76d084e) (w 0x16fc7224f2d81c6 0x3ff480484409f83 0x403a7edc427067e 0x9be3a4830504de)) (q (w 0x20d43f5819f140d 0x68c3f44a079036 0x3b1442847e9833e 0x4941378a070fd2) (w 0x8a41854a0781b2 0x2b147ed8a069fcb 0x1db46e780e501f2 0x1c9463984270eb2))) (q (q (w 0x235449887c515ee 0x1d6601d86250f76 0x258c2c181e714c5 0x185c266858d0a86) (w 0x2eac12d80ba8edb 0xb8c57585cf04f6 0xfdc76a82db14c6 0x1a43f680870706)) (q (w 0x1db4572826f0282 0x1a5c266834310b6 0x31cc42f881f10a2 0x1f0c55887c50e4a) (w 0x3dc06c833d0c4a 0x3e435486c7158a 0x20cc4e18ec501ca 0x3643ac812518e6)))) (q (q (q (w 0x2344230803b01ee 0x2e8421386250f72 0x3ec79687cd0002 0x1c1413380ae84df) (w 0x3fd403783d307ba 0x2b1480986c71626 0xa7c00d86a90d66 0x375c24a824f050a)) (q (w 0xec40d87eb0262 0x109c22284430766 0x404c7fa901080df 0xa7c7fe801b158a) (w 0x270c6eb8495050e 0xec3e28af70e4a 0x24c421384450886 0xe9a133c6250f76))) (q (q (w 0x212c41a8509171a 0x1e7c12243dd8d2e 0xdcc35485e30bd6 0x11dc1ee8343062a) (w 0x23cc2d090010962 0x122c01d87c10d5a 0x9bc22284430766 0x210434b87bb1262)) (q (w 0x2344230875918e6 0x2e8421386250f72 0x38c07d87cd0002 0x10741c940e39e5a) (w 0x93c03788350112 0x31cc09880e302ee 0x1f143648af70282 0xc34221803b067a))))) (q (q (q (q (w 0x99c3dd8931088a 0x1ee4468846104de 0x45d084270c4a 0x1be07d8f2d0f9a) (w 0x3c2429a8b8d1ff5 0x38e42f88510d2e 0x91621384430916 0x207c572876d10b5)) (q (w 0x9141b8834310be 0x9162138445067a 0x12541438ffd01c5 0x99c03782451bae) (w 0x11843ac87c515ee 0x45d087b911a2 0x110c2458f2d0f9a 0x24c4213826f088a))) (q (q (w 0x607d86250f76 0x17a2037c49d1061 0x443040e38b8a 0x36841e9839e8003) (w 0x3bc2908c391e4e 0x181c4b740fb89d2 0xac404d81c30142 0x26e45982b70326)) (q (w 0x1ad2050c3151e91 0x19da122c0df01de 0xc41bf424f8b92 0x1ee4468834508ca) (w 0x852133c7c31562 0x1792137c1e90b1a 0x2b1480443dd8b92 0x111422080e501f2)))) (q (q (q (w 0x65c880008eb3 0xf623b6cf390019 0x3ae42c143d9821a 0x2ddc2bf47cd8b22) (w 0x57241ac5910b06 0x38dc016484b833e 0x1abc2f4496f8aca 0x281e09786b29387)) (q (w 0x24fc45b80fb08c1 0x2f7207dc4270eca 0x12746894ba1825a 0x2dca5d5c4271b8e) (w 0x18c62a4b738c72 0x1a6448a4c558626 0x246e34a891a9a27 0x1d943ca87e31f99))) (q (q (w 0x1a6c7614dcf8ec6 0x17b429e8ac29d73 0x1d4c62d456f8ade 0x2b0e2c88d908ea7) (w 0x2972761c1c514bd 0x2b045ef4905920a 0x106c1d34ac18952 0x38067008abe9d8b)) (q (w 0x3b56213902d157d 0x2e625c4c5c11711 0x16d41124b9985c2 0x297e52f82249e13) (w 0x297a796c00110b9 0x9345208e85175a 0x1a4252fc2150432 0x67c42582b31b06)))))))))) (q (q (q (q (q (w 0x2b0440f4691821a 0x109c22e86911d0b 0x3caa79cc2ff10c2 0x58c092820d0eba) (w 0x6ac0cf810d1096 0x217c4288f391d0a 0x3a1617f842710c2 0x3e323aac755157d)) (q (w 0x2afc3aa87570bda 0x3a1479647558b46 0x215c24d87549d0b 0x109c42f885115ca) (w 0x1d52742ce850a8e 0x1d56189849b084e 0x3ce604080750019 0x2c54112828b1a8d))) (q (q (w 0x380624e8e009e93 0x126c18685a113c5 0x2ec442b85610abe 0x21642cb81c90d22) (w 0x3cb4086842708ba 0xa2c6e046919d0a 0x37445d882b30abe 0x15ba4f1c1c90b2e)) (q (w 0x85442d81db0686 0x1d4403a89c504de 0x3640888b57001a 0x7242c284a913c6) (w 0x214442c881f0b2e 0x2dcc44e426f884e 0x1a44137456f9052 0x1ada137ce851e5a)))) (q (q (q (w 0x3ce42cb82570bfa 0x3a14137889b0b0a 0xcec1cd426f9e5a 0xf661ec869e8d23) (w 0x93473f805103e1 0x166c36d82150566 0x37943098601011a 0xe841f286908db7)) (q (w 0x14fc42d46919a0a 0x14bc1cd830d134e 0x184434f8613084e 0x15be30884270ade) (w 0x269c297830d0735 0x22845d5853f1126 0x15bc417889b1152 0x13c72b816101b2))) (q (q (w 0x71c682869106de 0x1adc1ec86db0356 0x180430886130c6a 0x166c6f2808d0bfa) (w 0x109c22e843d04de 0x3df442b426f9e5a 0x20aa1ecc85110b6 0x380442b452f9c02)) (q (w 0x1e0a2b7c851103e 0x386c2a684df14ee 0x238433483a10b42 0x122c24e88310d2a) (w 0x176c2a646b7884e 0x1e244f1ceef06f2 0x1d443ab89c50e7a 0x14fc1a186b7157e))))) (q (q (q (q (w 0x1ade21383130a5e 0x35345cc84270add 0x111253bc2b30c02 0x2b943a9c3430ea6) (w 0x2dce213885110b6 0xe8c1df85130a61 0x370647086690742 0x278a6e8c34318b5)) (q (w 0x2ff44f1c53f0686 0x1e245b98f3b10e2 0x1d443ab89c50e7a 0x184c6e0848b0886) (w 0x1a6c17f8d4d0bf6 0x325b9c42708ba 0x164412b4e7f83d2 0xf62777c3d91d0b))) (q (q (w 0x223a777ceef0c26 0x1cf43c489e30a5e 0x11143a88757138a 0x3982297c4270626) (w 0x127422189310eea 0x109c297882110ce 0x14be5cc8e8501b2 0x184c43886b71129)) (q (w 0x3bbc29785fb0c22 0x2e6453b80d916e6 0x1ade39287b08a5f 0x1aaa297c52f10b1) (w 0x14fc1a18551164a 0x94c03a821693c7 0x79c305857f0f9a 0x15bc1708f491a8e)))) (q (q (q (w 0x10244f1885b0b22 0x11744288ae510ae 0x2e6a3e6cd4d084e 0x2d124d2cb95134a) (w 0x34ac2a849e3989e 0x363c3d3904294ef 0x3e42592c7831182 0x1f32499cabf1266)) (q (w 0x9bc29781c30356 0x6645ed4b459e5a 0x154407a8783138a 0x207c29f8da90eba) (w 0x7cc189842710b6 0xb8479686130356 0x9bc4b58a41047e 0x9bc2978b4510a2))) (q (q (w 0x2eac4334b459e5a 0x223a5cac8711042 0x36a479d882b1756 0x18445ca8613084e) (w 0x3640868b730f9a 0x14bc0e181ab168a 0x295a297cf2d04de 0x21623e6cf91123a)) (q (w 0x72452f452f8a5e 0x165c2c28f39123b 0x14be1378f2d0a5e 0xc343d28daf0735) (w 0x316c2e089a7138a 0x161644788950a7e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(2,25389360799403214108672004),(11,1333091880732368901),(27,8523620405),(33,9187519004480523280552),(36,13825794191),(53,21761550277852453192908804),(55,9371648620262064889941),(61,6789217058628868120709),(72,9187550532977523703905),(74,703177750485981506974804770833),(77,5131994380167460923530758541516948),(79,544759511306622050728527675525),(80,27203967239142594794635270),(86,3579091736498750930966),(98,12544200348019135275027),(100,108312298430598),(105,139644487065687),(106,12081062043),(107,959366236768223379),(113,1657381293090275375),(125,1062190940680720776838831611925),(126,1612345298024325127),(139,99516339626118),(157,14362542231),(158,38387195225429859092643878),(159,77380661420849020725223623),(163,1950072384023330824),(181,9076870067985376272585),(183,9224371956933029240979),(186,37887460549781589250162963966414004372),(188,1819479540909793286),(191,102265387180181),(197,8412530502476195242009),(204,7261357683375770661288368354271236),(205,13208332681418627137543),(234,1878069772278399068),(240,562166743111646164186920217567748776148996),(250,7261914757906635710466344683380773),(251,176473294159880),(269,633902378470275643323539177662),(270,216057927548972),(278,15385147558008279416877),(283,98967322140813),(288,202315508604967),(290,1842018978516606982),(295,1720444884831682607),(298,105014636109975),(299,1121531562716209305),(307,13909236889829459394567),(311,76169115852785214676459605),(324,1477232909882040388),(327,9335160511064274591891),(336,1040453574142902404),(337,1261037034399662085),(338,102266997989525),(355,136351858229289),(357,15385134030717125541914),(360,8523301086745796616327),(361,1108009767241474203),(363,9408979012007419560093),(367,9445872477612233072813),(371,1135011022027194523),(372,138551150149788),(374,187468410421256),(382,2080959),(383,140204444491960),(384,217724777529388),(387,29058646064),(395,12101519016052702380037),(403,8560226111637156855941),(424,12027664488512367419431),(425,462804790268966318773661319349645105741828),(445,3407920),(463,224306412503116),(474,153937466564628),(481,1153060606586691772),(492,1035951073020338263),(494,1657394489108856879),(496,1860056470931497033),(497,1544795152240623686),(522,123709689569425),(541,2793593),(551,71636714075510014758789289),(566,122060220711062),(569,1013428127551529110),(573,29017651143494064922656795),(575,9224480046622755741874),(579,18858098736),(598,423386199433093140),(600,37480242601799905253621788),(622,5192920848324896149781944565596316),(634,1040457421158686884),(648,1144037465621381325),(661,85772108210197),(663,60453080197795035405279317),(672,462804790268961367013504177828545509244932),(684,1049450876786745509),(695,8265042150716038881362),(699,2693440830086247030804),(700,1927609368179417180),(704,1071984270166769830),(706,190086559270241185030261632590045570766022195607273492),(726,15385147562958699274317),(727,14021128846212858257453),(741,1040457421158785193),(764,1878068121400131634),(806,562996686222671901),(812,940872212773703600151911235604),(815,180871340670984),(831,1157563659545469103),(832,9482775003198496850098),(835,71637304344289428509073540),(839,1153061708313116862),(840,70126110207823037634510980),(850,9445881522749001547966),(851,3449113),(852,216055242866692),(853,12101519022650443767878),(854,3481969),(855,3023201),(856,213858904293420),(857,222652312633348),(858,224851335888900),(859,3023169),(860,1031445275242373253),(861,3579082725450735730696),(862,4612140932572992053284),(863,3506217),(864,176478864670768),(865,2891817),(868,3547409),(869,77380661434359820211175599),(870,1585336894333083677),(873,26389956952072),(875,3514649),(876,3547417),(877,5050884556047664928423045651267737),(878,3416349),(879,169333045501972),(880,3547421),(881,1711436585126027349),(883,3252517),(886,3252519),(888,3350823),(891,436899746289336328),(892,163279154626568),(894,3547433),(895,213861052039244),(896,216060075294796),(897,217707194990636),(898,222105241501740),(899,224854020571180),(900,1261055727171215367),(902,1927609366165757972),(903,1391681010508931092),(906,14056905428455328612372),(907,222657145061452),(908,4422080338314117699579800034803847),(914,3547457),(915,3219805),(917,3252549),(920,30830929165428868883472390),(921,3318087),(925,3023177),(926,3481929),(927,1121531562716111001),(929,114856402490096809503858780),(930,114856402431550014348230781),(931,486442092244631600),(932,991280),(933,13134568224770857803817),(934,1878056574514536489),(935,959377234770149510),(937,2576121065840441993767195458961428),(938,4612140935321905438793),(940,841837008782237374678699515910),(942,31133566489239492302766102),(944,3449175),(946,3514711),(948,103915929854108),(949,9335065928324669931654),(950,55616823422429918951260292),(952,93089243672388033121927172),(957,53332622934064),(958,93089243672388034531328006),(960,68915560935102388437680265),(962,15385147562959034818628),(963,3449189),(964,3481957),(967,2941225),(969,4686022490507923087433),(970,3481959),(973,37480722248671019093557292),(976,1337628469735735332),(977,9445872513898734067886),(981,120960573808661),(982,136904701681848),(985,1860053722890649650),(986,68726255165481),(987,1445724206037114900),(990,3121529),(991,1139534415078768788),(995,562996686222655517),(996,1148541615004664012),(998,38386973855493775927353414),(999,140202833862860),(1004,2621567),(1005,9445872513899875238061),(1012,1013398437112283152),(1026,810733705034899477),(1038,8412526029114077519893),(1050,628948804666082730350394810534),(1060,8264952076524132671509),(1061,8301863581822666064020),(1109,12618036868861838114889),(1110,12618036870511105556559),(1111,563000536660877332),(1112,2892057),(1113,6936804533563372576901),(1114,1720444885033271358),(1115,1540282755446382614),(1116,114860497212369227316109380),(1117,69827109249049),(1118,69823140833611887920095368),(1119,110511187443849),(1120,3416421),(1121,3023205),(1122,1265563178176659478),(1123,3468379737509561810952),(1124,3800466176181677662233),(1125,1540284404713701401),(1126,1387155418031472665),(1127,1148536116574019782),(1128,3383639),(1129,2810185),(1130,3416445),(1131,3121505),(1132,4612235516962065334364),(1133,1130506872711053460),(1134,1071984270166614182),(1135,1720444884832018494),(1136,9445872513899271258316),(1137,1153061708313116883),(1138,66498963579883003948712076),(1139,3468379745755899019284),(1140,1265563178176757782),(1141,1540282755446104086),(1142,959353042293014660),(1143,3579091736498281168918),(1144,9445872506202152935572),(1145,1153061709319864540),(1146,1531274456680013844),(1147,1148541614467727510),(1148,99516071190662),(1149,3578997151558109700116),(1150,3383679),(1151,3137917),(1152,69827377725527),(1153,968391031363379333),(1154,202868284932197),(1155,4686036004056188289104),(1156,1387154318519672857),(1157,1148557009912430812),(1158,1153060609405583580),(1159,1612349146651205702),(1160,66522131382292),(1161,990909030104211609),(1162,1153058407294894249),(1163,2810197),(1164,3121473),(1165,1148557009912299708),(1166,76473118411300978417803400),(1167,4686022494356415168604),(1168,4686022490508124471376),(1169,1544781406935744532),(1170,9408979012007419617453),(1171,1148557009912512744),(1172,3449141),(1173,8191322753158112985223),(1174,1603350193733673028),(1175,107606942186582415551791124),(1176,3416405),(1177,314467298934514588510870716489),(1178,8596867351469420511256),(1179,8707894651363880632489),(1180,3448953),(1181,1544788004811014224),(1182,74357498236005668642955430),(1183,3514721),(1184,2892097),(1185,176478126587984),(1186,436900846270660656),(1187,2629941),(1188,20737146928),(1189,1932097572764876880),(1190,1724931989905834064),(1191,1873550777609060432),(1192,1040449725517078678),(1193,3449173),(1194,115465033918161135642271766),(1195,1121531560635859113),(1196,29319919527918515213860884),(1197,1013427028241260745),(1198,1153061709319864508),(1199,8302003219252859027591),(1200,3137857),(1201,1148557008301686972),(1202,572025879065829414),(1203,279252317176627220),(1204,837769048171552933),(1205,1112492474403037332),(1206,990909029768831124),(1207,623991905946860888497117528197),(1208,911230263721344474257608540208),(1209,4685968442363652587568),(1210,84122639433780),(1211,1603349094087557156),(1212,1153060608666992819),(1213,3514653),(1214,2891897),(1215,226505905651792),(1216,3320765255823988736044),(1217,140754200223928),(1218,846777897163399315),(1219,959370087072440467),(1220,959366236432547972),(1221,968384434159108228),(1222,120960709206164),(1223,228704928890960),(1224,9445872501804441968788),(1225,9445872513898734067869),(1226,21476401200),(1227,1139527817807241364),(1228,121510330744989),(1229,101715093651496),(1230,1044947826982305928),(1231,3416373),(1232,101716168220792),(1233,25692699239112873404039188),(1234,42540427780268103842932283846404227140),(1235,30528992889958886600376340),(1236,3579060210201847570461),(1237,959379434061930643),(1238,3579082725447514095624),(1239,25703202864),(1240,29140413972516),(1241,3579082728199984545812),(1242,3514709),(1243,1148557009912398008),(1244,9445854497302006636713),(1245,3449209),(1246,991294),(1247,8449437547607555735699),(1248,8120680465),(1249,194071184932912),(1250,3383655),(1251,1720444882952871998),(1252,1139534415481462938),(1253,139103053660317),(1254,1878047778421514260),(1255,4686036005155565453360),(1256,1148557008301629628),(1257,1139534415078654100),(1258,70126220762169645747732615),(1259,136904701452472),(1260,9445872513899069612189),(1261,981901830849675412),(1262,38386973832974678278848541),(1263,572025879065509936),(1264,968358042658717828),(1265,9408979025202096079020),(1266,10478313637148706897932),(1267,3121461),(1268,15200572027033648439366),(1269,68727665008732),(1270,117110136283270),(1271,55528894308372),(1272,229256563826780),(1273,1711437685778554909),(1274,1878069769794920477),(1275,193520556761168),(1276,959379434061930644),(1277,169330361147412),(1278,37782916814591228576940105),(1279,1878069770264682516),(1280,959350843269759108),(1281,117108257235078),(1282,29140413972500),(1283,14942254526617757040644),(1284,2621481),(1285,136901614051380),(1286,32644723813277031559643172),(1287,26389956968468),(1288,136901613223960),(1289,900789750972735529),(1290,69827377725502),(1291,2531625),(1292,2621457),(1293,7416419867934143488133),(1294,26391030824968),(1295,138554371514540),(1296,8560320698775009566884),(1297,229251731570708),(1298,83023128215684),(1299,616568497283720817802066059390),(1300,3137879),(1301,38387896242240905932324934),(1302,21475876912),(1303,3449161),(1304,3579091732649990455304),(1305,3579091732649990471688),(1306,9445881522749001547998),(1307,900803498021822473),(1308,76473302878739515617616004),(1309,564564738657337360201624461447),(1310,9298203974172413624516),(1311,76171071437359852419358856),(1312,139100905971886),(1313,3449129),(1314,230903952162896),(1315,180876173099088),(1316,436900845800964164),(1317,235851754487888),(1318,229256563998812),(1319,563017030140936284),(1320,563017030140919888),(1321,178676679950412),(1322,14021128846213328445476),(1323,12618144956902162448454),(1324,2793801),(1325,9335097462319832735940),(1326,208915598884965),(1328,28186763312),(1329,139100905914525),(1330,140754200363223),(1331,13134545706772720951337),(1332,4686022487209388245054),(1333,69827176439888),(1334,1603340847750471748),(1335,15385071001765033975876),(1336,71335183677961894102401192),(1337,4685909894469455069254),(1338,118211795779732),(1339,30528992921485734199197732),(1340,103367843513969610435764303),(1341,10920927384338698674214),(1342,3579091739247999860806),(1343,1711437685778645084),(1344,9335160511064878760114),(1345,12544222866021097578525),(1346,841869352861222924863956205588),(1347,563009333559525456),(1348,4686036000207494938697),(1349,101716101103669),(1350,140754200363239),(1351,9076843046387410083975),(1352,15301845101),(1353,563017030140674077),(1354,34088417640468),(1355,193520556802121),(1356,85768417288277),(1357,21475344425),(1358,210015244730455),(1359,140204578291884),(1360,176480005865580),(1361,68727664902192),(1362,162730472685576),(1363,3578997151558109806600),(1364,117112149426308),(1365,7268863942938726662278),(1366,1603340847750209572),(1367,208915598884909),(1368,3514697),(1369,2695465),(1370,75264192600716641195188359),(1371,68727664844848),(1372,68727664844841),(1373,12101424440460527869977),(1374,193520556818449),(1375,12544240884268099321929),(1376,38388006913693200796950557),(1377,1153058409308160169),(1378,218254266122244),(1379,31131979875570177766735876),(1380,4612235505416387600413),(1381,10920801280799883444249),(1382,1531274456545517588),(1383,1711436586065633372),(1384,109413085282471),(1385,8560329699926614810820),(1386,77380587521246997182128276),(1387,1026930674592751688),(1388,1261030437330010129),(1389,1108007568553975958),(1390,12101392913613734617113),(1391,12819218605),(1392,563000536660877337),(1393,153941761531924),(1394,125357748035653),(1395,15385147574503101579341),(1396,1612349146651058246),(1397,1040433780048076967),(1398,436899747228958790),(1399,32644797613785568374235204),(1400,9187383865151929393300),(1401,1477234008990990344),(1402,12101501001654193168409),(1403,3547445),(1404,1067469673342738564),(1405,563003285439946777),(1406,3579082725450735730756),(1407,810716658913681433),(1408,1477234008990990404),(1409,141304224751742),(1410,3579051196404717559828),(1411,1720444882952634419),(1412,9408965512754617892927),(1413,4612235508165166907412),(1414,37783433354950489835978772),(1415,1711436585126035539),(1416,14021128846213328445508),(1417,217709342736460),(1418,103915996954781),(1419,8389361709),(1420,2531609),(1421,208915598639187),(1422,1878069770264944708),(1423,3726679202636424093766),(1424,3394583752915957219336),(1425,851279296895164548),(1426,59319375428013835603689782201798983742),(1427,828761849185280148),(1428,1333121018595975206),(1429,11363577184513824161817),(1430,12544222866021097775172),(1431,21475344401),(1432,213856219611140),(1433,15237506057473788264470),(1434,3481897),(1435,1771072098453726330888),(1436,279249566853939220),(1437,1585320401457291293),(1438,15975263202941212065817),(1439,1261048031395127301),(1440,3394583760612538630164),(1441,3506224),(1443,8560320698775009263749),(1444,139103053717710),(1445,1044945627622998097),(1446,53332488618032),(1447,21475172369),(1448,85767611424789),(1449,37783433323421443952320532),(1450,1720444884832018526),(1451,12544348966810663755796),(1452,2878034374362090676251),(1453,25692699239097478362071048),(1454,1616862093402497118),(1455,1121523316177813670),(1456,77077544414117043620905126),(1457,3121509),(1458,4612235513112969158692),(1459,9076811512392852299974),(1460,1108009218089869510),(1461,1108003719121903763),(1462,2810153),(1463,8458606640825314068308624958464037),(1464,1121531562515046584),(1466,9445746390018416705693),(1467,139654017376430),(1468,32644723813290777401393160),(1469,66497856833789775383339156),(1470,15237474527328594370598),(1471,1121531562649264312),(1472,486428896494166033),(1473,226506777952304),(1474,6789217068524942598277),(1475,196270208417840),(1476,1612358493842235462),(1477,9445746396615486808224),(1478,9445872500153832251552),(1479,37782916805584029322084372),(1480,1040505),(1481,1535786853340037188),(1483,9445746396066401747101),(1484,9334881263145278742681),(1486,3088727),(1487,544987237797478422),(1488,572025877991931929),(1489,1035944471051493460),(1490,1035945576267300947),(1491,959382182505652377),(1492,4686036004055449993264),(1493,4685909891720541347860),(1494,1022420481855627428),(1495,1477220814515478536),(1496,1022418282630906004),(1497,968391031027835033),(1498,9445800442560800989344),(1499,1148541614467629206),(1500,8449626707038779580580),(1501,12101424440460393652241),(1502,1711436586065502237),(1503,1135011021691650204),(1504,1711436585125978141),(1505,8449437547608159715461),(1506,572017632124321840),(1507,572013783833624624),(1508,1612349146651205670),(1509,4612231000717047078932),(1510,8560329696077853819015),(1511,14362534021),(1512,69825901346864),(1513,69825901289520),(1514,1657394489109307440),(1515,572025877991956509),(1516,1657393389127671825),(1517,13208332683068834390054),(1518,572025877991931926),(1519,208915733127260),(1520,66498779297098099254927508),(1521,6051198665896525602885),(1522,12544348966810663952413),(1523,1720444885033402430),(1524,210015244755031),(1525,8523817008),(1526,111234678988720772987093070),(1527,69827377684528),(1528,1130533264211607716),(1529,125355601207437),(1530,959350843269857414),(1531,9445881522749001416890),(1532,119998505593084561550655492),(1533,222657480679500),(1534,9371972920119111884869),(1535,2080831),(1536,7859141737249454235781),(1537,633901773896644841369205645522),(1538,9408979013657022865618),(1539,77380661420849021262217422),(1540,14315051745353585434628),(1541,68726255525929),(1542,15385147562959034818596),(1543,3136320334185749331972),(1544,1477234008990973960),(1545,3579051200253008257049),(1546,68725986926665),(1547,1950085029682249736),(1548,77380587633836983369572437),(1549,1032498819066746063026261762121),(1550,130307430383781),(1551,77380587620352029118365877),(1552,9445881522749001416894),(1553,202326179414064),(1554,21762140573662811898560516),(1555,224306882363473),(1556,1139540462862303411),(1557,1261023840260128773),(1558,193520556802139),(1559,9445881521099733065823),(1560,3023129),(1561,1841985993033531396),(1562,1842126184926879752),(1563,23690469424),(1564,1585336894333083733),(1565,9445881522747390746814),(1566,193520556793941),(1567,153937332346899),(1568,130307430523052),(1569,1148540514956067020),(1570,1044947826981871749),(1571,3547184),(1572,991249),(1573,1139527817807437981),(1574,7674777890300112208007),(1575,1148557009912176828),(1576,1148536116574019785),(1577,1139527817807634633),(1578,4612140928723895656465),(1579,1720444885033402462),(1580,1823973793681547270),(1581,1612358492500041798),(1582,193520556802127),(1583,911213333151293993680575471624),(1584,99135643833552435346219033),(1585,62871559003799854209179781),(1586,193520556802125),(1587,1788082989398564889),(1588,1585335794821406800),(1589,208915733127269),(1590,3579073718800229974060),(1591,1878069770869022805),(1592,3547177),(1593,991273),(1594,120960574963733),(1595,21475221521),(1596,208915598639163),(1597,9408965508355497582782),(1598,1040453574143418569),(1599,25390246441303524251942918),(1600,3121200),(1601,15385147566807594008644),(1602,1612345298225864751),(1603,1261054627659587589),(1604,4612231010613927256137),(1605,841829755485587614731245502468),(1606,562163585951735069095566423387526620299268),(1607,13209454080476299665487),(1608,66522131365896),(1609,66522131382280),(1610,11953868506667541897220),(1611,1603340847884836932),(1612,1603336998922854436),(1613,2515249074903823188992562502352900),(1614,77380587498732848476881044),(1615,210015244501051),(1616,563017030140936221),(1617,2140029502325107515398),(1618,881490688558824548731148017732),(1619,945892588104301574292467490895),(1620,1711436586065633325),(1621,25389988096791959916683270),(1622,120960708673620),(1623,2621499),(1624,1711543788650594349),(1625,631425591586668718407550746814),(1626,10920927381589449711621),(1627,1040449725718405270),(1628,138545243889705),(1629,169876224393236),(1630,71637415024765417651994760),(1631,1720444884026376251),(1632,77380661434351023514378446),(1633,871594416043331936725246484505),(1634,1044945627757215825),(1635,8412674679794329354372),(1636,194065480204296),(1637,2302000),(1638,636378257774015593834987724966),(1639,2693503884329522348057),(1640,1148557009912447198),(1641,12544348975607361216585),(1642,34086538362900),(1643,9335115471767049961629),(1644,13245091034087286947865),(1645,139105066926284),(1646,563005485335937092),(1647,8560329699926614810760),(1648,1026937826452086931),(1649,9076798001593969737874),(1650,1477288984572379144),(1651,572025878663118940),(1652,68727664902206),(1653,1824027674583752780),(1654,1148557009912430780),(1655,959382182505652371),(1656,1657393389127729200),(1657,77078245480477032680317118),(1658,1585335794821480533),(1659,1585335794821480477),(1660,9076798001593969074199),(1661,154487894032464),(1662,3579091732646768836616),(1663,138544975421525),(1664,1878060425020194884),(1665,981902929958609095),(1666,70126110207819738898301060),(1667,74357498236005667501834374),(1668,8560293666731079549064),(1669,1044949476249747589),(1670,70126110207823587592184006),(1671,139644889735209),(1672,69826371108912),(1673,9408960997607635091625),(1674,3579091739247865643028),(1675,235851754487900),(1676,69826371133488),(1677,7674750867053080666247),(1678,139654017458350),(1679,1261048029516054535),(1680,56494218272293882079912856748747276294),(1681,66526963794000),(1682,13209309965288424849455),(1683,1108007568553951303),(1684,1067478469435760772),(1686,8560081976655523119113),(1687,1612345298024800335),(1688,21475205137),(1689,193520556703823),(1690,140202431144134),(1691,881501563282706316697627066372),(1692,3407993),(1693,12544240884268098854917),(1694,68727597662291),(1695,9408961004756541432034),(1696,1076486768202145926),(1697,5192928283521803745930055792517254),(1698,3088737),(1700,9445746397715132653728),(1701,1724945734069534770),(1702,1139547611433017528),(1703,7416419867933875011729),(1704,633901773896644844117984641221),(1705,207273847537744),(1706,4612231009514147192905),(1707,233653603532848),(1708,1711563579859968068),(1709,31133418946813199999639560),(1710,1715924790651093072),(1711,1540298698834763798),(1712,1589822351347433494),(1713,3579091739247999860758),(1714,1603411766250586180),(1715,66526963810377),(1716,1657384043010195473),(1717,436899747228958742),(1718,59380138213393),(1719,609136020496080754009288392838),(1720,9187514494832574906515),(1721,1612345298024783945),(1722,1720444883556876350),(1723,210015244574817),(1724,495449291499372592),(1725,30528956027997586645917716),(1726,7932928701997742358663),(1727,77380439983340797851664537),(1728,4612172463818771496996),(1729,828750302635262087),(1730,4612122919274464075798),(1731,30225949719762040749342724),(1732,563009333559525393),(1733,564565040003244952883033219204),(1734,68915560935102388437680260),(1735,8376949631491195938415345142317100),(1736,1153058409375654072),(1737,707149264137109638),(1738,1121526065091354820),(1739,1108003720128938134),(1740,194072191795292),(1741,76473745537565033214967956),(1742,1121527164602982497),(1743,1720444882952806479),(1744,1842020078028251140),(1745,120960574963781),(1746,120960709206212),(1747,1148557009912316094),(1748,31133566480230643780583444),(1749,1031445275242807497),(1750,1477220814515544081),(1752,9445872506202488479932),(1753,32644723813297375276466196),(1754,12544240884268099248148),(1755,1603340847884836900),(1756,62870636581021727692275848),(1757,2924665),(1758,9224480049372071608498),(1759,120960574963845),(1760,633902076238838756264248049878),(1761,544986138151632964),(1762,13023838211936606199833),(1763,12987079838376353505309),(1764,990909029500035205),(1765,1603338098971279396),(1766,9408884439714182586569),(1767,1544804498089426982),(1768,13208440770560342548553),(1769,8302025743298712903840),(1770,8781695141208057897161),(1771,1387155418031472669),(1772,1040449725517054102),(1773,70126147096801536703266948),(1774,9445872502353392214173),(1775,1031441426750709908),(1776,9335178530960543547549),(1777,8707908163812835532964),(1778,1121531560635736217),(1779,9335178538108174377117),(1780,9445746397715132317841),(1781,2924853),(1782,1108003719927685270),(1783,1121518367436087446),(1784,9187325324955051303060),(1785,1139528917520588948),(1786,140754200355017),(1787,117112082899092),(1788,30528992813381748808515604),(1789,563005485268828233),(1790,1148544913002610895),(1791,9408960992110882447510),(1792,3726679198787932069917),(1793,9187518998432538239112),(1794,2924865),(1795,140754200355045),(1796,1013427027905642644),(1797,140754603155688),(1798,140204444549345),(1799,1108007568553951367),(1800,130307430326444),(1801,1121518367436087431),(1802,1148549312122708154),(1803,4058770140507771895876),(1804,5192923331458787924176897119510676),(1805,77380661420850670529659086),(1806,569512266319569475458969960583),(1807,1139528917520589001),(1808,1139527817807241369),(1809,1139528917520195737),(1810,8560329692229227577479),(1811,138003609215111),(1812,77380587633858428141805723),(1813,9445872500153832145056),(1814,8302034753246612496544),(1815,8449622213886123122823),(1816,1031445275242733716),(1817,8449599694788474871961),(1818,120960574455955),(1819,16913375373),(1820,1031441426146295955),(1821,14020912673430140526628),(1822,9408852908469007302810),(1823,1153061706366836926),(1824,1153060607123661005),(1825,7674750867053080682629),(1826,202317522083857),(1827,138554371571901),(1828,1108007568822427783),(1829,1121531562649125033),(1830,2695489),(1831,202317522141225),(1832,235303877836892),(1833,4685968444013859700798),(1834,9187519006129790722216),(1835,564561413225786108994502443156),(1836,990910129816969369),(1837,1062977070777794597),(1838,2621631),(1839,64987400661665223802036359),(1840,193520556802135),(1841,609136020754357694537387278470),(1842,990910129817165977),(1843,1031445275377049801),(1844,1333157302144147464),(1845,1108007568822427798),(1846,1031441426146336915),(1847,7416419867933875028103),(1848,140204713124024),(1849,126035018141776923609833493),(1850,1333088032106094600),(1851,1139534415078768836),(1852,1148557009039925461),(1853,7859141737249454194841),(1854,887310291930628229),(1855,1040424433863508100),(1856,7859249834636969386117),(1857,139654017433777),(1859,125359158239381),(1860,9408911461862038323398),(1861,1837528577726980174),(1862,108209708004949294739423238),(1863,1842018980395655174),(1864,1878069770600489028),(1865,1013429776953229513),(1866,123709689569481),(1867,9445872513898734149806),(1868,16040902799),(1869,83021248274452),(1870,13134536697925339783204),(1871,1564793),(1872,1261030437329993745),(1873,9335065929424987136153),(1874,950360688592978068),(1875,9335097462319832539309),(1876,1031442526463664276),(1877,1153058408234393753),(1878,1720497661725851751),(1879,1148554809748234424),(1880,1153058410314768537),(1881,9187523500931043066009),(1882,12544348973408069525524),(1883,1076477972109123718),(1884,9335178538108174434461),(1885,74357498236005667703169159),(1886,8560320698774741164228),(1887,15906668685),(1888,193520556744781),(1889,9335097462319832473769),(1890,1013429776953229457),(1891,1153045214430617760),(1892,105181121517887267174752284),(1893,9445881507354093740192),(1894,1139534415213011092),(1895,1837521980522930254),(1896,9445872501803636400285),(1897,71637267518359673010102420),(1898,31133566511758590756855830),(1899,11363649242107861958661),(1900,9408979023553500029150),(1901,1153060607526084765),(1902,31133566511758590756855849),(1903,11363649242107862130708),(1904,9445746396615218036881),(1905,29319882602901320300142598),(1906,56494238584414953737772551930726752262),(1907,1540278906014343187),(1908,12618036865012607426579),(1909,4612100396325772959764),(1910,13208364209366475923529),(1912,139103322218702),(1913,1324083581899038729),(1914,12617996332616565071891),(1915,255042852133805447216663412740),(1916,465523393665058907057361380230751223595012),(1917,12618036865013211799574),(1918,1603336998251765833),(1919,7932928713543084351635),(1920,139652338819167),(1921,9408884439712303276198),(1922,9408979025203304448222),(1923,9335178530961348853917),(1924,1139541013222080686),(1925,911161349673182041492402323532),(1926,8560329705974398263431),(1927,122060220211335),(1928,881443836964103230413219414052),(1929,1040455223679312073),(1930,1720444884026613847),(1931,1540281106178916377),(1932,30830486416546749686530052),(1933,38386900045993434027507756),(1934,25568985136),(1935,1387155418434150425),(1936,9445872513898734256301),(1937,1022438075987951764),(1938,153937466564616),(1939,193520556818509),(1940,240187571441019956135555612716),(1941,136904768421990),(1942,16643711061),(1943,1121527163998158972),(1944,191870819483724),(1945,307037240588872628475169177628),(1946,1657385142522028080),(1947,3579078225700204462100),(1949,136905774579814),(1950,12101501009351378804804),(1951,562997787881807901),(1952,8744747577974843482260),(1953,8191322730618124664967),(1954,1783478785128718412),(1955,1067476821644779680),(1957,990909029500002437),(1958,1540282755446358041),(1959,1540300897388216345),(1960,10920927384338698674184),(1961,9076870068535266394247),(1962,828750302635253896),(1963,66526963793937),(1964,1720444885033345086),(1965,1121522215726686392),(1966,75264118773201901591314632),(1967,37782953658532082909397038),(1968,1153058409174081720),(1969,12101528030949210136644),(1970,1932095923027591238),(1971,6247229773136280542348547071582228),(1972,9445881521099197178046),(1973,1139534415213011140),(1974,1139534415213011077),(1975,7261914759720098289922675789340742),(1976,1112492474403037348),(1977,10920801280799883427865),(1978,33551491928951996283306028),(1979,33249260523574189116170278),(1980,208915733127276),(1981,7859159753297432559769),(1982,572013784035156041),(1983,3320765255823988760622),(1984,1603338098971090980),(1985,15237474523479968129046),(1986,563005485268770889),(1987,162179173105668),(1988,886396201584064465941450244100),(1989,193528878342217),(1991,108211478923908318638039113),(1992,12987079838376689066057),(1993,572025879065829446),(1994,1878047778421514265),(1995,32644723813294625893433412),(1996,5192928283521914412884799887425742),(1997,4021845121114304888878),(1998,1387164214124494889),(1999,12544240880419607224340),(2000,169328750534692),(2001,30226244885681618611650564),(2002,7261357683376656186071449692422148),(2003,1333121018059104264),(2004,10330559500991047294984),(2005,210015244632123),(2006,12101424440460393652249),(2007,8302034753246343725201),(2008,202317387923497),(2009,1787976886391980036),(2010,1837662170403053662),(2011,208915598770235),(2012,1720444885033345118),(2013,1657385142253649997),(2014,1585320400853270605),(2015,3320765255823988760620),(2016,202326179127313),(2017,631425591586668726654827495646),(2018,222109872152620),(2019,115465624213971494951764030),(2020,8120508433),(2021,1612356293946564646),(2022,14094924830806597419046),(2023,1837521980522930257),(2024,15052980065543490486348),(2025,1612345298024652847),(2026,12545173132139743846429),(2027,14647097629632178044934),(2028,202316515500080),(2030,66526292156436),(2031,9408979023552627589310),(2032,1012738319093439253095324467204),(2033,115465033918169381509677135),(2034,21475205157),(2035,10920688686960572833809),(2036,103374078441400680801665031),(2037,945862663279975253389777682526),(2039,202317387923473),(2040,1387164214124421140),(2042,1387164214124453908),(2044,227057674960983),(2045,1148541615004565708),(2046,27204041057644087159070738),(2048,202317387915335),(2049,1387137825308483604),(2050,123324527485173324740878398),(2051,1842004136720449577),(2052,1783494178157273166),(2053,9335079443514820132892),(2054,9335047906772287815708),(2055,26575626284),(2058,1711436584052170821),(2060,123324010841229073163264048),(2061,71335072983970160288530573),(2063,7261375016049396473581712483434500),(2064,886398317388639677134995267588),(2067,12101455965657785245703),(2068,631425893006363295082123698357),(2069,1657394488773574697),(2071,7379458821942680289296),(2073,83568588398613),(2074,98966247743509),(2076,108209708004949294739423255),(2077,15033163863),(2079,169333045501988),(2080,1376377),(2082,12617964804669790404615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12743ca8c5b1055 0x109c52b8a730ec6 0x1dd41fb897094bf 0x1d5c498839b0d5a) (w 0x12744d38443061a 0x297c45188310a7e 0x161634d84270b0a 0x227444689dd1051)) (q (w 0x36408682ad0b0a 0x13c10b8e5704c2 0x1a4419e836f00a2 0x1a6c0d581c71a0a) (w 0x184448e86350db6 0x2344eb85fb0c02 0x9bc297859b1bca 0x3cb4213845d087a))) (q (q (w 0x217c7c9885a84df 0x214442d8343055b 0x109c18987528a5f 0x14be29788588b0b) (w 0x8460f3827b0421 0x22cc0828e7f1069 0x84458a82b7175a 0x315456087ed103e)) (q (w 0x19cc42f8851100e 0x14bc13784270b22 0x1112108c8591e5a 0x23444da8efb0286) (w 0x15345bc87830f16 0x2a4442d853f0686 0x21844038eaf0b22 0x109c42f885115ca)))) (q (q (q (w 0x3cb410888590a5f 0x1024577421184de 0x2b9442b8a9110b6 0x2164348c85f10a2) (w 0x3cb410886330b22 0x1d5c3c48d588423 0xc4c22289b50faa 0x161445046db884e)) (q (w 0x184442886db1152 0x180415980d90c26 0x84642c8f2d0422 0x1114122812f2089) (w 0x23441f089b5073e 0x129424987830f16 0x14bc54886bd0aa6 0xc4c213885f100e))) (q (q (w 0x8440d5826f1e5a 0x51c3b3452f90a2 0x14be2978858828f 0x1e0c25284931919) (w 0x29dc09780c101de 0x14fc3ae8da90aa2 0xc4c213880710b6 0x30642f86130356)) (q (w 0x30431985910d21 0x9bc29782111e5a 0x2692060c85910a2 0x84606c852b05c2) (w 0x1d5c4e2873d1edd 0x8446d984450ea2 0x2b0c42d853f0686 0x84618984270d36))))) (q (q (q (q (w 0x3df442d85911e55 0x84442b8e7110c2 0x14be3098e4a8423 0x30413782111e59) (w 0x287a060c85910a2 0xa457c42118476 0xacc2c2c5610abe 0x18cc348c5fd0c02)) (q (w 0x10f406085970392 0x1e0c6db40c19e5a 0x3bc15981e10356 0x78621380d901be) (w 0x1e404280bf0019 0xc3418d8397158a 0x7845868db32012 0x170419e834f0692))) (q (q (w 0x2a44156853f0c72 0x7cc42f885910c2 0x9bc2cd880710b6 0x180448a869b084e) (w 0x30468989d712ae 0x352c65f41e19e5a 0xe8419d88bc855b 0x16041298e831a3a)) (q (w 0x1e40f482d106c2 0x184434a89b88d7b 0x1d4e13788068db7 0xac415b828b12d1) (w 0x3f4245ecb15106b 0x22b47f08cf51d82 0x303442d875f0eea 0x86410b81ab03ce)))) (q (q (q (w 0x37c07788bd04f6 0x25a621380d90a56 0x110c4b8c9b51ca1 0x35b43f6808b12d2) (w 0x217c42c849b1522 0x1d4c42b859b084e 0x3cb413780c103c2 0xff41a480ac92d3)) (q (w 0x5e47e649a589ce 0xbc35e86b310b6 0x261445e800d047e 0x10f429582e11166) (w 0x364339859b03e6 0x13a407d87e30f2e 0x5e606f80ef10ae 0x3a3235ec59b0d79))) (q (q (w 0x3b3c1ca86f1067a 0x1484647830d07ee 0x24c43ca8773088a 0x1bc63af876311a2) (w 0x1d440dd8fc51b1d 0x1c5c18d8445134e 0x12643788a791df2 0x14fc2138f3709d2)) (q (w 0x1e435e885b1a2a 0x22cc4c2800d005e 0x21645d5881f05c2 0x166c0f98427087a) (w 0x5e442b84e90ce6 0x25a42cd86db10c2 0x30413781e10ea6 0xc9472341799e5a)))))) (q (q (q (q (q (w 0x3dc42b081bb8abe 0x7242cd89570bfa 0x1af62d48f5e83c3 0x5e479681e10181) (w 0x1d4e34d89148de3 0x207a45ec9bf0019 0x361a082c00d020a 0x5f422480970126)) (q (w 0x1dd409786e11262 0x13a46e38d630efe 0x127421388610fda 0x4140bb8121017e) (w 0x215c45e80d9087a 0x2140458753100e 0x1bc448e86db00f2 0xdc42cd81790a8e))) (q (q (w 0x24e1378f2d0182 0x30625d84cb074d 0x15e2082cb930881 0x110408289b50bda) (w 0x1adc18441218b46 0x24e049884482f3 0x3cf2137c5ed1e21 0x11022bcc3e10e6e)) (q (w 0xaec42e46f1994a 0x1792049c0010126 0x18b21ebc5eb07ae 0xcdc51e48bd8b36) (w 0x24e0498844923b 0x39f24b4cf830d9d 0xc4c08249b9979e 0x1d7c4988b6e820b)))) (q (q (q (w 0xc4c2138efb0eba 0xa542a8475d8a7e 0x24c446085f9088a 0xd1407285408aa3) (w 0x1194222854d2002 0x23444a987870d5a 0x6f43e587d10fa6 0xc4c5b28a5d0eba)) (q (w 0x109c2d189fd094a 0x40041a283528a83 0x26d43d38efb08ca 0x1e0c3c588c111a2) (w 0x36cc2a680e501f2 0x27f425285410bda 0xd4e2d184270626 0x15065f284a912e1))) (q (q (w 0x2bc4092835310e1 0x2a74418819f1096 0x23f421385a30a82 0xd4e0498a5d0f96) (w 0x11821eec26907b9 0x1dc478d89810696 0x218414c828507ba 0x1c547fa8493037a)) (q (w 0xd4c06c88af16a6 0x1f4c57b88d10d5a 0x168c52e87d70f96 0x21821a5c093084e) (w 0xdba1a5c34b0c72 0xd4e1cb839b07ca 0x15922a0cda1073d 0x17e62cc81cb065a))))) (q (q (q (q (w 0x2fec38ac8eb0531 0x9c4382899f11a2 0xbc417a86d10d9e 0x4b466a8149141e) (w 0x1ea2475cae1094a 0x109c5ee49299252 0x277643089bf824a 0x67c07f810b0ed9)) (q (w 0x18e4564881f1096 0x201a3b6c093057e 0x2184213876d1742 0x217c796869913ba) (w 0x212e2fe85608edb 0x4824eec76d0d45 0x1ce435541218626 0x287e27584ac93fb))) (q (q (w 0x215a52fc8d306f1 0x9340f8476d8eda 0x29de01b8860849b 0x4c431d8ffd1d21) (w 0x35ac5278a7d0eea 0x214453cc4eb19ea 0x3794560c49b084e 0x201c0498a770c22)) (q (w 0x2774049876d15f6 0x38dc0c9476d90be 0x1294249898093bb 0x2bbe2cb86329593) (w 0x24ee204893b1155 0x5660ac8af1205d 0xd0c45585ed07c5 0x170427483e38f26)))) (q (q (q (w 0x2d16207852295f3 0x118419f8ffd0eb1 0x1f7c24989310ec2 0x240409881330fba) (w 0x1d665ee8be909fa 0x1b4a480cac5201d 0x21625a9c06304f2 0xafc31a85970696)) (q (w 0xd2e4038f2d0eda 0x201c79682bf05fd 0x23aa1a5c85f0696 0xd2c04988eb81e2) (w 0x1d54428434b90be 0xafc48a475590ae 0x1d545b2c807122b 0x18ba3aacf2d0eda))) (q (q (w 0xafc3088b6f8b2e 0x215c4038a7710b2 0x1d540498f2d0eda 0x1d5457d88568eab) (w 0xd2e42f834b0126 0x1d56408891510d1 0x1d563aa85970c69 0x3b923b6c34f1ded)) (q (w 0x2dce79e86ab068a 0x8925c9c6c10605 0x3f125cac27d04f6 0x9e46b44b9b8d66) (w 0xb5e26682d69743 0x2f1a5eec2f91ae9 0x13f42564bc784f2 0x2734690829e97cb))))))) (q (q (q (q (q (q (w 0x215a606c99f1262 0xd2c7968c8d8d36 0x2af2652c093006e 0x341620782791386) (w 0xd2c34a8ca510c1 0x100c2584ca59e5a 0x1d4439b83790882 0xf8e2e083e29a27)) (q (w 0x348615f8ac310b5 0xa4c21383e3206a 0x13f40498ca51e5a 0x151c2fd8dc09a57) (w 0x1d543188867201a 0x34ac40382bf122a 0x32941a58f2d08ba 0x24c07880f70ce6))) (q (q (w 0x3cb46528d208eab 0x2be6213875515f2 0x22dc3b287e31aed 0x1fbc0ce8159024a) (w 0x208443585c11a0a 0xafc48a8ac315f2 0x3dc06c8ca51e5a 0x201c3aa84fd0126)) (q (w 0x21420acc09301e2 0x3484403475596ca 0x109c27e83e317ca 0x24560ac8ca51e5a) (w 0xbcc17b82711945 0x1d540ac8be49587 0x5667968ca5122a 0x18dc49888c10de1)))) (q (q (q (w 0x109c77d875d0ebe 0x1bc23aac53f0626 0x24c446085510c6e 0x243c2e281988aa3) (w 0x1d542a8879117b6 0xd0c21383130a7e 0x176c487419981f2 0x154439c87910d56)) (q (w 0x176e189853f1b66 0x1acc3c886ef2071 0x6f42a88129025e 0x36a4189853f0eaa) (w 0x15461a180f1084e 0x3cec316859110b5 0x21640cc85da8de3 0x201c30882bf16de))) (q (q (w 0xd0c0f9842710c2 0x165c31641998de2 0x21842a8861110b2 0x24c0f986f10332) (w 0x564652834b1e5a 0xe841d18f988333 0x184445e434b91c2 0x19b22a8c86110a2)) (q (w 0x6642a845db94c6 0x5660ac8ca51e5a 0x6662f186af0a41 0x268a2a8c1ab1509) (w 0x18b2357c1b30626 0x37d442846f18b1e 0x2eba3aec85b0eab 0x102c5dd48bd80ca))))) (q (q (q (q (w 0x21442ca88588817 0x268e2fa856a922b 0x190c34583ef1841 0x24ce21389328d17) (w 0xadc6f8855712f1 0xe9423e8e1a8aaf 0x19b42ab810d09b2 0x162432182bd189e)) (q (w 0x25e675b8d068aaf 0x269a542c6ad1e69 0x2d7a357c6af0bea 0x11840fd833d03b6) (w 0x1c2c38888d1166a 0x6cc18986ae83f7 0x2be620e87ec8d5f 0x1df20a3c1471df5))) (q (q (w 0x16543164b65a006 0x236e5f988da96df 0x9ba5ddc3fd1935 0x19ec33c85c90b8e) (w 0x28e42b0426f993e 0x7442b04a398aba 0x1342c14bdb865a 0x327e2e7857e97e7)) (q (w 0x13d619681cb09e9 0x32964e288fd1f99 0x2560be80970129 0x327a04bcb19053d) (w 0x2c6630b822515d6 0x19b252dc32514b5 0xec78c4c9f8982 0x146e270851a9a43)))) (q (q (q (w 0x3e92583c961160d 0x34ae2fa8287050a 0x3b9266dcec719b5 0x2ac44da8f3d204e) (w 0x219a6a3c313084e 0x37d44384d4b9bea 0x35a66fa88689ab3 0x23442308d21116d)) (q (w 0x3c1426f8a9b0e36 0x356434585cd05de 0xf443098567084e 0x29ec5b68462916f) (w 0x29cc78c803d0076 0x35a46a584e904ea 0x3941d383d1116e 0x29ce2b3842701f2))) (q (q (w 0x110c53dcc710eb5 0x3fc2539c42714e6 0x2164221875b15ee 0x1ac60b4b6d884e) (w 0x28346b6878d03be 0x218467685a11b6e 0x3e442d853f04ea 0x215c0d980f101ca)) (q (w 0x28362e08d1880d7 0x348642d8c1784ea 0x21640358d7790ae 0x1c8c26f8d1680d7) (w 0x1a2c177830317ee 0x9d430882db074e 0x2db4035885710c2 0x122c26084d514e6)))))) (q (q (q (q (q (w 0x130426a8a731aee 0x6cc42c406b8916 0x1e9c61144c1853e 0x2db64f78d6894e7) (w 0x27bc44e86430695 0x305c44b434b88ba 0x2db41a589ef111a 0x143c782434b80d6)) (q (w 0x2db42e78a6296db 0x190c33688e10746 0x184c22e88b71ab2 0x22dc01b8d4a916f) (w 0x29ca45bc0e501f2 0xe8c6db8b6d1182 0x19a447085a10742 0x216c43086430c22))) (q (q (w 0x29ce13a81b308ba 0x29ca5b6c74d06f5 0x2164035834b116e 0x1ac1a588b71aee) (w 0x2234541882880d7 0x1ac2138a7b13de 0x22de07b881e8697 0x336a035c06b0696)) (q (w 0xd2e0cf8dc1171a 0x27bc42c4a739026 0x175e2eb86a494f7 0x2a0e3348bb511c1) (w 0x35644048643033e 0x1bc626686130de2 0x1334438834b1031 0x2e340cf90348697)))) (q (q (q (w 0x190c70688e10b3e 0x3c422e86f10696 0xd2e03584cd14f6 0x1bc62668a7310d5) (w 0xab2539cb871b6d 0x2b1c7e28637050a 0x29cc2d085a70cd2 0x17047bb81df0d66)) (q (w 0x21640d982750a7e 0xd2c33987550de2 0x3e4213845d099a 0x1ac53d80f101ca) (w 0x20cc53d80f7103e 0x2d4128827e80d7 0x18459b4251817a 0xab601b885684ff))) (q (q (w 0x1ae035869b1606 0xd2e37a875f1fd1 0x353a378c0371919 0x191c7844a7b833a) (w 0x16547058860970f 0x2ed62138d14971b 0x2c0c0358b8d10a1 0x16cc26a86689607)) (q (w 0x3b1c7fd853489ab 0x308e34a8e0a971b 0x1c74646cbff0605 0x336e3398427181a) (w 0x77c1a78dcf08c1 0xa1c5024d1590b6 0x109c13a8d1519b6 0x13f42a38595151a))))) (q (q (q (q (w 0x20cc0358b0310a2 0x9d4506875c940b 0x2ffc4b94cdb9066 0x13340cf853b07ee) (w 0x215c3ae881f0b82 0x18d416082750ce6 0x336c07b84fd0b2a 0x1ac50288511066)) (q (w 0xebc3cd406b9606 0x216a3aece4f0bca 0x28162df85c11b3a 0x1ae58186f100d5) (w 0x14742908da11f9d 0x1a9c49f8149190e 0x2112378c71f0e46 0x504160406b80d6))) (q (q (w 0x9d407d8b429607 0x19c67e40fb89d2 0x1ec457b84c09687 0x122c4a58712990f) (w 0x17ac2d086690982 0x1abc44e8643190e 0x13062048275084e 0xc3451c800712f1)) (q (w 0x393c3d38931088a 0x16242a18d9d0b7e 0x109c22e86130982 0x27da260c40906e2) (w 0x400a4a5c7af127e 0x12343b3879b15ee 0x24ec45585c30932 0x25e621386af0c9e)))) (q (q (q (w 0x228c35282ef1289 0x17a42df89791e76 0x9d4260894b0bd6 0x3e1c0f144c18812) (w 0x2ca40ff824100b6 0x6cc6a386fb0f5e 0x102407280f9113a 0x265435246fb84ea)) (q (w 0x1ab42f485bf190f 0x27dc3bf87790e4a 0x159c13a84090df6 0x3cf47714cdb8c26) (w 0x146467ec43f204e 0x1ea43d78a2f127e 0x336c6ce85bf1c9e 0x10fc52f4cdb8812))) (q (q (w 0x109c49d83431156 0x336c42d8a5f8812 0x5e472744c18982 0x3c146d385bf05de) (w 0x102426f80d30c22 0x2dca069c4c104ea 0x24c420484270626 0x13063bb8a2f0eea)) (q (w 0x173c1d38a63193d 0x20ec6ce84d50b9a 0x206c32189f70982 0x2602260c4091352) (w 0x9c42e1883b850a 0x17ac2f18299047e 0x2bdc35685a114c6 0x1d9c3b186690cda)))))))) (q (q (q (q (q (q (q (w 0x297c2458499091a 0x130441e893b1156 0x26a440d8643084e 0x34c42184eb0812) (w 0x13061df88e081a7 0x227241ec2c11b21 0x26a621386af1c0e 0x106c39c88bd0ffd)) (q (w 0x2ff432283a70e9a 0x381c6e0853b113a 0x20c4266819f1d8e 0x26a407880f71032) (w 0x34c1b8845d112a 0x109c3578858917b 0x67c29d49a99c0e 0x23841df903516e7))) (q (q (w 0x190c42b84cd0cd2 0x26a470380f7103e 0x19c245ec8bd01a6 0x298e531866d170e) (w 0x1df402d81df03f9 0x23d42458a63047e 0x1bf457b89312006 0x12b25c3c7670ebe)) (q (w 0x167c7064c9f89be 0xd0c5c3846099b7 0x9d421384ad1026 0x3b1c7fd8bf6895b) (w 0xb6c2668611033e 0x2e1e32184d51d72 0x3c146d3825d05ad 0x336c5c384ad09be)))) (q (q (q (w 0x12b6308837110ae 0x400c6eb83151a55 0x1d8c57b89cd0f2a 0x3a5a68ac7670ebe) (w 0x9741d083a509b2 0x137c7828da71c36 0x223c1a18d1508c2 0x190c213843d104e)) (q (w 0x1a2c2eb44d98c22 0x118448b88f48baf 0x216c74b83430916 0x184432184270bae) (w 0x2344455885a922f 0x258c24588f50ea2 0x136421389170ed2 0x345616682e4922f))) (q (q (w 0x345e32189631e42 0x122c47a83070eb5 0x386c17783a11a2e 0x9d448b84df1b4e) (w 0xc1e32184ad09b2 0x215c81a8b8719b5 0x3dc40f830706e2 0x34c45e8861060e)) (q (w 0x130433440d39066 0x12b62048b42860f 0x1d72260c2751a31 0x1d5c57b86ad2006) (w 0xf8a26cc2750eb6 0x22f6447875d89fa 0x1b4a41ec5891079 0xf8c42d46d380ce))))) (q (q (q (q (w 0x23d60cf853509be 0x26a448bc75d10b5 0x3e424d4c0d3084e 0x234c52b4b43986e) (w 0xe7c7478345204e 0x10fc24c848d0af2 0x15e613a84271686 0x169c2d2900f2009)) (q (w 0x11843a58e8f158a 0x234447e87890696 0x109c3a887571262 0x39407c83130366) (w 0xfec1f089e891a7 0x15e442b49e9867e 0x78a2bcc0d31352 0x1acc1ba86ef0482))) (q (q (w 0xd2c59481ff08c2 0x1d3437a875f0f4e 0x9d407280f9084e 0x13f40f1c3130366) (w 0x26a4069883d103a 0x78c42c46ef8ace 0x13340cf853509be 0x159c3778e07103e)) (q (w 0x78e2bc89a901ee 0x3c4213875d1025 0x109c26688f48ddf 0x15e40f186ef103e) (w 0x20cc06989a901ee 0x16fc4a58e4e81a7 0x1a5434d88951b3a 0x3cd44bc85ea83c7)))) (q (q (q (w 0x109c45587630d5a 0x228c780840904ea 0x1174357889d03c6 0x1a6c44a8409084e) (w 0x16c57941e38d2a 0x139c27080a11ffa 0x24fc67e84410a32 0x1ea43d78931145e)) (q (w 0x39420484270f4e 0x159c6ce86fa8af3 0x228c7808a5e8ddf 0x15e479a85bf0dde) (w 0x117444a827503c6 0x26020f1c6950d36 0xf84801830f1e2a 0xbdc57b89cd11fa))) (q (q (w 0x1ec43d387a505e6 0x15e613a85e912e6 0x15840d581fb053d 0x150c2c4830d06ee) (w 0x13643ee8f1483f7 0xfec0fd8445139a 0x109c357864f0af2 0x1794494829e83f7)) (q (w 0x36542b085a10356 0x13cc26c8445061a 0x9d432781fb09f2 0xdc44685430b12) (w 0x7e20fdc4270d5e 0x1d7c37e89310aa2 0x13f423041f98ece 0x15fc19e81db03f2)))))) (q (q (q (q (q (w 0x150c0fd85bf0afa 0x223413a86130b12 0x1abc34d81e3006e 0x109c01b88bd084e) (w 0x3ec20fcc1e30d36 0x16942018c991186 0xd2c5cd830283f7 0x9d42d3874d0e3a)) (q (w 0x3fe43c1434b8366 0x12c431f834b0e96 0x109c4698abf03f6 0x6cc07280f90c9e) (w 0x3dc01b89e90626 0x171c5c141fb89fa 0x29c21a5c3fb07c2 0x100c2d0879b044e))) (q (q (w 0x89e13a8e4f0bca 0x1e9447e82f90cf5 0x9d41a5864f044e 0x7f402d80a0844f) (w 0x1d9c46886fd1a26 0x15fc19e81db08c2 0x109c11385bf0afa 0xdc07280f70c9e)) (q (w 0x16e2a182750696 0xcf41ba8e6916bd 0x1d8435684611c9e 0x1f943ef87e10dfa) (w 0x2a72113c2751e2a 0xcf423087650fc6 0x18fc11385bf0afa 0x184c2c4854300b6)))) (q (q (q (w 0x223421383e3111e 0x7e40fd84fd006e 0x16e069869b03c6 0x20e20f1c30d1471) (w 0x1a5402d8843006e 0x51a02dc0d30d36 0x2112069c067025a 0x27da02dc06b00b6)) (q (w 0x3042035ca2d1282 0x5e00880171566 0x1ae13a840900d5 0x21720a3c4cd14c5) (w 0x170c7ba41f980b6 0x89e2b48e4e83f7 0x2a521a5c9430615 0x136618184b1960e))) (q (q (w 0xd9c2c144f385f2 0x154630a8d4c86cf 0x3c5a0b5c61b02d5 0x1d4c0f04579885a) (w 0x19ee2548eea83c3 0x26a357c0e91fb9 0xb844c2409b85c2 0xf146a886348ddf)) (q (w 0x131433485ff08a6 0x1bee34d86310bf6 0x7823a9cddd1da1 0x4b46b541e18576) (w 0x1f7e34d8df48f5f 0x283a3f2c2bd13ad 0x8e44f1481d825a 0x20f61708b9919da))))) (q (q (q (q (w 0x1d52421c2bd05fd 0xe9a3aac8610d2a 0x313c336828b08fe 0x1a543218a41044a) (w 0x19c0968b5a88ff 0xdc42138ae5100e 0x20f42b78858917b 0x109c45e82bd05fe)) (q (w 0x173c23f483d86e2 0x150c7538d3f0b9a 0x184c430883d0b12 0x11fe02d88330eaa) (w 0x1d56213812d1681 0x1d542458c9f2051 0x214450f885716de 0x1a5430882931422))) (q (q (w 0x20f626f8bf68eab 0x16c43087551ce1 0x22f615e8e708eab 0x24ea069c42701a5) (w 0x21642ab82d9107a 0x26dc42b8c191dba 0x34c4038a1105fe 0xa4c213843d10b6)) (q (w 0x218434a86430c22 0x16c23f87551066 0x215c50f880681a7 0x11fe42887df0fca) (w 0x13a413a86f10615 0x341453d87ec8aaf 0x2eac40f810d0b82 0x155c4038a1109d2)))) (q (q (q (w 0x11fc42d88510526 0x17941798f9a8aaf 0x23f435683031e2a 0x1d443ab83d10e4a) (w 0x8fc22183a70eb6 0x170424584b90992 0x24546e08a4104ea 0x18d47b085fb183e)) (q (w 0x1a6c5f28a111a9a 0x11fc42d855710ae 0xa4c213845d10a2 0xaf431a447f8ce6) (w 0x16c23f80d28aaf 0x1ac42b447f9066 0x3534309891680d7 0xa4c2138a1100d6))) (q (q (w 0x34c23f883317ca 0x166c428406b80b6 0x1ae0ac806a81a7 0x53a23fc2bf100d) (w 0xafc31a46f180c6 0x206449a8e0c8eab 0x21c42ca889c907b 0x234e27e8bdc9187)) (q (w 0x23d632284b91b81 0xe62035c06b1e59 0x14246a4491780ee 0x12c625883049253) (w 0x20ca49ac63f1301 0x215c403886101f6 0x358429040fb80d6 0x67454c8d629283))))))) (q (q (q (q (q (q (w 0x2240af8163024a 0x216c2e08d050fda 0x36443084e9084e 0x16c42b87e5057a) (w 0x25da044c0fb00d6 0x6ac17c8a6b164a 0x10245cc848d0932 0x2164572856f1266)) (q (w 0x13a415e842710a2 0x20cc50284c08adf 0x16c42b88610ade 0x22642e80fb0112) (w 0x8841d382fb0d15 0x3b6c62789e3043e 0x14ac34a861105c2 0x15be49f8e6081f7))) (q (q (w 0x1a2c17783090e46 0x3b6c30883a704ea 0x190c4c9848b09aa 0x7e4035852b0d2a) (w 0x2240fc806b01f6 0x20cc04481f9117a 0x34fa044c85710ba 0x3ee2a185890b9a)) (q (w 0x3274323823902e9 0x379c1708edb0ce2 0x16c295869b099a 0x5d603580d90112) (w 0x2c9c0af8bcf03ad 0x353430087810566 0x36422e8175057a 0x5d602d808900d6)))) (q (q (q (w 0x9d40ff8ff90de5 0x2144430883300ce 0xac40d58b6f1422 0x32742fd86070c6e) (w 0x1a6c2668de705c2 0x1ac06c852b0526 0x7e60ba805b0112 0x216c430875d1229)) (q (w 0xaf43d6869b0c6a 0x109c0ba854703f2 0x14aa0bac05b0112 0x5d442186431bce) (w 0x16e044806b00b6 0x1da42eb82cd05f5 0x64c46d8f0680d7 0x22617084cd1da6))) (q (q (w 0x237a02dc05b10b9 0x56402d41759f96 0x7e62dd8cd680b7 0x1d7613882690e0d) (w 0x16a3c0ca411069 0xd84006405b8002 0x20d62458e608fcb 0x1482421c2f90961)) (q (w 0x18b443648bd86ea 0x6cc4cf829e91b7 0x23a647481489267 0xa1c0948cbb0535) (w 0x10bc09488e88537 0x2316462814891d3 0x3fd414f81bd0ee1 0x21ec3ef88749287))))) (q (q (q (q (w 0x25e634d862c92ef 0x236e433869b11b5 0x261644c89791119 0x264e41f89791071) (w 0x20cc42c89ef1089 0x19840138be09353 0x18b42ae8a390472 0x20724f4c3291442)) (q (w 0x27a44bb481d84ea 0x25de2c486130a86 0x20ca50fc33d19c9 0x252c2f44a39903a) (w 0x367413a84090b7e 0x27a44bc8809101e 0x200c40586130b12 0x26a42a18a39102a))) (q (q (w 0x270c290480380b6 0x41c21a89969297 0x270e45881489353 0x27a6275812d0a42) (w 0x2d1c51cc02708b5 0x1f6c4794a57866a 0x1ad461347db8c86 0x200e7ee880294bf)) (q (w 0x201a1edc3db1e31 0x162c51048039006 0x9d45f54a7b8a86 0x2a7427e8d5e9567) (w 0x2afe2c88a8c953b 0x1b3c4cf88d10e29 0x4b438ac1490da2 0x1a5443084e9160f)))) (q (q (q (w 0x21744228857157e 0x100c2f14abf9006 0x184c2c88978964b 0x200e4018abf10ba) (w 0xc2c0a782611a59 0x2d0e1388fc4957f 0x2d6e2a181cb168d 0x208e26284cd1045)) (q (w 0x2d0e1828b430615 0x3c541cf85a51649 0x2e0e3598b42964b 0x200e4038fdd1005) (w 0x25e25c3c41d0735 0x3f9414f4b9b8c26 0xdfc00381e29757 0x15fc19e83ed06d6))) (q (q (w 0x22342a1858916be 0x176a0f1c3710c26 0xfb41d34be589a6 0x2bac19785830afe) (w 0x1814323864508b2 0x11662c685430bf6 0x191e46888fd1539 0xe9a60cc8bb10b9)) (q (w 0x15c5c14c1f865e 0x53261bc0dd01da 0x1b3c61b8b43140e 0x281e06e80ed0e36) (w 0x234447e812d1539 0x3b40978b82953b 0xd144634b8381ba 0x1ca4190434580b2)))))) (q (q (q (q (q (w 0x19c02b83da9933 0xf6e0a6846712aa 0x215a1a2c12f0689 0x116a5cdc5911736) (w 0x214401789a90e9e 0x14845a184090d66 0x1dcc5cd84e9103e 0x3a406c8a9d0e36)) (q (w 0x306440180dd01da 0x1d3c269881e8e9f 0x16c429880301d2 0x1a6c70389908e9f) (w 0x2e6e665814c953b 0x16240ff81b31119 0x76c0d981e2993b 0x78e41c8acb03fe))) (q (q (w 0x236c4bb8f511309 0x290c0f1cc9d03c6 0x50c5c1871f145e 0x1874401805b08ba) (w 0x20e413a8c190c26 0x1cdc61b81e28287 0x50c323871b0de6 0x117454e883904ea)) (q (w 0x187440180d900b6 0x50e3a78c190c26 0x30dc0f1c2751735 0x3b41ed86d70e46) (w 0x234427488fd01ba 0x118c21289971036 0x13a407480d90ace 0x1c945c143db91a2)))) (q (q (q (w 0x13a420485210efe 0x191c5bf88508c8f 0x20cc1608a0707b6 0x1d3c60c86131006) (w 0x16c42941438286 0x50e422814307b7 0x1a5c2e78e9f1ed1 0x218442b864305ae)) (q (w 0x3a40a1885d103e 0x140c76246479006 0x26423a7cec70a76 0x218246dc4c51c62) (w 0x312461249778286 0x1e7c7458bec930b 0x232c01a89848f3f 0xff478c49859e4a))) (q (q (w 0x1aa435a879e940f 0x1154186842504ce 0x2a5c6b384e708b6 0x1ab43e1893f0812) (w 0x31cc40d42678f82 0x1b644c2479f81d2 0x188c3dc88d10f8a 0x159c133879f03e6)) (q (w 0x188c06e80ed01b2 0x24fc41a80e9105a 0x3a441686230f86 0x4b4275894084cf) (w 0x3644cb84250812 0x200c0a1864704ce 0x99e03381e28287 0x27dc4658035140d))))) (q (q (q (q (w 0x1f0c49f87b911a2 0x1f1436c8567029a 0x374076812d0c46 0x21740a188030c8e) (w 0x3c9c01a8bba8287 0x15e4730814d0a42 0x24fc09684eb1196 0x1ee43e186d911a2)) (q (w 0x50c43d86230f8a 0x200c076805b0c9e 0x117c29041438c8e 0x311c3a0877f15ea) (w 0x1024133c27504ce 0xe841d1850e88bf 0x36742e78be48a1f 0x143c47086430d2a))) (q (q (w 0x19b416d8bf710ae 0x190c34a881f09a6 0x36422e8a9d12ee 0x50c309880301d2) (w 0x2a5a0a1c05b10a6 0x211216dc61f1a8a 0x25f473041438286 0x1e7e16782e48c8f)) (q (w 0x2d601280210169 0x2fe2401c42d08c5 0x201a41acac50266 0xff438b41438286) (w 0x5e00c80169283 0xd2a4bbc4a11301 0x1faa1a5c40904ea 0x68c3a4827504f2)))) (q (q (q (w 0x21745c888608fd7 0x26164e087ec92fb 0x281e1dd83e9074d 0xa7a57acaad1f39) (w 0x31d23d5c74d0f56 0xce473b4b7f8c0a 0x370472086051707 0x44c0ab85890a76)) (q (w 0x25e4262869b0fbe 0x2e6e3098a9d0df6 0x285e0ff8a17053d 0x215a5ddc2bf0a5d) (w 0x50c22e897d1736 0x2f9602d885312fb 0x18d24a4c9491f39 0xa1c63f4bed9afe))) (q (q (w 0x10cc2294c19853e 0x265a63ac4bd186f 0x2b7a63fc0d9084a 0x34544f14adf843e) (w 0x327e2d983a6993b 0x19a46df8d2908a5 0x332e07487149977 0x25e0748097029d)) (q (w 0x32ee2fd85ff1975 0x2fb232fc65f0701 0xf1422d4bed857a 0x335e32188f311c2) (w 0x114a66dc50f11c1 0x37ac14f4ce58c0a 0x33f60338f2499db 0xce2689c0610289))))))))) (q (q (q (q (q (q (q (q (w 0xae44e9860d1802 0x345e2628913022a 0x2e0e2628dbf1705 0x335a68cc5bf1f1d) (w 0x1e7a695c4c5022a 0x10cc71e89131c42 0x34523cfc4c512c6 0xfa471f88e31226)) (q (w 0x14247638531033e 0x7a4140820e9a5b 0x55c3b481d900d6 0x5542ff800d0346) (w 0x14ec08781130206 0x1f6c4b18cd7180a 0x34ac2628643060e 0x766208853082ab))) (q (q (w 0x14c2140c0c7023d 0x2b7c64e4d45882e 0x1a2e308868b1d62 0x2e6c0ab86431505) (w 0x2a0e4c886fb098a 0x39da5cdc6051705 0x19b46948d478c0a 0xaa408e8d299b62)) (q (w 0x39045cd4d4b898a 0x25e26a7c4c5060e 0x38643df4d598bf6 0x15546a34d5f898a) (w 0x35642628db10cda 0x23826a3c4c50cda 0x1da42eb4d5998a6 0x258c3ed81851a2a)))) (q (q (q (w 0x142429c4d61898a 0x35de25085229ad3 0x98c1844d7f8802 0x363e0328e7484c7) (w 0x6cc47985a115e9 0x98e17b826291e7 0x2bd618582751065 0xf8a672cce50cd9)) (q (w 0xe9a1f1c7930bde 0x3da23c9c39306b6 0x15e47994d91932a 0x2fe409888349b53) (w 0x12ce79884b28263 0x6cc7ce8c190e99 0x20d61428f9c8e9b 0x30aa5fcc05d1b41))) (q (q (w 0x1741514c1980ba 0x170c1a4890e9857 0x234465385209b5f 0x20d47cd4ca791fa) (w 0x20d67d88b290482 0xe6a6d9c26b0615 0x43c22d4dc78b16 0x106420983a69b9f)) (q (w 0x17cc81c84668833 0x14726eec8ab0686 0x326a6f3c4e10922 0x1c9c7644deb8942) (w 0x22ac6ee842d0dd6 0x3dfa393c9c511a2 0xc1412182f107fa 0x189c3e287250e92))))) (q (q (q (q (w 0x24fc2908f271bce 0x1fb26eec6270f86 0x2340ad881f033a 0x10b4231812510a2) (w 0x43c40f4de78966 0x23441fe840f1bce 0x147479385210f72 0x377431387c3127e)) (q (w 0x410402d864f1ace 0x2342cc839a9bbb 0x541904de78652 0x296a190c38106f2) (w 0x13ac6ee4df18c12 0x3b406e86b49bbb 0x14841ba84669c17 0x326a1bacd7f1e8a))) (q (q (w 0x3c9c23383d30922 0x35da1e9c5210a3a 0x1b41e98f45080e 0x2b1435486c706ea) (w 0x201a06dc01101b6 0x3b461243759bba 0x2e7c488814d085e 0xd3c31287c50db2)) (q (w 0x18943dc88d108ce 0x23443578da887a7 0x1c9a203c6250f72 0x1abe46888ab1212) (w 0x1abc624812d07a5 0x41040f9805b0c9e 0x14843dc87c515ee 0x189c3e1893f0a3a)))) (q (q (q (w 0x10bc00243d386ea 0x119c008803501b6 0x4b40a6814908c6 0x23443e1893f000b) (w 0x189c3e286d90f72 0xf4c327805b03e6 0x101a06dc3752082 0x3c9c02d864f07fa)) (q (w 0x1f0c49f851d0a42 0x36c42683750c4e 0x36e2758ddd0286 0x163dc88d10009) (w 0x154a1e9c5991441 0x12203c013002a 0x7cc14987c50db2 0x410406d864f00b6))) (q (q (w 0xdd431387c3127e 0x50c409400589d6 0xca43f2839681b7 0xdd65ad808d1cda) (w 0xb64145844f0c1d 0x113e32186171632 0xf941d38df118a5 0x2346f38c75072e)) (q (w 0x7240a145538652 0x2b721baca7b06ea 0x1442b46af8686 0x1f1436c8cfc8d8f) (w 0x1e7c1d347278c42 0x33f4419479f9a5a 0x6c7d147e58db2 0x2b2c0ff840303be)))))) (q (q (q (q (q (w 0x44c6ed484d9576 0x17fc6b0853a9577 0x301466b8d2b060e 0x2e7e26286430d2e) (w 0xe6a629c0d90769 0x1141c84d2b9d2a 0x2e7c4304d2d8736 0x234a6b0c8070d8e)) (q (w 0x234e30f87b911fa 0x17c18b4d619ac2 0x4bc1a78466862f 0x36a62178ef49aef) (w 0x37761a18ee91f11 0x15e41788f7f0e91 0x36bc31387b911a2 0x190c34b88e10752))) (q (q (w 0x271429f8fd3098a 0x1b1c43086270f72 0x6847d74daf9ac2 0x21646d789bc9be3) (w 0x1e7a6b0cd611176 0x16cc26289630d2e 0x201c3cfce790b6a 0x234c3638d6110c2)) (q (w 0x36be2f98ddc91a7 0x36ba70cce3110a1 0x3c9477d805900be 0x1f1436c81f3025a) (w 0x189c3dc89c511a2 0x36bc6298e189b5f 0x1f1436c86c7098a 0x234c8208d610c4e)))) (q (q (q (w 0x55634b815491a7 0x250a469c8d310b5 0x9dc7f34c53825e 0xc1c3f5853a9ac3) (w 0x144be86430d2e 0x1b1c4698143098a 0x5560aa86c68fd7 0x234c0a1800517ca)) (q (w 0x164c75d47eb8fd6 0xad25f2c6090bfe 0x36be3378c1d983a 0x2182044c1a10111) (w 0x556820880702aa 0x9e420685bf12e5 0x1fb42c382f909fa 0x57c0d18851009e))) (q (q (w 0x340f380751b06 0x1e042ff86090662 0x244c68b8ce113a6 0x234c40384c50572) (w 0x55482087eb0d8e 0x55408a880682ab 0x1a5c36541558fd6 0x3a7c52088610c2e)) (q (w 0xae44b188608573 0x1b1c26288d31176 0x1daa0aac1550fd6 0x84a15cc7bf17ca) (w 0x301474182d10556 0x2f941cc85810822 0x341b081e900f2 0x164c15c8109023a))))) (q (q (q (q (w 0x234c3f5904102aa 0x156c15a41558d8e 0xcd42b142b98cde 0x50c3cf897c85a3) (w 0x160aa88d3000a 0x21c2168c1d105a1 0x1436346cb9176 0x307c0f48366800b)) (q (w 0x17fc21a8433001a 0x2d6c2a187bf13a6 0x84a1b3c1150b1a 0x89454788dd04a6) (w 0x4bc68f479f95d6 0x1b6455f8b4318b2 0x218430f87c50e4a 0xb845758807103e))) (q (q (w 0x150c2c68ec305b2 0x1e7c00642d98392 0x1e7e300828d0516 0x131422c82d90571) (w 0x1b1c2af844f06ce 0x140e485cb0f3e 0x41042c68b5b1d86 0xae646981550a86)) (q (w 0x1f1439286d9157d 0x340f488070c3e 0x2d6c15c80d90212 0x141b3858d0392) (w 0x234c0aa86c72082 0x202422786ca8573 0x172c2af83670572 0x163476180050392)))) (q (q (q (w 0x5542a186c72082 0xd841c842b991a6 0x31d4084800d1d2a 0x74436384c517c2) (w 0x15741ba85b5000a 0xae453d83290b16 0x1646981550a86 0x267c52186ad1069)) (q (w 0x138438e871f0e42 0x10241a5830b09ce 0x226441f886d04ea 0x144488005109e) (w 0xae67be886082ab 0x308c42b885b10a2 0x37720aac59f02aa 0x7fa16cc8d1138a))) (q (q (w 0x231a1b3cdd10f1e 0xdd60978057069e 0x18145c183a10a25 0x353c47a8dc10a62) (w 0xddc727444f898a 0x23043d281ff14ce 0x1e643c889c50dfa 0x6cc2e082751ba2)) (q (w 0x1a6c44c883f114e 0x1422e8b9f089e 0x113e65d862c86ef 0x167c1bb88150d36) (w 0xdde0aa84c5000a 0x131428a8cbb1325 0x23cc62d88a688b3 0x1bcc4cf88c1138a))))))) (q (q (q (q (q (q (w 0x6cc13a81ff0dea 0xd0c26280051132 0x1422c844f00ce 0x19c1b3444f898a) (w 0x20fc45382750366 0x113c34d86971132 0x55400283770b3e 0x32ec2cf897886cf)) (q (w 0xd9c44f83778d36 0xd9e0aa84c5000a 0x141b3837710d9 0x213a1b3c155098a) (w 0x554262836706ee 0x1442e4155800a 0x5545f6880686cf 0x139c2708dea86ef))) (q (q (w 0x77c51986bb002e 0x9d4553840911f6 0x20cc0338857103e 0x193c3a9836706ee) (w 0x215a1bbc34302aa 0xddc1b386950572 0xbcc4c042b990b6 0xae615c885086ef)) (q (w 0xd9c37d8d4b1321 0xc0a0aac2b902aa 0xfec2d387171f8a 0x393c2f28f150806) (w 0x1e5439287a50fc2 0x17046e88799138a 0x20fc44f88a704ea 0x1a6c34b886d1132)))) (q (q (q (w 0x55600282b902aa 0x1dfc2df87251b21 0xae627589f71296 0x30842df84df1295) (w 0x113e30b86431ed2 0x27da15cc6430571 0x20fc44884090d86 0x229a22cc00510da)) (q (w 0x317c60845cb85f2 0x1cf459a840904ea 0x1c844ca46c78d5a 0x102413a86c7089e) (w 0x113e033885910c2 0x206420482750571 0x5544288833089e 0x1a2c5a442b990ae))) (q (q (w 0x327410d444f89a6 0x238466b83a3021e 0x184c5f6845d0fb6 0x113c321815508b2) (w 0x251c7ce421b88b2 0x86c430444f8616 0x284c419421b8572 0x9ba10dc8570436)) (q (w 0x284c430426f938e 0x37841e28dae8573 0x312c22d86050c1a 0x1a2e269811b05c2) (w 0x215c34a82b91065 0x50a10dc4590436 0x1bec54e8d4b1506 0x86c0aa845d0d36))))) (q (q (q (q (w 0xc4c3c2415586ce 0xae6283846a8437 0xc4c6fc85f7134d 0x1ef431043678366) (w 0x1b2e24d89ea88b3 0x522379c43108d5 0xbe46744785832e 0x1e6621284748f1f)) (q (w 0x15f23cfc9fb0885 0x168432a47bd8b1e 0x116c55d84528fb7 0x40c55a800c8fc3) (w 0x122c4c685430226 0x285442a885310b6 0x2ffc5f787c713be 0x218413a87b510b2))) (q (q (w 0x207c42f88570d32 0x282c31582bf1066 0x216c0fd901e8fd7 0x6c4070855f0a86) (w 0x18ec14b82990356 0x16842d485f10bda 0x235432d865718f2 0x1c6c38e89c5133e)) (q (w 0x302c57a8b1710b2 0x20cc40f885f0946 0x282c15f862b0fd6 0x20d62518dfa81c3) (w 0x15f2427c5a30bc9 0x28f245dc57f15a2 0x1a5c66048c78bfa 0xb3c0c0817091a7)))) (q (q (q (w 0x23ce33688dd819e 0x23d61d183a50841 0x21522f3c6b70bcd 0x251e1838b6f0c2a) (w 0x258e32283a311c1 0x5fc17282a702bd 0xc1c79082cf0ac2 0xe141c5838d0cda)) (q (w 0x23cc237846d0bfa 0x19141d184371392 0x12e429a819f0a62 0xb96360830a854f) (w 0x69429a43858b42 0x19c21c6c531083a 0xe340c0861f1aa6 0x1ffc2e083f70a6a))) (q (q (w 0xa9c298841d0ff2 0x1fcc4e48f131982 0x14c41d2841d1892 0xdb2360c05b0972) (w 0x23740b8846d0016 0x272246ec66d059e 0x12e432285351c52 0x25f602d885492e7)) (q (w 0x237430d88f31cd5 0x6844be89c911bb 0xe8c1d286c10842 0x12e429a85310c8a) (w 0x19141d288dc8d83 0x25cc4e484b90a6a 0x1ec439287d891bb 0x221444585c10bc6)))))) (q (q (q (q (q (w 0x8ec2dd8e071c36 0x221c33686690b42 0x19141d183a511ba 0x16c25c853107ee) (w 0x6040d2423b8d82 0x251c44389c90cda 0x14d4322823b083a 0x1b0402d84b90a62)) (q (w 0x251c15388868303 0x1b0402d85310c8a 0x68c21084b90302 0x14d41d183a50302) (w 0x5fa0c0c4b90a62 0x10cc3df8489059e 0x19b442984b90c8a 0x60425c85350c8a))) (q (q (w 0x53467c838082ff 0x1f143e186d91562 0xe7c0938c328303 0x17dc1438c0c8477) (w 0x16ee0308c90854f 0x325a360c35708d5 0xc4c64b48dd9182 0x1b0628286c091e7)) (q (w 0x19c422285a114d9 0x35224a3c9311182 0x18242c349738a0a 0x3b624bec61b08d6) (w 0xf941d349938c32 0x269e6ab87c0932b 0x5fa4e3c5051bd1 0x186415c49c98a02)))) (q (q (q (w 0x274e00381388573 0x107a4f5c0671991 0xd8c744441f87d2 0x440a449fb8b9a) (w 0x9ac50e4a13829a 0x18642838fde942b 0x53c0188c8a943b 0x1a82541cd3b0292)) (q (w 0x19c6338866f0c86 0x184c2a185890af9 0x2ad6247839e953b 0x110c0188015181d) (w 0x2aee0a4814f0892 0x11aa55fc11b1319 0x2c42568c6010c1a 0x24e649c87d11b76))) (q (q (w 0x16c21edc3db10a9 0x15822d8c7070f3a 0x18ec35e479d8b12 0x128c63c865715d7) (w 0x2bae31e8aea95eb 0x277a477c34311dd 0x30bc2334b9f84ea 0x1592599c8d11666)) (q (w 0xa640d585f10fb6 0x242477d47db853e 0x1b44367899f11a2 0x3e7a5f0c0e90292) (w 0x18c25f6c3670be6 0x17841904c059416 0x141c4c945e18b46 0x116c245865a9327))))) (q (q (q (q (w 0x308619785bc981b 0x152e186854b1819 0x3036697834106f1 0x38b2617cdf70671) (w 0x3947eb4c338996 0x317e26f8d269897 0x110a5c5c4c31715 0x5e479a4c9d9a7a)) (q (w 0x126c10d894e82f3 0x3c45f64cbb8812 0xc3c2d488b897db 0x33261ea8aba9983) (w 0xd462b683510ad5 0x267c4608aad1dad 0x9d459b4aad837a 0x335e263845a966f))) (q (q (w 0x2dda56dc50715b5 0x16245af857f1c1a 0x24142f24cf98c26 0x24162d185c10c72) (w 0x47c29d81851a51 0x345e26289911a9e 0x6b40ee899f0ef9 0x34f45e54d1f8da2)) (q (w 0x10fc32d4bcb8952 0x2afe2638abe9a4f 0x195a694c61508d5 0x1a545324d3b8926) (w 0x352e1b9854c9a93 0x2602660c4a51981 0x3bc3594d539ae6 0x9642ec4d9181be)))) (q (q (q (w 0x34a26d7c5830afa 0x165451e4d298a0e 0x370626384529b77 0x158c5bdc23516f5) (w 0x86c4fe4dd19e82 0x8bc5dc421b8812 0x146e204851a845f 0x383a4fec5051c1d)) (q (w 0x17bc2324bb98a02 0x534655814e88cb 0x110452c8f629957 0x1a5c0bf4a59884e) (w 0x37a675e8a3c9bbb 0xefc0e9801f0729 0x7e51e855d0472 0x4162f785ed0209))) (q (q (w 0x31aa1cac11308ad 0x194a6fcc7bb11aa 0x3f4c6924105820a 0x140c74946538a7e) (w 0x1a6429a8ec70a76 0x196c48c8a089a4b 0x163c1ac8d0c9c33 0x37dc2ac84569a1b)) (q (w 0x38ea714c2b70ab3 0x1dd457b8e2d91aa 0x17dc5854e3b8efe 0x1c3e387829d0be2) (w 0x22a2585c99f1c59 0x2642716c05b0936 0x354431649919abe 0x23c42ff8605078a)))))))) (q (q (q (q (q (q (q (w 0x2e9a478c45508b6 0x16416c4c2f985e 0x1c44ea42d980be 0x1be637c81fe93ab) (w 0x10046a8c49f0a45 0x28e60158a389c7b 0x2a5a6edc3291bb5 0x376c6ef4e3b9c76)) (q (w 0x38fe13a81789bb7 0x2b2725c4eb11dd 0x2972056c4e707f2 0x1f4c14b8e518be2) (w 0x36dc3c6878915ee 0x9c22b4e578b46 0x1e2a015c4310056 0x130c4ca4a4b9496))) (q (q (w 0x39a629a8539096e 0x11c423e83eb183d 0x39d630d84310542 0x186c2be83ef08d5) (w 0xfb41f7846c9cef 0x2fce5f98d0687df 0x2d9e30d836316cd 0x33ba73fc22b0e91)) (q (w 0x131c7184cef886a 0x63c17381929d07 0x16446b88d1685cf 0xb14160869b14ca) (w 0x140473542c59eda 0x1e762a1879c9d0b 0x20c21cac32b0729 0x12fc22a4e89821e)))) (q (q (q (w 0x377c30485609d17 0x335a746c3290b2a 0x105c51f4cd7821e 0x17e619685f90736) (w 0x28fe21a810908a9 0x15c03383b71b0d 0x53c0be8449018a 0x25ec4da81491832)) (q (w 0x2a7202bc0eb0dae 0x3162a18f3b144e 0x1c0418dc706dd 0x11540108aa8876f) (w 0x131c66b8d8302c6 0x4d42384a27833e 0xe841d284da953b 0x339e2748ce69553))) (q (q (w 0x36bc1d083e91a19 0x27ac29047bd8f7a 0x34361978e0893d7 0x14c40a983e508d9) (w 0x36ea6c3c5051d8e 0x17fc2fe895b0652 0xe8c265809e9b8f 0x3826085815a813f)) (q (w 0x11ca12fc25f0155 0x23ca749c97302a6 0xe6a753c7d10f0e 0x292c4794eb7877a) (w 0x7747cd4a4b8812 0x1ab45e48cbf0bca 0x13dc27f89c511fa 0xc245e2871b0e42))))) (q (q (q (q (w 0x394a27bc27505f2 0x19c1764eb989e2 0x3aee003811e85db 0x264468b81070501) (w 0x154434d8f6d058a 0x345e2548e18858b 0x36da39dc73b1f61 0x2f562d38bd50452)) (q (w 0x27143c38d4b121d 0x1e1e29f87cb0fa2 0x33ea5dac49b1769 0x32d256ccad9081e) (w 0x29c20dac1b50f42 0x10242f147a18b42 0x9b613685ea99f7 0x183a6a5c9af1169))) (q (q (w 0x31c065846f090a 0x39d4068860e9d7b 0x3af422a84570902 0x3462a1861b0862) (w 0xdb24e1c9c30a45 0x29fa73acd351c92 0xfcc12f4a7f88b2 0x17c02c8ac484bf)) (q (w 0x3b3e47188ce9d93 0x1bca768c3e907ca 0x32ac7d64ed38c2a 0x2602655c0670e12) (w 0x168c7d84ed7915a 0xca43048dba9db7 0x3b4c26b4dbb9bbe 0x135e1de83a507ca)))) (q (q (q (w 0xc8276ec31903f5 0x23f47e34ee38e56 0x3272772c5c1138a 0xcf42b5443b8876) (w 0x327621285f308d6 0x150c2c582590b05 0x174c2ec861b06ba 0x174e28388d284b3)) (q (w 0x2cb2288c3a10a21 0xd41aa48d3861e 0x3762596c3790706 0x3ecc5894dd986d2) (w 0xcf426f8a329dd7 0x1e9a777c47108de 0x2f642d188dd91ba 0x3bde27289809deb))) (q (q (w 0x114c19cc5110671 0x28946f745119b7e 0x2c75d4a259c26 0x114c06484889d77) (w 0x3be63248c068193 0x1a3474b825d1469 0x28944c64e978c86 0x14ca782c4311b7e)) (q (w 0xfe46994f078342 0x2ae12d80aa9e13 0x2c4212dcec91625 0x1e9c588c8c111aa) (w 0x179278bc5a30bc6 0x27a46ec5c111ba 0x27e0cf80090216 0x3c6601283c7066d)))))) (q (q (q (q (q (w 0x211c410810d1011 0x168c5368f9e908f 0x29b646089310626 0x179412483fb1301) (w 0x92613a8acb1f5a 0x2dac23880cf031d 0xe243ce40cf8872 0x1654103820b0b06)) (q (w 0x1c5a0c7c6130a86 0x195c27c8fc50772 0x3c5462b86770caa 0x1c2c57b88fd0fae) (w 0x13a465344f98c72 0x2edc21c81388e17 0x2dae30c850708d6 0xc72653d01b079d))) (q (q (w 0x17cc81c431d802a 0x2714468846708c2 0x3cae002885e9e43 0xfae1b583eb19e5) (w 0x2406093812b1201 0x33ce093812b1589 0x3cb617a82f10d61 0x3b860d084c71dc1)) (q (w 0xe7625a839d095d 0x32257cb470019 0x2a02257c4af03a2 0x28c12844b5886e) (w 0x3cc6267866e9503 0x28b24d7c9af0ced 0x16c40641f783ee 0x28dc5524f359016)))) (q (q (q (w 0x193407b867a954b 0x19ee60f855c8c9b 0x3cde43d805b110d 0x329a79cc0b70351) (w 0xf2c1e683c70782 0x19ec343879c8797 0xf362c48543183e 0xd841928cbd1b29)) (q (w 0x150c2c48613151e 0x1a1e26183a6864b 0x196c12183af1301 0x32c463c830b060a) (w 0x30643848ac4875f 0x180c3258b189963 0x3162c480c48c07 0x3ca256dc61915b5))) (q (q (w 0x3c9c28e8521091e 0x36442158f9e997b 0x17c37286e91662 0x1a5c74b4d9180b2) (w 0x2d6a79ec4cd1e53 0x159c0624b5b8b1a 0x37762818ddc818b 0x357a6a2c4c31a89)) (q (w 0x1a6c6a34d5f8d36 0x2ee621b8bb89a8f 0x2a724c8c69b1321 0x14347684a9d8872) (w 0x39de1b18e769da3 0x135a767c50d1d9d 0x150c67c44d787ce 0x30be08a8c2e99f3))))) (q (q (q (q (w 0x2052056c33f0159 0x9cc13f483d907a 0x9fe06e829a84e7 0x17e214dc3ad1e65) (w 0x19c16c45f9810a 0x1ae03582e885b3 0x1ef23a6c99f0e99 0x2341cc47bd8c26)) (q (w 0x1c5c12787049e67 0x2c2c2d08e5a849f 0x2354186843f0cb6 0xb9c11a81929cb7) (w 0x3d041734235846e 0x87c5df42379c6e 0x185415d8956977f 0x18ec23c865692af))) (q (q (w 0x3ca62838f289e83 0x247a7a4c9610fb1 0x3ef27afc4e90b82 0x2c0474f698802) (w 0x18e4567408f8012 0x162c1968560959f 0x3dd609b800c9edf 0x186c2a1858b1279)) (q (w 0x116c1e48a3c927b 0xbe44ef4f7f8a86 0x18642838e0e9f07 0x38d60838e349f0f) (w 0x217c4308f9310b1 0x271c762853a9f13 0x1443c4ec5972e 0x13347624f8d80b6)))) (q (q (q (w 0x3b243814f918342 0x3e6e09281f69f33 0x389c235841706d9 0x18142fd83a10a62) (w 0x91c1258570882f 0x92e7688538848f 0x248e21389231df5 0x31827cec4271f3d)) (q (w 0x20c7044c618e76 0x1d6c2fa8b3c8107 0x3c40d98bed06ce 0x24c4460892e86cf) (w 0x2cf619a8a74925f 0x36aa5f6cc331a05 0x1c2a619c433096e 0x382636786d90efe))) (q (q (w 0x341c1d080071239 0x1ad248ec5431b5e 0x184434f4daf8362 0x29ec194801e9f47) (w 0x18346c5401f8a86 0x362e4eb87ad185e 0x137c236833d1dc9 0x10a421580a09f4b)) (q (w 0x39ba7d7c4490886 0x10e447b4e6f826e 0x30746f04fb3826a 0x11544fc86050c1a) (w 0x307608d84d305c2 0x36026f0c35b0731 0x36062d182b30356 0x26d438087d50dc5))))))) (q (q (q (q (q (w 0x303c1aa8f9f0e5e 0x100c1fd80390ad2 0x17940a58cb515ba 0x1ce43d385eb1596) (w 0x168c13a86d10dea 0x52e033831314da 0x168c6608fb70491 0x23043d38ab10626)) (q (w 0x26d466987890fa6 0x2fe40a742498f16 0x309c6a843558292 0x3ed427384e1073e) (w 0x2fe60fd8eec8e03 0x23f46548f1b18ad 0xbdc17988d515ce 0x213c4e787a70f4a))) (q (q (w 0x3eda4e7c4270c72 0x3022573c2f31e3a 0x4b40f14c098dfe 0x14f4124854c98af) (w 0x76c19e85bf0b0e 0x2b2c7d38add109e 0x168c37a87390f4e 0x2b4a124c06704ea)) (q (w 0x319c18045878b1e 0x2b4e633900e8603 0x286c7aa804f0019 0x7742b64c6782c2) (w 0x38145044cb58b8a 0xcc6198845a99a7 0x106c28986990a75 0x1e726a8c3a10746)))) (q (q (q (w 0x76c0d58b5f143e 0x28bc52181fd1ee6 0x2141934a1f80ce 0x29a62788a68864f) (w 0x29a26a1c62b1a85 0x3a9c0824a6985f2 0x5045088f5a820b 0x3a9e31c8a689c0b)) (q (w 0x32061358c811951 0x1c6c391893f0e15 0x1b0e36185228e17 0x29325a6c4a31699) (w 0x341a78ec7750bde 0x287c3d443eb87d6 0x10246ce85bf1c9e 0xcfc5194d0784ea))) (q (q (w 0xd0457e433f87f2 0x10b453e4afd87f2 0x17146bc4d9d89c2 0x36442f98d369f6b) (w 0x36460a78f9f00be 0x1a4a2dbc5b70cf5 0x30d22bdc4750af6 0x30fc1cf8b131d92)) (q (w 0x3ef61fc8520986b 0x30f47b48f091869 0x3da6134830a986b 0x128c1d7c3af0a45) (w 0x1db6509876c9f8f 0x2e7630f8b9d1df5 0x232c0968da90ed9 0x4b4233476d89d6))))) (q (q (q (w 0x9b62d5826c9f9b 0x276a00fc58b003d 0xcf43cc4fcf81b2 0x1eec49886ab1f3e) (w 0x3c1a3ccc7c31562 0xe9477c4f07898e 0x3f462e0894a9df3 0x27f65dc89fd074d)) (q (w 0x30225b0c36916c1 0x1cc477340198032 0x21c16140038006 0x93a398c15b02ba) (w 0xf7e45a867707be 0x310a45ac4311705 0x2e245aa4b838a1a 0x1efc7b68a009713))) (q (q (w 0x130c1984c438862 0x3b9e09b8dd88663 0x110a7ebc50b1df1 0x4644764fdb8936) (w 0x142c0b7898a91db 0x142c735416f8c92 0x130c4b64fdd8c32 0x327efc11512db)) (w 0xe6f9cde 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,6936836651420926528686578462826515),(2,139102516093015),(11,3578997139463481761797),(12,27203930345656096844718101),(15,623991603715482566377810067624),(21,118211795525765),(27,8523620405),(33,9187519004480523280552),(36,13825794191),(43,129660983916861618611527705),(45,16979255381),(53,77380661402825823907905692),(55,9371648620262064889941),(61,6789217058628868120709),(65,7416311779893550694533),(68,626466576951970530033281433745),(71,900812294652584073),(72,9187550532977523703905),(73,92914571714612),(74,85837127744854295610294289),(75,238710573406298120),(77,626464157587698287280706003092),(79,1013422626637553797),(80,27203967239142594794635270),(85,113262516625542),(86,436896997912944662),(90,7674732831760427630725),(96,123709890871453),(98,1121527164602982526),(100,619037123143232547231437594758),(103,609132998181477652247772029068),(104,69823915677937124003438724),(105,136904835407944),(106,12081062043),(107,959366236768223379),(109,9334863232799689334808),(112,9482761497894420971673),(113,1657381293090275375),(125,1148554809681158351),(126,1612345298024325127),(130,37782916823603376103792713),(139,99516339626118),(144,4612140932572992127049),(152,14648255077280830267396),(157,14362542231),(158,38387195225429859092643878),(159,77380661420849020725223623),(161,1139537711398584407),(163,9445872502354197463197),(165,309515538371513164892737839124),(170,9335079439123485098071),(172,11342110805),(181,1071983720276877513),(183,631415919036265033522105000068),(186,115465624213971494951698470),(188,495449290224156720),(191,1153060607929073883),(192,7647077554179324191286885519400968),(197,8412530502476195242009),(199,75264155698207547941265545),(204,495455339148984400),(205,13208332681418627137543),(218,32644723813277031559536645),(221,623991905946996016830192525476),(234,1878069772278399068),(236,9445746397716005118153),(240,9187509996730573037737),(241,22541666271240),(250,7261914757906635710466344683380773),(251,571983542633021448),(252,76472970796826986741596317),(253,4095641104608263618604),(264,138554371514557),(269,4612140935321771122758),(270,216057927548972),(275,13577267552997079326759),(278,15385147558008279416877),(279,1031448572636569773),(282,623988277361495025147052269716),(283,76171071383303461140668564),(285,3320765255821773955076),(288,202315508604967),(290,1842018978516606982),(291,1612345296145604655),(292,69124845825544204510256051317893308441),(293,77380661308245835431665824),(294,126455716831366),(295,7748194942240474852039688454619180),(296,62870489056614781230874760),(298,105014636109975),(299,1121531562716209305),(300,9372022475663905243337),(301,27203708975718360653381641),(303,16040190086),(305,175930383654953),(307,3579060207452598640665),(310,1657393387718156329),(311,115465550426990251707187236),(313,184667377609375761),(319,391842307055493139),(320,6641530511650326749316),(324,1477232909882040388),(327,9335160511064274591891),(333,37480131907821365780660252),(336,1040453574142902404),(337,1261037034399662085),(338,102266997989525),(339,1032472219045768295839512559622),(342,15033425973),(348,1148541614467727558),(354,5132066192780510457893617891967128),(355,136351858229289),(357,15385134030717125541914),(360,8707894651364685815941),(361,1108009767241474203),(363,1148557008301310109),(364,124825391345890243593314313),(365,66526963793993),(367,9445872477612233072813),(370,7248412720),(371,623988277361513036796581281932),(372,138551150149788),(374,1535767607859421204),(382,2080959),(383,140204444491960),(384,96724396128683970884083737),(387,9445872513899271258321),(395,12101519016052702519301),(398,11953868503918762827785),(400,812186592452325406393152118854),(402,9187519006129119633543),(403,8560226111637157126277),(408,1013427027905249413),(412,76775202269755489650253956),(415,3579091736498683846664),(418,423386198627786759),(421,53332622778409),(424,886463599641378489965073776712),(425,70126184003803232857030790),(426,15090697708021584437268),(435,3726625148993387438105),(442,3800452665380647936007),(443,38386715538020300621201452),(445,3407920),(450,15905456176),(454,77379554490089513524887704),(458,959382182840967301),(462,12839492374438441811996),(463,224306412503116),(471,940940827135494306750731599950),(474,153937466564628),(475,4645201700444790253693602452676741),(481,1153060606586691772),(485,8449626711986783191181),(486,41376907172466382389112919395623305348),(489,8449626716386238996644),(491,202317387915312),(492,1035951073020338263),(493,16980295892),(494,202318663221295),(495,7748194943148349862414573275398188),(496,1860056470931497033),(497,572013783833829449),(501,347129557624272747854014659236050075189382),(503,131406069620886),(515,1603340847749865477),(517,12101501001654058950673),(522,123709689569425),(523,633901168695811224612172914893),(524,119860794826897),(527,1076483470271283400),(541,563016480049504276),(551,454892702778392617),(556,3121273),(559,436896997510029337),(562,1540298698364862486),(566,122060220711062),(569,1013428127551529110),(573,29017651143494064922656795),(575,136901614182424),(579,18858098736),(598,3579091728799551922196),(599,70126147164364877029589126),(600,572008833883742228),(601,37480131907821365579317276),(602,9335160511064878801074),(608,69826371133481),(618,9445872513899338244253),(619,76171514123198172359172303),(620,4685896367175616561172),(622,5192920848324896149781944565596316),(633,572008833279721492),(634,1040457421494231173),(635,572017632728621097),(636,11400659863432038375468),(647,123160269340877),(648,628942456993836982211071066312),(653,12986944727639021772873),(661,85772108210197),(663,136904701313193),(672,27204041026120535947534340),(677,114855811842966642972205093),(680,1139547610023649464),(681,76473118411316922678583449),(683,1153058409375244441),(684,8597142120531425009812),(695,235851754471511),(699,2693440830086247030804),(700,188022595969049),(701,42374213577181429352227435052864430230),(704,1071984270166769830),(706,70126147164364328548991125),(707,9187518998432739565764),(726,15385147562958699274317),(727,14021128846212858257453),(728,37480722248663321169739820),(731,574473397570499608220744130733),(733,544958096578084881),(741,139654620708927),(745,9408979014756534509774),(747,77380661434359820144066734),(749,9445872513898734010525),(752,6653432572926158456982218486628401),(755,1445715960773869616),(764,623991905946991513229692575877),(769,9408970008657193697449),(803,66526963794007),(806,68725181423645),(809,1612464595372122159),(812,940872212773703600151911235604),(815,2951807853050911178760),(824,9335169523762027266236),(829,71335183677961896652873934),(831,1157563659545469103),(832,9482775003198496850098),(835,1013431426824708302),(837,1139536064345972893),(839,1153061708313116862),(840,611612505554079163135789801636),(850,9445881522749001547966),(851,3449113),(852,216055242866692),(853,12101519022650443767878),(854,3481969),(855,99135717629532080812924953),(856,213858904293420),(857,222652312633348),(858,224851335888900),(859,3023169),(860,1031445275242373253),(861,3579082725450735730696),(862,4612176960270029504558),(863,3506217),(864,9076811512392852299977),(865,53332488618025),(867,15680187379546696523784),(868,3547409),(869,563017031751573589),(870,1585336894333083677),(873,328789163828781076),(875,3514649),(876,3547417),(877,9408979025202364457129),(878,3416349),(879,169333045501972),(880,3547421),(881,1711436585126027349),(883,3252517),(886,3252519),(887,1139511872942481555),(888,1261048029516038161),(889,1108007568553976006),(891,436899746289336328),(892,1771072098453726347272),(893,1139547610023633080),(894,3547433),(895,213861052039244),(896,1837662170403053655),(897,217707194990636),(898,222105241501740),(899,224854020571180),(900,1261055727171215367),(901,1445725305884565583),(902,1927609366165757972),(903,4612100396325907234836),(906,3468379728163712974868),(907,222657145061452),(908,4422080338314117699579800034803847),(914,3547457),(915,544983388566921241),(917,3252549),(920,74960042364633607356711057),(921,3318087),(925,180876911181865),(926,3481929),(927,1121531562716111001),(929,114856402490096809503858780),(930,114856402431550014348230781),(931,486442092244631600),(932,991280),(933,13134568224770857803817),(934,1032472521240347736193391468550),(935,77380661308246385522638993),(937,1153060607123431581),(938,1153058409375146137),(940,38388006850642806013763637),(942,27448000561),(944,3449175),(946,3514711),(948,103915929854108),(949,9335065928324669931654),(950,846835615479039309905115316249),(952,93089243672388033121927172),(957,53332622934064),(958,93089243672388034531328006),(960,9334881263145949929620),(962,1261060126694121492),(963,115154243088435036375621705),(964,3481957),(967,69827377971308),(969,65894131933376791251583111),(970,3481959),(972,62644859323837021561507459522722603028),(973,37480722248671019093557292),(974,1121523316177797284),(975,12545173129390964776980),(976,70126147164346734483931245),(977,9445872513898734067886),(981,1032535088169644190394048913444),(982,136904701681848),(983,436899747228958745),(985,1860053722890649650),(986,68726255165481),(987,1445724206037114900),(990,5152348603593309367415021619454150),(991,1139534415078768788),(995,562996686222655517),(996,1148541615004664012),(998,38386973855493775927353414),(999,140202833862860),(1004,2621567),(1005,940927525705320017646215143444),(1007,1139547610426384585),(1008,574473397349116151990498689177),(1010,1950151003467227161),(1012,1013398437112283152),(1013,77682782190751096599945312),(1025,1540282755714834454),(1026,810733705034899477),(1038,47831507476500),(1041,1139534415614607388),(1050,563005485268672541),(1053,27203708975707367282163756),(1054,68007685731040829238738968),(1057,69825297031188),(1059,7379368705414207340568),(1060,8264952076524132671509),(1061,1112516666678870180),(1062,29964084215785844580677611863533480975802145325064),(1063,1657393389731881008),(1109,12618036868861838114889),(1110,12618036870511105556559),(1111,563000536660877332),(1112,2892057),(1113,6936804533563372576901),(1114,76472970819351034809909448),(1115,85767611654165),(1116,114860497212369227316109380),(1117,74357719601440902301991080),(1118,12986944728737325309961),(1119,110511187443849),(1120,3416421),(1121,9372067513853228646472),(1122,3468379737509561810964),(1123,9298271529816292950212),(1124,3800466176181677662233),(1125,1540284404713701401),(1126,1387155418031472665),(1127,1148536116574019782),(1128,3383639),(1129,12544222866021097775177),(1130,3416445),(1131,3121505),(1132,4612235516962065334364),(1133,9445872500154369122452),(1134,4685959440113609506864),(1135,1720444884832018494),(1136,9445872513899271258316),(1137,1153061708313116883),(1138,66498963579883003948712076),(1139,3468379745755899019284),(1140,423386195406520339),(1141,562997787881807897),(1142,117108525670534),(1143,3800466180030908145686),(1144,9445872513348978516116),(1145,13134568225872584286281),(1146,120410550632592),(1147,1148541614467727510),(1148,99516071190662),(1149,3578997151558109700116),(1150,3383679),(1151,3137917),(1152,283750967458062340),(1153,968391031363379333),(1154,572025879065829424),(1155,4686036004056188289104),(1156,1387154318519672857),(1157,1148557009912430812),(1158,1153060609405583580),(1159,1612349146651205702),(1160,66522131382292),(1161,990909030104211609),(1162,136904834842696),(1163,8560226109437932413063),(1164,3121473),(1165,1148557009912299708),(1166,42208100642527824735014655543863722152),(1167,4686022494356415168604),(1168,4686022490508124471376),(1169,31133049971391631775154196),(1170,9408979012007419617453),(1171,1148557009912512744),(1172,9445881507353221210272),(1173,8191322753158112985223),(1174,1603350193733673028),(1175,15385039467770273890324),(1176,3416405),(1177,1878056573507805204),(1178,38387933023129165116063788),(1179,8707894651363880632489),(1180,563016481123377220),(1181,31133418946815949248544841),(1182,1040457422434017446),(1183,3514721),(1184,1824011181439459404),(1185,11363649242107593523206),(1186,436900846270660656),(1187,8458398706495536186236740628414484),(1188,3726521555206640369705),(1189,495449291633590320),(1190,1724931989905834064),(1191,1873550777609060432),(1192,1040449725517078678),(1193,3449173),(1194,115465033918161135642271766),(1195,1121514518205604009),(1196,29319919527918515213860884),(1197,1013427028241260745),(1198,1153061709319864508),(1199,8302003219252859027591),(1200,3137857),(1201,1153060608130384091),(1202,572025879065829414),(1203,279252317176627220),(1204,10367534088020646502422),(1205,1112492474403037332),(1206,1013427027905683604),(1207,623991905946860888497117528197),(1208,187475122028636),(1209,9445746393866841956512),(1210,84122639433780),(1211,240188478467435059386320781341),(1212,1139547611433074913),(1213,3514653),(1214,8781690632659889864870),(1215,226505905651792),(1216,3320765255823988736044),(1217,140754200223928),(1218,9664667710),(1219,959370087072440467),(1220,959366236432547972),(1221,968384434159108228),(1222,120960709206164),(1223,228704928890960),(1224,1139547610023633044),(1225,1148557009174143191),(1226,119860794851527),(1227,1139527817807241364),(1228,121510330744989),(1229,101715093651496),(1230,1044947826982305928),(1231,3416373),(1232,101716168220792),(1233,1612349146650951731),(1234,463924093772226582),(1235,207265324466224),(1236,139102516387987),(1237,959379434061930643),(1238,3579082725447514095624),(1239,572024230267830320),(1240,29140413972516),(1241,3579082728199984545812),(1242,3514709),(1243,1148557009912398008),(1244,963878634501906565),(1245,3449209),(1246,991294),(1247,680113371110629461),(1248,8120680465),(1249,3579082725447514112020),(1250,3383655),(1251,9445746393866841620625),(1252,1153060607929049303),(1253,139103053660317),(1254,1878047778421514260),(1255,38388006954234393871949872),(1256,1148557008301629628),(1257,83573018345605),(1258,70126220762169645747806343),(1259,136904701452472),(1260,9445872513899069612189),(1261,981901830849675412),(1262,76171071383307859187179668),(1263,572025879065509936),(1264,968358042658717828),(1265,9408979025202096079020),(1266,10478313637148706897932),(1267,3121461),(1268,436896997979660308),(1269,29319919473868719998050326),(1270,117110136283270),(1271,55528894308372),(1272,229256563826780),(1273,1711437685778554909),(1274,1878069769794920477),(1275,193520556761168),(1276,959379434061930644),(1277,9408884439714182652111),(1278,9076811512392852275335),(1279,1878069770264682516),(1280,959350843269759108),(1281,117108257235078),(1282,1121522209820368993),(1283,131406270963909),(1284,2621481),(1285,136901614051380),(1286,69825901371440),(1287,26389956968468),(1288,136901613223960),(1289,153933305790469),(1290,24741763383304),(1291,1955571067137730707464),(1292,2621457),(1293,7416419867934143488133),(1294,1148557008301646014),(1295,1042420777233988328635064721433),(1296,8560320698775009566884),(1297,229251731570708),(1298,9187478466036428349572),(1299,8301994201055535243412),(1300,3137879),(1301,38387896242240905932324934),(1302,21475876912),(1303,3449161),(1304,3579091732649990455304),(1305,3579091732649990471688),(1306,9445881522749001547998),(1307,900803498021822473),(1308,120960574595205),(1309,564564738657337360201624461447),(1310,9298203974172413624516),(1311,120960574726291),(1312,139100905971886),(1313,3449129),(1314,230903952162896),(1315,180876173099088),(1316,436900845800964164),(1317,32644797613791066871996489),(1318,229256563998812),(1319,563017030140936284),(1320,563017030140919888),(1321,178676679950412),(1322,14021128846213328445476),(1323,8560320698775479427205),(1324,31133234447846166000902212),(1325,9335097462319832735945),(1326,208915598884965),(1327,3579073718797545291780),(1328,28186763312),(1329,9445872502353861918877),(1330,140754200363223),(1331,13134545706772720951337),(1332,69827176439900),(1333,69827176439888),(1334,15385147562958229413908),(1335,15385071001765033975876),(1336,71335183677961894102401192),(1337,4058770141607484588068),(1338,118211795779732),(1339,17046446133),(1340,37782510945686461541400649),(1341,1040457422299799716),(1342,3579091739247999860806),(1343,572025880273846364),(1344,4219246329085584953432720050028676),(1345,841883855248088291763160293396),(1346,1914090321282146352),(1347,563009333559525456),(1348,4686036000207494938697),(1349,101716101103669),(1350,140754200363239),(1351,9076843046387410083975),(1352,15301845101),(1353,563017030140674077),(1354,34088417640468),(1355,193520556802121),(1356,85768417288277),(1357,21475344425),(1358,1108003719121936531),(1359,140204578291884),(1360,176480005865580),(1361,68727664902192),(1362,10921373295134076379174),(1363,3578997151558109806600),(1364,1135030266232430748),(1365,7268863942938726662278),(1366,15385071001762416197637),(1367,208915598884909),(1368,3514697),(1369,8523817001),(1370,15053106167432971141196),(1371,68727664844848),(1372,68727664844841),(1373,841883854916015369390571855892),(1374,193520556818449),(1375,1013428127954018461),(1376,900788651461107797),(1377,4685756748439470006278),(1378,218254266122244),(1379,31131979875570177766735876),(1380,37782363340203724858834988),(1381,10920801280799883444249),(1382,1531274456545517588),(1383,1711437685778587740),(1384,122060220711091),(1385,10330559521883244797977),(1386,77380587521246997182128276),(1387,1026930674592751688),(1388,3579091711206292111377),(1389,1148541614467752086),(1390,12101392913613734617113),(1391,1564845),(1392,563000536660877337),(1393,153941761531924),(1394,125357748035653),(1395,572025879401029680),(1396,1612349146651058246),(1397,563017580701925422),(1398,436899747228958790),(1399,1121531562514907305),(1400,9187383865151929393300),(1401,1477234008990990344),(1402,114852565040353889917190173),(1403,3547445),(1404,123709085523984),(1405,563003285439946777),(1406,3800466178930859647044),(1407,810716658913681433),(1408,1477234008990990404),(1409,101716906541081),(1410,3579051196404717559828),(1411,423386197285609492),(1412,9408965512754617892927),(1413,1878069770264682532),(1414,37783433354950489835978772),(1415,1711436585126035539),(1416,1878069771338817604),(1417,217709342736460),(1418,103915996954781),(1419,8389361709),(1420,77077581330138582339649705),(1421,208915598639187),(1422,1878069770264944708),(1423,3726679202636424093766),(1424,3394583752915957219336),(1425,851279296895164548),(1426,8276169015705756936492597941747785),(1427,828761849185280148),(1428,1333121018595975206),(1429,11363577184513824161817),(1430,812187196989031197201966637124),(1431,21475344401),(1432,213856219611140),(1433,8377269068686499480202566817071126),(1434,3481897),(1435,184667377609375752),(1436,279249566853939220),(1437,1585320401457291293),(1438,1031442526463230085),(1439,1261048031395127301),(1440,3394583760612538630164),(1441,27114602623),(1442,193520556802065),(1443,8560320698775009263749),(1444,139103053717710),(1445,1044945627622998097),(1446,563003285104361501),(1447,21475172369),(1448,85767611424789),(1449,40133852299281),(1450,1720444884832018526),(1451,12544348966810663755796),(1452,2878034374362090676251),(1453,1040457422299537541),(1454,1616862093402497118),(1455,1121523316177813670),(1456,631419243840523382536120090759),(1457,3121509),(1458,11363433065476853497862),(1459,1040455223410835663),(1460,1108009218089869510),(1461,9408852905718818472070),(1462,454900949316927529),(1463,1153058410315161801),(1464,1121531562515046584),(1465,9445746396615687774361),(1466,9445746390018416705693),(1467,139654017376430),(1468,32644723813290777401393160),(1469,8117346605888185802900),(1470,15237474527328594370598),(1471,138003474980885),(1472,486428896494166033),(1473,140202699579596),(1474,6789217068524942598277),(1475,8560302670631463428232),(1476,14094924830806597419078),(1477,9445746392767196111008),(1478,9445881507354093650080),(1479,37782916805584029322084372),(1480,1040505),(1481,59378997116976),(1482,102266461036689),(1483,9445746396066401747101),(1484,9334881263145278742681),(1485,76473819383094721889534152),(1486,4464575984433589985302),(1487,572025879065509929),(1488,202317388062737),(1489,1035944471051493460),(1490,1035945576267300947),(1491,959382182505652377),(1492,4686036004055449993264),(1493,1441321209106374676),(1494,1022420481855627428),(1495,1477220814515478536),(1496,1022418282630906004),(1497,968391031027835033),(1498,4612122919274128515092),(1499,1148541614467629206),(1500,1108009218089869447),(1501,136904701190297),(1502,1711436586065502237),(1503,138551150108828),(1504,1711436585125978141),(1505,8449437547608159715461),(1506,572017632124321840),(1507,572013783833624593),(1508,1612349146651205670),(1509,563016479579283476),(1510,8560329696077853819015),(1511,14362534021),(1512,69825901346864),(1513,69825901289520),(1514,13578406989543475290157),(1515,572025877991956509),(1516,1657393389127671825),(1517,8560320698774204096645),(1518,210015244574814),(1519,208915733127260),(1520,31133049917337438513209366),(1521,6051198665896525602885),(1522,1040447525889581191),(1523,1720444885033402430),(1524,210015244755031),(1525,8523817008),(1526,557140121105158536195325821085),(1527,69827377684528),(1528,1130533264211607716),(1529,74357498236005667501834391),(1530,959350843269857414),(1531,9445881522749001416890),(1532,7261357683377394186456381602086956),(1533,222657480679500),(1534,9371972920119111884869),(1535,2080831),(1536,7859141737249454235781),(1537,633901773896644841369205645522),(1538,1153058410314539060),(1539,77380661420849021262217422),(1540,27203930345656096844718084),(1541,68726255525929),(1542,108210962383546307593183300),(1543,3136320334185749331972),(1544,1477234008990973960),(1545,3579051200253008257049),(1546,68725986926665),(1547,69825901371433),(1548,1261030437598470149),(1549,1032498819066746063026261762121),(1550,9335079439123552313501),(1551,1031444175731146949),(1552,9298226492169678004396),(1553,140204713124072),(1554,21762140573662811898560516),(1555,224306882363473),(1556,1139540462862303411),(1557,1261037035473543173),(1558,193520556802139),(1559,68916630976875148285780100),(1560,3023129),(1561,1031448024424554697),(1562,12987768889119206875161),(1563,120960977641668),(1564,1585336894333083733),(1565,9445881522747390746814),(1566,193520556793941),(1567,153937332346899),(1568,130307430523052),(1569,9335065929424986906758),(1570,1044947826981871749),(1571,3547184),(1572,991249),(1573,1787975784867209222),(1574,7674777890300112208007),(1575,1148557009912176828),(1576,1148536116574019785),(1577,762601592786711703620679819284),(1578,4612140928723895656465),(1579,47831507476488),(1580,1823973793681547270),(1581,1612358492500041798),(1582,193520556802127),(1583,1108003719926767687),(1584,32644723754747830737379353),(1585,62871559003799854209179781),(1586,193520556802125),(1587,60755865068526755334267016),(1588,1585335794821406800),(1589,208915733127269),(1590,3579073718800229974060),(1591,1878069770869022805),(1592,3547177),(1593,991273),(1594,139102919499972),(1595,21475221521),(1596,208915598639163),(1597,9408965508355497582782),(1598,1040453574143418569),(1599,1139527814249865237),(1600,563017030408970281),(1601,15385147566807594008644),(1602,1612345298225864751),(1603,96723511450693082978041904),(1604,4612231010613927256137),(1605,841829755485587614731245502468),(1606,21476917296),(1607,13209454080476299665487),(1608,66522131365896),(1609,66522131382280),(1610,11953868506667541897220),(1611,1603340847884836932),(1612,14315123807345938309124),(1613,2515249074903823188992562502352900),(1614,108207937653510898394652755),(1615,1139541013222342862),(1616,563017030140936221),(1617,2140029502325107515398),(1618,1860056472005361702),(1619,4787215711312213236697871265726632),(1620,1711436586065633325),(1621,54504027117297530486450712903350976537),(1622,120960708673620),(1623,2621499),(1624,119996218165268932454457362),(1625,631425591586668718407550746814),(1626,1612345298024521769),(1627,1040449725718405270),(1628,138545243889705),(1629,4612140935322375200841),(1630,871547570167862399491385966636),(1631,1720444884026376251),(1632,14021056788617746817097),(1633,871594416043331936725246484505),(1634,1044945627757215825),(1635,8412674679794329354372),(1636,6896712540378950556703518051475476),(1637,3468379728163981434902),(1638,636378257774015593834987724966),(1639,2693503884329522348057),(1640,1148557009912447198),(1641,2924585),(1642,34086538362900),(1643,1013427027301343385),(1644,13245091034087286947865),(1645,633901773896604306773737439446),(1646,563005485335937092),(1647,8560329699926614810760),(1648,1026937826452086931),(1649,9076798001593969737874),(1650,9445872497405590012092),(1651,572025878663102551),(1652,68727664902206),(1653,1824027674583752780),(1654,196266382622740),(1655,117111143178387),(1656,1657393389127729200),(1657,218254736023556),(1658,1585335794821480533),(1659,1585335794821480477),(1660,9187519006130461589670),(1661,1657385143260422217),(1662,1261055729318830105),(1663,138544975421525),(1664,1878060425020194884),(1665,981902929958609095),(1666,60479649857553),(1667,75264155698150365819379737),(1668,8560293666731079549064),(1669,1044949476249747589),(1670,1031448024021835924),(1671,139644889735209),(1672,69826371108912),(1673,10330361342607443001361),(1674,860291444757594268),(1675,563009332753801245),(1676,108211479504872670568833097),(1677,7674750867053080666247),(1678,139654017458350),(1679,695753433873778332035451092998),(1680,126452360814633),(1681,66526963794000),(1682,9408960997608910299296),(1683,14020088505352013258773),(1684,9408960997608574828742),(1685,8560302679977648226440),(1686,1044949476249731207),(1687,1612345298024800335),(1688,21475205137),(1689,193520556703823),(1690,140202431144134),(1691,881501563282706316697627066372),(1692,3407993),(1693,1711436586065551445),(1694,68727597662291),(1695,9408961004756541432034),(1696,1076486768202145926),(1697,42374213584613603465623160883712041094),(1698,9445746397715535339721),(1699,9335174023513430991036),(1700,1148557009912398039),(1701,572025878461530160),(1702,1139547611433017528),(1703,77380587534781988608811208),(1704,616562149869711466244825415825),(1705,7261357683377394136915135426838572),(1706,4612231009514147192905),(1707,233653603532848),(1708,633901773896604304574043013321),(1709,31133418946813199999639560),(1710,1715924790651093072),(1711,9335174023513430990996),(1712,1333088032106160145),(1713,3579091739247999860758),(1714,1603411766250586180),(1715,66526963810377),(1716,9445881507353288368288),(1717,436899747228958742),(1718,59380138213393),(1719,609136020496080754009288392838),(1720,9187514494832574906515),(1721,1612345298024783945),(1722,1720444883556876350),(1723,12618036868861837647879),(1724,495449291499372592),(1725,30528956027997586645917716),(1726,7932928701997742358663),(1727,1585320400316342301),(1728,455616644918064994844874154076),(1729,828750302635262087),(1730,4612122919274464075798),(1731,77379554481079565893968025),(1732,563009333559525393),(1733,616563962889343858983386161284),(1734,68915560935102388437680260),(1735,1333105624627838993),(1736,484618588364562009499214416022656036053012),(1737,707149264137109638),(1738,1121526065091354820),(1739,1108003720128938134),(1740,194072191795292),(1741,76473745537565033214967956),(1742,436899747497435206),(1743,1720444882952806479),(1744,1842020078028251140),(1745,120960574963781),(1746,120960709206212),(1747,1148557009912316094),(1748,1540282755445891091),(1749,1031445275242807497),(1750,1477220814515544081),(1751,15089675365617135403014),(1752,9445872506202488479932),(1753,21475205161),(1754,12544240884268099248148),(1755,1603340847884836900),(1756,62870636581021727692275848),(1757,76171514145711771711250580),(1758,9224480049372071608498),(1759,120960574963845),(1760,1013427028241186973),(1761,544986138151632964),(1762,13023838211936606199833),(1763,76171514226785362506326217),(1764,990909029500035205),(1765,1603338098971279396),(1766,9408884439714182586569),(1767,990909029164490905),(1768,567044850418962585529831628948),(1769,8302025743298712903840),(1770,8781695141208057897161),(1771,1387155418031472669),(1772,1040449725516660871),(1773,574473397090807682966138028164),(1774,140204712927451),(1775,1031441426750709908),(1776,8560226112736668483719),(1777,8707908163812835532964),(1778,1121531560635736217),(1779,8449568166842304110745),(1780,9298203974172413665476),(1781,20605001558681801257884886238576558084),(1782,1108003719927685270),(1783,1121518367436087446),(1784,8302034753246343700625),(1785,1139528917520588948),(1786,140754200355017),(1787,117112082899092),(1788,207266465685605),(1789,563005485268828233),(1790,1148544913002610895),(1791,9408960992110882447510),(1792,3726679198787932069917),(1793,9187518998432538239112),(1794,9187509991233014669364),(1795,140754200355045),(1796,1265581320789745743),(1797,1842001386330562566),(1798,140204444549345),(1799,1108007568553951367),(1800,130307430326444),(1801,1121518367436087431),(1802,1148549312122708154),(1803,4058770140507771895876),(1804,68726725247017),(1805,77380661420850670529659086),(1806,569512266319569475458969960583),(1807,1139528917520589001),(1808,1139527817807241369),(1809,1139528917520195737),(1810,8560329692229227577479),(1811,138003609215111),(1812,576944441355415021356473294996),(1813,9445872500153832145056),(1814,9371513496330056687701),(1815,8449622213886123122823),(1816,1031445275242733716),(1817,8449599694788474871961),(1818,120960574529683),(1819,16913375373),(1820,1031441426146295955),(1821,4612122918173677101092),(1822,1585335794821341257),(1823,495449290224156713),(1824,1153060607123661005),(1825,7674750867053080682629),(1826,202317522083857),(1827,138554371571901),(1828,1108007568822427783),(1829,463924093772177430),(1830,2695489),(1831,202317522141225),(1832,208915598712883),(1833,4685968444013859700798),(1834,9187519006129790722216),(1835,563006585048571940),(1836,990910129816969369),(1837,1032512118910716580204273639445),(1838,2621631),(1839,64987400661665223802036359),(1840,193520556802135),(1841,609136020754357694537387278470),(1842,990910129817165977),(1843,1031445275377049801),(1844,9445746397715535290528),(1845,1108007568822427798),(1846,1031441426146336915),(1847,64987179224154252015452292),(1848,140204713124024),(1849,126035018141776923609833493),(1850,631423777459952433327421112520),(1851,8560329705974398599375),(1852,1148557009039925461),(1853,7859141737249454194841),(1854,887310291930628229),(1855,8121065517),(1856,7859249834636969386117),(1857,8449622212786611527828),(1858,1108009218089869462),(1859,125359158239381),(1860,9371905340287721914396),(1861,986405430476644500),(1862,9187509990133503131796),(1863,1842018980395655174),(1864,1878069770600489028),(1865,77379554458557169307951257),(1866,123709689569481),(1867,9445881522749001416924),(1868,16040902799),(1869,83021248274452),(1870,13134536697925339783204),(1871,1564793),(1872,1261030437329993745),(1873,9335065929424987136153),(1874,950360688592978068),(1875,69827377766492),(1876,1031442526463664276),(1877,1153058408234393753),(1878,1720497661725851751),(1879,1148554809748234424),(1880,1153058410314768537),(1881,9187523500931043066009),(1882,12544348973408069525524),(1883,8560284658432313163912),(1884,572017632325795902),(1885,810733705035423879),(1886,74357276821027540949966995),(1887,15906668685),(1888,193520556744781),(1889,9335097462319832473769),(1890,77379554481079562739622033),(1891,1153045214430617760),(1892,1787969185918369801),(1893,9445881507354093740192),(1894,1139534415213011092),(1895,9445881514500583710918),(1896,1153061706769506511),(1897,1121518367436087494),(1898,31133566511758590756855830),(1899,56826586148181901351099326660969087020),(1900,9408979023553500029150),(1901,1657393389127729193),(1902,274853822287857171318522200108),(1903,11363649242107862130708),(1904,9445746392766927315089),(1905,983023526799527498958405967942),(1906,1860056472005165118),(1907,1040449725516685447),(1908,12618036865012607426579),(1909,27204041048639637018427396),(1910,13208364209366475923529),(1911,609131486839519485802310082568),(1912,139103322218702),(1913,1324083581899038729),(1914,4612149944719243771921),(1915,29319956358351318570876972),(1916,9445881518899636977883),(1917,12618036865013211799574),(1918,1603336998251765833),(1919,7932928713543084351635),(1920,139652338819167),(1921,9408884439712303276198),(1922,1121518367771648213),(1923,8302034749398522765457),(1924,193520556695625),(1925,911161349673182041492402323532),(1926,8560329705974398263431),(1927,122060220211335),(1928,881443836964103230413219414052),(1929,1040455223679312073),(1930,1720444884026613847),(1931,563010433339490372),(1932,116561655931021),(1933,38386900045993434027507756),(1934,194072191664211),(1935,1387155418434150425),(1936,124832438024648248009474088),(1937,1022438075987951764),(1938,153937466564616),(1939,193520556818509),(1940,9408979023552627572951),(1941,117106310848599),(1942,26105864236),(1943,1121527163998158972),(1944,9335178530960543686844),(1945,8560226109437932544153),(1946,1139528367697231896),(1947,1139547059529613432),(1948,554660008236449403129098764424),(1949,136905774579814),(1950,9408979023552627589277),(1951,562997787881807901),(1952,208915598663771),(1953,8191322730618124664967),(1954,1783478785128718412),(1955,1067476821644779680),(1956,3137663),(1957,990909029500002437),(1958,1540282755446358041),(1959,1540300897388216345),(1960,10920927384338698674184),(1961,9076870068535266394247),(1962,828750302635253896),(1963,66526963793937),(1964,1720444885033345086),(1965,1121522215726686392),(1966,75264118773201901591314632),(1967,4686022490508124454999),(1968,1153058409174081720),(1969,12101528030949210136644),(1970,1932095923027591238),(1971,6247229773136280542348547071582228),(1972,2621487),(1973,1139534415213011140),(1974,1139534415213011077),(1975,8523427210626784854149),(1976,1112492474403037348),(1977,10920801280799883427865),(1978,968358042658816132),(1979,33249260523574189116170278),(1980,208915733127276),(1981,7859159753297432559769),(1982,572013784035156041),(1983,623993417214973532951291658388),(1984,1603338098971090980),(1985,69827377815600),(1986,563005485268770889),(1987,1148541614467727495),(1988,1144052859118870598),(1989,193528878342217),(1990,1139537157682937943),(1991,108211478923908318638039113),(1992,9445872500154502979729),(1993,572025879065829446),(1994,1878047778421514265),(1995,32644723813294625893433412),(1996,22065036237469306539098121),(1997,680113365942738952),(1998,12544240881519320178708),(1999,12544240880419607224340),(2000,169328750534692),(2001,1157563659411448032),(2002,124829523650771927402537022),(2003,1333121018059104264),(2004,10330559500991047294984),(2005,210015244632123),(2006,12101424440460393652249),(2007,102762089251001896586608646),(2008,202317387923497),(2009,1148541614467260563),(2010,3800466178930926551087),(2011,208915598770235),(2012,1720444885033345118),(2013,1657385142253649997),(2014,1585320401457242185),(2015,3320765255823988760620),(2016,202326179127313),(2017,631425591586668726654827495646),(2018,222109872152620),(2019,940940827135494306750597283869),(2020,8120508433),(2021,1612356293946564646),(2022,1540282755446259737),(2023,981901830849675285),(2024,4685936918816468107312),(2025,1612345298024652847),(2026,12545173132139743846429),(2027,9445881518899636953303),(2028,202316515500080),(2029,12544348973407935283220),(2030,140202431144086),(2031,8301994212603360354457),(2033,115465033918169381509677135),(2037,945862663279975253389777682526),(2039,202317387923473),(2040,1387164214124421140),(2049,1387137825308483604),(2051,1842004136720449577),(2052,1783494178157273166),(2053,9335079443514820132892),(2055,26575626284),(2058,1711436584052170821),(2060,123324010841229073163264048),(2064,886398317388639677134995267588),(2069,1657394488773574697),(2073,83568588398613),(2074,98966247743509),(2076,108209708004949294739423255),(2077,15033163863),(2079,169333045501988),(2080,1376377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29d2541cc5d1505 0x11647bc4fe19556 0xd5c28283f488b3 0x3f967db89809ef3) (w 0x221200ec01d0019 0x1a0c2ec4f8d9f1a 0xe8416081510542 0x8e445d855d066e)) (q (w 0x161401381d3043e 0x16242a186131caa 0x18e43c740279c0e 0x16847f3c8610bb3) (w 0x3b0c42f81c50abe 0x2a1a7f4c5890a86 0xa9420484550916 0xf4c2198dbd10a2))) (q (q (w 0x215c1d38afb10a6 0x383407d8d3f0cfa 0x217c2d083c51fd2 0x714761879d0abe) (w 0x16242a186130442 0xaec422847f1c0e 0x30842af4ec38f5a 0x30862c485430f3a)) (q (w 0x3aec0258db90fd9 0x214406c836b16a6 0xf241cd845b1e0a 0x214c2ad85bd077e) (w 0xdae422885f15f6 0xb4c71d848b0911 0x19ec194843310a2 0x8245af836b0aba)))) (q (q (q (w 0x30840d582010416 0x215c42f8afb10a6 0x180c58c8d3f0d06 0x184c7068c2301f6) (w 0xafc70385890a86 0x1eb415d884508fe 0x13e442a420b9d86 0x19fc3eb8f05155e)) (q (w 0xa9414f8dbd15ee 0x12dc219845501b2 0x2ddc11185bf0356 0x150c30985890afe) (w 0x381c34f820116be 0x18e43d682bb108a 0xa96105886110be 0x36432a89e7053d))) (q (q (w 0xe9c33d8d0d0b42 0x217c34f8639054a 0x218415d88451c0e 0x2d7c1f681ab0416) (w 0x16243d682010afe 0x19ea152c5430c26 0x3c3400680d1193e 0xfb4152814310aa)) (q (w 0x184c1008b5f0afe 0xaec15f85890a86 0x183a152cb5b0f5a 0x10c44c6800d0196) (w 0x19840a188551e1a 0xa942af8c210cba 0x16242a1861316b6 0x1eb415d82bf1c0e))))) (q (q (q (q (w 0x342423540cb9d86 0x63c1ae82590872 0x1eb43098337001a 0x63e2c485431e1a) (w 0x12d41d3813907dd 0x304c40f819101aa 0x13d401288510812 0x2440c780090052)) (q (w 0x198c33088571e1a 0xf142de869b07b6 0x184c3ce855f061a 0xafc70385890a86) (w 0x214c1058ec308fe 0x963d682bb0196 0xa7c4cf871d0fb1 0x214c81a80250356))) (q (q (w 0xafc10588610196 0x963d682bb108a 0x1dea014c1d31841 0x2154429849b09d6) (w 0x32e419827510be 0xfaa06ac5b7074d 0x1a0419482910016 0x3541d18433147a)) (q (w 0x1a1433e85430442 0x16f41e48a5681ab 0x32c06a8a710052 0x381c309869f01f6) (w 0x16242a18091004a 0x8d42af402990ae 0x67c263810f046e 0x7b448b891c8197)))) (q (q (q (w 0x22ec67c8b771a3a 0x1a642c485430c26 0x144c7a340d59c0e 0x29c42de83a10746) (w 0x67c06580d5043e 0x145434c82c10fd6 0x381c2c485430052 0x2182014c0250f5a)) (q (w 0x217c703869917de 0x2154012883304ea 0x282402b87228197 0x5b40064057903e) (w 0xf241928191044a 0x1e7451e8e37039a 0x110406c830d1b2a 0x2f6c24d84271d6a))) (q (q (w 0x35658a85890a86 0x1c24380824506a9 0x1d6c49886d90eea 0x173c428805701aa) (w 0x1a7c048849b1a0e 0x151c42980cb10ae 0x20cc70385890a86 0x284442a885f004a)) (q (w 0x15e3d680290526 0xca41558f7f1b29 0x32e3d6858914f6 0x287c34c871f1919) (w 0x28447038d0710ae 0x20cc3d682750526 0x15c0658851004a 0x2fcc6ec40298052)))))) (q (q (q (q (q (w 0x33bc1e6405786d2 0x3406883a7183e 0x9421880571cee 0x15e30985430b12) (w 0x150c02b802b168d 0x2a84181402b8b12 0x333c50882930f42 0x76c31c827517fe)) (q (w 0x15fc69f80c5043e 0x16242a186131176 0x214442f88330f5a 0x15e01280291caa) (w 0x29c40cf80c1046d 0x2ddc28a821f0fd6 0x184c48e869f06c6 0x395470385890a86))) (q (q (w 0xa4015802700ae 0x9e3d680250582 0x215c204849b1af1 0x214c42f85891c1a) (w 0x214402b85bf0056 0xae01280291caa 0xa4c5088a1f14c1 0x1eb40158861004e)) (q (w 0xa472a88511066 0x944198275004a 0x942608832804f 0x381c34d8857140a) (w 0x16240138c2310c2 0x9e57f847e804b 0x2722014c5e70615 0xccc1d3402b8d36)))) (q (q (q (w 0x21cc68b882480af 0x17c451140c5906e 0x2824065caa30e3a 0x17c432a40d184ea) (w 0x3ee0f38f0281ab 0x1e020b6c12d10a9 0x63e0f38c011312 0x27542be85810c16)) (q (w 0x17ac3f685bf04c2 0x1c1a0c8cba10bc6 0x9a42ee8b251f56 0x7a40c741ed8b4e) (w 0x16fc2be85810c16 0xf6c0c881ed1296 0x1dcc1f088fd08ba 0x13a429087790d5a))) (q (q (w 0x3bf412d418f8812 0x23043e686f71b3a 0x23446d483e10eea 0x13a420485210ee6) (w 0xe7c6d084668323 0xde40c883110922 0x28bc0c7833d062e 0x1dcc3bb88d107c2)) (q (w 0x218440f84e90a42 0xf6c15d86db0d16 0x1644309845d0286 0x201c204802510b2) (w 0xb84459800c8287 0x2d0a0c7c2bb0dde 0x3e54422419199d6 0xda43558739031e))))) (q (q (q (q (w 0xc4c609881f067a 0x63e204802510b2 0x12640c88f950e39 0x7b618984091366) (w 0x2d0c7cf842b0d65 0x16402f87251262 0x1484518877f0eea 0x7b6189840903da)) (q (w 0x1a5432180fb0bb5 0x26cc24581ed10c2 0x207c2c88845206a 0x216418988071826) (w 0x9a07dc409004a 0x215c42f852f0576 0x30e44a08520804f 0x1c8c3bf8b431d82))) (q (q (w 0x137c0a486d70db2 0x18244a8846b024a 0xd7423f90350f7a 0x14bc6f2886112ae) (w 0x184c0138c2307b6 0x10f442b8591004a 0x11fc0c780fa804f 0x3ee2978bbb0576)) (q (w 0xcf426f842508d5 0x126c10d8cbb0242 0x3ec0f6c85f031f 0x9c428815910aa) (w 0x215c01288590c26 0x1dd429e8d00804f 0x114c2908d3f061a 0x3c1421884df0d06)))) (q (q (q (w 0x3644f440fb951a 0x2154204815988aa 0x36462981488417 0x9a422d86d915ee) (w 0x178c014830d0f62 0x182404885bf1e2e 0x122c07d88550416 0x217c34f85a31bf6)) (q (w 0x14bc15d8845151a 0x9c429873f100e 0x9442c86130b22 0x3c1207dc8570812) (w 0x10c401283710a22 0x86e36c8ae28417 0x207c3bf8ded01d2 0x134c25e8a97074e))) (q (q (w 0x10c4105848b099e 0x3ec611814310aa 0x184c2c8873f100e 0x14bc15d884510ae) (w 0x207a07dc02710a6 0x50e06c80e9132e 0x103c1cc808b0fd9 0x308c53b420b87ee)) (q (w 0xaec42288570b22 0x380c1d342358a5e 0x10c462882071a6a 0x2a342978ccd06ba) (w 0x2f940ac42078b22 0x207c6e48e35001a 0x82c543848b0946 0x82e26f8b0682b3))))))) (q (q (q (q (q (q (w 0x122c7438b4b150d 0x192406c820b0192 0xa7c0de8da08417 0x3a436c8af70292) (w 0x2a1c40f87d7184e 0x115424584bf0cb6 0x21642d184770416 0xc8c75b84528417)) (q (w 0x3622105c20b074e 0x22c22987ed0916 0x21642d1820b0712 0x1fb413c80288417) (w 0xc9c62285bf07ee 0x10cc0068091074e 0xd641058609086a 0x81c42a815906c2))) (q (q (w 0x8d442f869f0b46 0xaec42280fb10a2 0x1cfc2978a8d100e 0x184c42b802710a6) (w 0x9e01288590b22 0xa631c85a30f1d 0x383434d886110be 0x9442c8591151a)) (q (w 0x38344304027804e 0x116c06c86d28123 0x1f943c6854d061a 0x20cc13a88590b46) (w 0x3c142838fe681f7 0x21642d180fb10aa 0x3ec2458e1881f7 0x3ee42c85a31066)))) (q (q (q (w 0x1b543d48a2f1955 0x102441a86c71f62 0xa4c03385a30316 0x56407d885682b3) (w 0x10f441988591606 0x9455c885881f7 0xf0420f42079066 0x3ec2f682068417)) (q (w 0x3207dc025004e 0x20ca103cdc91c6a 0x302c41942358f6a 0x96e0128859004e) (w 0x9d4152c639156d 0x96c42b8e0d10c2 0x216407d88510b1e 0x3ee0138833004a))) (q (q (w 0x1a9c58980031961 0x1c2c24884a111a2 0xc2c3bd871b0e3e 0x36a4658400389d2) (w 0x62c001881e84b7 0x21841608275183a 0x163c3ef8c2310ae 0x9c419856706e2)) (q (w 0x3ec42f8141004a 0x3dac15483c28007 0x215c34d8991116a 0x55416088550316) (w 0x9401388330006 0xe07d885f0282 0x1c6c47e8bff04dd 0x21840d9871d1182))))) (q (q (q (q (w 0x215c43084e9145a 0x5542c787df1846 0x20cc3da885f04ea 0x3ee0128859004e) (w 0x308c137ca7710ad 0x1ed442f861312f2 0x9442c82ab9066 0x27bc25a8fce85a7)) (q (w 0x37b42b9844f0506 0x217c218827508e2 0x3b3a141c8590f6a 0xe9c43085cd06c6) (w 0x37cc42b8037097a 0x4dc0a88c43131a 0x2154169862b0506 0x28443da885f01f6))) (q (q (w 0x21643098003100e 0xe0138833004a 0x216407dc27516d9 0x9c419885315ca) (w 0xc2c781411422 0x106c29d4151804a 0x5041558a108507 0x9c0a8802510b2)) (q (w 0x14ac0d58ad482a3 0x1bf43788f7301b2 0x217c3a0869b0db2 0xd9c4228c551b5a) (w 0x1b4a155c275100e 0xd9c42280890a56 0x20cc13a8859100e 0x1b4424589468113)))) (q (q (q (w 0x364154814f1642 0x1fb442280670112 0x20cc40383670556 0x106c5ba408990b2) (w 0x6844e38b97074e 0x22442f814b0a56 0x215c15587ed10aa 0x201c1b388450316)) (q (w 0x2164419885115ca 0x239404782508113 0x274265819305ba 0x2fca047c1a10836) (w 0x14145b3846d0c12 0x23c1d3419386c6 0x2b741fb873a811f 0x2da4280833d0a66))) (q (q (w 0x6840c9808f0976 0x168c0a580d90a56 0x22434d862b10be 0x62c42b82ab0fda) (w 0x21445728367108a 0x216401388330c26 0x201c0018853004a 0x207a044c85502a2)) (q (w 0xf1c0068d17019e 0x161c68585a30082 0x149c42f83a70732 0x3c4c0c985290a4a) (w 0x20cc01288590fbe 0xd74238846b0b1e 0x10c6fa86090c26 0x215c0c582c08087)))))) (q (q (q (q (q (w 0x54440380890086 0x94013883310aa 0x2362021c00310a6 0x32e2044c63b09c2) (w 0x1ed4508408f80b6 0x32044c040cf8282 0x273c57385c70b92 0x12942d182750c72)) (q (w 0x52e02d885f0926 0x21445728a6d0491 0x52c43086991bea 0x217c01288590c26) (w 0x163c048415180b6 0x48458688510c72 0x21642d1842702a2 0x16c42f8857004a))) (q (q (w 0x3e9c78d84608123 0xe6c1c88055067a 0x254c220830d0632 0x1f2c3e886fd11a2) (w 0x2b9c2e483f70fae 0x21844e78ba9159e 0x484428858f1c1a 0x9442c85a3084e)) (q (w 0x16c42f827510ae 0x137c1a28ac482a3 0xfdc1fd85372012 0x31543f681a118c2) (w 0x218434c8df510a2 0x37c0a8848b0296 0x345c40f809101de 0x33c403808f10ae)))) (q (q (q (w 0x10c02d885f0b46 0x9442c800310a6 0x922001c0271066 0x216418985a31622) (w 0x15441ed40439066 0x102442b804310be 0x10e21e80250c26 0x16c2a8818b10ad)) (q (w 0x3182047c43d07b6 0x10c047885f0b46 0x9442c8367108a 0x275c42840439066) (w 0xc0138043011f 0x2463da88448087 0x109c24d8121011d 0x9442c805b10be))) (q (q (w 0x16c048885e811f 0x3632048c02510b2 0x1ec6c1800d051a 0x2e0425487ed0fd2) (w 0x275c4288ae50242 0x168c21380d90122 0x9442c805b10be 0x20cc001808f10ae)) (q (w 0x2460218807004e 0x1f545738ca91591 0x26d413a83dd1fc6 0x4843af87a70fba) (w 0x21845368f9d0c72 0x109c4eb82ff10a2 0x216402d885f0b46 0x2440478857004a))))) (q (q (q (q (w 0x23e00180271066 0x18e442c85a319d1 0x217c17f886117fe 0xc04788550aa2) (w 0x17bc5354091804a 0x4dc6c940cf8812 0x2a74238816301bf 0x1543f6833d033a)) (q (w 0x1024608840b0d56 0x52c2788a468297 0x10240678e01103e 0x58c06f8160819f) (w 0x1543f6819d01bf 0x13c45238c110816 0x109421c8e01103e 0x217c7388861019e))) (q (q (w 0x24442b8409031e 0x21544eb885115ca 0x184c0218807011e 0x9442c80271066) (w 0x3b6c42f40438006 0xdc422408f9ce2 0x2b3c42f8d9b1c52 0x2354356808f10c2)) (q (w 0x122c28f87750ef2 0x4d400681131b7e 0x20cc0128859026e 0x214442b8409004e) (w 0xc309863313ae 0x24602188530862 0x33e2188a01198d 0x33c73e811314e9)))) (q (q (q (w 0x10c44eb80251bb2 0x3cbc4f887a68297 0x122c4308575011e 0x137c6df84f11da6) (w 0x52c09b8091019e 0x20cc01288590862 0x214442b8409004e 0x214c309863313ae)) (q (w 0x331a047c0030086 0x25d2048c4571372 0x63451c40cf8f6a 0x362c73d8f7b170a) (w 0x1ed441a8845103e 0x217c06780910c1a 0x2164047885502aa 0x215c0138833004a))) (q (q (w 0x10c42989d710a2 0x564422408f8006 0x24641988590f6a 0x2144429815510be) (w 0x201c0488850819f 0xc4eb8857011e 0x2460218025004e 0x211436a8143029d)) (q (w 0x24442f818b0d8e 0x216406788550862 0x9c4198067004a 0x275c428808f100e) (w 0x215c001804310a6 0xbfc1528860811f 0x217c013883304ea 0x10c429808f0df6)))))))) (q (q (q (q (q (q (q (w 0xe01288590006 0x1eaa012c0d50531 0x1c02013c1b3133e 0x9d41bd40438d6a) (w 0x246269898c811f 0x4944f58c5f0cbd 0x33e20480671dde 0x252206ac18b1089)) (q (w 0x22220a1c28505e6 0x128c70c414b8f6a 0x230446a8a5482a3 0x2bec06a41558b46) (w 0x62e13a884e82b3 0x64e02d8eb510bd 0x3f1a124cb530ffd 0x138440142519e82))) (q (q (w 0xaae2d18c82854b 0xe62160c5a9150d 0xb4e1cb8581140e 0x2444d481190019) (w 0xc5e5578fe48623 0x1ecc14e8549171d 0x195c3eb87cb15ee 0x274a192c4a901ee)) (q (w 0x2d8c56740098012 0x168c1898b10864f 0x13146a7853a8667 0xd8e7ba82a086b3) (w 0xd621b3c74f0a69 0x21121b5c99102ae 0x4d4150437b9fc2 0x10cc74542a186c6)))) (q (q (q (w 0x2c442a5815486c7 0x2f321c4c8d50b46 0x360c00643a3951e 0xaf477f810d00f6) (w 0xaf634a8e9680f7 0x1ee0ce807b1089 0xb4a1e0ce951a15 0x692169c041009a)) (q (w 0xf1e29c83f50152 0x238c30385590569 0x68414143cd8d12 0xf760d08ec48507) (w 0xeae3a583ab0bd5 0xf860a680dd1d91 0x2d121f5c1251bb1 0x32621facea11162))) (q (q (w 0xa0c5c6440b8dfe 0x4fe09f8c068507 0x1a6469289290181 0x34e0698e0c881f) (w 0x1a241d083e909b9 0x211220dcef9180e 0x182449b42bb8576 0x12a442983291b56)) (q (w 0x195432b85a10916 0x18e45aa87dd11aa 0xc42d881f10c2 0x10ae47f8c6a883f) (w 0x2d5442d44419f72 0x18e426f80031e92 0x113e069886110be 0x13060468c671e65))))) (q (q (q (q (w 0x23545888d270531 0xeb40fd44cb933e 0x35621d6c5e50bd6 0x214c26284dd9b56) (w 0x185427ac85500b6 0x166c31685fb0bfe 0x113e227869b10a2 0x385a288c30d0fb5)) (q (w 0x3ccc1cb83f7061a 0xcf44038513811a 0x166c29f85a31f26 0xc42d88590b82) (w 0x11fc5b8452790a2 0x214432785271b8e 0x35140ec83a688ff 0x217c34d84c502fe))) (q (q (w 0x2144227847f02ff 0x18b430a8f3488ff 0x144a293c69b0eaa 0x14fc2d18f93067a) (w 0x2f1c3f645138b82 0x130420e82f909fa 0x166c5788f550246 0x107a091c08d057e)) (q (w 0x2154091819f09fa 0x144c42c85f91eb6 0xafc42f859b0526 0x78428988588247) (w 0x217c2cd8123108a 0x216a091c85101a6 0x201c09181e18006 0x21442cd847f0a4e)))) (q (q (q (w 0x107e29f8cdc8247 0x48e069812310c1 0x38d223fc4b7186d 0x394426544c1898e) (w 0x2182265c5a311aa 0x25847ac40d381a6 0x216c289c2f90fb2 0x34e06985278006)) (q (w 0x18541ed452f90be 0x166c297869b0c5a 0x28643f6452f90a2 0x2b0a2a4c7250a6f) (w 0x30cc695454b869e 0x34c0bf454d8652 0x34e428844f0a5e 0x5fe1d38e951bc1))) (q (q (w 0x113e31c849b1ebd 0x9c42d381b914e5 0x156631f891e8a5f 0x95c1a980071bb5) (w 0xc22b85ff117e 0x95e73683290b2a 0xf8a2b9c61516d1 0x13f451543e389fa)) (q (w 0x15d61a184270c72 0x11522bec4d31b91 0x161e32284bd0192 0x1b022c4ce691da5) (w 0x3be22c7c6150862 0x140e00186110a06 0x16462d185a90641 0x369225ec4bd12c5)))))) (q (q (q (q (q (w 0x17265a485b7983e 0x143446783ed1469 0x97c05945db8c32 0xd5e1ab8e5e8bcf) (w 0x1f822fcc3431e41 0x2afc42246038652 0x46e08d88448c27 0x2daa31fc6991d61)) (q (w 0x3a9a322c1a51476 0x3604422465d8936 0x19ee2478d9c8cc3 0x3ef233ecec90545) (w 0x3c562467f89ce 0x279409781291e8a 0x25ec0a4814f19ee 0x27fc38686d10eea))) (q (q (w 0x3b5a007c4a301d2 0xc2c2fb82850486 0xa645d5848f060a 0x267c4ff88d10e46) (w 0x4a636886cf0dae 0x27fa086c10d1089 0x4a63688129093e 0x39d2097c4050581)) (q (w 0x2112160c3a50a16 0x20ec14c428d851a 0xc1418582431756 0x18ec2478a4e8d03) (w 0x2a4c2f88a948d07 0xcc608983308d0b 0x40fa355c0e91755 0x39fc18586550452)))) (q (q (q (w 0x33406388f68453 0xb7616e88448d8f 0xa420e1c1c31089 0xabc42242918526) (w 0xace1598844855f 0x2112158c2b11089 0xad44224115822a 0xade15b8844856b)) (q (w 0x211208fc293023d 0x42442241018202 0x44608888448213 0x2112154c2a91089) (w 0x71c422411d823a 0xa2e1458844838f 0x21120e4c1c91089 0x74442241cd839a))) (q (q (w 0xb0e14982c283a3 0xba20e9c29303a5 0xb8442242e98526 0x1b6e489884485c3) (w 0x211237ec9251089 0x2ecc422473b974e 0xb7e16f88448e7f 0x21123a0cb271089)) (q (w 0x2f0c422474b9482 0x1d565d688448e9f 0x21123c0cbb11089 0x27b4422478f99c2) (w 0x1e864ec88448f3b 0x21123d5ce331089 0x2aac4224117822e 0x1ef675588448f5b))))) (q (q (q (q (w 0x21123e6cea31089 0x39ec42247db91f2 0x35e06b88448fbf 0x21123f0c9031089) (w 0x3acc42247e59cca 0x1d4e3a988448fd7 0x1da2401cf711089 0xa4c42447698526)) (q (w 0x201614988049077 0x211204dc09b1089 0x1a44422484992d6 0x213e5cc88448d23) (w 0x2112377c6ef1089 0xa4c03545578aae 0x21ce1498d1480d7 0x211206dc29301b5))) (q (q (w 0x1e8c42242d185a2 0xa0614982808f47 0x2112345c68b1089 0x28fc42248b1985e) (w 0xb9e14982e69167 0x211245ac2931645 0x261c42248bb99de 0xb1614982c491b3)) (q (w 0xf2a257c4af1089 0xa4c65343cb8526 0x23e61498eba91cb 0x7a11bc293046d) (w 0x3a94422401f8526 0x1cc6149873091ff 0x2112481cfdf1089 0xf3442249139836)))) (q (q (q (w 0xa4e1498602879b 0x2caa301c63f1089 0x5400984450bee 0x21ec0018878888b) (w 0x21162a18f6e8c7f 0x245e29f85c106a1 0x25cc1f682d70c89 0x264c12e83a10822)) (q (w 0x26441ed8a1d0ba6 0x1a643088b6f10be 0x3bc479446458006 0x264c30c85cd123b) (w 0x2574035874a923f 0x5fc1c9833b0aaa 0x141c5b580071e1e 0xfb420883a11392))) (q (q (w 0x1a5c30c82d70ba6 0x1ae50e899304ba 0x1a5c46d8f37123e 0x320bfc645114a) (w 0xe4c0d280731d02 0xe9c29c868907da 0x38e474a86050bfe 0x38c426387cf1866)) (q (w 0xb5e4b683291bbe 0xb4402a8a810ff5 0x2c2c0ff8d61039a 0x1c7c2b18a430356) (w 0x9d450485a10e3a 0x20fc16b852d1c32 0x182474a8a3d0b32 0x377c6dd848b098e))))))) (q (q (q (q (q (q (w 0x201c61983291c62 0xb5e4b6817f0c9e 0xcee325828b0c1d 0xf1c05485d11c39) (w 0xcec0b980d7001a 0xcac2258387071e 0x14e40ec84c7034a 0x3206bc5090822)) (q (w 0xfb4740839300e6 0x35c22b88bb11c6 0xc09d8a8b034a 0x18b4318837101a6) (w 0x104429c858f0c22 0xe9c28481d9098e 0x151434c896d0a06 0x1edc50440d78006))) (q (q (w 0xb5c06b885c82e7 0x220c2d180c481af 0x214c07588e6818b 0x2d020ecc12d103e) (w 0x122c429842716a2 0x4b40ec84df0a62 0x3a541b880d3018a 0x5fc06b86990a06)) (q (w 0x293438e40c5900e 0x141c298848b1412 0x20cc34c85031d2a 0x314283841b0c6e) (w 0x34c30880030c9e 0x5fc06b869906e2 0x62c3718edc818b 0x62e48a8a91125a)))) (q (q (q (w 0x7f459a87211411 0x1b2405741d980c2 0x62c1ff80a50f62 0x1b8c18c81af1302) (w 0x230446a892d1b6e 0x2b1a052ca91122a 0x1b4469889011f52 0x18417880a50e3a)) (q (w 0x14fc54881b503ba 0x3edc05240af922a 0x2bc184871d11aa 0x1840ec81dd1522) (w 0x9d4001885b0fda 0x68470688531066 0xdc406980c5081e 0x2960bf80d7100e))) (q (q (w 0x1b8c56485ad1301 0x2862057c5a311aa 0x352a062c2790196 0x377a065c2f904f2) (w 0x1143ce84af0c12 0x34e45d83910736 0x1efc0638e0f0019 0x141c30c84311eda)) (q (w 0x954349417f95b6 0x37342e6859312fa 0x11ac304860508da 0x395a0c5c35d0c36) (w 0x127c09741b98372 0x128c6ae89f283b3 0x325c5b1865884ab 0xb5e2188c5084f3))))) (q (q (q (q (w 0x182408988b50ac5 0x96a195c45308b6 0x1c6c38f88d10d4e 0xc146d98fc484b7) (w 0x13a438b8b1304b6 0x23a212dc4a10922 0x1c0c3848ac518b2 0x98c60c82f31f8a)) (q (w 0x1c2c70483051b66 0x328212dc4e904b6 0x2354012433b8bde 0x23e400e4025933e) (w 0x36ac2a68e31086a 0xf1e218895a8723 0x216a1ffcf1310b5 0xe9a208c43116ce))) (q (q (w 0x10c44ad841107fe 0x104668d8d9687ff 0xa0423980c9074d 0xf1c21885fb1b7e) (w 0x3a1468184708193 0xe3221ac9fd0272 0xb3c708866f0d3a 0x6920b8c1710442)) (q (w 0x175410f82530e32 0xe9c74a8dd31ef2 0x10402381710912 0x114c006895f08d2) (w 0x17ec30a86191b7e 0x159c7338431086a 0x39aa0b8c3c707fe 0x11cc1d385010192)))) (q (q (q (w 0xf1c00588b3018e 0x4dc4af400b82e2 0xf1c7a58103001a 0x18842a487c48193) (w 0x11a46f8885d02e3 0x2c30a83c712be 0x41c6e4800d0192 0x41c21a80c90016)) (q (w 0xf1c21880c90016 0x29fa005c43108aa 0x227c45188970b46 0xc9c49640c99142) (w 0x94e430885910be 0x3aa422b80c9061a 0xb5c2398b67018e 0x122c21883a70b1e))) (q (q (w 0x2c26184b7098a 0xe4c787801c818f 0x10c41948ddf003b 0x76228801c859f) (w 0xc3416782d704a5 0x74064843108ae 0xb5c2828b67059e 0xe9c74a8d030b1e)) (q (w 0x12dc262848b0862 0x2e063800b0986 0x7625c84c91a05 0x217a063c48b1be1) (w 0x9640b5405b80b6 0x94e30082b28193 0x1e7a125c5070495 0x5ca167c99f1262)))))) (q (q (q (q (q (w 0x6ac3a2432781b2 0x237c65f8934871b 0x9c41fd840311fa 0x237470b878304d2) (w 0x170429f831311e6 0xffe2158f58878f 0x4162d1849b0209 0x3f2a215c2771295)) (q (w 0x396c748443583f6 0xdda225c49b115e 0xdde18282631b66 0x1146170810d0561) (w 0x377a234c6670b79 0xb0c0af4473821e 0x8f40164489979e 0x32016c1cf0ac6))) (q (q (w 0x16541ad8a030912 0x379c19483930736 0x73e2188e6d117e 0x74416884690569) (w 0x34718802d039e 0x18341d0835b1406 0x39b445f83930c12 0x139c128402d8652)) (q (w 0x20dc41c881b0a3a 0x1c9446a893f1412 0x18843e287bb0f86 0x1344267885f10ba) (w 0x379c3d589030916 0xb421983a70b2a 0x22fc194839b0862 0x8bc79c41cf9cda)))) (q (q (q (w 0xf240ad856303a6 0xedc22684d10986 0x10c41b7804b009e 0xca41c9839b0b16) (w 0xe9c0e783cb117e 0x18247368433005a 0x34445241d19bce 0x16cc06c9041107e)) (q (w 0x74471888e50b42 0x165401683a7039e 0x18241948de70736 0xb673688bf0866) (w 0x5ca068c3bd09b5 0x224441681cf8946 0xa4c2ca883f114a 0x3a540688e3101b2))) (q (q (w 0x16f20e8c433005a 0xf4c49b81c5077e 0x8be01686090652 0x20fc5a78b0b0e39) (w 0x241c7e188a6847b 0x8f40d585630b42 0xf9c3fd801f113e 0x22941f4841307ca)) (q (w 0x27e412b848b074e 0xca40e8810f1b9e 0xfdc30486050bfe 0x10c4219802d1d2a) (w 0x3f0c43041d1845e 0x1f0435685e90b82 0x223c3fa82770c42 0xf9c00f8d231072))))) (q (q (q (q (w 0xe9c1f4841307ca 0x18142ff848b077a 0x10cc0168e9507ee 0x32d200fc1d10c3a) (w 0x400c14c877d0bea 0x1ee457b89c5045f 0x223c11ec6210f8a 0x99407142519072)) (q (w 0x99625189fe81c7 0x994415823d1035 0x9de12886210f76 0x2282168c49112ed) (w 0xbc13b8841047a 0x373c00680d90b16 0x7c7a58e310526 0x10cc0168e950652))) (q (q (w 0x265200fc1d11cda 0x166449b8397077e 0x22fc21986090652 0x26520e8c02d1cda) (w 0x8f6304839714b6 0x2d241df832b1e61 0x9de2198605074e 0x1441b8fc90fe5)) (q (w 0x9dc209843110ba 0xca400f823d0b2a 0x39b4219802d117e 0x17044d3401f83a2) (w 0x223c44a82750c42 0x122c1fb8d231072 0x9de0028854847b 0x217411e86890d46)))) (q (q (q (w 0xf941f383970b16 0xef412b83a707d2 0x74400f87ab022a 0x10c445f802d1d2a) (w 0xca42ff86050866 0x8bc41b401f9cda 0x108c55480051f1a 0x27143e28af7077a)) (q (w 0x2222016c6210f72 0x746440882504ca 0x1eec4ff8f570ff9 0xd6c5a482510c42) (w 0xbc245802d0726 0x130c74a8792805b 0x1dc6d583291866 0x7c1ca8e6d001a))) (q (q (w 0x95e2098c4c847b 0x2d240e88e6104a1 0x1eec3e1893f04ae 0x122c06c802d0c42) (w 0x3892016c077005e 0x11f406841d18b16 0xd5c23683931692 0x94603b813706be)) (q (w 0x2c410b402d805a 0x71405140b182c2 0xb545ca82130166 0x3be4058815705fa) (w 0x120430586a305d2 0x231c51e847d0906 0x13c028804b0846 0xe5c55483bd01a2))))))))) (q (q (q (q (q (q (q (q (w 0xb42cc85531bce 0x7446ef873b0c3a 0x39b4006823d00ee 0x7c2398dab072a) (w 0x2684058402d8652 0xef402780510846 0x154c6f383971552 0x3411e80770b32)) (q (w 0x11cc6d583951cda 0x12e0168329003e 0x22944538f0104a9 0x2dbc77c8891105a) (w 0x994275894e809f 0x384448882d114a 0x14642a80d9009e 0x1445b886a3009d))) (q (q (w 0x2d241d388c708fa 0x377c39d838b07ca 0x94403b81d10916 0xe54736800d047a) (w 0xfdc016832908e6 0x13e00f8dab077a 0x22445a481cf1149 0x252028c83f105a)) (q (w 0x1de437086ad01c6 0x1fec275851f0efe 0x20fc02883d10826 0x1654448889f105a) (w 0x1cec1fb804f072e 0x7442458ddf01b2 0x944016885500ee 0xe54736800d047a)))) (q (q (q (w 0xca400f84731b56 0xd6c028404f8096 0x13c1cd83930b2a 0x1dc11e802d0096) (w 0xca439d8e6d001a 0x377c06c839508e6 0x1f5200fc01f1b56 0x41c71c402d8ade)) (q (w 0x13e03982568097 0x14646888fd12a9 0x3aa43f081090019 0x77c0ee8b6480ef) (w 0x1e443eb857115ee 0x170431c89ff0cae 0x3e097800e812b 0x28e1aa87091c15))) (q (q (w 0x1c02058c5790ed9 0x2ba423040a38146 0x170c1a488d1138a 0x284c02140e189ce) (w 0x1eba021c6d7127e 0x38e24f85a9161e 0x10e3b28d770085 0x13ac79388d701c5)) (q (w 0x1f8c78a84b281c7 0x358c3b987651e4e 0x13a42e0805108c6 0x17040284107934a) (w 0xd435a405189d2 0x7360e682b4825f 0x2f7205bc261016d 0x176c2e441cf929a))))) (q (q (q (q (w 0x13e43eb8aae83a3 0xe02128c63915ee 0x3a5429842559c9a 0xa4e30882bc84af) (w 0xb8201ec03d1945 0x19d47f585f1119a 0x14342858c9e857b 0xba607886f085ab)) (q (w 0x235407885111f29 0xcae2258d3885fb 0xbf21aac3fb0bc5 0xbf63e287bb15ee) (w 0x18542b98bb906d9 0x14c420b899486af 0xd421b6c60508d6 0x19dc10e85ed0e5e))) (q (q (w 0x2f5c02d4351997e 0xe2e79f805a86df 0xd5a1c9cc311c89 0x354a1abc003074a) (w 0x9a47ec43959fa6 0x1ac437f83f90a32 0x1ab446981c10dca 0x18f44988b0b127e)) (q (w 0x1f0c3e085ef0c76 0x151c31186cb0f76 0x8b21d0c8af01f2 0x1b2c1d087bb0be2) (w 0x3ab464e422d8c46 0x25e21d0c5c10bde 0x38321d2c5950c2a 0x27d469c43b78b2a)))) (q (q (q (w 0x341968e42877b 0x17b46b2866e877f 0x140c12b43c98c6e 0x2942078699030e) (w 0x3ae0758d90830f 0x141c34b8ddd04ad 0x19b41e18b9a84af 0x19b21e1c4c519ca)) (q (w 0xf2e32185d70ed2 0x19b21e9cb5d18b5 0x5d21f2c66b1882 0x5d62e089c511fa) (w 0xa5a20bc63b1a75 0x312c0e0834d1346 0x3bda14bc6e701f2 0x66a1a6ccbd1e12))) (q (q (w 0xa1c0d8822f158e 0xa6414f85f5050a 0xde4008812e8337 0x33fc429412f8706) (w 0xa1e7db8704845f 0x1eea211ca9910a5 0x370c31185ef03aa 0x24c446a88b883ab)) (q (w 0x112e00088548867 0xd7415c444d90a6 0x118621387588573 0x53c2b48a850da9) (w 0x9d403388fb0aee 0x11ce2068fee88d3 0x23543e28725075d 0xebe3e1893f0f76)))))) (q (q (q (q (q (w 0xac210cc2191065 0x72441944818c16 0x120e30682b08393 0x406080828d0565) (w 0xf3a04dc10d0135 0x120c23843cf8b42 0x11c609b815f008a 0x20ca158c6070561)) (q (w 0x13ec231448395de 0x195c32d8d3d15d6 0x1d603a88328913 0x12be00181351ae1) (w 0x216a25ccc030cd1 0x366428f44c99efa 0x13e606c819a899f 0x142642c801f10a1))) (q (q (w 0x289a091c1230469 0x128c32d4235821e 0x85610a88328a23 0x10c470f85871a05) (w 0xbcc803454986be 0x98e13183050616 0x3d622a6c4a314a1 0x23f47db8aaf072a)) (q (w 0x1e9c3d288d5138a 0x241c2f1849f091e 0x102431c85a30a7e 0x24b445143958b82) (w 0xf6a2a9c8a9113a 0x29122aac855000a 0x1c1c4c08c2709de 0x189c3a489bb04e2)))) (q (q (q (w 0xbc417a8499091a 0x155450e885710a6 0x26022b4c2ef17fe 0x1014178893f187a) (w 0x348c4de87c307fa 0x15be13882690c4e 0x1f0c36c893f1869 0x214c42e861f0f8a)) (q (w 0x1fb40ce809a8ae7 0x3ec45d088331336 0x145417086710b42 0x161e7a086828137) (w 0x2aa2c7c3131f29 0x1a642814047808e 0x140e0018f5c8157 0xb022d6c6191fad))) (q (q (w 0x14340c542c18c32 0x17260018e1a8317 0x32ca2e8cbb500b5 0xc2e545d58006) (w 0x3360668ebc8b97 0xa0a19fc4e7067d 0x18a46a142838342 0x15ee30b857a8baf)) (q (w 0x222287cd510a1d 0xdac37d4089891e 0x29630e80a486d7 0xb122f0c5a90bc1) (w 0x8ac7df42c58016 0xeae2d283aa8457 0xdb2222c0ef0889 0x170427b436d8bf6))))) (q (q (q (q (w 0xafe15f883289ef 0x194473946018c6a 0x24c29f8ed511e6 0x1e5439e81f51066) (w 0x23046e589230ec6 0x16c2138efb0ebe 0x9f441940938626 0x70e0e1883283eb)) (q (w 0x20ca13ec5971065 0x163441945978b36 0x16662cc88328b1b 0x20ca2c9c5931065) (w 0x814419427b84f6 0x21e0438832840b 0x20ca045c08b1065 0x204419408d811a))) (q (q (w 0x1f603e88328103 0x20ca038c0711065 0x71c419407980f2 0x7960f28832838f) (w 0x20ca0f3c1e71065 0x71441941e983d2 0x72e0e58832838b 0x20ca042c0851065)) (q (w 0x80441942098412 0x83610688328403 0x20ca101c2031065 0x83c41942bb8576) (w 0x85e10b8832841f 0x7ba109c2131065 0x7cc0eb41ef83e6 0x74e0f981d283af)))) (q (q (q (w 0x16722cdc1f30b3d 0x7cc545459d83e6 0x7ce0f982c28b3f 0x30b2083c05b020d) (w 0x8e40e942c3891e 0x18ca2aec55d0ac2 0x18a630a860f857e 0x1eec46a8f41075d)) (q (w 0x1f0c49f852307aa 0x1f8c3cb8b88875f 0x18d624d865a87ab 0xc7e2d485a3063d) (w 0x5740ad81f30119 0x72c196896e83e7 0x12a41898278865b 0x16407e81448c8b))) (q (q (w 0x1b443c882431286 0x14fc0128ce91546 0x31b207ec2990be2 0x3ba4426414585ea) (w 0x19c1a187611486 0x1c12325ca2f0d5e 0x170c1aa465197f6 0x1cb41fd832086ab)) (q (w 0x16476486b51626 0xfc05c432180be 0x4b4404403f817a 0x205c002880a8173) (w 0x15545f4885e817b 0x117430f87b911fa 0x199e25b83a68cb3 0xfa41d18d0b0019))))))) (q (q (q (q (q (q (w 0x5ac2c5854304b2 0x37220b5c35d0c36 0x12fc0b742599332 0x5be16b82591a6a) (w 0x3bd21d1c9cb0ce1 0x166c15f43e997c6 0x12fe00186310c5a 0x322c5c27d0c51)) (q (w 0x3f2042c08500f2 0x3f63c68af70b46 0x2ba08cc1191449 0x2be2d188d51f6e) (w 0xdf46c7830d0719 0xdf60328a2f1486 0x115411b86090abd 0x74621881d0871b))) (q (q (w 0x183a314cb5902f5 0x19b613e866b8c22 0x297406c86df0229 0x365a33ac8d50712) (w 0x72c5a3469d9ade 0x365a357c58d0a86 0xeb2364c35f0082 0x38647db863b035e)) (q (w 0x9d42d18a5d02aa 0x1c84356871d11aa 0xaec31941af9412 0xe843d943ad8b2e) (w 0x35d21d0c9c511fa 0x1cfa365c8fd1f4a 0x4443a746d5866a 0x76c13082168dbf)))) (q (q (q (w 0x1b8e0e487ea83b7 0x1bc608881c7056d 0x1c6a37fc5970c65 0x9c37a46cb8d96) (w 0x1576304855c8e03 0x365a34ec4310d39 0xaca020c041008a 0x266c3c7828d0392)) (q (w 0x1b8e13e86e2808b 0x852384c08102c5 0x223a126c219049a 0x1704128470b87c6) (w 0x3e846d7839e84a3 0x3238cc6bd0b52 0x1d4040820d0202 0x22ac0cb89bc841b))) (q (q (w 0x188c3dc88d1173a 0x1740d88a16832f 0xca42ae84528e7b 0xb341f2455d8b2a) (w 0xefa166c2fb15be 0x179a1dfc4391256 0xb32003c00700fa 0x3b4412e8643077e)) (q (w 0x264c77883f30bb6 0x287412b801d0a0e 0x141c7c38e62803b 0x1a3c1f682578c32) (w 0xefe28384310de6 0x1e7422a8df70ccd 0x14d425b8e9487cb 0xfce5c587cf0a72))))) (q (q (q (q (w 0x98405d820b0165 0x82e2df8e990bd2 0x359c26f8b090609 0x1fb4043820b0bb7) (w 0x1f0439286ad1892 0x214431384090f8a 0x1a8c321861910ae 0x108c16d420b8c3a)) (q (w 0x157a2f3c85710a2 0x320e2c5b5038a 0x199e03a85b58102 0x8e611982390431) (w 0x6743f68fc10bb5 0x1f042f387250d5a 0x2144313820b0f8a 0x1874351864310ae))) (q (q (w 0x187435185550c32 0x122c48988588417 0xb84427809b0392 0x1eec3e085e70d5a) (w 0x2144429861f0812 0x26e4cd861d10ae 0x215c4288573100d 0x240418245738c3a)) (q (w 0x82e10585728bb7 0x359c26f8e5d1875 0x214431387c50e4a 0x82e2aa88570416) (w 0x8bc082822d10b1 0x2144429885f10b6 0x17d414c420b8416 0x26043818d73052e)))) (q (q (q (w 0x82c42b422d83f6 0x8bc16d409b8136 0x26e42b809b10a2 0xc2c105c75d073d) (w 0x26e04d8572852f 0x11aa0fac1f5041d 0x1a3c3028e271a82 0x2872235c6190d1a)) (q (w 0x1f3a347c85f1d3e 0x190c34b8f3d09aa 0x26c347844c8e8b 0x9a4657822c8e9f) (w 0x2bdc39287490452 0x105c3dc89c50f8a 0x1eec46a89311982 0x2162116c5470c4e))) (q (q (w 0x216c11687598996 0x21443a786270f76 0x3d0c2da8162845b 0x16d64cd810d033e) (w 0x235418687810e85 0x1eec58e80d90392 0x187c2548bcb10b2 0x16d442d881f1912)) (q (w 0x1d3c1168fb31336 0xe9a04dc09b0a0e 0xfc05d809d0152 0x240204ec415007f) (w 0x3244488827100be 0x324a054c9bd0e92 0x2ee48087031d92 0x32bc07782f504e2)))))) (q (q (q (q (q (w 0x30fc05489bd0e92 0x189c3e286d90e4a 0x2144225809b100e 0x37407680ba8137) (w 0x2a417882f50452 0x23543e28af70e4a 0x214a054c6210f76 0x35cc35e409b8136)) (q (w 0x17bc2f9842d0caa 0x1eec46a819705e2 0x1ee44e28343048e 0x177477640bb8c3e) (w 0x17bc2f983030caa 0x1f1439281970176 0x1ee44e287bb11aa 0x2f2c40f40bb8c3e))) (q (q (w 0x286c7aa8e6e81db 0x65e0ce817081df 0x14843f683f7007d 0x262c23684df157a) (w 0x3f7404180ff001a 0x31ea01fc61d03e6 0x1c290804709be 0x2641fb84130166)) (q (w 0x4dc09a800d18c6 0x1d22003c08d007e 0x31243f6800704c2 0x3f5440f87c3127e) (w 0x1f1457b87bb1262 0xcaa003c6430c4e 0x217c32d8a910b32 0x23540cb8007045e)))) (q (q (q (w 0x1eec4988fd5103e 0x215c31387c515ee 0xff469940078136 0xc141788296807f) (w 0x1c94760803f008f 0x1f0c49f8c3d0f8a 0x270461240838c4e 0x30fc22280311202)) (q (w 0x1c9464889111756 0x24c43e28af70db2 0x20ec40786270f76 0x1c04d83710106) (w 0x309463b8702800f 0x111461f812b19e6 0x24c40788bab1e3e 0x1f143dd87250db2))) (q (q (w 0x3c43118c911222 0x26631187c515ee 0xcb200ec6970039 0x38bc2cc800d0216) (w 0xef4046881f0eb2 0x1eec7d9801d10be 0x1e04d80070c4e 0x1c40383710131)) (q (w 0x1e22688530136 0x26f43a485690add 0x3324691409990ae 0x207c211852b1676) (w 0x26442f4197900e 0x8bc1d78cf48133 0x187c3e1893f10ae 0x3204cc0990c9e))))) (q (q (q (q (w 0x4dc09a824d038e 0x36421d419d9336 0x2344cd819d02be 0x26c00e806a833b) (w 0x1664254819c80d7 0x3ecc2da8859103e 0x67642f8507100e 0x3ecc2da8bc1103d)) (q (w 0x6742d188070a0e 0x12ec5f6419d90be 0x22c6f881a10732 0x23540ce41f3883a) (w 0x1ac04d861f0f76 0x14da003c0070132 0x3b20cec59903e6 0x141c0ce80ed8a56))) (q (q (w 0x189c3e287250282 0x31c32d419d90be 0x5040768a910a6e 0x1eec46a87c50e4a) (w 0x141c42f819d0c4e 0x264035809b000e 0x2c4c2d4865a800f 0x1e82035d009082e)) (q (w 0x1c22640998c86 0x235458d8fda800f 0x214a04dc49b1262 0x20c42b4007800e) (w 0x160c1b4825e8107 0x1582024c0490afe 0x1592063cfdd00ae 0x1fb41fb85a1016a)))) (q (q (q (w 0x98472285e90bca 0x85410985bf02a6 0x72c2c685430afe 0x81478c80b2816b) (w 0x58c4b783a711ea 0x304085809f0a66 0x217c326881f033e 0x189c3e086ad016a)) (q (w 0x31c0248fb30cce 0x27ec28382a10396 0x247c30b858d0a86 0x20c4038851000e) (w 0x1eec3ac885e8167 0x1c059891f0c4e 0xbf434740b38106 0x1a3a05ac58d0c4e))) (q (q (w 0x189c3dd88590996 0x20c00380b3016a 0x72c42240b3889a 0x89421b828f001a) (w 0x164c52d81c5074e 0x24f40f381e90a86 0x62c4ce83a6816b 0xd742c9808d1a6a)) (q (w 0x10e4169800c818f 0xd7415c8bb70782 0x3a5429d40ed9e26 0x164c076844c8217) (w 0x20e04180070166 0x32059c59301d9 0xa2c0e1820316c2 0x1bbc42786f10902)))))))) (q (q (q (q (q (q (w 0x266c170810d08a2 0x3b604180070bce 0x3411285cf1ea5 0x1bc4240828b0386) (w 0x43422886ef109e 0x179c4cd861705c2 0x20c003885f01da 0x373405a40ed8ae6)) (q (w 0x2d62c986170a86 0x179402483f7016d 0x19c42d08ebf0bc6 0x37546e685bf1396) (w 0xb842c986170c3a 0x297a024c0b50116 0x16842908c3f080e 0x123423a867109be))) (q (q (w 0x2a0c09280310916 0x215c30e89111922 0x230449887c50db2 0x189c3e1893f0f76) (w 0x16842e683a2816f 0x6ac100854f0b02 0x2dc06c8481056a 0x12430586090a7a)) (q (w 0x1fb417080b510b2 0x1ab47608c49032e 0x1b6449888c1127e 0x1f143dd87c30f82) (w 0x187442b88070c4e 0xd742c980830c2e 0x217c00380ed018e 0x21446aa88588093)))) (q (q (q (w 0x391c15b40b590ae 0x157c2b08585078a 0x2de2a1858d0392 0x15cc327899b016a) (w 0x2d60248083000e 0x15842d0830d03a9 0x31e2a181c90abe 0xff43928f69015d)) (q (w 0x189c69187c50f76 0x8bc58b80c710b2 0x2d42c9864f10ae 0x12604180070092) (w 0x10ca057c28b055d 0x217a05ac5a1061a 0x12422640c78aaa 0x12448f885e8093))) (q (q (w 0x242bd40ed800e 0x10dc109899b05f6 0x88411982390c92 0xcdc0108057043e) (w 0x15844fd83c50b7a 0x150c2c681c90abe 0x12448f80b30a0e 0x2162010c0070106)) (q (w 0x2b9402bca911272 0x1c02480210166 0x82a003c44d01da 0xbc423c84ef093e) (w 0x26f46b38d230e92 0x2a44de40218812 0x1e00388528093 0x1a041d0030601))))) (q (q (q (q (w 0x92c2e9400798e6 0x9d404140a98d2e 0x20e57b86d90e4a 0x2ce760803f1985) (w 0xa2c2ea8e150d11 0xb740e640ed8c0e 0x65e3aa85848317 0xd3204cc6970131)) (q (w 0x127c632419d9c7a 0x264c1f7891c838b 0x90c0ce41cb8c32 0x26f417887490452) (w 0x736178834c833b 0x454332847106f5 0x36fc4f041d58fca 0x137c245846f1c1e))) (q (q (w 0x21442048d671a46 0x1c30c843110ae 0x2e0c2a486f283d3 0x217a0f9c6191c3e) (w 0x1eec57b85090cea 0xdc40f9861f0f8a 0x3eea0f4c00703d2 0x1e143498c9b0b7e)) (q (w 0x11e4321864f05de 0x3c244de820189be 0x1f0c49f87c50db2 0x17c02c87c10d5a) (w 0x10c46b384df0302 0x102430f8619000e 0x201c101c2db10ae 0x7a60f4885710a2)))) (q (q (q (w 0x1c6038807d0019 0x7a4010c02110bd 0xa5a03ec85710a2 0x24fc01f8caf0586) (w 0x189c3e287c30e4a 0xe9c1d481f310be 0x215c00382d70b5a 0x1c30e81f30d46)) (q (w 0x804182407d80fa 0x10240c0805900be 0x10c430c8d67152e 0x1f1436c8725000e) (w 0x24fc01f87c10d5a 0x244202cc6270f86 0x2bdc3928bab0bb6 0x53c02f86270f8a))) (q (q (w 0x60631387c50db2 0x21441218e3d0399 0x1c943a48229060a 0x1eec46a87c515ee) (w 0x7a631187c3127e 0x24fc67b84a3075d 0x2cf442c42018f86 0x19d47d98a03001a)) (q (w 0x1c2188f87100e 0x1bcc1f68ed910be 0x1eec57b8619000e 0x10c412b86270f8a) (w 0x217a102c07d000e 0xfb476c822d8092 0x10c412b86190de6 0x2144003820500fa)))))) (q (q (q (q (q (w 0xc8431d86568467 0x217c1558139017e 0x10f41bc837f0806 0x122c53a830d0282) (w 0x1eec46a843108aa 0x214431387c31562 0xfb476c82330f3a 0x95c7c386f3067a)) (q (w 0x10c430c807d15b6 0x1f205fc205000e 0x2fe05f80070016 0xa846fe8b491b7d) (w 0x16442841398862 0x201c05f800718fa 0x215c05f80070272 0x215c010885080b3))) (q (q (w 0x8600380bf18fa 0x15c42f405980b2 0xe9c25b845b061a 0xa8419881130d5e) (w 0x10c45b38f871886 0x15e0038059017e 0x2d9c11686191239 0x214440380070862)) (q (w 0x1c02c80bf18fa 0x71c3ef405780ae 0x18644cd82a101da 0x187440381390d46) (w 0x80c0038057017e 0x2fc63e885710a2 0xf92010c021000e 0x1662188f8716ce)))) (q (q (q (w 0x1c05f80570042 0x262c4d58d028043 0x15e16b825902de 0x215a010cc730041) (w 0x8428384df1ace 0x10c408a8df6817f 0x205c70f880881db 0x37dc6df8a008227)) (q (w 0x44e21881131dce 0x32bc11481451379 0x23543e28af70e4a 0x1f0c49f82c30f76) (w 0x148424581130c4e 0x189c3e1893f0a3a 0x141c26f800700fa 0x84286850b074e))) (q (q (w 0x31743144113817e 0x1c3417a877512f6 0x4e6251868513fe 0x1e744c580d10821) (w 0x37dc45d84530236 0x20243f08e1f0646 0x10c430c811301da 0x142c1d38507000e)) (q (w 0x34605f80210a1a 0x1f205fc0bf10a1 0x3644888125196e 0x24fc28e848b08b6) (w 0x34426f86270f86 0x142c1d383230a0e 0x2fc00380210a1a 0x84283885680fb))))) (q (q (w 0x1bc43f402180fa 0x33ec1dc819080df 0x2fe204902a80fb 0x2174068ce7110c1) (w 0x5161428a948227 0x2e0c26a8a4b10b1 0x190c42d85a109be 0xc48582930d2a)) (w 0x217c245885d10c2 0x16f8936 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,2040039),(2,139102516093015),(3,17114497145),(4,10201784453),(5,123709488275657),(7,37782510945686459393482777),(11,3578997139463481761797),(12,27203930345656096844718101),(14,9408979012007084236953),(15,125908377215129),(16,17114521721),(18,1878069771338424340),(19,15385575466496554344489),(20,8523849829),(21,1139547610023682263),(22,209463475404887),(27,8523620405),(30,2619698892536864374823),(31,23623114831),(32,1108003720128438407),(33,8701463236109806903755291890991122),(34,64382679281240604087320616),(35,175927900880972),(36,563016478774173721),(37,1031441426146369683),(39,932355636938809479),(40,15237582618668124790806),(43,9408807868623234850973),(44,9408879932815282184244),(45,8322211925),(53,1783634368037298254),(55,9371900838335818244189),(56,80274080735272),(58,84121834545192),(59,8449577176790337634356),(60,110510113611816),(61,9187446908949172985908),(62,911220587665577496673658839113),(64,84121834528808),(65,15975263202940607995924),(66,110510717607976),(67,84122371432488),(68,563009333559517271),(69,110510650499112),(70,110511187370024),(71,3407913),(72,1139528917520195732),(73,3800484190580992712726),(74,314474552710793195822436917268),(75,238710573406298120),(76,1148557008301170740),(77,1878069770600488980),(78,557138910629564697202163515527),(79,1013422626637553797),(80,27203967239142594794635270),(81,871594417076403652994768642073),(82,77078208505925740832948372),(84,9408979014756534509728),(85,140204444491995),(86,436896997912944662),(87,846779546632224820),(88,103373488217656165558485017),(89,12987768889119206613017),(90,15385652018895737552981),(91,623991603715478062227486310440),(92,900803494196871191),(93,563016480787718217),(94,5608368711287790272536),(95,13577375652034265030697),(96,123709890871453),(98,563009330606145553),(99,14362312825),(100,9371986446866886279369),(101,69827377741841),(102,9076816018191837995155),(103,74356870952060642312658969),(104,139104932528254),(105,70126147105815334437290036),(106,8412152194057900466201),(107,77077322994643010936012920),(109,9334737104521325355032),(111,64986551926767705566363784),(112,1860043277463117903),(113,563003285574361113),(117,484618588364562009499214416022656036085785),(118,968391031631585332),(119,64987179224154252283945096),(125,55529901039657),(126,883926970782108656321947705364),(128,828752501658509364),(130,4612149944720854523977),(131,314474250479360819511074979862),(132,117107988783156),(133,9445746396616359223456),(134,86321931657268),(136,84122639835188),(137,139100569976952),(138,117108257234996),(139,86321663098932),(140,9187478466036428415125),(141,117108525670452),(142,117107988668468),(143,5756068780064155664437),(144,4612140932572992127049),(145,75263933868849319014473752),(148,84931650977870220683026452),(151,123624766480036293507194898),(152,14648255077280830267396),(156,37782510873610173053902868),(157,14362542231),(158,38387195225429859092643878),(159,77380661420849021262217415),(161,4685927890723740713001),(162,34088820318228),(163,9445872502354197463197),(165,9298122839000980299817),(168,563009333559107613),(170,229256563826724),(172,68913383840948738905677849),(181,9371986446866886238354),(182,14361501719),(183,532361671880253384264377868361),(184,1179769),(185,563000534513295380),(186,1860056472005099558),(188,495449290224156720),(191,1148557008301646037),(192,544975690643218452),(195,5172631011987813830260109830455416),(197,8449410521610939695156),(199,74356870569256874620395593),(200,1441221706257260620),(201,1531277205459083284),(203,4706086068665628226504392199807028),(204,495455339148984400),(205,886458159216800674371202261012),(206,7708187255900720995349703917379637),(215,68726389776425),(218,32644723813277031559536645),(220,563006585048571949),(221,623991905946996016830192525476),(225,95118829191208),(226,193522435891277),(227,90718635196456),(228,125905154768936),(229,1148557008301645974),(230,871547570167781334698428842028),(231,4685936918816468205648),(232,77380661434350473490129109),(233,774709854475821097),(234,636377653827542561888771711028),(235,1026915284114505769),(236,8389402701),(237,8560117987302747471911),(240,2039910),(241,22541666271240),(242,96218475716648),(243,127005338427432),(244,900788653071802421),(246,76171403402135354837999689),(247,126455515504681),(249,1148557007630541001),(250,55616971023410153370222632),(251,571983542633021448),(252,76472970796826986741596317),(253,4095641104608263618604),(256,207266331238429),(259,990909029500035206),(260,101716705189928),(261,405366852517576753),(262,8597011484801921089576),(263,6789194543930004275240),(264,138554371514557),(265,8560081975006121230376),(266,8560118003803140194344),(267,8560118009300832550952),(268,8560118009300698333224),(269,238054401056788),(270,216057927548972),(275,13577267552997079326759),(276,114859760166774358537576493),(277,4021795574921199829041),(279,138552692973661),(282,1013427026496037017),(283,76171071383292465822990389),(285,3320765255821773955076),(286,1031448024021803161),(288,202315508604967),(290,1842018978516606982),(292,9371594577064925274132),(293,9445881507353758130336),(294,70126183868674899044253736),(295,7748194942240474852039688454619180),(296,1391682112235298903),(297,1112490274037334068),(298,1445699465750560776),(301,38386973859997372802899993),(305,224871603757097),(306,15385147560757058314260),(307,3579060207452598640665),(310,1657393387718156329),(311,17047486517),(313,184667377609375761),(315,139102583955577),(316,309517654618958857042269863956),(317,97318524297256),(318,136904835899432),(319,391842307055493139),(320,5756068781163868618805),(321,9445881507354093265041),(323,14906680648142443364396),(324,1477232909882040388),(325,12550823988),(326,12013690932),(328,102266595065909),(329,1148557009912316124),(333,37480131907821365780660252),(337,1261037034399662085),(338,1540284404982276118),(339,1032472219045768295839512559622),(340,103916265185332),(342,15033425973),(343,846777896962129972),(344,1130506872912248884),(345,828760198978109492),(347,846777896022474804),(349,136901613223976),(350,520002637065065695352271441937351114924057),(351,136901614051368),(352,1148544363515273416),(354,626472923923402155504591634485),(355,136351858229289),(357,15385134030717125541914),(358,9445872513899271020718),(359,1878051627853062164),(360,29319882571365127322697757),(362,9408979018605093707991),(363,1148536116775346377),(364,124825391345890243593314313),(365,66526963793993),(367,9445872477611964604468),(368,139100905775156),(370,7248412720),(371,623988277066311086771828523061),(372,10330559527381406785553),(374,1535767607859421204),(383,140204444491960),(384,96724396128683970884083737),(387,9445872513899271258321),(392,1139528917520195718),(395,940872213290243958313188950062),(398,11953868503918762827785),(399,11954053169645426876420),(402,2535603290470768190529410703966237),(403,671105070129389609),(409,1878069770868924489),(412,76775202269755489650253956),(413,563003286044172317),(415,436896997912944648),(418,423386198627786759),(421,53332622778409),(424,520010942184143744762766819401204899364908),(425,70126184003803232857030790),(426,1657384043413102665),(427,1121520016971981000),(428,77380587534781988608737440),(433,120410818715796),(435,9445881507354093289617),(437,633901773859710819175402897561),(438,633901168695811224612172939479),(439,69824827531293),(442,3800452665380647936007),(443,11806488213810047451177),(446,573098648869859362404121240919302469918737),(450,15905456176),(452,1878118152534990949),(453,47834460495901),(454,41875387953295933955842902380162220085),(456,4706086072595375122614221395918901),(457,154488766275601),(458,4686036001307275042889),(462,12839492374438441811996),(463,224306412503116),(464,1022612829320302382685826596914),(466,9335174023513431007433),(469,111234309941232262392971305),(470,1121531560634777640),(474,153937466564628),(475,1148554809546907849),(479,5192928282312287594472423474921662),(481,77380587534781988608737468),(483,38387379733410690221285438),(484,107603732989098573951705156),(485,5192928284428498097129128608366645),(486,348491517859468723165075478459613761929268),(487,8117504253867792105581),(489,4686022490508392906822),(490,1927610466415919174),(491,202317387915312),(492,1035951073020338263),(493,16980295892),(494,9445746396616157536401),(495,7748194943148349862414573275398188),(496,119996218102225134472577045),(497,69825901289545),(500,27252176056876435226921093484421652497),(501,1040449725516537879),(503,131406069620886),(505,9445881507353623863456),(506,3579082704007037354001),(511,572025879065829438),(517,30226466282644251840389124),(519,9408960997607634895005),(522,123709689569425),(523,208915598630997),(524,119860794826897),(525,42540468503563585849271541239979344028),(527,563006585048891460),(529,116558702321757),(533,4058720597062371844113),(538,886402246397720071610860666918),(544,572025879065829470),(546,102770058244427991996243973),(550,14363033721),(551,4686036001307006525525),(556,69827377963116),(559,436896997510029337),(560,4686035992510108082229),(562,1540298698364862486),(564,3800466168482948653076),(565,77380661330763833568460990),(566,122060220711062),(568,609131486028015899737309896756),(569,202317387866129),(573,29017651143494064922656795),(575,123709756711108),(577,1121531562514907176),(579,18858098736),(580,940937797626697064283445248022),(598,3579091728799551922196),(599,1121514518138265747),(600,572008833883742228),(601,37480131907821365579317276),(602,9335160511064878801074),(604,77380587633862830148198610),(606,1153060608130375893),(607,9445854497301738356889),(608,123709353599123),(612,1035897739793850441),(615,4612172460519766851664),(618,9445872513899338244253),(619,76171514123198172359172303),(620,4685896367175616561172),(622,77380587633858431631900873),(633,572008833279721492),(634,77380587633861180478079177),(635,69825901404201),(636,886458160914036248137022406697),(641,9187478466036428816584),(644,117108256833608),(647,75263860509777120109789329),(648,1711436585126076445),(649,8523849831),(653,12986944727639021772873),(659,16711147645),(661,85772108210197),(663,495452590638014509),(667,2621584),(672,27204041026120535947534340),(677,314467903028394925562536460327),(678,563017030140821533),(680,1139547610023649464),(681,107603770026725006237483076),(682,16980295801),(683,1153058409375014964),(684,4685968444013859799131),(686,616563358684819084082625814569),(698,4686036001306335420489),(699,2693440830086247030804),(700,188022595969049),(702,1139527817203261573),(707,208915598680155),(708,77380439947316950917095584),(709,1121522215726293032),(710,128108608659496),(711,15385039467770274029593),(712,812186593374775202268605653062),(713,128108608430120),(715,136904835670056),(716,128108474212392),(717,1049465172316979241),(718,1117020816129425449),(719,101715026550825),(727,14021128846212858257453),(728,37480722248663321169739820),(731,8449599697538193727694),(733,544958096578084881),(740,9445881521099935301838),(741,139653479858239),(744,436900846740611092),(747,5172633494215048101902095211765894),(748,8523849836),(749,1441176071692279812),(752,812186593374775202268135866417),(764,124832438024648248009498664),(768,1153058409375014952),(769,9408961009154117541940),(775,1121531562715979816),(777,1013428127953821748),(794,1711436585126076501),(799,116556286443604),(802,309517654618958853193173540884),(803,66526963794007),(805,8539149489011801638995480935735321),(806,68725181423645),(808,3505273228957730586668),(809,1612464595372122159),(812,8523817047),(814,69827377766485),(815,2951807853050911178760),(816,455615737116792044564228309044),(819,84122438541352),(821,1148554809747644456),(822,1148554809546317864),(826,15385971783267253198949),(829,563003285842878534),(830,119996218102225134472544261),(831,1585320400987480137),(832,96725429168886591577825300),(833,68725987065947),(834,4612122901679660310548),(835,1013431426824708302),(837,1139536064345776180),(840,611612505554079163135789662260),(846,74357424376964631934189702),(850,9445881522749001547966),(851,3449113),(852,216055242866692),(853,11807303344999421419545),(854,3481969),(856,213858904293420),(857,222652312633348),(858,224851335888900),(859,3023169),(860,1031445275242373253),(861,3579082725450735730696),(862,4612176960270029504558),(863,3506217),(864,9076811512392852299977),(865,53332488618025),(867,1148541614467227795),(868,9076766475296462413959),(869,11843778051713312546878),(870,1585336894333083677),(873,328789163828781076),(874,8449577176787116400692),(875,3514649),(876,3547417),(877,990909030103982132),(878,3416349),(879,8449437545957214429236),(880,3547421),(881,9187509990130280988712),(883,3252517),(886,3252519),(887,1139511871331786804),(888,6936804518167793008680),(889,1108007568553976006),(891,436899746289336328),(892,1771072098453726347272),(893,1139547610023633080),(894,9408979012007419551796),(895,1121531560635858984),(896,10958356888806261956649),(897,217707194990636),(898,222105241501740),(899,224854020571180),(900,6789122479188067000360),(901,8486511150048356261961),(902,1927609366165757972),(903,4612100396325907234836),(906,3468379728163712974868),(907,222657145061452),(908,51177813408817849838684585882103726086),(914,3547457),(915,544983388566921241),(917,3252549),(920,74959304463343812181368885),(921,3318087),(925,959382182505422900),(926,1955571067136992509957),(927,968391031027605556),(928,828760199582089268),(930,9408979023552896049309),(931,486442092244631600),(932,991280),(933,139100905914420),(934,1032472521240347736193391468550),(937,1153060607123234868),(949,9335065928324669931654),(952,93089243672388033121927172),(957,53332622934064),(960,1022418281489924148),(963,115154243088435036375621705),(964,3481957),(970,3481959),(972,62644859323837021561507459522722603028),(973,37480722248671019093557292),(977,9445872513898734010420),(982,7268863942936511954996),(986,68726255165481),(990,1153058408234164276),(991,1139534415078768788),(995,562996686222655517),(996,1148541615004664012),(998,9335065929424986906676),(999,140202833862860),(1004,2621567),(1005,84122639843380),(1010,990910129816936500),(1012,1013398437112283152),(1025,1112492474402897972),(1026,702645110458195989),(1038,47831507476500),(1041,1139534415614607388),(1050,563005485268672541),(1053,8264825944947502260245),(1054,68007685731040829238738968),(1057,69825297031188),(1059,7379368705414207340568),(1060,1112492474402766900),(1061,1112516666678870180),(1081,860291444220592181),(1109,12618036868861838114889),(1110,12618036870511105556559),(1111,563000536660877332),(1112,68916630976875146406559796),(1115,85767611654165),(1118,12986944728737325309961),(1120,3416421),(1121,9372067513853228646472),(1122,3468379737509561810964),(1124,3800466176181677662233),(1125,1540284404713701401),(1127,1148536116574019782),(1128,3383639),(1130,3416445),(1132,959370087072161844),(1135,1720444884832018494),(1136,9445872513899271258316),(1137,1153061708313116883),(1141,562997787881807897),(1142,117108525670534),(1143,3800466180030908145686),(1144,9445872513348978516116),(1147,1148541614467727510),(1148,702645114753835061),(1150,3383679),(1151,950360687451996212),(1152,283750967458062340),(1154,572025879065829424),(1155,4686036004056188289104),(1156,1387154318519672857),(1157,1148557009912430812),(1158,1153060609405583580),(1159,1612349146651205702),(1162,136904834842696),(1163,886463600268567790120465973320),(1164,3121473),(1165,1148557009912299708),(1168,4686022490508124471376),(1171,1148557009912512744),(1174,1603350193733673028),(1175,15385039467770273890324),(1176,3416405),(1177,1878056573507805204),(1180,563016481123377220),(1181,31133418946815949248544841),(1183,3514721),(1185,11363649242107593523206),(1186,436900846270660656),(1189,495449291633590320),(1193,3449173),(1196,29319919527918515213860884),(1200,3137857),(1202,572025879065829414),(1203,279252317176627220),(1204,10367534088020646502422),(1208,187475122028636),(1212,1139547611433074913),(1213,3514653),(1215,226505905651792),(1216,3320765255823988736044),(1217,140754200223928),(1218,9664667710),(1222,120960709206164),(1223,228704928890960),(1224,1139547610023633044),(1225,1148557009174143191),(1227,1139527817807241364),(1228,121510330744989),(1229,101715093651496),(1231,3416373),(1234,463924093772226582),(1236,139102516387987),(1238,3579082725447514095624),(1239,572024230267830320),(1240,29140413972516),(1241,3579082728199984545812),(1242,3514709),(1243,1148557009912398008),(1245,3449209),(1246,991294),(1247,680113371110629461),(1249,3579082725447514112020),(1250,3383655),(1254,1878047778421514260),(1256,1148557008301629628),(1261,981901830849675412),(1262,76171071383307859187179668),(1263,572025879065509936),(1265,9408979025202096079020),(1268,436896997979660308),(1269,29319919473868719998050326),(1271,55528894308372),(1275,193520556761168),(1276,959379434061930644),(1278,9076811512392852275335),(1279,1878069770264682516),(1281,117108257235078),(1282,1121522209820368993),(1284,2621481),(1285,136901614051380),(1286,69825901371440),(1287,26389956968468),(1288,136901613223960),(1290,24741763383304),(1292,2621457),(1294,1148557008301646014),(1296,8560320698775009566884),(1298,9187478466036428349572),(1300,3137879),(1302,21475876912),(1303,3449161),(1305,3579091732649990471688),(1307,900803498021822473),(1310,9298203974172413624516),(1313,3449129),(1316,436900845800964164),(1319,563017030140936284),(1320,563017030140919888),(1321,178676679950412),(1324,31133234447846166000902212),(1329,9445872502353861918877),(1330,140754200363223),(1331,13134545706772720951337),(1332,69827176439900),(1335,15385071001765033975876),(1339,17046446133),(1340,37782510945686461541400649),(1342,3579091739247999860806),(1347,563009333559525456),(1348,4686036000207494938697),(1352,15301845101),(1354,34088417640468),(1355,193520556802121),(1357,21475344425),(1359,140204578291884),(1362,10921373295134076379174),(1363,3578997151558109806600),(1366,15385071001762416197637),(1368,3514697),(1369,8523817001),(1370,15053106167432971141196),(1373,841883854916015369390571855892),(1376,900788651461107797),(1378,218254266122244),(1379,31131979875570177766735876),(1381,10920801280799883444249),(1382,1531274456545517588),(1383,1711437685778587740),(1384,122060220711091),(1385,10330559521883244797977),(1387,1026930674592751688),(1388,3579091711206292111377),(1389,1148541614467752086),(1391,1564845),(1392,563000536660877337),(1394,125357748035653),(1397,563017580701925422),(1398,436899747228958790),(1401,1477234008990990344),(1402,114852565040353889917190173),(1403,3547445),(1404,123709085523984),(1405,563003285439946777),(1406,3800466178930859647044),(1408,1477234008990990404),(1410,3579051196404717559828),(1413,1878069770264682532),(1416,1878069771338817604),(1417,217709342736460),(1419,8389361709),(1422,1878069770264944708),(1423,3726679202636424093766),(1428,1333121018595975206),(1430,812187196989031197201966637124),(1431,21475344401),(1432,213856219611140),(1433,8377269068686499480202566817071126),(1434,3481897),(1435,184667377609375752),(1436,279249566853939220),(1438,1031442526463230085),(1439,1261048031395127301),(1441,27114602623),(1444,139103053717710),(1446,563003285104361501),(1447,21475172369),(1451,12544348966810663755796),(1463,1153058410315161801),(1464,1121531562515046584),(1465,9445746396615687774361),(1468,32644723813290777401393160),(1469,8117346605888185802900),(1470,15237474527328594370598),(1471,138003474980885),(1473,140202699579596),(1475,8560302670631463428232),(1476,14094924830806597419078),(1479,37782916805584029322084372),(1480,1040505),(1481,59378997116976),(1486,4464575984433589985302),(1487,572025879065509929),(1489,1035944471051493460),(1490,1035945576267300947),(1493,1441321209106374676),(1495,1477220814515478536),(1502,1711436586065502237),(1503,138551150108828),(1506,572017632124321840),(1508,1612349146651205670),(1511,14362534021),(1512,69825901346864),(1513,69825901289520),(1514,13578406989543475290157),(1516,1657393389127671825),(1518,210015244574814),(1519,208915733127260),(1520,31133049917337438513209366),(1523,1720444885033402430),(1525,8523817008),(1527,69827377684528),(1528,1130533264211607716),(1530,959350843269857414),(1531,9445881522749001416890),(1532,7261357683377394186456381602086956),(1533,222657480679500),(1534,9371972920119111884869),(1535,2080831),(1538,1153058410314539060),(1540,27203930345656096844718084),(1542,108210962383546307593183300),(1543,3136320334185749331972),(1546,68725986926665),(1547,69825901371433),(1551,1031444175731146949),(1553,140204713124072),(1556,1139540462862303411),(1557,1261037035473543173),(1561,1031448024424554697),(1566,193520556793941),(1567,153937332346899),(1571,3547184),(1572,991249),(1573,1787975784867209222),(1575,1148557009912176828),(1579,47831507476488),(1582,193520556802127),(1587,60755865068526755334267016),(1588,1585335794821406800),(1591,1878069770869022805),(1592,3547177),(1593,991273),(1594,139102919499972),(1596,208915598639163),(1599,1139527814249865237),(1602,1612345298225864751),(1603,96723511450693082978041904),(1605,841829755485587614731245502468),(1607,13209454080476299665487),(1608,66522131365896),(1610,11953868506667541897220),(1611,1603340847884836932),(1618,1860056472005361702),(1622,120960708673620),(1623,2621499),(1626,1612345298024521769),(1634,1044945627757215825),(1635,8412674679794329354372),(1637,3468379728163981434902),(1640,1148557009912447198),(1641,2924585),(1642,34086538362900),(1643,1013427027301343385),(1644,13245091034087286947865),(1645,633901773896604306773737439446),(1646,563005485335937092),(1647,8560329699926614810760),(1649,9076798001593969737874),(1650,9445872497405590012092),(1651,572025878663102551),(1652,68727664902206),(1653,1824027674583752780),(1654,196266382622740),(1656,1657393389127729200),(1657,218254736023556),(1658,1585335794821480533),(1662,1261055729318830105),(1663,138544975421525),(1666,60479649857553),(1670,1031448024021835924),(1671,139644889735209),(1672,69826371108912),(1673,10330361342607443001361),(1676,108211479504872670568833097),(1679,695753433873778332035451092998),(1680,126452360814633),(1681,66526963794000),(1684,9408960997608574828742),(1686,1044949476249731207),(1687,1612345298024800335),(1691,881501563282706316697627066372),(1692,3407993),(1699,9335174023513430991036),(1700,1148557009912398039),(1701,572025878461530160),(1702,1139547611433017528),(1707,233653603532848),(1709,31133418946813199999639560),(1711,9335174023513430990996),(1715,66526963810377),(1716,9445881507353288368288),(1717,436899747228958742),(1718,59380138213393),(1721,1612345298024783945),(1722,1720444883556876350),(1724,495449291499372592),(1725,30528956027997586645917716),(1726,7932928701997742358663),(1727,1585320400316342301),(1730,4612122919274464075798),(1731,77379554481079565893968025),(1739,1108003720128938134),(1743,1720444882952806479),(1744,1842020078028251140),(1745,120960574963781),(1746,120960709206212),(1747,1148557009912316094),(1748,1540282755445891091),(1752,9445872506202488479932),(1754,12544240884268099248148),(1755,1603340847884836900),(1757,76171514145711771711250580),(1759,120960574963845),(1760,1013427028241186973),(1762,13023838211936606199833),(1763,76171514226785362506326217),(1764,990909029500035205),(1768,567044850418962585529831628948),(1771,1387155418031472669),(1775,1031441426750709908),(1777,8707908163812835532964),(1780,9298203974172413665476),(1781,20605001558681801257884886238576558084),(1782,1108003719927685270),(1783,1121518367436087446),(1788,207266465685605),(1791,9408960992110882447510),(1792,3726679198787932069917),(1794,9187509991233014669364),(1797,1842001386330562566),(1798,140204444549345),(1800,130307430326444),(1801,1121518367436087431),(1803,4058770140507771895876),(1804,68726725247017),(1807,1139528917520589001),(1808,1139527817807241369),(1809,1139528917520195737),(1813,9445872500153832145056),(1814,9371513496330056687701),(1815,8449622213886123122823),(1818,120960574529683),(1822,1585335794821341257),(1823,495449290224156713),(1824,1153060607123661005),(1827,138554371571901),(1828,1108007568822427783),(1829,463924093772177430),(1831,202317522141225),(1833,4685968444013859700798),(1835,563006585048571940),(1836,990910129816969369),(1840,193520556802135),(1843,1031445275377049801),(1848,140204713124024),(1852,1148557009039925461),(1857,8449622212786611527828),(1860,9371905340287721914396),(1862,9187509990133503131796),(1863,1842018980395655174),(1865,77379554458557169307951257),(1866,123709689569481),(1867,9445881522749001416924),(1869,83021248274452),(1870,13134536697925339783204),(1876,1031442526463664276),(1879,1148554809748234424),(1884,572017632325795902),(1888,193520556744781),(1891,1153045214430617760),(1893,9445881507354093740192),(1894,1139534415213011092),(1896,1153061706769506511),(1897,1121518367436087494),(1903,11363649242107862130708),(1904,9445746392766927315089),(1905,983023526799527498958405967942),(1906,1860056472005165118),(1909,27204041048639637018427396),(1912,139103322218702),(1913,1324083581899038729),(1917,12618036865013211799574),(1922,1121518367771648213),(1923,8302034749398522765457),(1924,193520556695625),(1925,911161349673182041492402323532),(1928,881443836964103230413219414052),(1929,1040455223679312073),(1934,194072191664211),(1935,1387155418434150425),(1937,1022438075987951764),(1938,153937466564616),(1941,117106310848599),(1942,26105864236),(1949,136905774579814),(1954,1783478785128718412),(1957,990909029500002437),(1958,1540282755446358041),(1959,1540300897388216345),(1960,10920927384338698674184),(1965,1121522215726686392),(1968,1153058409174081720),(1969,12101528030949210136644),(1970,1932095923027591238),(1971,6247229773136280542348547071582228),(1972,2621487),(1973,1139534415213011140),(1974,1139534415213011077),(1979,33249260523574189116170278),(1982,572013784035156041),(1984,1603338098971090980),(1985,69827377815600),(1986,563005485268770889),(1987,1148541614467727495),(1988,1144052859118870598),(1989,193528878342217),(1991,108211478923908318638039113),(1992,9445872500154502979729),(1993,572025879065829446),(1995,32644723813294625893433412),(1996,22065036237469306539098121),(1997,680113365942738952),(2001,1157563659411448032),(2005,210015244632123),(2006,12101424440460393652249),(2007,102762089251001896586608646),(2010,3800466178930926551087),(2011,208915598770235),(2012,1720444885033345118),(2014,1585320401457242185),(2018,222109872152620),(2022,1540282755446259737),(2024,4685936918816468107312),(2028,202316515500080),(2040,1387164214124421140),(2049,1387137825308483604),(2053,9335079443514820132892),(2055,26575626284),(2058,1711436584052170821),(2060,123324010841229073163264048),(2064,886398317388639677134995267588),(2073,83568588398613),(2076,108209708004949294739423255),(2077,15033163863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c43538445029d 0x1c7438f8cf3133e 0x2c4c10583051672 0xa72101c0f1028a) (w 0x267c4a182a7036e 0x283c38e812b19e6 0x2c4c10589810616 0x1c82095c0f107fa)) (q (w 0x145c0c8820b1aae 0x170475c41b789da 0x102442e800310b6 0x249a0b7c16f05f2) (w 0x214443086150b2e 0x8b60b7820590ba 0x12340a281b70961 0x23f415e41b78932))) (q (q (w 0x1dfc3b985a115ee 0x13b41fe85210332 0x3d9c4e642338b82 0x2d0c297871d133e) (w 0xbdc11987171302 0x216c2e081b705e6 0x3c424c848d0916 0x183a0dbc85d0006)) (q (w 0x8e640382338b2e 0x217430a824790a2 0x5be0b7822d036e 0x6de3928af71755) (w 0x365a0b7c16f10a5 0x148419e877f0436 0x185442884091492 0x201c10dc30d09be)))) (q (q (q (w 0x88c0fc422d9c46 0xe9c25a82910442 0xd7c2a2839907ce 0x8b470f8e670b2e) (w 0xc4471a80d90082 0x5bc7828da5131a 0x122c42e86150006 0xf2c2dc88728083)) (q (w 0xa4c48d86951706 0x5be30a80031216 0x122c0b7803700dd 0x3320fcc04110ba) (w 0x399c066c3a70a8a 0x47c34e8ded1c3e 0x88e218828111f2 0x162c15f86ff0671))) (q (q (w 0x26346df816f0446 0x7e42188f051b4a 0x10442e80030c2a 0x3352020c5150916) (w 0x19f467941f987c2 0x3c2458981f9024e 0x1c7c39186a7127e 0x1cac2f04127860a)) (q (w 0x82c807834106aa 0x28bc356830b04e2 0x1dfc3bb87790e4a 0x16342af41f985e2) (w 0x369410d8f0484af 0x43c403898d01b2 0x1a7a10dc81f131a 0x165c31683231706))))) (q (q (q (q (w 0x128c10d42598c2a 0x122c7828da504b2 0x148210dc85f0a2a 0x7e6204812703f2) (w 0xbc410586bd05c9 0x7e409384ef05ea 0x86c11741f98812 0x1c62020c04110ba)) (q (w 0x3f6401d824101ba 0x2bcc565814f0bd6 0x28bc52186a70d5a 0x1c7438f8721133e) (w 0x10240f18a090696 0x240201dc06704ea 0x13bc36c89eb1856 0x7344c0877f07f2))) (q (q (w 0x49e09382f105ea 0x299a0e6c1ad1429 0x21a40f1c1b319da 0x21c4160850d183e) (w 0xc01b84ad10d6 0x263406c830d09be 0x49a105cf051b4a 0x82c4318067039a)) (q (w 0x126c24f848f10ba 0x29da093c48b0082 0x3c146d283231706 0x49c24d848b10a6) (w 0x43c409412790ba 0x43c41441cd9056 0x3a2440c420b9022 0xcbc5c180370437)))) (q (q (q (w 0x3640e681e30416 0x3c146d2898d061a 0x2174093822f0006 0x104245864f0946) (w 0x9d42048fd0824f 0x393c2e1879a8417 0x267c35690030bd6 0x1024504871d0e42)) (q (w 0xb8c0e9425f84ea 0x1a5426a8b8284c3 0x2172147c6430526 0x334c6db429183c2) (w 0xa3c2d088770366 0x32b214bc87f1216 0x12e214ec48b01b2 0x10c43218695051e))) (q (q (w 0x305c14b88610543 0x21ba14bc48b10be 0x27bc44d825f0652 0x20bc6d284a10922) (w 0xa9e14b848b10fa 0x97c44e832910e1 0x12842488da513de 0x305c245883100de)) (q (w 0xa5c153848b02de 0x21740938041053a 0x10fc07d406f8522 0x21641478860824f) (w 0x33fc245812704bf 0x49e4f788b7182e 0x80c17a82f10255 0xa3c408412b87fa)))))) (q (q (q (q (q (w 0x97c67f42039032 0x108c60b848b024e 0x2174020806f087a 0x36fc11140418522) (w 0x18540018431131a 0x49e2cf898280df 0x88e26f827517a1 0x225212fc00b10ad)) (q (w 0xa84093869b0446 0xa3e001885b1e0a 0x2e8c72786b704c5 0x1fc4431887f081a) (w 0x1a6c7c883a50e8a 0x1854147887510ee 0x1c047a842638006 0x219c407806704ea))) (q (q (w 0x97e2a3825f058a 0x21d4147c59f0aa1 0x214a12fc26304be 0x223212fc25f1cb2) (w 0x25e442b4263858a 0x215a14bc61504fa 0xa4a14ec297058a 0xa7442942a18a0e)) (q (w 0x39642a88874854f 0x1dbc12f82a7057e 0x104245864f073a 0x137c421425f82ee) (w 0x78e0f1889c854f 0x86c43880fd0aa5 0x307c15388a3113a 0x2c28285010a0e)))) (q (q (q (w 0x263418680d910ae 0x5dc0018f051b4a 0xdb42e440fd90be 0x2ac28385311da2) (w 0x144c43f821b8d32 0xc07e863f10ea 0x1a6476540fd90be 0x122c12f80fc854f)) (q (w 0xe4c17440fd8082 0xaae020885684bf 0xfdc7278c710f61 0x267c3b842b58a62) (w 0x1b440d681b103be 0xba411f82730aee 0x22743ff88c3028e 0x3c430a89790a0e))) (q (q (w 0x27140cd423f8d36 0x1b4436781ad133e 0x1ffc46182e904e6 0x80c078823f0526) (w 0xf7413a861512f2 0x9845f8419b8d36 0x16cc26a83bb1c56 0x3a541d384bf013e)) (q (w 0xa3c0cf8b731b0e 0x1a6c01585510c2a 0x214412f87ec813f 0x2182101c5c1100e) (w 0xafc2cb82030542 0x1a6c4bc83dd013e 0x122c42d82ab0aa2 0x80e07e86150006))))) (q (q (q (q (w 0x3d6a11fc2f9173d 0x23f41ef425f8b3e 0x9860a2871b0b56 0x9d417c8a2d0bb2) (w 0xc11f881301e2 0x7ec81042738c72 0x267c78f90030532 0x1cf438d871d138a)) (q (w 0xa3e07882750616 0x206210dc0030435 0x228a147c21b051e 0x122c139828f0436) (w 0x217c25284930006 0x9ce15580fd0406 0xc147c23f10b5 0xa8415388608543))) (q (q (w 0x217c2458273033e 0xffa139c2ab0406 0x9843ec42a785f2 0x204c07882f90bb2) (w 0x98600186390a26 0x986130821b10c1 0x37a077c08d01dd 0xafc07784af0cce)) (q (w 0xaac1398261033e 0x80c42f8493094a 0x214a06fc48b01fa 0x332037c85f00de) (w 0x1a746f68e670646 0x36fc47c8281023e 0xc2188da5131a 0x144c43f40cd8c2a)))) (q (q (q (w 0x1bc31f88750436 0x137c688406f819a 0x1704077c2b5019b 0x3f613a869b0916) (w 0x6b42f888fd049d 0x51454a871b09fe 0x125425384d912ce 0x3f441582f9145a)) (q (w 0x3f640282750006 0x25c0a781df1a3d 0x25e13a80670aee 0x1b443c48f8115a5) (w 0x3fc449989670e22 0x9d404b88c30366 0x3f441888191146 0x122c42f816f12f2))) (q (q (w 0x215c40286150006 0xc289882a81fb 0x3f425488310952 0x3f624588570436) (w 0x1e445a18c0d0e2d 0x14fc2c7871d0e72 0x216c42c8ae510a2 0x201c40f8495094e)) (q (w 0x25e413e859710c2 0x86c30a800310be 0x3f607e848b10ae 0x12a441585131061) (w 0x1bc42b821b01fa 0x37c00180410916 0x2c60f836a80df 0x1a6c6c3802b1b4a))))))) (q (q (q (q (q (q (w 0x3f6429802b8aa2 0x14142808c1f112d 0x21e47828da50f6a 0xc07e885f047e) (w 0x307c0f140fd90ae 0x1414280830d01b2 0x228c7828da5131a 0x86c00180fd10fe)) (q (w 0x199c6be40fd90ae 0x18c4081800d0a52 0x10c4782898d1b7e 0x214c081c2bf0c2a) (w 0x13ca07ec85701fa 0x9d42e082b509be 0x3de34d881f01ee 0x3dc42f84a9103d))) (q (q (w 0x21840f088570916 0x47e24588570436 0x20ac41882a71051 0x162c2a8885f0952) (w 0x215c10d811f057e 0xc06f806f01fa 0x10642e80410916 0x1be450849b10f1)) (q (w 0xf52059c93f0165 0xa4a06fcca5007a 0x37a07ec90b05aa 0x24fc32085a70486) (w 0x6644a58e530ee6 0x37e2e085211242 0x47e28085050b6d 0x90c16480c31f31)))) (q (q (q (w 0x5ec18589c3029e 0x30e07483050d56 0x3b042918c3d0255 0x24c45668ede8257) (w 0x20c3bf4145933e 0xe22041c0f10256 0x13c40e7412b81b2 0x57407f866682df)) (q (w 0x102436140ff82c2 0x2f7c48c8a9a82c3 0x6446cf419985f2 0x3c2a0e7c4431576) (w 0x73c40985c11ae6 0x1ab422185f30852 0x1b6449889c511fa 0x1dd43b987790e4a))) (q (q (w 0x26cc291830f0efe 0x10240b741cf8812 0x3c46bd81ce83c7 0x90438341cf8812) (w 0x1ab41cf8bc91f56 0x13b427189c511fa 0x36d44ac87510eae 0x80e18985c10812)) (q (w 0x2f2429786530079 0x271478f85c1121e 0x1d6c3a8872515ee 0x2b840e7424f8892) (w 0x77c66c8570839f 0xfec2248faf06e6 0x1c940db85da84c3 0x270c4d6877f00be))))) (q (q (q (q (w 0x1dd20dbc409152e 0xc2a139ca97059e 0x161c2f68d730456 0x31e432d8c1514a2) (w 0x1dcc39288d5138a 0x21e454b877f0eea 0x21f420480f10006 0x16fc3928c868503)) (q (w 0xa9e2918d790efe 0x1bd462588d500d5 0x2a9c0fe83470682 0x2a2444b406b84ea) (w 0x7f600188a31142 0xaae430839510b1 0x36408c822d08a5 0x20ac218899709a6))) (q (q (w 0x102436c87250186 0x2a5c3bf8af70dc2 0x9f431640c38006 0x30c34f81fd0233) (w 0xc45181cf10f2 0x2c02061c5150c2a 0x37b419e8b491b46 0x1ddc0928a2f1b2e)) (q (w 0x10c42048a971386 0x207c0488852839f 0x214c30a81ce83fb 0x7f20e7c85d0082) (w 0x73e0e780d901d2 0x1040e780f104e5 0x464155885e839f 0x10406181cf0d3e)))) (q (q (q (w 0x30e28a885d0c2a 0xc40981e31031 0x30e061804110ba 0x217a0f1cfab0079) (w 0x7f654b877513fe 0xc34580833d119d 0x7f406c845713b6 0x10c454b8777145e)) (q (w 0xa020fec0030582 0x1040fe81b701e2 0x201c0e780c310ba 0xb0434a81d08187) (w 0x1040b080c2836f 0x305c43540c390a2 0x2b94819824e839f 0x784429886110b2))) (q (q (w 0x104403829d052e 0xb320e8c85d0186 0x190c50e899304ba 0x1a5408c885703fb) (w 0x30c42e861503a2 0x216c289886083a3 0x1e1c483422d8006 0x93e2d18acf0b82)) (q (w 0x33a2116c22d10bd 0x175c54882ef0c6e 0x3e1c694846b04fa 0xbfc2838e0d0d32) (w 0x10c442f800310ae 0x217406181d1045a 0x976570887e845b 0x201c42f8ae110a5)))))) (q (q (q (q (q (w 0x74611681d10082 0x3640748091104d 0x3e6c1118dee8123 0xc447889504ea) (w 0x131408f8a248447 0x88c3df822d9eda 0x66444a42238862 0x9ce033822310be)) (q (w 0xa062828687023d 0x207c42d80e90129 0x664451409590c2 0x131c19e8094852f) (w 0xd5c1408f050de6 0x104111885f04e6 0x217400180c30c2a 0x2cda04ac1d100ce))) (q (q (w 0x6cc12788930122 0xc4478895111a 0x144c44e409180ce 0x25e442f82970f6a) (w 0x10404a859b0122 0xc0e880c30c2a 0x1e92048c80710ba 0x17bc2f98e4f0742)) (q (w 0xbb422182610bee 0x20ec44a85c104ea 0xc30a888f10ea 0x1a6c41180ee812b) (w 0x9d436940ef84ea 0x3c407480ee8447 0x21740f085c10446 0x20c4266819a81df)))) (q (q (q (w 0x228c43f80f1012e 0x151c42e800301de 0xc30a89790b36 0x30c0e88091012a) (w 0x97204ac85d0082 0x10404a885f0332 0x33204ac09103a2 0x217400188130b82)) (q (w 0x2a542f889ae812f 0xad4266880505f2 0x1704407869b012e 0x204c0e880c304ea) (w 0x217a04bc85d0006 0x20644058097047e 0x74404880951026 0x16c2048c85d0006))) (q (q (w 0x17941d885f5196a 0x5f46eb90031c9e 0x1b744cf86ad1f56 0x1c7439089c511fa) (w 0x3c42e08a090e36 0x244428409584ea 0x25e06188568123 0x24404b8699024d)) (q (w 0x782048c85d03a2 0x25e430840902de 0x30e42b885d0082 0x3366f784df099d) (w 0xc3409b8bf508ad 0x2164548841f019a 0x784218858b10be 0xafc73884af0812))))) (q (q (q (q (w 0x21640f68852819b 0xafc738858b0c2a 0x1040618857019a 0x58a061c09110ba) (w 0x14942968e131406 0xafc30a86310206 0x58a066c4af0cce 0x2f6419280d90fd2)) (q (w 0x1e9c2fa85f3171e 0xc4c19985a319ba 0x228c43c88970c72 0x21fc5fe841e81df) (w 0x93c42c4103913a 0x162c00180ef0206 0x353442f84af0cce 0xbfc0668615057e))) (q (q (w 0x217415f80410186 0x37b2061c8510122 0x215a066c00d026e 0x13140154097812e) (w 0x3be266809e8057 0xac081c19910bd 0x49e36583088057 0x1c6c54d416f82a6)) (q (w 0x133445b8a9482fb 0x35d42f884df0a6a 0x5bc0be88fd11be 0x18546a6869b05f2) (w 0xac429810304ea 0x30c04b81e110c2 0xae020885d0122 0x72a04bc16110ad)))) (q (q (q (w 0x1622054c0a902a6 0x1a642838adb02a6 0x17240cf824a82a7 0x235432b86370836) (w 0x217c0a98a9b0e3a 0x11ac4c182ef0152 0xc04b85070d32 0x244020802b0c2a)) (q (w 0xae42880c310ba 0x2462cb869f14c9 0xac1b882ad0409 0x24642e802b0122) (w 0x1fb404bc08b170d 0xa642fb8447061a 0x2bdc3928a1901e2 0x2f7c3e889530fae))) (q (q (w 0x214c2cb897910be 0x244005880710c2 0xac42e86150082 0x3b4c12c84528123) (w 0x308c70680571332 0x15e21882d70b2e 0x2a62cb8c2310bd 0x4e40ca84050a3d)) (q (w 0x1c343ba897b02f6 0x207c074868504ca 0x214c0548b1700ae 0x383442b80a915f6) (w 0x24402088070b2e 0x34b202bc85d0056 0x16544cc88ed09ae 0x24673383291d52)))))))) (q (q (q (q (q (q (q (w 0x217402b80031a41 0x13dc44740c390c2 0x4e6001800b04c6 0x254414900b013d) (w 0x193c020888d10ee 0x25642e800310b6 0x1e9c48b8d2f1c9d 0x27e29f85c10f22)) (q (w 0x4e442d84f70129 0x15c061825f0006 0x104081885d0056 0x8fc40b409580ae) (w 0x40e0018813074a 0x1cbc6258145013d 0x7740ef821d0e06 0x20440a1852f1eee))) (q (q (w 0x1704005880b0206 0x9d404a8813101e 0x15c1b880030082 0x30c22e885d0056) (w 0xe940b988a8812b 0x27e005887f01e2 0x2b1a077c0ef10b9 0x36dc0bd85a702ca)) (q (w 0x2cd43c4897b1652 0x259c388871305e2 0x3bc4188ff10e7a 0x22740d987b510be) (w 0x2c43f80f1013e 0x2064451889504ea 0xc02080c3012a 0x25602b802b10ba)))) (q (q (q (w 0x17ac2f2840503f5 0x6ac0d685650b42 0x5ec14f816702d2 0x1c8436e899f0d5a) (w 0x20bc50482750e3a 0x3640b980031142 0x145475483290122 0x18545b786950b2a)) (q (w 0x20e041887c8123 0x31742f68cb515d5 0x271446a893f0cae 0x21e438d871d0e46) (w 0x20c57d8e191412 0xc5b786950122 0x20a2041c3710c2a 0x364074898d1332))) (q (q (w 0xb5c42f87b502e6 0x56443b40919ce2 0x39c4048885f0f6a 0x20e041845d0b3e) (w 0x167c048c2ff10ad 0x2b1c21a40838106 0x235463c8657082e 0x39407c85a9138a)) (q (w 0x39c204fc71b0e3a 0x20443da88170b3e 0x15c04a808304be 0x15e42e802b0082) (w 0x215a041c6150465 0x256687885f074a 0x254061c23f10c1 0x27a04ac08303c2))))) (q (q (q (q (w 0x38640b9830b162e 0x216c13a885310be 0x18545b780950d2a 0x15c0018083003e) (w 0x106020885d0056 0x2560418d0f03c1 0x3bc7498ef101ed 0x217c4298d4d0d36)) (q (w 0x216442b87b50016 0x20c0f0861510c2 0xac02b8041012a 0x32d4788409590ba) (w 0x230449f803f187a 0x1c743918285138a 0x9d418589b10e36 0x7cc429853f0366))) (q (q (w 0x78442c87b510be 0x7442b403f8106 0xfc42c87b510be 0x15c02080950106) (w 0x37fa00ec85d0056 0x10c466389db0012 0x385a004c0030582 0x12cc14d83b90766)) (q (w 0x3d3c5148fb88057 0x3d9201fc42709fa 0x1061e983d50bde 0x158c6e8802305cd) (w 0x23b40068237066a 0x2ab4604892c8047 0x168c0a486d11182 0x1f4c31e831680af)))) (q (q (q (w 0x385c3c485c503f6 0x20e29f85a3192e 0xc7455686d10545 0x6e404180191812) (w 0x269402b40838b46 0x10c3c58c9680af 0x168c02b80dd0032 0x382c38a4019934a)) (q (w 0x4b41a280ad073e 0x2562a1825680af 0x25fa04fc1290291 0x315a056c0e107fa) (w 0x170c52940ef80ce 0x3de2f585e90b22 0x24ea050c0a114b1 0x40e20485191e3a))) (q (q (w 0x4a6251833b14f9 0x2ca40ff80330e99 0x230452186ad0756 0x282438e871f0e42) (w 0xc7a019c1b304ea 0x2c7459886350e52 0x39407c813311aa 0x33d42e88d850eea)) (q (w 0x2d3a07cc05b0936 0x196032840d04aa 0x4ce181896117cd 0x2bac2d4822b1f69) (w 0x153454384e70c7a 0x36c07489e88273 0x1a206dc01d10aa 0x40643628b2f04ea)))))) (q (q (q (q (q (w 0x1a9435a8b3105de 0x10bc48485bf002a 0x22ac7c78f63085a 0x23444e28a2f0d5a) (w 0x1de4018872515ee 0x28cc3bf87730eee 0x13ac29088ef015a 0x184420480db0686)) (q (w 0x7442e869510aa 0x3e2c149406984de 0x23bc59984df0ee6 0xd0c32186950c22) (w 0x20ac400812d01b7 0x217400e88550006 0x332a034c26f00d2 0x202441084eb0172))) (q (q (w 0x1a600e885500d2 0x16fc71f82bf0c61 0x18446d38cd105de 0x137c1a541438d2a) (w 0x18c415f8143028b 0x1a442e86950c22 0x1a642b885104de 0x4e20a1c01d10a9)) (q (w 0x1024251810309c2 0xc0a1885b10be 0x3bca09cc06910ba 0x3dc12086ed04ea) (w 0x2df451786ad1626 0x14843b987770ef2 0x102433d80ad1466 0x40c24f849b0686)))) (q (q (q (w 0x2094415882f09d6 0x2174001801d0272 0x3c404410380d2 0x4e6251801d10ca) (w 0x2bd456b8cb50cd9 0xd2446a89c50a22 0x4a43ba87730bda 0xc435851d149e)) (q (w 0x2174251801d10ca 0x21bc410813909d6 0x9bc00e810310ca 0x1b3a034c85700d2) (w 0x1372081c14900a2 0x4a631685fb0bfe 0x18b4738859f0b2d 0x2174308885f0d2a))) (q (q (w 0xcc28441398282 0x4e40548853100e 0x29dc02d837110ba 0x2182019c14300d2) (w 0x180209cc4a319ce 0x128c00741538b2e 0x56615f8806801f 0x3c42e86110471)) (q (w 0x214c7468a90801f 0x36438e8b0b0356 0x5cc70c8a090f8e 0x1a409c800f04ea) (w 0x21740a180330946 0x1a9c49f80a2801f 0xce504871f0e46 0x3e42b800f103d))))) (q (q (q (q (w 0x214400e816d17c1 0x2174001814310b6 0xf6c0ac86fa80d3 0x12141c286688147) (w 0x3b1c1fb8e41074e 0x167c0ab853b0a6a 0x1a6c26286fb1322 0x217c05183db04ea)) (q (w 0x76a051c01d10ba 0x1fb409e8d4b010e 0xafc27e80cb17fe 0x19cc7c4880704fa) (w 0x4e60f083430c9e 0x201c43082bf05fd 0x9b427c41398272 0x271438f840d06fa))) (q (q (w 0x1c7446a899f0e36 0x14e209ec7210d5a 0xd9c20a84c30f92 0x2d3a0acc6990346) (w 0x5643f68165827a 0x201c43088590156 0x1ed40f08343047e 0x28c09c838b10a6)) (q (w 0x1a442a800f10ba 0x13d2034c851003a 0x165c4bc85fb0bfe 0x28e42e869b003a) (w 0x16540ab84bd0215 0x1bec4c881290b3e 0x28c1ed869b098a 0x2174007885f003a)))) (q (q (q (w 0x1c7429b40a380d2 0xca4245809713fe 0x1dc204bc1410722 0x21847c48251069e) (w 0x6f438e87910ca6 0x168c72b81b9004a 0x3a442d809710b2 0x8f440340978c9e)) (q (w 0x50c04b812310b2 0x3c1b880031c1a 0x28c034885d0b2e 0x21841b78852812f) (w 0x25c0a185971c1a 0x25e034800f10ba 0x8f46e3859f0c65 0x1ed442c40e98b2a))) (q (q (w 0x1a4007885d01d2 0x3e04b80a30c9e 0x28c007864d10a5 0x1a62cb8128801f) (w 0xe9a007c00f103d 0x3882027cc75009e 0x2cfc35940978bfe 0x1b644688b431b52)) (q (w 0x14843bf87730e4a 0x28e20484e9068a 0x78442b8f7d10a1 0x298c13d821281d3) (w 0x5b406d410b84fa 0x215407481e110c2 0x215c428801d10ba 0x31fc08340db90be))))))) (q (q (q (q (q (q (w 0x218409681770206 0x215442b85971846 0x37a2074c85d003a 0xca41cd84530c12) (w 0x36c074885e8207 0x36e42e800f03c2 0x3d8c21780150d51 0x17e451788ab0dd6)) (q (w 0xc43b9877711a2 0x10241a18a330a42 0x41e72584eb01d3 0x41c4038097048d) (w 0x2174007885503c2 0x25e00e80db10ae 0x205c0a980a90d3d 0x3a60748e4a8153))) (q (q (w 0x25c27580a910de 0x21540f080db10ae 0xa4a04bc01d10ba 0xc05188a3028a) (w 0x225c013808e8153 0x2a4435857d0aba 0x2822013c4d30006 0xa92028c0510e36)) (q (w 0xb9438d829b11a2 0x137c2d08a090ef6 0x16c43882931216 0xea4027408f84ea) (w 0x3ec396830d063a 0x18402e87ff0d6a 0x22740d9827f0df2 0x176017845f04ea)))) (q (q (q (w 0x1a5447880d9141d 0x15f4103855d00ba 0x5dc4d28051011e 0x117c269827500b6) (w 0x336c1494027804e 0x9a028c6430d2a 0x7442a800f025a 0x1572013c09710ba)) (q (w 0x9c42f405d9b92 0x305c42b402790ae 0x23c2030c0970522 0x2024438810f0d2a) (w 0x144430408f89a6 0x134c030808f00ba 0x217404b8027001e 0x34643524027803a))) (q (q (w 0x1e9417788d1138a 0x137c2d085eb1726 0x184434a82931216 0x9c7be840910c2) (w 0x215400784d30522 0x215c04b827510ba 0x21f2013c85f003a 0x14642a805b07b6)) (q (w 0xd62013c027003a 0x42a030c3c3030a 0x3704210855b00e2 0x2434763853b09aa) (w 0x6140f285fb0bfe 0x1846a381470232 0x26a434d84cd00d2 0x167a030c99111da))))) (q (q (q (q (w 0x1bec4c88061021e 0x16c013885310be 0x3c42e801d10aa 0xd4c1ad8998804f) (w 0x12c0428103072e 0x12e2cb80030652 0x221421e84e503f1 0x219460a885d0006)) (q (w 0x7e2030c027003a 0x219460a80610d06 0x10f442e8003110a 0x13ac030c01d004e) (w 0xc02b886a80d3 0x1a0c0ec806110ba 0x2c202bc02700d2 0x1dcc038c6d911a2))) (q (q (w 0x11a042c1d90efe 0x27c06e80430e46 0x21429083fd0172 0x1a4341805701d2) (w 0x9c0a0806103b2 0x145c64a8cdc8087 0x14fc72b8083037a 0x7647a2872b10b2)) (q (w 0x1502023c4e709c2 0x395c0568019037a 0x216c023868310b2 0xdc4025814303b2) (w 0x2174001801d0086 0x9c21e864f001e 0x1f5c2c3401990ae 0x219413a803b188e)))) (q (q (q (w 0x36ea01dc01d004e 0x17424584d1064e 0x7401d814b1106 0x9c327800f10ba) (w 0x215c00c80270066 0x21c433688688033 0x40ec42a40339012 0xe2444b403b803a)) (q (w 0x27dc79d87750906 0x204c0e682bf006e 0x102407481770006 0x2154007885d10a2) (w 0x7400c8857004e 0x19ac43040378076 0x78442c8441100e 0xdc2cb804b0076))) (q (q (w 0x9c327800f10ba 0x3b8a01bc01d0032 0x76438f8f45145e 0x1ed41a184091412) (w 0x9c42a81e10696 0x7442b803710ba 0x201a01dc851087a 0xdc43da80438a12)) (q (w 0x6401380370076 0xbdc179803c8033 0x1a6408c8858806f 0x92201dc8610c22) (w 0x11fc22d841501b2 0x11e1fb8f97061a 0x1034031812d0cbd 0x18678387ff00af)))))) (q (q (q (q (q (w 0x3f34462812b0ebd 0x11c03084df025a 0xec2d1853f0686 0x131c0a181e10a26) (w 0x9c42e8019001e 0xa0c02b87ec8077 0x131c1a1803b0d32 0x3c00c814303c2)) (q (w 0x8d201dc85110ba 0x217401d8807057e 0x2b2a01dc019001e 0x4f452186ad044e) (w 0x103450c871f0e42 0x222c34c82830fe6 0x221443288830a26 0x6400784c7003a))) (q (q (w 0x1ed413a885d0006 0x21aa023c03b004e 0xec42e800301de 0x16a423d4057808e) (w 0x31e47db82cb07a2 0x2b1c60f900f0c7a 0x36406e845b158a 0x344c0d681b1052a)) (q (w 0x290c3538aa503fe 0x286438e871f11aa 0xa0c05c87ef146e 0x144c43886990156) (w 0x21a435c800d005e 0x1ed4023805701de 0x9c0bb814104ea 0x13042638515087a)))) (q (q (q (w 0x217401d8019001e 0x157c5bd81d2808f 0x1ae460f8ec70c56 0x131c22a860906c6) (w 0xa0c0b287e680af 0x204411f88190d32 0x1861a187b5098e 0x8d442c823700ad)) (q (w 0x131c087819f19ae 0x15c030880880af 0x11c42a87b503c2 0x9c327801d0076) (w 0xee007801910ba 0xffc4b281b9006d 0x216c42c88611f12 0x742cb804b1c1a))) (q (q (w 0x9c327800f0006 0xde01d885d0032 0x1fdc19183cf0189 0x3a543e780d90306) (w 0x61c1f980d71dc2 0x144c44e86990156 0xdc02e87b5112e 0xec01380030282)) (q (w 0x3c00c84c710ba 0xdc02e8858808f 0xec1b880470246 0x64263885d004e) (w 0x29e44354019801e 0xc0378879174a 0x9c00c864f10ba 0xde00e885510ae))))) (q (q (q (q (w 0x7043ea85ab0c69 0x126c0c9870f136a 0x16ac2f68bf88077 0x1e5431a865718f2) (w 0xc3c3af876311aa 0x24ec270840914b2 0x40e2023c49b084e 0x23544e286570bda)) (q (w 0xc41c087390e6e 0xec74780471df6 0x3d141cf86e70dda 0xc3c18a84e109ce) (w 0x109c24d8a591276 0xee1a1840910a6 0x218c025c4eb01f1 0x9c00c803b00af))) (q (q (w 0xdc00e885510ae 0x6408288528077 0xb431a405d804e 0x168c02e88630936) (w 0x9c00c80370076 0xb600e885510ae 0x193c037816110d5 0x9c42e80030032)) (q (w 0xee00c8852806f 0x284018803900d5 0x22b477d80e509c2 0x126c02388af1276) (w 0x2154204803b084e 0x15c01b8027003a 0x7442b8855005a 0x12c01d402d8032)))) (q (q (q (w 0xdc400e885710aa 0x23ac01d402d805a 0x1fe2018c143004e 0x1e9c2458bd906ce) (w 0x19b444b83330242 0x3fc4df88a30d32 0x204c435819f057e 0x214201bc4270006)) (q (w 0xc401d80370aea 0x3c013802d0286 0x24c42c404790ba 0xafc07f866d024a) (w 0xdc4038861033e 0xb40a180310076 0x11c42e800f004e 0xdc0918032806f))) (q (q (w 0xb442e8031008e 0x23ac4294033804e 0x32c57c8398806f 0xafc04684fd18ce) (w 0xee2cb8807033e 0x20f40cf840f10c1 0xdc091803b008f 0x21740a1803306e2)) (q (w 0x9c0168019001e 0x21e4230886a8067 0x9c42e80030032 0x9c7c1801d10aa) (w 0x30200cc03304ea 0x68414184151ad2 0x218434c80ab0fda 0xa44428834300ca))))))))) (q (q (q (q (q (q (q (q (w 0x217400e88550032 0x66019802d001e 0xdc401882a1008d 0x217401987b50032) (w 0x3e0168027001e 0x13b439983b31659 0x28c6b38b430322 0x1f14392840905b6)) (q (w 0x3c31187c31562 0x1f46b3401990c2 0x1f1439285c105b6 0x3c30f87c10d5a) (w 0x3a00cc01910c2 0x6444a801d9722 0x645c888188033 0x842aa4019801e))) (q (q (w 0x1cd2013c85f001e 0x62016cb2d025e 0x1240074027804e 0x2152013c0270063) (w 0x1a32019c00f0042 0x1a8c34082ef16fe 0x137c270848b060a 0x38f46b3867f0a46)) (q (w 0x1440784090c3a 0x1c94003843d017a 0x1f0c49f87c515ee 0x3c010880d0c4a) (w 0x6401388130c2e 0xee247851a806f 0x32142f085af050d 0x1c5c07b840b0e56)))) (q (q (q (w 0x7141c080151626 0xdc07083431ec6 0x2ac449f86ad0076 0x1f0446088d5138a) (w 0x18943dd87b90f86 0x203c4068409017a 0x1c010843d004e 0x216a00cc00f0032)) (q (w 0x7445440278c36 0x3b3406c8180806f 0x6600c8037001e 0x60201bc01d10fd) (w 0x6401b800f01e2 0x6400e888a8033 0x15b200cc00f0092 0x6201bc56b007a))) (q (q (w 0x17cc16c40198066 0x218432c800e8067 0x3cac003403d8032 0x6601e8019001e) (w 0x4b479280331739 0xce3e286d90f72 0xf642d809510b1 0xa7c2d085a30356)) (q (w 0xc400c4047804a 0x844304019900e 0x532024c8550063 0x4b446584eb117a) (w 0x33ac7de87168097 0x3202bcd7f0d9a 0x40541bc405d93fa 0x220a030c401093e))))) (q (q (q (q (w 0x122031c89d0042 0x1a60078065803a 0x3c032c45d00c9 0x1ac063800e80d7) (w 0x1be003887e80d7 0x2ad203ec5991bc5 0x1af432a4083893e 0xd4233846509f6)) (q (w 0x9a479686c500da 0x443a48229060a 0x32bc1da812d0af2 0x234457b86d91e4a) (w 0x28643dd88d50f72 0x3c31187c50e4a 0x46034806b0032 0x201c0088c73001d))) (q (q (w 0xe2406c80248023 0x10e436040198b46 0x9630d80c902d6 0x31c42c80191a71) (w 0x1bc00cc00f08ba 0x1a40078001003a 0x440d181708003 0x2ebc3f64035801e)) (q (w 0x56c398805500d7 0x1b6008800f0c3a 0x1ae02a808700d5 0x1942042cc49001d) (w 0x403c24481310956 0x3cc1148caf05ea 0x1f1457b8725137a 0x1ee446887bb11aa)))) (q (q (q (w 0x272043c00f0c4a 0xd8c1c680230412 0x21c40f84c70982 0x1ac0b180850fda) (w 0xc3401a806d024a 0x11c06c8d0d147a 0x1eec3e18af71562 0x31c28486250f8a)) (q (w 0x142a1858d0a8e 0x11740008857001e 0x3a000c01100d2 0x1a422e8001089a) (w 0x7a4063400190b6 0x117400785670002 0x64034402380d2 0x8e0088023003e))) (q (q (w 0x21fc4458e2d0c8d 0x8c2b38001000e 0x1940078b91001e 0x24fc0ce4023801e) (w 0x1f0c3928af711aa 0x21ac31187c50f76 0x600780230002 0x442880bb001d)) (q (w 0x62000c00f018e 0x21540088001003e 0x3c018800f089a 0x60078c73003a) (w 0x3e438801f1139 0x1c9449f86cd06ed 0x348c3e287c30802 0x388c40f85090c4e)))))) (q (q (q (q (q (w 0x1f945a483d10916 0x332008c00110be 0x7244cd804504a6 0x1b54218801f022a) (w 0xb6c00740198002 0x843f2848b0022 0x1f342a388570002 0x217c3f28b490032)) (q (w 0x18540ea400f8002 0x217400087bd1416 0x217a007c85f001e 0x1b8a008c00f04ee) (w 0x251200ec85d0002 0x10247be889f0b96 0x7400f886d04ea 0x142200ec4e90ce6))) (q (q (w 0x151c00e80030992 0x217450580d0803b 0x760008855003a 0x7442b8d5f10b9) (w 0x3c0088001022a 0x1e41cb400f90be 0xca403b859906be 0x3c40340118002)) (q (w 0x207c02b8b42803b 0x1c9428a86a10ea6 0x43e1893f0f8a 0x100c23b823a803f) (w 0x2e241bc8c1f0512 0x9c02f833d06ca 0x4944fe8c9108da 0xc341978149001a)))) (q (q (q (w 0x3dac06c8109023e 0x215c7668f6d098a 0x84218861d003e 0x1f1436c80050092) (w 0x2ac43dc88fd138a 0x7e000861f0f86 0x7442f801110a2 0x16ec3fa4011818e)) (q (w 0xca403b80d9009e 0x40058ea91c3e 0xc62a380428047 0x13c01183f50fd9) (w 0xca403b80d90916 0x47548e1f1cce 0x217c008803110a2 0x7400f885e8023))) (q (q (w 0x120a008c0c70022 0xe5a00fc0010576 0x1dc1af85950d92 0x8e00086150652) (w 0x2cf201ac615003d 0xd442e4045823a 0xc0db40478022 0x2834409404f8046)) (q (w 0x3b3202bc2750006 0x15c407805f845a 0x3c40a804f1032 0x3e023885f0022) (w 0x21c2008c01110b9 0x13c0118003039e 0x13e2188615019e 0x44027805f10ad))))) (q (q (q (q (w 0x3e023885f001e 0x138407380391bd5 0x11a455386f70cbe 0xcfc20483431ab6) (w 0xaa46a3403980ce 0x11e0008d5f0df6 0x724194884b0dfd 0xf64000827d0576)) (q (w 0x11c00788550006 0x1fb2027c85f0022 0x31d41fb84190856 0x2144502832901a6) (w 0x151c48a84e90002 0x1c2a02bc04710ae 0xc027805708be 0x11c0078855003a))) (q (q (w 0x2182027c85f0022 0x15e42885951846 0xaec13e89b710c1 0xe440f405f8002) (w 0x15c464805e8073 0x215442f801d009e 0x11c42b8011001e 0x46202fc01110be)) (q (w 0x223c34a840904ce 0x15c02f88a31e76 0x217c023801d009e 0x3c008800310aa) (w 0x3423e8e48801f 0x1b541298101074e 0x4544cd80190fca 0x407680010392)))) (q (q (q (w 0x83c026815e8023 0xcd4118800d00ea 0x40439d828b05d6 0xadc47f82b3046a) (w 0x3c32781151336 0x34a00cc0010392 0x166400ecc331d2a 0x1582023c0010652)) (q (w 0x193c2c680950422 0x13600081c9001e 0x62c79184d10b79 0x182c007864f0236) (w 0x4022404f8002 0x25402689dc808b 0x724007864f0a86 0x201a02bc0010236))) (q (q (w 0x5420540118022 0xd0c1c08f6300c2 0x216c20480e10076 0xadc3c08857009a) (w 0x151c08a899b0032 0x1ee40e4800f087a 0x24fc55887bb11aa 0xc440380010f86)) (q (w 0x46311801110aa 0x4200acb910091 0x46c741401198e6 0x80440f40198002) (w 0x166403e8a21009e 0x40e4800f0652 0xc402588508063 0x1f0c49f87b911a2))))))) (q (q (q (q (q (q (w 0x215c31187c50db2 0xc66398011002a 0x1fb2019c0330c45 0x15c2d081a108e6) (w 0x2144019885b007a 0x7242a384c70032 0x431187c10d5a 0x12ac5fd8f4c8033)) (q (w 0x195432d87050bde 0xcc01e85a11f6e 0x1c94185827104d2 0x23443dd88d50f8a) (w 0x6440f86230f72 0x214400781c90a8e 0x4400a8001008e 0x1f143928a090062))) (q (q (w 0x32008c85d0c46 0x12bc0768b831c26 0x206434f8c048033 0x400c40318002) (w 0x3b402e869e8033 0x19cc4038c05095e 0x10c4022800f0c9e 0x400880230c2a)) (q (w 0xc400c88068067 0x1854022800f0c9e 0x6600880330046 0x384c00684af100d) (w 0x8c00c83570502 0x660088855008a 0xd4001828f001d 0x33c42b40318022)))) (q (q (q (w 0xce30a843110a2 0x2b7c1e68bbf153d 0x1a641df862d027e 0xfb400186130c2a) (w 0x218400085031da6 0xcc1ab8281144a 0x8c01a80450062 0x8e008800f0c9e)) (q (w 0x212c2af832f1c8d 0x9f400f88030bfa 0x3c32781c90576 0x2152018c0010022) (w 0x7200cc0190046 0x400883290b2a 0x1542758d5a803b 0x494725402382be))) (q (q (w 0xc42d84090046 0x4542a380431422 0x400c8011100e 0xce17f80c28047) (w 0x3c508802310ae 0x44001885b0062 0x46c6ef40238002 0x37a45a68609103e)) (q (w 0x245419480d307ee 0x3c327854710a2 0x401882750022 0x197c6d080828077) (w 0x102419f86bb002e 0x9d4033834308d2 0x64007803b002f 0x44001885b0062))))) (q (q (q (q (w 0x1c7c504400f8046 0x215c00e88510c96 0x216c0118275001e 0xc21e85470062) (w 0x932007c0190022 0x892008c00d0102 0xb7c0f2874b015e 0x403a8219042a)) (q (w 0x8540f3874a8033 0x3400880810de2 0x6600081010032 0x113200ec01510b9) (w 0x217400e845d001e 0x158405a855e803b 0xc636b80b28047 0x49a01dc197056d))) (q (q (w 0x3c01d403d824a 0x122c153403b8002 0x2dc2021c69501fa 0x1e02022cf611f46) (w 0x1dd4011809b01b2 0xea011c4090a46 0x40e482bb04fa 0x38141ed8044808f)) (q (w 0x745088515001e 0x82a022c001100e 0x284430e811309e2 0x114001885b10a2) (w 0x4403801d0b16 0x170c5758a508097 0x8bc6bc87470b8a 0x1024007804b10be)))) (q (q (q (w 0xc42d804510a2 0x201c00e858b04ea 0xd0c1178aec8097 0x12c42a83db084e) (w 0x214c42d804510a2 0x11600e8003001e 0x32025c05b10a9 0x7a026c07300fe)) (q (w 0x12c22788610c22 0x216c15d8f5b10aa 0x7400788530006 0x1b64180404f8002) (w 0x9d4634877f0e4a 0x1afa02ac49b162e 0x3c429804f0062 0xc346e24031808a))) (q (q (w 0x207c2118565152e 0x214c02282e10cc6 0x1a44317804710a2 0xaec00780310392) (w 0x11e000801d04fa 0x11c42f822f0045 0x740e482bb04fa 0xc4428800f10a6)) (q (w 0x28bc7d640238002 0x2fc6bc87a9087e 0x10240078853140a 0x216c011846904ea) (w 0x2144022801d0006 0x185402140478062 0x3c429885f0096 0x7401888510812)))))) (q (q (q (q (q (w 0x11c430802304ea 0x2144204802300aa 0x11400788530062 0x8e00082ae803b) (w 0xada018c0010565 0x408d40438002 0x11e0008108808b 0xaa2027c0010221)) (q (w 0x408e40558002 0x176000828c80af 0xa2a02fc001037d 0x417040618002) (w 0x1a600086da80cb 0x2842035c0010df9 0x439f406d8002 0x1d6000874080e7))) (q (q (w 0x1eb203bc00101a9 0x43f240798002 0x1fe000880280fb 0x1bba040c0011091) (w 0x42ab40838002 0x21e00087a2810b 0x22c2046c0010d15 0x446c408f8002)) (q (w 0x25e00088468127 0x198204dc0011a6d 0x447f409d8002 0x28600087cc813f) (w 0x1ea051c0010fb5 0x4301407b8002 0x2ae0008a0a8153 0x452057c0010219)))) (q (q (q (w 0x408b40b18002 0x2d600082ba8167 0x266a05cc0010391 0x415840bb8002) (w 0x2fe0008470817b 0x70a061c001038d 0x407540c58002 0x32e00081008193)) (q (w 0x1bc2066c0010419 0x41d640cf8002 0x34e00086de81a3 0x16205bc001016d) (w 0x407640598002 0x6000809881ab 0x32c2cc8e2f0021 0x1542008c0b90176))) (q (q (w 0x184405440998156 0x1fc0dd884a81b7 0x64331803a80ff 0x2e405d80950b1a) (w 0x3c05d80b68033 0x5b44b48cfc8077 0x34c006409590aa 0xcf42368ad1026e)) (q (w 0x19dc26f85ed0ad6 0x271447e85c11aea 0x34e05a8550816f 0x2d400f85fd00fd) (w 0x21ea00fc5990172 0x94008406f80de 0x215c01a885d000e 0xea008c00f003a))))) (q (q (q (q (w 0x2ffc05b40198032 0x187c3dc801910b6 0x217400380490022 0x2e401a80bb0196) (w 0x46403845d001e 0x218413a8beb10b9 0x1704099885e8033 0xc036885b0aa2)) (q (w 0x9d442b82f90032 0x46008801d10c2 0x1c30c80a910b9 0x215c00788070022) (w 0x9a41a84007803a 0x2fac17c84ff04e2 0x271447e85c117ba 0x5d2008c61f0f72))) (q (q (w 0x23f42e08ee503c6 0x217422e80148033 0xe9442e4035806a 0x277c4dd885f0c4a) (w 0x215c51682f90e3e 0xee01a8275003a 0x218402483b710b9 0x1fe22e801d10ae)) (q (w 0x19cc012803b10b5 0x9603f801d10ae 0x9d417c803d03ed 0xd4012885100ce) (w 0xfbc471403b800e 0x14ac09280c111ee 0x141c0a0814f029a 0x11ac13a82ef090e)))) (q (q (q (w 0x141c42e86990436 0x117401d88610092 0x3c429801d10ae 0xd4012885100ce) (w 0x122003c567000e 0xc42e845d1566 0x1e01a800710b6 0x214475783e310c1)) (q (w 0x215c00f827d016a 0xc42d885507b6 0x3c003844d10ba 0x1b4019401f803a) (w 0xc42d88530096 0x3c003844d10ba 0x9600e8857003e 0x18445b7809510a1))) (q (q (w 0x9401f88610d32 0x214c42a84270096 0x113442e800310b6 0x215c00f800f000e) (w 0x17bc5de4007803a 0x3e49888d516ae 0x4b42318c470ecd 0x11c02b800c803b)) (q (w 0x37b40c68080803f 0x634384402582ba 0x4dc09a8079001a 0x2c42188999004a) (w 0x9605d807300fa 0x10a019cb9110b9 0xee00680358186 0xd600680570069)))))))) (q (q (q (q (q (w 0xd201dc0b30075 0x169453740358126 0x2d44c1403d8632 0x12620480de807f) (w 0x19cc34f803f10a9 0x1c42c403f8066 0x1ce37f885080af 0x1e605a88550c2a)) (q (w 0x384c78286650069 0x216a01ac0b51306 0x137c00180790092 0x15c0198855006a) (w 0x18540684035807e 0x185405780be8093 0x6ac49787dc80ff 0x2f401188df01b2))) (q (q (w 0x8e3378c290c6e 0xae2e0853f0055 0xac1e385a10045 0x3f14101864f0916) (w 0x169c1cf8717048a 0x385c27184ed0b4a 0x1704204831301be 0x14fc403885110a6)) (q (w 0x1fc017817700ae 0x2d403280830076 0xcc01f88550092 0xcc001885b006a) (w 0xae02488508047 0x26a01dc0790065 0x1e0c1c18e9d0026 0x5e413480190e6e)))) (q (q (q (w 0x169c67586e91f8a 0xc4c70b80df0b4a 0x10242e0853f10a6 0x4e01a80570076) (w 0x380424e85ef14d1 0x4c435882b10f2 0xd402b80490006 0x215c011803310aa)) (q (w 0xcc001885b182e 0x1994034401390ae 0x165c04285ff0102 0x197442940198dfe) (w 0x9ac12d877a8047 0x1d40eb403589d2 0x3d2c22a860d013e 0x31c42e403b800e))) (q (q (w 0x4c034c45d007f 0x21746fc862680eb 0x6203ac07500ae 0x331200cc0b1016a) (w 0x6442840798116 0x6600184c9100e 0xc42d827517a5 0x37a00cc85f0032)) (q (w 0x21442cb87ed00f2 0xcf42e08f7d1a0a 0x78427480570082 0x2602020c01300ea) (w 0x13a401a82d10ab2 0x101417b82f3103e 0x13a413a894b178a 0x17040568007011a))))) (q (q (q (q (w 0x64001885b09d2 0x1d4009885f0082 0x216c27484408033 0x1d400c800300ae) (w 0x9ec10b40198026 0x10622e8050806b 0x8a009c0190026 0x4e42b80130032)) (q (w 0x116200cc01f0ed5 0xa402b40239522 0xcc42a809910be 0x42028c8070026) (w 0x22c4c2401186e2 0x164c74a8cdf05f2 0x4c008885b1e26 0x3eac7b480368023))) (q (q (w 0x1c942e0853f17aa 0x27143dd88c10f8a 0x1ee447e87c10d5a 0xfac0a440378c42) (w 0x3b3421880d9003e 0x3a6c3cc40758026 0x177c26f8c3f005a 0x19dc33c8beb0b8e)) (q (w 0x1f0c55887b911fa 0x133403283c9004e 0x1b6449880c9103e 0x230400980510f8a) (w 0x2b9417c86210f76 0xdc42d807510a6 0x1b6442f801110a2 0x14402b86210f8a)))) (w 0x4642e8ab3000e 0x217400880070045 0x23 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,140204712927389),(1,2040039),(2,139102516093015),(3,229),(4,631424684080498639507530383508),(5,123709488275657),(7,1878069769794723860),(8,136353871290454),(9,1835135),(10,991318),(11,37782732329133343387230233),(12,1139534415078695046),(14,423386199231954969),(15,14295408774),(16,17114521721),(18,968391028410359848),(20,8523849829),(21,136903626653736),(24,101167016476820),(25,2031743),(26,70124486727688821234794536),(28,386274772757912875454620311577),(29,66498779297104695317921833),(30,1878056576125411405),(31,16644751484),(32,14228095063),(33,103366442385556),(34,14295474325),(35,14295408787),(36,136903627710504),(37,14362312789),(38,110510717673609),(39,10268876933),(42,12685090965),(43,100),(44,1148544913673740501),(45,8322211925),(46,1466515),(47,1315075283132653572),(48,1532083),(49,1026889992394014806),(50,16980091037),(52,16644014167),(53,1148557008301686957),(54,16711622680),(55,136353669955668),(56,130881457447812586023780377),(57,1121531559494090792),(59,1026874047126118425),(61,1121514515252584593),(62,120960709206169),(67,1153060609606779054),(68,563009333559517271),(69,110510650499112),(70,139103523479709),(71,8412674679794329395332),(72,140204444156000),(75,900801843922436120),(78,55617155409764653877469276),(79,116010826104980),(80,1139534415213011097),(81,10268876934),(82,77078208505925740832948372),(85,16711622809),(87,10537345173),(88,14295441557),(90,16711622696),(97,11074052136),(98,11611185192),(99,14362312825),(102,1049439878515859496),(103,846777895284154408),(104,136905708085288),(105,1139547610023649320),(106,118211795853465),(107,77077322994643010936012920),(109,140204444491929),(113,563003285574361113),(131,463924093772177448),(148,77380587629361429544083657),(157,14362542231),(168,563009333559107613),(170,229256563826724),(191,1148557008301646037),(195,5172631011987813830260109830455416),(199,74356870569256874620395593),(201,1531277205459083284),(215,68726389776425),(218,32644723813277031559536645),(242,96218475716648),(247,126455515504681),(249,1148557007630541001),(250,55616971023410153370222632),(254,9445881522747793481943),(266,8560118003803140194344),(268,8560118009300698333224),(279,138552692973661),(294,70126183868674899044253736),(316,309517654618958857042269863956),(327,126452361044009),(339,633902378470275573496093999152),(352,1148544363515273416),(355,136351858229289),(383,140204444491960),(387,9445872513899271258321),(433,120410818715796),(442,3800452665380647936007),(452,1878118152534990949),(481,77380587534781988608737468),(491,202317387915312),(500,27252176056876435226921093484421652497),(505,9445881507353623863456),(511,572025879065829438),(525,42540468503563585849271541239979344028),(599,1121514518138265747),(606,1153060608130375893),(635,69825901404201),(647,75263860509777120109789329),(659,16711147645),(677,314467903028394925562536460327),(715,136904835670056),(717,1049465172316979241),(718,1117020816129425449),(727,14021128846212858257453),(802,309517654618958853193173540884),(826,15385971783267253198949),(854,3481969),(856,213858904293420),(867,1148541614467227795),(893,1139547610023633080),(895,1121531560635858984),(914,3547457),(915,544983388566921241),(1038,47831507476500),(1050,563005485268672541),(1120,3416421),(1130,3416445),(1136,9445872513899271258316),(1154,572025879065829424),(1180,563016481123377220),(1183,3514721),(1193,3449173),(1202,572025879065829414),(1208,187475122028636),(1223,228704928890960),(1224,1139547610023633044),(1243,1148557009912398008),(1246,991294),(1250,3383655),(1256,1148557008301629628),(1265,9408979025202096079020),(1276,959379434061930644),(1284,2621481),(1352,15301845101),(1376,900788651461107797),(1387,1026930674592751688),(1388,3579091711206292111377),(1394,125357748035653),(1403,3547445),(1406,3800466178930859647044),(1410,3579051196404717559828),(1416,1878069771338817604),(1423,3726679202636424093766),(1468,32644723813290777401393160),(1473,140202699579596),(1480,1040505),(1503,138551150108828),(1511,14362534021),(1527,69827377684528),(1531,9445881522749001416890),(1540,27203930345656096844718084),(1543,3136320334185749331972),(1575,1148557009912176828),(1591,1878069770869022805),(1593,991273),(1605,841829755485587614731245502468),(1607,13209454080476299665487),(1649,9076798001593969737874),(1650,9445872497405590012092),(1656,1657393389127729200),(1686,1044949476249731207),(1700,1148557009912398039),(1717,436899747228958742),(1718,59380138213393),(1752,9445872506202488479932),(1792,3726679198787932069917),(1798,140204444549345),(1800,130307430326444),(1804,68726725247017),(1829,463924093772177430),(1840,193520556802135),(1848,140204713124024),(1852,1148557009039925461),(1866,123709689569481),(1867,9445881522749001416924),(1879,1148554809748234424),(1909,27204041048639637018427396),(1917,12618036865013211799574),(1986,563005485268770889),(1993,572025879065829446),(2011,208915598770235)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753257 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x34c02b84f710b5 0x149c009800310be 0x17a008c8550022 0x8e00d86b10dca) (w 0x2172013c6fb10b9 0x4c0138b91016a 0x152c1ff402d9722 0x216c4b289051f26)) (q (w 0xb442f80330006 0x217a016c0570022 0xc03686fb051e 0xce01680130066) (w 0xfc40f7813b00a5 0xe9c1c3838f043e 0xc8c0948e110a62 0xf0c6d88ce51d2a))) (q (q (w 0x1a6c02a801f097a 0x117416380031322 0x1c00984c50022 0xb40098b91004e) (w 0x217a009c0330282 0xb413a801317de 0x10400840138022 0x1c00988590052)) (q (w 0x1dd401e8c0e8023 0x2bf429180f5068e 0x12747008b05163e 0x52009c4090626) (w 0x9e42e801f80d2 0x9403e82c109b5 0x44430402581aa 0x3edc01189388053)))) (q (q (q (w 0x16bc1218a9102aa 0x216401f830b137a 0x1eec39288c111aa 0xa401086230f8a) (w 0x57a011c85d000e 0x2d4429802d8162 0x9442a40338046 0x184437f82ff0006)) (q (w 0x1d7a012c0b51ce2 0x6ac4288efb02aa 0x2f3c0478425013e 0x1c22e80b1024a) (w 0x217c012885b00ae 0x184400186ff1ce2 0x960118029016a 0x1ec0c483e90fe1))) (q (q (w 0x1c43b800310f2 0xbac0f881f4806f 0x18401b8bbf0352 0x33c06181630062) (w 0x217c431800d0146 0x39c402484af026e 0x9417f800310aa 0x8c05a80290066)) (q (w 0x2d4012802c8063 0x3c4c740258046 0x223441484090936 0x322a007c00710d2) (w 0x27144a9893f191e 0xc6c3e587d10faa 0x219c25482790cb6 0x34017809715ae))))) (q (q (q (q (w 0x3c29f84af009e 0x39c442f80d9015e 0xbfc30880d110aa 0x1c01180b50052) (w 0x63c3228826805b 0x2bc007802d0b46 0x2154738885f01b2 0xa417f861101a2)) (q (w 0x21aa016c023016a 0x3c016888f031e 0x217c0af80d9015e 0xbfc00188551ce2) (w 0xa430880d1016a 0x16a007c0330046 0xcc00788571582 0x184406880b505fe))) (q (q (w 0x218a007c0230052 0xc443c88751c96 0x34405a82ff0006 0x9401180290c22) (w 0x215a012c00f024a 0x217c4288057031e 0x34405a82ff1ce2 0x9401180290c22)) (q (w 0x109c24d8d6a805b 0xb442a88570096 0xbfc0078125004a 0x3e0118029016a) (w 0x184400780cd0c65 0x3e01180b50052 0x89400681e50069 0x18402e80c50186)))) (q (q (q (w 0x7941188224801b 0x10c12682150432 0xc04e8061001a 0x3c403400d816a) (w 0x184405a8072801f 0x22012c0230052 0x39c442f4009800e 0xb601180b50052)) (q (w 0x313c1108b8317ed 0x2152017c06513c6 0x207c0228009020e 0xc42c885b106a) (w 0x8c014800f0282 0x1c0128371005a 0x8c05a80290122 0x1854017400990a6))) (q (q (w 0x3e00380230d2a 0x8c004802b0095 0x4c007881e804b 0xa442c885b10be) (w 0x8c001804b004a 0x64a007c0070012 0x22c00680d912e2 0x165c6b688550fda)) (q (w 0x216c4288a910092 0x2424d800310b2 0x360038023001e 0x3c0068f8510b1) (w 0x2182004c0070012 0x2401180b50122 0xc2cd40098022 0x1a642cd862c801b)))))) (q (q (q (q (q (w 0x2400380030c22 0x201c0588388801f 0x189c42f87bb10b2 0x160038015000a) (w 0x21b4055800d0c65 0x3600480071012 0x217c24585a31c31 0x1b40588e710076)) (q (w 0x2442c880710ba 0x18440064013800e 0xa4002801310da 0x366398008800b) (w 0x34b2002c00510a5 0x190c03583071c22 0x1a5c2628e790032 0x7cc4494013800e))) (q (q (w 0x1c03b88671102 0x101403840238012 0x3984153877f0ee6 0x3a5a012c00904ea) (w 0x9424588e10a1e 0x4b40d38ad90fda 0x190c22e814109d6 0xc42d86950c22)) (q (w 0xfc0468009000e 0xa4011885f08ba 0x8e42b8007000a 0x38c00e83751dd5) (w 0x2403b827509d6 0xe9c0da83d1000e 0x1141b189f90a7e 0x224001881f10b6)))) (q (q (q (w 0x2164548885d02a2 0x34002827500ee 0x215c00380090046 0x134029401d90a2) (w 0x4ec0f580a706c2 0xfcc043859d034a 0x643218013008e 0x35c34b84c50002)) (q (w 0x2400588a710be 0x50400f8011000e 0x1544e888608003 0x442f86fb1322) (w 0x7400288510022 0x6c1eb8c088003 0x1c8458881550d5a 0x282424b84ab0e3a))) (q (q (w 0x168c022882d1c32 0x34453889901ae 0x4002814104ea 0x440038009003a) (w 0x21640d7885a800b 0x1400180070012 0x31cc43640018002 0x740008871001e)) (q (w 0x642980090022 0x4400380631131 0xa403689b6800b 0x217c01380030b36) (w 0x24003800106e2 0x36006885c8017 0x1dc4408d491125 0x216a009c009000e))))) (q (q (q (q (w 0x217c04688570072 0xc2cd80290026 0x41b8800b001a 0x2162005c0070012) (w 0x187c3e086ad19e2 0x24000840904ea 0x215c005885d000e 0x201c05586328027)) (q (w 0xc2cd80290c22 0x2400083710026 0x5c42d4019800e 0x215c003800900ee) (w 0x2c00c80130006 0x222a005c8530002 0x5fc00888190142 0x4e42f803f08ba))) (q (q (w 0x1eec57b8675100d 0x217400986250f8a 0x44037800b00ae 0x5e01080c68027) (w 0x5c452817f110d 0x227a00bc0690052 0x544438059035e 0x2400b80050052)) (q (w 0x21743938008800b 0x2c0008013000a 0xa2002c01100de 0xdc40058005001e) (w 0x1621e80018002 0x3862005cc6f0ee9 0x217c42b8a91045e 0x3405580291ce2)))) (q (q (q (w 0x3e00380050012 0x1c42b8077100d 0x3e22e800f0012 0x106c363860519c5) (w 0x7f42cd8187014a 0x36c30a861d0006 0x3c70685070d32 0x14004800d0052)) (q (w 0x2c7304005800e 0x14025849b10aa 0x2e42b800100ae 0x2072007c00510a9) (w 0xbfc052806d01b2 0x2c006802901b6 0x460038009001e 0x2a441a1806716f1))) (q (w 0x3abc036885115ca 0x166c02b853f0052 0x1402580030022 0x24007800b001a) (w 0xc42d8001000e 0x1a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h30 h32 h44 h52 h56 h58 h59 h64 h79 h91 h108 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3965 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3918,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1017,Z2022,(R u121 Z2938 121)⟩,⟨⟨Z181,Z4124,Z181,Z181⟩,(R (R Z1232 u96 96) u120 120),(R u101 Z2310 101),Z3242⟩,⟨Z488,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),Z2409,Z3519⟩,⟨Z700,(R (R Z1843 u44 44) u52 52),Z2643,Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3949,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),(R Z2060 u120 120),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z296 u69 69),Z4152,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1315,Z2344,(R (R Z3315 u96 96) u120 120)⟩,⟨Z507,(R Z1737 u33 33),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3617⟩,⟨Z818,(R u101 Z1889 101),Z2753,Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),(R (R Z2138 u44 44) u58 58),(R u57 Z3118 57)⟩,⟨(R u1 Z408 1),(R (R Z1441 u91 91) u96 96),Z2365,Z3339⟩,⟨Z565,Z1771,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3660⟩,⟨(R Z906 u17 17),(R u101 Z1935 101),(R u56 Z2811 56),Z3862⟩⟩,⟨⟨⟨Z158,(R (R Z4064 u27 27) u91 91),Z158,Z158⟩,Z1182,(R (R Z2191 u44 44) u59 59),Z3198⟩,⟨Z465,Z1545,Z2383,Z3458⟩,⟨(R Z616 u108 108),Z1801,(R Z2591 u122 122),Z3719⟩,⟨(R (R Z957 u17 17) u27 27),(R u37 Z1974 37),(R u56 Z2875 56),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3928,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1026,(R u56 Z2028 56),(R u121 Z2942 121)⟩,⟨⟨Z185,Z4131,Z185,Z185⟩,(R (R Z1256 u17 17) u27 27),Z2325,Z3258⟩,⟨Z495,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2416,Z3560⟩,⟨Z711,Z1848,Z2675,Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3953,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R u57 Z2070 57),Z3087⟩,⟨⟨Z333,Z4167,Z333,Z333⟩,Z1326,Z2348,Z3319⟩,⟨Z516,Z1752,Z2471,Z3632⟩,⟨(R (R Z827 u79 79) u96 96),Z1905,(R u56 Z2767 56),Z3828⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),(R (R Z2143 u44 44) u58 58),(R u121 Z3143 121)⟩,⟨(R u65 Z437 65),(R u21 Z1461 21),Z2369,Z3399⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1782,Z2551,Z3666⟩,⟨Z924,(R u101 Z1939 101),(R u56 Z2815 56),Z3868⟩⟩,⟨⟨⟨Z162,Z4106,Z162,Z162⟩,(R u56 (R u32 Z1191 32) 56),Z2215,(R Z3205 u122 122)⟩,⟨Z471,(R Z1549 u96 96),Z2388,Z3495⟩,⟨(R u15 Z622 15),Z1811,Z2613,Z3742⟩,⟨Z972,(R u101 Z1987 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3932,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1037,Z2042,(R u121 Z3026 121)⟩,⟨⟨Z247,Z4138,Z247,Z247⟩,(R (R Z1282 u81 81) u91 91),Z2333,Z3262⟩,⟨Z499,Z1724,(R Z2432 u79 79),Z3568⟩,⟨Z722,(R Z1865 u108 108),Z2682,Z3786⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3960,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1104 85),(R u121 Z2093 121),(R (R Z3101 u108 108) u122 122)⟩,⟨Z399,(R Z1337 u122 122),Z2353,Z3323⟩,⟨(R u15 Z525 15),Z1756,(R Z2482 u108 108),Z3645⟩,⟨Z897,(R u37 Z1909 37),(R Z2778 u53 53),Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4053 u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1158 85),Z2161,Z3166⟩,⟨(R u65 Z446 65),(R u85 Z1490 85),Z2373,Z3433⟩,⟨Z594,(R Z1787 u33 33),(R (R Z2565 u52 52) u58 58),Z3707⟩,⟨Z929,Z1958,Z2852,Z3876⟩⟩,⟨⟨⟨Z173,Z4113,Z173,Z173⟩,(R u56 (R u32 Z1197 32) 56),(R Z2220 u108 108),(R Z3210 u122 122)⟩,⟨Z475,(R u32 (R u15 Z1556 15) 32),(R u15 Z2392 15),Z3506⟩,⟨(R (R Z665 u69 69) u79 79),Z1818,(R (R Z2619 u52 52) u59 59),Z3756⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1999 101),(R u57 Z2925 57),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3939,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1041,Z2050,(R u121 Z3037 121)⟩,⟨⟨Z284,Z4145,Z284,Z284⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2340,Z3296⟩,⟨Z503,Z1729,(R (R Z2456 u44 44) u64 64),Z3613⟩,⟨(R (R u15 Z747 15) u16 16),(R Z1869 u108 108),Z2689,Z3792⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4025,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),(R u121 Z2106 121),(R u57 Z3106 57)⟩,⟨Z403,Z1434,Z2358,Z3331⟩,⟨(R (R Z559 u79 79) u91 91),(R Z1761 u97 97),(R Z2486 u108 108),Z3653⟩,⟨Z901,(R u37 Z1913 37),Z2799,Z3858⟩⟩,⟨⟨⟨Z150,(R (R Z4057 u27 27) u91 91),Z150,Z150⟩,(R u85 Z1168 85),(R Z2168 u122 122),(R (R Z3183 u30 30) u58 58)⟩,⟨Z459,Z1533,Z2377,Z3439⟩,⟨Z612,Z1797,Z2583,Z3713⟩,⟨(R Z934 u81 81),(R u37 Z1969 37),(R (R Z2856 u117 117) u120 120),Z3880⟩⟩,⟨⟨⟨Z177,Z4117,Z177,Z177⟩,(R u56 (R u32 Z1202 32) 56),(R u37 Z2278 37),(R (R Z3234 u59 59) u64 64)⟩,⟨Z479,(R u32 (R u15 Z1563 15) 32),Z2399,Z3512⟩,⟨Z678,(R (R Z1839 u44 44) u52 52),Z2636,Z3761⟩,⟨(R (R Z1011 u28 28) u52 52),Z2016,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3922,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1019,(R u56 Z2023 56),(R u121 Z2939 121)⟩,⟨⟨Z182,Z4125,Z182,Z182⟩,Z1235,(R u101 Z2311 101),Z3245⟩,⟨Z489,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2411,Z3521⟩,⟨Z708,(R (R Z1844 u44 44) u52 52),Z2644,Z3775⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3950,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R Z2061 u120 120),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4153,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1316,Z2345,(R (R Z3316 u96 96) u120 120)⟩,⟨Z510,Z1749,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3618⟩,⟨Z821,(R u101 Z1891 101),(R u56 Z2764 56),Z3824⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4033,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),(R (R Z2140 u44 44) u58 58),(R u121 Z3132 121)⟩,⟨(R u1 Z417 1),(R (R Z1442 u91 91) u96 96),Z2366,Z3341⟩,⟨Z567,Z1773,(R u121 Z2516 121),Z3661⟩,⟨Z920,(R u101 Z1936 101),(R u56 Z2812 56),Z3863⟩⟩,⟨⟨⟨Z159,Z4103,Z159,Z159⟩,(R u32 Z1187 32),(R (R Z2193 u44 44) u59 59),Z3199⟩,⟨Z466,Z1546,Z2385,Z3460⟩,⟨(R Z617 u108 108),Z1808,(R Z2592 u122 122),Z3721⟩,⟨(R (R Z962 u17 17) u27 27),Z1983,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1029,Z2029,(R u121 Z2943 121)⟩,⟨⟨Z186,Z4132,Z186,Z186⟩,(R u121 Z1268 121),Z2329,Z3259⟩,⟨Z496,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2420,Z3563⟩,⟨Z712,Z1850,Z2676,Z3782⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3954,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),(R u57 Z2074 57),Z3096⟩,⟨(R (R Z352 u69 69) u79 79),Z1328,Z2349,Z3320⟩,⟨(R u15 Z517 15),Z1753,Z2476,Z3635⟩,⟨Z883,(R u37 Z1906 37),(R u56 Z2768 56),Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),Z2148,(R u121 Z3144 121)⟩,⟨(R u65 Z440 65),(R Z1470 u30 30),Z2370,Z3412⟩,⟨(R (R Z589 u28 28) u44 44),Z1783,Z2560,Z3668⟩,⟨Z925,(R u101 Z1940 101),(R Z2832 u53 53),Z3873⟩⟩,⟨⟨⟨Z163,Z4107,Z163,Z163⟩,(R u32 Z1193 32),(R Z2217 u108 108),(R Z3206 u122 122)⟩,⟨Z472,(R Z1550 u96 96),(R u15 Z2389 15),Z3500⟩,⟨(R Z643 u5 5),(R Z1813 u97 97),(R (R Z2615 u52 52) u59 59),Z3743⟩,⟨Z981,(R u101 Z1995 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3933,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1038,Z2044,(R u121 Z3027 121)⟩,⟨⟨Z258,Z4139,Z258,Z258⟩,Z1288,Z2335,Z3263⟩,⟨Z500,Z1726,(R Z2434 u79 79),Z3569⟩,⟨Z723,(R Z1866 u108 108),Z2683,Z3787⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4018 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1106 85),(R u121 Z2096 121),(R (R Z3102 u108 108) u122 122)⟩,⟨Z400,(R Z1338 u122 122),Z2354,Z3325⟩,⟨(R u15 Z530 15),Z1757,(R Z2483 u108 108),Z3649⟩,⟨Z898,(R u37 Z1910 37),Z2796,Z3833⟩⟩,⟨⟨⟨Z139,(R (R Z4054 u27 27) u91 91),Z139,Z139⟩,(R u85 Z1159 85),(R (R Z2164 u108 108) u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u65 Z447 65),(R u85 Z1493 85),Z2374,Z3434⟩,⟨Z597,(R Z1788 u33 33),(R (R Z2567 u52 52) u58 58),Z3708⟩,⟨(R Z930 u81 81),(R u37 Z1959 37),(R (R Z2853 u117 117) u120 120),Z3877⟩⟩,⟨⟨⟨Z174,Z4114,Z174,Z174⟩,(R u32 Z1199 32),(R Z2221 u108 108),Z3211⟩,⟨Z476,(R u32 Z1557 32),Z2394,Z3508⟩,⟨(R (R Z668 u69 69) u79 79),Z1819,Z2623,Z3758⟩,⟨Z989,(R u101 Z2000 101),(R u57 Z2926 57),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3943,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1050 21),Z2052,(R u121 Z3039 121)⟩,⟨⟨Z287,Z4146,Z287,Z287⟩,(R (R Z1312 u28 28) u58 58),Z2341,Z3302⟩,⟨Z504,Z1732,(R (R Z2457 u16 16) u44 44),Z3614⟩,⟨(R (R u15 Z748 15) u16 16),(R Z1870 u108 108),Z2693,Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4026,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),(R u121 Z2109 121),(R u57 Z3111 57)⟩,⟨Z404,Z1435,Z2359,Z3333⟩,⟨(R (R Z561 u79 79) u91 91),(R Z1763 u97 97),(R Z2487 u108 108),Z3654⟩,⟨Z902,(R u101 Z1932 101),(R (R Z2802 u117 117) u120 120),Z3859⟩⟩,⟨⟨⟨Z151,(R (R Z4058 u27 27) u91 91),Z151,Z151⟩,(R u85 Z1169 85),(R (R Z2169 u108 108) u122 122),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z460,Z1536,Z2379,Z3449⟩,⟨(R Z613 u108 108),Z1798,Z2586,Z3715⟩,⟨Z936,(R u37 Z1970 37),(R u56 Z2862 56),Z3881⟩⟩,⟨⟨⟨Z178,Z4121,Z178,Z178⟩,Z1214,(R u37 Z2285 37),(R (R Z3236 u59 59) u64 64)⟩,⟨Z480,(R (R (R Z1600 u79 79) u91 91) u96 96),(R u15 Z2400 15),Z3514⟩,⟨(R (R Z694 u16 16) u30 30),(R Z1840 u44 44),Z2639,Z3762⟩,⟨(R (R Z1013 u28 28) u52 52),(R u56 Z2017 56),(R u121 Z2935 121),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3923,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1020,(R u56 Z2025 56),(R u121 Z2940 121)⟩,⟨⟨Z183,Z4126,Z183,Z183⟩,(R u57 Z1242 57),(R u101 Z2316 101),Z3246⟩,⟨Z491,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2413,Z3524⟩,⟨Z709,Z1845,Z2645,Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3951,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2064,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u15 Z309 15),Z4165,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1317,Z2346,Z3317⟩,⟨Z512,Z1750,Z2464,Z3619⟩,⟨(R (R Z824 u79 79) u96 96),(R u101 Z1895 101),(R u56 Z2765 56),Z3826⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4034 u27 27) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),(R (R Z2141 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨(R u1 Z421 1),(R (R Z1443 u91 91) u96 96),Z2367,Z3351⟩,⟨(R (R Z586 u16 16) u28 28),Z1774,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3663⟩,⟨Z922,(R u101 Z1937 101),(R u56 Z2813 56),Z3864⟩⟩,⟨⟨⟨Z160,Z4104,Z160,Z160⟩,(R u56 Z1189 56),(R (R Z2194 u44 44) u59 59),Z3200⟩,⟨Z469,(R Z1547 u96 96),(R u15 Z2386 15),Z3488⟩,⟨(R u15 Z619 15),Z1809,(R Z2593 u122 122),Z3722⟩,⟨Z968,(R u101 Z1985 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3930,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1031,(R u56 Z2030 56),(R u121 Z2944 121)⟩,⟨⟨Z187,Z4133,Z187,Z187⟩,(R u121 Z1271 121),Z2330,Z3260⟩,⟨Z497,Z1712,Z2425,Z3564⟩,⟨Z713,Z1851,Z2677,Z3783⟩⟩,⟨⟨⟨Z87,Z3958,Z87,Z87⟩,(R u21 Z1083 21),(R u57 Z2076 57),(R (R Z3099 u108 108) u122 122)⟩,⟨Z372,Z1331,Z2351,Z3321⟩,⟨(R u15 Z519 15),Z1754,Z2477,Z3641⟩,⟨Z894,(R u37 Z1907 37),Z2770,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),Z2150,(R Z3155 u117 117)⟩,⟨(R u65 Z441 65),(R u85 Z1475 85),Z2371,Z3417⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1784,(R (R Z2562 u52 52) u58 58),Z3670⟩,⟨Z927,(R u101 Z1941 101),Z2849,Z3874⟩⟩,⟨⟨⟨Z164,Z4111,Z164,Z164⟩,(R u56 Z1195 56),(R Z2218 u108 108),(R Z3207 u122 122)⟩,⟨Z473,(R Z1552 u96 96),Z2390,Z3501⟩,⟨Z650,(R Z1814 u97 97),(R (R Z2616 u52 52) u59 59),Z3746⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1996 101),(R u57 Z2923 57),(R (R Z3902 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3937,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1039,Z2046,(R u121 Z3028 121)⟩,⟨⟨Z261,Z4140,Z261,Z261⟩,Z1296,Z2336,Z3291⟩,⟨Z501,Z1727,Z2435,Z3570⟩,⟨(R u15 Z740 15),Z1867,Z2687,Z3789⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4022,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1107 85),(R u121 Z2100 121),(R (R Z3104 u108 108) u122 122)⟩,⟨Z401,(R Z1339 u122 122),Z2355,Z3327⟩,⟨Z542,Z1758,(R Z2484 u108 108),Z3651⟩,⟨Z899,(R u37 Z1911 37),Z2797,Z3835⟩⟩,⟨⟨⟨Z141,(R (R Z4055 u27 27) u91 91),Z141,Z141⟩,(R u85 Z1166 85),(R (R Z2166 u108 108) u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨(R u65 Z449 65),Z1496,Z2375,Z3436⟩,⟨Z602,(R Z1791 u33 33),Z2579,Z3710⟩,⟨(R Z931 u81 81),(R u37 Z1960 37),(R (R Z2854 u117 117) u120 120),Z3878⟩⟩,⟨⟨⟨Z175,Z4115,Z175,Z175⟩,(R u56 (R u32 Z1200 32) 56),Z2222,(R (R Z3232 u59 59) u64 64)⟩,⟨Z477,(R u32 (R u15 Z1561 15) 32),(R u15 Z2395 15),Z3509⟩,⟨(R (R Z670 u69 69) u79 79),Z1825,Z2626,Z3759⟩,⟨Z992,Z2009,(R u57 Z2927 57),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3944,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2055,Z3052⟩,⟨⟨Z288,Z4147,Z288,Z288⟩,(R (R Z1313 u30 30) u58 58),Z2342,(R (R Z3312 u96 96) u120 120)⟩,⟨Z505,(R Z1734 u33 33),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3615⟩,⟨Z814,(R u37 Z1875 37),(R Z2695 u120 120),Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),Z2117,(R u57 Z3112 57)⟩,⟨Z405,Z1436,Z2361,Z3335⟩,⟨(R (R Z563 u79 79) u91 91),Z1765,Z2488,Z3656⟩,⟨Z903,(R u101 Z1933 101),(R (R Z2803 u117 117) u120 120),Z3860⟩⟩,⟨⟨⟨Z155,(R (R Z4062 u27 27) u91 91),Z155,Z155⟩,(R u85 Z1170 85),Z2170,Z3186⟩,⟨Z462,Z1543,Z2380,Z3452⟩,⟨(R Z614 u108 108),Z1799,(R Z2588 u122 122),Z3716⟩,⟨Z943,(R u37 Z1971 37),(R u56 Z2863 56),Z3882⟩⟩,⟨⟨⟨Z179,Z4122,Z179,Z179⟩,Z1220,(R u101 Z2304 101),Z3239⟩,⟨Z484,(R (R (R Z1602 u79 79) u91 91) u96 96),(R u15 Z2401 15),Z3515⟩,⟨(R (R Z697 u16 16) u30 30),(R Z1841 u52 52),Z2641,Z3763⟩,⟨(R (R Z1014 u28 28) u52 52),(R u56 Z2019 56),(R u121 Z2936 121),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3924 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1023,Z2026,(R u121 Z2941 121)⟩,⟨⟨Z184,Z4130,Z184,Z184⟩,(R u57 Z1245 57),(R u101 Z2317 101),Z3247⟩,⟨Z492,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2414,Z3525⟩,⟨Z710,Z1847,Z2646,Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3952,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R u57 Z2067 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z332,Z4166,Z332,Z332⟩,Z1325,Z2347,Z3318⟩,⟨(R u15 Z513 15),Z1751,Z2469,Z3620⟩,⟨(R (R Z826 u79 79) u96 96),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u56 Z2766 56),Z3827⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4038,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1140 21),(R Z2142 u58 58),(R u121 Z3138 121)⟩,⟨(R u65 Z434 65),(R (R Z1445 u91 91) u96 96),Z2368,Z3352⟩,⟨(R (R Z587 u16 16) u44 44),Z1775,Z2541,Z3665⟩,⟨Z923,(R u101 Z1938 101),(R u56 Z2814 56),Z3866⟩⟩,⟨⟨⟨Z161,Z4105,Z161,Z161⟩,(R u32 Z1190 32),(R (R Z2195 u44 44) u59 59),Z3204⟩,⟨Z470,(R Z1548 u96 96),Z2387,Z3491⟩,⟨(R u15 Z621 15),Z1810,Z2594,Z3724⟩,⟨Z969,(R u101 Z1986 101),(R (R u56 Z2883 56) u64 64),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3931,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1036,(R u56 Z2031 56),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z191,Z4134,Z191,Z191⟩,(R u121 Z1280 121),Z2332,Z3261⟩,⟨Z498,Z1723,(R Z2430 u79 79),Z3566⟩,⟨Z719,Z1860,Z2681,Z3784⟩⟩,⟨⟨⟨Z88,Z3959,Z88,Z88⟩,(R u85 Z1103 85),(R u57 Z2080 57),(R Z3100 u122 122)⟩,⟨(R Z378 u16 16),(R Z1336 u122 122),Z2352,Z3322⟩,⟨Z521,Z1755,Z2481,Z3644⟩,⟨Z896,(R u37 Z1908 37),Z2771,Z3831⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),Z2152,Z3158⟩,⟨(R u65 Z443 65),(R u85 Z1481 85),Z2372,Z3432⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1785,(R (R Z2563 u52 52) u58 58),Z3680⟩,⟨Z928,Z1957,Z2850,Z3875⟩⟩,⟨⟨⟨Z165,Z4112,Z165,Z165⟩,(R u32 Z1196 32),(R Z2219 u108 108),(R Z3209 u122 122)⟩,⟨Z474,Z1553,(R u15 Z2391 15),Z3505⟩,⟨Z651,(R Z1817 u97 97),(R (R Z2618 u52 52) u59 59),Z3749⟩,⟨(R (R Z984 u81 81) u91 91),(R u101 Z1998 101),(R u57 Z2924 57),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3938,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1040,Z2048,(R u121 Z3036 121)⟩,⟨⟨Z262,Z4141,Z262,Z262⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2339,Z3293⟩,⟨Z502,Z1728,Z2437,Z3591⟩,⟨(R u15 Z743 15),(R Z1868 u108 108),Z2688,Z3791⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4024,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1108 85),(R u121 Z2102 121),Z3105⟩,⟨Z402,(R Z1340 u122 122),Z2356,Z3328⟩,⟨Z547,(R Z1760 u97 97),Z2485,Z3652⟩,⟨Z900,(R u37 Z1912 37),Z2798,Z3854⟩⟩,⟨⟨⟨Z149,(R (R Z4056 u27 27) u91 91),Z149,Z149⟩,(R u85 Z1167 85),(R (R Z2167 u108 108) u122 122),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z455,Z1532,Z2376,Z3437⟩,⟨Z603,Z1796,Z2580,Z3712⟩,⟨(R Z932 u81 81),(R u37 Z1961 37),(R (R Z2855 u117 117) u120 120),Z3879⟩⟩,⟨⟨⟨Z176,Z4116,Z176,Z176⟩,(R u56 Z1201 56),Z2276,(R (R Z3233 u59 59) u64 64)⟩,⟨Z478,(R u32 Z1562 32),(R u15 Z2398 15),Z3510⟩,⟨Z671,Z1831,Z2630,Z3760⟩,⟨(R Z1010 u28 28),Z2011,(R u57 Z2928 57),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z3945 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1060 85),(R Z2058 u120 120),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z291,Z4151,Z291,Z291⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2343,(R (R Z3314 u96 96) u120 120)⟩,⟨Z506,(R Z1735 u33 33),(R (R Z2459 u16 16) u64 64),Z3616⟩,⟨Z816,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2696 u120 120),Z3820⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4031,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,Z2135,(R u57 Z3117 57)⟩,⟨Z406,Z1440,Z2362,Z3337⟩,⟨(R (R Z564 u79 79) u91 91),Z1770,(R u57 Z2490 57),Z3658⟩,⟨(R Z904 u17 17),(R u101 Z1934 101),Z2806,Z3861⟩⟩,⟨⟨⟨Z156,(R (R Z4063 u27 27) u91 91),Z156,Z156⟩,(R u85 Z1171 85),Z2188,Z3187⟩,⟨Z463,Z1544,Z2382,Z3456⟩,⟨(R Z615 u108 108),Z1800,(R Z2589 u122 122),Z3718⟩,⟨Z946,(R u37 Z1972 37),(R u56 Z2869 56),Z3883⟩⟩,⟨⟨⟨Z180,Z4123,Z180,Z180⟩,(R (R Z1230 u96 96) u120 120),(R u101 Z2307 101),Z3240⟩,⟨Z486,(R (R (R Z1604 u79 79) u91 91) u96 96),(R u15 Z2402 15),Z3517⟩,⟨Z698,(R (R Z1842 u44 44) u52 52),Z2642,Z3764⟩,⟨(R (R Z1015 u28 28) u52 52),(R u56 Z2021 56),(R u121 Z2937 121),Z3917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
