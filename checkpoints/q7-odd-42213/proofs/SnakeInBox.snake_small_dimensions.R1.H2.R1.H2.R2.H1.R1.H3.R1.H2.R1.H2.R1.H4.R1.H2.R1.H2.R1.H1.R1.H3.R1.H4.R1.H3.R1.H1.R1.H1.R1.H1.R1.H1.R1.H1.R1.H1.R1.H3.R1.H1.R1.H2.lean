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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126453501706256) (lf 57349) (lf 57349)) (lf 128104447385737) (lf 114912724066449) (lf 16712130791)) (node (node (lf 92918464454789) (lf 117661971955796) (lf 92918464454789) (lf 92918464454789)) (lf 3959840787) (lf 68725718605909) (lf 141304157634784)) (node (lf 86321931657363) (lf 55531042054213) (lf 1585320401457348688) (lf 3522869)) (node (lf 121506840682645) (lf 647245) (lf 136904835899561) (lf 3162467))) (node (node (node (lf 11074084997) (lf 139648178307096) (lf 11074084997) (lf 11074084997)) (lf 401453) (lf 1744981) (lf 140754200363192)) (node (node (lf 3154255887) (lf 138553498501216) (lf 3154255887) (lf 3154255887)) (lf 828761849185206420) (lf 105181121531399715324264476) (lf 3383707)) (node (lf 6641530511650192507012) (lf 1026937276964864197) (lf 9445746397716005126304) (lf 3260741)) (node (lf 88521156264080) (lf 14832771277) (lf 139104127590573) (lf 3260781))) (node (node (node (lf 9597689991) (lf 117659019165736) (lf 9597689991) (lf 9597689991)) (lf 3154436111) (lf 1761367) (lf 8389615709)) (node (lf 1543675923) (lf 12819325083) (lf 139103053652125) (lf 3473689)) (node (lf 13745439023113) (lf 127007486189767) (lf 130307497681093) (lf 3244363)) (node (lf 125905692598437) (lf 5302181903) (lf 140203773255855) (lf 3375481))) (node (node (node (lf 40133852209157) (lf 1736788) (lf 40133852209157) (lf 40133852209157)) (lf 3288719377) (lf 6241869907) (lf 1720444884831944766)) (node (lf 29138736029715) (lf 11658900732827557789724) (lf 8523604059) (lf 3375401)) (node (lf 828750302635278472) (lf 44535120437257) (lf 128108608413863) (lf 3490135)) (node (lf 127004935774343) (lf 5436465225) (lf 811091) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 85772107743256) (lf 1106053) (lf 1106053)) (lf 8560118009301034123400) (lf 1008921229322190992) (lf 16577781975)) (node (node (lf 110512261111941) (lf 136353669906516) (lf 110512261111941) (lf 110512261111941)) (lf 12550824083) (lf 68725987057749) (lf 3219847)) (node (lf 117108525670547) (lf 55531042021381) (lf 193520556818512) (lf 3277117)) (node (lf 990878240020267148) (lf 1695949) (lf 1117020816129196200) (lf 3391845))) (node (node (node (lf 11074183301) (lf 109961632350236) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 1531270608053633044) (lf 8389615675)) (node (node (lf 113811198713999) (lf 138553766936676) (lf 113811198713999) (lf 113811198713999)) (lf 136901614280873) (lf 139103053766869) (lf 3326217)) (node (lf 1677910023) (lf 1630279) (lf 6913040483) (lf 3211591)) (node (lf 29140078370853) (lf 15906480325) (lf 138554371571884) (lf 3309935))) (node (node (node (lf 10134610055) (lf 136350717116456) (lf 10134610055) (lf 10134610055)) (lf 11879702671) (lf 1540278906820018198) (lf 141304224768221)) (node (lf 5570224147) (lf 483357) (lf 1826911) (lf 3326235)) (node (lf 1261021641035644936) (lf 127007083520135) (lf 1062977070778040516) (lf 3359055)) (node (lf 125906229502117) (lf 14027448519) (lf 139654017433774) (lf 3473785))) (node (node (node (lf 40134926016521) (lf 1884262) (lf 40134926016521) (lf 40134926016521)) (lf 3288703017) (lf 8255168603) (lf 9445881521099734106302)) (node (lf 15944596496389) (lf 516143) (lf 8523604047) (lf 3506473)) (node (lf 6107144219) (lf 1477224663142154248) (lf 9076870068535266394278) (lf 3178845)) (node (lf 1384489) (lf 5436448841) (lf 2056439) (lf 3441023)))) (node (node (node (node (lf 1089541) (lf 109961363914776) (lf 1089541) (lf 1089541)) (lf 483375) (lf 5704933395) (lf 3080313)) (node (node (lf 110512261243017) (lf 125358687682646) (lf 110512261243017) (lf 110512261243017)) (lf 3557187605) (lf 68725987057693) (lf 3293443)) (node (lf 117108525703317) (lf 125907840344261) (lf 141302345490641) (lf 3408193)) (node (lf 1288063580033433614) (lf 1679437) (lf 7315693645) (lf 3539301))) (node (node (node (lf 1105927) (lf 125354795368476) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 121510330785941) (lf 17114833147)) (node (node (lf 114910844690577) (lf 139653412798566) (lf 114910844690577) (lf 114910844690577)) (lf 136351858458792) (lf 139103322218709) (lf 3490067)) (node (lf 5838659591) (lf 47833655336967) (lf 1876069) (lf 3375433)) (node (lf 55528088969221) (lf 15906480269) (lf 7449927727) (lf 3441009))) (node (node (node (lf 13355901063) (lf 109963242962996) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 1108007568553951430) (lf 140754468946140)) (node (lf 12013707411) (lf 434221) (lf 53332690001999) (lf 3227941)) (node (lf 101715094462613) (lf 127008023044231) (lf 1062977070777794724) (lf 3424597)) (node (lf 1368103) (lf 16040714439) (lf 202317522370640) (lf 3219847))) (node (node (node (lf 79791760605864921497911300) (lf 116561655005256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288670225) (lf 14832853147) (lf 9408965512754617893054)) (node (lf 46730922074117) (lf 12819316910) (lf 140202833862871) (lf 3244331)) (node (lf 102265051635858) (lf 128107132035271) (lf 9076870067985174806694) (lf 3318163)) (node (lf 1333091880732508168) (lf 53331750363153) (lf 2056419) (lf 85771570872336)))) (node (node (node (node (lf 2483200005) (lf 125354526933016) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 14698586323) (lf 140754200477928)) (node (node (lf 112710479126669) (lf 139652339056726) (lf 112710479126669) (lf 112710479126669)) (lf 101716973740197) (lf 68725718491165) (lf 3449251)) (node (lf 99516339626117) (lf 125908377247941) (lf 141302345375905) (lf 3522881)) (node (lf 88521223381137) (lf 6241755205) (lf 68726792429645) (lf 3457383))) (node (node (node (lf 4764803079) (lf 139648446742556) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 120960574963860) (lf 17114816699)) (node (lf 7674638256168252850316) (lf 516155) (lf 139103322218653) (lf 3293461)) (node (lf 117657945956498) (lf 12027664488512367419398) (lf 1603340847750594628) (lf 3490121)) (node (lf 10773132750418941878276) (lf 6376005711) (lf 69826438291503) (lf 3539313))) (node (node (node (lf 22541666164743) (lf 126455917625396) (lf 22541666164743) (lf 22541666164743)) (lf 1450033) (lf 1108007568553853078) (lf 69827243663423)) (node (lf 12013756563) (lf 1024045) (lf 6510338127) (lf 3211559)) (node (lf 6789122479188201341064) (lf 1646665) (lf 1612349146651181126) (lf 3359063)) (node (lf 1324083581899038726) (lf 16040714383) (lf 202317387923504) (lf 3391869))) (node (node (node (lf 92919001325703) (lf 126457259802696) (lf 92919001325703) (lf 92919001325703)) (lf 97318457409704) (lf 1810525) (lf 141304224751841)) (node (lf 46732801122309) (lf 21475344432) (lf 1144037465621479630) (lf 3309875)) (node (lf 1946378261) (lf 8560226109437932765320) (lf 136904835915977) (lf 3473761)) (node (lf 101716705222823) (lf 123709085573321) (lf 1859763) (lf 116557896908816))))) (node (node (node (node (node (lf 155653) (lf 136349106503696) (lf 155653) (lf 155653)) (lf 8560118009301034123428) (lf 123709085556881) (lf 16712130775)) (node (node (lf 110510650499205) (lf 123159530176596) (lf 110510650499205) (lf 110510650499205)) (lf 1378133375302656018) (lf 51133398294557) (lf 3162371)) (node (lf 99516071190675) (lf 46734143692805) (lf 1585320401457348688) (lf 3178813)) (node (lf 121506840682637) (lf 745549) (lf 128108474212521) (lf 3309923))) (node (node (node (lf 13221568645) (lf 92369446043676) (lf 13221568645) (lf 13221568645)) (lf 368677) (lf 51132995510293) (lf 2056315)) (node (node (lf 5301739535) (lf 139653010145376) (lf 5301739535) (lf 5301739535)) (lf 99517749035156) (lf 123709890978005) (lf 3178761)) (node (lf 1237015) (lf 954875284611965060) (lf 1153045214564843680) (lf 3293509)) (node (lf 123156108116120) (lf 15906513101) (lf 130307497500845) (lf 3309933))) (node (node (node (lf 10134560903) (lf 123156577386536) (lf 10134560903) (lf 10134560903)) (lf 7449468967) (lf 52232641372183) (lf 8389501021)) (node (lf 3422724115) (lf 12550824091) (lf 9298167940976811344076) (lf 3490073)) (node (lf 1261021641035644936) (lf 113812943986823) (lf 130307766132933) (lf 3260747)) (node (lf 99517145063557) (lf 7449862223) (lf 139654017630414) (lf 3408249))) (node (node (node (lf 40134925950981) (lf 1753174) (lf 40134925950981) (lf 40134925950981)) (lf 401455) (lf 8255152219) (lf 1720444884026638398)) (node (lf 46730922074131) (lf 1564735) (lf 69825364418639) (lf 3408169)) (node (lf 828750302635262088) (lf 1477224663142154308) (lf 127008828350631) (lf 3539287)) (node (lf 95668787273862) (lf 6510223439) (lf 811059) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 92369177608216) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 1728595) (lf 2039929)) (node (node (lf 92919001391241) (lf 138552693194836) (lf 92919001391241) (lf 92919001391241)) (lf 102266662445202) (lf 53332555767837) (lf 3227907)) (node (lf 117110136283283) (lf 11953868503918762827780) (lf 193520556802128) (lf 3326269)) (node (lf 990879889489035404) (lf 1794253) (lf 1117020815994978472) (lf 3424613))) (node (node (node (lf 13221666949) (lf 116558702215196) (lf 13221666949) (lf 13221666949)) (lf 15906250925) (lf 12544200348022960848916) (lf 8523833435)) (node (node (lf 113261375774854) (lf 139653278580836) (lf 113261375774854) (lf 113261375774854)) (lf 136901614280857) (lf 121510733455517) (lf 3244303)) (node (lf 5838675991) (lf 47834058006599) (lf 194620404039779) (lf 3227975)) (node (lf 55528357437477) (lf 13758931085) (lf 1957999) (lf 3342703))) (node (node (node (lf 11208351879) (lf 138549740404776) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 1540282755446259734) (lf 141304224653533)) (node (lf 82814444134824463330082835) (lf 1024059) (lf 53332690034775) (lf 3359007)) (node (lf 153933305790472) (lf 127008023109831) (lf 1062977070778040484) (lf 3293521)) (node (lf 125906229436549) (lf 14966989007) (lf 7449976913) (lf 3506553))) (node (node (node (lf 40134926082057) (lf 2031736) (lf 40134926082057) (lf 40134926082057)) (lf 401453) (lf 104576584825608357357961242) (lf 9445881521099733975230)) (node (lf 29139004497941) (lf 8523341871) (lf 123710025195735) (lf 3522857)) (node (lf 50029725442067) (lf 1477224663142137864) (lf 8781695141208057757862) (lf 3195229)) (node (lf 10920688686960707141640) (lf 6510223437) (lf 2023651) (lf 3473791)))) (node (node (node (node (lf 1409359877) (lf 116558433779736) (lf 1409359877) (lf 1409359877)) (lf 163831125229612) (lf 6107619411) (lf 3080313)) (node (node (lf 7379454317793297612932) (lf 126458199326806) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 29140480991253) (lf 68725718556749) (lf 3326211)) (node (lf 99516071190661) (lf 125908377215173) (lf 141302345490593) (lf 3440961)) (node (lf 1288081174635429910) (lf 5436448837) (lf 7315693613) (lf 3359079))) (node (node (node (lf 1006706695) (lf 126454307012636) (lf 1006706695) (lf 1006706695)) (lf 1062946280693858444) (lf 117112149942421) (lf 16980599003)) (node (node (lf 6493974569610265067656) (lf 138555109113976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 136351858458776) (lf 123709890928797) (lf 3178773)) (node (lf 118207768879251) (lf 56629748359175) (lf 59930162520133) (lf 3408201)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 8523735119) (lf 3457393))) (node (node (node (lf 13356032135) (lf 116560312827956) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 999917328870719638) (lf 139105000063196)) (node (lf 14161191059) (lf 434205) (lf 69825498701911) (lf 3260709)) (node (lf 101715631349911) (lf 963883583378350214) (lf 1892455) (lf 3473749)) (node (lf 25841275035655) (lf 13893165199) (lf 202317522370608) (lf 3309947))) (node (node (node (lf 84122371432583) (lf 117661166649416) (lf 84122371432583) (lf 84122371432583)) (lf 401425) (lf 16846151899) (lf 141304359002361)) (node (lf 46732801155093) (lf 17047216314) (lf 140202833862863) (lf 3260715)) (node (lf 119859250954395) (lf 128106595131529) (lf 136904835916005) (lf 3375457)) (node (lf 1333091880732491784) (lf 5436416017) (lf 2056403) (lf 92368640737296)))) (node (node (node (node (lf 4630683653) (lf 126454038577176) (lf 4630683653) (lf 4630683653)) (lf 12483674284) (lf 14295916691) (lf 1153058410315186360)) (node (node (lf 112710479093893) (lf 125359358771296) (lf 112710479093893) (lf 112710479093893)) (lf 101716973625493) (lf 105181121531399715726983196) (lf 3482023)) (node (lf 117108525670533) (lf 117111747289221) (lf 1153045214564942032) (lf 3547567)) (node (lf 123705863938201) (lf 7315497029) (lf 68726792429613) (lf 3506535))) (node (node (node (lf 2617434119) (lf 98967321215016) (lf 2617434119) (lf 2617434119)) (lf 3288719375) (lf 117112082825364) (lf 1144052860663316666)) (node (lf 7674638256168252850312) (lf 483379) (lf 139103053717709) (lf 3375385)) (node (lf 117657945956486) (lf 12027736546106405347334) (lf 1603340847750594596) (lf 3539273)) (node (lf 10773348923201055662084) (lf 7449747535) (lf 13503584176538181550126) (lf 3359091))) (node (node (node (lf 40133852209159) (lf 136351522422836) (lf 40133852209159) (lf 40133852209159)) (lf 3288719401) (lf 9076798001593970114710) (lf 69826438225983)) (node (lf 7748434236364146507923) (lf 1024029) (lf 8523620447) (lf 3227943)) (node (lf 720660063086346376) (lf 44535120453701) (lf 1612349146651181094) (lf 3408215)) (node (lf 1324114368627269638) (lf 8781650092566125265038) (lf 1007715) (lf 3416479))) (node (node (node (lf 110511187370119) (lf 136352864600136) (lf 110511187370119) (lf 110511187370119)) (lf 1466419) (lf 53332555817045) (lf 141304291885304)) (node (lf 83417800140907063963435012) (lf 1613893) (lf 1144036915530088654) (lf 3391797)) (node (lf 51129237069845) (lf 1044945627757707400) (lf 136904835915945) (lf 3490145)) (node (lf 101716168335497) (lf 114912858284177) (lf 1728691) (lf 117657408552976))))) (node (node (node (node (node (lf 155655) (lf 138548129792016) (lf 155655) (lf 155655)) (lf 8560081976655523119240) (lf 123709085524113) (lf 17114783975)) (node (node (lf 92919001325701) (lf 125358553464916) (lf 92919001325701) (lf 92919001325701)) (lf 12550840499) (lf 68725718605853) (lf 3187075)) (node (lf 117108257235091) (lf 55530236715013) (lf 193520556818524) (lf 3195197)) (node (lf 720662262378037388) (lf 745551) (lf 136904835670185) (lf 3342691))) (node (node (node (lf 11074117765) (lf 98966515908636) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 1531274456545771588) (lf 8523849851)) (node (node (lf 9961593105863934074886) (lf 126459138850916) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 101167217803412) (lf 139103322218715) (lf 3211529)) (node (lf 1677910035) (lf 1026932878649892996) (lf 1153045214430625952) (lf 3342661)) (node (lf 123156108116112) (lf 14027432077) (lf 139104127393965) (lf 3211631))) (node (node (node (lf 11208302727) (lf 125355600674856) (lf 11208302727) (lf 11208302727)) (lf 7449600047) (lf 1540282755446358086) (lf 1711436586065690716)) (node (lf 1812127763) (lf 1126004372998078618) (lf 9298167940976811278492) (lf 3522841)) (node (lf 1261021641035644936) (lf 127008023060679) (lf 128108474179749) (lf 3293515)) (node (lf 125906229469349) (lf 7449731087) (lf 139654017630382) (lf 3424633))) (node (node (node (lf 22541666230281) (lf 1835104) (lf 22541666230281) (lf 22541666230281)) (lf 3288703017) (lf 6241869851) (lf 141304358887647)) (node (lf 46731190509587) (lf 516155) (lf 6376054863) (lf 3424553)) (node (lf 1946378259) (lf 12101424440460528091144) (lf 131407143297191) (lf 3359067)) (node (lf 126455515512999) (lf 5436465169) (lf 679987) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 98966247473176) (lf 1204359) (lf 1204359)) (lf 385069) (lf 5839167571) (lf 3080313)) (node (node (lf 110511187435657) (lf 139652204838996) (lf 110511187435657) (lf 110511187435657)) (lf 1482805) (lf 68725987057741) (lf 3252619)) (node (lf 86321931657349) (lf 11953940561512800755716) (lf 141302345490653) (lf 3350935)) (node (lf 4228079639) (lf 1794255) (lf 1941613) (lf 3457381))) (node (node (node (lf 13221798021) (lf 117658213859356) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 1531274456545656852) (lf 8523833403)) (node (node (lf 10035389090457605750796) (lf 136354877866086) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 136901614182553) (lf 139103053766813) (lf 3293455)) (node (lf 47830433718279) (lf 56630151028807) (lf 15504023779) (lf 3293511)) (node (lf 29139809902597) (lf 15906611405) (lf 8523735143) (lf 3375473))) (node (node (node (lf 13355835527) (lf 139649252048936) (lf 13355835527) (lf 13355835527)) (lf 12819226791) (lf 122609976533143) (lf 1153060609606910172)) (node (lf 10134659219) (lf 8389091381) (lf 69825498701915) (lf 3522847)) (node (lf 153933305774088) (lf 118211393151111) (lf 1044961022799544484) (lf 3375445)) (node (lf 810742502202318980) (lf 16040730831) (lf 7449976881) (lf 3539321))) (node (node (node (lf 79790579942186610048679940) (lf 2064508) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288670225) (lf 14967087323) (lf 9445881521099197104318)) (node (lf 46731190542357) (lf 1040447) (lf 140202833862875) (lf 3162411)) (node (lf 10404369013426366930962) (lf 128106595147973) (lf 9076843046387410583718) (lf 3277149)) (node (lf 1333091880732508196) (lf 53331750395921) (lf 2023635) (lf 3506559)))) (node (node (node (node (lf 2483101701) (lf 117657945423896) (lf 2483101701) (lf 2483101701)) (lf 1433773) (lf 5839151123) (lf 3080313)) (node (node (lf 86321394720901) (lf 136353804124246) (lf 86321394720901) (lf 86321394720901)) (lf 3557072917) (lf 51132995575837) (lf 3350935)) (node (lf 117108257235077) (lf 117111478853765) (lf 123709890896033) (lf 3473729)) (node (lf 1288081174635429902) (lf 6241787981) (lf 8389501005) (lf 3408231))) (node (node (node (lf 1543577607) (lf 136349911810076) (lf 1543577607) (lf 1543577607)) (lf 1433647) (lf 121510330671253) (lf 16980598971)) (node (node (lf 7674566190327676371080) (lf 139654620758136) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 136351858360472) (lf 139103322218701) (lf 3227925)) (node (lf 118207768879239) (lf 56630687948871) (lf 55531981545509) (lf 3424585)) (node (lf 55528357404677) (lf 1695823) (lf 8523735087) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 123157382692916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583343) (lf 1108007568553951382) (lf 140754468831452)) (node (lf 10403111059) (lf 1024053) (lf 6510338135) (lf 3309861)) (node (lf 101715094462601) (lf 1035941177416278150) (lf 56631493189671) (lf 3490133)) (node (lf 56628003282983) (lf 16040845519) (lf 1657385143260282928) (lf 3342715))) (node (node (node (lf 92918464454791) (lf 123158724870216) (lf 92918464454791) (lf 92918464454791)) (lf 97318524493969) (lf 14967070875) (lf 141304359002337)) (node (lf 46731190509573) (lf 17047216302) (lf 140202699612375) (lf 3309867)) (node (lf 119859250946194) (lf 1044949476249747652) (lf 128108608659657) (lf 3408225)) (node (lf 101716168335525) (lf 6510223377) (lf 2056371) (lf 1179664)))) (node (node (node (node (lf 4630814725) (lf 136349643374616) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 14698602707) (lf 140754200477880)) (node (node (lf 918828891648401540) (lf 126458870415456) (lf 918828891648401540) (lf 918828891648401540)) (lf 101167217918116) (lf 105181121531399715726917660) (lf 3514795)) (node (lf 117110136348821) (lf 125907840311429) (lf 1013431976714698912) (lf 3178821)) (node (lf 123705863938193) (lf 7315628109) (lf 13429788191944442740780) (lf 3539303))) (node (node (node (lf 4764917767) (lf 1376296) (lf 4764917767) (lf 4764917767)) (lf 7449485359) (lf 990909030104334484) (lf 2072701)) (node (lf 7674638256168252833928) (lf 483355) (lf 121510330736797) (lf 3408153)) (node (lf 117657878806662) (lf 12027736550504854511622) (lf 1603336999258325028) (lf 3162443)) (node (lf 10773348927599370608644) (lf 6375989319) (lf 140203773452495) (lf 3391859))) (node (node (node (lf 40134925950983) (lf 139650057355316) (lf 40134925950983) (lf 40134925950983)) (lf 26941189333009) (lf 1794139) (lf 1720444884832075870)) (node (lf 1220629) (lf 8389042205) (lf 69825364451415) (lf 3309863)) (node (lf 828750302635278484) (lf 40136939708425) (lf 1612345298024710182) (lf 3424599)) (node (lf 96218610196615) (lf 1712209) (lf 1007699) (lf 3441021))) (node (node (node (lf 110512261111943) (lf 138551887888456) (lf 110512261111943) (lf 110512261111943)) (lf 3959857203) (lf 68725987057755) (lf 141304291885280)) (node (lf 83418980732527781374738436) (lf 46734412161093) (lf 1843297) (lf 3473717)) (node (lf 51129237020685) (lf 1044949476249747592) (lf 128108608430249) (lf 3514795)) (node (lf 101716705222821) (lf 123709085573265) (lf 1126035161941164210) (lf 123154966773776))))) (node (node (node (node (node (lf 141838207991812) (lf 139647641436176) (lf 141838207991812) (lf 141838207991812)) (lf 8560118005452542083208) (lf 1008921229322191048) (lf 17114783959)) (node (node (lf 110511187370117) (lf 126458065109076) (lf 110511187370117) (lf 110511187370117)) (lf 12148170899) (lf 53332555767885) (lf 3195139)) (node (lf 99516339626131) (lf 55531042086981) (lf 1585320401457348688) (lf 3244349)) (node (lf 8117288054694580748428) (lf 181425459019852) (lf 1049465172316979368) (lf 3375461))) (node (node (node (lf 13221601413) (lf 1277980) (lf 13221601413) (lf 13221601413)) (lf 892973) (lf 1531274456545771540) (lf 8389615707)) (node (node (lf 113809185431687) (lf 136354743648356) (lf 113809185431687) (lf 113809185431687)) (lf 101716973658265) (lf 123709890977949) (lf 3227913)) (node (lf 47830433718291) (lf 1026937276964839556) (lf 1859683) (lf 3162439)) (node (lf 1351717) (lf 14832738501) (lf 130307430383788) (lf 3285391))) (node (node (node (lf 13355786375) (lf 126455112319016) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 1540282755446358038) (lf 141304224768237)) (node (lf 3422740499) (lf 483381) (lf 9298154428528259072156) (lf 3293467)) (node (lf 153933305790484) (lf 118210990497927) (lf 130307497435301) (lf 3342667)) (node (lf 125905424130181) (lf 100949364644900102929432590) (lf 131407076245678) (lf 3449251))) (node (node (node (lf 40133852274697) (lf 1867876) (lf 40133852274697) (lf 40133852274697)) (lf 26941055115281) (lf 6376087635) (lf 9445881521099734106334)) (node (lf 46732801122323) (lf 8523341883) (lf 8523604055) (lf 3457321)) (node (lf 3959660571) (lf 1477220814650114056) (lf 9076870068535266394310) (lf 3391835)) (node (lf 126455515504774) (lf 53331750395977) (lf 1666398938913718322) (lf 3408255)))) (node (node (node (node (lf 9798992004) (lf 1245208) (lf 9798992004) (lf 9798992004)) (lf 483373) (lf 6107603027) (lf 3080313)) (node (node (lf 110512261177481) (lf 123159664394326) (lf 110512261177481) (lf 110512261177481)) (lf 3557187621) (lf 53332555702301) (lf 3260675)) (node (lf 99516339658901) (lf 117111747322053) (lf 123710025212065) (lf 3375425)) (node (lf 6375858199) (lf 14631420108) (lf 8389501029) (lf 3506533))) (node (node (node (lf 7231862348606289805445) (lf 123155772080156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218149) (lf 121510330785989) (lf 13946306041455445753914)) (node (node (lf 10035389090457605750792) (lf 138553901154406) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 101716906541208) (lf 123709890928845) (lf 3522833)) (node (lf 5838659603) (lf 56630687899719) (lf 15436906723) (lf 3342663)) (node (lf 55528894308389) (lf 14832738445) (lf 7449927759) (lf 3408241))) (node (node (node (lf 11208417415) (lf 1474612) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 135804653068439) (lf 140754468946156)) (node (lf 10403094675) (lf 8389091357) (lf 6510338139) (lf 3178789)) (node (lf 88520954929301) (lf 127007486173319) (lf 1062975421309026468) (lf 3391829)) (node (lf 1026915284316102788) (lf 14966972615) (lf 7449747505) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 2080894) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 401449) (lf 16846135515) (lf 9445881518900173848766)) (node (lf 29138736029701) (lf 8523341871) (lf 123710025162959) (lf 3195179)) (node (lf 102814874558611) (lf 110514274869385) (lf 9076870068535266164902) (lf 3342685)) (node (lf 1333088032240467976) (lf 6510223433) (lf 2023603) (lf 3539327)))) (node (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (lf 1532077) (lf 14430150867) (lf 141303956185273)) (node (node (lf 95118293082253) (lf 138552827412566) (lf 95118293082253) (lf 95118293082253)) (lf 1387137825643986964) (lf 68725718556701) (lf 3416479)) (node (lf 117110136316053) (lf 125907571875973) (lf 141302345474209) (lf 3506497)) (node (lf 1288081174635397134) (lf 7315529805) (lf 8389500973) (lf 3424615))) (node (node (node (lf 2617319431) (lf 138548935098396) (lf 2617319431) (lf 2617319431)) (lf 3288719399) (lf 120960574963908) (lf 17114816731)) (node (node (lf 7674638247921714299016) (lf 139654889193596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1531963) (lf 123709890863261) (lf 3277077)) (node (lf 83573018345606) (lf 56630687883271) (lf 59930162274341) (lf 3457353)) (node (lf 55528894275589) (lf 5436465223) (lf 69826438291535) (lf 3506545))) (node (node (node (lf 1122313) (lf 125356405981236) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 1108003719927611542) (lf 2089087)) (node (lf 12013723795) (lf 368669) (lf 69825498701903) (lf 3326245)) (node (lf 101715631349909) (lf 1035945575865442438) (lf 61029808136231) (lf 3539285)) (node (lf 56627600613383) (lf 14966972559) (lf 202317522141232) (lf 3375485))) (node (node (node (lf 110510650499207) (lf 125357748158536) (lf 110510650499207) (lf 110510650499207)) (lf 97318390276241) (lf 9224371956933029675162) (lf 141304358969569)) (node (lf 46732801187861) (lf 516145) (lf 140202699579599) (lf 3326251)) (node (lf 1286173) (lf 936859236700815496) (lf 128108608659625) (lf 3440993)) (node (lf 128104447402149) (lf 101553310987325458780586000) (lf 1859795) (lf 109960827043856)))) (node (node (node (node (lf 10000343173) (lf 138548666662936) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 14430134419) (lf 136905708339384)) (node (node (lf 918828892453707908) (lf 136354475212896) (lf 918828892453707908) (lf 918828892453707908)) (lf 101167217918100) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 117110136283269) (lf 125908377182341) (lf 1153045214564941984) (lf 3227973)) (node (lf 123705863905425) (lf 14027432133) (lf 139104127590605) (lf 3178861))) (node (node (node (lf 4765048839) (lf 109962437656616) (lf 4765048839) (lf 4765048839)) (lf 4228243495) (lf 120960574849172) (lf 68727732019293)) (node (lf 1204243) (lf 1007675) (lf 139103053717661) (lf 3424537)) (node (lf 1253401) (lf 118211393167559) (lf 1603340847750348836) (lf 3195211)) (node (lf 99517413531813) (lf 7449731143) (lf 140203773452463) (lf 3252619))) (node (node (node (lf 22541666164741) (lf 1638472) (lf 22541666164741) (lf 22541666164741)) (lf 3288719401) (lf 6376104027) (lf 1720444884832075838)) (node (lf 15944596496403) (lf 8388976669) (lf 6376087639) (lf 3326247)) (node (lf 828746454143238280) (lf 44535120453641) (lf 1612349146650951718) (lf 3473751)) (node (lf 127005338443943) (lf 53331750412361) (lf 1007667) (lf 3506557))) (node (node (node (lf 84122371432581) (lf 139651399532616) (lf 84122371432581) (lf 84122371432581)) (lf 3557187603) (lf 53332555816989) (lf 141304291852512)) (node (lf 83418980840616371454885892) (lf 55530505183301) (lf 53332690051153) (lf 3506485)) (node (lf 6241361941) (lf 1044949476249731208) (lf 136904835899593) (lf 3539297)) (node (lf 101716168319113) (lf 123709085556937) (lf 17114800375) (lf 125353990062096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x111245cc32f0889 0x20d245dc33509a2 0x22f61698653097e 0x1afc45fc7c70eed) (w 0x4640e182a49183 0x231631286609187 0x1092463c40d088d 0x1d4c464c6450bba)) (q (w 0x1e3434c869b0fba 0x163c180853f0f16 0x232e2ee86608d37 0x3a466c57d06f1) (w 0x1e22467c07b010e 0x234e3d788d18fb6 0x1d6422548d58a7e 0x235e0a586bb0d42))) (q (q (w 0xeac04e48d989aa 0x237626a844a91b7 0x237e30384f708a1 0x1cc4470c7e50eb1) (w 0x23963ed87d891c7 0x141432288e78eea 0x23ae2cc848d11d3 0x23b602c805f000d)) (q (w 0x23be2f785f90ad1 0x169a478c5ad0cbd 0xea415181c5037e 0x2da219c5fb0866) (w 0x23ce1c7809f014e 0x23d62f685f30ccd 0x111c47bc8e10d75 0x23ee2f2844691f3)))) (q (q (q (w 0xac47ec109001d 0x10e247fc4370872 0x1932480c64d0be6 0x103421349038c62) (w 0x241e3038454920b 0x114c22a860906a9 0x242e3f287e29213 0x114e22985ed08b1)) (q (w 0x10ea22cc4ef067e 0x1eba486c11f062a 0x1744322890f91ca 0x237609588dc9223) (w 0x1f02489c5290ab1 0x245630887e30fca 0x188248bc1170871 0x1f943a649198b0a))) (q (q (w 0x1e9c3d0491b8eb2 0x247631886508f43 0x1f8c48fc7e50ee5 0x179a491c5091243) (w 0x24723ddc6a10f76 0x19cc30c49258cea 0x24a61a38054924f 0x24ae3cc87b50ebd)) (q (w 0x1d3a496c5e10a79 0x24c63ba892f8fb6 0x1842499c5830a91 0x1d6249ac6990f8a) (w 0x24de281891f923e 0x1dea49cc3450ad9 0x24f638b893b8efa 0x24fe3f6893b0a0d))))) (q (q (q (q (w 0x115a4a0c7750a0d 0x1f1c3a84943868a 0x251e2ee865c928b 0x24c42814949888a) (w 0xc3c21b494b885a 0x253e318864e929b 0x24624a8c34708a5 0x1f9438749538552)) (q (w 0x255e0df821a92ab 0x10fa4acc5ef053d 0xec4329495b861e 0x257e2c6865292bb) (w 0x1f943d6496188f2 0x213c08b886092c7 0x259e2ed853c92cb 0x1dec308869d0f95))) (q (q (w 0x25a63b985088ef7 0xe1c37a87710e89 0x180c30e496b8426 0x25be143829e92db) (w 0x42c00749718216 0xf041e2894892e7 0x25262c2861e878b 0x1bda4bac347001d)) (q (w 0x10e237bc2130d2a 0x1dd42854977882e 0x25ee17182f892f3 0xe3a4bec4bf0871) (w 0xbe24bfc4ab097a 0x260e2848981927a 0x261642782a71079 0x261e1bd839f06f9)))) (q (q (q (w 0x1bfa37dc7db0df5 0xa5c4c4c7550efa 0x1d4a4c6c4291317 0x10a44c7c78d0f6a) (w 0x24c428549918a7a 0x1d3c46584289327 0x1dd435086970fc6 0x25543f149958ee6)) (q (w 0x10b24cbc2f912ab 0x1df43aa49999326 0x17fc339861a8eab 0x2676154861a9337) (w 0x19524cfc5130ca1 0x1f1c3e249a18b1a 0xbe430787131347 0x269e49787c2934b))) (q (q (w 0x25424d4c6110852 0x1f943c9495189d6 0x26b631586609357 0x19424d7c63308ed) (w 0x12b41c749b188f2 0x26d62f284289367 0x187237ac6f50425 0x12c449249b78bfe)) (q (w 0x1f8e4b187e29373 0x78410449638cbe 0x19424dec57d1377 0xe9c1c749bf8972) (w 0xa5a4e1c46d1383 0x255447849c58bbe 0x2726099800e938f 0x265626d89950a11)))))) (q (q (q (q (q (w 0x1f724e5c97f11fd 0x47c4b949cd8f8e 0xdfc01082a2939f 0x3c187843f0742) (w 0x17ec20c841b071e 0xa1c23785fc93a3 0xc54187800f071e 0x273c4e8843b0872)) (q (w 0xc3c08d843e93a3 0x106c1c7800f097a 0x256a4e5c9cb0832 0xe8421f49d3897a) (w 0xe3c467830f06fe 0x19f24eac4190836 0x12a423789d78ce2 0x10e4187838f08da))) (q (q (w 0x3a4eac9d50876 0x276e08a89d9820a 0x2340ad49d593aa 0x10ec4e1843893bb) (w 0x105c22a89db1387 0x2786155884e93bf 0x19242fe49e3901e 0x54409984390516)) (q (w 0x1c4a324c41713be 0x16a24efc6e50f8e 0xd044ea49e58752 0x27562b2856100a6) (w 0x3a4f3c3130a99 0x1f1c3ae49e9819a 0x11144f5c7e90ebb 0x27be17682f893db)))) (q (q (q (w 0x1ddc4f8c7c70e69 0x27d6284836913e7 0x1a2a4fbc6310ccd 0x1c37889f98f7e) (w 0x153411785a893f7 0x1f1c37249fd8a92 0x1422500c7b113ff 0x280e39a86990eee)) (q (w 0x27e43a04a0586c6 0x1d024fcc387000e 0x134c2224a078f7e 0x1d3c3ed87329413) (w 0x28362cf85489417 0x17f2507c59f0a95 0x86c144c2890c6a 0x152c18e81c1001e))) (q (q (w 0x27ba508c59f0a92 0x13044d94a138e26 0x285612780aa9367 0x198250bc1af0a79) (w 0x136c2848a199242 0x1a543494a1b85da 0x36e14380da8d27 0x82c2a6822b13c9)) (q (w 0x1a5615481c50a96 0x10944f2c5e10a71 0x287634b874f0f12 0x14123b0c77d0ec1) (w 0xa641574a1f8ee6 0x2886083896e8533 0x7b2511c8c3001e 0x1a8450f4a25835e))))) (q (q (q (q (w 0x289e2228a1f8eb2 0x17f2514c6250c89 0x3dc2134a2b8c66 0x169410d4a2d8916) (w 0x19443198635071e 0x14222d2c9b30caa 0xa341574a2f87de 0x28ce30086189463)) (q (w 0x163c4334a358ac2 0x28e61f7850a946f 0xbe251dca1f11b9 0x9bc0f84a3d84de) (w 0xda439c869d0dd2 0x28fe035869d87de 0x1cc4350875911b9 0xca41f7806b06d2))) (q (q (w 0x236609588d89483 0x1ba4521c77d0e71 0x1b1634f86c4948b 0x1ac1b44a47829a) (w 0x292e1fa85089493 0x2092526c3010849 0x25143ee4a4f81da 0xbec322842d14a3)) (q (w 0x294e2a5854d0b1a 0x2956346868b000d 0x295e34b86bd0299 0x1034213891b1411) (w 0x29662c786449237 0x1d463a886990fba 0x14e252dca3f1089 0x10942f08a5d8b1e)))) (q (q (q (w 0x1e2634b874f0f12 0x297e03583670e66 0x287e2698a1f1411 0x732530c58f10ed) (w 0x1ac1b34a63805a 0x2144180885694cb 0x29a6091814694cf 0x29ae433830110bd)) (q (w 0x10b2536c39b0c89 0x22fc3724a6f81ba 0x1a7c37548bf8a16 0x142c4f983648dd7) (w 0x29c6143800e86cb 0x19f2539c1df0435 0x195c51a863d09fa 0x29de1f7836894eb))) (q (q (w 0x1a7c3804a7980d6 0x1c064fd82128d3f 0x8c4fdc3a90645 0x71434a854b0a9a) (w 0x18ec10c81e294f7 0x107c143838b0bfa 0x152c016800f0646 0x142a31dc0530a92)) (q (w 0x22fc0f54a7d93e6 0x1fdc137806507ea 0x19c1b241eb947e 0x7ac41f87f307de) (w 0x86c1278247016e 0xeac2fe863b0c72 0x24c20f8287073e 0x7140e4800f0646))))))) (q (q (q (q (q (q (w 0x152c17d802d034e 0x14c0e883290a92 0x142c1f7883e86cb 0x93c12380b703d6) (w 0x16a410d83b10746 0x213231dc1d10c72 0x1dd431d887f14f2 0x19143ec86970e66)) (q (w 0x107c14385fd0c46 0x7240e5800f0126 0x18f40298329034e 0x8542d4463b8b1a) (w 0x18ec2a683a903c6 0x18f4029836514f6 0x69c17d854c86cb 0x22fe16a884e8c77))) (q (q (w 0x15843008a7506ca 0xd14210880f0ac6 0xfbc1b143658912 0x1bc6378821294f7) (w 0x12241f78a6b1331 0x2a06171867094ff 0x29463228a51084d 0x217a541c5dd0c89)) (q (w 0x14e253fc34514fe 0x1d041c34a858bb6 0x29fe1b28a7e950f 0xa9414f81c314e1) (w 0x2a2e0298a898552 0xbe42e982450b75 0x1f6434b87110f5e 0xfac1c386270c8a)))) (q (q (q (w 0x1a1c34487a507c6 0x1a26345868d0e82 0x1de4345c7b50f65 0x1d0628585d90d1b) (w 0x188c17184c90ce1 0x1ddc32282f90a0a 0x1a5c34c87d90e26 0x23b40f886e30dca)) (q (w 0x298413787410d12 0x29f453b4689907e 0x1ac372c3ef0d33 0x142c4f983628f67) (w 0x29861f7830111db 0x1a243d98a7d908a 0x12240e886010aa6 0x21341808a5e8d13))) (q (q (w 0x2a2c344887f1156 0x12241a285650652 0x23b2344c0e301ba 0x1a244288a6707de) (w 0xd9416a8a7f14ea 0xd1440783290912 0x1a26180836286cb 0x1ece45486731155)) (q (w 0x1944476c5f50545 0x299e10b82f094bf 0x21ba53ac3ef0d11 0x28d44368a7f8ce6) (w 0xa660fa82989517 0x14fc546c8d10e65 0x2a461378a24951f 0x188c42f83ef1435))))) (q (q (q (q (w 0x2a2c2b186010bfa 0x2a4e1a2829906ca 0x20a253eca7d107d 0x1d3c4d9842701da) (w 0x9bc0f686e30fb6 0x11e41948a7d147e 0x3c01685490ca6 0x2a4c20585f3083e)) (q (w 0xd2c2b1856100a6 0x203c1a281a703ea 0x2a3c3444a7d83a2 0x217c52d83ef0602) (w 0x17f420e838f0b3e 0xa6453e858d0c8e 0x744300832903ea 0x203c1a583450ac6))) (q (q (w 0x24a14cca35034e 0x28fc41e40938042 0x29f60e8832914b7 0x158430082990c3d) (w 0x2a3e07982968533 0x209c433848b14c1 0x1ed439b4a6190be 0x293a549c6c10e6f)) (q (w 0x3641454a4f81e6 0x2656176899481b3 0x11dc2fe82c30435 0xe3c32586470b42) (w 0x532508ca110a96 0x158430f4a959526 0x2a4c0a34a978c02 0x219c1f780f30d12)))) (q (q (q (w 0x48c508885f109e 0x2662484c3291212 0x282c2144a1185f6 0x219c53586891533) (w 0xfbc1c780f3141e 0x102c20e885f109e 0x158402983291212 0x77c1a583450ac6)) (q (w 0xfbc50186889213 0xd14194885f10ce 0xfd43fb4a9b8992 0x293c05b899507de) (w 0xac23a81890156 0xc8c0138407071e 0x1534507864b05f6 0xaa44848a9b0a96))) (q (q (w 0x13f454b81f903f6 0xd14210856300a6 0x15840ef82990696 0x203c1b28a8b0c02) (w 0x15342458a1083f3 0xfbc5278a61104e 0x7e44ce885f0b4a 0x1584300832903be)) (q (w 0x203c1a583450ac6 0x1c4c17c41f98532 0x7e453e880e8533 0x1ac54a8a7683f3) (w 0x534460850a88eb 0x24262d0854a8b4b 0x26562a682fb0851 0x7e61a281f910bd)))))) (q (q (q (q (q (w 0x1af2508c5df0cc1 0x1a0c0034a4f925e 0xaa45114a618d0a 0xd940fc886c9447) (w 0xd963da86e683f3 0x2a441864a7d8d82 0x1c34186850e3a 0x10a402c805f024e)) (q (w 0x1b843a6814d028e 0x121c079840d0d76 0x2a5624585049517 0x28ea54bc69f151d) (w 0xca42448a3b89aa 0x109c52781469537 0x21b454d8862953b 0x218a54dc80f03f2))) (q (q (w 0x246e07983291236 0xca448d8a3b1131 0xfd4038491b8ce6 0x1a0c34286a31516) (w 0x4b400b8361000e 0x5342148509024e 0x1aec3a68773028e 0x134c50487590d42)) (q (w 0x744194840d14fe 0x1afa341c91b01e6 0x1afe38986858f8e 0x218a48dc2f9028e) (w 0xbb451e46838d06 0x1a84387886f107a 0x209c51188dd0eb2 0x1a0c42780530652)))) (q (q (q (w 0x203c0fc8a9b0ce6 0x1a0c2458a3a8d07 0x7e4431880f0652 0x1a0e318866883f3) (w 0x158430081f90c31 0x288e2068a0883f3 0x53251dc48b104d 0x2a6e0778a8b80c2)) (q (w 0xe3a54fc1f910c1 0x10e41d38aa18952 0x12ec5504aa38876 0x210451f8872954b) (w 0x2a9e25f88fe947f 0x213a502c3ef1409 0x2aae4138aa985a6 0x272e02983411396))) (q (q (w 0x12fc47f841710c5 0x2a9a47fc0531556 0xb4c50488270816 0x14243b986a10eb2) (w 0x23fc427885f07de 0x136c02983291396 0x1a8651a8a7f153e 0x14c300834113a1)) (q (w 0x2a8a47fc5630ac2 0x217a4e5c353082e 0xca40f48a3f1482 0x23fc4e5834b03a2) (w 0x2a7c3508053139e 0x296c41f49cb901e 0x2a240e8832911fe 0x2a7c35089cf1396))))) (q (q (q (q (w 0x3a350c80f00a6 0xaa430f49cb8836 0x78a4e8c5610c02 0x274441e4a3f80a6) (w 0x296e18f854c9483 0x4da4ebc5f513ad 0xe3c23785fd050e 0x10e421d8455074e)) (q (w 0x18041a584171386 0x270e02989cf0ac6 0xa8c544c02d001d 0x10e421f85fb0836) (w 0x2da54fc053139e 0x24c0f580bb0306 0x18644eb82a3034e 0xca454f8479098a))) (q (q (w 0x15942b081d10c02 0x1a844e889cf101e 0x9341278a4109fa 0xf241c68389048e) (w 0x23fc4e18353079e 0x1afc0a5409380a6 0x274404981e28307 0x24e0fc886100a6)) (q (w 0x7ae34b87d90c89 0x14220fcc0ef0299 0xb54436424f89aa 0x1422350c6a10d2f) (w 0x52a35fc44b123e 0x134c42647d99526 0x1a8442748ff9082 0x291c3bf40938126)))) (q (q (q (w 0x270e28280dd0d43 0x158430089e30c3d 0x1afa4e8c093027e 0x122c50f49d787de) (w 0x291e39886889483 0x1522549c07f0169 0x167c5078a6394c6 0x734191854c953f)) (q (w 0x18cc2fe828b0016 0xe3a551ca9f071e 0x2a7c5518aa7883a 0x1ce453a885e953f) (w 0x219c54886e90efa 0x192454f832903a2 0x78c10a82190c32 0xa3430f82ad00a6))) (q (q (w 0x2a7e3f286e094eb 0x18643248a7510c1 0xab402981e30432 0xab441e828d0c3e) (w 0x1584300834b0c3e 0x158e4e880930ac6 0x1804324c2ad0c3d 0x209a53ac0930ac2)) (q (w 0x2ec0cc8aa385a6 0x1a7402b80690fea 0xf4c1e4832910be 0x29d40f1883d048e) (w 0xd4c4e8809303a2 0x1fd21e9c0530ac6 0xd1443145639496 0x1f9438789ee94eb)))))))) (q (q (q (q (q (q (q (w 0x29d44308a230eb2 0x21bc194883d04de 0x78c12684fd13aa 0x187c156867300a6) (w 0xf4c2b086010c32 0x264c51640938126 0x21b21e9c40d0916 0xbb433040938126)) (q (w 0x264e20b84548ac3 0x2a4a4eac4d5144d 0x2440b14a75812a 0x24a555c2ad1527) (w 0xaac30f409385aa 0x24e04989d0955b 0x174a4e8c7df14b1 0x1d3a557c65d0fc6))) (q (q (w 0x1b040a64a5794ae 0x2ac60f886e70f6a 0x10fa2d1c5a30399 0x16342e94ab385f6) (w 0x2ade37581ec956b 0x1b9c3da86c10295 0x19dc43246e783e2 0x28d60498a3510de)) (q (w 0x1e1a55cc4170875 0x139c2b04abb8fca 0x2af62f1853a8ac3 0x1ac5584abf852e) (w 0x2b0603581f09563 0x15624b1c9630ba5 0x2b162248ac38bc2 0x2412563c0ed104d)))) (q (q (q (w 0x16b432e4ac9892e 0x2b3624b84269597 0x1fa23f1c7e30bad 0x14b42b64acf8f8e) (w 0x86a568c6010ae6 0x282c1b54ad38b7e 0x2b564e6878a9417 0x114256bc4ef08a1)) (q (w 0x115a56cc41d09d6 0x24b42144adb883e 0x2a7c3ac4add8602 0x2b863be879a95bf) (w 0x187a0a2c6c50289 0x2b8439c4ae38afe 0x2b863ed87948e73 0x146a572c1a70549))) (q (q (w 0xf442e444c7898e 0x2ba6546836695cf 0x2bae2db85b912d5 0x1ec2576c5790c3d) (w 0x1eb42eb4aef8f8e 0x2bce46985d295e3 0x149257ac5db0ab1 0x1e2a57bc4b507fe)) (q (w 0x263c29c478b8f8e 0x2bee2c6864e95f3 0x1e62567cacf0f2d 0x2b843a747998f6a) (w 0x2b8625b85248e9f 0x2bf627584a70a3d 0x15c23c9ca9f0f25 0x2a7e0e885ab0652))))) (q (q (q (q (w 0x187a3c6c7b50f19 0xa923dac6010ae6 0x2bbc39a4aff821e 0xfcc1b585d90e6b) (w 0x17d414f4b0180d2 0x10a423c80dd0ca2 0x2bec29f4b03884a 0xa9414f81a70bea)) (q (w 0x27364e687c495f7 0x111c582c8e10f81 0x2c262068b078c1a 0x14f2462c9151189) (w 0x16ac2b34b0b85f6 0x18344d38426961b 0x93402781e2934f 0x2c462d68886961f))) (q (q (w 0x112429e8abb0eb1 0x1d66294832f0602 0x10ea55dc0470ad9 0x243c2ec4b13822e) (w 0x17e414e490f8c8a 0x2c5e1f9836a962b 0x2c4a58cc5f90541 0xe8c2924b1b882e)) (q (w 0x1a4e3498006963b 0x114a487c625121d 0x8ac2a74b1f89e2 0x2c8e034836a9643) (w 0x198a592c1cb0541 0x14a42ad495592aa 0x2ca61a4837c964f 0x241a3e2caef0f89)))) (q (q (q (w 0x2409e490789e2 0x2a641b34aef8016 0x2cae2d685d29533 0x1c6228bc51702c5) (w 0xfcc2ec47198e36 0x2cbe012818a965b 0xcbc598c5290ab9 0x2cd631186529667)) (q (w 0x4e259bc313039d 0x198a09cc13b001a 0x1f1c3cb413b959e 0x1f1e25884388f2f) (w 0x1b32586c3291619 0x18942b046cd8e36 0x2cee17689a49673 0x21b459ec2db104d))) (q (q (w 0x22bc16d8832967f 0x21f416d88289683 0xe1c503871e9687 0xbb44cb4a07861a) (w 0x17a433749979672 0xa1c09e466d8cda 0x9411681ce8cdf 0x236e01388da968b)) (q (w 0x1862025c04b1429 0xb0c06c4a158c06 0xb0e03e89bc81b3 0x2bb24dec19914e9) (w 0x138c1e24a758c02 0x2c061388b00878b 0x1a348c691000d 0x1a3c00346878d0e)))))) (q (q (q (q (q (w 0x32e35880ca800f 0x84a347c6ed0425 0x1bcc10946b18dde 0xa0e37c82828427) (w 0xe1a376c73d070d 0x1d0c1c346ef8e7e 0x1be63a283868de7 0xf1a1c3c747070d)) (q (w 0x1d9423543c78e92 0x11ae3b3846a8e7b 0x14aa39fc7850a55 0x1e0429547438f06) (w 0x179e3de85e68a57 0x18ba3a2c7d50c5d 0x1f94365462f8fa6 0xf1e3f283c68d97))) (q (q (w 0x11aa39ec7e50e79 0x1f6c2f3446b8fb6 0x1b0e3be86c28bcf 0x1aba065c77d0195) (w 0x1f3c39346af8e36 0x1a3e3e7868e8e37 0x14aa376c7cf0dd9 0x1f44382452b8f9e)) (q (w 0x1c9e3e8876a8e0b 0x1ac2343c7d10d0d 0x1f4437746b18fa2 0x1a9e3df86a68ddf) (w 0x1b4235ac7bf0d69 0x1efc36d46d18f7e 0x1c7e3df871e8db7 0x1b4a395c7bf0e55)))) (q (q (q (w 0x1e9c39046d38f4e 0x1e3d380068e43 0x1bca109c7a70425 0x1dc435646f38f4e) (w 0x1ae63b886b88d5b 0x1c8a363c7710d8d 0x1dc439647238ee2 0x1d1e3b8874a8e5b)) (q (w 0x1be2348c7710d21 0x1c3436b46f98ee2 0x1b2638686c88daf 0x1aa236fc70d0dbd) (w 0x1c3438546a98e1a 0x1a562c086948e17 0xa5a386c00911e5 0x6bc55f47498bc6))) (q (q (w 0x1d960d7853e8e97 0x106c3b3c315001d 0x12c421c843f0ed7 0xb4c16a88368ee3) (w 0x1e06468853a8efb 0x13b43c1c4f3071d 0x1e9e2f986508f0b 0x26a23dec4b10872)) (q (w 0x163c59647bf81ee 0x95417847cf84e6 0x1f4631889f70cd6 0x112c20a833114a9) (w 0x137c37c47d3888e 0xc0443f47d589ca 0xbb443747db9156 0x23ce13989a48fcb))))) (q (q (q (q (w 0x176255fc1c30541 0xfcc3068b2d8f8a 0x7cc50085d8968f 0x2806138806507ea) (w 0x1a0a5a4c2fb0879 0xc2a5a5c60705e2 0x14e437681b10e3a 0x2d140c54b4d8a76)) (q (w 0x176c3224b4f854a 0x2d4646888e50a76 0x2d4e208840f13f1 0x26625aac3ef06d5) (w 0x10b25abc48b01da 0x7ca527c14d149e 0xfac3a04b598dd6 0x69c29e4b5b8b22))) (q (q (w 0x109406e85e1054a 0x8bc2d34b5d885a 0x24bc4688b5c96bf 0x2d8602c8b5296bb) (w 0x194414e83ad16bd 0x2d8e2f485ef0c9e 0x2d960ea81d70e01 0x174a5b3c6310cd5)) (q (w 0x2dae2c68b698b56 0xe1a5b6c4cd1359 0x194a5b7c3e307d6 0xa8c2d38b718bea) (w 0x62c5a280970132 0x2dd6074814c96e7 0x258628589610bb1 0x11fc5bbc4cf0a09)))) (q (q (q (w 0x1a3c5b7870305c2 0x199a381c2b90dee 0x1ee25bcc5ab0992 0xc40074b7b8d8a) (w 0x109c02f8b6096fb 0x2d8624580ed029a 0x16723d4c7a90b75 0x1a4a3d1c6f90f46)) (q (w 0x3c40718b7f8252 0x1b145c0c14d0296 0x18541b287c89707 0x1f163e28614970b) (w 0x11ec5c3c4cd0a09 0x2e2e0ed81ec9713 0x26825c6c60716cd 0x142c2ec8b8f88f2))) (q (q (w 0x2e4e23d8b769723 0x2e560718125028d 0x109a5cbc3ad0b4d 0x1dcc497890b1196) (w 0xe3a5ccc5050eea 0x2e5452a4b9b89ea 0x2dbc5c1805f00b2 0xf8c3628b93150e)) (q (w 0x18c44b08b9d87d6 0x1a2c3e5893b0f9a 0x2e7e43086150f92 0x2e7c33f8b9d1721) (w 0x1f2c3e4893b0d16 0x218427e86150f9a 0x2e8602b81f2973f 0x84e17082130e11))))))) (q (q (q (q (q (q (w 0x21aa384c48716b5 0x4745b94b9f973e 0x20e44038b73897e 0x1fd45b98826900f) (w 0x1e00386b696e7 0xc2a5c3c47f170d 0x2e8e29c853b0362 0x201e0f48b3b100d)) (q (w 0x1c0a5d2c71913dd 0xbe416b870385d2 0x1c6431e828d100e 0x1a2c5c883f50f9a) (w 0x18543e5893b0f92 0x2e460168324900f 0x12fc5d3c11d0871 0x19825d5c4171753))) (q (q (w 0x2eac0d14bad8992 0x13f409f867f100e 0xfd45b94807973e 0x1f2c49d863112c2) (w 0x7a430a87c90d16 0x18f4146870296e7 0xb5c17c870392c2 0x18c43e6871916e6)) (q (w 0x1a2c3e5893b100e 0x2dce5cf86150f92 0x1c0c1d4821d0b4d 0x47417c8653087a) (w 0x13f409f81a3097e 0x201c5b98631082e 0x1f343e5893b0e32 0x2e7c30a87c90d16)))) (q (q (q (w 0x1c0e1a183768347 0x19420d1c1a310c5 0xcfc46f4807875a 0x2e7e25d894c96e7) (w 0x1dfa5d5c73506d5 0x68c4354baf974a 0x2ec606f86908347 0x2ece29485ad0ab1)) (q (w 0x2d845dac3e30a15 0x17625b0c7090916 0xdac5dbc1f30a6e 0xdaa5dcc06b07de) (w 0x2f25ddc06b0602 0x109a5dec0950106 0xfac2854bbf88f2 0x164094814a9783))) (q (q (w 0x68e13781a29787 0x2dba5e2c4890a15 0x142c31382bf0dee 0x12245a84bc78c8a) (w 0xf0c2844bc98b1e 0x2f2e5b783870bae 0x2d362ed86271699 0x76a5cecb9d0a15)) (q (w 0x6ac0f6853b0a52 0xb8402c820d0b26 0x2f2c36f870b1706 0x1c241468b9d08f6) (w 0xae436286eb16c2 0x24bc38c88a905f2 0x1f0c46887cb1276 0x18543e4868b0f9a))))) (q (q (q (q (w 0xbe41228bc68e17 0x2f242c781ab0ba6 0x2e725b0c48911ca 0x1f2c49d870b0912) (w 0x2f2a385c6150f9a 0x91437b8bc708fa 0x174c16582d907d6 0x22142c782f90bb2)) (q (w 0x1c64137870b1116 0x1f2c49d88e50f9a 0x18543e187c90d16 0x9c192470b8346) (w 0x4740c5843d0756 0x10e408e88309707 0xc2a5cec4790922 0x2f1e0f9853f00be))) (q (q (w 0x16ec37b82b91189 0x2f3412282f8979b 0x2e8c2948bc70356 0x1bb4377871d0f4a) (w 0x191423e84ff1796 0x174c1f183eb169a 0x1c642c78bb90bb2 0x290c3e188e511a2)) (q (w 0x1f3437587cb1276 0x2d3630a87c90d16 0xb2c37b84cf1795 0xfac28287c90d16) (w 0x18543e5893b0a16 0x2ee617482f89747 0x18543e687191746 0x2f1e30386709747)))) (q (q (q (w 0x9bc43682d91745 0x21b45a68b9d0346 0x1c2c210841704de 0x2d845a6470b8346) (w 0x1c2c448889704de 0x1f2438c893b0d16 0x18543e687c30f96 0x197a0d1c86b0346)) (q (w 0x198a385c239047a 0xa925a6c239047a 0xd142284b61856a 0x1a4c3924b9d8c12) (w 0x20e25d1c01b0616 0xc1c50e4bcb9752 0x2a143224bcd8b32 0x3fa2ccc5990726))) (q (q (w 0x69c5b04007800e 0x2a1601e855c81ff 0x2f3e11e8237164d 0x2f4602f80f10299) (w 0x14ec5e9c78d0f91 0x2d4a5eac5290c26 0x2f5e213842d060e 0xef45ecc3c30ab1)) (q (w 0x2a1601d8a8497b7 0x52c5eec6c50f99 0xe4c1854bdf8c26 0x2f8e294853897c3) (w 0x2f961cc839d0a7d 0x1db407180df093d 0x2f9e54386f314aa 0x2fa6173862d0cc1)))))) (q (q (q (q (q (w 0x18525f5c39d0a71 0xd142b34bed97ba 0x2fc62948a8497df 0x14ea5f9c4170879) (w 0x16343264bf58a4e 0x14241dd865c97ef 0x3040034bf989ae 0x2ff6321853e97f7)) (q (w 0x109a5ffc97710c1 0x19aa064c0e30192 0x17c0f94c018d02 0x105c4a14c038362) (w 0x218408e8bfe980b 0x1b0c0a34bff904e 0x53453e81f2980f 0x2e165c281f294fb))) (q (q (w 0x2872604c1a70a7d 0x197a605c393072e 0xe5c4644c0d8c5a 0x2e544fc48c98726) (w 0x303e5e88b931786 0x1c02608c3dd06f9 0x304e5e88bc3172a 0x99412d86c50596)) (q (w 0x23241dc896a982b 0x142c2828b930596 0x30543ab877f0fc2 0x3056244826504b6) (w 0x2e5417482d90e01 0xbe41658bd11786 0x1dfc38c86c5182f 0x52a60cc4890a0a)))) (q (q (q (w 0x99437a4c1b9182 0xbac17c4c1d84b6 0x14244f9836a983f 0xba4165896a93e7) (w 0x1c4c610c2f905b2 0x7c2611cc0f0d0a 0x116a4efc2f913be 0x103c2124c25882e)) (q (w 0x25564aa82f8984f 0x7c2614c6350ca5 0xc141b34c2b8f26 0x30be319838e985b) (w 0xdf25cec4171739 0x305460c4c31868a 0x10ec1d38324982b 0x2c0858c198872))) (q (q (w 0x114402881369867 0x2f4452a4c3588aa 0xd9a5e1cbc3172a 0x11e44e14c3785f6) (w 0x10ea4e1c4370876 0x1be24e0c4391382 0x270a61cc4d7099a 0x19cc4a749c3882e)) (q (w 0x1a1449d8c0e9877 0xbe42d987130e2e 0x1ac42f4c3d92aa 0x1b0439b8a78987f) (w 0x115419481230296 0x2184301841708a2 0x63c0a54c4190be 0x1cec38c86c505f2))))) (q (q (q (q (w 0x9bc1808bbb13e6 0x217c621c86707de 0x31060d18c3f1882 0xfbc4e182fb13e5) (w 0x310c61f885f10c2 0x31042648c3f10be 0x30fe2c785d89387 0x116a620c4890a09)) (q (w 0x1422621c1230652 0x21b2622c14d1182 0x12243c44c478912 0x312619f838e8f13) (w 0x1084413897f17fd 0x312e20b8b7317ff 0x13f46258bcb0cf9 0x2ea44134bcb882e))) (q (q (w 0x105c5e586570cfa 0x1b145e14bcb89fa 0x13646118a870efe 0x9bc5ad8c15099e) (w 0x2184433886d0912 0x30f260ac67316b7 0x219c3f2826f0e12 0x305443784db10c2)) (q (w 0x68c4e18bcb0e13 0x308e16d886c982b 0x308a61ec68d0a0d 0x6ac3804c4b8ce6) (w 0x7b40b3816500b2 0x48c0e8819313be 0xd1460184570ade 0x1c4c43486cb13fe)))) (q (q (q (w 0x16ac2d685b50e1e 0x136c137895505f2 0x312c43788670fca 0x1c2430b8603082e) (w 0x59e0d189c3182a 0x19120c9c4171219 0x1dc1be46cb8c4e 0x261c193837a8e03)) (q (w 0x159c12881e28e13 0x1a1414c41e38ada 0x308c5e58b5a8533 0x24364e181a30ce6) (w 0x2f2e1be89870811 0x2f2c60ac3cb06f9 0xdf401183749797 0x313619383749897))) (q (q (w 0x16b43f284db12a9 0x21a4627c86f04de 0x187c2bc890d18a3 0x270c0d1860302ce) (w 0x2436085843a82cf 0x1414629c931084d 0x2e7c550865098ab 0x2dcc5ff8c230c62)) (q (w 0x59c5ad8aa1882e 0x171c5a54b5b9386 0x19441d685a7042a 0x18c42fe82851876) (w 0x15e42978b7316b6 0x68c30181670c32 0x9542e34b4b9386 0x2ffe5c689f704ab))))))))) (q (q (q (q (q (q (q (q (w 0xe3c403c8071875 0x315e02183769847 0xc9c4fb8453079a 0xd1c611838909ee) (w 0x114a62cc603001e 0x308c27b833f026e 0x10745ad8c590012 0x4fc5a585f3083e)) (q (w 0x68c4e181671542 0x2d2e2d38c3a9543 0x271e31289c705f1 0x59c30c857918a1) (w 0x2a844e181a30c06 0x68e20f800e82cf 0x248628289210cb9 0x19724e1c32706ed))) (q (q (w 0xbb44aa4aa18c4a 0x218a611c4db16b7 0x17ec151416782ce 0x17b421c4c51968a) (w 0x172262cc61f023a 0x9845dc4c5b879a 0x31763bd850484c3 0xbe262fc77b0a15)) (q (w 0x1b440dc4c61979e 0x3196194845098c7 0x1422633c3a90649 0xfc19c4bdb97b6) (w 0x1e3c3aa842498d3 0xeec1db855898d7 0x13642844bdb97b6 0x31b627a845089b3)))) (q (q (q (w 0x10b2637c2250371 0x15a2638c30901e2 0x17fc32b8567146a 0x31ce1e88354946b) (w 0xa7a63ac93b0f95 0xfe42914c77821e 0x16b4312891098f3 0x31ee2f387e69223)) (q (w 0x31f62d68625155d 0x58a63fc6790c39 0x86417a4c81811a 0x19dc4db42f385e6) (w 0x163c312896285eb 0x26de20689a692c7 0x58a641c07b001d 0x267a642c0870226))) (q (q (w 0x12c421f450f8a1e 0x321e34585d6933f 0x25143c589e50855 0x2eac3e7442b8fba) (w 0xc041b347cf87e6 0x2aee0228aba9757 0x111a644c32f13e9 0x247c2234c8b8bba)) (q (w 0x14e2647c505191b 0x31d42844c918b1a 0x58a649c3ef0c1a 0xfd42ec4c9580fe) (w 0x326626a8c8e992f 0x326e13983f50e81 0x327622a83cf06a9 0x327e301841f08ae))))) (q (q (q (q (w 0x32862d7832d0ab1 0x136c651c5ad0cc5 0x1a342854ca585da 0x10c0b14ca78bae) (w 0xc5459b4ca982ba 0x298438e830c966f 0x16d4316896a9957 0x11143318661077e)) (q (w 0x186a656c8e11216 0x4340074caf8c02 0x15a2659c1011963 0x1832049c5670126) (w 0x23842234cb58f82 0x15cc2968548996f 0x32ee20b84569973 0x10fa65ec107001d))) (q (q (w 0x177465b4b37966e 0x32de2848a1b0ee6 0x24a50cca190a09 0x32fe30085730a5a) (w 0x3306093812d0d25 0x330e54383870fa6 0x16cc19583c5078d 0x15621e2c90b11c2)) (q (w 0x14a452e43c79256 0x29761a283749257 0x10da662c2fb086d 0x17fc5b34cc7882e) (w 0x14a418089909993 0x333618984369997 0x2b1258bc067162d 0x175a562c8e11356)))) (q (q (q (w 0x12c432a4ccf87ba 0x334e57c842899a3 0x14ea66ac3010859 0x46465e4cd78a52) (w 0x132c2098c8e997b 0x245432f4cd988fa 0x119c2134cdb8c4a 0x2c14308446788be)) (q (w 0x337e5e9860c99bb 0x10e2603cc070dfd 0x1092670c4370056 0xa1c5444ce3925e) (w 0x2a52544c2a5053e 0xc5421f4ce589a6 0x2f4c29c4ce78236 0x33742244bd38c1e))) (q (q (w 0x16f41a0856699d3 0x7141524ceb8c0a 0x62a677c2a719db 0xfe428e409b8136) (w 0x18245f74cf189de 0x184467187c299e7 0x33d6304845699c7 0x250a67bc22f0399)) (q (w 0x151c21e49438c12 0x33ee189843a99f3 0x194a67ec34506f5 0x312c6264cff897e) (w 0x34061898550989b 0x1e42681c2ad1291 0x173c3314ab7956e 0x341e33c89be9a0b)))))) (q (q (q (q (q (w 0x115a684c3fd0a45 0x1152685c455079e 0xaac14f4d0d8c06 0x33263398cc89a1f) (w 0x10ea688c5791465 0x14f2689c439074e 0x237a37ec6fd0f1a 0x13dc6864d158696)) (q (w 0x24bc3ba8a389a2f 0x346e13682f89a33 0x10fa68ec5731465 0x17fc30c4d1f895e) (w 0x30aa691c6771a43 0x14422a4c2b80d6 0xea42d34d2588a2 0x34a605281949a4f))) (q (q (w 0x34ae30184171a49 0x115c22983cb154d 0x13c301837d130e 0x16fc1784045808a) (w 0x14e446985d0954f 0x17b42a186189a5b 0x19aa480c901133e 0x17fc12ac66704aa)) (q (w 0x34c60f280549a5f 0x25f2699c417173d 0x34de20b8d358222 0x349269cc34906f5) (w 0x195269dc5e90be6 0xffc28e4b1d963a 0xffc18883769a7b 0x3506189843e9a7f)))) (q (q (q (w 0x25441c74d43822e 0x106c21c495188b2 0xd1c69f89509a8b 0x16a269fc07b026a) (w 0x106c67d4d478462 0x352e296854c9a93 0x19326a6c4eb135d 0xe7c1d184370be6)) (q (w 0x354604383769a9f 0x354e13983f30bad 0x187a6aac41d1a49 0x9bc2eb4d578af6) (w 0x175634585d49ab3 0x15b26adc41f1285 0xd1430181e3008a 0x132428440458af2))) (q (q (w 0x357e49186629abb 0x25da6b0c52d0089 0xc4c1ba4d638222 0x1ec1e583769acb) (w 0x14126b3c13508a6 0xd542284d6989aa 0x35b608b89769ad7 0x7c26b7c313198d)) (q (w 0x107422a4d7183a2 0x153467b85489ae7 0x4146a44cf78bee 0x35d603d81609a93) (w 0x35de13785ad12a9 0x2fda6bcc6730c39 0x179a5fbc53908f2 0x12c421b4d7b8526))))) (q (q (q (q (w 0x240e33a89029afb 0x57a6bfc1170541 0x13e26c0c0230056 0x40c150438b8716) (w 0x1b6c0ed44f9838a 0x361611681cc9b07 0x68a041c08306ed 0x1824229845506a2)) (q (w 0x361e12585c88347 0x36260e282850539 0x33a2511c3351445 0x10d41934d8b881a) (w 0x18142b34d8d8056 0xe7422f83869b1f 0x30163048c049b23 0x15642ae824303b1))) (q (q (w 0x2f4e2c78bd29b27 0x1a4a614cc290435 0x36a6cac0e701f2 0x353206dc41b0216) (w 0xe3a6a6c4a5083a 0x36661fc8d9787fe 0x31b6303841d18d9 0x171a4a6c4af1299)) (q (w 0xcea2e3c25707b2 0x26045254d9b876e 0x232a4c0c2ed04e6 0xbb466e8447122a) (w 0x2fb40a3491589ce 0x1d66206875897db 0x2366035832f11b1 0x2fb255fc11f157d)))) (q (q (q (w 0xc0429e4cdd8246 0x367e17189a49b3b 0x2f763088bdd0299 0x14ea48ac12b1229) (w 0x136c5cc4da18b1a 0x251e4a384469b47 0x35b26d2c0650299 0x7a415a4da78962)) (q (w 0x36a620b8cfa856b 0x36ae13983f512c1 0x156a5f7c52d17dd 0xaac4b6413b8276) (w 0x16ac264866c9b5b 0x36c62648aca9b5f 0x36ce2ff86770c35 0x18723c0c7810dc5))) (q (q (w 0x17bc6bf4db58556 0x12244824db78c3e 0x36ee1e883529b73 0xd242b64dbd8ad2) (w 0xe8c2a44dbf83c2 0xec411885a69b83 0x370e2438bc08463 0x56a6e2c4bf0ca1)) (q (w 0xf2c2924dc78122 0x372e1ca849e9b93 0x2fe41db85dd1411 0x26264c4842697f3) (w 0x2c726adc1331ab5 0x105c3e34b1d896a 0x373e5678aca9b9b 0x37460ce84051779))))))) (q (q (q (q (q (q (w 0x36326a3c3b11a8d 0x105c6864d8d874e 0x35e62ff8d789a1b 0x345a049c6010125) (w 0xe846a74d17882e 0x13e615384f89a9f 0x2f326dbc2ab1b6d 0x3464f4dd38926)) (q (w 0x201e3188806993f 0xf125ffc60717fd 0x181460043c589c6 0x32de2698cb69803) (w 0x15ae2b585eb0add 0x30ca27cc28709f1 0x19cc403456f8836 0x302e1ca8c0a900f))) (q (q (w 0x23222ccc3950b31 0xf841e248c98926 0xdec0158708878b 0x2b6e0668ada9867) (w 0x375623d8487070d 0x2ec250bc529142d 0x17cc67c4bb181d2 0x12fc328865514be)) (q (w 0x349c21e4cf9823a 0x297c32a85f3045e 0x375e25f811d0ca2 0x1d926bdcd7b0851) (w 0x23445268dd9971e 0x376e30987c3125e 0x19546eec2310315 0x37860db82969bbf)))) (q (q (q (w 0x5d26f1c67513ed 0x2d140e781890016 0x379e25686509bcb 0xea432a4de98c66) (w 0x45c4ac861c9bd7 0x36546ea4ded8556 0x29346f8c4291bdf 0x105409384489be7)) (q (w 0xa5a6fbc32f1beb 0x23dc46346fd8dfa 0x151419248f7828e 0xcbc2ac4545805a) (w 0xe3a6fdc5291bf3 0x377a6fec4a5096a 0xa9c63b4dff8972 0x3806093844698ef))) (q (q (w 0x49c701c33513f1 0x1122702c8c7088a 0x164429c4e07865e 0x1092704c5e105fe) (w 0x1a4c65583870902 0x124c53684249c17 0x16ea536c8e5125e 0x1acc07d4e0d8486)) (q (w 0xa9c0ae4e0f94c2 0x384e10f81bc9c23 0x57264ac1131929 0xa7a70ac1330206) (w 0x135444c4e17822e 0x2b4c2b84e1989b6 0x372428f4ad38c0a 0x386e33989f69b93))))) (q (q (q (q (w 0x175a70ec4b90ca5 0x1d2a70fc2370486 0x248c5654e2191a2 0x13c02984529c47) (w 0x10c02384529c4b 0x1f8e3f186629c4f 0x14ec1cd859312d5 0xd1456c4e298a7a)) (q (w 0xc540414e2b8c12 0x2403b89c28107 0x18ac26e865c9387 0x4ac26f84469c5b) (w 0x38c6397833a9c5f 0x137626e84e312d5 0x38ce20183fd071d 0x52a71ac5f70879))) (q (q (w 0xe542824e378256 0x18044344e398a12 0x22c3fa4e3b8c3e 0x38fe09184469c7b) (w 0x372c720c6f30ed9 0x2fbe2ba8bee9c87 0x1a44722c6dd03b1 0x82a723c0c1150a)) (q (w 0x4ea724c5850122 0x1a8a09dc5290b5a 0x39360388e4b94c2 0x393e37886db03b1) (w 0x175a728c4e30cc5 0x11ec62a4e5387de 0x18044584e558996 0xcac1b14e578bfe)))) (q (q (q (w 0xe9c6f54e5987be 0x37ae0d78296874f 0x56a574cae90a71 0x24a272dc1351c4e) (w 0x24a609a8e251c4e 0x16cc32e83b90ba1 0x1f2434587c11216 0x138c19584449c4b)) (q (w 0xcc46ca873e9cbb 0x4ac47b4e5f865e 0x7841a8856c91ef 0x3047074e618c12) (w 0x13442658a869cc7 0x399e17e89f89ccb 0x39a618a8115087d 0x39ae273812b088d))) (q (q (w 0x159a736c1af03e5 0xcea737c56900a6 0x317a738ca870e56 0x3cc0a44e7387ea) (w 0x39de3018ae29ceb 0x180c69584171ad5 0x39ee2cb896a9cf3 0x14ea73ec57f0c41)) (q (w 0xcbc1b14ab7956e 0x3a0630286689cff 0x152a718c6931c61 0x33c0074a6394c6) (w 0x105c6be40cf8056 0x12c420b8ce09d07 0x2c2e585843c9d0b 0x3a1e11182270a75)))))) (q (q (q (q (q (w 0x3a2616382d10ded 0x25aa4efc06b13bd 0x392c0374e8b85b2 0x9e60f482789c97) (w 0x1912746c6d10de1 0x37ea747c6270902 0x235a748c6890b96 0x17bc14e4e938256)) (q (w 0x3a5e03581f29d2b 0x1eaa74ccb6503d9 0x16c44b54e9b8dee 0x28943c98b269d3b) (w 0x176c4d58df89d3f 0xfbc2848e230ee6 0x381a750c4d30b5a 0x1e243ba4ea391c2))) (q (q (w 0x1a4436e4ea59472 0x28e2754cd931d4f 0x1e3429c4eab88f2 0xfbc26985009d5b) (w 0x174c17b88f09d5f 0x26ac3cc87ad0fd6 0x3ac631285ad0b1e 0x3ace29c8a8d06c5)) (q (w 0x3a9618084891d49 0x3ad62c9859112d5 0x2eca4f6c9ed1595 0x1e5c6fc4eb19d62) (w 0x2b2c4f687e90bc2 0x28e23cbc32f0b5a 0xc0421446a18d42 0x14f4637853893db)))) (q (q (q (w 0x135c2db865c98df 0x2fee00d8bfa9bf3 0x309e1808481184d 0x3ade0d5826503e5) (w 0x14f275cc0e30291 0x2cc275dc1b10612 0x303275ec1d7066e 0x17c3484ebf85ce)) (q (w 0x3b0e035836a9d83 0x1762762c4050a39 0x105452a4ec784de 0x189c22f86449d93) (w 0x142423e8b6e9d97 0x8844b54ecd8a0a 0x3b463128aca9d9f 0x3b4e294830117a5))) (q (q (w 0x1bc276acb6f0a11 0xe742e84ed78d4e 0x3b6e243850a9db3 0x174276ec3950bb1) (w 0x23942ca8645072a 0x3b7e3e4868b0f86 0x1bd2770c6810ccd 0x23c2771c2eb05ce)) (q (w 0xefc1c34ee595ea 0x38460878e109dcf 0x2b2c774c5db0ab5 0xeec4b54eeb8b5a) (w 0x3bbe26583869ddb 0x3bc611f82450ab5 0x1762779c3dd06ed 0xc045ae4ef5844e))))) (q (q (q (q (w 0x24b6180892c96bb 0x52277bc27305f1 0x7c277cc059025a 0xcec01c8efb807e) (w 0xf0c1dc85d69dfb 0x3c0616b8ee29dff 0x1114781c03d1cc5 0x1f04470840d1612)) (q (w 0x164c26e4f058c26 0x196c2eb85d31816 0x7ca783c2e705d6 0x2fb2784c0130362) (w 0x19d45b34f0b8256 0xae411186f49e1b 0x7c40f98691047e 0x3c3e0a0812d134a))) (q (q (w 0x3c460f682230379 0xe5c6c88cab0849 0x3c442ab85d70ba6 0xcdc34886930daa) (w 0x3c3c46384491dfe 0x24bc3e686eb081a 0x3c43e088e10f86 0x1f24345826f01c6)) (q (w 0xcdc2244f138c26 0x362a78accc10d26 0x75c19b81f1006a 0x362e30987cd0dd6) (w 0x281c3918ee31ca1 0xaec1414e51861a 0x10946c885388577 0xef42348a87060e)))) (q (q (q (w 0x103478788c70892 0x234449787cd0dd6 0x184c3e088e10f86 0xaec3dd80e301e2) (w 0x103478a869114aa 0x3c430987c111c2 0x362e2948d8b01c6 0x2fae1838beb0849)) (q (w 0x1bd278bc4b914bd 0x38c07886910596 0x381419a8bd89e33 0x11141df8aa097b3) (w 0x2f645434f1b89c6 0x26ac470840d14aa 0x1bcc3b6849c97b3 0x3c761c2849c8de7))) (q (q (w 0x362a78fc6a900e1 0x362e785828d04de 0x1a4c22480591df5 0x8441704efb9982) (w 0x50475b81f103b6 0x11241de8efc9e43 0x1cbc787840d118e 0x1f34375840d1df6)) (q (w 0x3c430987c111c2 0x1640a54f2381c6 0x1bc2793c12d1e4b 0x4b478c4f298596) (w 0x3c3a78cc25b04ca 0x1f343758b0904de 0x3cae07180f10c26 0x1c1c36c826f1e41)))))))) (q (q (q (q (q (q (q (w 0x1c1e0968a550d0e 0xcc4605845f17cd 0x24bc2068bbb149a 0x3c43e58a430f86) (w 0x9bc7914f21877a 0x103438384491e42 0x1f0447087cd0dd6 0x3cac07180f10c26)) (q (w 0xa347858d8b01da 0x1bac78c8f0e8e0f 0x184c07180f10f9a 0x3bec61383869e1f) (w 0x1f34375840d1e46 0x3c43e088e1125e 0x184c3e18dd301c6 0x3c3c22483bd04de))) (q (q (w 0x1f04470840d0e0e 0x3c2c6c58f2b0c26 0xedc23d8a868e0f 0x14242228e390a0a) (w 0x302c62f4d8b881a 0x362c2688e651baa 0x23840968cc114aa 0xcd471783869e1f)) (q (w 0x3c545f5812b0892 0x2344497840d0a52 0x184c3e088e10f86 0xe1c613833a9e33) (w 0x24544264c278e5e 0x3cae25c8f23924a 0x38da613c693184d 0x212c6e98c270072)))) (q (q (q (w 0x231c22483bd1e56 0x10344218f190256 0x1f0c49787cd0d8a 0x3c430987c111c2) (w 0x3c2c076882301c6 0xc1c21247078e0e 0x132c3498dd5070e 0x231c224803909a2)) (q (w 0x38c3838f0f0296 0x1b142068f0b01e2 0x23843e1892f0f9a 0x184c3e5893b0f82) (w 0x3c846058c268e0f 0x1f0c4978e311776 0x3c41de87cb1486 0x8dc0ed4c0b81c6))) (q (q (w 0x7ba613c1ef03e6 0x1642248f0f807e 0x83c1414f19825a 0x309c3dd820f837a) (w 0x330c36c86d508c6 0x1a4439f806b0656 0x49c6608cab0d0e 0xe644708445025a)) (q (w 0x3cae0e8856c9e43 0x197632986230cb9 0x3cb61978bd11955 0x3cb2790cbd11e41) (w 0x109c2148f210732 0x1f3437586c5051a 0x103422287c3125e 0x49c30987c111c2))))) (q (q (q (q (w 0x76a790cb09025a 0x384c0de81f1041a 0xcbc7894f2d984e 0x1a4436c86d51e5a) (w 0x3c8407881410d0e 0x1f343758707051a 0x1114584812d024e 0x184c3e088e1081a)) (q (w 0x29241dc83869e43 0x110c0938cc11956 0x3be4213839917a2 0x3c8423387cd0d8a) (w 0x10a438387cb1486 0x184c3e1892f081a 0x9bc0f94ef997da 0x1a4c7098f189e5f))) (q (q (w 0x64277dc6d71df6 0x307405282e5057a 0x18bc3dd40a584b6 0x1b6436a8f2c857b) (w 0x1d12317c6870d22 0x15545b287bb05b2 0x269478882bb0572 0x19471786cd014a)) (q (w 0x1bac77d8bc30d56 0x16471886910daa 0x10343e088e10892 0x1ac14680e301e2) (w 0x184c3e686c51c6e 0xef477c870709ce 0x1f04470812b0892 0x296790840d0c26)))) (q (q (q (w 0x1aae0f78e1303e1 0x32aa709c22303e5 0x53277cc01706ba 0x9cc2ec4f11802e) (w 0xe4c1cd80711e33 0xd743438ef90d4a 0x1b143838e370072 0x3c43e4868b0f9a)) (q (w 0x4ac2248f0b01c6 0x103430987c111c2 0xe40a54707814a 0x11241de83870d26) (w 0x212a790c45f11c2 0x11e479084931e46 0x1b144218707084a 0x3c43e1892f0f9a))) (q (q (w 0x4ac4638f0b01c6 0x103430987c111c2 0xe4c62f40a5814a 0x1a4c1c38dd5084a) (w 0x294265814b0072 0x1f0c49787cd0d8a 0xef478580e301e2 0x4ac463840d0892)) (q (w 0x29630987c111c2 0x2692383cb651521 0x212e5f48c1d1e02 0x2c22780c5570cc5) (w 0xefc4b54f218256 0x3c9c3494f239542 0x302a798ce2f070e 0x3cc45f585291e4a)))))) (q (q (q (q (q (w 0x10340958449077a 0x234449787cd0d8a 0x184c3e088e10f86 0x1a441414c0b81c6) (w 0x164789833a8507 0x11241de8e3700d6 0x3bec39786c50256 0x1f3437587c111c2)) (q (w 0x302c20680e30c26 0x2f447858f2101e6 0x2f4630987cd0d8a 0x1422605ca551b15) (w 0x3c4e6ea8efb876e 0x198433184631dcd 0x3c8a773c6911dc6 0x231655088c5048a))) (q (q (w 0x2f4441d80f31e15 0x242c2b040a5814a 0x31c34882ba9e43 0xb82791c5290f76) (w 0x7b40ed8211041a 0x14d4613806f04da 0x1eec38286df0d52 0xcec06387290e5e)) (q (w 0x111401e8f231c62 0x118c241848111c2 0x2c24052840d070a 0x184c3e686eb0f82) (w 0x3562170c3010612 0x1a4a29ac3b7077e 0xf419a8387025e 0x1aa429a8e708d53)))) (q (q (q (w 0xe6430987c90d16 0x11141808309007a 0x103430987c111c2 0x10a421382e11612) (w 0x103430987c3125e 0x1b3c36d8f2c85c3 0x3cba29ac6ed150e 0x3cb2354c017003a)) (q (w 0x14ac39f86cf0dbe 0xe640978caa8e0b 0x118c29a473f807a 0x18bc06387050f76) (w 0x1cfc195835d065e 0x1aa401e8399081a 0x11143e686eb1612 0x103430987c111c2))) (q (q (w 0x1c160de81ec8a6b 0x1cfe181832b13f1 0x24bc21385350851 0xb8420686130f86) (w 0x14d63498ee685c3 0x3b9e19a81d512d5 0x1eea791cefb1ce1 0x1aa450342bf857e)) (q (w 0x27e2792c47b0732 0x3cbe07a8483092a 0x3cc6009801903e5 0x3cd67828f3384de) (w 0x1b6c61382ed1e01 0x7bc12d82650de2 0xf400980191e62 0x209c33a89be84cb))))) (q (q (q (q (w 0x3cd2780c63110ca 0x3cd630987cd0dd6 0x30740f880ad00dd 0x65417482e503b6) (w 0xedc1e0832b066a 0x1a4435286d91e5e 0x3d40be817b0d0e 0x1b3437580c11e6a)) (q (w 0x111401e87cd0d5e 0x103430987c111c2 0xb8405280ad9612 0xedc1df85d082f7) (w 0xf0617e838682fb 0x284212ec25d0de1 0x7414b81f305ee 0x90c3784f35802e))) (q (q (w 0x198c14a82d103da 0x29543488c1d05da 0x14d279bc0f901ce 0x10a416883991e6a) (w 0x398c348884a8a6b 0x2fa4060803d04ca 0x1f3437580a505c2 0x1f0447084451216)) (q (w 0x996584840d0c26 0x212e1108b4d0de1 0x19841df862b070d 0x3a1c77c4f358cc6) (w 0x6a414b81f30bc6 0x212c79a82ef0de2 0x1bdc79a484b97d2 0x1bca77cc25b05ee)))) (q (q (q (w 0x1984331862b077e 0xcbc0ed81f09e73 0x1c8c36d830d06ba 0x3ce41758ee30de2) (w 0x3cda77cc2d31df2 0x18ac3dd4f3797d2 0xc0417e873f1cbe 0x18ba79dc0e7081a)) (q (w 0x212a317c01b0602 0x23443e6869f0dd6 0x109c21483991216 0x1a4c52a87c3125e) (w 0x1f044708445007a 0x212e584840d0c26 0x3cf61ae832f184d 0xc2414b827f1095))) (q (q (w 0x10a43e6869f035e 0x184c3e1892f081a 0x1bac5f48ef89097 0x2c244708445007a) (w 0x103421384290732 0x1f0448587c3125e 0x231277cc6130f9a 0x6a477c8481059a)) (q (w 0x238422281ad035e 0x103421384290732 0x1f0448587c3125e 0x9fc29a48c58c26) (w 0x1bac4628535852e 0xf448587cd0d3e 0x2c243e088e1088a 0x1f0c497840d084e))))))) (q (q (q (q (q (q (w 0xf479b48c58c26 0x11143e686eb118a 0x242c584840d11c2 0x231613286130f82) (w 0x1bc477386db184d 0x22e45034ef983de 0x90c3314f379176 0xd745a681f11dc6)) (q (w 0x11ec73886f912d6 0x394279fcbe9090e 0x3cdc79f83bf0656 0x1f3437581ad0352) (w 0x2c244708445007a 0x212c243847b0852 0x1f0c497840d084e 0x14d430687c11216))) (q (q (w 0x1f3434f86eb084e 0xf448587c3125e 0x18343e088e1088a 0x141229acb09081a) (w 0x24ec29a8d951e26 0x2384222803d0f96 0x2c24206860d0f82 0x1eea132c8c504ca)) (q (w 0x1cfc3a18463051e 0x6bc3488cab065e 0xf41cc840d035a 0x3cf472581f2835b) (w 0x1bc436c8c1d04c2 0xf452a86870d22 0xe142328d28851f 0x9b417b8ef90d5a)))) (q (q (q (w 0x7bc0f98237183a 0xa5c13e828f002e 0xf41cc82d1035a 0x1a7c36686eb0e32) (w 0x24bc21384290f9a 0x1f0447084450f86 0x6b6584840d0c26 0x1bb4390832b0619)) (q (w 0xe6424e87690eda 0xcbc37c8742870b 0xcd429544658656 0x11941868a070e3a) (w 0xe641c286410f76 0x119437c82bc870b 0x4bc0d642bd8656 0x6b605282e11612))) (q (q (w 0x1eec16384630e89 0x9a412f86f088c7 0x14ae1ce859c84d3 0x14d62498481150d) (w 0x20c212ec26704b9 0x20a2133c89b0972 0x209a2cec8750972 0x1c8643286ad8972)) (q (w 0x97411b8e4b03dd 0x1bc20f7ca550de2 0x7c212ec2e505d2 0x65405082411c96) (w 0x97416481790de2 0xd7431740a194aa 0xa442314179865e 0xa4672f8d95081a))))) (q (q (q (q (w 0x30721c0c3811e39 0x307474c4463858e 0x38c434882d1058e 0xa4414a862f8702) (w 0x18343e686eb0f82 0x3e46ca876f01ee 0xa4616a80c1007a 0x1bc41af8e1f1521)) (q (w 0xb5416882c70c5e 0xa440d78a17184e 0x23443e686eb0846 0x18343e4868b0f86) (w 0x36543b78a5501ee 0xf407c86870db2 0xb1c14742918182 0x30407c829505a2))) (q (q (w 0x1c642068291084a 0x1f0c49787cd0dd6 0x9040ca428f8c1a 0x7bc0f64241847e) (w 0x294147429196ca 0x238422281ad04ca 0x2c24206860d0f82 0x2b6056842484cb)) (q (w 0x30720bcc40d02f2 0x1a44050828f8592 0x1bac0608f0505ae 0x111401e87cd0d9a) (w 0x103430687c111c2 0x6c05640a19612 0x30405281790142 0x24bc3e686eb035a)))) (q (q (q (w 0x2384222803d0f86 0x2c24206860d0f82 0xf0421240a184ca 0x11141ad824e815b) (w 0x10920bcc40d11c2 0x1f0c49781791be2 0x2c2401e87cb1276 0x1f0447084450656)) (q (w 0xaf20bcc40d0c26 0x119439f827f057e 0x37546ca8429081a 0xcac206847b090e) (w 0x1bac77d8f24835b 0x11143e5893b0f9a 0x103430987c111c2 0x24ec6c5426582f2))) (q (q (w 0x30407c8a550f96 0x1f044708445007a 0xaf6584840d0c26 0xf406080f91815) (w 0x10a215fc40d088a 0x24bc2068265057a 0x1402132c6130f86 0x30407c8cab0726)) (q (w 0x24ec1328427084a 0xf43e1892f0f96 0x184c3e088e1088a 0x2840bc8b09081a) (w 0x6c781417982f6 0x24bc4708425088a 0x183458487c30f82 0x5e462e417b881a)))))) (q (q (q (q (q (w 0x366c70f41798142 0x1bd40f7872f144a 0x9f434986910522 0xc24180822704fe) (w 0x6bc214874b052e 0x1114584803d057a 0x1f2434587c111c2 0x23443e686eb0d3e)) (q (w 0x1f0c49780a50142 0x7be0bc840d0c26 0x122c782826f1e11 0xb840bc80a1014a) (w 0x184c3e686eb03de 0x5e462e80a082f3 0xbf4198873e8143 0x11240988d9482f3))) (q (q (w 0x103417e8179070e 0x7be27284df01ce 0x4c422480391e1d 0x137c1c38d9504cb) (w 0x1bca148c40d09ca 0x1e8c2ec84ff05a6 0x10a423382d10732 0xaf61378eff084e)) (q (w 0xe4c170c39b0bb1 0x3bfc0f78a070783 0x3b720f7c4df01f2 0x1094232c6f3073a) (w 0x3bfc20684df03de 0x946c241ef81ee 0x117c23240258a9e 0x23840f744659dfe)))) (q (q (q (w 0xb841c341ef84de 0xa5413242e196de 0x1bac170862f9b2a 0x9bc77f87c111c2) (w 0x24bc3e4868b057a 0x103430987cd0f86 0x18bc6ea42e18996 0x238437582e1084a)) (q (w 0xaf41378eff0f82 0x1f0c49787c90d16 0x7bc20686130f9a 0x24bc050840d057a) (w 0x1f2434587c10f86 0x12e428f41ef8c26 0xb8602e8368857b 0xc246c8827f0d25))) (q (q (w 0x109c214874b052e 0x18be20684e5035e 0x234431783070521 0x99434f87c3125e) (w 0x1bac3e088e1035e 0xa4620686130f9a 0x2f9422f8e650939 0x29543b78291084a)) (q (w 0x3dc07c80e71b2a 0x7bc0d782650c5e 0x1a7c37580a1081a 0x1f0c468892f0f9a) (w 0x7be30987c111c2 0xa461dc83c31ab1 0xd9a0f7c2d503dd 0x3cb224ec33100ba))))) (q (q (q (q (w 0xd762248e0706ba 0x31e1868693018e 0x1c7406380030575 0x1bb41c386d50dba) (w 0x1f3437588e10df2 0x109c214839908ce 0x103430987c3125e 0x1b54107400389ca)) (q (w 0xef41dc82e0841f 0x83c39186f9061a 0xc002800104ca 0x109c21484670732) (w 0x1f2c375892f1486 0x103430987cd0f86 0x32d40f780a111c2 0x59409780ca8007))) (q (q (w 0x5c14781f28197 0x1bcc0658693003a 0x32e1cc86f9070e 0x32a0b2c26f08c9) (w 0x1f3437587cb0522 0x119c3e4868b0006 0x24bc21384290142 0xe20686130f86)) (q (w 0x1aac18687230da9 0x112401a803b06d2 0x32e00083bd0772 0x174355803b0891) (w 0x1be450386d50662 0xc065c0010196 0x109c21484670732 0x1bac49788e11486)))) (q (q (q (w 0x1f343e187c10f96 0x7bc050840d0c26 0x83e13789608007 0xe05084d50005) (w 0x1f24345817f02c9 0x32c4fc41658c26 0xd72147c4df09ca 0x281c06086d50dba)) (q (w 0x6c14787d50196 0x9bc1e084df09ca 0x23843e686eb0523 0x1a2c3e58a430f82) (w 0x24bc0b284250f92 0x59620686130f86 0x28215dc0e51e5d 0x135400181ef02ca))) (q (q (w 0x4c1b540038142 0xb862d081cc82cb 0x16ea0b2c39502c9 0xd762e885d9047a) (w 0x6f21e0c2231715 0xd43554225844a 0x1b4c1de84490076 0x3ec35986b70dda)) (q (w 0x119647080050002 0x282317c489136d 0x282355c1e909aa 0x1f3437581ef0522) (w 0x1f2c52187c111c2 0x24bc21287c90d16 0x10340f486130f86 0x7b42aa87428523)))))))))) (q (q (q (q (w 0x190460e81bd0f76 0x1be436882cb05b2 0x30c22483bd0a6a 0x7bc2068e0f1cc6) (w 0x23843e686eb17a2 0x28422f86130f82 0x1194799849303d2 0x1034148845f0926)) (q (w 0x1bac5e881ef0142 0x7a430987c10f9a 0xe14224429185b6 0x1b74097871f018e) (w 0xa3c54383870daa 0x238406584e50faa 0x1f3437587c103de 0x119c21487cb1486))) (q (q (w 0x124c564862f0142 0x24bc2068291084e 0x31e0f486130f86 0x24bc14886a90851) (w 0x184c3e686eb0f86 0x7a400180c7081a 0x7c401a84488007 0x32e5728b50818f)) (q (w 0xa3e7738bcf03d9 0x9943dd80c31c1d 0x11a476585370a66 0x14a461340c391c2) (w 0x400980191d76 0xa3c37a429181f6 0x18fc2cd87bb0502 0xa0629489ab0a76)))) (w 0x3074130806f03e1 0x2a1c37c896b0d4e 0xef4147ce711dce 0xe1600280c10892)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,544990536332386345),(3,25389360799403214108672004),(18,71335072983970160288530573),(34,9187519004480523280552),(37,13825794191),(65,7859249834636969386117),(73,9187550532977523703905),(77,8117490718327281188997),(80,6198650996004206845993),(82,756671263690891289),(86,1010261834146143828061303980105),(97,20741873748444624643409754627372358359962939591980971364360196),(99,6937316971249290388037338084458503),(100,12544200348019135275027),(101,1032497610030097378362339926108),(103,108312298430598),(108,12081062043),(109,959366236768223379),(127,9150400304461670154277),(156,14362542231),(157,4685936921015491215398),(162,1950072384023330824),(178,99135348649614610348023813),(179,8412530502476195242009),(188,27204041057644087159070738),(189,2454404322577741740229152429244437),(190,202317387915335),(193,176473294159880),(201,968391031363379333),(209,1040453574142902404),(214,37728802311810599772635476441690045344484898021382),(241,74357498236005667501834374),(245,1878069772278399068),(247,6198650992155781668905),(252,1261037034399662085),(263,111234163051921926785728553),(265,4575053767648745979932),(274,10773389486384832880644),(280,15906668685),(288,1288081173628903450),(295,193520556761168),(298,77380661420849021262217422),(302,26575626284),(304,21475221521),(306,103374078441400680801665031),(307,9335079443514820132892),(308,217707195015209),(316,97318457409577),(320,20742020912929498133914301780608121462846536757704464846323731),(321,2140056527769685770244),(324,9335160511064274591891),(327,239479467044237720981559619433667155986605703367278596),(328,3969935588515612350569944206278199513159213074),(332,18858098736),(346,136351858229289),(349,3431477246561202905094),(350,9445872500154972766365),(351,7140254960792178694737978718347285),(353,8523301086745796616327),(368,76473302878739515617616004),(377,2080959),(378,140204444491960),(430,111234678988720772987093070),(434,3481897),(448,12839492374438441771036),(450,17176112163812441717990035665467732017277959433570946587451396),(451,224306412503116),(453,1144037465621381325),(467,140754468577477),(480,732949363068038787095272431622),(482,1860056470931497033),(483,1544795152240623686),(489,3579060210201847570461),(533,115154169269927495758020628),(537,8744716073670656041129),(553,122060220711062),(556,1013428127551529110),(561,222104905981993),(565,126035018123768025208995866),(570,3578997151558109700116),(590,12101455965657785245703),(611,5192920848324896149781944565596316),(620,193520556703823),(622,38386900045993434027507756),(636,1031423831812808851),(647,1139548159779528865),(651,77681785940469776760602760),(661,13429788191944442880044),(666,1783494178157273166),(674,1049450876786745509),(688,210015244730455),(689,193523710959710),(693,1071984270166769830),(695,1026937826452086931),(716,14021128846212858519629),(718,9335047906772287815708),(721,71637304344289428509073540),(722,3579082725447514095624),(739,16040902799),(746,1914090322020401200),(755,1878068121400131634),(797,1044961022798503973),(804,1121531562716111001),(814,115461750888668850079776862),(822,1153061708313116862),(823,963869838073323654),(833,9445881522749001547966),(834,3449113),(835,216055242866692),(836,12101519022650443767878),(837,3481969),(838,3023201),(839,213858904293420),(840,222652312633348),(841,224851335888900),(842,76171514145718916993065096),(843,2064437),(844,3579082725450735730696),(845,4612140932572992053284),(846,3578997151558109806600),(847,3547445),(848,3579082721599223398408),(853,544988887064944681),(854,139103322218524),(855,3547409),(856,216057927548972),(858,3252501),(860,3318037),(863,3579091736498750930966),(865,3514649),(866,3547417),(867,3318043),(868,3350811),(869,1711436585126035547),(870,3547423),(872,3252517),(875,3350821),(877,3252519),(879,3350823),(882,436899746289336328),(883,1771072099553237975048),(885,3547433),(886,213861052039244),(887,216060075294796),(888,217707194990636),(889,37480242601799905253621788),(890,222105241501740),(891,224854020571180),(892,222657145061452),(893,3416373),(894,30528992813381748808515604),(896,8560226109437932347527),(897,7674777890300112208007),(898,6004316229888901275515296751599620),(899,6003848288856504240121924827627524),(900,70126110207819738898301060),(901,1720444884831576111),(902,4422080338314117699579800034803847),(908,3547457),(909,3187015),(912,139103052759068),(913,3318085),(915,3219805),(917,3252551),(918,3318087),(922,3023177),(923,3481929),(924,2941257),(926,124826092304153396034289690),(928,486442092244631600),(931,3318097),(932,1387163114612752404),(933,107605761626495690282967060),(935,2941269),(936,1535796200598184028),(938,3514709),(940,31133566489239492302766102),(942,3449175),(944,3514711),(946,13134568224770857803817),(947,959377234770149510),(949,959382732597141638),(952,9335065928324669931654),(957,2891897),(958,16912711733),(960,1337628469735735332),(961,1148541615004664012),(962,140202833862860),(964,15385147562959034818628),(965,3449189),(966,3481957),(969,2941225),(971,4686022490507923087433),(972,3481959),(976,3285357),(977,37480722248671019093557292),(979,140754468700371),(980,14905536726140107472942),(985,9482747975546707083364),(986,136904701681848),(989,1860053722890649650),(990,1153060607929000084),(991,4464494916890578559005),(994,3022969),(995,1139534415078768788),(999,4612140922126490279944),(1000,9445881522749001416890),(1001,119998505593084561550655492),(1004,180871340670984),(1005,9371972920119111884869),(1009,4685968442363652587568),(1010,2080831),(1027,140204713124045),(1116,12618036868861838114889),(1117,12618036870511105556559),(1118,76473782579684614331105333),(1119,1474685),(1120,2892057),(1121,828761848581169285),(1123,1540282755446382614),(1124,14021056788617746849869),(1125,1720444882952806462),(1126,69823140833611887920095368),(1127,110511187443849),(1128,3416421),(1129,3023205),(1130,1661887642906165284),(1131,3468379737509561810952),(1132,3800466176181677662233),(1133,108313439240333),(1134,1540284404713701401),(1135,1148536116574019782),(1136,3383639),(1137,2810185),(1138,3416445),(1139,3121505),(1140,4612235516962065334364),(1141,4612235513113774637133),(1142,138000857333908),(1143,1071984270166614182),(1144,1720444884832018494),(1145,8120680465),(1146,1153061708313116883),(1147,423386199433093140),(1148,1265563178176757782),(1149,1540282755446104086),(1150,959353042293014660),(1151,9371909852130196578344),(1152,5192923331458787924176897119510676),(1153,1148557009039925468),(1154,1531274456680013844),(1155,1148541614467727510),(1156,9335097462319832473764),(1157,3383679),(1158,959382182505652371),(1159,4686036004055449993264),(1160,4686036004056188289104),(1161,1612349146651205702),(1162,69827109249049),(1163,990909030104211609),(1164,1153058407294894249),(1165,279249566853939220),(1166,140754603188444),(1167,2892119),(1168,4686022494356415168604),(1169,210562987049040),(1170,140204712927452),(1171,1148557009912512744),(1172,8191322753158112985223),(1173,1603350193733673028),(1174,13134536690778379984932),(1175,3416405),(1176,2892117),(1177,8707894651363880632489),(1178,3448953),(1179,1544788004811014224),(1180,74357498236005668642955430),(1181,3514721),(1182,2892097),(1183,1724931989905834064),(1184,1873550777609060432),(1185,1040449725517078678),(1186,3449173),(1187,115465033918161135642271766),(1188,1121531560635859113),(1189,29319919527918515213860884),(1190,1013427028241260745),(1191,140754603188460),(1192,8302003219252859027591),(1193,1153058407294869673),(1194,572017632124321840),(1195,837769048171552933),(1196,135802035544212),(1197,990909029768831124),(1198,1139548159443837069),(1199,139104999932013),(1200,111234163051921926785728560),(1201,4686036005155565453360),(1202,84122639433780),(1203,1603349094087557156),(1204,226505905651792),(1205,3320765255823988736044),(1206,140754200223928),(1207,101167217672339),(1208,117110337872019),(1209,959366236432547972),(1210,968384434159108228),(1211,120960709206164),(1212,228704928890960),(1213,21476401200),(1214,1139527817807241364),(1215,121510330744989),(1216,69825498693649),(1217,436900846270660656),(1218,101715093651496),(1219,1044947826982305928),(1220,1391662868097286164),(1221,1535756613347213332),(1222,25692699239112873404039188),(1223,2924885),(1224,30528992889958886600376340),(1225,1108007568553975958),(1226,841869352861222924863956205588),(1227,69827377684528),(1228,3579082728199984545812),(1229,1148557009912398008),(1230,9445854497302006636713),(1231,1139534415078654100),(1232,140754468700269),(1233,3449209),(1234,8120680496),(1235,544986138151632916),(1236,544982289659494420),(1237,3383655),(1238,1720444882952871998),(1239,9335052421375286984858),(1240,140754468946013),(1241,139103053660317),(1242,1531270607113969684),(1243,544986138285875220),(1244,140204712927445),(1245,70126220762169645747732615),(1246,7674552683927042113669),(1247,1153060609606819997),(1248,981901830849675412),(1249,564564738657337360201624461447),(1250,1387176308752285716),(1251,572025879065509936),(1252,968358042658717828),(1253,117112149426308),(1254,3121529),(1255,117110136283270),(1256,1927609368179417180),(1257,959379434061930644),(1258,436899747228958790),(1259,3579091736498281168918),(1260,959350843269759108),(1261,117108257235078),(1262,7416311777694326096017),(1263,2693503884329522348057),(1264,136901614051380),(1265,136901613223960),(1266,1603340847750471748),(1267,8560320698775009566884),(1268,83023128215684),(1269,3137879),(1270,12544240880419607224340),(1271,21475876912),(1272,3449161),(1273,3579091732649990455304),(1274,3579091732649990471688),(1275,9445881522749001547998),(1277,1067469673342738564),(1278,9298203974172413624516),(1279,3449129),(1280,3984933591627522580497),(1281,180876173099088),(1282,436900845800964164),(1284,12618144956902162448454),(1285,1535771458297954312),(1286,9335097462319832735940),(1287,9335097462319832735908),(1288,1720444882952634419),(1289,28186763312),(1290,140754200363223),(1291,13134545706772720951337),(1292,4686022487209388245054),(1293,69827176439888),(1294,15385071001765033975876),(1295,4685909894469455069254),(1296,101167217746067),(1297,103367843513969610435764303),(1298,10920927384338698674214),(1299,3579091739247999860806),(1300,1711437685778645084),(1301,9335160511064878760114),(1302,12544222866021097578525),(1303,193520556818505),(1304,101716101103669),(1305,140754200363239),(1306,9408961004756541432034),(1307,15301845101),(1308,193520556802121),(1309,85768417288277),(1310,21475344425),(1311,109413085282471),(1312,38386973832974678278848541),(1313,3514697),(1314,2695465),(1315,15200572027033648439366),(1316,12101424440460527869977),(1317,193520556818449),(1318,12544240884268099321929),(1319,3394583752915957219336),(1320,37783433354950489835978772),(1321,4706086072895540145821421006397460),(1322,218254266122244),(1323,187468410421256),(1324,1711436586065633372),(1325,8560320698775009263749),(1326,8560329699926614810820),(1327,9445872497403442266260),(1328,213856219611140),(1329,71335183677961894102401192),(1330,12101392913613734617113),(1331,12819218605),(1332,153941761531924),(1333,125357748035653),(1334,15385147574503101579341),(1335,1531305793096949828),(1336,99517815898244),(1337,1040433780048076967),(1338,136904701452472),(1339,1477234008990990344),(1340,12101501001654193168409),(1341,1477234008990990404),(1342,1771072098453726330888),(1343,141304224751742),(1344,9408965512754617892927),(1345,1711436585126035539),(1346,1612345298024325127),(1347,217709342736460),(1348,887310293809660038),(1349,1261048029516038149),(1350,2924873),(1351,11363577184513824161817),(1352,1333121018595975206),(1353,7416419872882147139732),(1354,1585320401457291293),(1355,15975263202941212065817),(1356,25692699261640218597556232),(1357,1261048031395127301),(1358,3394583760612538630164),(1359,9076838540031285583911),(1360,1720444885033402462),(1361,1278005),(1362,139103053717710),(1363,1148549312122708154),(1364,1474589),(1365,9187383865151929393300),(1366,1121531562716209305),(1367,4686022494357153366064),(1368,2693440830086247030804),(1369,120960574455877),(1370,202326045212720),(1371,32644723813277031559643172),(1372,118211795779732),(1373,9076843046387410083975),(1374,1603340847750209572),(1375,7859141737249454235781),(1376,10920801280799883444249),(1377,1612349146651058246),(1378,15237506057473788264470),(1379,85767611424789),(1381,1720444884832018526),(1382,12544348966810663755796),(1383,3137895),(1384,1121523316177813670),(1385,77077544414117043620905126),(1386,3121509),(1387,9076811512392852299974),(1388,1108009218089869510),(1389,1108003719121903763),(1390,107606942186582415551791124),(1391,2810153),(1392,9445746390018416705693),(1393,1121531562515046584),(1394,101167217672229),(1395,139654017376430),(1396,32644723813290777401393160),(1397,38387490413869084560539692),(1398,1121531562649264312),(1399,14362534021),(1400,226506777952304),(1401,196270208417840),(1402,1612356293946564678),(1403,9445872500153832251552),(1404,1535786853340037188),(1405,881490688558527355139562184772),(1406,9445746396066401747101),(1407,828761848245624985),(1408,486428896494166033),(1409,841876607301395186338562195524),(1410,3088727),(1411,544987237797478422),(1412,544987237797502998),(1413,881479806750528373025441333284),(1414,9076843046387409870919),(1415,105014636109975),(1416,1035944471051493460),(1417,959382182505652377),(1418,124806919266468),(1419,1477220814515544081),(1420,1022418282630906004),(1421,968391031027835033),(1422,1153060607928934560),(1423,1148541614467629206),(1424,8449626707038779580580),(1425,12101424440460393652241),(1426,8449437547608159715461),(1427,1612349146651205670),(1428,8560329696077853819015),(1429,1657394489109307440),(1430,207265190248496),(1431,8117310574342186369157),(1432,1612345298226036774),(1433,13208332683068834390054),(1434,139104060407931),(1435,66498779297098099254927508),(1436,210015244755031),(1437,8523817008),(1438,1278077),(1439,2064540),(1440,138553901416550),(1441,138551888150600),(1442,125355601207437),(1443,544994933439070225),(1444,990909030103941189),(1445,9408979025202096210092),(1446,1720444882952527919),(1447,564567155623429272985993978004),(1448,15385147566807594008612),(1449,3136320334185749331972),(1450,1477234008990973960),(1451,3579051200253008257049),(1452,1950085029682249736),(1453,69826371108912),(1454,126037305911851280644087881),(1455,130307430383781),(1456,9150400304462475493524),(1457,9445872512250003521717),(1458,31131979875570177766735876),(1459,9445881522749001416894),(1460,202326179414064),(1461,202326180470832),(1462,1720444883154198590),(1463,224306882363473),(1464,139104060407987),(1465,1148536116574019785),(1466,1261023840260128773),(1467,193520556802139),(1468,9445881521099733065823),(1469,3023129),(1470,9798975495),(1471,1841985993033531396),(1472,1842126184926879752),(1473,564567156693471051243937071261),(1474,544961945942654984),(1475,1585336894333083677),(1476,1585336894333083733),(1478,9445881522747390746814),(1479,140754467790941),(1480,1026932878649893029),(1481,193520556793941),(1482,153937332346899),(1483,130307430523052),(1484,38386973864503724162400276),(1485,1148540514956067020),(1486,1040453574143418569),(1487,1139527817807634633),(1488,1333140809469730852),(1489,25390246441303524251942918),(1490,29059178544),(1491,990909030104211613),(1492,1139527817807437981),(1493,12101519022649973981192),(1494,1720497661725851710),(1495,23690469424),(1496,1823973793681547270),(1497,1612358492500041798),(1498,193520556802127),(1499,911213333151293993680575471624),(1500,21475229743),(1501,99135643833552435346219033),(1502,62871559003799854209179781),(1503,1531345375045763092),(1504,193520556802125),(1505,1788082989398564889),(1506,1585335794821406800),(1507,9408965508355497582782),(1508,15385147562959034818596),(1509,70125962683406745123029128),(1510,15385147562958699274317),(1512,544983389372227609),(1513,563016480653590596),(1514,544994935452770340),(1515,841829755485587614731245502468),(1516,562163585951735069095566423387526620299268),(1517,13209454080476299665487),(1518,66522131365896),(1519,66522131382280),(1520,11953868506667541897220),(1521,1603340847884836932),(1522,1603336998922854436),(1523,2515249074903823188992562502352900),(1524,210015244501051),(1525,107606942186589563183054925),(1526,66522131382292),(1527,9076870067985376272585),(1528,1612345298225651719),(1529,990910129817288852),(1530,1603406269162233892),(1531,881490688558824548731148017732),(1532,945892588104301574292467490895),(1533,25389988096791959916683270),(1534,13134644785966200946724),(1535,77380661434351023514378446),(1536,631425591586668718407550746814),(1537,10920927381589449711621),(1538,1040449725718405270),(1539,169876224393236),(1540,1603372184301772868),(1542,1720444884026376251),(1543,871594416043331936725246484505),(1544,1044945627757215825),(1545,84627943580750642961260569),(1546,8560293666731079549064),(1547,96724396308848297212452889),(1548,8412674679794329354372),(1549,194065480204296),(1550,222105241526313),(1551,175930383663151),(1552,11806479206610792710192),(1553,69826371133488),(1554,9076798001594171441302),(1555,89471357796387604540751878),(1556,1139540462862188716),(1557,13245091034087286947865),(1558,12101519016052702380037),(1559,139105066926284),(1560,8560329699926614810760),(1561,70126110207819738898407560),(1562,9076798001593969737874),(1563,1477288984572379144),(1564,1824027674583752780),(1565,140204713124076),(1566,1661881595122647120),(1567,1657393389127729200),(1568,1585335794821480533),(1569,9076798001593969074199),(1570,3579091732646768836616),(1571,138544975421525),(1572,981902929958609095),(1573,1044949476249747589),(1574,70126110207823587592184006),(1575,139644889735209),(1576,8412665656650008526989),(1577,1589821251701587988),(1578,3579091739247865643028),(1579,7674750867053080666247),(1580,75264192551169895716790429),(1581,139654017458350),(1582,66526963810396),(1583,66526963794000),(1584,13209309965288424849455),(1585,14646949005897947717636),(1586,1108007568553951303),(1587,1067478469435760772),(1588,12027664488512367419431),(1589,1607835650211070020),(1590,140202431144134),(1591,881501563282706316697627066372),(1592,12544240884268098854917),(1593,1076486768202145926),(1594,3088737),(1595,815249400431616153),(1596,9445746397715132653728),(1597,1724945734069534770),(1598,4686036004056188305456),(1599,1139547611433017528),(1600,7416419867933875011729),(1601,905307647540011140),(1602,7416419879479216906373),(1603,233653603532848),(1604,31133418946813199999639560),(1605,1540298698834763798),(1606,1589822351347433494),(1607,3579091739247999860758),(1608,1603411766250586180),(1609,66526963810377),(1610,6789217058628868120709),(1611,1657384043010195473),(1612,436899747228958742),(1613,59380138213393),(1614,609136020496080754009288392838),(1615,9187514494832574906515),(1616,1612345298024783945),(1617,1720444883556876350),(1618,210015244574817),(1619,495449291499372592),(1620,828750302635262087),(1622,8376949631491195938415345142317100),(1623,1153058409375654072),(1624,707149264137109638),(1625,86321931657350),(1627,572010484829126678),(1628,1121526065091354820),(1629,1108003720128938134),(1630,99516339626118),(1631,1121527164602982497),(1632,1842020078028251140),(1633,6936816844380297962602180143947780),(1634,120960574963781),(1635,120960709206212),(1636,1148557009912316094),(1637,31133566480230643780583444),(1638,1031445275242807497),(1639,202324166164528),(1640,1153060608667295957),(1641,32644723813297375276466196),(1642,12544240884268099248148),(1643,1603340847884836900),(1644,563003285842878486),(1645,572025880273862718),(1646,83021248274452),(1647,2924665),(1648,120960574963845),(1649,544986138151632964),(1650,12987079838376353505309),(1651,990909029500035205),(1652,544983389171138582),(1653,9408884439714182586569),(1654,1031425481885687956),(1655,1031423831812808852),(1656,8302025743298712903840),(1657,8781695141208057897161),(1658,1040449725517054102),(1659,70126147096801536703266948),(1660,9445872502353392214173),(1661,1031441426750709908),(1662,8560329699926145007752),(1663,1139548160517644445),(1664,8707908163812835532964),(1665,1121531560635736217),(1666,14093884481149256319025),(1667,1139548161390157981),(1668,9445746397715132317841),(1669,1108003719927685270),(1670,1121518367436087446),(1671,1121495824964198548),(1672,140754200355017),(1673,117112082899092),(1674,1148544913002610895),(1675,9408960992110882447510),(1676,187473242849353),(1677,175926021529617),(1678,140754200355045),(1679,1013427027905642644),(1680,140754603155688),(1681,140204444549345),(1682,1108007568553951367),(1683,130307430326444),(1685,1121518367436087431),(1686,4058770140507771895876),(1687,77380661420850670529659086),(1688,569512266319569475458969960583),(1689,1139528917520589001),(1690,1139527817807241369),(1691,1139528917520195737),(1692,8560329692229227577479),(1693,138003609215111),(1694,8302034753246612496544),(1695,8449622213886123122823),(1696,1031445275242733716),(1697,8449599694788474871961),(1698,120960574455955),(1699,16913375373),(1700,1031441426146336915),(1701,1044962122512498852),(1702,1139534415481462938),(1703,1153060607123661005),(1704,7674750867053080682629),(1705,202317522083857),(1706,1108007568822427783),(1707,1121531562649125033),(1708,202317522141225),(1709,1040449724912705683),(1710,193529012559952),(1711,4685968444013859700798),(1712,9187519006129790722216),(1713,990910129816969369),(1714,8560320691627848442054),(1715,64987400661665223802036359),(1716,193520556802135),(1717,609136020754357694537387278470),(1718,990910129817165977),(1719,1031445275377049801),(1720,1333157302144147464),(1721,1108007568822427798),(1722,7416419867933875028103),(1723,572013783833624617),(1724,140204713124024),(1725,8458606640825314068308624958464037),(1726,1139534415078768836),(1727,7859141737249454194841),(1728,887310291930628229),(1729,1787985130246430726),(1731,139654017433777),(1732,1031427131354554537),(1733,119696644189960585003851861),(1734,125359158239381),(1735,9408911461862038323398),(1736,1837528577726980174),(1737,108209708004949294739423238),(1738,1842018980395655174),(1739,1013429776953229513),(1740,123709689569481),(1741,12027736547755672788998),(1742,13134536697925339783204),(1743,12818784304),(1744,1603411766250586148),(1745,4685909894469320687636),(1746,1261030437329993745),(1747,9335065929424987136153),(1748,1031442526463664276),(1749,13578389044424063328273),(1750,1153058408234393753),(1751,1153061705090981983),(1752,1720497661725851751),(1753,1148554809748234424),(1754,1153058410314768537),(1755,9187523500931043066009),(1756,12544348973408069525524),(1757,1076477972109123718),(1758,4990047236500344315685013342699654),(1759,74357498236005667703169159),(1760,8560320698774741164228),(1761,193520556744781),(1762,1153060609606721693),(1763,7416352313939464470676),(1764,1153045214430617760),(1765,105181121517887267174752284),(1766,1139534415213011092),(1767,1616862093402497118),(1768,8301940153461960220805),(1769,1878069770868924493),(1770,1837521980522930254),(1771,9445872501803636400285),(1772,881490688558153507986609709097),(1773,42540427614359049825862208332602187817),(1774,8744783632610385698964),(1775,77380587534779236272545940),(1776,11363649242107861958661),(1777,9408979023553500029150),(1778,4624934149143186556485144841265300),(1779,1153060609606770845),(1780,140754468692125),(1781,11363649242107862130708),(1782,1153058408100176025),(1783,29319882602901320300142598),(1785,56494238584414953737772551930726752262),(1786,1540278906014343187),(1787,12618036865012607426579),(1788,14093884496543895789647),(1789,13208364209366677250121),(1790,139103322218702),(1791,77380587534781985051615380),(1792,12617996332616565071891),(1793,255042852133805447216663412740),(1794,465523393665058907057361380230751223595012),(1795,12618036865013211799574),(1796,1603336998251765833),(1797,462804790228361884578406481622531705978884),(1798,13503584176538181550119),(1799,15717068780756244143063044),(1800,6678482550991350866070),(1801,1333091881000968200),(1802,7932928713543084351635),(1803,959367887847833753),(1804,139652338819167),(1805,9408979025203304448222),(1806,1139548160517742749),(1807,202315508604967),(1808,126041880375618785197236244),(1809,4686022490508124471376),(1810,1697926886695206991),(1811,122060220211335),(1812,881443836964103230413219414052),(1813,1040455223679312073),(1814,1720444884026613847),(1815,1540281106178916377),(1816,30830486416546749686530052),(1817,123709689569425),(1818,1022438075987951764),(1819,153937466564616),(1820,193520556818509),(1821,136904768421990),(1822,92919001325584),(1823,1540314091997552722),(1824,191870819483724),(1825,307037240588872628475169177628),(1826,1819479540909793286),(1827,7261357683375770661288368354271236),(1828,75263048690887397167366297),(1829,21761550277852453192908804),(1830,21762140573662811898560516),(1831,2140029502325107515398),(1833,1657385142522028080),(1834,3579078225700204462100),(1835,136905774579814),(1836,12101501009351378804804),(1837,8191322730618124664967),(1838,12618144951404268740681),(1840,8560329705974398263431),(1841,15717068780757343856017412),(1842,1783478785128718412),(1843,222854899623056136557652131844),(1844,990909029500002437),(1845,1540300897388216345),(1846,10920927384338698674184),(1847,9076870068535266394247),(1848,30830929165428868883472390),(1849,66526963793937),(1850,10330559516384411435016),(1851,1121522215726686392),(1852,75264118773201901591314632),(1853,37782953658532082909397038),(1854,1153058409174081720),(1855,12101528030949210136644),(1856,9445881521099197178046),(1857,1139534415213011140),(1858,1139534415213011077),(1859,195719848542253),(1860,27447959598),(1861,4612091385279905480750),(1862,161082346160172),(1863,1711436585126027349),(1864,7261914759720098289922675789340742),(1865,423386198426460168),(1866,135802035544228),(1867,10920801280799883427865),(1869,201764276387884),(1870,33551491928951996283306028),(1871,33249260523574189116170278),(1872,572013784035156041),(1873,15237474523479968129046),(1874,563005485268770889),(1875,162179173105668),(1876,886396201584064465941450244100),(1877,193528878342217),(1878,1914089222039158852),(1879,12987079838376689066057),(1880,572025879065829446),(1881,32644723813294625893433412),(1882,4021845121114304888878),(1883,1333121018059104264),(1884,10330559500991047294984),(1886,13208332683068834127879),(1887,210015244632123),(1888,14942047361034562379782),(1889,12101424440460393652249),(1890,8302034753246343725201),(1891,202317387923497),(1892,1787976886391980036),(1893,1711436585126060123),(1894,1837662170403053662),(1895,3320765255823988760622),(1896,1720444885033345118),(1897,4612231010613927256137),(1898,1837662168523980890),(1899,145689183371308),(1900,1657385142253649997),(1901,1585320400853270605),(1903,1697925787183595597),(1904,631425591586668726654827495646),(1905,222109872152620),(1906,115465624213971494951764030),(1908,1612356293946564646),(1909,14094924830806597419046),(1910,33551012273072582468943916),(1911,15052980065543490486348),(1912,1612345298024652847),(1913,905332389907071057),(1914,202315508613165),(1915,21475344401),(1918,807226369888206533188024401961),(1920,140204711870492),(1923,8458675966978782049625494228820016),(1925,66526292156436),(1926,9408979023552627589310),(1928,1261045830492782597),(1929,123323420545420914487631943),(1930,1012738319093439253095324467204),(1931,77380587521246997182128276),(1932,202317387923473),(1933,115465033918169381509677135),(1935,123615321566895229081010180),(1936,227057674960983),(1937,7139660749573321725711879493967878),(1939,1261055727171215367),(1940,217711691284524),(1941,9076843046387410583591),(1944,1333091880732368901),(1946,123324527485173324740878398),(1948,63473212971787544124152450113423786012),(1949,562167573412603534570866997347470645829638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30741de81d3018d 0x1acc35c86ed0d1e 0x30c1c280fb1c1e 0x1094165830905b2) (w 0x2f4420689b7149a 0x1bac38c81ef0142 0x374c472892f0f9a 0x1f0447080030f86)) (q (w 0xa3a061c1e90c26 0x39c414081ab0596 0x238437c812f0892 0x1034272800508be) (w 0x1bac38c80a117a2 0x1f0c6e988d10f9a 0x30c0f486130f82 0x1600183010612))) (q (q (w 0x112477e82cb1839 0x1cac52a81311d7a 0x142728a870df2 0x1bac20683090602) (w 0xc3e18dd30f9a 0x184c3e089ab11c2 0x7a405080c308be 0x307417489a4800b)) (q (w 0x2ff40d582cb12d6 0x30422483bd0df2 0xa42063c45f11c2 0x14d207dc6b50db6) (w 0x10a406380fb09ca 0x2f440f7840d000a 0x234449787cd0dd6 0x1f0400187c31ba6)))) (q (q (q (w 0x7a405080c30c26 0x30e2c7853e800b 0x10a2002c2db0009 0x9bc77e40c78576) (w 0x3ee75e81310892 0x2952002c00510d9 0x1bac78080e501f6 0x1f044d588e10f9a)) (q (w 0xc2452684270d56 0xc1c2728a870e56 0x184c3e1892f084a 0x28426f8003081a) (w 0x3ee002886f03d2 0x3ea0f7c5ad1ab1 0x3ee0f480a109ce 0x219423c892510dd))) (q (q (w 0x1635580fb000a 0x2841378f071349 0x1f2434587c30006 0xe00281e90c26) (w 0x1600180a51015 0xa0c36e821103b1 0x244c2ad83370d22 0x14a44d587bb0a52)) (q (w 0x3ee07989a68143 0x163c30680cb0f85 0xef41dc83628197 0x17bc14287d08423) (w 0xa0e079880e8503 0x2a146c9428f909e 0xe1604a802e8523 0x11221dec697109d))))) (q (q (q (q (w 0x52c34984658072 0x119e20680e31982 0xe1a234cced10cd 0x1b1462f84670726) (w 0x6c3e088e10f9a 0x18343e1892f084a 0x203a299c9b7081a 0x6c272838708ce)) (q (w 0x1b143e1892f084a 0x18343e088e10f9a 0x137e26f89b7081a 0x14de13585930bb1) (w 0xc41e80cb08d1 0x1fda065c9b701ba 0x32c43644698116 0xc4c284de8197))) (q (q (w 0x1532065c0cb051a 0x7142c182a30bf2 0xbf4433885f107a 0x37400180cb060e) (w 0x24bc21282fb136e 0x32e206860d0f86 0xef226fc5771a95 0xb4437a40cb8196)) (q (w 0x119c1c34555858e 0x18be0cd8a928b37 0x18fe40b80f310a9 0x14ca353c0dd136d) (w 0x32a299c4d10996 0x24bc21380ed1e02 0x14cc20686130f86 0x20f2299c86f101e)))) (q (q (q (w 0xcc422446a98006 0xddc1948ce88d57 0x24940af85150246 0x21bc53580911526) (w 0xa9c17d840d10ca 0x1aa426a80cb01ba 0x14564db85330a62 0x338a35ac5290a79)) (q (w 0xa8228ac40d0a2a 0x19d435381c50502 0x20f4432898510ce 0x1454146800310de) (w 0x14cc06584c909aa 0x215c07988188503 0x25c04c85a68a2b 0xaf235bc18b0ca6))) (q (q (w 0x3dc33a88270336 0x109c264884f10ca 0xa0430987c3125e 0x13540658533081a) (w 0x3c423340cb90de 0x1b14470859a8503 0x3c2c3e687c101e2 0x1394065845f0c26)) (q (w 0x32c249880f057b 0x125415e446790da 0x32c233880f1e02 0x135443242bd89aa) (w 0x219c51b8c0888cf 0x33bc5358cef054a 0x20f40cd810f1526 0x18343e188d10006)))))) (q (q (q (q (q (w 0x12560018985104e 0x3aca299c1c509bd 0x12522cdc32f0a52 0x32c15e8467092e) (w 0x11e4492886c892b 0x125423380cb0d73 0x1b4e048815e892b 0x51a24ac495109d)) (q (w 0x66c413471d8256 0x1cfe16a84948e3f 0x1cfc43686750a3d 0xaf438f84790992) (w 0x1252065c0cb08ce 0x3862065c0cb05a6 0x32c43742bd8882 0x17d40e286b68197))) (q (q (w 0x10a2233c29f054a 0x10341408cc11e22 0x24ec222880f1e26 0x1f2c362892f11c2) (w 0x2c243e687c30f82 0x32c2068c5d0c1a 0x142402b8ef28503 0xc040d64495829a)) (q (w 0x10340d6832b1be6 0x6642b141ad8912 0x209c091884f1c22 0x1f2c49d8003107a) (w 0x31742458b090c1a 0x156a140c0cb0502 0x25ac0b682410b62 0xa5c3a4827d05a2)))) (q (q (q (w 0x1b246ca8429003a 0xedc5b78a551ce2 0x1b34127812f1b16 0x1f0c49787cd0d3e) (w 0xf43e5893b1356 0x18343e088e1088a 0x121c23d8b09081a 0x24bc0d68c5d0916)) (q (w 0x1114584803d0f86 0x103430687c111c2 0x760658c5d0502 0x203a0d6cac7101d) (w 0x9060658b090256 0x5ea140c3a306f1 0x24bc09f842705b6 0x5ee206860d0f86))) (q (q (w 0x66c0ac83f31c79 0x1b4c42f882706d6 0x108c7318013107a 0x125c01e813f01ba) (w 0x158e0918003130a 0x20f43698cef14d5 0x43c41346b78006 0x26142b184290d6e)) (q (w 0x125c0918003081a 0x1ffc27c800e8ac7 0x1ade03c808b010a 0x1f0c497856310c9) (w 0x238422287cb1486 0x2c24206860d0f82 0x15320bdc84f02f6 0x7144348b190aee))))) (q (q (q (q (w 0xbec42f8a6b065e 0x24bc4708425088a 0x103430687c30f82 0x48c00189850da6) (w 0x90458486a90d4e 0x11122b1c84f0196 0x1ae443246a78ec2 0x74120817b0ac6)) (q (w 0x5e406340cb8196 0x31e241840d0656 0x1bd200ec01d10c9 0x16ac6a9417b858e) (w 0x1fcc0cd89dc8483 0x1fc22b1c823107e 0x155235cc19b033e 0x12e4492473f84c2))) (q (q (w 0x1d1643688270e87 0x1d1238fc2d30e3d 0x7416a874585a6 0x16c42eb401d8196) (w 0x7600e886e8197 0x38e466083b7070d 0x134c07885091712 0x2742fa895c8e93)) (q (w 0x62c14f8467037e 0x2b2233c8c3054a 0x3d407282bb0d26 0x3961818e66815b) (w 0x1a4a07ac4e70039 0x197a15dc0e301e2 0xd41b347d18b6a 0x1f0447083310892)))) (q (q (q (w 0x81a3eac7cb1486 0x2ce2425c1e10aee 0x7430687c11216 0x25761ca836a918b) (w 0x109473181651e71 0xbb431580e5015a 0x242c3e1892f0ac2 0x111401e87cb1486)) (q (w 0x397458480c1118a 0x18343e088e1081a 0x2b607a813f003a 0xfc42b089670d6d) (w 0x57c009801913e6 0x339462e8e630846 0x242c3e188d1015a 0xf409187cb1276))) (q (q (w 0x4fc07a8b09088a 0x238420686a9054e 0x2b600e860d0f82 0xbb409780c71e71) (w 0x142401e80c79672 0x26dc214839906b6 0x242c3e1892f015a 0x103422287cb1276)) (q (w 0x2c2430687c111c2 0x31a056c01d01ea 0x2384222803d1216 0x10a41cc8b090f82) (w 0x18343e1892f081a 0x93c00e80dd136e 0x2b406e842906b6 0x1f2c49d87c3125e))))))) (q (q (q (q (q (q (w 0x238420680f5088a 0x217a056c60d0f82 0x48c35482a70da6 0x31e07a8b09015a) (w 0x198c1df8ca31ce1 0x242c2b082ed0c56 0x23842068445007a 0x74584860d0f82)) (q (w 0x3744db84290732 0x1f0c49780ad018e 0x2b6306840d01ea 0x2b400e8915101d) (w 0x2b2c31586f2815b 0x2b442740c7866a 0xa3431f89a8815b 0x1aa62da85d282cb))) (q (q (w 0x1ade79a806d12b9 0x371c42f82ed0e7e 0x1a44349819b0d4a 0x3e401e88270d0e) (w 0x111406e80e701ee 0x23844858a430852 0x1f2c0918719125e 0x2c243e687c30f82)) (q (w 0x74001840d0c1a 0x1b4e09f80f5015a 0x238449d82bf0851 0x1f0c3e087cb125e) (w 0x1b4c432860d1612 0xafe07a80ad081a 0xcec16885b902f5 0x3cd4036839506d6)))) (q (q (q (w 0xe04176873f0cc6 0x1a4c35287290ed2 0xf43438a610d22 0x3cc07380f701f2) (w 0x242c5218429088a 0x1f2c38c892f11c2 0x2c243e687c30f82 0x74001840d0c1a)) (q (w 0x13f446280f5015a 0xf43498f1280db 0x10a422280e701f2 0x1f2c49788e11276) (w 0x183458487c30f82 0x5ee07a80ad081a 0xafc0bd806d02c9 0x3ce2036c0ad081a))) (q (q (w 0xb4c0b2c39905da 0x1114485801d057f 0x103430687c111c2 0x5921c0c0ad01ea) (w 0x2b400e82d309fa 0x1f0447084451216 0x231407a840d0c1a 0x93c1c0416580da)) (q (w 0x11141ad87cb1276 0x103430687c111c2 0x1b4462838181ea 0x3b8c57586628da7) (w 0xcd41cc86f905a2 0x1b6c54347699e46 0x14a42418ef103b2 0xcd40638ca31dd6))))) (q (q (q (q (w 0x15f42c1886910ce 0x1114194803d06f6 0x1f0447089ab1216 0x103427e860d1612) (w 0x231407a801d0006 0x244036839905f6 0x1da2063c6d310be 0xf423d839917d2)) (q (w 0x242c49d844503b3 0x2c243e087cb11c2 0x1b4c06388650c1a 0x3d4056801d081a) (w 0x125442f40c780da 0x594432847b02f2 0x24ec09384450652 0x1f2c58486c511c2))) (q (q (w 0x203c30987cd0f82 0x1b417d8423018e 0x1cf2036c0f5081a 0x39479a85df031a) (w 0x109417e8e5d1e76 0xf46ca890b01ce 0x103421388e1088a 0x596348873e818f)) (q (w 0x21920c6c19b1b8d 0x31c42f818d18ba 0x37407b892f104e 0x26dc3e187c10246) (w 0x3d400e860d1612 0x2b403680fb101e 0x1a9435b406d881a 0x1a4434382ed0e7e)))) (q (q (q (w 0x10a407380f91b2a 0x2b400e82d50702 0x24bc3e68719014a 0x1f2c521890b0f86) (w 0x1f044708445007a 0x1b4584840d0c26 0x158a052c0f50006 0x37407380f902ca)) (q (w 0xafc09184290f7e 0x14056801d05aa 0x1f0c49787cd0e32 0x2384222803d1216) (w 0x2c2420686130f82 0xc05284fd01ea 0x1cfc2b140a580da 0x3dc07c8691018e))) (q (q (w 0x29421380dd01ce 0x48c00280ad003a 0x1f0c49787cd0e32 0x1f044708445007a) (w 0x1b4584840d0c26 0x6ea002c0f50006 0x1b5c052c2970446 0xc040bc8dd504fe)) (q (w 0x11ec2068e5d0606 0x740bd81d90846 0x24ec48587cd0d3e 0x1f0447084450f96) (w 0x1442180f51612 0x1b4056840d0c26 0x1442185050006 0x1b430987cb1276)))))) (q (q (q (q (q (w 0xd8a001c0f50006 0x43c3174005872a 0x15ec6de856c803b 0x15b4573856880db) (w 0x66c0ae40ad8af6 0x15446a3802e818f 0x3d634685d6805f 0x111207dc12d0d21)) (q (w 0x1d8449d88c70e92 0xe64379417b881a 0x33942458c52831b 0x19c3e741d9881a) (w 0x39421442bf8602 0xe0633b891885fb 0x3baa24ac6731239 0x1d7c3b087990fda))) (q (q (w 0x176c2938a528ac7 0x1d3c5d9462f8aba 0x1b4e2bd8cae8d6f 0xe3a3a4c1c11211) (w 0x3464526474f8806 0x1efe2d68af48ed3 0x21aa3e7c9090435 0x2c543e748c58006)) (q (w 0x81c10582471b12 0xa84654866e8f9f 0x2cf4087819b018e 0x1d6471d466f8882) (w 0x31c0b181230402 0x2cf40d3819b021e 0x31e436885f0cde 0x3ab2337c7511499)))) (q (q (q (w 0x293433787530bb6 0x31c462466f8b1e 0x2194244866e818f 0x1034436885f14d6) (w 0x19ba063c0c70a62 0x19be1808489081a 0x1d460428079001d 0x242610d828518ed)) (q (w 0x219a3b4c48b0ed1 0x2576063810f19de 0x21a40e8832f0c5d 0x1e44d5884b040e) (w 0x44c566800f0e9a 0x13e424b8cef01ba 0x219c4138581038a 0x20c2317c40d10be))) (q (q (w 0x2574317484b85b6 0x1a52317c0c7118a 0x1d442c08aad0bd6 0x31c31788a909f2) (w 0xc9c1bf40c7918a 0x7600e867c8c5f 0x91c619805303cd 0x161472482070542)) (q (w 0x340c30085ef0122 0xe241e4862e92bb 0x14a4434462f8e12 0x14641bf82fb1322) (w 0x17fc33e8601081a 0xbec1bf49a79096 0x14a445089910a32 0x22a445b88af03b2))))) (q (q (q (q (w 0x58406e89a7106e 0x18bc1ab8051053e 0x25740d381c30e12 0x18043108695003a) (w 0x2442f585ef0bfe 0x108406385851a06 0x76462840d0882 0x217c4348ea110c9)) (q (w 0x14663b48832818f 0x217c413876910c9 0x20e433986508d2b 0x14e24d3c4790916) (w 0x26a66fd83630b96 0x1d4c4d587370f1a 0xcbc4d38a4d0e9a 0x103418085190a52))) (q (q (w 0x2bfc2068694934f 0x26de15085ef18fe 0x29ac19786b70851 0x1ade206885f10d2) (w 0x26a24eec32f1765 0x1f6c4d4c529065e 0x1e3435b8e5710fe 0x1d343a989ab0e6e)) (q (w 0x18043288479084e 0x19e417a8c7f0bd2 0x78400746b7881a 0x27e62bd8aac8fb7) (w 0x18040634a07818e 0x146444e4a07940e 0x26ac39b878d1352 0xc04214874d0ea6)))) (q (q (q (w 0x1dd46b44519881a 0x21d42458427125e 0x37420685191052 0x228a28ccaff13f2) (w 0x17fc300887f134e 0x1adc50385190bd2 0x146657f89b701ba 0x219a4d3c7190f71)) (q (w 0x2a3434445198a32 0x26a6294832f0a7a 0x1b412580790411 0x31dc0ef85f90ad2) (w 0x21a42bd86951212 0x29ac43283ef1352 0x31fc206844110be 0x2bec4c78b0280db))) (q (q (w 0x263e4038b4a9213 0x14da4d4cc6b0a79 0x1e1c4688cad0f5e 0x24c64988eae8a6f) (w 0x69c03649b7949a 0x231400e8519037e 0x76443a49f992b2 0x2272503c87f1052)) (q (w 0x332c72b883303b2 0x17fc5038601081a 0x37408786b700da 0x14640df81a713f2) (w 0x2822036c8c5003a 0x219a28cceaf123e 0x7143e7406d80da 0x160427c87510d6f)))))))) (q (q (q (q (q (q (q (w 0x1b600e88c500da 0xbec3d68ccf06fd 0x2ecc2d689911356 0x13e644e88a30a52) (w 0x122c3cc8bb31065 0x10345048a1f0ebe 0x1dd41ee89608ea3 0x1d4c497837f0d16)) (q (w 0x122c4c8842705f6 0x1d4445888390a52 0x13e633c840d09f2 0x22ac44d8a411061) (w 0x96406e810f09f2 0xd5c0298209053e 0x70c384862f0652 0x18844ae8679034e))) (q (q (w 0x17a42f785ff0d6e 0x1614681809114ea 0x1104210801d00da 0x21a200ec8c5081a) (w 0xcbc036c86d1d62 0x13e6433885f10d2 0x80e0ef82750405 0x230c08387db0159)) (q (w 0x209c10182a5162a 0x203c15f82db0fea 0x15ec32b886d10be 0x219c46284f9003a) (w 0x381c0a08428815b 0x1e1c3c788e10eaa 0x14a4197853915d2 0x36cc2bd8a3710d2)))) (q (q (q (w 0x217c535886f101e 0x219c083c40d10da 0x2b600e88c5015a 0x28dc43483ef0b35) (w 0x21b442f8a6b10ca 0x187c2bd88670407 0x2b674a88c5015a 0x10a415d812d0d55)) (q (w 0x23841e28755070e 0x124c24087870f1e 0x41c51b869b0a7e 0xc04206886d101e) (w 0x13e638586a8820f 0x69c00e81071189 0x1d8a083c85f015a 0x41c4334145828a))) (q (q (w 0x124c2408bd8820f 0x4b406080f10f0e 0x1d64665853d1352 0x103440788690a52) (w 0x21b430081a70602 0x187c2bd82028b37 0x41c05688c50b36 0x2b6433885f003a)) (q (w 0x3a42083c0dd1211 0x1d343a989ab0e6e 0xcbc0838cd30852 0x19e436988690a52) (w 0x38ea083c301081a 0x21bc75088690af6 0x41e08388651af2 0x2082101c6011aad))))) (q (q (q (q (w 0x41c462459b9d42 0x2b6433885f015a 0x15342a5802b13f5 0x17ac2f782a1020f) (w 0x2b42c081c50c3e 0x335a056c8c50842 0xa8405081a70f0e 0x103406e80e301e2)) (q (w 0x22405f800e8143 0xc241bd8a5500fa 0x2944669853505f6 0xca419b83350142) (w 0x1b429486250b5a 0x21b4433886f146e 0x1614407886903d2 0x246433c840d003a))) (q (q (w 0xe0453a89490bde 0x3032036c8c5015a 0xc9c46640a198f6 0x92c6c38c5b0712) (w 0x78416183490ad6 0x19cc4ce438180fa 0x74407462f8bfe 0xa9414289568d37)) (q (w 0x370c77746ab853e 0x1dd445d8f151882 0x77c5e488690eb6 0x9d41058209034e) (w 0x37407180f10d56 0xb6463146b7881a 0x31046e183091cca 0x1e343ba8cd30a76)))) (q (q (q (w 0x29443a9892f0bb6 0x1fd404786b7084e 0x219c2448a371936 0x16140f4840d10da) (w 0x2b4036869b10ca 0xcd435f46b7918a 0x3baa35fc4d107c6 0xe0434888691c8a)) (q (w 0x1aac00782350062 0x10840d688c31442 0x37432b858503d2 0x134c0bd87ed0f36) (w 0x1c2607180f110ca 0x364a1c0c5850701 0x37541bc86df0652 0x14245ed82fb07ba))) (q (q (w 0x24bc3cc87730852 0x1b7e3ad875f11c2 0x1d340da8ee31959 0x1be418484291322) (w 0x121c36f8a231c0a 0x14a42068e5509a6 0x1f41c0886918aa 0x230c510800f0062)) (q (w 0x108443381d9104e 0x195c2c281e9081a 0x21bc384886509a6 0x1a6c35b85850c5e) (w 0x2314056801d00da 0x71474a8948803b 0x6d62ca8e7a80db 0x74462806d0159)))))) (q (q (q (q (q (w 0x129c25b838e803b 0xe0657c8424815b 0xe043aa85db13a1 0xbe234dc58f084a) (w 0x7442746b7934e 0x1b7e2ed8e28803b 0x1c261e287311cb1 0x21aa3a8cbf70849)) (q (w 0x76001801d0552 0x1f3e2ec83bb0ba5 0x27f23edc5850c31 0x7442748cd8646) (w 0x242675186ba803b 0x378a48fcaef1b01 0xe024abc5bd0c0a 0x24bc6bd43818602))) (q (q (w 0x103470387590eb6 0x14f23acc5290602 0x23442f384290526 0x98c3544293925e) (w 0x257616a801c8bcf 0xdec1bf83c906ad 0x26a66608386933b 0x1a6a4e8c5eb0a99)) (q (w 0x1ccc344469b8602 0x27ee07b81d893f3 0xd8a503c4d511ed 0x91c0f34a2391c6) (w 0x91e4ae886c83cf 0x62a4aec5b312d5 0x12044b54a419a8e 0x160430f4a538926)))) (q (q (q (w 0xfbc49b88b8951b 0x5645558468926f 0x22e42ed83c682b3 0x134c234c797065e) (w 0xfd42854a938b5a 0x2b1e52a825c9557 0x2462337c66f10bd 0x2b264078919855a)) (q (w 0x25aa30dc5810c35 0xcdc7014acd8366 0x2be632b867e95eb 0x396434483311be5) (w 0x9dc13a821a95f7 0x1bdc72a8ed49607 0x522584c40d05a2 0x4b435e875b08ca))) (q (q (w 0x10a40c6842688cb 0x2c662da8954831b 0x22ea5a5c273192d 0x375457a85af078e) (w 0xf1e206848708f6 0x23da45dc2ed1945 0x19e443248f789ce 0x2f3e12388c51717)) (q (w 0x23145e786730579 0x34144f74bd1848e 0x1c645e782ed196e 0x231c3b087ed0ec6) (w 0x98c6114bd997a2 0xb1c34886f50b6a 0x30260988bf785a2 0x7407c80e7179e))))) (q (q (q (q (w 0x1e8c2f34c0b97b2 0xf8c34986f70612 0x1eb4214850916de 0x121c656874d0ee6) (w 0x39545cc82d1058e 0x10341768131025e 0x2f3c123863d003a 0x3d45254b9997a2)) (q (w 0x2e625e7c3f504e6 0x19cc4378bd91816 0xbf25ccc8c5048e 0x1dd43b9892f078a) (w 0x103472a83ef0a12 0x10941f486f285fb 0x2f463a6873106c6 0x21a2234c5ad08d1))) (q (q (w 0xa3c5ecc2ad0da6 0x2314146840d08d2 0x302e273801d1732 0x1674619c5e90ca1) (w 0x203c15689190c3a 0x2e6412388c51816 0x167600e80f301ee 0x2a4c4628b9917b1)) (q (w 0x3292549c40d0b3a 0x48c46387610fda 0x2f3c3fb819902b2 0x2a4c41488790b5a) (w 0x231415689190da6 0x7407b80dd1732 0x3cc407859d09ce 0x2b2442f4159803a)))) (q (q (q (w 0x23dc5ec880e8b3b 0x231420684e708d2 0x23da369c1591732 0x2e64369859d02b2) (w 0x23443a84159918a 0x1d643ad8623125e 0x14a4180840d1c0e 0xa4c31187508b3b)) (q (w 0x391a149c92f11a2 0x1e5459989130b62 0xc04294859d0526 0x1b4e07c832f081a) (w 0x1e5434485cb1225 0x14a466982930e66 0x1b7414847518602 0x49c09686910f2a))) (q (q (w 0x14a42ce81b70526 0x3cc2068ccb0602 0x15ec4344293865e 0x1d422cece570c32) (w 0xab430d88670da6 0x1034437880f0bfe 0x186e2ce832f03d2 0x17fc43385810c31)) (q (w 0x167430d886f0526 0x91c462801d03d2 0x1f6a123c1591732 0x91c437885f0bfe) (w 0x5660ac8b99118a 0x91e2e8868d0a11 0x2632149c1a71329 0x109a2cec1af0602))))))) (q (q (q (q (q (q (w 0x16343b2461b9316 0x1a3623c84230caa 0x217a369c5790c31 0x1d6643487519a22) (w 0x109a1f8c3f11645 0x219a3edc40d1262 0x2d9a3fbc85f0afe 0x19a6318866907aa)) (q (w 0x78a48cc40d136d 0x1a2c72949319b76 0x26362f189909317 0x514463459d8b3a) (w 0xca40e88ad0828b 0x7cc36d8268932b 0xc042ce49b7984e 0x1e343a5459d835e))) (q (q (w 0x2a4e3ab87530d3e 0x164c593827d16c9 0x1d3454989ab0f76 0x26843a54ac98a52) (w 0x2d9e2bf86189667 0x2f9a476cb4511d9 0x2e2402c8b4587c6 0x52c64785091b86)) (q (w 0x1d8c36280f1081a 0x134c46388e10ee6 0x3e44c48de09733 0x5f60be8e709313) (w 0x3e4184898d1311 0x16d42d986de9313 0x1b7e5f486630cc2 0xb862a482e10a99)))) (q (q (q (w 0x263618b81cb0a99 0x15a25ecc04f0ad9 0x71c26f4c0b8b7e 0x242c77544df862e) (w 0x2e3c3a54c279356 0x1bec49788d1084e 0xc2434983c6971f 0x103429481af1322)) (q (w 0x86c5398c0a878f 0xc445064c0b8c0a 0x314e01e8e30941b 0x140a62dca11052d) (w 0x2a4c21345038996 0x298c114854a98bb 0x18cc256865298c7 0x30be6e48c2e98d7))) (q (q (w 0x1d5472c849d1be5 0x31de180840d1486 0xe3a63dca931155 0x180463d8e1b0b7a) (w 0x15e41a08f2a98f7 0x21fc1c785f11522 0x163461d864f1156 0x1d5c375860118f6)) (q (w 0x32ae688887498f7 0x11142648c7b09a6 0x31ee3a688e1081a 0x21da65acd1110fd) (w 0x163462e8ccb9a22 0x333e2068cb51876 0x315262ec40d18b9 0x3caa669c40d09a6))))) (q (q (q (q (w 0x334c43a8a910af2 0x31742c6864f0be2 0x109c3ab86eb0c02 0x333c6658329081a) (w 0x31ee206842718f6 0x23842228c53118d 0x386c2648a3d0e1e 0x32d433485bd05c6)) (q (w 0xed43008553081a 0x289456f8446918f 0x287c718803f007a 0x32ac50fc4d304de) (w 0xe3c1da88c71996 0x154c20680f901ce 0x1c1c45848c798f6 0x1c1c6d08c3a8e0f))) (q (q (w 0x6bc30d82c70bc6 0xb443a9878d0dd6 0x9fc4c484270eae 0x219c383c1af0c36) (w 0x2b2251eccd3081a 0x186c2d685df04fe 0x22740d787071312 0x10342138a3d1136)) (q (w 0x75c7258b58947b 0x335c55b8c9b0f22 0x9bc4378c3b0b1a 0x39c07c88690a52) (w 0x2b2643281af01e6 0x9bc56fc5ad1845 0x219463dc86918a7 0x28f44338ac9199f)))) (q (q (q (w 0x11e425684c1118e 0x332c4d08c5c895b 0x24c3d78b68918f 0x228c1378579171e) (w 0x16342f8863110fe 0x10342f8c6550ca2 0x5f45044a3d9996 0x1b8c3ad87af04ca)) (q (w 0x1034243847b171e 0x2b262c681af0aa6 0x195456486d310e9 0x28f46658ac98c02) (w 0xf1a463c4ad118e 0x1e1c0eb87bb04fe 0x9bc2948cd7156e 0x188c31888a31162))) (q (q (w 0x103432a86510b1a 0xf1e2068707035e 0x28f61e3891d1155 0x9945048acb02f9) (w 0x1b8c3ad87af0fce 0x134c243847b171e 0x174a0bec1af081a 0x16b45c78b698f5e)) (q (w 0x31740be889d04de 0x1954328858d0c46 0x188c557417d881a 0x2abe32a86510b1a) (w 0x5f444d8c531149 0x231e25688c7147a 0x99251ec91d1969 0x31766ca86eb11c2)))))) (q (q (q (q (q (w 0x1a346ea87910f0e 0x134c55785b3143e 0x6bc07380f9081a 0x30f42eb4aaf84de) (w 0x9bc50f83e30b66 0x2abc6554a1f89a6 0x28f62a98ccb147a 0x2abe328863110dd)) (q (w 0x231c51e8ccf095a 0x163454944ad895a 0x231e16988391876 0x231c51ec2d31061) (w 0x109c23c85f0918f 0x20c22f8c40d118e 0x17c4516c89b145a 0x20ba2f8c40d118e))) (q (q (w 0x32ae6698c3d85a6 0x332c65584791591 0xf1a2f8c4ad0be2 0x231c2138a2d08f2) (w 0x11e40be43c7881a 0x20c20bec3c71956 0xf1c0be889b13f6 0x209a0bec4ad0be2)) (q (w 0x12b40be83c781ee 0x12b625c8aae82fb 0x16cc36e874707ed 0x76c213839500ca) (w 0x3b1c54881f30ba6 0x1ebc2328a930d52 0x19545c7858d0dc6 0xfde0d7826f081a)))) (q (q (q (w 0x19545c7858d16d1 0x1196137840d0b5a 0x66c3288af7185d 0xfdc354c81b0be3) (w 0x12e427e846510f2 0x5f43a88867095a 0x12b6169882887ef 0x2aba369c6010da6)) (q (w 0x1b4c206870708f2 0x2d94419470790ce 0x1bac2c98a9105a6 0x1d5c549827f04fa) (w 0x6bc213861b1312 0x119416988328c37 0x219c206861b08f2 0xfde1fb87070da6))) (q (q (w 0x12e443f85f11041 0x12e41fb80f3123a 0x1aa443c446582fa 0x2bcc66b45f18972) (w 0x188c13e80a08c37 0x164c3268b651dc6 0x75c348861b0b1a 0x9bc29485ad1d3e)) (q (w 0x1d442f88867035e 0x3e420684b908ca 0x5f41fb80f301ce 0x20f41fb80f7104e) (w 0xb44656870e8143 0x11ec26989ef05da 0x1034669817d890e 0x1a442aa427d84de))))) (q (q (q (q (w 0x29fc13e886487ef 0x99213ec0a10cf2 0x992232c6e30eb6 0x1fbc3f486eb0eba) (w 0x1aa62da895c8be3 0x1b4e137840d02f9 0x10343698adf143d 0x2e2c13780e701f2)) (q (w 0x28413e8a7f10ce 0x9f60cc8c808143 0x21ba050c0a11079 0x28442f857f1a42) (w 0x1304326470794fe 0x19cc69047478b3e 0x194423c8cd28ea3 0x217c2bf86190bd2))) (q (q (w 0x4b402c8144918f 0x17a43908650828b 0x158c222472185a6 0x18622b1c1d7066e) (w 0x217c463857f0e42 0x1d62390c0a10e0e 0x231e41e826f15be 0x14941ee87e50fc5)) (q (w 0x209c2d684b90336 0x9bc32b88650eb2 0x139c2bf8621055e 0x217c41e88c701ee) (w 0x1c8638380a10e42 0x2dbc3bc852b0ba9 0x2c2472a8c550f3e 0x1034175868f0dee)))) (q (q (q (w 0xb1c16884d30c7a 0x32fc2d58c228bab 0x134c6bb879f90d2 0x375462a48c784de) (w 0xbac2ea86f70b66 0x103416882c7118e 0x175613784d30a62 0x20f2463c6f71da9)) (q (w 0x175633c88650baa 0x1a442aa85b51845 0x257613780e701f2 0x9bc26985630f3d) (w 0x21a22b1c40d12ba 0x1e7e2d585ad197e 0x21942ea85631079 0x28438387210cf2))) (q (q (w 0x384c77140a1909e 0x4b40a082f90d22 0x3c45cc87170dd2 0x9bc31e817b01c6) (w 0x26c4482417b89a6 0x30ea2b1c7af125e 0x158c2eac5d90b1a 0x10342ce88ab0c62)) (q (w 0x24c22b1c3ef04de 0x10a417d82e10012 0x16ac6ac87af125e 0x158c2b9852d197e) (w 0xd6420684410c02 0x24ec127456387de 0xb443d147078f6e 0x24dc2d7848708f6))))))))) (q (q (q (q (q (q (q (q (w 0x1c86206859d0c7a 0x16343908c3b1161 0x158c38385d90bae 0x76a2b1c3ef04de) (w 0x7cc70f805d1d4e 0x31dc37487b71522 0x39c07c88ab035e 0x1752374c26f07de)) (q (w 0x1ba412787790d16 0x17562a9826f07de 0x108c24e8e591bdd 0x27c449d8501120b) (w 0x16ac6ac87b10f6e 0x17561f785d5197e 0xcbc45c84231445 0x24c61f7840d126e))) (q (q (w 0x158e2b185d510d2 0x16ac17186b71ab1 0xaf42ff8e1b1992 0x158c13783ef0992) (w 0x10341808afa857b 0x27c43ba892f07de 0x379c1c745638eee 0x211465f87470b7a)) (q (w 0x208c318824f0ac6 0x24da1e9c3ef07a6 0x10341e988471362 0xaf442684d50c62) (w 0xf4e1578cae857b 0x158e206859d10cd 0x158a2eac63b14f9 0x1d0c43245639a3a)))) (q (q (q (w 0xaf44378aa30c77 0x1f6c137817c857b 0x9bc611417d881a 0x24de27384688fb7) (w 0x15cc1e9495d913a 0x2b440e88ac087a7 0x2a643ab83290dd6 0x21a24c4c06b0852)) (q (w 0x66c28f84c908d2 0x287e49b886893f7 0x158e15e840d0ac6 0x3aba369c6d31231) (w 0x238c5044a23975e 0xe1c6ca8331093a 0x108c243847b0e12 0x1276137840d1446))) (q (q (w 0x164c2c8825d1e69 0x11143b28d9514aa 0x2384485878d08ca 0x10343a68753125e) (w 0x39c07c8301035e 0xf841e28a468e13 0x234434648e38656 0x158c24e88648d1b)) (q (w 0x387c0ed449d857a 0x1114348835f0dba 0x1ebc2328a9103e6 0x293434686e30eb6) (w 0x39c07c840d0e12 0x175a232c1af04de 0x139c232465b8cb6 0x158c15e83d30a2a))))) (q (q (q (q (w 0x119443343d38aa6 0x12e40cd851f0992 0x154c1e98d1d104e 0x12742b180f7057a) (w 0x103449b881a87a7 0x12e44fd446581e6 0xf4c2328827081a 0xaf42b180f7093a)) (q (w 0x1c1c6ac42bd907a 0x19e44518cbf0b56 0x1c842ec43d38ce6 0x22e43af868b1ca6) (w 0x38641f7826f081a 0x167445583d31162 0x228c1f7840d0882 0x29da1e9c6730cf2))) (q (q (w 0x132c072817900ba 0x2414212850109a2 0x1edc49789f11276 0xfbc20687af0f62) (w 0x32fc374417981ce 0x386449844658aa6 0x394c2d584651162 0x228c13783d302f2)) (q (w 0xf4e33986790882 0x9bc03585d51311 0x19e444d852d0ae6 0x38b40c644658b3a) (w 0x1eb4497890b078a 0x1d5a0c6c40d0f5e 0x2f4214805716b2 0x66404b82fb034e)))) (q (q (q (w 0x32e42a58a6318c6 0x354c1ee858d0ffa 0x5dc0c68d590ba6 0x15cc137863d081a) (w 0x5f444d8c3d0a5a 0x7b20c6c40d0b3a 0x1d6c375892f0526 0x139c22242938ec6)) (q (w 0x15a419481d10526 0x205c0c685ab0ace 0x18042b9852d08ca 0xf4c0be889b04de) (w 0x2574206859d0cf2 0xf4c33c840d02fa 0x1cc40d48c5c82fb 0x16cc3d183870e76))) (q (q (w 0x1764243847b120a 0x10340bc8a231ab2 0x1b4c1f7826f0c7a 0x16445798be482f3) (w 0x11141af8d58831b 0x1bac3ae868b03e6 0x38b43f787e90fd6 0x636137818d0de6)) (q (w 0x2f94149c8d31d8d 0x1582232c59107d2 0x6bc2aa86910be2 0x16d423286f30c56) (w 0x10343848a4d031a 0x6bc07380f90c7a 0x139c07b817911c6 0xf142d98af0831b)))))) (q (q (q (q (q (w 0x874531446587c2 0x174c1f4858d0f46 0x198a10ec26f1ab2 0x1eb4485849d85da) (w 0x9bc232863d043a 0x145602e80e4843b 0x23843758bd103e2 0xca40e884450ec6)) (q (w 0x8742d585670ad2 0x39c07b863d081a 0x14b4137846502f2 0xd7c6b88ad081ef) (w 0x1a2c2228d590652 0x1fa43f586eb0eba 0x8761378e2d0fde 0x11143b087ed0ac1))) (q (q (w 0x8742d585670652 0x15cc29680f70c56 0x1034234889d0c02 0x63427381791136) (w 0xaf433c83d302fa 0x5e617d82e081ef 0xbf20bec2630aa9 0x134c65b812f0262)) (q (w 0x210c1f78673109a 0x63607b82bd0cf2 0x3e40738c09196d 0x213442183ef031a) (w 0xaf433c867301ee 0x93a050c0a1109e 0x2d5207bc9ef127a 0x4c798818d948a)))) (q (q (q (w 0x9bc1f780f6843b 0xba46c1825c81ef 0xbf6050886a857b 0xeca1e9c5af1d39) (w 0xc4426084010132 0xdc15e44c18b3e 0xbe454881f305a2 0x6bc13787190dd6)) (q (w 0x16343838ec6857b 0x16761a7856c8ac7 0x2fba2eac60318fd 0x104c71745f18c12) (w 0x1b4e2098e548d1b 0x382a374c0eb1e15 0x12c4328470996a6 0x19e430e85e90e43))) (q (q (w 0x1d7e67c8dd68ebb 0x3262036c2a900d9 0xc046ed47b78256 0x234e2068e048fd3) (w 0x29d2471c6791a21 0xaac17a49058556 0x10340958a9c9263 0x24f423c8924927b)) (q (w 0xa344f18a0710ca 0x24f6050886f1af2 0x203a4aec2ab1af1 0x238c4828865140e) (w 0x2384469498990be 0x174c53e87ad00be 0xbac10982270446 0x2554243847b05ce))))) (q (q (q (q (w 0x5dc13785ad18aa 0x134c0a2840d0c7a 0x122c62a4145851a 0x21a42068145104e) (w 0x1fd20a2c4d31312 0x43c2d68bcf04fa 0x278c26981d9104e 0x217c1468145101e)) (q (w 0x2d8a0a2c98910d2 0x23dc4f18c7f1cfa 0x217c0a288650cf2 0x20f4050893d051a) (w 0x7661e48566828b 0x287a13ec0f710c9 0x278c13e8c7f0c02 0x20f447b828d081a))) (q (q (w 0x516050893d028a 0x51213ec58510bd 0xab4407414582b2 0x23de033814c91a7) (w 0x194249ec4e71175 0x23124c4c633094a 0x89c2e94145828a 0x19c41718d1a918b)) (q (w 0x281e74d85ba93f7 0x1fbc50fc6fb18b5 0x9bc17c82bd0e22 0x287a511c1af05da) (w 0x287e38787111216 0x198a516c4f318f1 0x18ac4b54a45961a 0x21bc0bd883c948f)))) (q (q (q (w 0x5ee0a28865101e 0x323a526cc8d0a11 0x58c09181991476 0x2f3c3fa808d02be) (w 0x134c20688690b5a 0x241415580dd10de 0x5ec0a280a110ca 0x286c29b8966920b)) (q (w 0x11ec24381a705da 0x1a5448c83ef15fe 0x103442f886714d6 0x1f6a29bc4d30556) (w 0x21bc29b883d0f3e 0x5ec48280a110ca 0xbc4334417b90d6 0x263c10a8217071e))) (q (q (w 0x17fc29bcde9100e 0x35a234ac1ad0ce6 0xb8c17c87171276 0x17fc1c7826f0cd2) (w 0x194423c87471bd2 0x5140d686730c62 0x25740bd81450d2a 0x5ee41e817b05fa)) (q (w 0x7ca17ec40d1931 0x5ec435418d831a 0x1a5603f815a82f7 0x37920bdc17b10c9) (w 0x195452f8635045e 0x19e425c8d071bd2 0x3740bd80a1035a 0x256463f4747828a))))))) (q (q (q (q (q (q (w 0x51406e87470556 0x1b823a3c0a102f6 0x1ac13781f31e42 0x278c42f886f107a) (w 0x188c14f81a716ce 0x341c52f85e90bea 0x6b414686790972 0x2840bd814501ba)) (q (w 0x24dc3fb49058e8e 0x19e4310886910de 0x14c448282ab0f6a 0x2840bd840d0e8e) (w 0x18c468381ac8e8f 0x51405087471262 0xf1c42740a182f6 0x62c4768e1c828b))) (q (q (w 0x21aa0bdc4b91bba 0x3ba447840a18142 0x2860ac80a08e8f 0x1bda2d3c5a71851) (w 0x282476c26b04c6 0x291422240a18006 0x3a482c2ed09ce 0x11e46b449198692)) (q (w 0x24de1af85089263 0x2cca4acc61910f5 0x51a4aec6fb11a2 0x287c17c48f991f2) (w 0x49c603829692cf 0x3b8c4b34a1f84fe 0x6bc16382d1183a 0x291402c8ec0948b)))) (q (q (q (w 0x6bc50f826f14fa 0xbac2aa4a4589a6 0x134c50f89670d22 0x1bd24b3c05f00b2) (w 0x23e250fcee31632 0x287a47cc415024e 0x259c0d48691058e 0x23e4137805900be)) (q (w 0x118422241a989a6 0x23e639686f91b36 0x23e4230812d088d 0x1bec71044618df2) (w 0x194425f882892cf 0x222447188829053 0x29fe33c861894ef 0x256643a867912b1))) (q (q (w 0x2a4e4538a7f1135 0x288a0edc03703b5 0x15e442f4a2389a6 0x29f4437806b1336) (w 0x9bc3ae8865148a 0x203c43082af035e 0x21ac41e8867109e 0xa459b4a998142)) (q (w 0x1524170822f0c96 0xb8618989e70c32 0x1dfc1688e2d118d 0xbac35d86c51216) (w 0x6a44aa814d05ce 0xb8443041a989a6 0x15cc300852d0142 0x11d44ca8ab0918f))))) (q (q (q (q (w 0x9bc0d4499584de 0x19cc16988288353 0x21c40d4887f0c62 0x32fc2d588c7132a) (w 0xb8453b41a98142 0x20a62b986010a5a 0x1534463c329186d 0x7440d3873715a2)) (q (w 0x5345588a7d0d82 0x9bc03585730a5a 0x2840d4882912b2 0x21ac54c85730c02) (w 0x265442a41a9907a 0x15cc1708a7f10a2 0x216c429883b0c02 0x2a6429680a10352))) (q (q (w 0x16ac38385d68353 0x205c65f826f07de 0x15cc1708a7f1022 0x207440588130c02) (w 0x28454c852d0352 0x3d607a85088353 0xb86084841b12f9 0x2f72383c8c1028d)) (q (w 0x1a4c5b7485380d6 0x6a678581a8932b 0x202253bc3bf1c61 0x172c32e4a999b8a) (w 0x6a440745cb8b1a 0x5f60be82f88353 0x15d44f34aaf9dc6 0x9bc59d4ac98a5a)))) (q (q (q (w 0x15842738c8a95e3 0x1dfc2698a2e95e7 0x2bde2bd8a32945f 0x118415c8223143d) (w 0xefc46582970b9e 0x112c71c85090a0a 0x28bc4a3844711f6 0x1bec470890b0efe)) (q (w 0x51c35e86bb0d8a 0x19cc43784d30256 0x21ac427886515ee 0x17421dfc1a90aa6) (w 0x15ec53f446187d2 0x6a41df886b0c02 0x14b40e38a5a8353 0x12c425c882a877f))) (q (q (w 0xb2416b86f491f7 0xe1c2c88460945f 0x382454344619c5a 0x1f4e22387d30826) (w 0x2abe557820d0aa9 0xf8c47c4af78d22 0x6a257dc4d3155e 0x29fa0d4c80f1e16)) (q (w 0x240bc4b098c02 0xca41e8835306ce 0x14b42b98ad10ad2 0x5e61ac86011136) (w 0xe3a1a9c2d31531 0xc642b6856907a2 0x18d4319843d14e6 0x15dc29685e90be6)))))) (q (q (q (q (q (w 0x12fc3d3897c86cf 0x23844858af28c6b 0x2a6648a886a8f4f 0xe3a586c29503e5) (w 0x16457b4b198632 0x52a599c0e101de 0x1aec5998aaf01f6 0x3ee07080ef0e1e)) (q (w 0x2384485812b15e5 0x3bc0968af695e7 0xcc446b4af781c2 0x16453b4b5980b6) (w 0x52c225894700d6 0x2d660968b5894ef 0x2c262bd8b0910c9 0xc41708767087d))) (q (q (w 0x2abc1f7869110be 0x2c2426988270a12 0x374579870f0ee6 0x6a407080ef01d6) (w 0x12fc41347679532 0x21840d480eb0ece 0x19e43de47678142 0x1b041b28b0c95e7)) (q (w 0x6bc44d4b098296 0x5e25b1c57303e6 0x2b040f981d1035e 0x39b454941799086) (w 0x2d8c0bc89591052 0x1c4c4f889ff02f3 0x284220814115ee 0x2a64300860b0352)))) (q (q (q (w 0x5e20a0c84304de 0x1c3c37087311666 0x210c13781410f4e 0x374050844115e6) (w 0x2a64300860b0352 0x9bc58441418ece 0x1b0c38b8b3302f3 0x242c07080ef14ee)) (q (w 0x25f441188e109a6 0x3742a984470816 0x1e9e47084d301d6 0x14243bf871915ed) (w 0x1daa414c4d307de 0xdf41bf84390692 0x2aec007476b8af2 0x10fc01185f70836))) (q (q (w 0x18042bc876b0872 0x20a4576885e8ed7 0x20f415780fb0f4e 0x1d9c54c86010352) (w 0x28443040fb8282 0x287a07dc0fb0283 0x1d9e13782d70592 0x21ba07dc0fb109d)) (q (w 0x3ac07d88270c76 0x3ec437463b8352 0x20a61228ab48f4f 0x1c64348873f1c99) (w 0xd724acc6110f9a 0x25621aec7a51b22 0x256671b88dd0072 0xd7253bc3e31c61))))) (q (q (q (q (w 0x102c3ea86870d26 0x134421f843905f6 0x24ec1f78a391926 0xd763e4868b0f96) (w 0x7b402c823f07ed 0x9bc17c829503e6 0x1c6407080ef1046 0x3ac30887cd0dd6)) (q (w 0x1f34362895887ef 0x7a430887c111c2 0x3742a9835d07ee 0x20d430880e101de) (w 0x1f2c49d893101d6 0xd7607588350c22 0xfbc09584d51499 0xd7406e897d0816))) (q (q (w 0x3ee0d480fb0c76 0x29da0bcc06b02f1 0x238412788dd0072 0x52c3e5893b0f82) (w 0x18443e686c50aa6 0x18ec07080ef0256 0x3ee43580fb0352 0x142471c80391689)) (q (w 0x23743468d690296 0x238449d812b09aa 0x1f343e087cb0d8a 0x18f407d88890c22) (w 0x18ec0d480ef0142 0xd763758b0c81f7 0x1dfc53c84430a11 0x9bc0bc835d0e76)))) (q (q (q (w 0x209a0bcc06b07de 0x1e9c31886731b8a 0x218407d81a901d6 0x31d451c40fb8142) (w 0x3ec42741a98c1a 0x298435980fc81f7 0x3ee07d880e81fb 0x1a721fbc3e30df1)) (q (w 0xcc402e844b0076 0x6e00d821c8663 0x2c1c22484d10675 0x1a8c20a80c10e36) (w 0x7cc01b806f1c96 0x36ac1378f3103da 0x1f0447087cd0dd6 0x1f2434587cb1276))) (q (q (w 0x123c4b5421d8c22 0x15c41ec80548677 0x444551434f869e 0x1fd2224c0fb0887) (w 0x67c3f2863b91e6 0x1ace042815b0d47 0xd3c1c783a90ca5 0x1acc00781e100f2)) (q (w 0x17cc2f6899f0962 0x1f1c20c841b0bee 0xac4224886b01f6 0x110c38f815c869f) (w 0xd3e42780fb069e 0x1f1c20d84410279 0xe3a09ec0fb0886 0x1472224c39f079a)))))))) (q (q (q (q (q (q (w 0x238422384c90d46 0x112443586110f82 0x4f4028804f0ae2 0x17b420585f70832) (w 0x12c422187c7133e 0x213c1a7812301f6 0x3745a4413d90ca 0x110e1928d7c869f)) (q (w 0x14943288d4f0be6 0x238c08a81570ae6 0x1d7453f84b10cf2 0x80a351c60115e6) (w 0x1a8c43246b3855a 0x10da09ec0fb027a 0x25f238dc4a90832 0x1d9238fc0dd0816))) (q (q (w 0x1784585434f869e 0x85453347a78816 0x25662cf838e8fab 0x19346708c67086d) (w 0xda2326c5e90bda 0xbec3b247d98fb2 0x299e2f98436949b 0x14f253bc06b1c6d)) (q (w 0xc9253cc1b1060a 0xa9c4cf85fb157e 0x2a4e2588917022e 0x110e2588ce10885) (w 0x48254cc3f90a35 0xf342b34ab5819a 0x2bde1ff851a95db 0x17fc33487d5131d)))) (q (q (q (w 0x263e2f984428cd3 0x319c584c5f31af9 0x47c585ccd10ca2 0x353c4c74b0d8962) (w 0x29fa599c4b10ca2 0x24043e34b458bd2 0x150c58449018962 0x2d142588cd10ca2)) (q (w 0x255a584c4b10ca2 0x139c749495789e6 0xc2e1cd830a968b 0xf9c1cdc48f0a15) (w 0x96e12d82f89693 0x38e42828ba31bb1 0x2c1c13280c10142 0x11e44ae80dd0f4e))) (q (q (w 0x23443e686eb0a0a 0x24ec3e088e10f86 0x3060d7860d0f96 0x7b212dc2eb04b5) (w 0xd3c4ae41db83b6 0x24c4328426591a2 0x1be4517434f8c62 0x21743af883908fe)) (q (w 0x174c45582450182 0x1954328858d0c62 0x38e4649847907c6 0x1f2c49d85050a12) (w 0x9bc17c87c90d16 0x30630a87cd0e32 0x2174517875f1071 0xfac12282650df2))))) (q (q (q (q (w 0x18c476385d31156 0x1954328858d0be6 0x253c70c426584de 0x25ac12285d30b1a) (w 0x132c1f5826f0882 0x18543e4868b09a2 0x25ac12285d28f4f 0xb5c3d347a38f46)) (q (w 0x2dac33647a78572 0x142c3d38839129e 0x132c1328479097e 0xb8c06084c909a2) (w 0x1c643e1826f05f2 0x1a2c3e5893b0f9a 0x30641e86150f92 0x38e43b38b870df1))) (q (q (w 0x84c36e83c084cb 0x111c01e8afb11f2 0x390c1e0c4131412 0xbdc6498acb04ca) (w 0x2fe432886230cc2 0x14142848e3908f2 0x1c64050863d04b6 0x1f2c49d87cd0dd6)) (q (w 0x134c5f488e1107a 0x18543e0890b0182 0x1d9e53386508183 0x141443f84790626) (w 0x38fa3d3c4d51926 0x177423449318816 0xd0c1c744698f2e 0xd3c426479786ee)))) (q (q (q (w 0xd3e30a87cb1276 0x11e42e98daf0a09 0x18c44a786510b1a 0x1c6417c82e30f4e) (w 0x9bc3e5893b0f9a 0xd3c30a87c90d16 0x2cac1e040c18182 0xf8c2e582651c86)) (q (w 0x141471c850908f2 0x28431e825b1926 0x1f34375871904de 0x1f2434587cb1276) (w 0x1f044858be911c2 0x30441e84d30c2a 0x9964bd8e808183 0x194a060c0c110c9))) (q (q (w 0xbe41a7ca2f1052 0x1be41f589608783 0x1a3472143c18782 0x141428483e30b97) (w 0x1e9e050863d1c72 0x20a65c18c510315 0x2d52504ce41093d 0x33fa031c063060a)) (q (w 0x3302182c4bf1bba 0x17c5ba4a6780be 0x7e602f81f895f7 0x6bc3a585570439) (w 0x1f3434f86eb1522 0x9bc2e987c311a2 0x87630887c90d16 0x6ac5ea88f90f51)))))) (q (q (q (q (w 0x174c122821d0426 0x111c329803d0b1a 0x269420982b9088a 0x28431e84791c86) (w 0x1f2434587c111c2 0x8761f7826f0c22 0xf8c4d286f9069d 0x142423c847f04de)) (q (w 0x1f2c49d8e390a0a 0x135430887c90d16 0x304305867f0c62 0x2f8a1a7c83d09fa) (w 0x49c3928e3117c2 0x111c660858d007a 0x104c6018653088a 0x324c23c8a09043a))) (q (q (w 0x28431e85050a12 0x1f0c46887cd0dd6 0x1f0447087cb1276 0x20f41a7826f0c22) (w 0x182c33f86310cae 0x142210ec4fd0182 0x38e410e474b87c6 0x18443e5893b0e96)) (q (w 0x11fc1e0421d89aa 0x24ec3e6871908f2 0x18543e4868b0f96 0x141426587a28783) (w 0xb244b083e30782 0x18c431e82f905ae 0x13f4060860b0cfe 0x1c6441e821d04de)))) (q (q (w 0x1a2c3e5893b0f9a 0xc121e0c6150f92 0x28223a5c1110332 0x28431e85050d1a) (w 0xf8c3a5881909aa 0x1f04470826f12c2 0x1f243458dab0ffe 0x18c430a87cb1276)) (w 0x19fc41e83c11062 0x87427e80c10c16 0x43b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,12101482989454908506180),(3,25389360799403214108672004),(13,3578997139463481761797),(14,92914571714612),(18,71335072983970160288530573),(23,623991905946860888497117528197),(34,9187519004480523280552),(37,13825794191),(49,12101519029247043510277),(54,1121522214786998441),(65,7859249834636969386117),(73,9187550532977523703905),(77,8117490718327281188997),(80,16979255381),(82,762659319474213650280250245124),(86,123709890871453),(96,77380587516760990008942679),(97,1603350193599184932),(99,1035951073020338263),(100,12544200348019135275027),(101,1657381293090275375),(103,108312298430598),(108,12081062043),(109,959366236768223379),(114,27203967239142594794635270),(122,495449291633590320),(123,572010484829069353),(125,1139537711398584407),(126,25388475337673277540712452),(127,9150400304461670154277),(131,70126147164364328548991125),(156,14362542231),(157,4685936921015491215398),(158,76776124638478873618284631),(160,16980279383),(162,98966516178965),(172,11342110805),(178,11806154907851109220356),(179,8412530502476195242009),(188,29319661187915495556456469),(189,626466576951970530033482834068),(190,222122824155189),(193,176473294159880),(198,29319144656560684773179400),(201,968391031363379333),(209,1040453574142902404),(212,66526963793993),(214,85772108210197),(218,4612176960270029504558),(236,74357719601440902302277839),(237,732949363068038787095003955209),(241,74357498236005667501834374),(243,126455716831366),(245,1878069772278399068),(247,1657394488773574697),(252,1261037035473543173),(257,136904701313193),(263,111234163051921926785728553),(264,1477232909882040388),(265,4575053767648745979932),(270,626466576509190099626546094156),(274,10773389486384832880644),(280,15906668685),(288,202326179127313),(291,495455339148984400),(295,193520556761168),(298,77380661420849021262217422),(301,175930383654953),(302,26575626284),(304,21475221521),(306,96723511450691433173671984),(307,9335079443514820132892),(308,217707195015209),(316,97318457409577),(318,136904835407944),(320,71637415024765417651994760),(321,83568588398613),(324,9335160511064274591891),(327,98966247743509),(328,108209708004949294739423255),(329,196270073970729),(332,18858098736),(346,136351858229289),(349,1842018978516606982),(350,1950114720522870825),(351,4612140928723895656465),(353,8523301086745796616327),(368,139102516387987),(377,2080959),(378,140204444491960),(382,436899747228983318),(386,76473782489599973843509396),(389,11953981098307493601284),(408,103366736668787292718309383),(413,240188478467435059386320781341),(423,76472417160271959931150365),(425,77380587633854579246276632),(430,15975119085003753037832),(434,3481897),(435,5132071145447509560596275303620756),(448,32644723813301223768604745),(450,59243416400319521383055493),(451,224306412503116),(453,1144037465621381325),(461,1585320400517701661),(467,140754468577477),(478,2064564),(479,8560329707623531487365),(482,1860056470931497033),(483,85767611654165),(489,4095641104608263618604),(504,12101501001654058950673),(507,1824011181439459404),(533,115154169269927495758020628),(537,8744716073670656041129),(545,76472970819349935096955080),(548,131406270963909),(553,122060220711062),(556,1013428127551529110),(560,8276169015705756936492597941747785),(561,222104905981993),(562,572004986734059568),(563,626464157587698287280706003092),(564,572013783833829449),(565,126035018123768025208995866),(570,3578997151558109700116),(586,140204713124060),(590,210015244632158),(598,109961632350261),(608,9335083938325132976273),(611,5192920848324896149781944565596316),(620,193520556703823),(622,38386900045993434027507756),(623,1040457421494231173),(636,14094969866804146307119),(641,12986944727639021772880),(647,1139548159779528865),(650,222854899623056136559195734025),(651,77681785940469776760602760),(652,38386973855493775927353414),(661,13429788191944442880044),(665,1040457421158785193),(666,1783494178157273166),(667,77380661434361470485561501),(674,1049450876786745509),(682,27112415278),(688,210015244730455),(689,1067406443839881257),(693,1071984270166769830),(695,1026937826452086931),(716,14021128846212858519629),(717,76772397819651454069710872),(718,74357498236005668105797767),(721,71637304344289428509073540),(722,3579082725447514095624),(723,9335079442972044279980),(739,16040902799),(741,56827012068879150916845509441006829593),(746,1139547610023649464),(755,202318663221295),(760,1071983720276877513),(781,4058770141607484588068),(791,9408979025202364457129),(794,1153060607123234964),(797,9664667710),(799,8264952076524132671509),(804,1121531562716111001),(806,77380587620352031266087112),(813,13577375647635077586992),(814,115461750888668850079776862),(820,9445881522749202792655),(822,1153061708313116862),(823,7379260634969089433685),(833,9445881522749001547966),(834,3449113),(835,216055242866692),(836,12101519022650443767878),(837,3481969),(838,188022595969049),(839,213858904293420),(840,222652312633348),(841,224851335888900),(842,5903647236803349586053),(843,2064437),(844,3579082725450735730696),(845,4612140932572992127049),(846,3578997151558109806600),(847,3547445),(848,3579082721599223398408),(849,9335174024612942618777),(851,1932095923027591238),(852,4685972943763988234284),(853,828761848916811924),(854,139103322218524),(855,3547409),(856,216057927548972),(857,136904701190297),(858,1603338098971279396),(859,24763678768),(860,1013398437112283152),(863,463924093772226582),(865,3514649),(866,3547417),(867,3318043),(868,3350811),(869,1711436585126035547),(870,3547423),(872,3252517),(873,436899197473169428),(875,3350821),(877,3252519),(879,945893789097904141987157098532),(882,436899746289336328),(883,1771072099553237975048),(884,544983387224645657),(885,3547433),(886,213861052039244),(887,216060075294796),(888,217707194990636),(889,37480242601799905253621788),(890,222105241501740),(891,224854020571180),(892,222657145061452),(893,3416373),(894,30528992813381748808515604),(896,8560226109437932347527),(897,7674777890300112208007),(898,6004316229888901275515296751599620),(899,194065480204308),(900,56494725369673081465992047972109565956),(901,1720444884831576111),(902,4422080338314117699579800034803847),(908,3547457),(909,139102919499972),(910,153937466564628),(911,1139527814249865237),(912,1153060609606820053),(913,3318085),(915,3219805),(917,3252551),(918,3318087),(922,3023177),(923,3481929),(924,2941257),(926,124826092304153396034289690),(927,222122824081425),(928,486442092244631600),(929,140204712927389),(930,140202833051701),(931,115465624213971494951698470),(932,9335097462319832473769),(935,1013429776953229457),(936,140204713124072),(938,3514709),(940,140754199298120),(942,1139547610023633080),(943,1153060607123431581),(944,3514711),(946,13134568224770857803817),(947,1153060607593455812),(948,3726679198787932069917),(949,75264155657681749908463764),(952,9335065928324669931654),(957,2891897),(958,16912711733),(960,1337628469735735332),(961,1148541615004664012),(962,140202833862860),(964,15385147562959034818628),(965,3449189),(966,3481957),(969,2941225),(971,65894131933376791251583111),(972,3481959),(975,1121522209820368993),(976,3285357),(979,871613160148974166467194093593),(985,9482747975546707083364),(986,136904701681848),(987,436899747228958745),(989,1860053722890649650),(990,1153060607929000084),(991,1612358493842235462),(994,3022969),(995,1139534415078768788),(999,202317387915312),(1000,1720444884831682607),(1001,7221384600415711196044549949669380),(1002,1564845),(1004,2951807853050911178760),(1005,69826371133481),(1009,4685968442363652587568),(1010,2080831),(1012,5192923292768438699446070352977961),(1019,136904834842696),(1027,140204713124045),(1044,4624934147632545831333318551117972),(1061,125354795573348),(1065,544975689837912084),(1116,12618036868861838114889),(1117,210015244574814),(1118,76473782579684614331105333),(1119,1474685),(1120,2892057),(1121,828761848581169285),(1122,202317521879085),(1123,1477290092405530632),(1124,14021056788617746849869),(1125,1720444882952806462),(1126,623991905946996022877976330372),(1127,110511187443849),(1128,3416421),(1129,136901614182424),(1130,1661887642906165284),(1131,3468379737509561810952),(1132,3800466176181677662233),(1133,108313439240333),(1134,1540284404713701401),(1135,1148536116574019782),(1136,3383639),(1137,1139547610426384585),(1138,3416445),(1139,3121505),(1140,4612235516962065334364),(1141,4612235513113774637133),(1142,27448000561),(1143,1071984270166614182),(1144,1720444884832018494),(1145,8120680465),(1146,1153061708313116883),(1147,1261048029516038161),(1149,1139534415614607388),(1150,959353042293014660),(1151,9371909852130196578344),(1152,77380587629359780612186260),(1153,1148557009039925468),(1154,7748727293939307538061543728668754),(1155,1148541614467727510),(1156,10367534088020646502422),(1157,3383679),(1158,959382182505652371),(1159,4686036004055449993264),(1160,4686036004056188289104),(1161,1612349146651205702),(1162,69827109249049),(1163,990909030104211609),(1164,1040442028197036164),(1165,279249566853939220),(1166,140754603188444),(1167,963878634501906565),(1168,4686022494356415168604),(1169,210562987049040),(1170,140204712927452),(1171,1148557009912512744),(1172,8191322753158112985223),(1173,1603350193733673028),(1174,13134536690778379984932),(1175,3416405),(1176,1540347081171648599),(1177,8707894651363880632489),(1178,3448953),(1179,12986944728737325309961),(1180,74357498236005668642955430),(1181,3514721),(1182,210015244574807),(1183,1724931989905834064),(1184,1873550777609060432),(1185,1040449725517078678),(1186,3449173),(1187,115465033918161135642271766),(1188,1121531560635859113),(1189,29319919527918515213860884),(1190,1013427028241260745),(1191,140754603188460),(1192,8302003219252859027591),(1193,1153058407294869673),(1194,572017632124321840),(1195,1148557008704381135),(1196,1139541013222342862),(1197,990909029768831124),(1198,1032519373351505834276999733268),(1199,139104999932013),(1201,4686036005155565453360),(1202,84122639433780),(1203,15385071001762416369684),(1204,226505905651792),(1205,3320765255823988736044),(1206,140754200223928),(1207,101167217672339),(1208,117110337872019),(1209,959366236432547972),(1210,968384434159108228),(1211,120960709206164),(1212,228704928890960),(1213,21476401200),(1214,1139527817807241364),(1215,121510330744989),(1216,69825498693649),(1217,436900846270660656),(1218,101715093651496),(1219,1044947826982305928),(1220,140754468741339),(1221,1914090321282146352),(1222,8560320698774204096645),(1223,76473819383094721889534152),(1224,30528992889958886600376340),(1225,1108007568553975958),(1226,3579073718797545291780),(1227,69827377684528),(1228,3579082728199984545812),(1229,1148557009912398008),(1230,70126184003803232857030790),(1231,1139534415078654100),(1232,140754468700269),(1233,3449209),(1234,8120680496),(1235,3023169),(1236,27204041026120535947534340),(1237,3383655),(1238,1720444882952871998),(1239,9335052421375286984858),(1240,140754468946013),(1241,139103053660317),(1242,1531270607113969684),(1243,89464274048504916468629510),(1244,140204712927445),(1245,70126220762169645747732615),(1246,7674552683927042113669),(1247,1153060609606819997),(1248,981901830849675412),(1249,564564738657337360201624461447),(1250,1387176308752285716),(1251,572025879065509936),(1252,968358042658717828),(1253,117112149426308),(1254,3121529),(1255,117110136283270),(1256,1112516666678870180),(1257,959379434061930644),(1258,436899747228958790),(1259,3579091736498281168918),(1260,959350843269759108),(1261,117108257235078),(1262,13208440770560342548553),(1263,2693503884329522348057),(1264,136901614051380),(1265,136901613223960),(1266,1603340847750471748),(1267,8560320698775009566884),(1268,83023128215684),(1269,3137879),(1270,12544240880419607224340),(1271,21475876912),(1272,3449161),(1273,3579091732649990455304),(1274,3579091732649990471688),(1275,9445881522749001547998),(1276,15348145979623324852294),(1277,792358703388123861765218181137),(1278,9298203974172413624516),(1279,3449129),(1280,3984933591627522580497),(1281,180876173099088),(1282,436900845800964164),(1283,38085258954455229361668140),(1284,37480131907821365579317276),(1285,1535771458297954312),(1286,9335097462319832735945),(1287,9335097462319832735908),(1288,1720444882952634419),(1289,28186763312),(1290,140754200363223),(1291,13134545706772720951337),(1292,4686022487209388245054),(1293,69827176439888),(1294,15385071001765033975876),(1295,14905541220390932971564),(1296,101167217746067),(1297,314467601313565962753829838868),(1298,10920927384338698674214),(1299,3579091739247999860806),(1300,1711437685778645084),(1301,9335160511064878760114),(1302,9445881507353221210272),(1303,27112357917),(1304,101716101103669),(1305,140754200363239),(1306,9408961004756541432034),(1307,15301845101),(1308,193520556802121),(1309,85768417288277),(1310,125354795368501),(1311,109413085282471),(1312,9298226487218318581908),(1313,3514697),(1314,314467298934492051818082934804),(1315,38387933023129165116063788),(1316,12101424440460527869977),(1317,193520556818449),(1318,13134969048988199067689),(1319,3394583752915957219336),(1320,37783433354950489835978772),(1321,37782363340203724858834988),(1322,218254266122244),(1323,187468410421256),(1324,1711436586065633372),(1325,8560320698775009263749),(1326,8560329699926614810820),(1327,9445872497403442266260),(1328,213856219611140),(1329,71335183677961894102401192),(1330,12101392913613734617113),(1331,15089828488003660734473),(1332,153941761531924),(1333,125357748035653),(1334,15385147574503101579341),(1335,1531305793096949828),(1336,99517815898244),(1337,1040433780048076967),(1338,136904701452472),(1339,1261055729318830105),(1340,13134536697924534214661),(1341,1477234008990990404),(1342,1771072098453726330888),(1343,1139547611433074913),(1344,9408965512754617892927),(1345,1711436585126035539),(1346,1612345298024325127),(1347,217709342736460),(1348,887310293809660038),(1349,1261048029516038149),(1350,1121531562514907305),(1351,11363577184513824161817),(1352,1333121018595975206),(1353,5132014198391723335806587216666777),(1354,1585320401457291293),(1355,15975263202941212065817),(1356,9445746397716005118153),(1357,1261048031395127301),(1358,3394583760612538630164),(1359,9076838540031285583911),(1360,1720444885033402462),(1361,1278005),(1362,139103053717710),(1363,1148549312122708154),(1364,1474589),(1365,193520556802065),(1366,1121531562716209305),(1367,222122824687669),(1368,2693440830086247030804),(1369,120960574455877),(1370,6641530511650326749316),(1371,32644723813277031559643172),(1372,118211795779732),(1373,9076843046387410083975),(1374,1603340847750209572),(1375,7859141737249454235781),(1376,10920801280799883444249),(1377,1612349146651058246),(1378,15237506057473788264470),(1379,283750966988161028),(1380,1040457422299799716),(1381,1720444884832018526),(1382,250091091644622525645818544165),(1383,3137895),(1384,1121523316177813670),(1385,77077544414117043620905126),(1386,3121509),(1387,9076811512392852299974),(1388,1108009218089869510),(1389,1108003719121903763),(1390,107606942186582415551791124),(1391,69825901371440),(1392,9445746390018416705693),(1393,1121531562515046584),(1394,101167217672229),(1395,139654017376430),(1396,32644723813290777401393160),(1397,38387490413869084560539692),(1398,74357498236005668240351430),(1399,14362534021),(1400,8523817001),(1401,1139547610023633044),(1402,31133160660864922755940356),(1403,9445746397716005101769),(1404,141303889002623),(1405,1261030437598470149),(1406,9445746396066401747101),(1407,828761848245624985),(1408,486428896494166033),(1409,102266461036689),(1410,3088727),(1411,544987237797478422),(1412,9445872513349582594261),(1413,633901773084934054531940548740),(1414,633901773084934050682777280661),(1415,105014636109975),(1416,1035944471051493460),(1417,959382182505652377),(1418,124806919266468),(1419,1477220814515544081),(1420,1031444175731146949),(1421,968391031027835033),(1422,1153060607928934560),(1423,1148541614467629206),(1424,8449626707038779580580),(1425,12101424440460393652241),(1426,8449437547608159715461),(1427,1612349146651205670),(1428,8560329696077853819015),(1429,1657394489109307440),(1430,207265190248496),(1431,8117310574342186369157),(1432,1612345298226036774),(1433,77380587534781988608811208),(1434,139104060407931),(1435,66498779297098099254927508),(1436,210015244755031),(1437,8523817008),(1438,1278077),(1439,2064540),(1440,138553901416550),(1441,138551888150600),(1442,572004986129686536),(1443,544994933439070225),(1444,1585320400316342301),(1445,202317388062737),(1446,1720444882952527919),(1447,564567155623429272985993978004),(1448,15385147566807594008612),(1449,3136320334185749331972),(1450,1477234008990973960),(1451,3579051200253008257049),(1452,423386198627786759),(1453,69826371108912),(1454,126037305911851280644087881),(1455,130307430383781),(1456,9150400304462475493524),(1458,31131979875570177766735876),(1459,1153058410315161801),(1462,1720444883154198590),(1463,224306882363473),(1464,139104060407987),(1465,1148536116574019785),(1467,193520556802139),(1468,9445881521099733065823),(1469,3023129),(1470,9798975495),(1471,1841985993033531396),(1472,1842126184926879752),(1473,564567156693471051243937071261),(1474,544961945942654984),(1475,1585336894333083677),(1476,1585336894333083733),(1478,9445881522747390746814),(1480,1026932878649893029),(1481,193520556793941),(1482,153937332346899),(1483,130307430523052),(1485,1148540514956067020),(1486,1040453574143418569),(1487,1139527817807634633),(1488,1333140809469730852),(1490,29059178544),(1491,990909030104211613),(1492,1139527817807437981),(1493,12101519022649973981192),(1494,1720497661725851710),(1496,1823973793681547270),(1497,1612358492500041798),(1498,193520556802127),(1499,911213333151293993680575471624),(1500,21475229743),(1501,99135643833552435346219033),(1502,62871559003799854209179781),(1503,1531345375045763092),(1504,193520556802125),(1505,1788082989398564889),(1506,1585335794821406800),(1507,9408965508355497582782),(1508,15385147562959034818596),(1509,70125962683406745123029128),(1510,15385147562958699274317),(1511,60479649857553),(1513,563016480653590596),(1515,841829755485587614731245502468),(1516,74357498236005667501695111),(1517,13209454080476299665487),(1518,66522131365896),(1519,66522131382280),(1521,1603340847884836932),(1522,1603336998922854436),(1523,2515249074903823188992562502352900),(1524,210015244501051),(1525,107606942186589563183054925),(1526,66522131382292),(1528,1612345298225651719),(1529,990910129817288852),(1530,1603406269162233892),(1531,4685909873024347193348),(1533,25389988096791959916683270),(1534,13134644785966200946724),(1535,77380661434351023514378446),(1536,631425591586668718407550746814),(1537,10920927381589449711621),(1538,1040449725718405270),(1541,77077581330138582339649705),(1542,1720444884026376251),(1543,871594416043331936725246484505),(1544,1044945627757215825),(1545,84627943580750642961260569),(1546,8560293666731079549064),(1547,96724396308848297212452889),(1548,8412674679794329354372),(1549,194065480204296),(1550,222105241526313),(1551,175930383663151),(1552,11806479206610792710192),(1554,9076798001594171441302),(1555,1860056472005361702),(1557,13245091034087286947865),(1558,12101519016052702380037),(1560,8560329699926614810760),(1561,140754468921564),(1562,9076798001593969737874),(1564,1824027674583752780),(1565,140204713124076),(1567,1657393389127729200),(1568,1585335794821480533),(1569,9076798001593969074199),(1570,3579091732646768836616),(1571,138544975421525),(1572,981902929958609095),(1573,1044949476249747589),(1574,70126110207823587592184006),(1575,139644889735209),(1577,69825901371433),(1578,3579091739247865643028),(1579,7674750867053080666247),(1580,75264192551169895716790429),(1583,66526963794000),(1584,13209309965288424849455),(1586,1108007568553951303),(1587,1067478469435760772),(1588,12027664488512367419431),(1589,139104060399773),(1590,140202431144134),(1591,881501563282706316697627066372),(1592,12544240884268098854917),(1593,1076486768202145926),(1596,9445746397715132653728),(1597,126452360814633),(1598,4686036004056188305456),(1599,1139547611433017528),(1601,905307647540011140),(1602,7416419879479216906373),(1603,233653603532848),(1604,31133418946813199999639560),(1607,3579091739247999860758),(1608,1603411766250586180),(1609,66526963810377),(1610,6789217058628868120709),(1611,1657384043010195473),(1612,436899747228958742),(1613,59380138213393),(1614,609136020496080754009288392838),(1615,9187514494832574906515),(1616,1612345298024783945),(1617,1720444883556876350),(1618,210015244574817),(1619,495449291499372592),(1620,828750302635262087),(1624,707149264137109638),(1625,86321931657350),(1627,572010484829126678),(1628,1121526065091354820),(1629,1108003720128938134),(1630,99516339626118),(1631,1121527164602982497),(1632,1842020078028251140),(1633,6936816844380297962602180143947780),(1634,120960574963781),(1635,120960709206212),(1638,1031445275242807497),(1640,1153060608667295957),(1642,12544240884268099248148),(1643,1603340847884836900),(1644,563003285842878486),(1645,572025880273862718),(1646,83021248274452),(1647,2924665),(1648,120960574963845),(1649,544986138151632964),(1651,990909029500035205),(1653,9408884439714182586569),(1656,8302025743298712903840),(1657,8781695141208057897161),(1658,1040449725517054102),(1659,70126147096801536703266948),(1661,1031441426750709908),(1662,8560329699926145007752),(1663,1139548160517644445),(1664,8707908163812835532964),(1665,1121531560635736217),(1668,9445746397715132317841),(1669,1108003719927685270),(1670,1121518367436087446),(1671,1121495824964198548),(1672,140754200355017),(1673,117112082899092),(1674,1148544913002610895),(1675,9408960992110882447510),(1678,140754200355045),(1679,1013427027905642644),(1681,140204444549345),(1682,1108007568553951367),(1683,130307430326444),(1685,1121518367436087431),(1686,4058770140507771895876),(1687,77380661420850670529659086),(1688,569512266319569475458969960583),(1689,1139528917520589001),(1690,1139527817807241369),(1691,1139528917520195737),(1692,8560329692229227577479),(1693,138003609215111),(1694,8302034753246612496544),(1695,8449622213886123122823),(1696,1031445275242733716),(1697,8449599694788474871961),(1698,120960574455955),(1699,16913375373),(1700,1031441426146336915),(1702,1139534415481462938),(1704,7674750867053080682629),(1705,202317522083857),(1706,1108007568822427783),(1708,202317522141225),(1709,1040449724912705683),(1710,193529012559952),(1711,4685968444013859700798),(1712,9187519006129790722216),(1713,990910129816969369),(1714,8560320691627848442054),(1715,64987400661665223802036359),(1716,193520556802135),(1717,609136020754357694537387278470),(1718,990910129817165977),(1719,1031445275377049801),(1721,1108007568822427798),(1722,7416419867933875028103),(1724,140204713124024),(1727,7859141737249454194841),(1728,887310291930628229),(1731,139654017433777),(1734,125359158239381),(1735,9408911461862038323398),(1737,108209708004949294739423238),(1739,1013429776953229513),(1740,123709689569481),(1742,13134536697925339783204),(1743,12818784304),(1745,4685909894469320687636),(1746,1261030437329993745),(1747,9335065929424987136153),(1748,1031442526463664276),(1749,13578389044424063328273),(1750,1153058408234393753),(1752,1720497661725851751),(1753,1148554809748234424),(1754,1153058410314768537),(1755,9187523500931043066009),(1756,12544348973408069525524),(1759,74357498236005667703169159),(1760,8560320698774741164228),(1761,193520556744781),(1764,1153045214430617760),(1765,105181121517887267174752284),(1766,1139534415213011092),(1767,1616862093402497118),(1768,8301940153461960220805),(1769,1878069770868924493),(1770,1837521980522930254),(1775,77380587534779236272545940),(1776,11363649242107861958661),(1777,9408979023553500029150),(1781,11363649242107862130708),(1782,1153058408100176025),(1786,1540278906014343187),(1787,12618036865012607426579),(1788,14093884496543895789647),(1790,139103322218702),(1791,77380587534781985051615380),(1792,12617996332616565071891),(1795,12618036865013211799574),(1796,1603336998251765833),(1798,13503584176538181550119),(1802,7932928713543084351635),(1803,959367887847833753),(1807,202315508604967),(1809,4686022490508124471376),(1810,1697926886695206991),(1811,122060220211335),(1813,1040455223679312073),(1814,1720444884026613847),(1816,30830486416546749686530052),(1817,123709689569425),(1818,1022438075987951764),(1819,153937466564616),(1820,193520556818509),(1821,136904768421990),(1825,307037240588872628475169177628),(1829,21761550277852453192908804),(1830,21762140573662811898560516),(1831,2140029502325107515398),(1833,1657385142522028080),(1835,136905774579814),(1837,8191322730618124664967),(1840,8560329705974398263431),(1842,1783478785128718412),(1844,990909029500002437),(1845,1540300897388216345),(1846,10920927384338698674184),(1847,9076870068535266394247),(1849,66526963793937),(1850,10330559516384411435016),(1851,1121522215726686392),(1852,75264118773201901591314632),(1854,1153058409174081720),(1855,12101528030949210136644),(1857,1139534415213011140),(1858,1139534415213011077),(1859,195719848542253),(1860,27447959598),(1861,4612091385279905480750),(1862,161082346160172),(1863,1711436585126027349),(1866,135802035544228),(1867,10920801280799883427865),(1872,572013784035156041),(1874,563005485268770889),(1876,886396201584064465941450244100),(1877,193528878342217),(1880,572025879065829446),(1882,4021845121114304888878),(1883,1333121018059104264),(1884,10330559500991047294984),(1887,210015244632123),(1889,12101424440460393652249),(1890,8302034753246343725201),(1891,202317387923497),(1892,1787976886391980036),(1893,1711436585126060123),(1894,1837662170403053662),(1895,3320765255823988760622),(1896,1720444885033345118),(1897,4612231010613927256137),(1899,145689183371308),(1900,1657385142253649997),(1901,1585320400853270605),(1903,1697925787183595597),(1904,631425591586668726654827495646),(1905,222109872152620),(1906,115465624213971494951764030),(1908,1612356293946564646),(1910,33551012273072582468943916),(1912,1612345298024652847),(1914,202315508613165),(1915,21475344401),(1925,66526292156436),(1926,9408979023552627589310),(1931,77380587521246997182128276),(1932,202317387923473),(1933,115465033918169381509677135),(1935,123615321566895229081010180),(1939,1261055727171215367),(1940,217711691284524),(1944,1333091880732368901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ec10e83eb049d 0xdfa10ec6150f96 0x2e841bc43c18aea 0xc4c5648575034e) (w 0x1e8e088843e8e97 0x153c2a8852d0b11 0x7cc17d858d034e 0x9c40348b230bb2)) (q (w 0xfec1c7458986b2 0xa4422544018802 0x1ea645c832f0bc2 0xca43ffcc8306ed) (w 0x39a4666840b088a 0x1414284847907ba 0x1f2c49d87c111c2 0x206626a8d490626))) (q (q (w 0x23e626a8c9310bd 0x206630a821d1032 0x1f0447087a71015 0x1f2c49d834f1032) (w 0x3b5c03747a78c2a 0x7c40f680150446 0x20443a5881b0aae 0x174c122868d0652)) (q (w 0x111c222858d007a 0x390c15c84130ca6 0x18c43d3826f05f2 0x324c1fa83e30cfe) (w 0x142471c847907ba 0x182c050863d0a0a 0x1c6410e84fd0182 0x1f0447087cd0dd6)))) (q (q (q (w 0x1f2434587cb1276 0x13541a788190c2a 0x3062478be680df 0x1424282847f16dd) (w 0xbbe1778662843b 0x104c36c87271b95 0x26ac47088b90f52 0x10e4498815e869f)) (q (w 0x1f04470885f0122 0x324c16981e9130a 0x24ec037850508f2 0xb4c4b286150f96) (w 0x6643fa448f8142 0x217c048815b104e 0x282420984470246 0x1c9c08888268e4f))) (q (q (w 0x1f0447083e307ea 0x24ec2828e390a12 0x324c24786150f96 0x123e03780a10c7a) (w 0xdfa393c32b0fa5 0x1d2e18980910b06 0x123a3d3c5f71419 0xd7c225448f89aa)) (q (w 0x1ea65a48e650a12 0x112c1db847f17cd 0x1f4e28485051c72 0x1f4c73283ed0735) (w 0x1a1c35287a900e2 0x37e00980df14aa 0x39321cdc48f101d 0x2fb40a5841501de))))) (q (q (q (q (w 0x184c3e686c5160e 0x1f04470844b066e 0xcd472143ed8c26 0x2384374868d11ba) (w 0x172a3d4c6130f82 0x184c3e088e10dd2 0xd3e169834e8b97 0xfb2374c2631c9d)) (q (w 0x18f41a78dab0256 0x1f0403781e90142 0x141428487c90d16 0xe6c30a87cb1276) (w 0x1054003434f8c62 0x112c009803901be 0x4ac0a58147088e 0x23843e5893b01bf))) (q (q (w 0x18543e686c50f82 0xd3c31e80a103d2 0x1ea21a7c39b00de 0x142471c80a10c7a) (w 0x18543e5893b0a0a 0x245442e43ed8736 0xd3e1cd834f07da 0x28431e83e30b95)) (q (w 0x24ec28285091c72 0x21641cd86150f96 0x135424780fb069e 0x1f0447080de869f) (w 0xfb62c189e681bf 0x123e00a80170a7d 0xa343e686c501bd 0xd3c31e80a103d2)))) (q (q (q (w 0x18543e5893b00de 0xdea037c4d50736 0x2446a483131232 0xe7c2a440df877e) (w 0xe6e203834f8746 0x302c14284330bf9 0x2e7a1cfc6310c0a 0xdec1e4838f0f4e)) (q (w 0xc4c048874b0e36 0x37c0e280fa8867 0xcbc53240df9592 0x139c2ee88b88b97) (w 0x158648588e10ac2 0x29da3d3c06f10c9 0x183c3e687a98d8a 0x206608b87bc8fa7))) (q (q (w 0x208248cc2d31071 0x24c62588819124a 0x1c724b0c11519ed 0x36641bf4b0781ba) (w 0xdfc02383749647 0x2da64dc886e96c7 0x242c49e4b6b8f4e 0x24f65b5860d0f82)) (q (w 0x38025bac0611859 0x37dc7544b8b882a 0x6747624b8f865e 0x2e8648a8b6a9733) (w 0x84a49ec93d10d1 0x1c9c2254ba39d0e 0x1bc492813c8e4f 0x1e9c037c93d0962)))))) (q (q (q (q (q (w 0x257e4af8764827b 0x17dc2f6857d1b7d 0x23844858904975f 0x19d4437860d0f82) (w 0x24f430588190b16 0x245c2fb840b0bda 0x162e3d3813d0962 0x194c40ccb5f0545)) (q (w 0x162c5afc30f120b 0x245c4cf85f30bf6 0x1e9c09e84b1022e 0x2f461378e968b17) (w 0x19d44984bd5834e 0x202c57889319042 0x1e9c2c5813d17c3 0x297c5ea887e97df))) (q (q (w 0x18543e686eb124a 0x12c409e883d17de 0x3fc0f94bd58f4e 0x19d443f826f00d6) (w 0x4f4305883d17aa 0x162c30a87cd0dd6 0x1a4207fcbef0f4e 0x5ea545cbb11516)) (q (w 0x245407f417b833a 0x1c7449840ff97de 0x24c630a87cd0d8a 0x217a5d8caf11015) (w 0x24c45d8883d10a6 0x162c09e80ff01ba 0x17ec5af40ff8f4e 0x12c43e3899f0be6)))) (q (q (q (w 0x18543e686c5160e 0x3fc2c5813d17c2 0x16ac3f140ff8f4e 0xbb4273827307e6) (w 0x217c02887f50ae2 0x1e4654815f033e 0x17dc18d800f03be 0x15bc4cf86ab0bda)) (q (w 0x12c415389171526 0x4f43d3893d101e 0x203a153cb6b01fe 0xa9e09e82a7022e) (w 0xa9a18dc1271515 0xc6c51742a79742 0x2a2c37a431b828e 0x49c16b826310be))) (q (q (w 0x51c16482f9025a 0x18543e686c50e32 0x1f1c5d78770824f 0xb0c14d82048b17) (w 0x15ac1fc89b91b0e 0xd240f0807d06fa 0x162c085811f001e 0x4f407f82a70afa)) (q (w 0xa8a07fc7a7127a 0x17ec153c6530a8e 0x45c48b899f0be6 0x2f4440742c38962) (w 0x18543e686eb107a 0xb0c3058b61034e 0x162e07f87a700de 0x162c06e8bb11261))))) (q (q (q (q (w 0x1e9c07f806f0586 0x1dc4429883c8ee3 0x21fa2c5c58b01ba 0x20444928771922a) (w 0x3fc03782c30b16 0x1672037c7a70962 0x10640078b1903c2 0x1f1c4cf85ed0836)) (q (w 0x45c2bb83bf0a5a 0x23bc12582048587 0x3c539821b1576 0x162e2f78287050a) (w 0x1e9c2588367054d 0x4f40e285330b16 0x1bc2bb83bf0e92 0xa9e49e80ff0a5a))) (q (q (w 0x1f3417586c50635 0x209c437860d024e 0x4740078031101e 0xe7c15380dd0216) (w 0x152c2998749077e 0xb0c2bb852d038a 0x3fc3d3806f027a 0xe7c3b84127927a)) (q (w 0x152c16181271022 0x1d2409e81c50a66 0x14b43d3806f0aee 0xdd2037c93d01fe) (w 0x42c0078d990692 0x1e9c2588b370e36 0x37c2d0813d0396 0x2b2418985750a92)))) (q (q (q (w 0x24f407f852d00de 0x23fc234884c80df 0x37e2208843108e 0x22f207fc29319ad) (w 0x18c41f780ff0b1a 0x212445681af10f6 0x3fe037885b114e 0x22f2093c5610f0d)) (q (w 0x12fc088843d0be6 0xbec2c682d3106a 0x22d4093853d19ae 0x216c29481af01fe) (w 0x21ec4538849115a 0x21ba07fc06f113e 0x21a442f81279d42 0x161c07f875110ca))) (q (q (w 0x23844d58b8e81ff 0x16c0308773027b 0x135419789f50a12 0x2114405852907de) (w 0xa9e31883528527 0xa9c161c17908e9 0x3fc434832f0526 0xb0c2cd429390ca)) (q (w 0x5e452242a7865e 0xa9c45288b11036 0x1e4c0f942a781be 0x2d1218dc26f13ba) (w 0x228c40b832f00d6 0xa4c153889d1086 0x19cc2cd429381fe 0xb0c42442a7903a))))))) (q (q (q (q (q (q (w 0x19cc16180de86a7 0x1bc19782a706a6 0x288a06fc29301fe 0x206c33988b102f2) (w 0x37c45688a5108e 0x37e14980ff00de 0x1ac339831b1145 0x210c44f8817035e)) (q (w 0xa4c06f889d1136 0x235a06fc0ff00de 0x4b60968059066e 0x20ea06fc0df10bd) (w 0x203442a885111b2 0x37e07f80df10b2 0x17cc221838909f5 0x2ccc4c486510a36))) (q (q (w 0xd846ac40ff8962 0x23443d681f3142e 0x1e743ca89ab0dd6 0x6bc2d6826f13ba) (w 0x19e44538849116a 0x1bc22089b901fe 0x161c53f40ff81be 0x22b40bcc6790c9a)) (q (w 0x37c258806f01fe 0x3fc0bc887a81ff 0x3fe06f84b100de 0x12c407f817910b5) (w 0x21aa06fc06f01be 0x37b440740ff80de 0x132c060417981be 0x27d434c801b09a2)))) (q (q (q (w 0x1a741f7847503ae 0x1ac432882704de 0x1d7c07f8179107a 0x5e619780df0c7a) (w 0x3fc339812710c9 0x49e42f886902f2 0x49c06f8b0d0f79 0x3b8c59a865e81bf)) (q (w 0xf842c685930df2 0x35642e98e2d07d2 0x26ac3cc87ad0fd6 0x22d413785ad13ba) (w 0x21ec4538849115a 0x12c406f86790cea 0x1cf206fc06f024e 0x3ad420a816b08fe))) (q (q (w 0x18c7638a550cb2 0x1a2c37882f90662 0xb2438c88e113e2 0x1ddc3bc85b505ae) (w 0x142407a877f0ee6 0x9bc23284d307de 0x16ac38c826480c7 0x135412780f50efe)) (q (w 0x3dc45a41278c62 0x1bc1f7826f024e 0x212443d889f01be 0xed42dd40f780de) (w 0x1bdc32987ab154a 0xb5c164858d048a 0x1a2c17c8ec71ab2 0x9bc3bf87790e32))))) (q (q (q (q (w 0x154c12788b50c62 0x33fa093c06f07de 0x1bc44f83ef0ac6 0x49c41a416b8c62) (w 0x212444f88b502d6 0x21ec06f8af900de 0x3f207bc0f700de 0x1a7c4688deb14f2)) (q (w 0x4c409785df0bb6 0x32dc50d877f0eea 0xbb445a40fd849e 0x9bc5db8b54824f) (w 0x1a2c39b836507de 0x24743348aa4825f 0x44431a413181ee 0x4c6098886e82d7))) (q (q (w 0x5ae3af816b01f5 0x209a0bcc0631049 0x99642f886700c6 0x37c0b58131107a) (w 0x26b436f413190ca 0xa4e3c887ef02d7 0x17ec5898d131721 0xa9e08b82a51a1e)) (q (w 0x2412132c26510dd 0x17cc2fd8cff0752 0x12fc08e8ba9087e 0xb0c132883c8587) (w 0x99633980df01f6 0x27ca18dc3ef196d 0xc6c091815f00ae 0x3d218dc3ef09a6)))) (q (q (q (w 0xc6c30b80930b56 0xbec2fb83ef09a6 0x44425f843f1a6a 0x2a7c729431b84de) (w 0x1ccc3d78a2506c6 0x257a198c3ef0dc6 0x2174137833111a2 0x17dc17d831b0f66)) (q (w 0xb0c69a843f0be6 0x180431e84bf0222 0xaac153431b8ce6 0x20e4169885c854f) (w 0x4fc03180fc866f 0x215a031ca3d07de 0xc6c19b806302f2 0x1fca031c6730142))) (q (q (w 0xc1441181991302 0x208c0888d350be6 0x20ec42688ff05a6 0x19cc06f844100c6) (w 0x4c44328265054e 0xaf4149406381ee 0x21dc0d7855305da 0x2144339887f09a6)) (q (w 0x9941538063107e 0x3dc06f813110ca 0x2c3435180fa80c7 0x18c06f867915e6) (w 0xc043c4406381fe 0x3de278845081bf 0x3f61a2857d0ad9 0xc0437e85e51321)))))) (q (q (q (q (q (w 0x273430740ff835e 0x5e620b84508263 0x116a0c7c18f028d 0x15e42b342658816) (w 0x10fc4b084368527 0xaf63be89e0854f 0x159a182c58f0ba5 0x27f218dc569147e)) (q (w 0x19d45ff43378bd6 0xd86319865086a7 0x146c20281a10a3d 0xd9e66f8be286cb) (w 0x290c0a58c4306d1 0xe7e3e687cb0d8a 0x10f61c3812516fd 0x1142232c06517b9))) (q (q (w 0x23445f144fb867e 0x15861808be28a67 0x279227dc4ef09f5 0x234432a84290b1a) (w 0x13bc63c4563925e 0x11442fb85708b17 0x181c6f1459b8c12 0x16ee1e4838e8b3b)) (q (w 0x34222efcc870f91 0x181c07b45eb89de 0x18d6004813681ef 0x101a326c06b1835) (w 0xd2c6c74407879a 0x4c0a346598b7a 0xb6479446698296 0x181c2788f0c8d47)))) (q (q (q (w 0x53401a8bd68dbf 0x19fa37ecc71028e 0x1cf632a86530c62 0x17cc3118bad08a9) (w 0x11f41c347718bd2 0xd400b8b528f13 0x51c0a6842d084e 0xdc01c855c8f27)) (q (w 0x25da3cacbf10296 0x17ec2284799823a 0x504431479d8bde 0x16261f985888283) (w 0x275a3d3c5730a99 0xf4c2e847ab865e 0x2b145bc844a8f67 0x1bc44147eb91c2))) (q (q (w 0x17844f647f38142 0x278430e480b81fe 0x161cc8004901b 0x16a22cec4f10b39) (w 0x12dc69e48258632 0x20fe20884269077 0x3572422c4c918c9 0x1adc72948479276)) (q (w 0x122406f89408d6f 0x3cc405484d87de 0x214e1dc879290a3 0x21562ad8c690ab1) (w 0x3782365c47d0d95 0x6dc37d88d1157a 0x215e1378a7c836f 0x264a42cc4b3087d))))) (q (q (q (q (w 0x12c4585485b89e2 0x3f630480fc90bb 0x5223ccc4b30f31 0x19cc50a4877806e) (w 0x22f61ad8538914f 0x235e07180f10d21 0x15b42b382510b91 0x23fe0358e7491df)) (q (w 0x27f2482c57903c5 0x9c42ec49318afe 0x1804482493d87ea 0xfbc06f89f8920b) (w 0x8a61148b2081bf 0xb3c16f84f912d5 0x3492167c499090a 0x13ac69242df89de))) (q (q (w 0x52c5fd814c890b 0x13e633a89888933 0xde24a0cdc113f9 0x8bc1d181cd0042) (w 0xe021bcc9fd0a92 0x10ea1c0c5dd0bb6 0x3894167495f822a 0x23942c786251452)) (q (w 0x1a2c3e0890b0f86 0xe0432242cf8f92 0x14a47788c608703 0x14942768d9692c3) (w 0x260633b851f1b92 0x26462bc83411899 0x151668985450875 0x24b42124993854a)))) (q (q (q (w 0x4f24cfc92f11a2 0x26ea09ec06100b6 0x1234285407580ea 0x33da4ddc3e7135b) (w 0x1eaa4e6ccfb0626 0xa421d47ab89aa 0x1722016c417005a 0xf3c58c49d7842a)) (q (w 0x105c0d1845708da 0xf5422843cf8c12 0x114a4eec6090ace 0x78a1eac3d107aa) (w 0x12ac1c749f997b2 0x28960358bde9447 0x28f6304834b15ad 0x28fe06680d50309))) (q (q (w 0x24320bac47102e9 0x12cc6a0490d8836 0xacc33c885c948b 0x13ac6b942b39d0a) (w 0x1e9e29687a690bb 0x257a539c0e10d21 0x12ac21c495f862a 0x2166088885894f3)) (q (w 0x10e2545c4b30a39 0xd5a549c41b0216 0xf0600480870782 0x58c21c80231395) (w 0x66c25988591952 0x2a7e12e82f89397 0x115a17ec12b05f9 0xe342624abd8266)))))))) (q (q (q (q (q (q (q (w 0x15fc6b24ac58712 0xe241e6899095af 0x1422149c29311de 0xc6468f464d8c9a) (w 0x54c1e484529323 0x2be62778dc90a36 0x56a04dc4b70135 0x95c0554b07821a)) (q (w 0x9b613689969617 0x30342e981d51d69 0x26ac485868b164e 0x1c3c38a84e109d2) (w 0x9bc17682f912aa 0x2c8626d8d5e961b 0x48252bc06b14ad 0xacc2ea4b338012))) (q (q (w 0x6c40788a7c8567 0x1cd639a8ec694fb 0x335a59ac2ed138d 0x87e2c98b2b043e) (w 0x26ac3c588bd1225 0x22f629487d70fba 0x6c60d887811805 0x1e0647485dd18a9)) (q (w 0x17f2595c3ef0ba1 0x334068845508e6 0xf3c06b85fc88e7 0x11cc21c843b08de) (w 0x35e2968609082e 0xd521e7c7070a15 0x28a2383cc6d1aaa 0xf6458541318262)))) (q (q (q (w 0x18402d8a549617 0xccc19680e4966f 0xf2447a88de865b 0x180c0bc4b45879a) (w 0x3c9c24c8ec296bf 0x17dc498449980d6 0x130a498ccfb0626 0xe841c683c916be)) (q (w 0x2d8618383d28987 0x16b44d5890b1dc9 0x127626d849c96d7 0x34cc1898c4906e9) (w 0x1144194855896f3 0x15b25bfc40b0bc2 0xd14296857504a2 0x170e2e185c90c12))) (q (q (w 0xe2a1a9c4f106a5 0xe419e438b8712 0x33d25c7c36306d6 0x122417e4b9186a2) (w 0x2e867648a8685fb 0x115419484c913e9 0x14cc3d74ba988ae 0xc961c583248a67)) (q (w 0x34321c5cce1086e 0x14fa4f4cd2b13d2 0x2fa474542238446 0x18943308aa1048a) (w 0x2cce0068b328a7f 0x33e21b80cf08ed 0x25da5d6c63704a9 0x2ebe20b8ce113d2))))) (q (q (q (q (w 0x2aa5d8c3df09b1 0x2cdc543425384a6 0x16b429985d2976f 0x66c086809a8a67) (w 0x9c1d583228137 0x163c4f289ec97a3 0x2796468892f0602 0x2b6c22b80d5030d)) (q (w 0x2b3c5d940d5883e 0xdbc3d341879176 0x15fc0fd81ff0ada 0x4da0fdc6010a5a) (w 0x13c42288b1f083e 0x941d9436f8c0e 0x11142f08290804b 0xa464d588e10896))) (q (q (w 0x2b1a1d9c06f10d9 0x2952563c1250252 0x126a567c1250252 0x20aa1c1c4a10706) (w 0x296c007449b85b6 0x12840e5800e8943 0x20ae20e8a2a8943 0x27ba515c4bb0ca5)) (q (w 0x2c642a441838306 0x2224050889497ab 0x69605b81a497af 0xec41d583a50049) (w 0x168c3d343af875e 0x15cc2968b1917aa 0xc441408cb88763 0x15cc3008abb0692)))) (q (q (q (w 0x12bc1c742818a5a 0x2bec7938a548623 0x29c6538829e8b47 0x216a57dc2a50396) (w 0x10444f6485b8c0e 0x1b3c36a8a6111ae 0xefa530c05b00c2 0x180c55643bf8aee)) (q (w 0x2bde2578af697b3 0x2c22480c6791201 0x10742424b098cf2 0x2af620f8abc890b) (w 0x27725a2c4f71689 0xf2c26149dd8696 0x267e180899e8987 0x20a25f0c3951c85))) (q (q (w 0x1ac09e4829823a 0x29f602f8a7c827b 0x1622149c6010525 0x924055458983d2) (w 0x2522055c0bd016a 0x248205ac6030552 0x3b6a124c4d30b5a 0x189452c43e787ce)) (q (w 0x15d418b854c9293 0x2fbe09a800e97c7 0x182429685751271 0x10fc1d689fc9273) (w 0x840074bf98a5a 0x3492010cca902c6 0x35125fdc60709e2 0x3ac44334bff8212)))))) (q (q (q (q (q (w 0x1492603c86d10de 0x1d3e57e85eb0e9e 0x3026050806f110d 0x302e0ce84b90e9d) (w 0xd5260dc1230305 0x146c69d845107fe 0xffe2f985e90712 0x2eea611cb450a45)) (q (w 0x21c5834bbb8e6a 0x1d5c2f18a96960f 0x3cc0d7885101fe 0x24bc4688adc81ff) (w 0x2a5e74b86e310a3 0x2ae256ec4b319cd 0x20ec6244c29863e 0x10642518ccc9077))) (q (q (w 0xe2400488cc985b 0x78e29688ef03c6 0x3672466c479169d 0x24bc3c683310a4e) (w 0xcc618081af0ea6 0x3a3c6c5ff0cf9 0xc4c1bc407380e6 0x245a1bcc52d1592)) (q (w 0x2daa617c4190946 0x30de26484530652 0x109c207841101c9 0x4d46ba40e5885a) (w 0x4cc20f8906987b 0x17ec40c8cfe9887 0x12fc21c89d30be6 0xd0c1be4819823a)))) (q (q (q (w 0x1bbc3ef8e8e989b 0xcf44f687290eaa 0xf8401d855716a6 0x5246018a6507d2) (w 0x1ebc2ec8ac10ba6 0x9bc35e86e30e66 0x1ac18089e50b1e 0x51c533814c867b)) (q (w 0xe1c5b789ac8fbf 0x26b676684d10996 0x2a82533c11102c5 0x29b448582d909ba) (w 0x1ebc3d682eb05ce 0x1034312830512c6 0x29b612289a492c7 0x1092380c3490e01))) (q (q (w 0x1e3c3aa82cb14a6 0x15c45a985270a72 0xca401f85ab0486 0x3adc532830503a2) (w 0x1ccc3d78c031582 0x1ac137858f0dc6 0x74e0e986e68487 0x2a7a29cc57914b9)) (q (w 0x1b2c5b745719786 0x231c3d346e78b1e 0x3a5c0e881a715a2 0x1ac4f889ff03e2) (w 0x1e3e044837e8eab 0x231e17684db1431 0x286609f89e31ced 0x1ec252ec625118d))))) (q (q (q (q (w 0x32fc2d58d590eaa 0x27d254fc26f07de 0x289a560c3df0656 0x31ba209c4cb0826) (w 0x27b40308a610bc2 0x15943384a27829a 0x2cdc5c0456588b6 0x2d4e5ca8387150e)) (q (w 0x2d4a5c0c3df0a11 0x2d4e5c983e71762 0x2e8a34ac10d0d29 0x98c6104ba38a52) (w 0x2bd63348af49787 0x2c163068b051c0d 0x123428083970c89 0x4ac5c58af4872f))) (q (q (w 0xde257ac4d511ba 0xca413243798aea 0x1f0c497868913da 0x2eb2132c7cb1486) (w 0x8847764bad871a 0x2db45f48e390a12 0x242c49d849d169a 0xbb44d287c10f96)) (q (w 0x2db62d680f4969b 0xb7e24282df071d 0x1932569c35115a5 0x105c2214c5189aa) (w 0x2e6e27b8b9a8887 0x27623dfc7bf1595 0x2b2e20b87c71d0a 0x23f262dc4f51759)))) (q (q (q (w 0xbec50b48fd8236 0x190c526843e942f 0xd143ff4a4d88f2 0x320c0ad47ff9ab6) (w 0x13d46b94c5d960e 0x12bc4ad4c618c0e 0x3a631c11712b7 0x30f66428e15187a)) (q (w 0x2ae237ecbb50df9 0x2bd47184bb59512 0x142471c83b70072 0x238426a8cd911ba) (w 0x52c3e5893b0f82 0x31963e686c50cd2 0x31a619f84ef07b5 0x224a00fc01f001d))) (q (q (w 0x1fcc4474c099812 0x68c33285c88fe7 0xc8c1c482af02a2 0x854117831b0a92) (w 0x35840838029039a 0x34742b9852d0c02 0x14b43a486968053 0x1ed4154884f0ae6)) (q (w 0x1e9c412854a8637 0x1a5a2e4c5730a5a 0xaa442785730ea2 0xaa41de46658f6a) (w 0x25645ea47498f6a 0x218c730800f01ae 0x15a41e8874901f6 0x14b430081f515a2))))))) (q (q (q (q (q (q (w 0x1ed415482ad0ae6 0x3442fe4749877e 0x398420b8977001e 0x191c32580fb10c6) (w 0xefc3a4854b0b92 0x34742b9852d0c02 0xc6c3da82a9055a 0x107c60a845081a3)) (q (w 0x3c0fd83450b86 0x39843da86010646 0xf520fdc5730a5a 0x364415838f026e) (w 0xfbc5ab88270312 0xac26f802710be 0x398404981fb0016 0x19e40a0864b10ca))) (q (q (w 0x152c17d83a90b52 0x15cc29686010f4e 0xc6c46982ad1a3a 0xaa406888610cca) (w 0x211c37f40278f6a 0x9ec06c8297135e 0x191c325838f0bfa 0x3112015c84f0b3e)) (q (w 0x1fd403385551872 0xc8c5e88391016e 0x107c1f7802b0a92 0x3f4007885f0736) (w 0x19e40a088651cc2 0xa3c43788d31a3a 0x213c0688861055a 0x7fc0e381a70552)))) (q (q (q (w 0x95c11a83d103fa 0x15a43328ad115ce 0x15cc3da802703ea 0x213c34b852d0c02) (w 0x21ba013c7b50552 0x21b468e8677132e 0x218c013883d04de 0x86c0b7800e8057)) (q (w 0x7241d682810312 0x32e43d389fd1a8e 0x36e421280dd05f6 0x14b44c68489081a) (w 0xaec3ef40678ae6 0x1b143ba8f27135a 0x2cfc0338757125e 0x24c54f85bf10be))) (q (q (w 0x218401588650cfa 0x20f468e85730a5a 0x278c431886d004e 0xae3da83bd051a) (w 0xc4c14d8bf91971 0x19e3da85731592 0x19dc38989ef10dd 0x347454f88650eaa)) (q (w 0x1ed4137828d13c6 0x19c42f8027107a 0x2e42015c3bd0056 0xec2033c35113f2) (w 0x35c1c78b19121a 0x105c03389dd001e 0x18042968573004e 0x19c0168a5a80cf))))) (q (q (q (q (w 0x278a016c5730a5a 0x1f944ef806785aa 0x15a451a81d104de 0x1ed42b9852d0c02) (w 0x358442f886d107a 0x2902049c0270056 0xaf4531819b015a 0x19f41a58ae7042a)) (q (w 0x15cc296860103c6 0xa40498d611a3a 0x9c157802b005a 0x122465340298f6a) (w 0x15cc691886507de 0x16ac016886110da 0xac6b0885f0126 0x1d54509402d804e))) (q (q (w 0x21bc014828d13c6 0x217c41e87b5005a 0x9bc013802b1ac2 0x20f2014c027107a) (w 0x21943cf80270fb6 0x1d444378d1d0cf2 0x2622013c5730052 0xc741c740298cf2)) (q (w 0xb609588628057 0x77c55f89730d55 0x159c2b585f90127 0x1fd42d5825900ea) (w 0x1d65a585d10bb2 0x17342308ebf0ded 0x24a068c59304c6 0x159c2b585f903c2)))) (q (q (q (w 0x1d406880f50b56 0xf1448584410282 0x14243bc868b0ee6 0x2eda03ac3ef09a6) (w 0x146437284131c12 0x2e2c1e2877511a2 0xfbc284877311c2 0x3304225409389a6)) (q (w 0x24c17f847f070e 0x1d41948b7506c6 0x1ddc47083c513e2 0x209c26985090ee6) (w 0xaa431782c310de 0x180422080fb0282 0xfbc01388670af6 0x30e45574075901e))) (q (q (w 0x3b8c2ee87d08127 0x24bc16889ed0aaa 0x30e438787111216 0xfbc4cc84870126) (w 0x104434840d18602 0x1c644978aaf13da 0x1dfc3ba805b00c2 0xfbc068850913e6)) (q (w 0x125443740d18602 0x266423c80d101af 0xc04407884f051e 0x3461f7802710ce) (w 0x21b410182a9117d 0x2e241fb850881fb 0x1c5c3bf8aaf1b86 0x13240a386c30d8a)))))) (q (q (q (q (q (w 0x17dc4a184510246 0x234c147884f0526 0x340c43780b5068a 0x3f43a881410406) (w 0x21942bd80270c02 0xaa4068416f8842 0x1142068c2030d66 0x1a6c19484c90816)) (q (w 0x37e24480df109a 0x56443180d110da 0x219c300816f10be 0x2eba068c865004e) (w 0x105c01383590716 0x5be3628a6882b3 0x209c3bf8d0b01d6 0x12fc2548a39071e))) (q (q (w 0x105c0ac84790976 0x3f43a8807510c6 0x18042bd8649101e 0x80c154884f10ca) (w 0x209a03ac0d110c2 0x3f606e80eb12fa 0xfd41be808f0fe9 0x16ac24e415987ba)) (q (w 0x2b6c00781e10ad6 0x141c23c897719c2 0x1aec362890b0efe 0x5645ce84c9082e) (w 0x275c6934159868a 0x3c0f08c6b0ad6 0x12a44bb8ab515b6 0xdf418a83cb071e)))) (q (q (q (w 0x5640a1805719fa 0x34cc5ce812301fa 0x218c6028345082e 0x9c3a880fb10de) (w 0x18042bd8649101e 0x80c154884f10ca 0x1d442f80d110c2 0x80c154884f0d2e)) (q (w 0xaa433c83bc80eb 0x1d42bd82031466 0x346691886e80eb 0x1b043d889f10931) (w 0xfbc16d812f1d8e 0xa34035858f02ce 0x1fd40ce88288287 0x12cc21f82fb1602))) (q (q (w 0x219c2c7883d023a 0x21940accb3f06b2 0x20f401388670286 0x29320c4c63d0842) (w 0x23445a8896701ba 0xe9420341d1835e 0x1d40c482ae83c7 0x2ffc0074189827e)) (q (w 0x2fd448241fb99ce 0xe3c3ee83410f16 0x11e425e84ab14b2 0x9c433858f03f6) (w 0x9fc0708dea83f7 0x9a43c88a550d3e 0x17c17d85d90eca 0x1c044db837b07ba))))) (q (q (q (q (w 0x7ec018834900ee 0x1fd441386e30f5e 0x280416e82cd03a2 0x163c41e8553035e) (w 0x7462bc802710ce 0xf7417d88d51d8d 0x1fd403b870106f6 0x10e20fec3491402)) (q (w 0x17e42fd8ceb1446 0x7f40fd420393a6 0x47410182a3034e 0x744427867d167e) (w 0x163c31e8075107a 0x34442bc802710ce 0x74627e818910be 0x2d4470687af0609))) (q (q (w 0x1bbc0d387a5156e 0x80c1f583e30546 0x2cfc320811d0e82 0x189c43782af04de) (w 0x154c0e885db0c4a 0x18f409f8075107a 0x15e401388670b1e 0x36620e8c18910be)) (q (w 0x12cc21c876b0832 0x21941578b3f023a 0x18f40c4885f03a2 0x1a420c4c13f00ea) (w 0x1a145c58c031e4e 0x1c3c38988e113fe 0x23845c585a283a3 0x8743bf87730d8a)))) (q (q (q (w 0x74412d86f10dee 0x134c16482d7143e 0x9bc40c8167104e 0x1d44432886f055e) (w 0x1d441e857911c6 0x21b409f802710ce 0xe9c74141d18312 0x59c43286790886)) (q (w 0x74403182af10c6 0x4fc0138075107a 0x5aa0c4c18910da 0x2344387890b0fca) (w 0x27bc43781af0e22 0x1d44432886f09a6 0x9bc031857911c6 0x1d441e82d510da))) (q (q (w 0x2a8a0e8c02710ce 0x21b40e888631a6e 0x62440789e305aa 0x11e44cf89788313) (w 0xcc440581451bbe 0x21b413781af07de 0x746430886705aa 0x7444328dff1545)) (q (w 0xaac300815302a2 0xb5443686170eb2 0x4fc4f18075107a 0x54601381890aa6) (w 0xe3c25a84030a49 0x19520e8c19f0bd6 0x2a8c2c681fb8972 0x7cc37188d10eca))))))))) (q (q (q (q (q (q (q (q (w 0xa40e887f500d2 0xd7439d41d1835e 0x6320fec06907e2 0x1fd40cc815b00ae) (w 0x202c06e814503fa 0x5440e888650662 0x185c2bc875914d6 0x62443086010aa6)) (q (w 0x21b413781af0556 0x278c03a883d05aa 0x5160138867027e 0x3e40c6805d17ed) (w 0x29ac198880b01ce 0x219c0d7886110be 0x1e4202ec83d04de 0xdec17d853d174a))) (q (q (w 0x1141a2808d0a4e 0x9bc0d7860100ba 0x19e4432875110de 0x20f416a886d1466) (w 0x9c433813f13c6 0x115c0aa8bca80bb 0x1141a285f708a2 0x1a40c6408d8c02)) (q (w 0x1fd4046885f14d6 0x28cc33c886500ba 0xb54137886d028a 0x20f409f89e3035e) (w 0x2184013886700ea 0x69c78b405d8312 0x23dc74b80dd035a 0x1cec33c86c50dd6)))) (q (q (q (w 0x213c15f8b1710da 0x1a6137880f01fe 0x6b4527847914bd 0x3fc427806b02f6) (w 0x23641e8867101e 0x293c35e84790ac5 0x2a5a0a2c0dd029a 0x5ec04681ad034e)) (q (w 0x9bc427806b028a 0x203c07f80690fea 0x2b82046c867107a 0x17ac57e838f0806) (w 0x21b419e81ad033a 0x1a43fa8863011a 0x3fc427816710ca 0x20f442f8a6b101e))) (q (q (w 0x12dc0c5408d90ce 0x27e20a2c19d0132 0x13bc51e84530bee 0x5141c741518696) (w 0x29941ee8734828b 0x2b6427583290a3a 0x6740a88145094e 0x163c19e80dd035a)) (q (w 0x23433c861710da 0x59c43280690fea 0x217c53580ff109e 0x219c03a883d0c02) (w 0x203c0c48861004e 0x209a034c86300ba 0xeac00782db01aa 0xdf429c8c4b0086))))) (q (q (q (q (w 0x1434288886d071e 0x238c71581510a26 0xd1422b84510af2 0x11468885f70c02) (w 0x21940b382ae808b 0x1744078069008a 0x9c03a883d10c6 0x2a7436989a8808b)) (q (w 0x2844368489081a 0x189c26588e880bb 0xaec02c81d280d3 0x1a45b7896b1982) (w 0xb2c1f583e300ba 0x9bc16c8a7d0e82 0x21b4244858f101e 0x4fc033405d8142))) (q (q (w 0x16cc2da8e8a80cf 0x124c13789630596 0x236050886d0902 0x1ccc121832b14c9) (w 0x344442f8a6b13ca 0x124c046886f0cee 0x21b401388670c02 0x15e406840d58142)) (q (w 0x1a6c528885f0c4a 0x219c2c7840d01aa 0x2844368865004e 0x3adc26e844481a3) (w 0xdfc1ba80570652 0x251421282fb060e 0x1f5c3ee86eb11c2 0xb2c2da83dd0fc2)))) (q (q (q (w 0x21bc4b1890f1292 0x1a6c42f85791a46 0x9c433858f081a 0x284436826f10ca) (w 0x13245ac8a5481ab 0xf741f085210a6a 0xafc3fa819d1776 0x21bc33b8d1110be)) (q (w 0x38c06a8479011a 0xb6c41380d101e2 0x19c407805d10ca 0x114050886d0b1e) (w 0x9c433818910c2 0x2332022c075107a 0x279450e819d01ba 0x163c16d8243104e))) (q (q (w 0x219c07f884f0602 0x21941f083e9107a 0x1761f987f507de 0x17443685d50281) (w 0x9c30083ef10ca 0x59c432405d8842 0x10840a080a10baa 0x21b42c78bba80cf)) (q (w 0x3fc427805d00ce 0x17641e802710ce 0x174033ca7510bd 0x19a02ec04500ea) (w 0x21b420684890d36 0x19e01388670142 0x29c2046c0a10779 0x1fd435c8c951952)))))) (q (q (q (q (q (w 0x29ac34d8b01092e 0x3740468a7510be 0x284436858f081a 0x19c432802710ce) (w 0x203c03a883d008a 0xb64529408d80ba 0x1f9c2f38f1b0596 0x279434d875b0f5e)) (q (w 0x29d417a885f10de 0x284436858f081a 0x19c432802710ce 0x2d3a033c045011a) (w 0x125c413819b021e 0x10ac4a4408d88f2 0x213c17a886f011a 0x1754436858f05aa))) (q (q (w 0x2b9406140d190ce 0x2344a487dd0f16 0x21b443382f510de 0x22fc06880dd0baa) (w 0x17440785d510da 0x19c4318a7514d6 0x2360138075008a 0x30e1f785dd1435)) (q (w 0x58c068c1351961 0xca40cc8abd08ae 0xfc434480570fea 0x280a06ac3ef16aa) (w 0x1da441380d509b6 0x582061c3ef0186 0x1fd40cc816301a2 0x280c5aa83f100ae)))) (q (q (q (w 0x107c3b4882709b6 0x35e443780c30816 0x21941f780df10da 0x29d442f8a6b011a) (w 0x174407806710c6 0x219c03a883d0c02 0x19f202ec045004e 0x105c69b897f1a2a)) (q (w 0x209c4c98aa880cf 0x3c08a8ce100ce 0x187c53a81350266 0x105c02286010c3a) (w 0x3062033c05d10c2 0x2ae2046c41713b2 0x2e440468d81022a 0x19c20b8a75004e))) (q (q (w 0x19e022805d10c2 0x23621d891f1831 0x213a061c2d512c9 0x17ec16a80d19c2e) (w 0x18c43680c3011a 0x1d4013806710c6 0x11402e886114ea 0xb540a1884e80cf)) (q (w 0x21b4046c83d10ce 0x18e42f886100c6 0x19c407808d10bd 0x1d40228a7510ca) (w 0x532046c05d004e 0x4bc42786c101fa 0x105c046886d02ce 0x9c433806310c6))))) (q (q (q (q (w 0x203c03a883d00d6 0x218453a885f00ce 0x18e432804500ba 0x213c53a815910bd) (w 0x1d74436807505aa 0x11402e886100c6 0xb6437b4027804e 0x1763ef89ac808b)) (q (w 0x1f62031c4bf12ed 0x2ea4091864d108a 0x1d61f7806780d6 0x19a046c167109d) (w 0x4ac6284067882e 0x3560ba81848187 0xc1207ec2d50119 0x23244b540ff84de))) (q (q (w 0x2846dc886c822b 0x56c34a8072825f 0x15ac224837c80e7 0x46c007414386f6) (w 0x1aa208dc06305c2 0x2c31a414585a2 0x54656a89488017 0x213a0aacbef0345)) (q (w 0x4cc0d14159976a 0x106453c415582aa 0x5ee55d8b2882cf 0x3a0c4cae51791) (w 0x38540878c951952 0x6360cc884f0556 0x312a0d1c4bf1059 0x13c0a141d19b32)))) (q (q (q (w 0x29c0d041438086 0xa8a0e9c52307b6 0x199c47a85f50a8a 0x80e0ce874e83fb) (w 0x2aaa10ec1231721 0x2b211acda51182 0x90e33b8981145a 0x131a12bc27d1a45)) (q (w 0x9543338389079a 0xaa44274255975a 0x9ee01f86e884d3 0x14441be8329180d) (w 0x254c036807d1c76 0x95c42f82a90b0a 0x2cfc4618a21001e 0x21b416a884f0552))) (q (q (w 0x17641ca83d280db 0x1c8443042578ba6 0x17a430188630142 0x19e442f85850c32) (w 0x2a641c7406d80da 0x19e4258898915ee 0x9c434427d90da 0xa3e2598bfe8503)) (q (w 0x19e430c86030281 0xa4e42f85850d2e 0x213c05a801d10c5 0x76430885f0526) (w 0xaa44e78a890875 0xe3c42f8343117e 0x2d600e84af0946 0xb5442782a912dd))))))) (q (q (q (q (q (q (w 0x312c03e8d8d001e 0x16141be837515ae 0x10bc3c7800e8527 0xa4c1a180b50836) (w 0x12bc251838f07f2 0x2d642f8585003a 0xa4e1898c2d1645 0x22fc2c282a918b1)) (q (w 0x217c00e80b5167a 0x217c036801d04fa 0xe3c6cc8c4c803b 0x1894244824880db) (w 0x164c0d9861a816b 0x18ac49041b384d6 0x267400489cc8493 0x10ec2f688cf155a))) (q (q (w 0x3524189857f004e 0xa5e3018ad884fb 0x10e214dc4e708d1 0xaa631984a9019e) (w 0xaae301841709f5 0x9c2ff84ed1759 0xafe2548360855f 0x2a9417fcb19198d)) (q (w 0x237c1e889f6860b 0x140218dc60709ee 0x274a18ec3e309a2 0x2c2c059432b8222) (w 0x18440958c648663 0x18443e088e11716 0xcfe19f8d66867b 0xcf21a0c4db1699)))) (q (q (q (w 0xfd478f433d89aa 0xcbc148434996de 0xa9e18982a68523 0x213a1b0c799109d) (w 0x19dc6da438b823a 0x6844e1836e8737 0xeae2448a5c874b 0x213a14fc29f109d)) (q (w 0x13d4383410f821e 0xa1c42743b1871a 0x47608e818a850f 0xef62da870b0bad) (w 0x1f3438c865b05f1 0x241a1dfc7c90d16 0x213a1e2c0d3019a 0xa3414541bf837e))) (q (q (w 0xa7614e884e8517 0x213a150c2a1109d 0xa8c4274117822e 0xa96152884e8547) (w 0x213a090c28d0241 0x40c42741198232 0x42e085884e8207 0x213a089c113109d)) (q (w 0x70c427411f823e 0xa16142884e8387 0x213a0e2c1c5109d 0x72c42741c98392) (w 0xac614682b08397 0x213a0e6c28d0399 0xa3406c43db922e 0xfc6589884e81b3))))) (q (q (q (q (w 0x213a1fbcb1b109d 0x2c544274403964a 0x104e5c1884e880f 0x213a20dc56f109d) (w 0x350c427442b939e 0x112665e884e8887 0x213a225cdad109d 0x35fc42744619b4e)) (q (w 0x36e06d884e88d3 0x213a0c9c193109d 0x36dc42744979ada 0x127664a884e8933) (w 0x213a254c75f109d 0xa3431f44ab9d2a 0x119e233884e896f 0x213a263caff109d))) (q (q (w 0xa3407d44dd9442 0x137e1468ab481f7 0x213a161c2c3109d 0x2a4c42744ed97b2) (w 0x141e486884e8a03 0xaca286c971109d 0x128442742b3851a 0xebe14683ae8943)) (q (w 0x2cca012c28d0049 0x2bec4274511851a 0x1466617884e8a27 0x213a1bcc28d06f1) (w 0x318c4274521987a 0x14d65ae884e8a4b 0x213a0c4c189109d 0x2e9c42741fd83fa)))) (q (q (q (w 0xa3614682a68a73 0x213a153c39b109d 0x26d46f0411d823a 0x179454743098612) (w 0xe6e00b80150852 0x10a64448027110d 0x2b3229ec52d17c5 0x2344497816b17d6)) (q (w 0x19842ed88cb0f86 0x242c33185b50b66 0x182c2c445458f82 0x1f2c52187cd0dd6) (w 0x152630687c90d16 0x3b2c15c870b1d9d 0x1f0c4728e250ba6 0x2a8466d87c90d16))) (q (q (w 0x183c76f87c11216 0x1d0c1d242b98c4a 0xe241fc858b07a2 0xe960a083530b3a) (w 0x10a621480a11125 0x2d9c4368af30749 0xe9601386770bfe 0x16f42b1cdfd1249)) (q (w 0x150c4a745678b3a 0x389c0368377064e 0x2624278836f0012 0xd4c1e883f90712) (w 0x159c193c59d0cea 0x22cc33a87bd17ae 0xb6c41a436f874a 0x350449884b30713)))))) (q (q (q (q (q (w 0xe964ad836f0c7a 0x15be31c82850bf9 0x74c05385c11a61 0x15bc0b980db001e) (w 0xc54217836d06e6 0x148c54c84b30342 0x3a06dc4f307f2 0xf44041837700ee)) (q (w 0x36c21d850711ea 0x9c09c8a310342 0x186430e8359003a 0xfe429182ab0bfe) (w 0xe3c2798a990966 0x14bc33b895b055e 0x20e1d2886b004e 0x2d8206dcb3d06dd))) (q (q (w 0x28dc49580ff1d1e 0xb6416581738fee 0x1bac46888e50f72 0x74e03281f10dc6) (w 0x28c3dc86af015d 0x6ac4b5817307ca 0x24ac66b8e8f060e 0x28dc3fb88d111ca)) (q (w 0x2b1c75c8b648147 0xb9405186bd05b2 0x28dc0d881d500ca 0x28a057c7f70a52) (w 0x2bc17c87110596 0x1fd403281d303aa 0x20f4137802710d2 0x90c0ce8d2310c2)))) (q (q (q (w 0x203c1ac801d01b6 0x25aa00ec36f0106 0x3b1c12283bb0b32 0x25aa032c58f01fe) (w 0x23947478a53179a 0x17dc67d40a38b1e 0xdfc023842b0942 0x3092057c50706ea)) (q (w 0x349400740db8c0e 0x105c74287c7019a 0x5ce42d84f10c0e 0x1ffa022c2cb0089) (w 0x19c20d5c3451aa2 0x16f42be859b161e 0x17dc2f9845319d6 0x74e1a2860908a2))) (q (q (w 0x163c2cb8e8d0449 0x89620b8b7283e3 0x2532183c61110d5 0x38ac4344315882e) (w 0x105c51e886886df 0xdd41b7838e86eb 0x32ea1b7c417129a 0x33c1c7437598ae)) (q (w 0x17a467084df08b2 0x115a067c315082e 0xb7c09b885d1892 0x194c33d8364826f) (w 0x5c60b882171a4e 0x854125870d0341 0x36646788c690b8a 0x1240b88477071e))))) (q (q (q (q (w 0x3c4a8844f0086 0x180c3038ce1086e 0x35bc20b81370bd2 0x5c618a836f0aa6) (w 0xe3c27580cf1ae5 0x3428080cd08b2 0x2542006c171062a 0x39a4082800f026a)) (q (w 0x194c43640cf862a 0x219c1b3892b0b1a 0x21ac30787c311a2 0x105c21b82fb0bd2) (w 0x4dc6b7836f0c06 0x105c067800d0212 0x3620b8439062a 0x22c4452858f0261))) (q (q (w 0x24aa067c8af115a 0x21bc433886d02a2 0x10ec06782fb020b 0x116451e80cd1b52) (w 0x105c1c782ab044a 0x12bc25184b108f2 0x389c00f40cd801a 0xc4c67d801f86ee)) (q (w 0x10d400f4109882e 0x4241128104803f 0x33c20b843b05f6 0x13bc51e8109003e) (w 0x366462482ab044a 0x12c423c8417071e 0x33400684af0946 0x129425a8c48801b)))) (q (q (q (w 0x336050886c803f 0xa82067c5c30be1 0x4163ce845302a6 0x308a084c5ef0541) (w 0x3540c5413789e2 0x23445fe899e81ab 0x68c44b41518602 0x225a0b8c2d505a6)) (q (w 0xb4c16a882d03f6 0x23c46068a468343 0x9ac1f083e91216 0x14cc696878704c6) (w 0x16b429483010ac2 0xfd413887e28347 0x9c407a41fb8b5a 0xaae087829e8497))) (q (q (w 0xa7a18ac3410c21 0x43c0b14341850e 0xd9e0888cfa86cb 0x3c57782b102bd) (w 0xdfc2bf834313b6 0x233c3a5831306ee 0xa8a1b7c4171a92 0x276c007836f0396)) (q (w 0x233c1bb85fb0686 0x2cfa0e5c3131a92 0xe3c22184bd0976 0x6921b7c1cb0832) (w 0x56c2a781cd0452 0x10c425e84af075a 0xd5c02680510782 0xddc1bf8575082e)))))))) (q (q (q (q (q (q (q (w 0xdbc1d788cf0626 0x352420c81cb071e 0x1df20d2c74b0bee 0x69401287a30b3e) (w 0x1d2c0e5838f06de 0x9620c85f70626 0x20d20d2c3a10989 0x15fc0e5c8b305ba)) (q (w 0x946cc81a5051a 0xe8c2d441cd8832 0xc4c1f689330382 0x22ca114c0250bee) (w 0x734088827d05aa 0x21ba0e6c229082e 0x1a2c2eb85ad1dc2 0x1ff4138860f0f92))) (q (q (w 0xde462f8843113a 0xf341fd83c90796 0x17b423c83a1071e 0x946cc83dd0be6) (w 0x7360e6860b0832 0x32a114c2dd105d 0x140c0da40cb84be 0x11fc19d425f8c86)) (q (w 0x7343d1877c851b 0xe8c2dd41cd8626 0xc4c2c1893306f6 0x352446784190bee) (w 0x28342dd433b804a 0x28aa1abc5f706f6 0x10642f9838f0746 0x1bc169882c86df)))) (q (q (q (w 0x194c25f841710d6 0x9c459643798be6 0x1bc42087fb0c1e 0xebe4858ca4874b) (w 0x1c641d789fb1169 0x9c42ec87b90f5a 0x212444f88ad1006 0xf2c1bc858d074a)) (q (w 0x15d41b783cd07f6 0xc4c0e683570afe 0x233c20b85f30bda 0x10640128d9907ba) (w 0x177a0e6c33b1a92 0x228c137860f0b5a 0xf7462f8843113a 0x1bc431435788f2))) (q (q (w 0xd5c333868106df 0xf2c1bd857510d6 0x9f41c783cd0792 0x73422181170742) (w 0x233c0128d990676 0x17b42f98419082e 0x5c2012cd490626 0xe842048ac500de)) (q (w 0x20b416e889682e3 0x32c12f85d8839b 0x1fc418e83f504e2 0xb7416688331046) (w 0x32c73988048197 0x1f2434587cb1276 0x8a445040cb8c1e 0x2a940e680cb0453))))) (q (q (q (q (w 0x11e40b883770686 0x12bc6cc87968197 0x1ec6668313185a 0x944af8d49001e) (w 0x97e1fd870282e3 0x2a940e68d690451 0x183c3e5893b04be 0x32e03d84790196)) (q (w 0x6920e6c5751a71 0x114c1bb8aa508da 0x1ec09a8347067e 0x2c410440cb8196) (w 0x70404f40b182c2 0xb1458182050166 0x2eb4058815705e6 0x11c423785f90d02))) (q (q (w 0x102419b89fd08da 0x6940288053009a 0x1d2c1bd8ac50742 0x182c06585830866) (w 0x1ec0e68cfb07e2 0x257c6a4800f02e2 0xc4c0128367199a 0x14616e88b2809b)) (q (w 0x72a029cb670395 0x1a04029409f857a 0x2a9419b809f15c6 0x5c41f883710792) (w 0xe84026831306ce 0x142029c025199a 0x20d2028c835154a 0x14c1bd857f05a6)))) (q (q (q (w 0x3c026807b07e2 0x941b3895f1a92 0xd0c02840538626 0x14c1bf83770afe) (w 0x3524007807b009a 0x257c1b3831307e2 0x1fca012c025199a 0xe5c29f404d8962)) (q (w 0x14e03b825e80a3 0x1de470890b128d 0x36a40c9810b001d 0x27e3468af480f7) (w 0x23844d58ac30889 0x2c626885af066a 0x12342ca8a830f6d 0x32e26a8e3911ce))) (q (q (w 0x38e43f68e2d1411 0x111c64787730ec2 0x1afc26985ad00ee 0x134c2d6807682af) (w 0x5c601c869280ef 0x2da0e4c1c90545 0x24fc45d40b784b2 0x73618d83048397)) (q (w 0x393a114cd990a35 0x3cc47b403f807e 0x25408c818a84bf 0x9f61f085d084e3) (w 0x180c14b848506a9 0xef470f8ee8852f 0x1f0448589ab0b5a 0x16ea15ec7c90d16)))))) (q (q (q (q (q (w 0x17cc228851b07fe 0x176c3948854858b 0xb36606865f0d62 0x8de38582371dd1) (w 0x354a16ec2db0199 0xe3414b42f396f6 0xe4c3c94297804e 0x29bc1514305885a)) (q (w 0x17746d88b7e863b 0x180c53f43378b5a 0x15fc691433b8afe 0x3c18b8d50867f) (w 0x17441e186ee8687 0x1c41a486a50a12 0x1bf401a848f08f6 0x1f343628bed17ba))) (q (q (w 0x1a2c3e188d1125e 0x1f2c49d8dc30f92 0x3e418440718c2a 0x176c648865281f3) (w 0x89c11143098c46 0xdac1db8baa8447 0x60415782288693 0x60600e82430cee)) (q (w 0x8a2076c0ed144d 0x8a6278867509f2 0x3666a680d91055 0x263a0ecc3cd03b1) (w 0x12c43b38651074e 0xd566e78bb28487 0xd5e3278b970ca1 0x16b44d5890b0e8d)))) (q (q (q (w 0x156c13d855886cf 0x4c0b843718ba6 0x2182009c36b06c6 0x28ec4304171988e) (w 0x2234050889886ef 0x21b4514886e8143 0x17740f587c286f3 0x218a0f5cce30c22)) (q (w 0xe36430837f8006 0x1b0207bc34501ed 0x2ac40a685571316 0xe4e137806b08ea) (w 0x20f21cbc3f31e31 0x17e414f420b8416 0x7160e2883c8743 0xa821d2c5fb053d))) (q (q (w 0x119a1d3c103050e 0x40c1a043af821e 0xeee4ba84568683 0x57c02383a508ad) (w 0x17d414f43a5826a 0x219455587f4877b 0xf0e546883c8783 0x327a03cc0791079)) (q (w 0x21a21e4c0270266 0x9442f43e59d42 0x4444e543ed90ce 0x81e103883c87e3) (w 0x105c69982a91891 0x96c74442a9868e 0x76e0ed8b8487f3 0x85c04b8a3f01a9))))) (q (q (q (q (w 0xffe224818a81ab 0x1c421182230425 0x21845258505152a 0x1f2c69988d11276) (w 0x324c30a885f0f86 0x2194220863d011a 0x201c43588670dbe 0x21a454a8ba280e3)) (q (w 0x1f2c0d588d11276 0x324c30a885f0f86 0x1c4407849710c2 0x163436f88650c7a) (w 0x219c1d183a9075a 0x1c6403886b0b3e 0x19c42d587c50ba5 0xba42c680710992))) (q (q (w 0x181c17b863105ca 0x1f94403886b05c6 0x25ac2d588c480e3 0x141426484cf0ce2) (w 0xf8c1f5893b0d16 0x185462f87cb0f92 0x11e431886070357 0x218c03781408427)) (q (w 0x19d443282130447 0x30ec4a7865310d6 0x2e6c33842138c62 0x1f2434585d30b56) (w 0x181c31880710c2a 0xb8c3f282f70446 0x2dbc26c40718b1a 0xe8e1688e8912d6)))) (q (q (q (w 0x24ec1d180710425 0x1854243847b0f96 0xb9417482f70356 0x1b7c43286070c62) (w 0x1c63f282e30446 0x1f2c362893b16a5 0x2184435860d0f9a 0x1fd40cc83ae8357)) (q (w 0x3b1c5a5883d130a 0x84e27e873d0b1a 0x135434686691985 0x12412942f78256) (w 0x94e33b82ae8093 0x39e2157cc090851 0x66434a43ad804e 0x10263038c5a875f))) (q (q (w 0x74a1d8c6070761 0x9c69741d389ee 0xbf617e80cc8833 0x49a214c0271801) (w 0x34c2394127804e 0x10be2688ac081a7 0x8da218c2731669 0x18142b24237847a)) (q (w 0x1a623e80688867 0x72039c19900e5 0x34159401d8c16 0xe6e078839a8567) (w 0x1e52162c5e90589 0x16b458644358a52 0xab6156883c8877 0x9dc41e44438c42))))))) (q (q (q (w 0x6fe0df883c84ef 0x20f2222c5811079 0x15dc41e444f8b0a 0x11662c1883c88af) (w 0x20f2233c57d1079 0x22c41e427584ea 0x23e047883c8117 0x20f2048c0911079)) (q (w 0x20441e4085810a 0x1f603e883c8103 0x20f20e1c1c31079 0x77c41e41dd83ba) (w 0x7860f0883c83bf 0x20f20e0c1c11079 0x22441e41c7838e 0x7d60fa883c8113))) (w 0x20f2100c2011079 0x7dc41e41ff83fe 0x3ef 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,1477231810236194886),(3,25389360799403214108672004),(5,10201784453),(6,123709488275657),(9,123624766480036293507194898),(13,3578997139463481761797),(14,77078208505925740832948372),(15,9335065932723656401095),(16,6789145001034830217362),(18,125908377215129),(19,2040039),(20,139104932864219),(21,1031444175261311109),(22,14361501719),(23,623991905946860888497117528197),(31,2619698892536864374823),(34,27448549422),(36,113262516691087),(37,13825794191),(38,9335047914476721348704),(40,63478344985927296229833876003705536590),(41,932355636938809479),(46,871594417076403652993963204628),(49,1139528917520195732),(50,63145794607968738407348222335977357353),(51,609131486949961250117997895705),(52,563009333559517271),(54,70125999554378543873982599),(55,139102516093015),(56,139096341782591),(57,5792966772361092284561),(58,74356870952060642312658969),(59,15237582618668124790806),(60,84121834545192),(61,8449577176790337634356),(62,110510113611816),(64,79723788017704),(65,77077322994643010936012920),(66,84121834528808),(68,110510113595432),(69,84122371432488),(70,8412152194057900466201),(71,110510650499112),(72,110511187370024),(73,11806488217659478999093),(77,1013422626637553797),(79,103373488217656165558485017),(80,1144053407936053374),(81,1032479775422495258170081263660),(82,762659319474213650280250245124),(85,62871743399174749788635270),(86,123709890871453),(87,70126147105815334437290036),(88,1860043277463117903),(90,4686036001307006525525),(91,7674498634683864121393),(96,20605001558681801257884886238576558084),(97,3579060207452598640665),(99,1035951073020338263),(100,12544200348019135275027),(101,563003285574361113),(102,8322211925),(103,9371986446866886279369),(104,959367887646302260),(105,9076816018191837995155),(106,6383294111765681569937),(107,139104932823166),(108,76473634906646785942020149),(109,9408839394920943370390),(111,74356870569256874620395593),(114,102762089251001896586608646),(118,484618588364562009499214416022656036085785),(122,495449291633590320),(123,9408879932815282159817),(124,12545173134338767101957),(125,1139537709519003701),(126,8412278300897062494233),(127,1657393389731881001),(129,84122639949876),(130,549710364511162460422177718324),(131,70126147164364328548991125),(132,1112490274037334068),(133,117107988783156),(135,86321931657268),(137,84122639835188),(138,63145226128560959319472702295252516908),(139,117108257234996),(140,86321663090740),(141,1139528917520195718),(142,8117526747124300087348),(143,117107988668468),(144,5756068780064155664437),(147,139653479858239),(150,3800452665380647936007),(151,1531277205459083284),(152,572025880273846364),(155,9445881507353758130336),(156,14362542231),(157,4685936921015491215398),(158,124825391345890243593314313),(160,16980295892),(161,70126220915305778919956615),(162,4685972943763988234293),(168,15385147562958229413924),(170,1040453574142926980),(171,2576173059926923833435829370585110),(172,7933059319580740075572),(178,11806154907851109220356),(179,120410818715796),(181,115465550426990251707187236),(183,238054401056788),(184,138552692973661),(185,1148557008301646037),(186,121508518387858),(188,1108007568553976006),(189,74357498236005668173193351),(190,222122824155189),(192,5172631011987813830260109830455416),(193,571983542633021448),(195,572013784303648838),(196,1032497608812508673511202136116),(198,9187446908949172985908),(199,1261060126694121492),(201,968391031362986036),(208,9445795938960769990709),(209,38387379733410690221285438),(210,9298167940976811319452),(212,66526963793993),(213,1117009262330585113),(214,85772108210197),(216,32644723813277031559536645),(217,495452590638014509),(218,4612176960270029504558),(219,15385071001762416197637),(223,95118829191208),(224,125905692565544),(225,90718635196456),(226,125905154768936),(227,125905155432488),(228,1031422182813761588),(229,4685936918816468205648),(230,633902378470199078831137661138),(232,8560302679977648242821),(233,1148544913002586313),(236,9076843046387410673871),(237,732949363769258257375692136484),(238,96218475716648),(239,127005338427432),(240,127004801294376),(241,1076483470271250573),(243,126455716831366),(245,4612231013362102345796),(247,1657394488773574697),(248,37782953514402599168942084),(250,101716034101288),(251,128104313167912),(252,1261037035473543173),(253,38387195238944505527083025),(254,42540468488704678120736752741651742772),(255,101715899654184),(256,128104178720808),(257,9445746396616157536401),(259,8560118003803140194344),(261,8560118009300698333224),(263,111234163051921926785728553),(264,1477232909882040388),(265,7464553206765211209080389111513140),(270,1040449725516537879),(271,13578406989543475290157),(273,16980295801),(274,1148536116775346377),(276,9408979012007419896009),(280,15906668685),(282,3579082704007037354001),(283,14094924830806597050415),(288,202326179127313),(289,9445872501804441968840),(291,495455339148984400),(292,4685968444013859799131),(293,4058720597062371844113),(295,193520556761168),(297,140204444491995),(298,42540468503563585849271541239979344028),(299,911156513711617640744901541932),(301,175930383654953),(302,26575626284),(303,10330559527381406785553),(304,21475221521),(306,62644859323837021561507459522722603028),(307,9335079443514820132892),(308,136901614182452),(310,572025877991596049),(312,8117288054693976645684),(314,97318524297256),(315,97318390079528),(316,97318457409577),(317,2619698894186131816487),(318,1657385143260274761),(320,2039910),(321,83568588398613),(322,12550823988),(323,12013690932),(324,9335160511064274591891),(325,102266595065909),(326,29319882571365127322697757),(327,123709353599123),(328,124832438024648248009498664),(329,8560320698225253752968),(331,1121520016971981000),(332,18858098736),(333,69825901289545),(334,101167016476724),(335,101167016345652),(336,828760198978109492),(337,97867541938228),(338,101166076821556),(339,9408961009154117541940),(340,9335052418626105188551),(341,828760198508388404),(342,136901614051368),(343,1139537163924963430),(344,136351858360373),(345,626472923923402155504591634485),(346,136351858229289),(348,572025880273862764),(349,1842018978516606982),(350,1697926885419909167),(351,140754468692181),(353,1139536064345776180),(354,633901168695811224612172939479),(358,520010942184143744762766819401204899364908),(359,1697926886896476189),(366,5839167517),(367,9076811512392852275335),(368,139102516387987),(375,1720444884026638383),(377,154488766275601),(378,140204444491960),(379,846835615257633338426519003161),(382,53332153114649),(383,8449599697538193727694),(386,841883854916015371039973515284),(387,3080440),(388,13135221312141459759172),(389,11953981098307493601284),(392,1013431426824708302),(394,8523817057),(397,9445881522746920943823),(398,102765262446774642578849844),(402,76775202269755489650253956),(403,631425893080150267528134336664),(405,959379434061930649),(406,31133160651856074234175506),(408,72239811696543703319511174),(411,115465624749957576580194387),(413,9335174023513431007433),(414,4612231007314452742169),(415,1148554809546907849),(416,101165338615860),(417,69218677923804570446872710),(420,99135643833551885590626312),(423,1044961022799651021),(425,9408979014756534509774),(426,4686022490508392906822),(427,1153060609606844588),(430,15975119085003753037832),(432,1013428127953821748),(434,6789122481387425824820),(435,1860056472005099558),(439,139102583955577),(440,7464813132461388048336281395363880),(442,609131486950461216205479379079),(443,116558702321757),(444,1711507513289834588),(447,14362288213),(448,114852565035852490252918857),(449,12839492374438441811996),(450,59243416400319521383055493),(451,224306412503116),(452,136349911851128),(453,117108525670452),(454,14363033721),(457,3800466168482948653076),(459,202317387866129),(461,102770058244427991996243973),(463,7647077554179324191286885519400968),(464,124806918996020),(465,106389051199803418825105454),(466,74356870834997843360538676),(467,828752501658509364),(469,69827377766485),(470,9187478466036428816584),(471,707149264204210309),(472,1148544363515273416),(473,117106310848599),(477,74356870952117822085546116),(478,138001058529332),(479,1697926884883038256),(480,193529080053852),(481,1121531562514907176),(482,1148541614467227795),(483,85767611654165),(484,1121514518138265747),(487,3579082725447514112020),(489,4095641104608263618604),(490,131406069620886),(493,990909030103982132),(498,1035897739793850441),(499,1585320400853246025),(502,117108256833608),(504,1013427026496037017),(507,968391031027605556),(508,1842148177978236969),(511,8117288054693641109556),(512,119860794826897),(513,8449437545956878884916),(515,124806919127092),(516,1153061707776221399),(521,564567156693471051242527760436),(524,9445881521099935301838),(525,1026937826451808308),(532,77078319285472674971369662),(533,117107988676660),(535,436896997912944648),(536,69827377815569),(537,5172633488774476053746941877870742),(538,13209129821303329726471),(541,69825901404201),(542,3320765255821773955076),(545,1153058409375014952),(546,136904835899432),(548,86321663098932),(549,1153058408234164276),(551,136904835670056),(553,122060220711062),(555,128108608659496),(556,128108474212392),(560,9335065929424986906676),(561,222104905981993),(562,544958096578084881),(563,128108608430120),(564,7859141735599247138868),(565,126035018123768025208995866),(583,1603340847749865477),(586,140204713124060),(587,990910129816936500),(588,9187523500929902125108),(589,116558702551124),(590,6789122479187865673780),(592,70126147164364874680680500),(596,1153060607123234868),(597,135802035404852),(598,109961632350261),(603,8264825944947502260245),(608,9335083938325132976273),(609,76171514123198172359172303),(611,828752501926993972),(620,193520556703823),(622,101165607051316),(623,5756068781163868618805),(630,1121523864993734708),(637,9076811512392852299977),(643,117111142899764),(646,117110337593396),(647,1139548159779528865),(648,702645114753835061),(649,1031425479670808628),(650,222854899623056136559195734025),(651,77681785940469776760602760),(652,1013430326977044532),(656,7933005276386017091636),(658,8301994212603360124980),(661,13429788191944442880044),(666,126037305551558362182262836),(667,77380661434361470485561501),(668,990909030104014900),(670,1040457421494190213),(674,7646782887875503574943882038165557),(676,1031390840020606993),(682,27112415278),(689,140204712927438),(691,1148557008704381143),(693,1071984270166769830),(696,96724396128683970884083737),(708,911223011752837792160704438289),(718,1148557009174143191),(722,3579082725447514095624),(723,9335079442972044279980),(737,9372022475663905243337),(739,16040902799),(741,99135717629532080812924953),(746,1139547610023649464),(760,1071983720276877513),(797,9664667710),(812,9408884439714182652111),(814,115461750888668850079776862),(820,153933305790469),(822,1153061708313116862),(823,7379260634969089433685),(833,9445881522749001547966),(834,3449113),(835,216055242866692),(837,3481969),(838,188022595969049),(839,213858904293420),(840,222652312633348),(843,2064437),(844,3579082725450735730696),(846,3578997151558109806600),(847,3547445),(848,3579082721599223398408),(849,26576134190),(851,1932095923027591238),(854,139103322218524),(856,216057927548972),(858,1603338098971279396),(859,495449290224156720),(865,3514649),(866,3547417),(867,3318043),(868,3350811),(869,1711436585126076507),(870,3547423),(872,3252517),(875,3350821),(877,3252519),(879,1148557008301646014),(882,436899746289336328),(883,15054254600731650433105),(885,3547433),(886,213861052039244),(888,217707194990636),(889,37480242601799905253621788),(890,222105241501740),(891,224854020571180),(892,222657145061452),(893,3416373),(894,7140250064340636100043042510282772),(898,6004316229888901275515296751599620),(900,56494725369673081465992047972109565956),(908,3547457),(909,139102919499972),(910,153937466564628),(911,1139527814249865237),(913,3318085),(915,881516674855433495610571014148),(917,3252551),(918,3318087),(923,3481929),(924,2941257),(926,1139547061006106844),(927,222122824081425),(929,140204712927389),(930,140202833051701),(936,140204713124072),(942,1139547610023633080),(947,1153060607593455812),(948,3726679198787932069917),(952,14094442994028134785086),(957,2891897),(958,16912711733),(960,37782916796577930048872468),(961,1148541615004664012),(962,140202833862860),(964,15053106167432971141196),(966,1157563659411448032),(974,122060220711091),(975,1121522209820368993),(976,3285357),(980,1950106472306515993),(981,463924093772177430),(985,911156513711604124449669333036),(989,1860053722890649650),(990,1153060607929000084),(991,14094924830806597419078),(995,1139534415078768788),(999,202317387915312),(1001,544983388566921241),(1002,1564845),(1004,2951807853050911178760),(1010,2080831),(1012,5192923292768438699446070352977961),(1013,8377269068686499480202566817071126),(1017,1139533865389334624),(1019,136904834842696),(1030,1153058410314539060),(1045,9335160511064878801074),(1053,557140121105158536195325821085),(1055,1531274456545263635),(1061,125354795573348),(1064,15385039467770273890324),(1065,6896712540378950556703518051475476),(1066,886463599641378489965073776712),(1067,184667377609375752),(1068,1013427027301343385),(1069,1148541614467752086),(1083,10330352335408188260359),(1107,1148557009912398039),(1116,12618036868861838114889),(1117,210015244574814),(1118,115154243088435036375621705),(1120,2892057),(1123,69827176439900),(1128,3416421),(1131,1824004580007124998),(1132,3800466176181677662233),(1133,108313439240333),(1134,1540284404713701401),(1136,3383639),(1138,3416445),(1141,4612235513113774637133),(1142,27448000561),(1143,76775866388575340004491462),(1144,1720444884832018494),(1145,8120680465),(1146,1153061708313116883),(1148,109959283744855),(1149,1139534415614607388),(1150,117108525670534),(1151,84627943648308485461057558),(1152,9335174023513430990996),(1153,1148557009039925468),(1155,1148541614467727510),(1156,10367534088020646502422),(1157,3383679),(1160,4686036004056188289104),(1161,1612349146651205702),(1162,69827109249049),(1164,139648446742581),(1165,279249566853939220),(1166,140754603188444),(1169,210562987049040),(1170,140204712927452),(1171,1148557009912512744),(1172,8191322753158112985223),(1174,13134536690778379984932),(1175,3416405),(1178,3448953),(1179,12986944728737325309961),(1180,1040457422434017446),(1181,3514721),(1182,1657384043010138129),(1184,9298203974172413665476),(1188,1711437685778587740),(1189,29319919527918515213860884),(1194,572017632124321840),(1195,1148557008704381135),(1198,1032519373351505834276999733268),(1200,1612464595372122159),(1204,226505905651792),(1205,3320765255823988736044),(1206,140754200223928),(1210,968384434159108228),(1211,120960709206164),(1213,21476401200),(1215,121510330744989),(1217,436900846270660656),(1218,101715093651496),(1219,1044947826982305928),(1224,1031448024021835924),(1226,3579073718797545291780),(1227,69827377684528),(1228,3579082728199984545812),(1229,1148557009912398008),(1231,15385039471619370197028),(1232,140754468700269),(1233,3449209),(1234,8120680496),(1235,3023169),(1237,3383655),(1238,1837662170403053655),(1240,140754468946013),(1241,139103053660317),(1244,140204712927445),(1245,1585335794821341257),(1246,7674552683927042113669),(1247,1153060609606819997),(1248,981901830849675412),(1250,1387176308752285716),(1251,572025879065509936),(1252,968358042658717828),(1256,1112516666678870180),(1257,959379434061930644),(1258,436899747228958790),(1264,136901614051380),(1265,136901613223960),(1266,15385147562958229413908),(1267,8560320698775009566884),(1268,9187478466036428349572),(1269,3137879),(1271,21475876912),(1272,3449161),(1274,3579091732649990471688),(1282,436900845800964164),(1283,38085258954455229361668140),(1284,37480131907821365579317276),(1285,1535771458297954312),(1286,9335097462319832735945),(1287,9335097462319832735908),(1288,1720444882952634419),(1290,140754200363223),(1291,13134969046239419998249),(1292,9187509991233014669364),(1298,544975689837912086),(1303,27112357917),(1304,101716101103669),(1307,15301845101),(1308,193520556802121),(1310,1040455223410835663),(1312,9298226487218318581908),(1313,3514697),(1314,8449622212786611527828),(1316,12101424440460527869977),(1317,193520556818449),(1319,3394583752915957219336),(1320,37783433354950489835978772),(1321,37782363340203724858834988),(1322,218254266122244),(1323,1535767607859421204),(1328,102769504914180970155024393),(1331,7859141725703172726920),(1333,125357748035653),(1334,66527902957615),(1337,14942101404230292127748),(1339,1261055729318830105),(1341,1477234008990990404),(1343,1139547611433074913),(1344,9408965512754617892927),(1346,1612345298024325127),(1347,217709342736460),(1349,8302034749398522790045),(1351,11363577184513824161817),(1352,1333121018595975206),(1354,1585320401457291293),(1357,1261048031395127301),(1358,3394583760612538630164),(1361,1278005),(1362,139103053717710),(1363,1148549312122708154),(1365,193520556802065),(1367,222122824687669),(1369,120960574455877),(1377,1612349146651058246),(1379,283750967458062340),(1381,9335065929424986906758),(1383,218254736023556),(1385,631419243840523382536120090759),(1390,1013427027636887685),(1391,69825901371440),(1393,1121531562515046584),(1396,32644723813290777401393160),(1397,38387490413869084560539692),(1398,74357498236005668240351430),(1400,8523817001),(1401,1139547610023633044),(1404,77379554481079565893968025),(1410,4464575984433589985302),(1411,7416311779893550694533),(1412,1139547610292166869),(1413,16040190086),(1416,1035944471051493460),(1420,1031444175731146949),(1422,1153060607928934560),(1423,1148541614467629206),(1424,572017632325795902),(1427,1612349146651205670),(1429,1657385143260422217),(1431,8117310574342186369157),(1432,1612345298226036774),(1435,1787969185918369801),(1436,210015244755031),(1437,8523817008),(1438,1278077),(1439,2064540),(1440,138553901416550),(1441,138551888150600),(1442,1153061706769506511),(1443,544994933439070225),(1444,1585320400316342301),(1445,202317388062737),(1452,423386198627786759),(1453,69826371108912),(1455,1121518367436087494),(1457,1044949476249731207),(1458,31131979875570177766735876),(1459,1153058410315161801),(1460,139103322153086),(1461,1860056472005165118),(1462,4685936918816468107312),(1463,224306882363473),(1464,139104060407987),(1467,193520556802139),(1468,626467786025530756280627101897),(1470,9798975495),(1471,108207937653510898394652755),(1472,1585320401457242185),(1475,1585336894333083677),(1477,1540282755445891091),(1478,9445881522747390746814),(1479,812187196989031197201966637124),(1481,193520556793941),(1482,153937332346899),(1484,8302034753246343700625),(1485,140202699579596),(1486,1040453574143418569),(1487,1139527817807634633),(1488,27204041048639637018427396),(1495,1121518367771648213),(1496,193520556695625),(1500,21475229743),(1502,62871559003799854209179781),(1503,1531345375045763092),(1504,193520556802125),(1505,11806479206610792710191),(1506,1585335794821406800),(1507,9408965508355497582782),(1511,60479649857553),(1513,563016480653590596),(1517,13209454080476299665487),(1518,66522131365896),(1519,66522131382280),(1520,37480131907821365780660252),(1522,1603336998922854436),(1523,2515249074903823188992562502352900),(1524,210015244501051),(1526,66522131382292),(1528,1612345298225651719),(1529,990910129817288852),(1533,1148541614467727495),(1535,120960574529683),(1538,1040449725718405270),(1541,9445872500154502979729),(1543,871594416043331936725246484505),(1544,1044945627757215825),(1545,84627943580750642961260569),(1547,96724396308848297212452889),(1548,8412674679794329354372),(1549,680113365942738952),(1550,222105241526313),(1551,175930383663151),(1552,11806479206610792710192),(1555,1860056472005361702),(1556,1031442526463230085),(1557,13245091034087286947865),(1558,1031448024424554697),(1560,8560329699926614810760),(1561,140754468921564),(1562,9076798001593969737874),(1563,124829523650771927402537022),(1564,1824027674583752780),(1567,1657393389127729200),(1568,1585335794821480533),(1569,1148541614467260563),(1572,981902929958609095),(1573,1044949476249747589),(1575,139644889735209),(1577,69825901371433),(1578,3579091739247865643028),(1582,60754426100887967289737362),(1583,66526963794000),(1584,140202431144086),(1587,1067478469435760772),(1590,140202431144134),(1591,881501563282706316697627066372),(1593,1076486768202145926),(1597,126452360814633),(1598,4686036004056188305456),(1599,1139547611433017528),(1603,233653603532848),(1604,31133418946813199999639560),(1607,3579091739247999860758),(1609,66526963810377),(1611,1657384043010195473),(1612,436899747228958742),(1613,59380138213393),(1614,609136020496080754009288392838),(1616,1612345298024783945),(1617,1720444883556876350),(1618,210015244574817),(1619,495449291499372592),(1620,828750302635262087),(1625,86321931657350),(1629,1108003720128938134),(1632,1842020078028251140),(1634,120960574963781),(1635,120960709206212),(1640,1153060608667295957),(1642,12544240884268099248148),(1643,1603340847884836900),(1644,563003285842878486),(1646,83021248274452),(1648,120960574963845),(1653,9408884439714182586569),(1657,8781695141208057897161),(1661,1031441426750709908),(1664,8707908163812835532964),(1669,1108003719927685270),(1670,1121518367436087446),(1673,117112082899092),(1674,1148544913002610895),(1675,9408960992110882447510),(1681,140204444549345),(1682,1108007568553951367),(1683,130307430326444),(1685,1121518367436087431),(1686,4058770140507771895876),(1689,1139528917520589001),(1690,1139527817807241369),(1691,1139528917520195737),(1693,138003609215111),(1695,8449622213886123122823),(1696,1031445275242733716),(1708,202317522141225),(1711,4685968444013859700798),(1713,990910129816969369),(1716,193520556802135),(1717,609136020754357694537387278470),(1719,1031445275377049801),(1724,140204713124024),(1737,108209708004949294739423238),(1740,123709689569481),(1742,13134536697925339783204),(1743,12818784304),(1745,4685909894469320687636),(1748,1031442526463664276),(1749,13578389044424063328273),(1753,1148554809748234424),(1761,193520556744781),(1766,1139534415213011092),(1768,8301940153461960220805),(1769,1878069770868924493),(1770,1837521980522930254),(1776,11363649242107861958661),(1777,9408979023553500029150),(1786,1540278906014343187),(1788,14093884496543895789647),(1790,139103322218702),(1807,202315508604967),(1809,4686022490508124471376),(1810,1697926886695206991),(1813,1040455223679312073),(1817,123709689569425),(1818,1022438075987951764),(1819,153937466564616),(1829,21761550277852453192908804),(1830,21762140573662811898560516),(1831,2140029502325107515398),(1835,136905774579814),(1837,8191322730618124664967),(1845,1540300897388216345),(1846,10920927384338698674184),(1847,9076870068535266394247),(1850,10330559516384411435016),(1851,1121522215726686392),(1854,1153058409174081720),(1855,12101528030949210136644),(1857,1139534415213011140),(1858,1139534415213011077),(1860,27447959598),(1863,1711436585126027349),(1872,572013784035156041),(1874,563005485268770889),(1877,193528878342217),(1882,4021845121114304888878),(1887,210015244632123),(1889,12101424440460393652249),(1893,1711436585126060123),(1896,1720444885033345118),(1897,4612231010613927256137),(1900,1657385142253649997),(1905,222109872152620),(1914,202315508613165),(1915,21475344401),(1925,66526292156436),(1939,1261055727171215367),(1944,1333091880732368901)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f2134c2691079 0x81441e42098412 0x7960f481e4840b 0x161a0e7c1e9039d) (w 0x7a4518446d83d2 0x7a60f482b088df 0x2dda0abc0cd02ad 0x7142a642b188fa)) (q (w 0x11ce156861e88e3 0x2ec417b44758c06 0x23843e686c5067a 0x18443e5893b0f82) (w 0x258452a86a285ef 0x245444b433d886a 0x2fc401b8e7488ef 0x235c41f869088ff))) (q (q (w 0x1fb43cd87be890b 0x56c0f48090894b 0xc5c01741e982ba 0x16bc13e402f838e) (w 0x2f402080b884fb 0x3ec03782ae8083 0x2ce443640b98882 0x18343e0890b0446)) (q (w 0x128c1c740fb8882 0xc5e0458160855f 0x3a251caed0a39 0x170c1e6817b1896) (w 0x18242f885750a5a 0xf40a4417b868a 0x26cc39e40398072 0xf362228474807b)))) (q (q (q (w 0x3740798da91105 0x22403e800e88eb 0x12be16580a28113 0xeea0e6c4170399) (w 0xa74089814f0bf6 0x32ea1ddc341054a 0x10c65d44b5993a 0x9a430f44bb868e)) (q (w 0xcdc3dd44c5889e 0x328a19bc9ab1216 0xfda267c90b186e 0x44c20144f3863e) (w 0x12660e284988807 0x13e608981c30549 0x1c3a280c44f0c3d 0x242c32e44cf899e))) (q (q (w 0x12d2291c6e10a07 0x11c65d44b5882e 0x71415040438086 0x11e4c2841b050e) (w 0x81a150c4450931 0x22720f3c20b03ce 0xe9c00742078536 0x80603c80850402)) (q (w 0xa6e0d7892d0fd1 0xd0a1abc7d506ad 0xcc21a1c41f1252 0xd5a198c0090102) (w 0xc6c5a286310686 0x13c42ce8dfd07b2 0x7e36f8229003e 0x181c2788bfb1ad5))))) (q (q (q (q (w 0x10e468982ae8453 0x78c05942af8856 0x171c2eb82590176 0x2a040be41e38b56) (w 0x2ec464986f90992 0x8ca18dc3e71726 0x25e0e0809704ee 0x1fd404581e30635)) (q (w 0x1c6449d868b1b56 0xfbc3e687cb0f92 0x219442f88610c2a 0x182c34086310c0e) (w 0x217c1bb81a88117 0x7042a541e390ca 0x21400741c18b42 0x8ac117820a8467))) (q (q (w 0x1fd4120831a8417 0x1c6449d868b0332 0x1f343e587c903c6 0x217c43086150116) (w 0x182c340863110ca 0x182c34082230c0e 0x11e429a88668117 0x1a2c2638213038a)) (q (w 0xfbc3e187c903c6 0x219442f88610c1a 0x22c109c9850c16 0x203a045c60b0d02) (w 0x182c432885f0356 0x8be348817c8357 0xca40024241958e 0x22e04581aa84ef)))) (q (q (q (w 0x1be45c682e302f9 0x324c1f38b930992 0x1f2c38c893b1762 0x217c43086150f9a) (w 0x1a5c11188650116 0x5c40d4408b8426 0x22e432808b10be 0x3084109c8ed070d)) (q (w 0x22e04581aa8637 0x11421a1c2211de9 0x19b42f98d3b18e6 0x22a1ecc6070cd6) (w 0xd5c36f43e78e8a 0x106e33a83578c62 0x20da1f3c2d507cd 0x53c082443985a6))) (q (q (w 0x4dc1e883d5038a 0x19d41a9859d0836 0x1742082c4f110da 0x11e40d6858d060a) (w 0x26fc1da85ab0c9e 0x18c41a9859d124a 0x1a2c362886d0cea 0x1f0c497880f0f92)) (q (w 0xe3408286150f9a 0x58a082c3e70116 0x43c0cd8e5b0466 0x310c59e814f930a) (w 0x22c278810507ce 0x264053838e8117 0x235a020c0410176 0x2cdc5ee8bdf0252)))))) (q (q (q (q (q (w 0x18543e686c5172a 0xba412e86f50133 0x1bd404c86f0814f 0x1c6405382f904c6) (w 0xb2c16c86150f9a 0xdfc082808b101e 0x1eca045c86110be 0x26623e848d0c86)) (q (w 0xf0477b807102e1 0x29e43281990fea 0x14243fa83dd0081 0x25d422984c91496) (w 0x31845838101001e 0x3bda020c60b03d2 0x13245e340bb80e2 0x2cc19885090092))) (q (q (w 0x2ef404a83dd07f6 0x10409a8133001e 0x1c44d240418122 0x1fd402082590093) (w 0x1f2c49d87190176 0x18543e682d3104e 0x1c6405386970c62 0xb4c41387cb1276)) (q (w 0x22c43286150f9a 0x29e1f184d88083 0x5f417482e50745 0x1c646e180a70df2) (w 0x1f2c49d8b930f9a 0x23cc72640b38c2a 0x2e541cd8035158e 0x1b145ee8bed05a2)))) (q (q (q (w 0x1f0c49787cd0d3e 0x12dc40b80bb8c2a 0x10404583590166 0x393413086f08083) (w 0xe6c5ca8129159e 0x1b1449782d1058e 0x2fb43e687c30e32 0x1a7c079861117ba)) (q (w 0x7a080c6110f9a 0x10434b801f8cea 0xd6408040418116 0x21840458041101e) (w 0x406059888e8083 0x25a020c0410719 0xe5404f40978b42 0x1f34362824f1ad2))) (q (q (w 0x1f2c49d87c111c2 0x7141dd41058c1e 0xe940074133930a 0x261408784dd09f2) (w 0x21542d88a2e82c7 0x2e4c37c8a870e56 0x14a45ed8163104e 0x21946e1813310ce)) (q (w 0x181c1ac89850a42 0x24ec3e089ab0006 0x2f1a099c60d0f96 0x86c12682511736) (w 0x71410284c1012e 0x25e047863108b2 0x14a421a83391b25 0xadc413809710ce))))) (q (q (q (q (w 0x9641318213145e 0x1b743958071134a 0x29c3fa86f9150e 0x21946d58dc31726) (w 0x1b140018359101e 0x24ec3e089ab0f9a 0x18343e4868b0f96 0x317a038c1330c62)) (q (w 0xddc0d68a9510a6 0x22a04bc80f104e 0x1c6436804100e2 0xfd43fa8199167d) (w 0x24ec43281710a16 0x2614290863d0f96 0xa8c143800e8267 0x11640e28031005e))) (q (q (w 0x3c419e88670e12 0xc1404780dd01c6 0x370c55583b90fea 0x21940b88bc51882) (w 0x1b1438c8359101e 0x26ac3e1892f0f9a 0x18343e5893b0f82 0x22c03881330c7a)) (q (w 0xe34434860d0082 0x22c00f8326805f 0xdf4253883a803f 0x10140478b99033a) (w 0x1204321825680e3 0x1f3c08a85d881c7 0x17e418e40f19d1e 0x4562a8854b05f6)))) (q (q (q (w 0x16342e985b101e1 0xb2c13980e3022a 0x116403887f505b2 0x13c44348b3f038a) (w 0x1a2c3e188e5125e 0x1c643686150f92 0xb2c16c83d306e1 0x28dc6e985291d1e)) (q (w 0x26ac472886910ce 0x1f0c3e4868b0f82 0x22c43680710c2a 0x7e020802f003e) (w 0xe32017c19b06c9 0x219200fc861003e 0xd4458540418166 0x12e02585690ada))) (q (q (w 0x7c038c5670d2d 0x14f2045c38d0082 0x1074144800f038e 0x28340e0838f0436) (w 0x77c0f0852d08ce 0x261c1c740b39272 0x119c0488c6d03a6 0x50c0074115868a)) (q (w 0x3dc58f81d1083e 0x119c07bce2b068a 0x7dc569800e8267 0x13e41d08285037e) (w 0x43c15584dd098e 0x22c00f81e3130a 0x86c2df8e6e8287 0xe8414281bf001e))))))) (q (q (q (q (q (q (w 0xaac26e84c709f2 0x78c4c28605021e 0x6ac045801f0286 0x14b467580b28287) (w 0x2da059c4670c0a 0x17442e9804b07ba 0x26cc39e858d0462 0x182c6798ceb0b56)) (q (w 0x2cc04784670c0a 0x2e5424789948097 0x1cf4264858d0a12 0xd423c847b08b6) (w 0x2fb45ee86fd0246 0x1f3436288650c16 0x24ec3e188d1125e 0xf205bc6150f96))) (q (q (w 0x14ec2b5858d0b7a 0xe8415181a703ea 0x17dc29380b701ba 0x2cc433804b0bf2) (w 0x370c6d580970fea 0x24bc468893b0d16 0x1f0c3e587c90d8a 0x219440786150f9a)) (q (w 0x22c302860b0c62 0x50c08a834508ce 0x7aa01ec86d003e 0x152c2a6858d05f6) (w 0x2f0a025c52d038a 0x1c6447284af1d96 0x1f0c1f183eb1882 0x185462f877b0f9a)))) (q (q (q (w 0xb640258a3710ce 0x119c31e886502e2 0x22c00f803d0286 0x12e111886c807b) (w 0x21b201ec03d0719 0x25e00f803d0ace 0x2614178800b0865 0x82c31b841d040a)) (q (w 0xac10a82170456 0xea42d483230046 0x7142a5854d0cb2 0x4cc278852d08ae) (w 0x7c045803d0ace 0x13c4621814e8047 0x29841a486ec8057 0x290c00c81b90d9e))) (q (q (w 0xb640a8892f13ca 0x203c30a87c30f96 0x2cfc1c084930056 0x219c49a87dd1d1e) (w 0x159c535885f146e 0xf404580230266 0x21841c68097003e 0x7e23189a48033)) (q (w 0x2efa011c2d10ae1 0x1d0c48e8b7f078e 0x181c33a8de30b56 0x1f044d5886d09e2) (w 0x10430987c3125e 0x367c36f402b85aa 0x641378041007b 0x22c16a88ae8117))))) (q (q (q (q (w 0x16340d0402b8056 0x9bc6f185ab0ba6 0xac1c6408b8cea 0x19d409b83528057) (w 0x1c641378022812f 0x18543e680238d8a 0xb4412e801e8167 0x4a402f8a550d22)) (q (w 0x7e5f68bdd024a 0x219c42f857501ed 0x104038802a80bf 0x9bc4d085d28083) (w 0xc020810080e3 0x3de2cf8902816f 0xdc07381651c95 0x2a4414d895d03e6))) (q (q (w 0x3dc44881af01f2 0x2344345808b0f0a 0x1c64375869f125e 0x18543e687c30f92) (w 0x4fc33a826f0006 0x18144ab80191bfa 0x10405b802b0d2e 0xac05988148057)) (q (w 0xae02080190006 0x64436826f0091 0x370c0538c0e8083 0x2e4c17481b48093) (w 0xee433586230c8a 0x141462f82e30992 0x1c64137860705f2 0xb2c3e5893b0f9a)))) (q (q (q (w 0x122430a87c311ca 0x18f400c860b0d02 0x9bc60b40418082 0x46459782a28117) (w 0x1060208864816f 0xa142148aa70ccd 0xf443640e78bea 0x2a60548278807b)) (q (w 0x26f404a80bd01aa 0x1fd41fe807f075e 0xe3c76988670a92 0x26c43483b110be) (w 0x13c40878e5b001e 0x10445b2407f9886 0x7c418681ed084a 0x3c4392858f0b2a))) (q (q (w 0xb2c16c80e3008a 0x2aa05ec26f04c2 0x2546e880d50152 0x2f43fa8405137a) (w 0x1fc1ac8c5d010e 0x43c72d800f0022 0x1c644348c4309e2 0x239449787cd0dd6)) (q (w 0x183c3e4868b0f86 0x9bc01e863d167e 0x66c01580190082 0x9bc01e863d167e) (w 0x2f1a008c0410032 0x5d42de86390582 0x13c41ff8185015a 0x44c62180950012)))))) (q (q (q (q (q (w 0x28dc2c4805e8013 0xb2c16c80f10b1e 0x2394521868b04c2 0x1f2438c86eb125e) (w 0x18543e687c30f96 0x64137803d0c16 0x243fa80410022 0x13c400881550056)) (q (w 0xf459e819b0082 0x26020801904de 0x203a008c2d904b9 0x1b1438c886d0116) (w 0x41a015c6150f9a 0x1b7c015403d880e 0x1c6413782f905c6 0x10400486150f9a))) (q (q (w 0x444d240098032 0xc00488628023 0xd7402c8a548013 0xbe400f825d01c2) (w 0x1f3436281f90e32 0x2f0200cc2d10c2a 0xf542b1401f891a 0x24430402b8b3a)) (q (w 0x8fc07f87048013 0x1b5c0228f31048a 0xbe44d6805d05b2 0x1bac362871904de) (w 0x1a2c3e5893b0f9a 0xbda020c6150f92 0x6d42e940598196 0x7b40ed84e50aae)))) (q (q (q (w 0x29540de8b8b1bea 0x19a403286d10db6 0x4ac346801105d2 0x1f0c47288d10dd6) (w 0x1f2434587c111c2 0x9bc17c86c51e4e 0x1f3438c82cb05b2 0xe940ac40118c1e)) (q (w 0x33844e4405d822e 0x132423c84551a4a 0x217c1f78c9318be 0x24303841710ca) (w 0x2e6c154817880bf 0xfda032c6071a66 0x10241c7830f0d2e 0x17c11280650d02))) (q (q (w 0x8ba02fc0090c16 0x2f1c5f682e301c2 0x174406d85ab0246 0x1c64002839d0652) (w 0x1a2c3e58a430f9a 0xe7c030805b0f92 0x18443038009082e 0x89c3d0852a80ff)) (q (w 0x328413e876d0a52 0x117c03f8a09093e 0x6a41698c930992 0x21a442f880f07de) (w 0x18f4004842110ca 0x1a2c3e089ab0c62 0x1fe02f86110f92 0x19c45f385ab1db1))))) (q (q (q (q (w 0x18c431e82e3031e 0x2a1a043c4c908be 0x48c567845b04ee 0x81402780da8117) (w 0x2fc19485410942 0x1469385430a8e 0x5fc5f38bf3000e 0x1f54045814701ba)) (q (w 0x16342e885ab178e 0x21c17c82590e7a 0x18f4210860b1762 0x1c6422f84790c62) (w 0x24ec52187cd0d8a 0x15c3e4868b0f96 0x13241cf806100b6 0x181c00484171926))) (q (q (w 0x1643283ef0c1a 0x219442f880f0352 0x262027c07f00be 0x13c43682cb0686) (w 0x6a43e4868b10d2 0x219442f861507de 0xb2c158831a809f 0x1f2c38c893b014e)) (q (w 0x19443686150f9a 0x894204838f0722 0x19434088650012 0x13e02780090c16) (w 0x22c0be8a73028d 0xe7c02d8061010e 0x324c51c83ef08be 0x1c6400484170c0e)))) (q (q (q (w 0x1a2c52187cd0d8a 0x1f2c49d80a70f92 0xb2c18d405f8c2a 0x2fb4092824080ff) (w 0x18543e6871905a2 0x2fb40a6812900c2 0x21e30a87cd0d8a 0x5e41e88de30d2d)) (q (w 0x105c11486070012 0xd8459f408b8012 0x378c0458009012b 0x13c114817907a2) (w 0x22e00484170c0e 0x22c004800d009d 0x34545528ce08117 0x217a04cc41702aa))) (q (q (w 0x22c0048b9d00be 0x22c0048099101e 0x1a5a02fc69710ca 0x2420b8a3d0ac6) (w 0x11a202fc05f0116 0x26140aa80e70386 0x203c04c86810c0e 0x2402f808b0c16)) (q (w 0x17c0028a388133 0x26430a87cb1276 0x22c5ce886510be 0x7c03f40058012) (w 0x324c22f80a710da 0x24ec3e687191472 0x219442f86150f96 0x14004808b173a)))))))) (q (q (q (q (q (q (q (w 0x2fec51e82ae800b 0x22c02f8005082e 0xfbc10740058012 0x1f2c49d886d0c62) (w 0x1430987c90d16 0xaa4436405f90be 0x105c303805f08a2 0xba4022405f8012)) (q (w 0xe1c37c8c1d05f2 0x1c6415882cb1762 0x1f2c49d89bb0f9a 0x29c610407f8c26) (w 0x7e158826f003e 0x1f2c49d87cd0e32 0x219402f80050c2a 0x21b4565880e80bf))) (q (q (w 0x2402f841717f6 0x48c0028a2505aa 0x16004805f10b6 0x252045c3611679) (w 0x105c5fd842b1b9a 0x217c004805f000a 0x16004805f001a 0x13c42648c9310c9)) (q (w 0x45c689405f800a 0x34cc4084099882e 0xcac43e40a7903e 0x34cc3be40a99a6e) (w 0x13d41c780a9095a 0x2402f800509ee 0xb5405340a985aa 0x13d41c7805f0152)))) (q (q (q (w 0x29e004800509ee 0x10ac4ba81a506e9 0x344c28384370716 0x2a60c98d33061e) (w 0x181c05380991022 0xe3c2788009082e 0x17c00284f709ea 0x17e02f885e814f)) (q (w 0x2fb40918c05009d 0x141423c843f01ba 0x132430a87cb1276 0xe3c18784f1014e) (w 0x2400284f709ea 0x9bc00c404f80be 0x17a00cc04f014e 0x105c30380190152))) (q (q (w 0x13d41c784f10012 0x219200cc00509ee 0x1600c800509e2 0x65c0ca80c502d9) (w 0x2cac1ce80928033 0x17e1f781ee809f 0x29e1b1851506d1 0x2a657582ef12d5)) (q (w 0x21ac055cd7910dd 0x11e406b886a817b 0x53205fc48910da 0x1bec49786850736) (w 0x246c3888713159e 0x1be4543821302fa 0x2dba062c0f3058e 0xf8c10940d59d12))))) (q (q (q (q (w 0x1c5206dcd5f12aa 0x13fc0498213190e 0x51406d40e389ae 0x16b459040db858e) (w 0xfbc435802710d2 0x249a05fc0bf05da 0x217c4378603089e 0x2fe05f80e790d6)) (q (w 0x11ec16380e301b5 0x163428140db890e 0xf8c28482470ee6 0x3752071c5ad09ae) (w 0x36c17580e31d12 0x9c23c88690b5a 0x113c23940db90d6 0x3de42f880f01c7))) (q (q (w 0x6205fc0db017d 0x25543f7823b0d9a 0x6610685b90152 0x32ea054c0bf10c1) (w 0x1424194877f02de 0x180c42f83ef140a 0x203c05fc2fb0992 0x8642d340db9a6e)) (q (w 0xe3c415828b042e 0xd1c297837d0796 0x36c6998d6f089e 0x46c5ff80dd0086) (w 0x2a45d78cc712ee 0x11e44358603004e 0xe3c29780d28087 0x12d46858d331ade)))) (q (q (q (w 0x105c26f85110242 0xab4280832481a7 0x338424a80d3079a 0x105c5d78cc712ee) (w 0x21ac01386030152 0x10e27e84790086 0x2eba054c4570a95 0x25dc06e8cc7017e)) (q (w 0x209c4bb8111101e 0xc3c5cd867c817f 0x34e301844f0c32 0x331c0698491017d) (w 0x21b427e8479175e 0x10e021886b02e2 0x2db205fc35d0efd 0x21aa069c26f07de))) (q (q (w 0x314c06b40db8502 0xb54021847910da 0x352021c0db10d6 0x3161f180c505d2) (w 0x2d6a06ac46f12d9 0x3e6264826f0b5a 0x228a080c00d10c9 0x125406a867901f2)) (q (w 0x4560138869175e 0x2c446ac89a707f1 0x1fe4438888d07e6 0x19e4605833b0e86) (w 0x9c08a8883110a 0x9bc2918e6c822b 0x21d440b85ad00d6 0xacc2648c671146)))))) (q (q (q (q (q (w 0x331c67084950202 0x21a42988417175e 0x11bc2ea4101804e 0x45408088830233) (w 0x4046b188608203 0x111453f88648203 0xacc43241158c06 0x486430811b822a)) (q (w 0xab46b185d51105 0xe0c3b781010242 0x5dc02184790c7a 0x2d1416284188203) (w 0x19dc12984f10a36 0x40608086968243 0x2192092c2f304bd 0xb1432840438086))) (q (q (w 0x22ac2cf86548253 0xa427784f1071e 0xa401381290cf2 0x2c741c741338cf2) (w 0x175408c819b15f2 0x1fd2014c6790052 0x16b4407885f024a 0xa4156844f01ae)) (q (w 0x175433c8a7f0406 0x9c23c88690086 0x39da021c1010c06 0x9c090410188de) (w 0x10e02186968233 0x4a4090c4c916b5 0x21ac0218aa2824b 0x4de0cf83168087)))) (q (q (q (w 0x1292024c93b0091 0x164c11c8c27007e 0x357c3b9893b0c5a 0x1424711824701ea) (w 0x248c6fc41438b5a 0x13bc17f414587be 0x103c196414f89d6 0xbb46d141518822)) (q (w 0x2e4c062415981e6 0x1dfa062cdc30a16 0x72a011c0c50046 0x13bc25140c589b6) (w 0x1bda0b1c6090696 0xe1c5938ebf1c3e 0x13344d5890b0d16 0x252c3a6875309ae))) (q (q (w 0xc042d683ef19aa 0x6cc4b0803e82cb 0xb1c2d68913164e 0x1d5c3a687191356) (w 0x282c216416f885a 0x26ac561842682eb 0xd6c35e86bb125e 0x29220bcca4f029a)) (q (w 0x24bc39b842702a2 0x1ac0ba86bd0d82 0x2a1439c80a682a3 0x3942f0840f0666) (w 0x157a053c4270192 0x3941ad81d71856 0x2a3a064c3e1085a 0xd0c2f286d50376))))) (q (q (q (q (w 0x24bc3458427090a 0x1dd43bc805b0d3e 0x169418083030efe 0x5d61f789991472) (w 0x28e41c9826f017d 0x1a8205fc06b110e 0x9c03580bf01e6 0x1c644bd8682817f)) (q (w 0x142c653877f0b56 0x5fe222861882fb 0xca45528cc514f5 0x48c4f88cbb1a16) (w 0xfbc51c83cf0eee 0x18c4304185882e 0x180c0c2418f904e 0x616435804310c2))) (q (q (w 0x61406e80eb031d 0x6140798174830b 0xfa0bac6970086 0x5d440741859d7e) (w 0xec433981cc82eb 0xfbc03380be831f 0x10c0ba880f0c06 0x21e2033c85f10d6)) (q (w 0xa0c0b740bf98a6 0x2184437886714d6 0x10c08d81150502 0x219208ac86b00ce) (w 0x454339817f06ae 0x456033886b0c06 0x25242d688bd1221 0x45434b411b8b1e)))) (q (q (q (w 0x3ac031882e822b 0x3e4686406381ba 0x2274451826f1836 0x53c4f440f9804e) (w 0x1f1c0b7ce850962 0x1ac34b841701f2 0x13bc188814e81f3 0x21ac03380f882eb)) (q (w 0x18c42b40f9822a 0x226c0d7811b1142 0x1ac013889d1146 0x46e53f869680c7) (w 0x10c07c846d00c6 0x9c08a80670c06 0x1eb2031c80f10d6 0x17742f08d59066e))) (q (q (w 0x295c21380c90bca 0x12dc45185ad04de 0x9c301889d1106 0x9c47d81248193) (w 0x29a07cc26f0cf2 0x1ebc47f83b5125e 0x4a46ac81511bfa 0x3e4090806b02f2)) (q (w 0x16b433c802705a6 0x3e2053c26f0502 0x16b405380f301d6 0x29e43580430502) (w 0xb4c41c84b90265 0x11b4298886b014e 0xa5c013860314fe 0x19c08a80630192))))))) (q (q (q (q (q (q (w 0x18e34b886b0086 0x9c40d85ad0241 0xb4c40440a790d6 0x19e405381290972) (w 0x19c1378817052e 0x1a5c4358027022a 0x18e42f80631042 0x352033c06710c9)) (q (w 0x45403180670cee 0x314140406390d6 0x10c033c86f07de 0x1a5a053c86510d6) (w 0x21ac05382ad1af2 0x31fc34b40a780c6 0x21ac0538603055a 0x342a053c85f00c6))) (q (q (w 0x2192064c00f026a 0x12e4014406780ce 0x3ae26782f881ab 0x1ab403840f982a6) (w 0x2a8a038c7ad05a6 0x328c264851f0972 0xbb407c80711216 0x9bc3018c7f0cf2)) (q (w 0xa0443786970b5a 0x21ac03180a700ce 0xfbc0be40678086 0x1a5c301867310ca) (w 0x54c015407184de 0x19dc4b68697012e 0x10c033802700e2 0x217c053886b00c6)))) (q (q (q (w 0x113c33e8a148057 0x31241e58b5e80c7 0x35bc38d8aa516f2 0x19e20b8b9f0626) (w 0x61c09d82c704f5 0x6cc26d82ed15be 0x16b4227806710ce 0x2182033c02710d2)) (q (w 0x39c432806702b2 0x21ac301804301ee 0xac031802b06b2 0x113c08d406390d6) (w 0xac435860300c6 0x113c3a8886c80c7 0xac03182d500cf 0x130c5b1406390d6))) (q (q (w 0x36a42bf897f11fa 0x31ea038cd6f0626 0x21bc4358063004e 0x20c41338028812f) (w 0x10ec435889b05a6 0x25c080802710d2 0x1a5c435802b00c6 0x29e06a886a8053)) (q (w 0x228c16a886d1232 0xa603180970052 0x19cc27e80710ef9 0x222a038c60316ce) (w 0x19cc03882d50046 0x21b2011c60316ce 0x11042378d7901fa 0xbd443240238046))))) (q (q (q (q (w 0x8e011846f00e3 0xb5440f846f1af1 0x10c03180290046 0x38a011c86b0056) (w 0x2b7c43740298c06 0x21b419d88648087 0xa414082d5189e 0x18c339869680c7)) (q (w 0xac011860316ce 0x313c140406390d6 0x29c55140978052 0xa443282d510da) (w 0x21ac0158023012e 0x19cc29b8aa28047 0x8c30182d510da 0x345a011c86b00c6))) (q (q (w 0x105c60c89c10016 0x34b2005c0270762 0x28245f0839d0732 0xcd427183548053) (w 0x27ac768402b8c4a 0x18e20684e71cd6 0xd5425285dd0d4d 0x29e29680a8812f)) (q (w 0x2a605883e312d1 0x1fac3b98eab0929 0xcbc31886730bfe 0x51c03b86ba8163) (w 0x356619861880ef 0x352071c44f0885 0x14c1c740e7889e 0x17b469a40538e36)))) (q (q (q (w 0x2e2c54d869081f3 0x1c6436288e1155e 0x2d64284877f0ee6 0x217a07ec3ef09a6) (w 0x40614088651d42 0xa04437802d0161 0x8c43588630202 0x2c6436886510be)) (q (w 0x5dc03b871f02ad 0x113c3a8886f0256 0x21ac011886310ca 0x2a8c14080b110da) (w 0x5c343407790d6 0x22e436c8e7f082a 0x1ddc470829113e2 0x27d428480350ee6))) (q (q (w 0x135400bc3ef065e 0x3e407b40358f56 0x218c1408035101e 0x1dc432886b1546) (w 0x19c33e40b18046 0x1eaa033c81f01c6 0x1354033887d002e 0xa0403b88650162)) (q (w 0x5e011886b10c6 0x5c06d8c5310c9 0x21ac55184bf01ae 0x504445401790da) (w 0x8c033c863019a 0x2c241214017802e 0x1de33c84b901ce 0x2bcc03b811108dd)))))) (q (q (q (q (q (w 0x5c430886d0eba 0x21ac0118863019a 0x88450340179546 0x27a011c5d9047a) (w 0x5a03bc6c511c2 0x1ebc64b401785aa 0x2c61f6880e813f 0x2e3a06bc4d70289)) (q (w 0x24c26b872d0732 0x6a407e8c93155e 0x290c3e6871907de 0x21bc00b86110f96) (w 0x6a40278c928127 0x1a2c3e687190b5a 0x21bc00b860d0f92 0x2b3c5ef404f8126))) (q (q (w 0x3bc07086f1166e 0x21c16882c704c6 0x228c049c0171676 0xc5440b404f809e) (w 0x13e00b804f1042 0x21b400b80050445 0x2e3c009872e81b7 0xb5406d804e8027)) (q (w 0x5c0028862809f 0x38e304886881b7 0x21a073c093116d 0x39c00b8dcd01ba) (w 0x24c446404f809e 0x5c079808681cf 0xe3a027c04f01ce 0x115c06c834f03b2)))) (q (q (q (w 0x24c44c40878a5a 0x156a027c2d5009e 0x13a049c559007e 0x1bc45b404f81b6) (w 0x39e2f0813c81b7 0x13c43780fb002d 0x5c1d9800881ef 0x2c12027c0f7009e)) (q (w 0x1f040958e3701ce 0x219a073c7cd0d8a 0x13a07bc869014e 0x18ac2a2404f85aa) (w 0x1f044858be90cc2 0x13c40740f985da 0x3f618a8016809f 0x218c080c00510dd))) (q (q (w 0x22dc00288968223 0x135449b814a822b 0x1be208dc12b11ba 0x2d245c38c391702) (w 0x49616f800e8243 0x21a443185f110cd 0x138475a412990be 0x1a7c6f081b71422)) (q (w 0x1f0448587c30f9a 0x52a099c0170c2a 0xce56781910066 0x2b3a09ecd991861) (w 0x51c09482ed0266 0x18543e682c70d8a 0x4ce2d985ab002e 0x2b3c32f80151389))))) (q (q (q (q (w 0x1b140a38bdd05da 0x1f0448587cd0d3e 0x1bc409980170c2a 0x13840b64133858e) (w 0x1bc40b580338066 0x4a417682c7052a 0x1c6455786c70d22 0x23443e686cd0d8a)) (q (w 0x18543e0890b0f86 0x4cc07780e105a6 0xcc3314129802e 0x1f3436686c505da) (w 0x1f0448585ab1d7e 0x1b1c34880170c2a 0x16ac75f86f50de2 0x4cc07780e10252))) (q (q (w 0x18543e0890b05a6 0xce00b8111002e 0xcc070c2631771 0x13c30a87cd0e32) (w 0x2e44364033802e 0xce16880170066 0x5a05cc25b1825 0xb4405c412995e2)) (q (w 0x3f408840b9858e 0x5a099c0170882 0x2405041458096 0x4ce09981448143) (w 0x3cc01c847f1661 0x5461768366828b 0x24c6c985b70671 0x4727815082a7)))) (q (q (q (w 0x5c30787c1058e 0x2a1443b855c8003 0x178c13f86910072 0x1a3c3678001014a) (w 0x1f044d586c50dea 0x183c3e6869f058e 0x54a000c2d1002e 0x1ac436c86f50e5a)) (q (w 0x21d423a889a814b 0x13a416882cc82a3 0x37341768b111176 0x154c00080dd02a2) (w 0x183c3e0890b1356 0x2cc20a8c441002e 0x1b1401c8149006e 0x2fc43e089ab0f9a))) (q (q (w 0x26ac16382d1014a 0x5c30787c10882 0xc2c29d40378a52 0x155414a87230d6a) (w 0xdc07780398a52 0x183c3e188d102a2 0x13c0198133002e 0x26ac11b8b3a806f)) (q (w 0x5c30787c11216 0x29616880a481df 0xb1c0008529028a 0x3bc01b80f30003) (w 0x1f34362804f0882 0xcc30787c11356 0x11641494037802e 0x26ac16380a4828b))))))))) (q (q (q (q (q (q (q (q (w 0x14a400b860f0f82 0x3c01881451122 0x20b41708add0112 0x1fcc43982d31102) (w 0x29600b8915002e 0x1c640528237183d 0x1f0448589ab0f9a 0x2052c0170c1e)) (q (w 0xc000c0f301de 0x1b144d58037014a 0x5c30787cd0f82 0x4a402780330266) (w 0x228c006888c806f 0x2262052c00510fe 0x1fcc037804d124a 0x13600b80a50142))) (q (q (w 0x13407980bb002d 0x4cc01b804d0166 0x11da01bc017009e 0x5c450887d001a) (w 0xdc07e804f1116 0x1f343628000809b 0x5c30887c11356 0x1c6436280b9019a)) (q (w 0x5c02686110f9a 0x452000c04f0066 0xcc01b8001020a 0x258401c404d802e) (w 0x19a402b81451152 0x22840958e370e3a 0x334027887d009a 0x1b1438c88b70012)))) (q (q (q (w 0x26ac3e188d10f9a 0x408a86110f82 0xe600b8033006e 0x350421f8a171151) (w 0x10e4259871d01ba 0x234401c804d1142 0x18443e687c30d8a 0x408a88b70012)) (q (w 0x13c019803710fa 0x1443f4001802e 0x44400b403390e6 0xe6004888c806f) (w 0x1e22026c4591a01 0x34430404f891a 0xb5400040a190c6 0x107c27d4001901e))) (q (q (w 0x29630480cf02f6 0x2ce04884670279 0x23444cf8be50de5 0x2ce71580b28173) (w 0xe14396873f0fe9 0xf740d38321171e 0x2e4042809b021a 0x13a427081550a3a)) (q (w 0x217c53580f90992 0x34dc0cd84b910c2 0x21b443382d3104e 0x290c3e187cd0e32) (w 0x5c30782d50f96 0x443188690166 0x57201bc865006e 0x32cc507815b03fe))))) (q (q (q (q (w 0x23bc1c78351089a 0x66c25c851d02c6 0x21b404380d91546 0x115c00b800505aa) (w 0xdc000852d0c12 0xde432886910c6 0x21e00b82d50095 0x26e07e80170202)) (q (w 0xfc28e83dd0579 0xd9c1688ebf0992 0x66c2d688bb16d6 0xb4c17688270972) (w 0x183c3e0890b006e 0x21c43280170882 0x44404d886d0002 0xb5400b80870882))) (q (q (w 0x5c22081110252 0x616a80170096 0x5e43f80251155 0x28ba01bc31510c9) (w 0x24ec12d803f8242 0x18543e687cb0e32 0x21b469b882707da 0x11c08480c8810f)) (q (w 0x9408b81c5130a 0x11e00084f3082e 0x11e404381a9002d 0x21940008005092e) (w 0x2a9402384610a62 0x5e000886d092e 0x44f0860300b9 0x5e00b886b008f)))) (q (q (q (w 0x17600b836f10d9 0x21e43580010541 0x3a8445681271305 0x9443d826f07de) (w 0x962698657010e 0x9401383e507d9 0x278405540258a62 0x4431802510d6)) (q (w 0x2194480886a804b 0x1740008117004a 0xdea00bc86d002e 0x1ec22c834700fa) (w 0x203a012c0010626 0x98c01f405d802e 0x142425483bf104e 0x24ec27e83ef0cfe))) (q (q (w 0x10f201fc0010f96 0x2c6410883e908ba 0xca41a687bf06c6 0x2f7422980e300c2) (w 0x51c007812305be 0x42c0a782fb0632 0x3a142588e8301ba 0x182c01f88651b9a)) (q (w 0x1bc0888005082e 0x242c4d587cd0d8a 0x18343e58a430f82 0x9442f803f8002) (w 0x96025805d10da 0x37402984650ff9 0x36a4699831300f6 0x2c2006c001001a)))))) (q (q (q (q (q (w 0x8d43fa40618a62 0x37423c8053001a 0x34cc6b7831300f6 0x18442f80011b52) (w 0x21b2006c86d004a 0x12c006805d007e 0x413483c2801b 0x15fc25d837a804b)) (q (w 0x180c189807b068e 0x180c012403f8002 0x18608f8c2880a7 0x1ee006805310d5) (w 0x1f601f8027031d 0x9bc0138adf1035 0x26e0b78dcc810f 0x1f44108087102e))) (q (q (w 0x21b40068017103a 0x34435401780f6 0x9c05f887e801b 0x180c03a807d007e) (w 0x26c432407d882e 0x21b400b800d00fa 0xec060401780f6 0x1b943ec84cb01d2)) (q (w 0xcbc64483930d3a 0xee035842f07de 0x140203dc3ef0185 0x9a40e2831313a2) (w 0x9c0638001088a 0x34584801710c6 0x92c3fa407d90da 0x2bc38d83dd0802)))) (q (q (q (w 0x442f879f0626 0x219429887f709a6 0x1ec10340879612 0x174013807d010e) (w 0x34584801710c6 0x1d44437407b90da 0x21ba03ec85f0afe 0x413484451336)) (q (w 0xee01d8826810f 0x1ec03e88d9010d 0x5c431886d00ba 0x21b45848865001a) (w 0x30c0bf4087801a 0x395c44e867307de 0x1ec03e80871162 0x218c4368b0900ba))) (q (q (w 0x3600b800d004e 0x71408b89850549 0x366405740178002 0x12f42d4405d985a) (w 0x18f41c581c91c6a 0x1ee00085f9001a 0x29a030c00100c1 0x714006863d1482)) (q (w 0x203a03ec0010716 0xdc0884017802e 0x218c006808b006f 0x1fc43240878002) (w 0x3429880b1002e 0x1cc46d811c802f 0x1472039c001022e 0x62c264809d1c66))))) (q (q (q (q (w 0x7240398123088e 0xc7c1ed85fb0816 0x66c42c84b3051e 0x428c81171322) (w 0x1f044708017167e 0x3431e880f0c22 0xe2c5224017810e 0x1ec59e40738002)) (q (w 0xc4c22c804d13ce 0x13600081c5001a 0x2384026811b10bd 0x1b143e5893b0f82) (w 0xdc43286110f9a 0x104006404d802e 0x219401b804d0002 0x39c3084037802e))) (q (q (w 0x6741cb87f4809b 0x21a407b807d0b1a 0x12cc039885f009a 0x1f2434581c50a62) (w 0x3459e80010c22 0x29dc01b8017010e 0x5c30887cd0d8a 0xdc039885f010e)) (q (w 0x5e435800d167a 0xb2c36480190089 0x231c246847d009e 0x6631284db05da) (w 0x2645cd8d2b001d 0x19f440640378792 0xda026c0011042 0x49433e40378002)))) (q (q (q (w 0x203c40683c90132 0x184006863d0cae 0x5c01f8603082e 0xdc40740738002) (w 0x184006863d009a 0x5c039803f0c06 0x3c1e4880e806f 0xdc14b81751a56)) (q (w 0x5c4318061007e 0x2cfc0bb8018806f 0x21a442f886501ae 0x5c01f80270c7a) (w 0x18f404a800d0c4a 0x219200cc001001a 0x180c20b885f00ea 0x19dc0fe8618809b))) (q (q (w 0xeb45af83d10c06 0x5d44f4886f0002 0x18400c804d052e 0x6600b803f00a6) (w 0x71413484ab0049 0x218a01fc001002e 0x14e200cc0370032 0x17201bc0010966)) (q (w 0x400b83130afe 0x15c26a8c88809b 0x48c3d5405782be 0x9c43483ef00ae) (w 0x45c29880b113c6 0x400c8017101e 0x21941f88b3e80af 0x18f440789e300ae))))))) (q (q (q (q (q (q (w 0x15e0008017001a 0x17dc413838b19f5 0xc4c057894105b6 0x18f4298885f0fee) (w 0x1760008017001a 0x6c3ec8cc1009d 0xe4c1f7842f0d32 0x6e137806b065e)) (q (w 0xfc00c800d00ba 0x15c00b802710d2 0x172c3d4873a809f 0xe2c259843f05f6) (w 0x13442f82db104e 0x21a402b804f10ca 0x5c013800d007e 0x79a006c0010032))) (q (q (w 0x44200bc00f010a 0x39200cc86b062a 0x374089810316fa 0x341c6403f8002) (w 0x6643580190882 0x3a024c6c30091 0x43c0cc8ca9093a 0xf4152404d8002)) (q (w 0x13e09180ea807b 0xf6000800d0079 0x19cc24a847902f9 0x39f43c68ae280af) (w 0x9a4222803c80bb 0x82030c001038a 0x8600084c7021e 0x3450c814100b9)))) (q (q (q (w 0x203c00c89e309fa 0x136c069405d8002 0x217c4f1860b017a 0xf3402e802710d2) (w 0x1ce000880f0032 0x24bc01f83a50a25 0x142c65387750b5e 0x278c430807302e2)) (q (w 0x17442f83ef001a 0x9bc301802710d2 0x44078019079a 0xcbc0b889d4807f) (w 0xfc4318141081a 0x2184434805d10be 0xfe00c8027001a 0x9202ec0cd10c5))) (q (q (w 0x17405a886f0bfe 0x21a41348e7710c6 0x640068861004e 0x1d4402140738002) (w 0x1cc137857f10da 0x10e00c802710d2 0x1dfc38c86c50ae1 0x1d616c826f178a)) (q (w 0x1c5c00f88c10ae1 0x10c16c826f0092 0xfc006886100e6 0x7c0308018803f) (w 0x108c4f88ec28087 0x1e7c02f8ca70f62 0x9bc1f7800d10c2 0x9c43480430726))))) (q (q (q (q (w 0x7c42f803f0032 0x17430180568093 0xfbc006886110da 0x9bc00c801f10be) (w 0x1d4024886f0086 0x7c42f83ef0086 0x6601f800d10c2 0xa7a00fc0010539)) (q (w 0x4151403f8002 0x12600082a48087 0x42a02bc0010715 0x408f405f8002) (w 0x1ce000828680c3 0x278a03ac0010509 0x4209407b8002 0x1e000800680fb))) (q (q (w 0x112a03fc0010119 0x424b40878002 0x23600084aa8117 0xd8204ac00109b9) (w 0x416140998002 0x27600084ec8137 0x1432053c00101a1 0x463740ab8002)) (q (w 0x2c60008520815f 0x1182059c0010a49 0x40c440b58002 0x2ee00085188173) (w 0xa9a05ec0010319 0x44f040bf8002 0x30e000810e8183 0x1122063c001022d)))) (q (q (q (w 0x413840c98002 0x3460008470819f 0x712069c00104d1 0x44c240d78002) (w 0x396000834081b3 0xe92073c0010779 0x40e140e98002 0x3be00081be81d7)) (q (w 0xe9a076c00101d9 0x410040f38002 0x3e600084f881ef 0x1312017c001005d) (w 0x420140fd8002 0x2de00080b68203 0x102008c0010021 0x34fc00b40018002))) (q (q (w 0x35c06c80f308b2 0x10606085d4802f 0xf2081c5ff017d 0xf606b80d908ae) (w 0x218c016890914ed 0x4d4080800e805b 0x156419484530f3a 0x328c32f84c90bb6)) (q (w 0x4064d5890b0b5a 0x11aa084c0d30ba9 0x1384241840f02d2 0x234012410b8c56) (w 0x2222012c0d701a6 0x29400b40398072 0x2194029886b0012 0x40200bc00d0032)))))) (q (q (q (q (q (w 0x1f0401e88690fca 0x2408880170c1a 0x14c06c80f310d6 0x203c220800d01ae) (w 0x9bc59d886a802f 0x2f43fa403d90de 0x17544368431167e 0xf4013807b10d2)) (q (w 0xf64378865101e 0x21aa00bc0170032 0x5c0048607017e 0x64432800d101e) (w 0x9ac13182cc802f 0x22ec59d82ed09d2 0x1f044d5890b0b5a 0x294434808d8c1a))) (q (q (w 0x1104088800906b2 0x64432805310d6 0x6141b340bd801a 0x2fe48585ad16d6) (w 0xde40ce8479019d 0x77c10d81c1167e 0xc8c03a8081040a 0x41c2c683a90086)) (q (w 0x14b422b80d10a96 0x98c3fa80bf10d2 0xbb412c827304d6 0x35c00c88651676) (w 0x184c3e188e50f82 0x44405e800d0012 0x14e029886b0882 0x21b4309833b10d5)))) (q (q (q (w 0xbb438989c71346 0x9bc00c886513de 0xcfc435408180a6 0x64432886f0222) (w 0x20443440bd8882 0x644328657014a 0x13c0c14081817a 0x217c035826f05da)) (q (w 0x13e00b80530102 0x2b448383d511e9 0x5340a581ad0246 0xb8c14c84f1027e) (w 0x19dc08c83d904de 0x21bc08884f110d6 0x644328441009e 0x217c035800d10c2))) (q (q (w 0x154c00b80530102 0x11045788110802f 0x5c434802710d6 0x94435401780a6) (w 0x960068017071a 0x209c3fa80950099 0xbd443782dd04da 0x174431880f00f6)) (q (w 0x5c1c6886b10c2 0x644328025001a 0x2d9c016885e809f 0x18c43786770bfe) (w 0x218c206805d009e 0x21ac013886910c2 0x940068017071a 0x3c2006c01910ca))))) (q (q (q (q (w 0xb6449788e50d16 0x1b0417482e50c86 0x1c7448d8a9d0d7a 0x308200bc40d0256) (w 0x111c24687630e32 0x660958cd9191e 0x9602f8061001d 0xb6432831510d5)) (q (w 0x3c027c0eb0091 0x3c030804e80a7 0x14e0648052809f 0x25b2027c0ab009d) (w 0xfbc0a1405f81a6 0x19f402f886280c3 0x219a02fc02d0cae 0x140442f4081801a))) (q (q (w 0x34c4318603014b 0x34c695804e8157 0x2ac0308868809f 0x218c02784c9004e) (w 0x3f2027c081005a 0x30c07440618c06 0x21443f340ad8c06 0x7c47880dd034e)) (q (w 0x194c5b8862301ce 0x16b42948028803f 0x68c2c6801e8053 0x59431e84790052) (w 0xe1c37c82bb1dc6 0x133426b85910b26 0xfbc18081431a5a 0x203c42f88610b5a)))) (q (q (q (w 0xc40bb80810a52 0x34c04a8053015a 0xb402f886300c2 0xb40138869009e) (w 0xa6055802c803f 0xdac6ce8015015d 0x98c05f87310f0e 0x30e436a8ee30d6e)) (q (w 0x34b40a185910b26 0x16b429488610602 0x13c040802907de 0x122c2ee88c6802b) (w 0x21e441988870ed2 0x2040308027002a 0x7c0168863009e 0x7ec3fa401590ca))) (q (q (w 0x21a426d82ed0332 0x9c04e846d0162 0xb403d880f001a 0x3400a807f002a) (w 0x754085896a803f 0xedc1f582d70592 0x61c062813b0fce 0xddc26d82ed194a)) (q (w 0x11c4308081104e 0x203c0168015003e 0x1fc016802710d2 0x56432800d002a) (w 0x218a00fc07f1029 0xeac4304015802a 0xb62fd803e8053 0x3062018c04b10d5)))))))) (q (q (q (q (q (q (w 0x110401840478bf6 0x142029c015009f 0x2394485893b0d96 0x1f0c3e087cb1c4a) (w 0x163c31284d30c2a 0x14c00a808110d6 0x50c0478c1080a3 0x2f3c42f844f0fea)) (q (w 0x25c19485ad1d42 0x14414084d30102 0x9244b54053802a 0x209c26982d7051a) (w 0x25541f582eb05ce 0x26c269826f01ea 0x134c2d680a9001a 0x21b4029802710d2))) (q (q (w 0x84a029c051002a 0x134c0158c7d0596 0x23ac03488690b1e 0x9c26980810b1e) (w 0x5402880530c4a 0x14613a82088057 0x54029c44100cd 0xac01440158056)) (q (w 0x2cf200ac865002a 0x82014c8630132 0x8606c80950336 0xae06385170115) (w 0x2dc021822d039d 0x17ec00680570316 0xf4431404380fa 0xf600a84fd0cae)))) (q (q (q (w 0x203c01e8021104d 0x143c0aa4021802a 0x4dc3b881611002 0x3e4007813500f2) (w 0x23cc3e0890b01ca 0x5406c82ed0c1e 0xb5c13180be80bf 0x183c02f8b3b0f82)) (q (w 0xbb4431886b101e 0x1c4c4d1830680bf 0x8402f826f05f2 0x2182010c86d05da) (w 0x16cc16582d914a6 0x4c415c80290b6a 0x8400a886b146e 0xf40304021801a))) (q (q (w 0x2d02014c02110c6 0xbb42c7849b0346 0x3dc017802b0102 0x274014885f08da) (w 0x104060886d010e 0x540108863004e 0x232010c80f001a 0x23c31d402986b2)) (q (w 0x119c6cc8c3105da 0x5401488691c56 0x3afc07080928053 0x1c642d68529043e) (w 0x26ac3e188d10f9a 0x1f0448587c90d16 0x8740a3402b8c1e 0x373420b80dd004a))))) (q (q (q (q (w 0x3374132403d802a 0x173c2648b950026 0x197c3308b3b0b66 0x1f2c52187c11216) (w 0x209c25c830901c6 0x1f34362892f01da 0x1f0c46880150042 0x218453582ed0c1e)) (q (w 0x217c0158869007a 0x1f34362886d0052 0x3401080810c1e 0x2182009c86b15e2) (w 0xb2c16c80990146 0x38943e188270b6a 0x28dc30782cf0572 0x34312801510ce))) (q (q (w 0x21a2009c86b0026 0x424010c0810876 0xa600a802710da 0x2cfa015c00d1095) (w 0xf631e80150132 0x163c43481a310bd 0xbb401e88610102 0x4c0308029004e)) (q (w 0xbb44e38868807b 0xa4013803d04de 0x3ec009c8630026 0x34c06c881c8053) (w 0x1063ae886a807b 0x17e01480d310d5 0x19e01480150082 0xda03cc02910d5)))) (q (q (q (w 0x2cfc00a8057005a 0xde033805f005b 0x1e403d875d0059 0x4e402a402d802a) (w 0xdcc10a83d703ca 0x349c28d838f06da 0x1d9c6cc830f01aa 0x9415f824319a2)) (q (w 0xad40138af30cf2 0x5425880130882 0x540148041001a 0x96016813f006e) (w 0x9bc012899710d9 0x4a012c013006e 0x394007402d80a6 0x66c0178ca9010a))) (q (q (w 0xa401e80150186 0xb431e8b3f101e 0x18c4344015804a 0x9c00a801310c2) (w 0x840128079005a 0x299a009c079004e 0x208200ac0d90122 0x442010c815000a)) (q (w 0x4c01040258026 0x29c07c80468043 0x92014c00d01b2 0xbe435802d809e) (w 0x1fd201bc02510d5 0x540cc8a371696 0xfc443288f9001a 0x1a2c0018039005e)))))) (q (w 0x36401b860f0f92 0x18f459f8013101e 0x2acc5e94015805e 0x219429480570966) (w 0xe400a8b3f020a 0x204017863d0006 0xde4358013006e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4612231007314452488217),(1,8120885333),(2,17114521721),(3,3099179116718851145732),(4,17114497145),(5,631424684080498639507530383508),(6,229),(8,563016479713599513),(9,127),(10,136347562344472),(11,4612077878327434747924),(12,309514329740850467592456241177),(13,37782732329133343387230233),(14,77078208505925740832948372),(15,8412679151501206798377),(16,83571004588056),(17,911161954173021372348497510458),(18,991318),(19,2040039),(20,959376682061561896),(21,10470006884),(22,16644014201),(23,2031740),(24,16644751484),(25,900789202827526216),(26,463924093772177448),(27,16643842088),(28,136353669955668),(29,386274772757912875454620311577),(31,12349489300),(33,68916889244802977692360745),(34,27448549422),(36,12349374612),(37,14362312825),(38,828748653367804049),(40,70124486727688821234794536),(43,14295474325),(44,563016480385064985),(46,14362312789),(48,136903627710504),(50,1148557007630541001),(52,563009333559517271),(54,70125999554378543873982599),(55,139102516093015),(56,140204444156000),(57,1466515),(58,1532083),(59,130881457447812586023780377),(61,16711622680),(63,1026874047126118425),(64,100),(65,77077322994643010936012920),(68,110510717607976),(71,110510650499112),(76,123709488275613),(77,139103523479709),(78,136904768675993),(79,1873556825123979281),(80,123708547711060),(82,1121531559494090792),(88,968384433152589977),(89,1013427027905683609),(90,1139534415213011097),(92,126037305763245687684472917),(93,123709756711065),(96,16711622809),(97,10537345173),(99,14295441557),(101,563003285574361113),(102,8322211925),(105,16711622696),(109,9371905325442637176919),(111,74356870569256874620395593),(117,11074052136),(119,11611185192),(123,1049439878515859496),(124,101165338501160),(126,136905708085288),(127,1657393389731881001),(129,140204444491929),(136,8456708182),(150,3800452665380647936007),(151,1531277205459083284),(179,120410818715796),(185,1148557008301646037),(190,633902378470275573496093999152),(192,5172631011987813830260109830455416),(216,32644723813277031559536645),(238,96218475716648),(265,405366852517576753),(298,42540468503563585849271541239979344028),(327,123709353599123),(378,140204444491960),(382,53332153114649),(427,9445881522747793481943),(451,224306412503116),(452,136349911851128),(482,1148541614467227795),(484,1121514518138265747),(551,136904835670056),(563,128108608430120),(566,1049465172316979241),(640,1121531560635858984),(820,153933305790469),(823,7379260634969089433685),(837,3481969),(866,3547417),(883,15054254600731650433105),(915,881516674855433495610571014148),(960,37782916796577930048872468),(961,1148541615004664012),(981,463924093772177430),(990,1153060607929000084),(1001,544983388566921241),(1107,1148557009912398039),(1128,3416421),(1136,3383639),(1138,3416445),(1182,1657384043010138129),(1229,1148557009912398008),(1240,140754468946013),(1244,140204712927445),(1257,959379434061930644),(1307,15301845101),(1320,37783433354950489835978772),(1333,125357748035653),(1334,66527902957615),(1349,8302034749398522790045),(1390,1013427027636887685),(1396,32644723813290777401393160),(1438,1278077),(1439,2064540),(1441,138551888150600),(1443,544994933439070225),(1460,139103322153086),(1488,27204041048639637018427396),(1562,9076798001593969737874),(1567,1657393389127729200),(1578,3579091739247865643028),(1612,436899747228958742),(1613,59380138213393),(1643,1603340847884836900),(1681,140204444549345),(1716,193520556802135),(1724,140204713124024),(1740,123709689569481),(1753,1148554809748234424),(1761,193520556744781),(1769,1878069770868924493),(1786,1540278906014343187),(1819,153937466564616),(1874,563005485268770889),(1925,66526292156436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753257 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x3a01ec01310dd 0x274c56e808900da 0x10602b828f02ce 0x24020805910c9) (w 0x21a40188b3f08ce 0x940378005006e 0x10600a803d0012 0x13941af80230ba1)) (q (w 0x16c00387271bea 0x4ac7858e370cd2 0x1b142108a370596 0x23843e188d10f9a) (w 0x18443e4868b0f82 0x219c00a8009004a 0xf40028031006e 0x34009804110be))) (q (q (w 0xf4002803105b6 0x370c6e98774800f 0x1e003886a802b 0x34c43080c702bd) (w 0x14040144023800e 0xf406985ff018e 0x3e40074029800e 0x218c03083c9026a)) (q (w 0xde00380d30046 0x3f46bc80c31685 0x1c069803d0bfe 0x37c16d882e8083) (w 0x21b4061802b0082 0xbd42ff88631af2 0x57c00380d3007a 0xae011800701a6)))) (q (q (q (w 0x2194066866f0101 0x34c17a80230056 0x1c01e85ff01fa 0x220c3d588708047) (w 0xbd40138037110e 0xf42ff80fd01a6 0x8c0918029000e 0x20406f88648053)) (q (w 0xbd46bc886d10be 0xf42ff80fd01a6 0x3262015c029000e 0x219402e840d0912) (w 0x48c014802b10c6 0xf406982f50046 0x3dc30f4023800e 0x34c01e85ff0046))) (q (q (w 0x7740284023800e 0x3bc075821b001e 0xfc024807500e6 0x8c407400f81a6) (w 0x17fc06980a48047 0x2a014c007007a 0x35e4436400b801a 0xae00380d3007a)) (q (w 0x15c005803510c5 0x9c43482db104e 0x1c01e8023027e 0x1c401483590056) (w 0x218400380d3007a 0x174c2d880448017 0x18a43458213070e 0x1e04528875309a2))))) (q (q (q (q (w 0x23c00780dd025e 0x218c3fa840d00d2 0x54030844f1936 0x219c434885f146e) (w 0xac0058489004e 0x219a007c00d000e 0x2c015800f1d4a 0x1c4437400b801a)) (q (w 0x4c005800701a6 0x335c0d38048800f 0x2a2a005c58f11a2 0x2ec0598d990f06) (w 0x34021400f8336 0x40c4094015800e 0x1862011c0130072 0x9c2ff867708da))) (q (q (w 0x112014c007001a 0x30fc07f86e714da 0x1f24472868b10ce 0x1bc30a886d0f86) (w 0x1c1378865004a 0x13459f402b801a 0x1cc3d7893d0fea 0x21b42c7803f0016)) (q (w 0x31c0138d7910d2 0x219c407886b00f6 0xac006800710ca 0x4088400b807a) (w 0x1c00288650096 0x2c43040058026 0x1ef406380208017 0x2cfa010c67500de)))) (q (q (q (w 0x2c010880f001e 0x21aa007c85f007a 0x3c01e880f0206 0x8c446400f8016) (w 0x2e009800b001e 0x4c03f800101b5 0xf2000c00d000e 0x2282007c00b000a)) (q (w 0x1fc43a888f00ca 0x1da010c007001a 0x5f43bf877307d6 0x26c4003826f1ad2) (w 0x21a433985ff0c62 0x21b42208031004e 0x2194005803d0042 0x640968ba08043))) (q (q (w 0x1fc13784d50196 0x6c41da800d000e 0x59c4e98529071e 0x9c413886900ae) (w 0x28dc43582db00d2 0x2c137807f10ce 0x340038021001e 0x21b2007c85f10ca)) (q (w 0xb400988b51372 0x4c5b4886c8033 0x440504021801e 0x15c1c44023800e) (w 0x4fc01188b50106 0x4c00780210016 0x7402b8b3c8047 0x2c09f8023007a)))))) (q (q (q (q (q (w 0x8e0068021001e 0xa443d80110065 0x3c010802310fe 0x218400380130016) (w 0xf403d899a8017 0x21b4017802708da 0x1c006800b06b2 0x228c00088b4801f)) (q (w 0x1443540018026 0x229c45040018002 0x1c006807f111e 0x219401d8868800b) (w 0xf4002886d0136 0x3c000802708da 0x34003800b06b2 0x1a2c61f88668003))) (q (q (w 0xfbc137860d0f92 0x21ac00680070016 0x187a002c8650002 0xf42ff880f0182) (w 0xd64002802708da 0x3e00680070016 0x1c03f801b10d1 0x140138865001a)) (q (w 0x21840058001001e 0x208405a88988003 0xc422081730026 0x12cc00a400590da) (w 0x203c3fa819f167e 0x18f41ac826f168e 0x21ac00380050b1e 0xe4000800b0102)))) (q (q (q (w 0x2641c440058026 0x3e00c8025112a 0x3c43587d3000d 0xe4000800b000a) (w 0xa401e40058026 0x2c1ac8001000a 0x442002c4210003 0x22d400980010006)) (q (w 0x2443540038026 0x2e2001c0050006 0x1fd2004c77501ba 0x30c0cc80b9013e) (w 0x28dc13782db104e 0x35e4436808110ca 0x27423680b1007a 0x400180c1004e))) (q (q (w 0x203a005c00d000e 0x1c006886500fe 0x30d2005c4410016 0x7412a83c50be6) (w 0x9c1ab846d0302 0x19dc08186030c16 0xf40058d2309e2 0x3400280070006)) (q (w 0x35a40048c54800b 0x218c20680c109aa 0xc002805d0912 0x2643280010102) (w 0x2e003800d003d 0x1400582fd101d 0x2600488650002 0x5a005c00510c5))))) (q (q (w 0x7403d80dd04de 0x17401e810305ea 0x2c0048003000a 0x3e00680070002) (w 0x28dc197806b15d1 0x36cc03d885f14d6 0x11b40408529007a 0x1402e8027001e)) (q (w 0x1c00580090006 0x9c4348001001a 0x6 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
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
  have u94 := (R u30 Z1500 30)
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
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3911,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1031,Z2050,(R u121 Z3027 121)⟩,⟨⟨Z179,Z4114,Z179,Z179⟩,(R u57 Z1254 57),Z2335,(R (R Z3316 u96 96) u120 120)⟩,⟨Z486,Z1726,(R (R Z2456 u44 44) u64 64),Z3570⟩,⟨Z710,(R u37 Z1873 37),Z2688,Z3765⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3939,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u30 (R u21 Z1078 21) 30),Z2117,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u15 Z308 15),Z4139,(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1338 u122 122),Z2355,Z3341⟩,⟨Z506,(R Z1759 u97 97),Z2485,Z3637⟩,⟨(R (R Z824 u79 79) u96 96),(R u101 Z1933 101),Z2797,Z3814⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4024,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1141 21),Z2170,(R u30 Z3168 30)⟩,⟨(R u1 Z408 1),(R u85 Z1487 85),Z2375,Z3436⟩,⟨Z567,Z1797,Z2573,Z3665⟩,⟨Z922,(R u37 Z1971 37),Z2852,Z3858⟩⟩,⟨⟨⟨Z156,(R (R Z4054 u27 27) u91 91),Z156,Z156⟩,(R u32 Z1190 32),(R u37 Z2281 37),(R (R Z3234 u59 59) u64 64)⟩,⟨Z462,(R u30 Z1525 30),(R u15 Z2398 15),Z3508⟩,⟨(R Z616 u108 108),Z1831,Z2630,Z3722⟩,⟨Z972,(R u56 Z2017 56),(R u57 Z2926 57),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3918,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1040,(R Z2061 u120 120),(R u121 Z3039 121)⟩,⟨⟨Z183,Z4121,Z183,Z183⟩,(R u121 Z1280 121),Z2341,Z3320⟩,⟨Z492,Z1732,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3602⟩,⟨(R Z722 u94 94),(R u101 Z1889 101),(R Z2698 u120 120),Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3949,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),(R (R Z2141 u44 44) u58 58),(R u57 Z3112 57)⟩,⟨⟨Z336,Z4146,Z336,Z336⟩,Z1435,Z2361,Z3359⟩,⟨(R u15 Z517 15),Z1765,(R u57 Z2490 57),Z3644⟩,⟨Z894,(R u101 Z1937 101),(R (R Z2803 u117 117) u120 120),Z3824⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4031,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1158 85),(R (R Z2194 u44 44) u59 59),Z3187⟩,⟨(R u1 Z421 1),(R u32 (R u30 Z1503 30) 32),Z2382,Z3449⟩,⟨(R (R Z589 u28 28) u44 44),Z1801,(R Z2588 u122 122),Z3680⟩,⟨Z927,(R u101 Z1985 101),(R (R Z2856 u117 117) u120 120),Z3862⟩⟩,⟨⟨⟨Z160,(R (R Z4058 u27 27) u91 91),Z160,Z160⟩,(R u56 Z1195 56),(R u37 Z2290 37),Z3259⟩,⟨Z470,(R u32 (R u15 Z1561 15) 32),(R u15 Z2402 15),Z3514⟩,⟨(R u15 Z622 15),(R (R Z1843 u44 44) u52 52),Z2642,Z3742⟩,⟨Z989,(R u56 Z2023 56),(R u121 Z2935 121),Z3883⟩⟩⟩,⟨⟨⟨⟨Z35,Z3928,Z35,Z35⟩,(R u21 Z1050 21),(R u57 Z2074 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z187,Z4125,Z187,Z187⟩,(R u30 Z1294 30),Z2345,Z3325⟩,⟨Z498,Z1750,Z2469,Z3615⟩,⟨(R (R u15 Z745 15) u16 16),Z1905,(R u56 Z2765 56),Z3783⟩⟩,⟨⟨⟨Z88,Z3953,Z88,Z88⟩,(R u85 Z1112 85),Z2150,(R u121 Z3132 121)⟩,⟨⟨Z399,Z4153,Z399,Z399⟩,(R (R Z1442 u91 91) u96 96),Z2367,Z3408⟩,⟨(R u15 Z530 15),Z1774,Z2541,Z3652⟩,⟨Z899,(R u101 Z1941 101),(R u56 Z2813 56),Z3828⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),(R Z2217 u108 108),(R (R Z3207 u94 94) u122 122)⟩,⟨(R u65 Z440 65),(R u32 (R u30 Z1511 30) 32),Z2387,Z3491⟩,⟨Z594,Z1811,(R Z2593 u122 122),Z3710⟩,⟨Z936,(R u101 Z1996 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3868⟩⟩,⟨⟨⟨Z164,Z4103,Z164,Z164⟩,(R u56 Z1201 56),(R u101 Z2311 101),Z3263⟩,⟨Z474,(R (R (R Z1600 u79 79) u91 91) u96 96),Z2414,Z3521⟩,⟨(R (R Z665 u69 69) u79 79),Z1850,Z2646,Z3756⟩,⟨(R (R Z1014 u28 28) u52 52),Z2029,(R u121 Z2939 121),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3932,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),(R u121 Z2096 121),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z288,Z4132,Z288,Z288⟩,Z1316,Z2349,Z3333⟩,⟨Z502,Z1755,Z2481,Z3619⟩,⟨Z814,(R u37 Z1910 37),Z2770,Z3789⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3960,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),(R (R Z2166 u108 108) u122 122),(R u121 Z3144 121)⟩,⟨Z403,(R u30 (R u21 Z1449 21) 30),Z2371,Z3418⟩,⟨(R (R Z561 u79 79) u91 91),(R Z1787 u33 33),(R (R Z2562 u52 52) u58 58),Z3658⟩,⟨(R Z904 u17 17),(R u37 Z1960 37),Z2824,Z3832⟩⟩,⟨⟨⟨Z149,Z4043,Z149,Z149⟩,Z1182,(R Z2221 u108 108),Z3226⟩,⟨(R u65 Z449 65),(R u32 (R u30 Z1515 30) 32),(R u15 Z2391 15),Z3500⟩,⟨Z612,Z1818,(R (R Z2615 u52 52) u59 59),Z3716⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z2000 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3874⟩⟩,⟨⟨⟨Z175,Z4107,Z175,Z175⟩,(R (R Z1230 u96 96) u120 120),Z2329,Z3302⟩,⟨Z479,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2432 u79 79),Z3560⟩,⟨(R u30 Z677 30),Z1867,Z2681,Z3761⟩,⟨Z1020,Z2042,(R u121 Z2943 121),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3915,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1037,Z2052,(R u121 Z3028 121)⟩,⟨⟨Z180,Z4115,Z180,Z180⟩,(R (R Z1256 u17 17) u27 27),Z2336,Z3317⟩,⟨Z488,Z1727,(R (R Z2457 u16 16) u44 44),Z3598⟩,⟨Z712,(R u37 Z1875 37),Z2689,Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3943,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u30 (R u21 Z1081 21) 30),Z2135,Z3105⟩,⟨⟨(R u15 Z309 15),Z4140,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1339 u94 94) u122 122),Z2356,Z3351⟩,⟨Z512,(R Z1760 u97 97),(R Z2486 u108 108),Z3639⟩,⟨(R (R Z826 u79 79) u96 96),(R u101 Z1934 101),Z2798,Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4025,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1142 21),Z2188,(R u30 Z3178 30)⟩,⟨(R u1 Z414 1),(R u85 Z1490 85),Z2376,Z3437⟩,⟨(R (R Z586 u16 16) u28 28),Z1798,Z2579,Z3666⟩,⟨Z923,(R u37 Z1972 37),(R (R Z2853 u117 117) u120 120),Z3859⟩⟩,⟨⟨⟨Z157,(R (R Z4055 u27 27) u91 91),Z157,Z157⟩,(R u56 (R u32 Z1191 32) 56),(R u37 Z2284 37),(R (R Z3236 u59 59) u64 64)⟩,⟨Z463,Z1553,Z2399,Z3509⟩,⟨(R Z617 u108 108),(R (R Z1839 u44 44) u52 52),Z2636,Z3724⟩,⟨(R (R Z983 u81 81) u91 91),(R u56 Z2019 56),(R u57 Z2927 57),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3922,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1041,Z2064,Z3052⟩,⟨⟨Z184,Z4122,Z184,Z184⟩,(R (R Z1282 u81 81) u91 91),Z2342,Z3321⟩,⟨Z495,(R Z1734 u33 33),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3604⟩,⟨(R Z723 u94 94),(R u101 Z1891 101),(R Z2699 u120 120),Z3778⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3950,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1106 85),(R Z2142 u58 58),(R u57 Z3117 57)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4147,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1436,Z2362,Z3385⟩,⟨(R u15 Z519 15),Z1770,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3645⟩,⟨Z896,(R u101 Z1938 101),Z2806,Z3825⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),(R (R Z2195 u44 44) u59 59),Z3198⟩,⟨Z429,(R u32 (R u30 Z1504 30) 32),Z2383,Z3460⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1808,(R Z2589 u122 122),Z3694⟩,⟨Z929,(R u101 Z1986 101),(R u56 Z2862 56),Z3863⟩⟩,⟨⟨⟨Z161,(R (R Z4062 u27 27) u91 91),Z161,Z161⟩,(R u56 (R u32 Z1197 32) 56),Z2299,Z3260⟩,⟨Z471,(R u32 Z1562 32),Z2409,Z3515⟩,⟨Z625,(R (R Z1844 u44 44) u52 52),Z2643,Z3743⟩,⟨(R Z1010 u28 28),(R u56 Z2025 56),(R u121 Z2936 121),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3929,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2076 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z191,Z4126,Z191,Z191⟩,Z1296,Z2346,Z3327⟩,⟨Z499,Z1752,Z2471,Z3616⟩,⟨(R (R u15 Z747 15) u16 16),(R u37 Z1906 37),(R u56 Z2766 56),Z3784⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3954,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1128 u94 94),Z2152,(R u121 Z3137 121)⟩,⟨⟨Z400,Z4165,Z400,Z400⟩,(R (R Z1443 u91 91) u96 96),Z2368,Z3412⟩,⟨Z542,Z1775,Z2547,Z3653⟩,⟨Z901,Z1957,(R u56 Z2814 56),Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),(R Z2218 u108 108),(R (R Z3209 u94 94) u122 122)⟩,⟨(R u65 Z441 65),(R u32 (R u30 Z1512 30) 32),Z2388,Z3493⟩,⟨Z597,(R Z1813 u97 97),Z2594,Z3712⟩,⟨Z942,(R u101 Z1997 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3871⟩⟩,⟨⟨⟨Z172,Z4104,Z172,Z172⟩,(R u56 (R u32 Z1202 32) 56),(R u101 Z2316 101),Z3291⟩,⟨Z475,(R (R (R Z1602 u79 79) u91 91) u96 96),Z2416,Z3522⟩,⟨(R (R Z668 u69 69) u79 79),Z1860,Z2675,Z3758⟩,⟨(R (R Z1015 u28 28) u52 52),(R u56 Z2030 56),(R u121 Z2940 121),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3933,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2100 121),(R Z3100 u122 122)⟩,⟨⟨Z291,Z4133,Z291,Z291⟩,Z1328,Z2352,Z3335⟩,⟨Z503,Z1756,(R Z2482 u108 108),Z3620⟩,⟨Z816,(R u37 Z1911 37),Z2771,Z3791⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4017,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1132 21),(R (R Z2167 u108 108) u122 122),(R Z3155 u117 117)⟩,⟨Z404,(R u30 (R u21 Z1452 21) 30),Z2372,Z3432⟩,⟨(R (R Z563 u79 79) u91 91),(R Z1788 u33 33),(R (R Z2563 u52 52) u58 58),Z3660⟩,⟨(R Z906 u17 17),(R u37 Z1961 37),(R Z2832 u53 53),Z3833⟩⟩,⟨⟨⟨Z150,Z4047,Z150,Z150⟩,(R u32 Z1187 32),Z2222,Z3231⟩,⟨Z455,(R u32 (R u30 Z1516 30) 32),(R u15 Z2392 15),Z3501⟩,⟨(R Z613 u108 108),Z1819,(R (R Z2616 u52 52) u59 59),Z3718⟩,⟨(R (R Z962 u17 17) u27 27),Z2009,(R u57 Z2923 57),Z3875⟩⟩,⟨⟨⟨Z176,Z4111,Z176,Z176⟩,Z1235,Z2330,(R (R Z3312 u96 96) u120 120)⟩,⟨Z480,Z1712,(R Z2434 u79 79),Z3564⟩,⟨Z678,(R Z1868 u108 108),Z2682,Z3762⟩,⟨Z1023,Z2044,(R u121 Z2944 121),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3916,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1038,Z2055,(R u121 Z3036 121)⟩,⟨⟨Z181,Z4116,Z181,Z181⟩,(R u121 Z1268 121),Z2339,Z3318⟩,⟨Z489,Z1728,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3599⟩,⟨(R Z718 u94 94),(R u37 Z1879 37),Z2693,Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3944,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),(R (R Z2138 u44 44) u58 58),(R u57 Z3106 57)⟩,⟨⟨(R Z323 u5 5),Z4141,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1340 u94 94) u122 122),Z2358,Z3352⟩,⟨(R u15 Z513 15),(R Z1761 u97 97),(R Z2487 u108 108),Z3641⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1935 101),Z2799,Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4026,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1144 21),(R (R Z2191 u44 44) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u1 Z417 1),(R Z1496 u94 94),Z2379,Z3439⟩,⟨(R (R Z587 u16 16) u44 44),Z1799,Z2583,Z3668⟩,⟨Z924,(R u37 Z1974 37),(R (R Z2854 u117 117) u120 120),Z3860⟩⟩,⟨⟨⟨Z158,(R (R Z4056 u27 27) u91 91),Z158,Z158⟩,(R u32 Z1193 32),(R u37 Z2285 37),Z3245⟩,⟨Z466,(R u32 (R u15 Z1556 15) 32),(R u15 Z2400 15),Z3510⟩,⟨(R u15 Z619 15),(R Z1840 u44 44),Z2639,Z3733⟩,⟨(R (R Z984 u81 81) u91 91),(R u56 Z2021 56),(R u57 Z2928 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1044 21),(R u57 Z2067 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z185,Z4123,Z185,Z185⟩,Z1288,Z2343,Z3322⟩,⟨Z496,(R Z1735 u33 33),Z2464,Z3613⟩,⟨(R u15 Z736 15),(R u101 Z1895 101),Z2753,Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3951,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R (R Z2143 u44 44) u58 58),(R u57 Z3118 57)⟩,⟨⟨(R Z377 u16 16),Z4151,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1440,Z2365,Z3388⟩,⟨Z521,Z1771,(R u121 Z2516 121),Z3649⟩,⟨Z897,(R u101 Z1939 101),(R u56 Z2811 56),Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4033,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1166 85),Z2214,(R Z3205 u122 122)⟩,⟨(R u65 Z434 65),(R u30 Z1507 30),Z2385,Z3467⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1809,(R Z2591 u122 122),Z3707⟩,⟨(R Z930 u81 81),(R u101 Z1987 101),(R u56 Z2863 56),Z3864⟩⟩,⟨⟨⟨Z162,(R (R Z4063 u27 27) u91 91),Z162,Z162⟩,(R u32 Z1199 32),(R u101 Z2304 101),Z3261⟩,⟨Z472,(R u32 (R u15 Z1563 15) 32),Z2411,Z3517⟩,⟨(R Z643 u5 5),Z1847,Z2644,Z3746⟩,⟨(R (R Z1011 u28 28) u52 52),Z2026,(R u121 Z2937 121),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3930,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1060 85),(R u57 Z2080 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z284,Z4130,Z284,Z284⟩,(R u30 Z1305 30),Z2347,Z3328⟩,⟨Z500,Z1753,Z2476,Z3617⟩,⟨(R (R u15 Z748 15) u16 16),(R u37 Z1907 37),(R u56 Z2767 56),Z3786⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3958,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1129,Z2161,(R u121 Z3138 121)⟩,⟨⟨Z401,Z4166,Z401,Z401⟩,(R (R Z1445 u91 91) u96 96),Z2369,Z3415⟩,⟨Z547,Z1782,Z2551,Z3654⟩,⟨Z902,Z1958,(R u56 Z2815 56),Z3830⟩⟩,⟨⟨⟨Z139,Z4041,Z139,Z139⟩,(R u85 Z1170 85),(R Z2219 u108 108),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u65 Z443 65),(R u32 (R u30 Z1513 30) 32),(R u15 Z2389 15),Z3495⟩,⟨Z599,(R Z1814 u97 97),Z2610,Z3713⟩,⟨Z943,(R u101 Z1998 101),(R (R u56 Z2883 56) u64 64),Z3872⟩⟩,⟨⟨⟨Z173,Z4105,Z173,Z173⟩,Z1214,(R u101 Z2317 101),Z3293⟩,⟨Z477,(R (R (R Z1604 u79 79) u91 91) u96 96),Z2420,Z3524⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1865 u108 108),Z2676,Z3759⟩,⟨Z1017,(R u56 Z2031 56),(R u121 Z2941 121),(R (R Z3902 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3937,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R u121 Z2102 121),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R Z296 u69 69),Z4134,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1336 u94 94) u122 122),Z2353,Z3337⟩,⟨Z504,Z1757,(R Z2483 u108 108),Z3632⟩,⟨Z818,(R u37 Z1913 37),(R Z2778 u53 53),Z3792⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4018 u27 27) u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1133 21),(R Z2168 u122 122),Z3158⟩,⟨Z405,(R u30 (R u21 Z1455 21) 30),Z2373,Z3433⟩,⟨(R (R Z564 u79 79) u91 91),(R Z1791 u33 33),(R (R Z2565 u52 52) u58 58),Z3661⟩,⟨(R Z908 u17 17),(R u37 Z1969 37),Z2849,Z3835⟩⟩,⟨⟨⟨Z151,Z4049,Z151,Z151⟩,Z1188,Z2276,(R (R Z3232 u59 59) u64 64)⟩,⟨Z459,(R u30 Z1519 30),Z2394,Z3505⟩,⟨(R Z614 u108 108),Z1822,(R (R Z2618 u52 52) u59 59),Z3719⟩,⟨Z968,Z2011,(R u57 Z2924 57),Z3876⟩⟩,⟨⟨⟨Z177,Z4112,Z177,Z177⟩,(R u57 Z1242 57),Z2332,(R (R Z3314 u96 96) u120 120)⟩,⟨Z481,Z1723,Z2435,Z3568⟩,⟨Z689,(R Z1869 u108 108),Z2683,Z3763⟩,⟨Z1026,Z2046,(R (R u121 Z2945 121) u122 122),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3917,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1039,(R Z2058 u120 120),(R u121 Z3037 121)⟩,⟨⟨Z182,Z4117,Z182,Z182⟩,(R u121 Z1271 121),Z2340,Z3319⟩,⟨Z491,Z1729,(R (R Z2459 u16 16) u64 64),Z3601⟩,⟨Z719,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2696 u120 120),Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3945 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u30 (R u21 Z1085 21) 30),(R (R Z2140 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨Z333,Z4145,Z333,Z333⟩,Z1434,Z2359,Z3353⟩,⟨Z516,(R Z1763 u97 97),Z2488,Z3642⟩,⟨Z883,(R u101 Z1936 101),(R (R Z2802 u117 117) u120 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4027,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1156 85),(R (R Z2193 u44 44) u59 59),Z3186⟩,⟨(R u1 Z420 1),(R u32 (R u30 Z1501 30) 32),Z2380,Z3447⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1800,Z2586,Z3670⟩,⟨Z925,Z1983,(R (R Z2855 u117 117) u120 120),Z3861⟩⟩,⟨⟨⟨Z159,(R (R Z4057 u27 27) u91 91),Z159,Z159⟩,Z1194,(R u37 Z2287 37),Z3258⟩,⟨Z469,(R u32 Z1557 32),(R u15 Z2401 15),Z3512⟩,⟨(R u15 Z621 15),(R (R Z1842 u44 44) u52 52),Z2641,Z3735⟩,⟨(R (R Z988 u81 81) u91 91),Z2022,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3924 u27 27) u91 91),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1046 21),(R u57 Z2070 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z186,Z4124,Z186,Z186⟩,(R u30 Z1293 30),Z2344,Z3323⟩,⟨Z497,Z1749,Z2465,Z3614⟩,⟨(R u15 Z743 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u56 Z2764 56),Z3782⟩⟩,⟨⟨⟨Z87,Z3952,Z87,Z87⟩,(R u85 Z1109 85),Z2148,(R Z3129 u53 53)⟩,⟨⟨(R Z378 u16 16),Z4152,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1441 u91 91) u96 96),Z2366,Z3399⟩,⟨(R u15 Z525 15),Z1773,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3651⟩,⟨Z898,(R u101 Z1940 101),(R u56 Z2812 56),Z3827⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4034 u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),Z2215,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u65 Z437 65),(R u30 Z1510 30),(R u15 Z2386 15),Z3488⟩,⟨Z592,Z1810,(R Z2592 u122 122),Z3708⟩,⟨(R Z932 u81 81),(R u101 Z1995 101),(R u56 Z2869 56),Z3866⟩⟩,⟨⟨⟨Z163,(R (R Z4064 u27 27) u91 91),Z163,Z163⟩,(R u56 (R u32 Z1200 32) 56),(R u101 Z2310 101),Z3262⟩,⟨Z473,(R u15 Z1573 15),Z2413,Z3519⟩,⟨Z650,Z1848,Z2645,Z3749⟩,⟨(R (R Z1013 u28 28) u52 52),(R u56 Z2028 56),(R u121 Z2938 121),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3931,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1062 85),(R u121 Z2093 121),Z3096⟩,⟨⟨Z287,Z4131,Z287,Z287⟩,(R (R Z1312 u28 28) u58 58),Z2348,Z3331⟩,⟨Z501,Z1754,Z2477,Z3618⟩,⟨(R (R u15 Z749 15) u16 16),(R u37 Z1908 37),(R u56 Z2768 56),Z3787⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3959,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1130 21),(R (R Z2164 u108 108) u122 122),(R u121 Z3143 121)⟩,⟨⟨Z402,Z4167,Z402,Z402⟩,Z1447,Z2370,Z3417⟩,⟨(R (R Z559 u79 79) u91 91),Z1785,Z2560,Z3656⟩,⟨Z903,(R u37 Z1959 37),Z2823,Z3831⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,(R u85 Z1171 85),(R Z2220 u108 108),Z3211⟩,⟨(R u65 Z446 65),(R u32 (R u30 Z1514 30) 32),Z2390,Z3496⟩,⟨Z603,(R Z1817 u97 97),Z2613,Z3715⟩,⟨Z946,(R u101 Z1999 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3873⟩⟩,⟨⟨⟨Z174,Z4106,Z174,Z174⟩,Z1220,Z2325,Z3296⟩,⟨Z478,(R u32 (R u30 Z1608 30) 32),Z2425,Z3525⟩,⟨Z671,(R Z1866 u108 108),Z2677,Z3760⟩,⟨Z1019,Z2033,(R u121 Z2942 121),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3938,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),(R u121 Z2106 121),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R Z298 u69 69),Z4138,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1337 u94 94) u122 122),Z2354,Z3339⟩,⟨Z505,Z1758,(R Z2484 u108 108),Z3635⟩,⟨Z821,(R u101 Z1932 101),Z2796,Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4022,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1140 21),(R (R Z2169 u108 108) u122 122),Z3166⟩,⟨Z406,(R u30 (R u21 Z1456 21) 30),Z2374,Z3434⟩,⟨Z565,Z1796,(R (R Z2567 u52 52) u58 58),Z3663⟩,⟨Z920,(R u37 Z1970 37),Z2850,Z3854⟩⟩,⟨⟨⟨Z155,(R (R Z4053 u27 27) u91 91),Z155,Z155⟩,(R u56 Z1189 56),(R u37 Z2278 37),(R (R Z3233 u59 59) u64 64)⟩,⟨Z460,(R u30 Z1520 30),(R u15 Z2395 15),Z3506⟩,⟨(R Z615 u108 108),Z1825,(R (R Z2619 u52 52) u59 59),Z3721⟩,⟨Z969,Z2016,(R u57 Z2925 57),Z3878⟩⟩,⟨⟨⟨Z178,Z4113,Z178,Z178⟩,(R u57 Z1245 57),Z2333,(R (R Z3315 u96 96) u120 120)⟩,⟨Z484,Z1724,Z2437,Z3569⟩,⟨(R u30 Z690 30),(R Z1870 u108 108),Z2687,Z3764⟩,⟨Z1029,Z2048,(R u121 Z3026 121),Z3910⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
