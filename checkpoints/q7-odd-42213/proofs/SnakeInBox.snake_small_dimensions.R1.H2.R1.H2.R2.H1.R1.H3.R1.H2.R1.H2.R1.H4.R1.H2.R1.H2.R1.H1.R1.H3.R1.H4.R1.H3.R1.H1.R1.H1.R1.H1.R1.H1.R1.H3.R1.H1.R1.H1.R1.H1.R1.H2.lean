import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2753221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (lf 1026919682631049348) (lf 16040714439) (lf 1974385)) (node (node (lf 9887797121271134814221) (lf 116559507521576) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 15906349229) (lf 1761433) (lf 141304224653501)) (node (lf 117108525670547) (lf 103366241173668) (lf 140202833862863) (lf 3457297)) (node (lf 121506572230797) (lf 175926021586976) (lf 1071984270166769830) (lf 3178821))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (lf 100616656707719) (lf 123709085573265) (lf 141303419347177)) (node (node (lf 13892706439) (lf 125356540198966) (lf 13892706439) (lf 13892706439)) (lf 11745419407) (lf 1810525) (lf 141304358887647)) (node (lf 47830433718279) (lf 104465887019158) (lf 1585320401457348640) (lf 3277083)) (node (lf 14966841499) (lf 56630151012359) (lf 1080992019110461608) (lf 3211601))) (node (node (node (lf 4764803079) (lf 1179664) (lf 4764803079) (lf 4764803079)) (lf 57727649128457) (lf 14295916691) (lf 2056371)) (node (node (lf 7674638256168252850312) (lf 126458065109076) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524493969) (lf 105181121531399715726983244) (lf 17249050865)) (node (lf 14429642887) (lf 103916399665309) (lf 59930162520101) (lf 3506473)) (node (lf 6509830161) (lf 14631420108) (lf 139104396091565) (lf 3277149))) (node (node (node (lf 22541666164743) (lf 126454038577176) (lf 22541666164743) (lf 22541666164743)) (lf 1433773) (lf 14295802005) (lf 16980598971)) (node (node (lf 46731190509587) (lf 131956831289446) (lf 46731190509587) (lf 46731190509587)) (lf 12282405043) (lf 8265136760400524181660) (lf 3449251)) (node (lf 10805780629) (lf 69823216705591) (lf 1062977070777794724) (lf 3359031)) (node (lf 55528894341157) (lf 15906611405) (lf 69826438291535) (lf 3391845)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (lf 30239321546759) (lf 16040714383) (lf 62129722695761)) (node (node (lf 112710479126669) (lf 138549740404776) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 123159665344664) (lf 1139548160517701820)) (node (lf 117108525703317) (lf 103366241058964) (lf 14967070935) (lf 3277077)) (node (lf 8117414157133615939732) (lf 55531042021381) (lf 62129454243881) (lf 3293509))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (lf 127005338427527) (lf 132505178579089) (lf 8892402629997261095088)) (node (node (lf 44533509398537) (lf 139650191573046) (lf 44533509398537) (lf 44533509398537)) (lf 16040452239) (lf 68725718605909) (lf 140204578824383)) (node (lf 10256632912558071889926) (lf 1531963) (lf 17248821471) (lf 3522845)) (node (lf 999903581619568790) (lf 127008023109831) (lf 62129722662957) (lf 3375445))) (node (node (node (lf 79187223900077411688054791) (lf 125353990062096) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 10920940892388331929608) (lf 981902380739747986) (lf 137454121795762)) (node (node (lf 82814444134824463330082835) (lf 123159664394326) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030833321) (lf 123709890977949) (lf 3162371)) (node (lf 18143619768341) (lf 139100905971885) (lf 59930162274341) (lf 3244331)) (node (lf 10805780625) (lf 7315529805) (lf 130307497500845) (lf 3318163))) (node (node (node (lf 9739988966106397196292) (lf 100066027552796) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1417261) (lf 1540282755446358038) (lf 1144052860663316666)) (node (node (lf 46731190542357) (lf 139654889193596) (lf 46731190542357) (lf 46731190542357)) (lf 12282388627) (lf 1826911) (lf 3383707)) (node (lf 1270064576834273307) (lf 140200551866551) (lf 61029808365639) (lf 3506487)) (node (lf 99517413531813) (lf 5436465223) (lf 140203907735783) (lf 3539301)))) (node (node (node (node (lf 1089541) (lf 3359091) (lf 1089541) (lf 1089541)) (lf 56628540203047) (lf 53331750412305) (lf 13577312605488510992432)) (node (node (lf 918828892453707908) (lf 116560312827956) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449468967) (lf 8255152219) (lf 69826438225983)) (node (lf 117108525670533) (lf 1396149973036711974) (lf 17114587351) (lf 3326231)) (node (lf 10805764239) (lf 117111747289221) (lf 128108608659625) (lf 3293511))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (lf 1035927981531652230) (lf 1728595) (lf 1007699)) (node (node (lf 88520417992841) (lf 1867876) (lf 88520417992841) (lf 88520417992841)) (lf 7583703087) (lf 68725987057749) (lf 1153061708313116862)) (node (lf 10268893319) (lf 12685107355) (lf 17248821409) (lf 3211559)) (node (lf 1318945) (lf 126457663250566) (lf 68726792429613) (lf 3490133))) (node (node (node (lf 11208351879) (lf 92369177608216) (lf 11208351879) (lf 11208351879)) (lf 1044931881915957412) (lf 1531274456545771540) (lf 8523849851)) (node (node (lf 14161207443) (lf 139652339056726) (lf 14161207443) (lf 14161207443)) (lf 1080961229026328744) (lf 139103322218701) (lf 3227907)) (node (lf 10330320810210796666888) (lf 1135011022429913260) (lf 13134568224772871192612) (lf 3178801)) (node (lf 123705863938193) (lf 5167947789) (lf 1135037413527748780) (lf 3440993))) (node (node (node (lf 92918464454791) (lf 123155772080156) (lf 92918464454791) (lf 92918464454791)) (lf 3020201997) (lf 14430134423) (lf 208915598884972)) (node (lf 46731190509573) (lf 1387137825643986964) (lf 69825498701911) (lf 3227913)) (node (lf 14698127515) (lf 17114325175) (lf 13208337187768711561254) (lf 3350935)) (node (lf 125906229469349) (lf 7449731143) (lf 140203907735727) (lf 3457383)))) (node (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (lf 10847144912192706764806) (lf 62128917192721) (lf 132507192107241)) (node (node (lf 113809185431687) (lf 1490998) (lf 113809185431687) (lf 113809185431687)) (lf 11879702695) (lf 14832853203) (lf 1720444884026638398)) (node (lf 1237015) (lf 105015642841255) (lf 53332690051153) (lf 3473689)) (node (lf 14966841505) (lf 125358017388676) (lf 16175145189) (lf 3244363))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663433) (lf 6107619411) (lf 679987)) (node (node (lf 6493974569610265067656) (lf 2080894) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288670225) (lf 68725987057693) (lf 141304359002337)) (node (lf 12282159251) (lf 16845889723) (lf 194620404039779) (lf 3375401)) (node (lf 6509830173) (lf 181425459019852) (lf 139104396091621) (lf 3424599))) (node (node (node (lf 13356032135) (lf 116558433779736) (lf 13356032135) (lf 13356032135)) (lf 1044931881915941000) (lf 14295916693) (lf 8523833403)) (node (node (lf 1220629) (lf 138553498501216) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 121510330736797) (lf 3318163)) (node (lf 1261025489527668744) (lf 8523341883) (lf 1062977070778040516) (lf 3424565)) (node (lf 29139809902597) (lf 14027432077) (lf 62129856897071) (lf 3539297))) (node (node (node (lf 92919001325701) (lf 138548935098396) (lf 92919001325701) (lf 92919001325701)) (lf 15906250925) (lf 122609976533143) (lf 141304224768237)) (node (lf 83418980840616371454885892) (lf 1387137825643986964) (lf 12913288357932669026382) (lf 3293453)) (node (lf 51129505521685) (lf 175926021586976) (lf 131407143297191) (lf 3473729)) (node (lf 125905692565637) (lf 14966989007) (lf 140203773255855) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (lf 1368103) (lf 13893165199) (lf 62129856946257)) (node (node (lf 86321394720901) (lf 117659019165736) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 1843413) (lf 1153060609606910172)) (node (lf 117110136283283) (lf 103366241173652) (lf 15101321423) (lf 3522833)) (node (lf 121506572181645) (lf 21475229728) (lf 1908841) (lf 3195205))) (node (node (node (lf 78582687194285503361908741) (lf 3391869) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005875314855) (lf 132505178595473) (lf 141303419347121)) (node (node (lf 927837190414786694) (lf 126456051843126) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 53332555817045) (lf 141304358887615)) (node (lf 47832447000599) (lf 100617260679318) (lf 1585320401457250336) (lf 3391773)) (node (lf 14966841487) (lf 56630687883271) (lf 1941613) (lf 3244369))) (node (node (node (lf 2617434119) (lf 116557896908816) (lf 2617434119) (lf 2617434119)) (lf 10920688686960707141640) (lf 14698602707) (lf 1859795)) (node (node (lf 7674638256168252833928) (lf 131955623329876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849705) (lf 105181121531399715726917660) (lf 17249050849)) (node (lf 14429905047) (lf 139100906021045) (lf 55531981545509) (lf 3522857)) (node (lf 10805813401) (lf 1679437) (lf 132507057627309) (lf 3293533))) (node (node (node (lf 13745036271621) (lf 131951596797976) (lf 13745036271621) (lf 13745036271621)) (lf 1532077) (lf 990909030104334484) (lf 17114816731)) (node (node (lf 46732801122323) (lf 138553901154406) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 9298167940976811344028) (lf 3457285)) (node (lf 10268876937) (lf 69823216672815) (lf 1892455) (lf 3408183)) (node (lf 55528894275589) (lf 15906480269) (lf 69826438291503) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 8781650092566125265038) (lf 62129722695729)) (node (node (lf 112711552868493) (lf 139649252048936) (lf 112711552868493) (lf 112711552868493)) (lf 4228259887) (lf 1794139) (lf 1153060608667254972)) (node (lf 99516071190661) (lf 1499191) (lf 17114587355) (lf 3211543)) (node (lf 8117414157133615939724) (lf 1459212463857246212) (lf 62129454227497) (lf 3342661))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 132506252353681) (lf 9445818464106941382832)) (node (node (lf 82209907429036952849072140) (lf 1736788) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1450033) (lf 51133398294557) (lf 1153061709118554334)) (node (lf 10256777044238822162438) (lf 4228341787) (lf 15101305041) (lf 3227941)) (node (lf 999903581619568782) (lf 118211393151111) (lf 68727060930637) (lf 3391829))) (node (node (node (lf 10134560903) (lf 126453501706256) (lf 10134560903) (lf 10134560903)) (lf 10920940892388331913224) (lf 1744981) (lf 2105577)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 139103053766869) (lf 3187075)) (node (lf 13745439023113) (lf 139100905971869) (lf 13134568226422340206660) (lf 3309867)) (node (lf 15100813465) (lf 5436448781) (lf 139104127393965) (lf 3342687))) (node (node (node (lf 9740061023700435124228) (lf 1277980) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288703013) (lf 1540278906820018198) (lf 2072701)) (node (lf 29138736029701) (lf 837769598330101906) (lf 53332690034775) (lf 3408135)) (node (lf 1270064576834265106) (lf 17114325179) (lf 61029808136231) (lf 3522871)) (node (lf 95119098552453) (lf 6376005711) (lf 132507192058063) (lf 3359079)))) (node (node (node (node (lf 872488965) (lf 3391859) (lf 872488965) (lf 872488965)) (lf 56628540137479) (lf 62127843434513) (lf 13577312605488510795824)) (node (node (lf 1216014783430656015) (lf 117659824472116) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 4228243471) (lf 6376087635) (lf 1720444884832075870)) (node (lf 117110136348821) (lf 1396149973036711958) (lf 17114587343) (lf 3375385)) (node (lf 12819112087) (lf 125907840311429) (lf 16175145191) (lf 3342663))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 5839167571) (lf 1007667)) (node (node (lf 97317584773263) (lf 1884262) (lf 97317584773263) (lf 97317584773263)) (lf 3288703017) (lf 53332555767837) (lf 1148555359906676926)) (node (lf 12282175639) (lf 16845873339) (lf 9445746397716005126304) (lf 3227943)) (node (lf 18143888220177) (lf 647245) (lf 13429734148748914294828) (lf 3539285))) (node (node (node (lf 13355835527) (lf 98966247473176) (lf 13355835527) (lf 13355835527)) (lf 8560081976655523119240) (lf 1531270608053633044) (lf 8389615707)) (node (node (lf 12013756563) (lf 125359358771296) (lf 12013756563) (lf 12013756563)) (lf 1080961229026328720) (lf 123709890863261) (lf 3252619)) (node (lf 1261025489527685140) (lf 1135011022429847708) (lf 13134568226422339960868) (lf 3211569)) (node (lf 1351717) (lf 7315628109) (lf 1957999) (lf 3473761))) (node (node (node (lf 92919001325703) (lf 125354795368476) (lf 92919001325703) (lf 92919001325703)) (lf 7315234853) (lf 14967038151) (lf 208915598884956)) (node (lf 46732801187861) (lf 169328347856932) (lf 69825498701903) (lf 3293449)) (node (lf 120407060603027) (lf 17114325167) (lf 13208364209916567142438) (lf 3375425)) (node (lf 125905424130181) (lf 5302181903) (lf 140203773452495) (lf 3539303)))) (node (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (lf 100617059377319) (lf 12396644407632502292496) (lf 141303419363565)) (node (node (lf 11745239183) (lf 116560447045686) (lf 11745239183) (lf 11745239183)) (lf 12819243183) (lf 14967070875) (lf 14093884496544365527102)) (node (lf 30238247673875) (lf 100617327796375) (lf 53332690051105) (lf 3490073)) (node (lf 10403111055) (lf 1630279) (lf 132506789388457) (lf 3260747))) (node (node (node (lf 1105927) (lf 83572547584016) (lf 1105927) (lf 1105927)) (lf 57727649128487) (lf 5839151123) (lf 1666398938913718322)) (node (node (lf 7674566190327676371080) (lf 117661971955796) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7583703081) (lf 68725718556749) (lf 17249067249)) (node (lf 14429642899) (lf 12550824091) (lf 15504023779) (lf 3408169)) (node (lf 2214797329) (lf 1695949) (lf 132507057823949) (lf 3473751))) (node (node (node (lf 7305658333200028598407) (lf 117657945423896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 385069) (lf 117112149942421) (lf 8255135803)) (node (node (lf 15944596496403) (lf 139653010145376) (lf 15944596496403) (lf 15944596496403)) (lf 3557187603) (lf 139103053717661) (lf 3326211)) (node (lf 10268893333) (lf 4228309039) (lf 1062977070778040484) (lf 3473717)) (node (lf 55528894308389) (lf 14832738501) (lf 69826572574799) (lf 3309923))) (node (node (node (lf 92919001391241) (lf 139648446742556) (lf 92919001391241) (lf 92919001391241)) (lf 12684992677) (lf 999917328870719638) (lf 141304224768221)) (node (lf 86321931657363) (lf 169328347742228) (lf 12913288357382577635406) (lf 3211535)) (node (lf 10478164982626875818004) (lf 21475344432) (lf 1071984270166999238) (lf 3506497)) (node (lf 125906229436549) (lf 16040730831) (lf 1080995317645164718) (lf 3211631))))) (node (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (lf 30239724216359) (lf 16040845519) (lf 62129856946225)) (node (node (lf 95117487743109) (lf 123156577386536) (lf 95117487743109) (lf 95117487743109)) (lf 8707709976289488437388) (lf 1745049) (lf 1153060609606910140)) (node (lf 86321931657349) (lf 99517749035156) (lf 17114603743) (lf 3391763)) (node (lf 6936696433977169445004) (lf 1613893) (lf 62129454243941) (lf 3227973))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (lf 127004935774343) (lf 132506252353741) (lf 9445818464107210014928)) (node (node (lf 44533509398541) (lf 131953610063926) (lf 44533509398541) (lf 44533509398541)) (lf 12819226767) (lf 68725987057755) (lf 141304358756543)) (node (lf 47832446984211) (lf 104465886920854) (lf 1585320401323032608) (lf 3440925)) (node (lf 855771900466610318) (lf 1468220762757849094) (lf 68727060930661) (lf 3293521))) (node (node (node (lf 4764917767) (lf 117657408552976) (lf 4764917767) (lf 4764917767)) (lf 10920940892388331929636) (lf 14430134419) (lf 1859763)) (node (node (lf 1543675923) (lf 138552693194836) (lf 1543675923) (lf 1543675923)) (lf 132503030849681) (lf 105181121517887267174711324) (lf 17248952545)) (node (lf 118209782145159) (lf 139100906021021) (lf 59930430971973) (lf 3162411)) (node (lf 10805813393) (lf 5436448837) (lf 139104127590605) (lf 3342685))) (node (node (node (lf 22541666164741) (lf 139648178307096) (lf 22541666164741) (lf 22541666164741)) (lf 1532079) (lf 1761367) (lf 17114816699)) (node (node (lf 15944596496389) (lf 138554572243056) (lf 15944596496389) (lf 15944596496389)) (lf 12148170899) (lf 9298167940976811278492) (lf 3514795)) (node (lf 720660063086346376) (lf 11732696719070832541742) (lf 61029942616103) (lf 3424567)) (node (lf 10773132750418941878276) (lf 8707854109071898083468) (lf 13503521126143398363182) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (lf 56627600613383) (lf 1712209) (lf 62129454063665)) (node (node (lf 95118293049477) (lf 100067638165556) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 6376104027) (lf 2089087)) (node (lf 117110136316053) (lf 34638307680295) (lf 140202699579599) (lf 3277079)) (node (lf 8117414155484147122316) (lf 1459221259950268420) (lf 132506789404901) (lf 3211591))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (lf 819750800968704134) (lf 1080987069898670284) (lf 9445818463007429755056)) (node (node (lf 82209907429036952849072136) (lf 1753174) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288719401) (lf 68725718605853) (lf 1153061709118554302)) (node (lf 10268893331) (lf 11585104751532957909018) (lf 17248821469) (lf 3309861)) (node (lf 999903581619536014) (lf 127008023044231) (lf 68727060930605) (lf 3424597))) (node (node (node (lf 11208302727) (lf 131951059927056) (lf 11208302727) (lf 11208302727)) (lf 128104447385737) (lf 51132995510293) (lf 2097384)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 121510733455517) (lf 3195139)) (node (lf 18143619768329) (lf 139100905906333) (lf 13134568226422340206628) (lf 3326251)) (node (lf 15100813457) (lf 6241755205) (lf 1080994217999302828) (lf 3375457))) (node (node (node (lf 9740061028098481635332) (lf 116558702215196) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 3288702989) (lf 1540282755446259734) (lf 68727732019293)) (node (lf 46730922074117) (lf 1482805) (lf 69825498701915) (lf 3178761)) (node (lf 10537361555) (lf 12819292335) (lf 13208364209916567371846) (lf 3391803)) (node (lf 125905692598437) (lf 7449747535) (lf 132507192058031) (lf 3408231)))) (node (node (node (node (lf 1409359877) (lf 3424627) (lf 1409359877) (lf 1409359877)) (lf 10846928735012546469894) (lf 62128917192781) (lf 13577312605488242360368)) (node (node (lf 1216014783430647814) (lf 123157382692916) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 7449600047) (lf 8255168603) (lf 1720444884832075838)) (node (lf 117110136283269) (lf 1396146124410372118) (lf 9371954918371161194702) (lf 3408153)) (node (lf 14966595735) (lf 125908377182341) (lf 132506789404841) (lf 3162443))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (lf 26940786663461) (lf 6107603027) (lf 811091)) (node (node (lf 114910844559503) (lf 1966192) (lf 114910844559503) (lf 114910844559503)) (lf 3288702993) (lf 68725987057741) (lf 17249067261)) (node (lf 14429659287) (lf 12819325107) (lf 1859683) (lf 3309863)) (node (lf 2214830105) (lf 745549) (lf 13429788193594314162220) (lf 3359063))) (node (node (node (lf 11208417415) (lf 100065759117336) (lf 11208417415) (lf 11208417415)) (lf 1044928033423917192) (lf 12544200348022960848916) (lf 8389615675)) (node (node (lf 14161240211) (lf 126458870415456) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 139103322218653) (lf 3260675)) (node (lf 1261021641035644936) (lf 1564735) (lf 130307766132901) (lf 3375413)) (node (lf 29140078370853) (lf 14027432133) (lf 69826572574823) (lf 3490145))) (node (node (node (lf 84122371432581) (lf 126454307012636) (lf 84122371432581) (lf 84122371432581)) (lf 11879686309) (lf 14967038103) (lf 1711436586065690716)) (node (lf 46732801122309) (lf 169328347856916) (lf 69825364451415) (lf 3326217)) (node (lf 981886983818403986) (lf 1144019321196298414) (lf 128108608413863) (lf 3408193)) (node (lf 99517413499013) (lf 7449862223) (lf 140203773452463) (lf 3178861)))) (node (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (lf 96218610196615) (lf 12396716465226540220432) (lf 141303419363537)) (node (node (lf 13892722831) (lf 117659958689846) (lf 13892722831) (lf 13892722831)) (lf 16040468655) (lf 14698569883) (lf 141304358985967)) (node (lf 47830433718291) (lf 105015642742935) (lf 53332555735073) (lf 3522841)) (node (lf 12819062935) (lf 56630687948871) (lf 15638241449) (lf 3293515))) (node (node (node (lf 1543577607) (lf 85771570872336) (lf 1543577607) (lf 1543577607)) (lf 57727112241161) (lf 6107586579) (lf 2056419)) (node (node (lf 7674638247921714299016) (lf 123159530176596) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7583703057) (lf 68725718556701) (lf 17249067233)) (node (lf 118209782145171) (lf 16845856923) (lf 15436906723) (lf 3424553)) (node (lf 53328528744465) (lf 1794253) (lf 132507057823917) (lf 3490135))) (node (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (lf 483373) (lf 14832804037) (lf 17114833147)) (node (node (lf 29138736029715) (lf 131956697071716) (lf 29138736029715) (lf 29138736029715)) (lf 3959873587) (lf 139103053652125) (lf 3350935)) (node (lf 10805780631) (lf 8523341879) (lf 1044961022799544484) (lf 3506485)) (node (lf 55528088969221) (lf 15906480325) (lf 69826572574767) (lf 3342691))) (node (node (node (lf 756688309476966532) (lf 100066832859176) (lf 756688309476966532) (lf 756688309476966532)) (lf 11611185293) (lf 1761493) (lf 141304224768189)) (node (lf 99516071190675) (lf 103915996995749) (lf 140202833862875) (lf 3244303)) (node (lf 10478164982626875768844) (lf 21475344416) (lf 1071984270166999206) (lf 3522881)) (node (lf 810742502202318980) (lf 14027448463) (lf 1144046262788145326) (lf 3285391))))) (node (node (node (node (node (lf 141838207991812) (lf 3441009) (lf 141838207991812) (lf 141838207991812)) (lf 56628003282983) (lf 14966972559) (lf 62129856716849)) (node (node (lf 95118293082253) (lf 131952670539816) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 1843353) (lf 1153060609606779068)) (node (lf 99516339658901) (lf 846776247694688404) (lf 140202699612375) (lf 3178773)) (node (lf 8117288054694580748428) (lf 55531042086981) (lf 57731273498665) (lf 3260741))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (lf 127005875364007) (lf 123709085556881) (lf 9445818464107210014896)) (node (node (lf 44532435656713) (lf 138550679928886) (lf 44532435656713) (lf 44532435656713)) (lf 16040583343) (lf 53332555816989) (lf 140204578824415)) (node (lf 47832446984199) (lf 855784546461073558) (lf 15101321437) (lf 3490077)) (node (lf 999887088542466190) (lf 1468229558850871302) (lf 62129722662989) (lf 3342673))) (node (node (node (lf 4765048839) (lf 123154966773776) (lf 4765048839) (lf 4765048839)) (lf 10920940888539839889416) (lf 14698569875) (lf 1728691)) (node (node (lf 5570224147) (lf 139652204838996) (lf 5570224147) (lf 5570224147)) (lf 97318390276241) (lf 139103322218715) (lf 1157564759124345056)) (node (lf 1253401) (lf 103915996946589) (lf 57731139018789) (lf 3195179)) (node (lf 15100813469) (lf 6241787981) (lf 139104127590573) (lf 3211615))) (node (node (node (lf 22541666230281) (lf 98966515908636) (lf 22541666230281) (lf 22541666230281)) (lf 12483674284) (lf 1540282755446358086) (lf 16846119099)) (node (node (lf 29139004497941) (lf 139654083887216) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 9298154428528259072156) (lf 3547567)) (node (lf 1270064574820999186) (lf 12819325111) (lf 57731273252903) (lf 3473719)) (node (lf 10773348923201055662084) (lf 1695823) (lf 13503584176538181550126) (lf 3506533)))) (node (node (node (node (lf 9798992004) (lf 3539313) (lf 9798992004) (lf 9798992004)) (lf 30239724199943) (lf 62128917192783) (lf 13577312605488510992464)) (node (node (lf 918828891648401540) (lf 1474612) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243495) (lf 6241869907) (lf 69827243532351)) (node (lf 99516339626117) (lf 34638307581975) (lf 14967038159) (lf 3293463)) (node (lf 8117414157133615890572) (lf 125908377247941) (lf 15638257893) (lf 3227975))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (lf 1035923583082487942) (lf 1080978823360118928) (lf 1007715)) (node (node (lf 82209907429036952849055752) (lf 1835104) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288719377) (lf 53332555767885) (lf 1153061709118423230)) (node (lf 100615582834835) (lf 12819341499) (lf 15101304993) (lf 3326245)) (node (lf 999903581216882830) (lf 117661570228358) (lf 68726792429645) (lf 3473749))) (node (node (node (lf 13355786375) (lf 85772107743256) (lf 13355786375) (lf 13355786375)) (lf 792726454291169416) (lf 1531274456545771588) (lf 2056315)) (node (node (lf 14161191059) (lf 138552827412566) (lf 14161191059) (lf 14161191059)) (lf 797232803100295312) (lf 139103053766813) (lf 3219847)) (node (lf 18143619751945) (lf 851282596235411612) (lf 13134550210374361710628) (lf 3522863)) (node (lf 88521223381137) (lf 7315497029) (lf 1135039063399170220) (lf 3408225))) (node (node (node (lf 84122371432583) (lf 117658213859356) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 14430134471) (lf 1711436586065690716)) (node (lf 46732801155093) (lf 29140480991253) (lf 53332690001999) (lf 3211529)) (node (lf 12550643867) (lf 140200551833775) (lf 13208364209916567371814) (lf 3211583)) (node (lf 99517145063557) (lf 6375989319) (lf 140203907735759) (lf 3424615)))) (node (node (node (node (lf 2483101701) (lf 3539315) (lf 2483101701) (lf 2483101701)) (lf 10847144907794660253702) (lf 53331750395921) (lf 13577312604388730732592)) (node (node (lf 9731956871) (lf 139650057355316) (lf 9731956871) (lf 9731956871)) (lf 91277957943850287122137102) (lf 14967087323) (lf 1720444884831944766)) (node (lf 7822122132367603810436) (lf 1396149973036613654) (lf 1843297) (lf 3424537)) (node (lf 12819112079) (lf 116561924366468) (lf 15638257833) (lf 3195211))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (lf 22542605918217) (lf 5704933395) (lf 811059)) (node (node (lf 97317584773261) (lf 2064508) (lf 97317584773261) (lf 97317584773261)) (lf 7583703085) (lf 53332555702301) (lf 141304359002353)) (node (lf 100615582834823) (lf 12819325083) (lf 6913040483) (lf 3326247)) (node (lf 53328528777241) (lf 745551) (lf 13429788191944442740780) (lf 3408215))) (node (node (node (lf 13355901063) (lf 1245208) (lf 13355901063) (lf 13355901063)) (lf 1044931881915957384) (lf 1531274456545656852) (lf 8523833435)) (node (node (lf 7748434236364146507923) (lf 131956428636256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 139103053717709) (lf 3293443)) (node (lf 1261025489527685128) (lf 4228341815) (lf 130307497435301) (lf 3391797)) (node (lf 55528357437477) (lf 15906513101) (lf 62129856897103) (lf 3514795))) (node (node (node (lf 92918464454789) (lf 131951865233436) (lf 92918464454789) (lf 92918464454789)) (lf 12685025453) (lf 14430036119) (lf 208915598770268)) (node (lf 83417800140907063963435012) (lf 1387137825643986964) (lf 69825364418639) (lf 3244301)) (node (lf 1286173) (lf 4228259873) (lf 127008828350631) (lf 3440961)) (node (lf 125906229502117) (lf 14027448519) (lf 131407143362735) (lf 3309933)))) (node (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 132506252353743) (lf 141303419363505)) (node (node (lf 11745222791) (lf 123157516910646) (lf 11745222791) (lf 11745222791)) (lf 12819226791) (lf 9224371956933029675162) (lf 141304358985919)) (node (lf 30238247673863) (lf 104465887019174) (lf 1585320401457348688) (lf 3195163)) (node (lf 14966546583) (lf 47834057990151) (lf 16175145129) (lf 3342667))) (node (node (node (lf 2617319431) (lf 92368640737296) (lf 2617319431) (lf 2617319431)) (lf 26940786647049) (lf 14698586323) (lf 2056403)) (node (node (lf 7674638256168252850316) (lf 125358553464916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91882494582086001678942224) (lf 68725718491165) (lf 141304358904033)) (node (lf 12282159239) (lf 9224227824150620029082) (lf 1876069) (lf 3457321)) (node (lf 6509830169) (lf 1794255) (lf 139104396091597) (lf 3539287))) (node (node (node (lf 13745036271623) (lf 125354526933016) (lf 13745036271623) (lf 13745036271623)) (lf 163831125229612) (lf 14832803989) (lf 16980599003)) (node (node (lf 46730922074131) (lf 139653278580836) (lf 46730922074131) (lf 46730922074131)) (lf 3691405331) (lf 9298167940976811344076) (lf 3416479)) (node (lf 10268893321) (lf 8523341871) (lf 1062975421309026468) (lf 3522869)) (node (lf 29140078338053) (lf 13758931085) (lf 62129856700463) (lf 3375461))) (node (node (node (lf 9887797121270329483268) (lf 1376296) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906218149) (lf 1843415) (lf 139105067180221)) (node (lf 99516339626131) (lf 103915996881045) (lf 15101321435) (lf 3326223)) (node (lf 103914386186389) (lf 175926021586976) (lf 1044962122311188646) (lf 3547567)) (node (lf 1026915284316102788) (lf 14966972615) (lf 1144045712428351662) (lf 3309935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ae1ce84ef08cd 0x23b60378075001d 0x1c5c477c81b0fa1 0x7d41a3830891e3) (w 0xb8419048f3821e 0x43c0f7830891eb 0x23e6328869691ef 0x113a47dc43308d1)) (q (w 0x1a5a47ec66f0c62 0x20943f048ff8c62 0x11b2481c8051203 0x55c38986e90f6a) (w 0x241e07782f4920b 0x20c43da490985ae 0x243641887609217 0x2094411490f8e26))) (q (q (w 0x19bc489c7cf1223 0x16bc25a89158a42 0x1840328006922f 0x246e15480a29233) (w 0x54a48ec6450af9 0x175434a491f8246 0x248e48587129243 0x18cc189492588d2)) (q (w 0x20d43b489278d2e 0x1ee43de86e10dca 0x24ae31c84689253 0x1a0a496c101001d) (w 0x10cc228492f8cba 0x24ce085800e9263 0x20c4417493581fa 0x3a49cc821126f)))) (q (q (q (w 0x201249dc12d0262 0x24f6307866f1222 0x18e449fc0e705e9 0x250e35a892e9283) (w 0x22aa4a2c5370ad9 0x252642b8947890a 0x215c4a5c487115d 0x1c8e4128722929b)) (q (w 0x20c43d4494f8f9e 0x206c39249518f6a 0xbc6178817d0eb2 0x1e5a4a9c8250ee9) (w 0x19743434955903e 0x256641887cc92af 0x2576291895b905e 0x204637488110c75))) (q (q (w 0x1d624afc37304cd 0x202c3dd49619036 0x24343aa49638fe2 0x259e1b8832492cb) (w 0x1eaa4b4c3710641 0x25b63e7896b904a 0x1ed24b7c96910c9 0x25c6233895992b2)) (q (w 0x1dec4b9c7d70fa9 0x1d5a4bbc52312eb 0x25bc42a497992a6 0x25ee40d87ac92df) (w 0x1c960be84550e4a 0x1a124bec6310d25 0x7a4133497f8cba 0x260e1ae86969303))))) (q (q (q (q (w 0x255a4c2c8310ee5 0x207c38f49878d72 0x1c2e38581288e3f 0xc444c4c90d0ee5) (w 0x70c0d2498b8702 0x1ddc4b082fa931b 0x434436437986f2 0x70c0b2498f90ce)) (q (w 0x264e0e181a69323 0xbda4cac7610621 0x1ad445c499785ae 0x200a4cdc8b71333) (w 0x16e4345499d9062 0x1b6636c870e933f 0x1c9a387c6410d09 0x1f3429147278dca))) (q (q (w 0x1d2c3e4879c9343 0xc0a4d1c25f0772 0x269e08189a585ca 0x1d324d4c103001d) (w 0x119a3a6c25f0dba 0x88402d49ab91fe 0x26be31b854e935b 0x99a4d8c34b0d0d)) (q (w 0x42444849b38cc2 0xf02084c98f020e 0x1c4226cc4cd09b2 0x9d413347118dba) (w 0x263e41287569123 0x26d626e85bf0d15 0x1ec44dbc7d70eb9 0x114c4ddc2f71373)))) (q (q (q (w 0x22b24dfc2d7137b 0x202c3d749c18902 0x153c22989c38fca 0x271e4b68524938b) (w 0xc0a4e4c2230b01 0x86c19249cb8696 0xda61b48266939b 0xe044c2c985105d)) (q (w 0x27464bc8382939f 0x1ec24e3c9c708ad 0x1ad432649d38fae 0x275e2d1868a93ab) (w 0x1a5a4ecc8310fd5 0x191c19149db8cae 0x277e26783c093bb 0x97a4f0c63908a5))) (q (q (w 0x2674417474b8e96 0x26c24f1c695133b 0x5cc24f49e589aa 0x26144904173888e) (w 0x279e47f8468888f 0x272a4f4c4b902f9 0x4bc00749eb85c2 0x27be45489ed826e)) (q (w 0xdf24f8c3a91159 0x1d8418a49f39312 0x258441349f58dd2 0x27e628888b893ef) (w 0x26a24fdc81b104d 0x27f644789a9822a 0x76c15d89d105f5 0x174431486c693ff)))))) (q (q (q (q (q (w 0x280e4bc82f49403 0x281632889391305 0xc44503c90d1041 0x2826328835d0ce6) (w 0x3a505c35d0621 0xc42506c10501f6 0x208a507c35d13e6 0x284e1be8a1192a6)) (q (w 0x28563ab88250e75 0xaec2c582f3048a 0xaf41c14a1783b6 0x206c3bb4a199086) (w 0xf742e74a1b8e7a 0x126e24d8514943b 0x287e0d681a507fe 0x1922510ca030705))) (q (q (w 0x6e450746678cce 0x289631c82f49447 0x17941dc89550ff5 0x912514c35f144f) (w 0x1ef44d54a2b83a6 0x1da437086e5106a 0xd7427883110eca 0x1ee640d87b8945b)) (q (w 0x260c517c467106a 0x13c451686330c72 0x28c632e86aa945b 0x20d43b2c81b0ec9) (w 0x28d634b83111467 0x1d2451bc8190da1 0x9fc2e74a39800e 0x96251dc5590aba)))) (q (q (q (w 0x28f62e7827904fe 0x99a51fc6690c91 0x206c39e4a418692 0x29161a18a409487) (w 0x28dc3cc4a478606 0x179251bc3b9000e 0x194447c869306be 0x292e01082469493)) (q (w 0x1c36686cf0e15 0xc8419c86688e17 0x1aca526c2e90c92 0x208c3394a4f8c82) (w 0x244c3394a518dbe 0xc1252ac52514a7 0xe5451d4a579302 0x296e09c800e94b3))) (q (q (w 0x1e6252ec2d705e5 0xb841824a5f9032 0x298e278846694c3 0x6ba532c1c10a49) (w 0x2652533c33b066a 0xd744c549958dd2 0x5c4267849e9317 0x29ae171826694d3)) (q (w 0x156a536c35d0701 0x19843244a6f8b8a 0x29ce31b831094e3 0x99a53ac2d70621) (w 0x277a1a2c345069a 0xd41f249df89ba 0xf04133800f0b96 0x62c0b8816f019a))))) (q (q (q (q (w 0x29de4ef8345031e 0xf04007865f02e5 0x277c53b80890106 0x3c019828482e7) (w 0x62c33080cd04ce 0xf6405a8689031e 0xd140b9842d07ae 0x2d64ef82a10146)) (q (w 0x1a5a0b9c1db0a9d 0xcdc1ba418b92b6 0x1b6a53bc1ad034e 0x188c50e46db8dba) (w 0x156c12c855d04f2 0x18e418846dd83e2 0x18d42a54a79889e 0x1b7c3d587e1089e))) (q (q (w 0xd9c13d82668fc3 0xb8447a83050606 0x43c07f800e94f7 0x29fe173864894fb) (w 0x1562540c9730a3d 0x242c4104a83870a 0x1ef63eb87bc950b 0x3fc4d24a878ed2)) (q (w 0x2a260ed8244934b 0xb9c1334a8b8b16 0x2a3e08789ea951b 0x1ed437488210ce5) (w 0x12c4328843308ce 0x2a4e1ae8a749523 0x192254ac35d1469 0x3cc2284a978cbe)))) (q (q (q (w 0x244c2924a998966 0x14844ba837c9227 0x25c64b885209537 0x19ca54ec43308cd) (w 0x25e41be4a9f9426 0xf02551c2f51543 0x18ac31383f70b86 0x2a9652985208b87)) (q (w 0x2a9e31582790c49 0x1aaa554c9590a41 0x15d43264aab88e6 0x2abe15d8380955b) (w 0x99a558c3ff075d 0x28443384ab38cca 0xc5255bc383156b 0x28b444c4ab9950e))) (q (q (w 0x2af615d887e9577 0x16b43384abf8706 0x2b0e15583829583 0x22e2562c6050ce1) (w 0x1b9c38e4ac79576 0x2b2608c81568e3b 0x219a565c4190a45 0x1034292486781d2)) (q (w 0x25ec4134acd8f9e 0x19cc3188450959f 0x1b9441387b115a3 0x2b4e3ac875d0dc2) (w 0x2b5636986d1000d 0x2b5e37087ad08a1 0x19cc17a88270c72 0x1c540ac4ad995a6))))))) (q (q (q (q (q (q (w 0x11444a88a6295b7 0x18e42284add8866 0x2b7e3ab87ab05ee 0x2a42570c16f0351) (w 0x169445a4a9189e2 0xd745574ae39162 0x21fc44c88b5037e 0x2b960338156955f)) (q (w 0x192406880d5035d 0x1eb453c4ae78cd2 0x209c37486e10ec2 0x110c3334a799042) (w 0x2ba601b81fc8ccf 0x2002575c0ef15b1 0x168c3144aed8e9a 0x14943378aef881a))) (q (q (w 0x12c43e6882115e3 0x2bd61e7866e95e7 0x2bde1c08a510ee9 0x1dcc57982ab0701) (w 0x2be6111887e95e7 0x2bee258865115ed 0x1b9441187d515e1 0x12c43ba877b0dbe)) (q (w 0x6fc57d82ab06fa 0x145c346866b0d8e 0x2a341904af18ca2 0x23d257ec22715f7) (w 0xd74447889908ee 0x15d45758af106aa 0x2bc625886510af2 0x293257ccaf91131)))) (q (q (q (w 0xdc0078397077a 0xc02526c5590ab6 0x23bc39e4aff85c2 0x3bc44748ef8a4a) (w 0x2c0e19c86489603 0x89c1338afd05ce 0x1d0e3738742960b 0x3a3b5c6e70ed5)) (q (w 0xc0c47b8b0785ca 0x2c2e10f82669613 0x2bc65568af110ad 0x293623b846f1499) (w 0x99a4cbc0ef132d 0x1b9c3af4b0d82de 0x2c461c488b0961f 0x2bfa51cca3904bd))) (q (q (w 0xf741cb4b1383ee 0x157458bc02b162b 0x2c660f886dd0ab6 0x19a41328a4d0459) (w 0x111417283bd0c92 0x156c01b800f072e 0x90a526c0590ab2 0xaec033841911de)) (q (w 0x21fc0df88b51082 0x23be1508299017a 0x293433286bb04ce 0xb941ea83df0c92) (w 0x3c1cb807d088a 0xdc0e981f103ee 0x16410185590ab6 0xf8c1eb88ee949b))))) (q (q (q (q (w 0x1aec33285cf04ce 0xb9432488b90406 0x7ec007807d088a 0x19ac02c81d303ee) (w 0x2c6e35d88b891df 0x298411682610b9e 0x15741ee8397006a 0x1645268b1911de)) (q (w 0x3bc56f48ef8cd6 0x74c1c2855c949b 0x3bc3d58a4d08ae 0x2b4e56982f4949b) (w 0x2bac0778adf8c66 0x2c66258888f15d7 0x2c6258ec4b115d5 0x15dc2ba8af111de))) (q (q (w 0x2ab4258844b10ae 0x12c4575885691df 0x2c7e3a4825e9633 0x19bc590cacf08a1) (w 0x1144318866e9647 0x2c8a592c7a91042 0x19da593c6330c72 0x2ca63d686e1104e)) (q (w 0x149401e840f146d 0x1c543e7815902a6 0x10dc33788230dbe 0x2c441c38631086a) (w 0x12c4594845708a2 0x22d445885a5037e 0x2cb6317854a9657 0xee2595cb1b1655)))) (q (q (q (w 0x2bc45954b2f8f32 0x2cae4778aad10ae 0xd061a3834104cd 0x7bc5834b099612) (w 0x19da598c3090606 0xd044354b339422 0x19041998a56966b 0x87c59a8b3094af)) (q (w 0x18c43394b3580b2 0x1eac411844f166f 0x2af445a4b398dbe 0x184414a85e6957b) (w 0x1b7c3ba88050702 0xee4329866f1046 0x1b3c3fd840f082a 0x1b4436987990d9a))) (q (q (w 0x202640588088d9f 0x149430b8b3b8fa6 0x2cfe27486b2967b 0xe04290864f06aa) (w 0x208c3bb87d10cde 0x1cec39e86df0dc2 0x2cf436789190492 0x2b8c0df858b0576)) (q (w 0x1aec45888b510fe 0x22e425882030ac6 0x37c06c8579166a 0x2cac578888f01d2) (w 0x215c55688ef1632 0x1ad435d88e48d9f 0x22dc32e8aaa91df 0x5c424f4aab9172)))))) (q (q (q (q (q (w 0x2aaa24fc6630a16 0x1c524cdc99b0af2 0x2a2a555c757104a 0x223c4588af18576) (w 0x2f2595c87f116a 0xdc1ea83df00fa 0x2d06074886a966b 0x203a5a1c9010e75)) (q (w 0x1b9e3be86170dce 0x2abc3bb87651415 0x2c1416a87659132 0x80c33c827f0c92) (w 0xbdc50a8b2a968b 0x3c44781f901de 0x1d9458282e905c2 0x2d1e0e9820305aa))) (q (q (w 0xf5459a81970185 0x162c42088b10ab2 0x90c122805d00ce 0xe043bb86e10e7a) (w 0xc8413a827d06aa 0xaec0e98203160a 0x2a0c0ff419790fe 0xc0c06c803308a6)) (q (w 0xb5c36f888f0f56 0x1d9413087750c72 0x65c1168899155e 0x192433e865f0782) (w 0x80c0df8b45168e 0xcc18141978d82 0x1f6014807c9507 0x2ab423b846f032d)))) (q (q (q (w 0x215c1d486cf1336 0x65e02c85750aee 0x22d259ac27b0605 0x65e55686c1032e) (w 0x7a41728a7104cd 0x265c4b28a0a94e3 0x80c44c888f05ae 0x1640078a71168b)) (q (w 0x87c11181d30aee 0x29c40f78b4494e3 0x74c23781970446 0x65e42b86cf1336) (w 0x22d2538c0ef05ed 0x15d43268b458d82 0xc0433e8648968f 0x80c4c588989693))) (q (q (w 0xaac01382589697 0x1645208b4b1662 0xb94171800f037e 0x290602c8b4905aa) (w 0x2d2e0e280b514ed 0x2c605980b104b1 0x1d8444c8a93111d 0x219a059c7130dd2)) (q (w 0x2cc0ac486781de 0xcd40d440b390ce 0x99c33086490676 0x2cc02e8259058e) (w 0x145c0518b4b0162 0x1a3430081bf0406 0x299c32440b180b2 0x34c17540b38cc2))))) (q (q (q (q (w 0xb1c045828481a7 0x19f432f83c11082 0x6bc06986490cf2 0x2c4059837504ce) (w 0x88c10f8a410d1a 0x223a045c5750aee 0xaf444c898b05ae 0x11bc52081bf0116)) (q (w 0x15dc101847308ee 0x15d410f82230752 0x1b2c376806a8117 0x260a058c0070d92) (w 0x1d844178a0b0c66 0x148c3e686e906eb 0x1064420467d837e 0x2d1c0cb808a9483))) (q (q (w 0x193442b86cf1336 0x1ddc1c0408b8aea 0xcfe0b7833e94cf 0x92436986d11231) (w 0x22c41dc858b0f32 0xf0c53784ed09e6 0x20bc39e83c10d2e 0x192437486e10cbe)) (q (w 0x18cc16f87730eee 0x1d94557835d05aa 0x21fc15d86011132 0x1e662e3855a8ecb) (w 0x3bc5a5c9ff1161 0x99c47a888f0f32 0x80c0598765044e 0x15dc237887f037e)))) (q (q (q (w 0x266c04581970752 0x2ce2ba88570d9e 0xa8405181c50169 0x1dd44128a4c8147) (w 0x12cc4ff83831162 0x223c07780a310d6 0x2cc150822d11ea 0xea42bb80590a2e)) (q (w 0x215c15d81bf0c02 0x28e045887f0aea 0x11bc3cc8b491655 0x1b8432682670e7a) (w 0x8b43bb831906ce 0x80c1aa829f0702 0x11cc05140b380b2 0x65c2bb84770166))) (q (q (w 0x215c15d81bf0c02 0x22e045887f0aea 0x1a5a051c6c10c99 0x2d650580b38c66) (w 0x65e18b890f02ad 0x1c52045c08b168d 0x1cf6229846f92d6 0x1b2636586c9000d)) (q (w 0x22e367808b116d 0x1b2e36f87ab08a1 0x1d52367c0d10c91 0x202c39f47659216) (w 0x11aa4cdc7190e7f 0x10cc091891f1246 0x2d1e2598520949b 0x11aa5a4c1b70a41)))))))) (q (q (q (q (q (q (q (w 0x4642364b4d9572 0x2d461b886b2969f 0x23d25a9c6330ce5 0x2cfa5aac11906aa) (w 0x1f5433985210c9e 0x1dec36f86e51046 0x54a372c3830eea 0x2d5e2288b3f88de)) (q (w 0xd74505890d15e5 0x2bce28b88d10d8e 0x2d6622585170911 0xd541be408b8116) (w 0x2c26584822c96b7 0xf025aec11f02ad 0x206c38b4b5f82e2 0x54c5b0c7770e2f))) (q (q (w 0x1ba43b9838296c7 0x298a5b3c7b516cb 0x1ab2554c4f11552 0x10cc5314b698cba) (w 0x1eae4a987aa96d7 0x2bb24a9c355062d 0x1a5c14a85e506b2 0xaec1c14b6d8d26)) (q (w 0x2afe3b98abe96df 0x7640ac8aab05ed 0x1b44003891901d6 0x223c12f87490da6) (w 0x11f445646d1837e 0x22aa3a4c8ab0da7 0x2d5447f49198116 0x1ed44178a6308da)))) (q (q (q (w 0x13c44564b5589e2 0x2dce26583c096e3 0x11f45b84b7589ae 0xd641af86d096ef) (w 0x20bc53188ff0c72 0x1b46090811d0f6a 0x10c436882691609 0x1ba43da8a6308da)) (q (w 0x6fc2bb839b157e 0x11b2368c22310fe 0xaec368811916ce 0x88c1cd81bf10fe) (w 0x1b0423e88ad116a 0x215c556891916ee 0x2afe30385228da3 0x1ba45b3c77306f9))) (q (q (w 0x6fc44c835d06ea 0x1b4448c820316ee 0x28b4456437590ae 0x2662368c39b1132) (w 0x2cc21bacaad06ea 0xeba5bbc21f148a 0xb845234b7988fa 0x89c55d4a47845a)) (q (w 0x2de41d488ad148e 0x1644d482030736 0x2ab448c83751332 0x2ddc43f4abb8466) (w 0x24641ba89a91576 0xac007437580b2 0x96432382e508c6 0x2cc40f48277060a))))) (q (q (q (q (w 0x11040074abb9352 0x26a4182864903de 0x2c242728abb14d6 0x11f41d783bb077e) (w 0x88c10f8b3114ae 0x1644d485770aea 0x2aee3e6852089cb 0xdd428b84e510fd)) (q (w 0x11ac31c83149613 0x2df61ca855c96f7 0xb94359800f1402 0x26a428b83050c82) (w 0xebc1ff83f70776 0x7ec5004b7f8c9a 0x1acc2208a01801e 0xffc1fb83bb0c92))) (q (q (w 0x2dfc17e864d075e 0x145c130829f0532 0x15d42bc857706ea 0x1ed45bd4b7f80b2) (w 0xaec45a47618ec2 0x1d8437487730706 0x1aec45681bf0246 0xe6c3268b7f0cd2)) (q (w 0xdd442b85750406 0xebc1df82651612 0x11f4113889900b2 0x2dee01b800e9613) (w 0x190417286b31401 0x280632683030612 0xdd44d485790aea 0xa6414f82610a2e)))) (q (q (q (w 0xffc1fb83bb1612 0x2c2602c847d075e 0x2dfe1c18b6102ad 0x2d525c0ca1b0485) (w 0xaac45688b916ca 0x3c0fd85d10c52 0x1acc32486c70882 0x99c199832f037e)) (q (w 0xebc1dd83f707fe 0x1934181827b08fa 0x2c2411682e114c2 0x145c1cd89a909ca) (w 0x15dc2bc857500b2 0x2a7a272c37510ae 0x13944554b0986ba 0x1944584408b8116))) (q (q (w 0x2c2634686c689cb 0x2bba5aac0eb02b1 0xe0c29186710556 0x2bbe3b987cd1042) (w 0x24625b2c9f314e9 0x1641d74b8388fa 0x2e1e04380be970b 0x208c5c4cb5305e9)) (q (w 0xdf25c5c6df0eae 0x11f45c24b8d8eea 0x2e4612c887e971f 0x1740e9823f0556) (w 0x1dcc0ab82f30706 0x1d8437487130eaa 0x22b40df82d70246 0x215c2ba82030736)))))) (q (q (q (q (q (w 0x226448c8b8f0752 0x1c6c4db82f4971f 0x22da5c9c153136f 0x25642914b9586ea) (w 0xb2c05f4b9788da 0x98c34f86689733 0x190431f8b050642 0x18e423588ac8d3f)) (q (w 0x1b7c3da875705ea 0x54c38987150dd2 0x15dc1cd869f0232 0x2e0c5c283bf037e) (w 0x1d5e42b8375171e 0x118c571839514b5 0x2dc0c44b058c7e 0xccc167886b031a))) (q (q (w 0x18a43348263067a 0x12842d18b050d76 0x2de32786730ce2 0x18a433482630ba1) (w 0xe54595818d8d76 0x2c1652c8b2a859f 0x2f431c846b1089 0x15740e9802f05e6)) (q (w 0x14940548b05031a 0x3c16784630942 0xe0c02e82ab0272 0x1dd43e7875902ae) (w 0x1b843da87150e76 0x208c41386e90dbe 0xe6c08c80b71042 0x36434f863f037e)))) (q (q (q (w 0xefc20183f70eae 0x1641018b850776 0xdd42bb85790aea 0x89c11189190116) (w 0x2e0c5ca8857171e 0x145c5a886c6816f 0xb3e35d8abc831b 0x1b7e4f884f11171)) (q (w 0x1f3c1c18521059e 0xb3e42b81bf0eea 0x193c3288b1b0319 0xb3c41288230ce6) (w 0x2e3c1ff83750af2 0xba432442cf972a 0x20bc52446e18882 0x2bbc40f88310ff6))) (q (q (w 0x1b7c1dc86510f2e 0x18041f385631172 0x129405b818d0d76 0x2e5416784b9096a) (w 0xdd42bc8575171e 0x2de42b81bf07fe 0x406080816d01ad 0x2de04580b7111d)) (q (w 0x223a0c6c36b0d65 0x22c05b8223171e 0x16448c8b79155a 0x20ac3ae8b888117) (w 0xb3e4ba8524816f 0x89c35a8ac71381 0xe6c1018b77148e 0x22dc0458059126a))))) (q (q (q (q (w 0xdd62ba864d111e 0x2b7236fc0d50891 0x21e407986e98966 0x233c26f88e90312) (w 0xccc332833d118a 0x154a26fc5170cc2 0x22a3abc7d70fce 0x1d405d47598902)) (q (w 0x20be22486488ff7 0x21ac07986e91171 0x21164e081c30dd3 0x23604686e91381) (w 0xe6c45b86b51089 0x99a422c08b06ea 0xc6c32484df011a 0xb6012802d02ca))) (q (q (w 0x192418c831b143d 0xd14506818f0cf6 0xb44e086e900b2 0x145c0058449108a) (w 0x22dc1dd86b50806 0x1641d783bf0736 0xdd4113808b0eb2 0x5b44c9402d8aee)) (q (w 0x27b400789c10dd2 0xffc45b86b5005a 0x1d6402c83af0806 0x251c045839b06ea) (w 0x12142ba864d0116 0xb5c54a402d8116 0xdd65748558811b 0x30405c83d90859)))) (q (q (q (w 0x137e418873887b3 0x1d6401682030da1 0x266451888b8805b 0x1d641d783ff005a) (w 0x288a016c57900b2 0xb445b467b85ae 0x1b460798ad2805b 0x21b2066c0cd034d)) (q (w 0x3cc56c467b8cf6 0x211655082f28dd3 0x20ba467c5a50cdd 0x264c50f816d0632) (w 0x1ba4437482f8386 0xefc201869f105e 0x15dc02c8481075e 0x112c335808b0a2e))) (q (q (w 0x1922374c02d0962 0xcdc06986690dbe 0x2bca069ca1f034e 0xefc20180d30362) (w 0x120444e83af05ae 0x19ac28b80590406 0x13c4374844b05da 0x15e42bb857509d2)) (q (w 0x1b7e01686510116 0x80c240808d1139 0x2bb42f2408d8ca2 0x27b624083ae9233) (w 0x2a4404686e907fe 0x22c02c839b0dbe 0x2a92046c02d0ca2 0x21b436fc4b90372))))))) (q (q (q (q (q (q (w 0xffc201869f105e 0x121424083af077e 0x22c28b857700b2 0x19ea34fc02d0cd6) (w 0xefc20180d30386 0x121444d8481075e 0xbb428b80590406 0xffc02c89ec81a7)) (q (w 0x22c2bb869f01a6 0x23401686510cd6 0x19ee242808a81a7 0x13c433d84811175) (w 0x236045808d01a6 0x1922069c2eb147d 0x2c0a19dc33d0676 0x34c19d81ab066a))) (q (q (w 0x100c099812d0892 0x12040ae83af077e 0x22c2bb80590cf6 0x234176802d0cd6) (w 0x16423c8ab081a7 0x23645c808d01a6 0x3cc3d887d7016d 0x25543e340d39532)) (q (w 0x1fea0aec4fb0772 0xcc41a8433d8106 0x636332818c8663 0x5b41a8c079001d) (w 0x704420447982ca 0x24ec0b681a689f7 0xfdc201833d001e 0xebc435833d87fe)))) (q (q (q (w 0x6c4045805909f6 0x12c406944fb8372 0x16419e40d38866 0xebc0e480d310d6) (w 0xb404588ad00b2 0x19ee15e837e81a7 0x1f543eb877b0705 0xaf420c869f8a4a)) (q (w 0x22d401684b11082 0x1f5615c83828dd3 0x1aec27d80d30dd1 0x2a1c23540d3811a) (w 0x11e6506847889f7 0x1ba602c8403075d 0x704436833d1085 0x1b923fdc1b10372))) (q (q (w 0x210c43682bd0972 0x2862372c1c90386 0x5d4418833d0ee6 0x6ac08c812d0ec2) (w 0x2d941aa86e5035a 0x230c1d783bf0ff6 0x1641cd8203090a 0x22c2bc86e9031a)) (q (w 0xb4069808d0d76 0xdc45278968867b 0x15e4242889b0266 0x34c046833d0116) (w 0x23424288ba811b 0x16455880d30116 0x236447808b0902 0x11e2069c82b119d))))) (q (q (q (q (w 0x9ec1a9433d8386 0xd46172835088f3 0x22a372c30504b2 0xa7c50046e9928e) (w 0x3c11681f50532 0xc2418182e505c2 0x282444e41f59662 0x1eb4227843311a2)) (q (w 0x157441383851036 0x18a42d185d10cee 0x190417e86b30d8e 0x264217ec66b05aa) (w 0x2704219846b0232 0x19cc41188250f6e 0x112432480290c9e 0xc142588485001e))) (q (q (w 0x1aec57345d1926a 0x2c1cb81ff1476 0xd4c17e83050ba2 0xa6414f821f044e) (w 0xe6c101826104ca 0x100c1df84850aee 0xfdc0fa86e90962 0x1d641d783bb07fe)) (q (w 0x19ac046808b126a 0x1642ba85790a2e 0x34422442fd805a 0xcbc3248afd0ba3) (w 0x298413d82670666 0x22e22bbc57705c2 0x1d8635d89c11522 0x99c13d82770dc9)))) (q (q (q (w 0x1d8436386b3065e 0xbf42bb822d14ae 0xffc1fb81f50dd2 0x24d41d783bb077e) (w 0xe6c3ac8485011a 0x145c2bc857500b2 0x2ab4016866b0116 0x22e0998320805b)) (q (w 0x13c4046c6511305 0xbf64b282f483eb 0xfde1c08989062d 0x156a2bac3dd0ab5) (w 0x15de2e78a3b15d2 0x19dc372cacf089d 0x1d663a182448dd3 0x2ab445c86bd115d))) (q (q (w 0xdc445c4761805a 0x1fee5b183828f5b 0x1b42411c1b50705 0x18dc2a646d1897a) (w 0x1f8c418c2f7105f 0x209c3bf881b0ebe 0x278c308475f905a 0x15b4317869a913b)) (q (w 0x255631a856c8d37 0x260e07484bd1261 0x1a4a4c8c09b0181 0x12f422849e38baa) (w 0x28064ce861493db 0x1932506c81b1069 0x15fa50cc5930d8a 0x1f8a511c58f0a76)))))) (q (q (q (q (q (w 0x2a0c57f49fb93f6 0x4f40074a3f85c2 0x1ed626f87b49493 0x254647d895108a1) (w 0xc0a527c0671081 0x14143574a8381b2 0x1e0e40f8782950f 0x12f454acb210ce5)) (q (w 0x258c2354aa18ca2 0x2a822b9c573155b 0x7fc1804ab181d2 0xc8a55ec26305c6) (w 0x17f2563c05700b2 0x178c4d14ad38802 0x18d42b845e38bc2 0x2bb629d857c95cf))) (q (q (w 0x1fbc308881b100d 0x240c3084aef8ade 0x2c0e567867495e7 0xe1c2d78b0588aa) (w 0x1f8e40d87e29637 0x1a12590c9c30a95 0x28343f74b2b8b46 0x1fc640587f0941b)) (q (w 0x19c226fc4df0fd5 0x1d5c3d847eb8b4a 0x202c3f247578b4a 0xc0c19784788f63) (w 0x41c1844479860a 0x2cc632083028fcb 0x114c25080d90d0e 0x2cac2a94b63889e)))) (q (q (q (w 0xc2418181d30c82 0x2d96113831e9657 0xc22573cae708d5 0x1a125bbc0270052) (w 0x10cc4654b798b72 0xa6c44848cb9182 0x2e0e581844e9123 0xc025c2c63d0d59)) (q (w 0x19141824b898c8a 0x1b6e36d8006971f 0xda25cac22b0645 0x9941a9436986de) (w 0x2e760fd83049737 0x1ab45cfc2a3063d 0xc8a5d0c65d06de 0x2e8e17088f5053e))) (q (q (w 0x2e961bf89850d31 0x2e9e3308ba304cd 0xc125d4c5370add 0xd541924b35966a) (w 0xae44264bab8406 0x1dfc3be4bad8576 0xc9415081ac8efb 0xda447a4baf86da)) (q (w 0xb4613a82d09763 0x19ca53dcba314f5 0x2e845224bb38ca2 0x10cc5584bb585c2) (w 0x13402880b8976f 0x3400481169773 0x2ef602a831e9777 0x114a5dfca0d0d31))))) (q (q (q (q (w 0x206c3f747578eae 0x2f0607989ec8fdf 0x2aca4a8c43312a1 0x2f0e35886af0be2) (w 0x193c18983550d5d 0x297c3c24bc58c66 0x16ac52fc38d0772 0x1df41c04bc78b4a)) (q (w 0x2f2e09989689793 0x257c5e14bcd85c2 0x1aba0c6c5e9031a 0x2f3e559826706d6) (w 0x7fa5e8c9b30d0d 0x246a5e9c02f04fa 0x12ec58d491b8812 0x1b5e36b80069637))) (q (q (w 0x1a366c6cd000d 0x1b8c01140078daa 0x12637580488047 0x97a064c7050191) (w 0x1d1c12f46d58e8a 0xa5e3a7829684bf 0xee2196c76d0659 0x1e5c1dc46e38f2a)) (q (w 0x1c163cd83b88dd7 0xee23a2c79d0771 0x1f7429c43b98f3e 0x14e63ed85388e8f) (w 0x18ea3a7c8130c75 0x205c31d476d902a 0x32641280c88c77 0x1d3a196c8250659)))) (q (q (q (w 0x202c380474f904a 0x8e40580228e03 0x1c6a3b6c81b0ed9 0x1dfc394471b8fae) (w 0x1c0e3bf87028e53 0x1b5214bc77f052d 0x207437146d5903a 0x1b3640f86cc8dc7)) (q (w 0x1baa12fc81f04bd 0x206437846eb903e 0x1cae40c872a8de3 0x1e12399c8190e65) (w 0x20643c7477f9032 0x1e1e3fe87868f0b 0x1c12003c7fd000d 0x1f2437947058ffa))) (q (q (w 0x1be63e486f88de7 0x1e423c4c7c90f11 0x1f243d2478f8f92 0x1e563e487c28f23) (w 0x1d1236bc7c90dad 0x1dc437f47458f92 0x1cbe3b8872e8dff 0x1bd239bc7710e6d)) (q (w 0x2bf419246f58ee2 0x1b762ce86dc8ee3 0xbca3cbc1db1061 0x28e23cdc1db135e) (w 0x7643cec2db05b2 0x7fa3cfc2fb05ea 0x1e961828b350052 0x1e6e4c789010f35))))))))) (q (q (q (q (q (q (q (q (w 0xbca3e1cb8b0ee9 0x209c58787e3105e 0x162c2d28671105a 0x88c2bf47c983b6) (w 0x1f6e3b583128faf 0x11e418f47dd9072 0x202e14086868ffb 0xd4c18148138b9a)) (q (w 0x20563208665166a 0x268a40bc3690641 0x15342a7826f079e 0xb840f783049033) (w 0x204e40986829037 0x153240ec92911f5 0x20963ad881f8f62 0x162c3e482f30c5e))) (q (q (w 0x1a2a418c5a503b6 0xe1423149af89b6 0x1f24319883095fb 0x5145dc83228f93) (w 0xa6c15280b89063 0x2f560198300854b 0xe2a55ecabd05c6 0x1b8c0ee8bd78f02)) (q (w 0x12d4207854d0a96 0x185c31786530962 0x244440487eb0cee 0xe0c3ba87791202) (w 0x2f6615d85a50b16 0x24442a6862f0cdd 0x10d451b4bdb9202 0x20bc1894bdd886e)))) (q (q (q (w 0x564237845697bf 0x2f8e25980e917c3 0x2cf25f2c7430495 0x17325f3c5a7082a) (w 0x6fc5ec4be984fe 0x2fb60308bdc97d7 0x263c4b589e105e9 0x1a1c13c89b293c3)) (q (w 0x2b7c56c49b38d16 0x81c1068a3895b3 0x2fbe32e86ae95bf 0x7fa5f8c5d30c21) (w 0xc04181803304fe 0x2fce34586870c82 0x2af61718abd0605 0x276a5fac11b15a9))) (q (q (w 0x10541dc49db89da 0x8e418b4bf7881e 0x2fee072815897f3 0x4aa5fec20b1751) (w 0xd92386c0070e1a 0xcfa1b2c25f0ede 0xb7451c476f85c6 0x2ffe123831103ba)) (q (w 0x197c284844314d1 0x111409d80d68a13 0x35e07f816d05ca 0x564228806517d9) (w 0xf0209dc4b301d2 0x1fdc2db40998132 0x2f7422745b78e8a 0x9240ee85490412))))) (q (q (q (q (w 0x47c36d4a698496 0x5640ab80ed01be 0x46c06f815297db 0x19403086da9803) (w 0x30066008bed1807 0x148c25784f30771 0x30166008bf70a4a 0x276c603c95b0a41)) (q (w 0xee24edc4a309da 0x185c30a85a70bb6 0x30145fb87d31012 0x46c1894c059802) (w 0x8143a686db05ba 0x9240ee81d70412 0xb7c1894c098496 0x3022606c11b1817))) (q (q (w 0x113a601cc0d1806 0x13b42904c098946 0x2fba608c4a3181f 0x12844eb4c138a22) (w 0x24dc47f845093af 0x14843e787cd12d6 0x305e28383c0982b 0x306606c81d3060d)) (q (w 0x276c3bb87171809 0x306e04b81ac980b 0x92a5f3c4af17cd 0x290c38b81591832) (w 0x1c2600387089833 0x7fa607c4a7181d 0xf7c0484c1d84ea 0x308601b8398983f)))) (q (q (q (w 0x3082611c77d0705 0x82c2b84c2187ba 0x1d0c6014c258a6e 0xf843434c278ed6) (w 0x30a606d86d687c3 0x30ae29b85d50ad9 0x12cc09d840f0a49 0x152430b413b97ce)) (q (w 0x30be3198310985b 0x306a618c2090629 0x21c05c4c1b8282 0x149261ac0971867) (w 0x47c5fa4c37882a 0x249e49b892697eb 0x30e63ec87cd0ed6 0x1faa61dc4b10a49))) (q (q (w 0x12c45ed4c3d8ca2 0xfd42914c3f8b4a 0x31065fb83b90c2a 0x2922621c6550ce5) (w 0xa3434a4c45828a 0x1bac3d04c478516 0x1fd42da4c49883a 0x30bc6234c4b8dc6)) (q (w 0x154a617c28b0512 0x9bc2da4c4d803e 0xe2c36d878a989f 0x1adc5184c51803e) (w 0x31561b88bee98a7 0x315e32f83a90781 0xc5a62cc2a31489 0x91a62dc28b0512)))))) (q (q (q (q (q (w 0xe1c3f04c5d83ba 0x2cb43374c5f8b5e 0x3e2630c5af078a 0x1142b840f98e12) (w 0xa341448ba88e13 0x19407681588513 0x115c1c38bdc98c7 0xfd42b64c6588a2)) (q (w 0x31436d4c6787de 0x8fc0ee815902ae 0x1c260218708847f 0x19741b885110d5d) (w 0x31ae28888e898d3 0x3132636c5370a95 0xed420e4c4d83ba 0xf4c2a94c6f876e))) (q (q (w 0x36c2624c71879a 0x1c1456a87c101be 0x19043434c73965e 0x196434b4c75860e) (w 0xf4c2a54c7786b2 0x31ee32e88b898f3 0x1a4a63ec5a30d05 0x31fe279852307da)) (q (w 0x2042640c35906f9 0x19c2641c66d0a82 0x1845ae4c85965a 0x321e03286d696bb) (w 0x31e06f80c708a1 0x92a644c26f0ced 0x54a645c1dd00ca 0x266c1254c8d8e36)))) (q (q (q (w 0x18bc63f4c8f82b2 0x324e1aa86969923 0x1f861e283c90fc1 0x1a5264ac7a30839) (w 0x17bc5184c978cb2 0xd242e0897e9933 0x69c0c080be9937 0x25c1e0850f0846)) (q (w 0x108c05f41818282 0x3c04183c1013a 0xea420541818302 0x143c04e84230bd6) (w 0x327635b89568817 0x1d2a1e4c3c91345 0x15f264fc2ad0566 0x326a650c5ed044e))) (q (q (w 0x24dc34b4ca38d6e 0x190c2bd4ca58ee6 0x28446404ca788f6 0x286c1244ca99886) (w 0x317456a4a1b8702 0xd5c08d830f163e 0x1d0c1be8b5d02ae 0x19cc416877d0e3a)) (q (w 0x8141ad8a1a98bb 0x19462680229957 0x2b541e283cb03ba 0x25cc6068b5d0a4a) (w 0x20ac3b5871d0fc6 0x19bc41688271052 0xacc58f89a30b5e 0x16bc1dc4c4d855a))))) (q (q (q (q (w 0x2444521866f1806 0x1dcc3ba8777121a 0x13cc2768c4d0702 0x300e654835d0ca2) (w 0xdf2626c77d06f9 0x80c1234ca5994a 0x31de63b89a29953 0xdf2656c435089d)) (q (w 0x562657c7170eee 0x24dc34c4cb196c2 0x32d636b8c9e9967 0x1846328c4d0f65) (w 0x249a65bc0e900ca 0xe043b98927921a 0x153c5a182469973 0x91a5a1c5370416))) (q (q (w 0x27ec2a54cbb89be 0x16bc1e2866f197b 0x77465d8570997f 0x46c08f86db074a) (w 0x2ff265dc20b0a6e 0x24344ec83170d22 0x330610581570e26 0x2cbc1dc87851975)) (q (w 0x9ac3488bfe9977 0x30641238bfd185e 0x1dac3a189d9126e 0x14943ec87cd0fa2) (w 0x330408f811b0416 0x2ff41f885708fa3 0x306610585370b0e 0xe92617c5d30d25)))) (q (q (q (w 0x300460c85710f26 0x1f643e6871d13b2 0x15c2660c20b0a6e 0x31241d287e10fda) (w 0x1e9c63787930a6e 0x1c544b58c648fc3 0x1f8436d8c0101be 0x15ec15182668fc3)) (q (w 0x170431e86610afe 0xf92637c68b0d0e 0x2142d1861d09c6 0x15ec08780350782) (w 0x1114221800f1646 0x99c23d84310c86 0xd9c06c802d0456 0x23d45d18a7b0646))) (q (q (w 0x194425881430816 0x1aec45588b71172 0x164c326847d0d82 0x138e1708a4f0a2e) (w 0x45c0e280871061 0x99c00680090596 0x29ec1918367045e 0x11f40a188f51746)) (q (w 0x293c119814709c6 0x21c43544e385c2 0x305416584b30172 0x6640d180d904ce) (w 0x29ec45c835506ce 0x50c4b488f51746 0x138c274847d1156 0x68e527805d05c2))))))) (q (q (q (q (q (q (w 0x22e2271ca131765 0x16fc62b461d89ca 0x20c6345868718de 0x244422785450cdd) (w 0x262c3ba863912d6 0xd74120823d0702 0x301c47c45458ca2 0xd742a28c031427)) (q (w 0x170c2bd45458962 0xb2c355863d0cc6 0x1aec2c9818d0bd2 0x82c2c387e0831b) (w 0x170c1f585208b87 0x22cc2c38cc10a4a 0x12c42a288b9031a 0x19c03080650c02))) (q (q (w 0xa9c5e7418d949e 0x151664d8bef1462 0x30043f0c90f1819 0x301e59783b915aa) (w 0x149262bc5090781 0x22cc2c38cc10b86 0x32dc4358c570816 0x13b460383c3095e)) (q (w 0x184032860109e6 0x31be1ae8a4f00ce 0xf9c34585bf18ad 0x12bc4358c070696) (w 0x18403284a10966 0x1dac5fc83809937 0x14840a587d90efa 0x2fe64ed8c9b182a)))) (q (q (q (w 0x151445c835d18de 0x22ac0c688b70d82 0x63644c88b108fa 0x32041c08c0d1969) (w 0x23e441c877d0ed6 0x2fe44554c6f86ba 0x31bc45b86c108fa 0x13a428888b906ba)) (q (w 0x1940d18899031a 0x32bc0ac418d80c2 0x23d453d835501b2 0x7fa0d1c8990286) (w 0xe025fccaff147e 0x17043424c819962 0x2a9264dc267148a 0x6340d14cb18ca2))) (q (q (w 0x1aac31e857c8347 0x32de2c986bb0bd2 0xb4355863d0af5 0x1aec2c98cb70bd2) (w 0x330e3b587f2996f 0xd04662c3731785 0x12e454f4cc7868e 0x2ad655a837c953f)) (q (w 0x332627984ed0e89 0x309c5ae823f048d 0x32aa11fc71d0e86 0x13b45974c27855a) (w 0x20e434a4cab89e6 0xee43ff823f0bca 0x8fe27684f31992 0x24042a781d717fd))))) (q (q (q (q (w 0x20cc31b876b0e86 0x179634b8a351072 0x2fd456a87e102ad 0x2ffe23e88aa8fc3) (w 0x193c13484b118b9 0x2fbc3578bc3116e 0x31762c3835506b6 0x170c0ee83891685)) (q (w 0x14941f58a1b0572 0x151445b84b10a42 0x31740cb811f1982 0x32dc45985870416) (w 0x28d22a2c6010d76 0x32ac58f865905ba 0x47c1c483870fc2 0x12c460147e1832e))) (q (q (w 0x32ec32c823e9687 0x8fe27981971346 0x190445985c30fa1 0x2f84343840b01da) (w 0xf0c257818118ae 0x1b04284834b047e 0x18042798b43116e 0xaac0cb811f13b6)) (q (w 0x2f8c43581c501ae 0x210461382b30fc2 0x6061ae8a1b0572 0x6042f28633141d) (w 0x309c50d82b30fc2 0xd740cb811f0236 0xe241c38c068303 0x3b42d78c06847f)))) (q (q (q (w 0x19445f08a790cde 0x65c08f823f0962 0x12845f0440b93b6 0x329a2e1c0ed1062) (w 0x301a2f2c5eb13e2 0xd2c62b85c30786 0x22dc43586c10b87 0x276c11f840b17c6)) (q (w 0x20e2205c197023e 0x19f41f68699189a 0x22cc2f2840b09e6 0x4640c085830b0e) (w 0x151445c835d032e 0x17ac4f885808303 0x30540768c6e832f 0xd742588b430817))) (q (q (w 0x2f8c2e1886a8bcb 0x315a11fc4f3047e 0x30522e1c34b136a 0x21aa33ec4b301d2) (w 0x1b0411f867d0b86 0x8fe2c9835d13b6 0x19442f2823b15ed 0x65c11f88b70962)) (q (w 0x82c10488b30b26 0x22e41ae81810406 0x10d460441818a8a 0x8ee4ca8738832f) (w 0x22c211fccb30f99 0x68c0c68bff0302 0x243449b80b48303 0x15162e98698816b)))))) (q (q (q (q (q (w 0x170a2f2c9750a41 0x22dc435850f0d82 0x148407484b10a1f 0x2d438987cd02b2) (w 0x102a05ac4e906ba 0xd7433e850f0962 0x27e405a820909d2 0x6340d1818117fe)) (q (w 0x6060a18968816b 0x2bfa0c6c6b512fd 0x91443581d3068e 0x1c5c52189730276) (w 0x1dd43bb877b12d6 0xd9c101838104ce 0x23d45d1832306aa 0xb8415d858b0286))) (q (q (w 0x266c0ab41a39156 0x2b24191440b8492 0x286c3bb82030e2e 0x11f40d1450f8702) (w 0x2d445888b51132 0x170e35a8bee8347 0xd542e18beb116d 0x168c1a5818c8cfb)) (q (w 0x179c61f8611116e 0xc5c1058205046e 0xedc2518c650296 0x4ec4008c4110d6) (w 0x1c5c40489731802 0x1de43bd890d12d6 0xe043b987750eee 0x18403288b90cfa)))) (q (q (q (w 0x4ee15d858b17ce 0x8cc1ae8c05155d 0x22d42c582bb0616 0x1f444fc813a8fa3) (w 0x4ee45888b517fe 0x128c53485e70c21 0x2fb44008c41076e 0x1c5c521880912e6)) (q (w 0x1de43bd820b12d6 0xe0450d87750eee 0x2f9c3e888b90cfa 0x309c15d847d1156) (w 0x4ec45a88b10b16 0x27e43e88bfe8277 0x185a09dc8b10276 0x4ec0d1467d8b4a))) (q (q (w 0x12c429040b5816a 0x68e20b85248277 0xc8a3e8c4b90a41 0x190418247e19952) (w 0x11ec321857e9063 0x2d60df80b4936b 0xc4a4f8c2c5017d 0xe0a50dc773121a)) (q (w 0x29e62d68a699666 0x249a557ca110705 0xa8c116492786ba 0x299a564c57f0af6) (w 0xd7465c4a678e2e 0x2d0e10583f695ef 0x14844b6c96d08a1 0x2f565ea830297c7))))) (q (q (q (q (w 0x17ea5f3c27f0d11 0x2fbc5188beb854e 0xf861f0818c9803 0xe02601c9730a41) (w 0x1a4a223c651088e 0x1a4a4adc52112b6 0xdac3564c058ca2 0xb2c1628ab304ce)) (q (w 0x16fc26b892e980f 0x309e04d80be9813 0xdcc3564c41858a 0x2ed45fc4c578be2) (w 0x31be1b68b6498bb 0x329e08983410605 0x2bfa05ac0b51159 0x2ed462e868504fe))) (q (q (w 0x18aa62ec6b50cba 0x1264324462b980e 0x301e07489ec8933 0x148a1ccc3dd0731) (w 0x11c1d24c6798ce 0xe343c487f6874b 0x274c2274ca98b66 0xe1c47e4cb98fce)) (q (w 0x23f6488896b0b5e 0x32ee1ad82110621 0x1b5c5fa82130629 0x15b2660c74b163e) (w 0x319c665c3ed07d2 0x30401280be98cf 0x333e15a8382999b 0x21d2668c21b063d)))) (q (q (q (w 0x3b422b48758a6e 0x174c2b74cd38712 0x19cc327862f0d66 0x15ec3b0857c99ab) (w 0x1fd42d947618d1a 0x6e45a34cd78daa 0x33660838302968f 0x227266dc5fb0d59)) (q (w 0x1a0a44ec5a50ca2 0x20243074cdd8b72 0x20dc34c4cdf8f76 0x338e026822e99c3) (w 0x2c12672c8090c29 0x1152582c62f0c6a 0x152c31887e713a6 0x1a5222acb050cea))) (q (q (w 0x11a233ac7bd106e 0x32f433b4b058c62 0x25642344cbd8b4a 0x294441949598a42) (w 0x18c45524a518ca2 0x14843e7896b1782 0x15e41174ce78962 0x3a674c0590546)) (q (w 0x106430b4ceb80de 0xaf420c8b3c99db 0x33be2ea8698967b 0x149237bc72b0ded) (w 0x19da678c6151676 0x18c44ac4cf393f6 0x1e041c64cf5954a 0x244c33b4cf78d92)))))))) (q (q (q (q (q (q (q (w 0xc1459a81fe9227 0x33ee04380c299f3 0xfc42ee86591345 0x24dc23386990d2e) (w 0x7dc2ad4cfd9216 0x164c3264cff8b7a 0x15ec016857c9a03 0x33863de8ce09a07)) (q (w 0x1932682c53b0ab5 0x342635d8d078b32 0x342e082807502c9 0x34362c7853b0ab1) (w 0xa6405c4d0f8b46 0xa9c5cf4d118136 0x344e09f800e973f 0x8ac5114d158272))) (q (q (w 0xb845de88f49a2f 0x34663608d06977b 0x148268dc055045d 0x14ec681418b8316) (w 0x163c3264d1d8b1e 0x11b44b1856c9a3f 0x348e4b185709a43 0x183a692c3bb09c1)) (q (w 0x2e7c559499d933a 0x349e1b486b10d5e 0x2c4a694cb2108a5 0x43c5ce4b13868e) (w 0x34b609f83229a57 0x1532697c2bd0c29 0x61a698c5370b0a 0x25620cfc195033e)))) (q (q (q (w 0x12942758d338872 0x322664483829a6b 0x124e246849308a1 0x192269bc12308d5) (w 0xb5c17a4d398a76 0x3236646875c9a77 0x149269ec28106a5 0xb945bd4d3f836e)) (q (w 0x54a6a0c3090606 0x6fc0a94d4381ce 0x35066a084629a8b 0x351e07484b308ad) (w 0x3526278835d1251 0xdec562cac50d29 0x2d1e2788b469a97 0x1ac26a6c9b905e9))) (q (q (w 0xaa40d64d4f8be2 0x10ac2994d518d62 0x35560f883089aa7 0xbd26abc5e90d55) (w 0x9fc0fe4d5981e6 0x35762ab84629ab7 0x1ac26afc39508c5 0x144c3584d618a0a)) (q (w 0x1f6c3df4d638bde 0x1d663ac87e89acb 0x27926b3c65d18ad 0x2c3c3f449e58d86) (w 0x35ae0748a4c9ad3 0x35b6408875505e9 0x35be0e4807b02c9 0x35c63ba896b1a8d))))) (q (q (q (q (w 0xdf26b9c9e10f6d 0x20dc0464d759436 0xd7434a4d778f7a 0x35ee2dc855a9af3) (w 0x240e2a589030c1d 0xb5c6bec35d0625 0x1aac5f586ae9aff 0x36063b58a0a97d7)) (q (w 0x82c5164d838fe6 0x36161d5847a945b 0x173a6c3c1b506f9 0x14ec2ae4d898506) (w 0x36360da81529b17 0x1ac26c7cd4d08a5 0x1d8a6c8c3f907f6 0x48c6bf4d938e9e))) (q (q (w 0x365e14085ce9b2b 0x18526ccc4c71025 0x20243094d9b8576 0x74c4c782f28c27) (w 0x1a0401a83089b3b 0x15742ad8a6f072e 0x1a626cfc1f108fa 0x2240614da192ba)) (q (w 0x1adc6b34da38852 0x36960e985609acf 0x9526d3c1b906f9 0xd541bd4da98446) (w 0x16e435b86829b57 0x1641d84dad8cba 0x36c611183229b5f 0x28a5e4c3551791)))) (q (q (q (w 0x3f41824db38b26 0x140464c4db583e2 0x326613e81fc8a03 0x15726dbc1f114c1) (w 0x3bc48f4db988c2 0x36f649583149b77 0x2acc1a0836b0edd 0xb2c162876f84ce)) (q (w 0xd5c0628a389b7f 0x37061888cbb062a 0x283c504851b1469 0x17f228dc35d0ca2) (w 0xb8c1804a09853a 0xe745b54a0f83e2 0xf4c24683b89b87 0xd841b189a29b8b))) (q (q (w 0x156413d8ae89b8f 0x1a0c31e855b15d3 0x267e36085b9133e 0xc126e4c53b0fad) (w 0x1b6a6e5c2e10226 0x2ce26e6c0e301ea 0x32c0664dcf8962 0xcde19b8174819b)) (q (w 0xc4a6e8c36916d1 0x242c48681231256 0xa0419782669ba7 0x93a6eac6870d06) (w 0xbd2019c033004e 0xcdc0d34dd78f3a 0x37262c88dc8866f 0x1cac0938c3103cd)))))) (q (q (q (q (q (w 0x1cae3a58b1f0dae 0x17ea6ecc2730ced 0xbca6edc2a90812 0x3766488898f1bb2) (w 0x1a5a6eec3e9074d 0x2a923b6c76d106a 0x32bc0a94ddf8972 0xce13b8032995f)) (q (w 0x3202556caad0ae1 0x22a640c0670572 0x89c5764de186aa 0x25f64be846895db) (w 0x1e626f1c06702b1 0xd546094de583ee 0x200437a80689bcf 0x2efe5df856e9003))) (q (q (w 0x37a61ae8a330d29 0x167c6f5c6bb0c99 0x37be35e864c9bdb 0x37c632884f10d25) (w 0x28f2498c4b11261 0x37ce2ad855d07ba 0x15f46fac401075d 0x4dc03981649bef)) (q (w 0x37ee2f487609bf3 0x194440888210fd5 0x37fe58782f29bfb 0x38061f182830b99) (w 0x3432701c4af186d 0xf1c2624e0588ba 0xfa43188a629c0f 0xb9c19f4e0998fe)))) (q (q (q (w 0x382e35d8d00867f 0x37ea706c9b908a1 0x1741234dfb8b26 0x283650689e29c1f) (w 0x30aa6c4c3e31b11 0x197440a4c2b8b0a 0x23f625d88fc902b 0x2a7a1f0c65d07c1)) (q (w 0xf1c65f4a9f8372 0x32060dd8c80997f 0x367a53cc2b714f1 0xb946da4d9f8b3a) (w 0x2ff62c38bfc9b6b 0x317a1f0c6b507c1 0x16644cf4c5f8976 0x31861e38c60933f))) (q (q (w 0x384625184af0771 0x30a20b9c53702e5 0x18fc6ae4c2981ca 0x136c343868b18ea) (w 0x118a6aec1130696 0x31d4345863f1842 0x136c089834b1362 0x384e52788569843)) (q (w 0x9126ffc2d71bfd 0x161c14482950476 0x1b5a11dcbfd0416 0xc5400f8709018a) (w 0x240448682f70a9e 0xb5c39d8739131e 0x82c2c381db0a6e 0x194c21b863a8513))))) (q (q (q (q (w 0x181462786d70716 0x153440c8019079e 0x1046ff87e90a9e 0x1fd41448247048a) (w 0x30643a586d50f12 0x14dc10585870ae2 0x2ff40ed82d70476 0x196c21e863a8477)) (q (w 0xe2c5ee863a8513 0x2cbc625877f0caa 0x10d45eb4295879e 0x196c144863b0d92) (w 0x1814137823b052a 0x1fa42a7854d079e 0x9145fe8c191bfe 0x161c2b882470082))) (q (q (w 0x204211dc5370416 0x78c17b426f8e8e 0x83403082468513 0x10f635c8a30852b) (w 0x18b2302c6bf1aa5 0x26e417d42cb8596 0x206625087f588a2 0x71c0c74c198d06)) (q (w 0x133c4d84c4b97a6 0x167c0514c4f8cbe 0x2fcc22f83029aa7 0x24344858dbc9bff) (w 0x38562cf864c9b7b 0x385e17b8d690a9d 0x54c491c92311f5 0x386e2ce82509c33)))) (q (q (q (w 0x18e43398acf13d9 0x29cc2b74e1d8c66 0x17041a4868a94e7 0x131c26883c09c3f) (w 0xa046ea8bc29c43 0xf0427e8a310be2 0x38844c386830b7e 0x852280c65d0a02)) (q (w 0x4742344987807e 0x1cc11082549c43 0x38961ce8a369c47 0x389e47d8467023a) (w 0x1f1e37587c709f1 0x6b40d781c302e9 0xee4254844e82eb 0xc520d7c6db19ee))) (q (q (w 0x113a714c12505be 0x24444b584bb15ea 0x38ae14885e695eb 0x3de364870701ed) (w 0x1922383c5f50b01 0x4b4007469d8d3a 0x38be6798d309c5b 0x146a718c4191169)) (q (w 0x1ad4518451b85ae 0x49409380f69c67 0x134c2994e358246 0xb841814425884a) (w 0x333e0dd8cce9c6f 0xd7416b8a1b06f5 0x280650086989437 0x15341e785a91345))))))) (q (q (q (q (q (q (w 0x13d43494e398a9e 0x7340d34e3b8cae 0x38f63c983a6834f 0x38fe27a84f71345) (w 0x20b4720c77d06f5 0x391616c89069c87 0x109c723c4210781 0x392e35c8c549c93)) (q (w 0x1482321c64308c5 0x216a726c523078e 0x95a727c47d090a 0x2162728c0730442) (w 0x230a729c8bb0902 0x85a72ac8c50d82 0x1f0239ac6d70e6a 0x381e7038e578e0a))) (q (q (w 0x268a72cc97905e5 0x394a72dcc49056a 0x24741914e539c9e 0x397e0778aa29cbb) (w 0x14ec11185910af9 0x398e03d824e9cc3 0x16d2314c5ff0c51 0x14dc0b9854d079e)) (q (w 0x1b2437645b583b6 0x79c36b872c8d93 0x2c7c399821483cf 0x1cb627b86988ddb) (w 0x399627584a317c5 0x3a4733c1231c31 0x1141f48a369cd3 0x147c00f8387018a)))) (q (q (q (w 0x1144227846711f6 0x20dc4b587b912e6 0x13c42198833106a 0xe0c1ab8c9e9cd7) (w 0x6e43e84e6d86fa 0x39be31b856e8fa3 0x39c63b589d9062a 0x942739c1db05ed)) (q (w 0x1a0a73ac2570052 0x740f34e778c82 0xd3a0f3c2f305ea 0x15fa73cc26104ca) (w 0x3da73dc225075a 0x13ac5974e7d818a 0x86c5464e7f89de 0x3a061928321151b))) (q (q (w 0x2a361928a8d102d 0x1aca741c10b1739 0x48c1894e8586d2 0x13c1d74e8785ae) (w 0x2cbc3c283a6809f 0x3a2e1058a749d13 0x2272746c6511241 0x1c740aa4e8f8baa)) (q (w 0x3a4e2d689a29d23 0x2972406ca811019 0x2a060ed873b131e 0x346e18f8d1b0641) (w 0x36f23acc7590a99 0x48c2364e958246 0x38f636d8e3c9d2f 0x2d3e193839b169d))))) (q (q (q (q (w 0x34da74cc035072d 0x156a74dc3150c72 0x4140b2437586ea 0x3a7e09284689d3b) (w 0x3402b805302e9 0x154028817480a7 0x48c57b4ea1801a 0x11b257bc4f1037e)) (q (w 0x1ab2751c4f11a92 0x11fc1d74dab9b56 0x242c49b89aa9d4b 0x3a9e09983249357) (w 0x3aa62a6838903c9 0x3a3a4bcc97906f5 0xb6c56f4e8f8b0a 0x1b6c3c94eab85b2))) (q (q (w 0x1b2636480689d5b 0x2b9e1d1812715cd 0x19ba757c1bf0701 0x2a1a758c6530952) (w 0x277423d4eb386e2 0x38c38549dd8286 0x3ade2ec89a29d6b 0x137e54484df1751)) (q (w 0x1a624f9c9f31d0d 0xd746a4892b0fba 0x268a544c4f10246 0x3140f34eb9856e) (w 0xb5c74582f50626 0x2a4c56087eb0426 0x20e4587876b0ca2 0xd7474688331222)))) (q (q (q (w 0x24ac2b58a349d77 0x2a242788d491d46 0x113a751c12306ba 0x24443f54ebd8866) (w 0xe0a75fc6510fda 0x24ac3ee45e58bca 0x48c3eec08d1252 0x278a760c35d1253)) (q (w 0x76c1794ec3945e 0x390e72187ea9d8b 0x3b1e746898506f5 0x3a5a660c0dd1981) (w 0xb641794e9789e2 0x3b2e16e83109d93 0x3b3627985e10d25 0x92a767cc9f0705))) (q (q (w 0x402768c1d70566 0x40622082e90272 0x11060ee83890a9d 0x325a769cbf502a5) (w 0x31c3864ed586b2 0x3b5e2ed86148e1b 0x2b52643cc8702b1 0x185a76ccb1f0412)) (q (w 0xaec1bd4edb8576 0x194c246866e9dbb 0x148c2528bf69dbf 0x48436d4ee18a42) (w 0x19543384ee3823a 0x3b9e20789a29dcb 0x148a774c65113c5 0x6fc1be4eeb97ee)))))) (q (q (q (q (q (w 0x3bbe09189509ddb 0x268a5a4c4b91691 0x10456a4ef18562 0x10401f8e9a9de7) (w 0xf1c30b4e9b8246 0xd7c1ac874a8c2f 0x2bd62198af49deb 0x3bde17d81d50f3d)) (q (w 0x278c77cc62f0add 0x1e474e4efb8baa 0x3bf627589a29d3b 0x29d20d1c4b50345) (w 0x2b9a11ac37b046a 0xac1cb4ae78426 0x356431c8a989dff 0x2b52780cb0f12d6))) (q (q (w 0x4840aa4f0381ea 0x11c1244f0580c2 0x1852783c3a70082 0x392a784c3f507d6) (w 0x3ab46ee4e4b8a0a 0x1b6c1d1846a9d5b 0x12346564f0b9dc6 0x1cb677a872c995b)) (q (w 0x31e61c38c79089d 0x13dc23383f11809 0x3c3e0dd806a9e1b 0x3c4638287c10985) (w 0x1aa789cddd08cd 0x181237ac3b90dea 0x16c43384f158a0a 0x3c667718e109e2f)))) (q (q (q (w 0x1a4a78dc047048d 0x2c7a78ec6890c9e 0xf3467b4f1f8566 0x3c8e00c8cf69e43) (w 0x5541f7801914bd 0xf3447d849308d6 0x3c96219845108a6 0xee2793c1db05f5)) (q (w 0x13d427b865115ea 0x3cae0f082fa9e53 0x2da2787c0411e1d 0x22e2796c5f506e6) (w 0x2262725c8991c96 0x15a44084f2f979a 0xedc2488e3b074e 0x41c4f54491926e))) (q (q (w 0x82c5258cf68ad3 0xc0944a4b9e46 0xf347088a5f0e22 0x2eac67741298946) (w 0x8ac2bf47119df6 0x193c64983209757 0x5400e824a9927 0xfa41f8860e9e47)) (q (w 0x3cce0ea82fa9e63 0xee275ac0f51d69 0x1a6434b83f10cae 0x3cde04b805a9e6b) (w 0x148a1f8c3f11c79 0x1e1c1c64f3987d2 0x1e1e1e684c30f82 0x1f0625d84a9165d))))) (q (q (q (q (w 0x3cee45784d510d5 0x11479ec0c50e15 0x2c7c32d88109e7f 0x3d062b5860e8cb7) (w 0x3c862288f2108a5 0xdea7a1c2930129 0x1024359430f861e 0x2741e04f45835a)) (q (w 0x3c6e0208f1a9e8f 0x11ac021803d048d 0xf4c30b4f1b9e36 0xbc64c46179e22) (w 0x3c2424686169933 0xb6456f856e8c2f 0x9ba7a4c63705b6 0xc54189820b0d1e))) (q (q (w 0x31c424684c284df 0x3d2e00f8a5e98e3 0x10f2347c68f1021 0x494605443d8bea) (w 0x1a3e16f868f1817 0x7f27a6c3e70781 0x5e41be4f4f8b8e 0x3d4616e881082f3)) (q (w 0x3d427a9c3ef1d11 0x4fc1924f518caa 0x3d5e1ad874a9eab 0x3d2e2288f4b089d) (w 0x1f1a7accb9f1d09 0x82c7a94f5b9b8e 0x7b42de855a9ebb 0x37640f34f5f8b36)))) (q (q (q (w 0x2a361b88a8c9ec3 0x19043574f638266 0x3d96099837112d2 0x13e61d983b509f1) (w 0x353a7b3cc57179d 0x3dae5228f6986e6 0x6b27b6c5370a99 0x28609880a1066e)) (q (w 0xcde44680ef10a9 0x11aa446c0830071 0x18cc1794f6f8082 0x3dce03d88409ee3) (w 0x16446c54f7582ca 0x79c135837a8b23 0x1f2c27c4f7785e6 0x1f2e7b8867289f3))) (q (q (w 0x297a7b8c1bb1079 0xdcc5f74f79878a 0xdcc6a84f7b948a 0x3df62e386849aa3) (w 0x214a7acc65d1eb1 0x214e433884f01e6 0xd12433c1c70a65 0x3cc4354f7f86e6)) (q (w 0x21c27c1c88f1f03 0x20f20e5c1c30396 0x255a7c2c1c30392 0x1ae426a8957868a) (w 0x1adc7b58c9c9f0f 0x2cd47ac8a44993b 0x154a7acc2e11c6e 0x7c42c845538b4a)))))))))) (q (q (q (q (q (w 0x3dae47b800e8b23 0x123425884bb0f8d 0x3e2e04d80b89f13 0x55a4abc6b912ad) (w 0x21c5864f8d80be 0x2c361a2818f0312 0x5d62fd83bf02e9 0x7c457f4ddb9bb6)) (q (w 0xdb41b382669f1f 0x3e4e0f48afe9f23 0x3e5628585130781 0x1904111851319b5) (w 0xdc44b489671eca 0x2b2e0e08aca99b7 0x1a1a7cbc641150d 0x29f44274f99948a))) (q (q (w 0x3e760108f209f37 0x255a7cfc1e105e5 0x1ae428284d51aa2 0x3e861c48a3692af) (w 0x85a7d1c2e11b61 0x3e967148c0b051e 0x5927aac2211ea9 0x85a7d3c0730262)) (q (w 0x3b436d42178522 0x177434a429181be 0x25ac29b8c789f53 0x7c46c54fab9202) (w 0x278c32b8f109b17 0x2b4c7304fad873a 0x9cc1794e619b92 0x3ec607788569f5f)))) (q (q (q (w 0x3ece7c88ae104cd 0x1842623cc4706f5 0x3cc471e4fb58bba 0x3ee61b388909f6f) (w 0x2cba7ddc073001d 0x8527dec2150e66 0x85c34c4215851e 0x150c67b421794ea)) (q (w 0x114c17b83cd0042 0x1ff617087fc8a87 0x33427dfc13314f5 0xc0c59a83411f22) (w 0x3e4447a4cd185c2 0xd0418481e91f83 0x223c40d8d15175e 0x206e06c84e9038e))) (q (q (w 0x37de2cb8df70afd 0x298453d81ef1a29 0x13c44a5881b10a6 0x3a4438481b81b2) (w 0x206c44a885d19a2 0x206e27880d91296 0x86c18f836f1171 0x225617083030682)) (q (w 0x37527e1c59d1bdd 0xefc2fd4fc586de 0x3f1e32486b30892 0x36262b08d890071) (w 0x223a7e4cb3b0c29 0x3a44324fcb912a 0xc2c53d89ef10f6 0x1b3c7e349ef81b2))))) (q (q (q (q (w 0x1aec5cf82230a7a 0xda46938e850ffa 0x27bc40a8f591762 0x36dc5308b3503de) (w 0x364232844b05c2 0x246c0ba46cf89d2 0x88c32082e90d66 0x27341318d6f0d76)) (q (w 0x4cc7b28ea70642 0x214c1b88f631eaa 0x206c7e586cf112e 0x33420bac0d909d2) (w 0x2ef452d46cf81b2 0x7bc33584790ffb 0x11e653d82e114c2 0x19242e883bd1b31))) (q (q (w 0x1b0c32685970a7a 0x112c32788b71aa6 0xd543fe45d185c2 0x119423c85d10d2e) (w 0x1b3c53081ef1b6e 0x46447d87bd106e 0x21c223cc0d914f6 0x17465d984bd0962)) (q (w 0x1ff643c8b4711b1 0x206e43880e910b9 0x86c44bc36d063d 0x11e42e887fd148a) (w 0x242c48887cd0d9e 0x29ec08c88fb0f6e 0x5d406c82e10606 0x258c6154175911e)))) (q (q (w 0xc941538ad288f3 0x1924068800e8ba3 0xc7c11186cf8a7a 0x20545d88369177a) (w 0x298459a81ef13de 0x3641708db7112a 0x3c420bac175111e 0xd047c947fd879a)) (q (w 0x25b244ac36d1f22 0x23662198b470966 0x25ac4808ea908a5 0x27644158cd49237) (w 0x25443d489d309d2 0x4b6c4bd13da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(17,128450877253388956818538501),(22,127006949040225),(25,6973648475517619445893),(36,125730867955240634914242567),(39,117661570228361),(41,67103426665348848495566983),(62,756695457309204614),(69,104465887019161),(70,1720444885033271351),(76,981896878684758151),(80,549711271537550547573542109319),(81,16980517096),(88,1475820599486753849348),(89,1720444882952634419),(90,8412530502476195242009),(91,1927609366165757972),(99,12544200348019135275027),(100,126033542186047456325828627),(102,999887088206897294),(105,15790975944126590918748),(107,118209647976595),(123,15717068780756244143063044),(124,25389360799403214108672004),(128,117110270566547),(132,689132662241525788),(148,16617317571325542482079106699482030086),(157,12987070831177568526368),(174,4649007398023202455628),(185,107598235332395619655786537),(186,6752269487149181992981),(188,1441203012210237461),(192,140202162446514),(197,38387896215219308503482400),(198,140204713017532),(203,1531277205727518788),(207,8228238735114278961292),(209,12987070831176427241489),(211,8302034716959037333646),(215,56494725369673081613575009960063975428),(229,88520954478620),(243,762601289300864691053749485574),(250,14093884498192760496183),(266,10846969271807239315462),(267,520002970203373528736757681221962320642054),(282,96725502829749450922336293),(285,59488956659663841706005026728650768388),(287,1589840494832894014),(303,216057927548972),(311,562214267069036816479660004715971211501590),(324,11363649242107861958661),(328,1842018978516606982),(330,89464348038143194538647559),(331,130870278536229392593764366),(338,7047444454062500708488),(357,77380144848956864553394321),(359,1445708812874547232),(360,1080961229026295973),(376,227796987340456418969676578828),(382,170977615298580),(391,1441182120549867543),(406,15385134030717125541914),(408,1135011022027194523),(411,6715425574331791884309),(413,124258908332187),(414,6235706647277745651846),(415,9224227824150620070045),(416,103915996954781),(418,139100905914525),(424,6678527591935158329478),(434,4648863265240792809516),(436,140200551833772),(442,71335183677961894102401192),(444,2287634982310930284564),(460,130307430326404),(466,1468220762757849127),(476,224306412503116),(484,32946549363266367393218604),(492,594278926303732231058777817224),(496,140204712763580),(504,4095636590559383044100),(507,2287643989510319243286),(517,257506036793998641153001570312),(530,77380144799411770892746909),(542,9408979015306290380975),(544,107598235323386772274356229),(547,38388006967746290587664416),(554,7707625167042290613445145177653268),(567,2793753),(572,12655038453846748471366),(584,68628007662391953244709155911043006470),(585,1531276106215890964),(588,1126024166489415858),(589,9371954918370892693659),(591,1148538865957093533),(620,121510330744989),(623,272378244514577812723161440294),(625,572025878327312416),(626,572025878327255072),(636,1837537923642941517),(637,1400667318371532822),(640,1153061709319905505),(644,139102919516317),(647,3712121695556600205401033850167304),(653,4686035998005652791334),(668,222108194734179),(673,462835196298502862872817886938162387894278),(674,1720506457818644542),(681,107599010140684363212816420),(692,1139511323186667673),(697,272378244514514778272773226518),(698,8560320698774472663204),(699,5111761501465225093726588064071848),(712,1040457421158785193),(730,60487094653075555714904357878188310569),(731,37480722248671019093557292),(737,140204712902846),(744,76775645059154057809412246),(753,38387490413869084560539692),(754,436900847075852320),(770,77077913344508114605703313),(777,15680241429891399680048),(779,7464233777429549249599166499651612),(782,1143983031003308064),(788,5152328797761643523430703074508974),(789,77380661380312226703474833),(797,1945622115810689074),(801,1022438075987951764),(813,1022658159721837666451467911212),(819,1017933926738911410),(826,1544804499364626494),(829,1441214007326539793),(830,111225787599528250737033264),(839,8377402727519507583353374466564115),(845,7748766872050519959116362566647870),(846,9482775003198496850098),(847,436899746758918176),(868,885524789128048197636),(869,1878051627853299732),(870,216055242866692),(871,75566350255106811522760836),(872,562996686222671901),(873,1744982),(874,213858904293420),(875,222652312633348),(876,3318039),(877,224851335888900),(878,77682782100701645718757512),(879,563017030140936221),(880,1126024165952250003),(881,213861052039244),(882,1715922041267961924),(883,11843318661460032880688),(884,4612172457770383720516),(885,216060075294796),(886,17531416839961858464342022),(888,3252489),(889,3318025),(890,222852783928936186736392847364),(891,2400525),(892,3318029),(895,3350799),(896,3481873),(897,3547409),(898,220458121805900),(899,9408884439712303276198),(900,13208337187768711176199),(901,1992356458997280194564),(902,6896247072203837765527830072967172),(903,1153060608666992819),(904,7748766888976957276835357435682910),(907,3449113),(909,3514649),(910,3547417),(911,3219739),(913,3416349),(914,227806659927749071908561387532),(915,3514653),(916,3547421),(917,421966752096624259329823143097241952206852),(918,122115601665567492397457452),(919,3350821),(921,3252519),(922,30829305680793252013326340),(923,3350823),(926,1265558230038773780),(927,3481897),(929,3547433),(930,222657145061452),(931,224307217989731),(932,704596),(933,222105241501740),(934,224854020571180),(935,1878068121400131634),(939,2535581006341135234069834351542292),(940,267426484283635801780595769380),(943,115154169283443240294711316),(944,1148548762434330850),(946,2810165),(949,3547447),(950,38387896219722907459764274),(951,1148517422460141725),(952,1040435979809554582),(958,3547457),(959,3252549),(961,3219781),(962,3252551),(963,307039356430458420304583819268),(964,3318085),(967,3318087),(968,3318097),(970,3318109),(971,881506399244266231986032812052),(972,9335097462319832473764),(973,15385052987364913618985),(974,1955584580685928644612),(975,93089243672388034531328006),(978,8412530547011919970441),(981,2793793),(982,12819292286),(984,3481957),(986,2810153),(988,3449175),(990,3514711),(992,1783494178157273166),(993,1445724206037114900),(995,4649011904371877331020),(996,563012082606710825),(997,14020912673430140526628),(1000,1585335794821480477),(1002,175924612169745),(1003,8560329705973257527465),(1005,1950092727203282966),(1006,38388006882169101574660118),(1008,732915818180908979387086700552),(1009,3449189),(1010,846776246755106969),(1013,1711436586065731685),(1015,3449191),(1016,3481959),(1018,3394583760614417793044),(1021,216190375977730068),(1022,37480242601799905253564444),(1024,13540018245290564829188),(1028,3481969),(1029,9445872513899875238061),(1030,1661881595122647120),(1032,1860053722890649650),(1033,77380587633869427754893516),(1034,1148555905836744852),(1035,1148518522240204950),(1036,8153843731631482109972),(1037,8264843990133075779605),(1038,38386863152510234679238678),(1039,15680218908594258329636),(1041,175925081907225),(1042,11400574283493642354724),(1047,13134568226422339821604),(1048,138000857333908),(1058,279252317310844960),(1065,810733705034899477),(1075,9445746397716005126301),(1082,1035913682980986908),(1094,59243416400319521383055493),(1096,105015844151461),(1098,860288146289795229),(1099,100617260753062),(1102,314474553079809160784839688240),(1125,1035945576267300947),(1127,14020088513050473963612),(1132,4685909891720541347860),(1141,12618036870511105556559),(1142,84122438606985),(1143,141304357945456),(1144,2892057),(1145,99517413433477),(1146,104465887043734),(1147,846776247090651269),(1148,1720444885033271358),(1149,1540282755446382614),(1150,1878069770868924493),(1151,1720444882952806462),(1152,3416421),(1153,279807698323500494243930701892),(1154,28412966809682178847457288),(1155,1387155418031472665),(1156,1387155418165714969),(1157,3383639),(1158,3383607),(1159,2547993),(1160,3416445),(1161,4612172460519632535584),(1162,37783433354953239219109920),(1163,37783433323428041827393568),(1164,33854018585804027250196524),(1165,4650102841644886144924176293857339741913284628),(1166,1071984270166614182),(1167,10330568524683647590420),(1168,14093884496544566927422),(1169,1265563178176782358),(1170,1265563178176757782),(1171,1860056471401062422),(1172,38388006882169101574660121),(1173,1540282755446104086),(1174,959353042293014660),(1175,1153061709319864540),(1176,12544348973408069525524),(1177,815235655194001542),(1178,99516071190662),(1179,3383679),(1180,3137917),(1181,10268893316),(1182,309521886228302930912586989648),(1183,1387137825643929625),(1184,1387154318519672857),(1185,140204713017564),(1186,13208364209916567396422),(1187,1253460),(1188,688152),(1189,1253472),(1190,786456),(1191,2892061),(1192,3468402264857574031380),(1193,1396220891536605206),(1194,13208364209916567248966),(1195,9408979012003392888982),(1196,29319919527919614859411478),(1197,38387896273767753061204000),(1198,1724931989905735712),(1199,140200551858348),(1200,3449141),(1201,2941271),(1202,2548021),(1203,140200014823574),(1204,140200014921878),(1205,3416405),(1206,2843603648182811423558071897991153473372209172),(1207,6567725519855788933144),(1208,29319919527919614859722784),(1209,3514721),(1210,2892097),(1211,1445708813008764960),(1212,20737146928),(1213,3449173),(1214,115465033918161135642271766),(1215,1153061709319864508),(1216,837769048171552933),(1217,12544348967910376710169),(1218,3137857),(1219,10846928735012546469897),(1220,2629943),(1221,4685720720192743718944),(1222,7010469897823791005838),(1223,3416373),(1224,7674638264415596716168),(1225,8191061518541202309262),(1226,1860020734655873062),(1227,11363577185613537116185),(1228,17249050750),(1229,2433305),(1230,14130714927699797540944),(1231,9335137994716076212392),(1232,1855536379099480096),(1233,3320765255823988736044),(1234,103366241001619),(1235,117110606307475),(1236,117110136283270),(1237,15237582613719651237950),(1238,59848580340445931772117127),(1239,9445872506201682968733),(1240,9445872513898734067869),(1241,9445872497403912134830),(1242,70126220933327874010955926),(1243,154484940881940),(1244,2793781),(1245,1535756613347213332),(1246,25692699239112873404039188),(1247,25692699239113973116993556),(1248,1253462),(1249,2924885),(1250,257522057164249056065618214932),(1251,29319845709414273399390228),(1252,8781695141206178586793),(1253,1139510223473713300),(1254,855784546259771542),(1255,210560637861920),(1256,20737032224),(1257,3514709),(1258,17114833128),(1259,1153060605445120093),(1260,3383655),(1261,4685909893919564873760),(1262,999917328065290406),(1263,139103053660317),(1264,1878047778421514260),(1265,14093884496544566927454),(1266,1139548159779184797),(1267,115465033918152339079282710),(1268,85838345315523856779345932),(1269,1139511323186667668),(1270,12544348966810663755796),(1272,72845455265533976401526924),(1273,3210012722242485747737),(1274,1860016886029533206),(1275,3121461),(1276,14967038078),(1277,3121509),(1278,117107988676660),(1279,4169419053360532946964),(1280,314470926191642825358326612016),(1281,176475173437460),(1282,1715941285405900855),(1283,3121463),(1284,1144046262788145329),(1285,1396185707164614694),(1286,13245334269153927553118),(1287,1031427681311695017),(1288,3121473),(1289,38388006895683750760792096),(1290,2531625),(1291,4169419053361137000486),(1292,16175128801),(1293,571987392802979862),(1294,1135039063399112876),(1295,628941247698974383220416757902),(1296,238718271262818324),(1297,127008962560166),(1298,169330361147412),(1299,33854018585810625662386222),(1300,314470623997072400450039939135),(1301,10921215642752396894246),(1302,38387195238940657773371433),(1303,1724930340168548422),(1304,1153061709319880926),(1305,3137847),(1306,38387896201690914952200230),(1307,3320765255821304053764),(1308,2140029502323630850052),(1309,76171182117838041390874820),(1310,76171182140357687318487176),(1311,103366375415941),(1312,79172421296209),(1313,3449129),(1314,139100905971886),(1315,76471236595698683505442950),(1316,968374535333134468),(1317,49183545469686541113659531920555524102),(1318,26297272838392927807021076),(1319,79167588868105),(1320,210565000568924),(1321,194072191909980),(1322,4612235510914415722528),(1323,9261116804849248575636),(1324,623994323909329235074650570885),(1325,100615448477828),(1326,169328482099236),(1327,3689754181594427990020),(1328,100617461989524),(1329,12618144956902162448454),(1330,1585320401323032593),(1331,154485544845344),(1332,563009333223620640),(1333,99517816225964),(1334,1441221703438303264),(1335,9335097462319832735908),(1336,11363577184513824161817),(1337,886458763938104537795170590758),(1338,1396149973036736550),(1339,76774980719648480066453646),(1340,563012082002665504),(1341,100617461874836),(1342,99516339626118),(1343,1126024165750956215),(1344,1337624618357661737),(1345,103366241173525),(1346,3121495),(1347,1153061709118447806),(1348,4685968444013389733913),(1349,89464680070535919931039782),(1350,1148518521837527190),(1351,1139511323186667653),(1352,4686035998007800537158),(1353,1396185707164639270),(1354,4612235508165166907412),(1355,1139534965237235890),(1356,12544222866021097578525),(1357,436900847075967008),(1358,1540282755446382662),(1359,563017030140674077),(1360,4686035991410394767380),(1361,279252317310812180),(1362,4612235510914550038560),(1363,9445818464106941382829),(1364,38386973855493775927328800),(1365,2531609),(1366,257522661627167870579594543126),(1367,25568870432),(1368,4686035991410394767385),(1369,140204578291884),(1370,563017030878871584),(1371,563017030878756896),(1372,1544764912113598486),(1373,1855536379099578400),(1374,1026924081684324520),(1375,106389641590200916993515552),(1376,1711436586065731629),(1377,21476286496),(1378,945901042652929931547968520241),(1379,109413689344135),(1380,70126220951332925597876358),(1381,1585329197751713809),(1382,1873612350461542432),(1383,3121493),(1384,14021056788618216644628),(1385,1144046262788087982),(1386,218254266122244),(1387,1896066026362781716),(1388,563000536660877332),(1389,1873515038850056200),(1390,38386973855493776128655380),(1391,31131979875570177766735876),(1392,8191210155471317213334),(1393,131956697178221),(1394,10330361346455935041553),(1395,108211478896886720403791879),(1396,584377824689863841435209760933),(1397,563000536660877337),(1398,8781695141208258961583),(1399,279807698323500495343442067494),(1400,10920981453922841731110),(1401,13171484235866900856880),(1402,15385147574503235821645),(1403,4685909891718528237593),(1404,127004800630824),(1405,855784546192687254),(1406,990909030103941189),(1407,103366375415972),(1408,98961750958101),(1409,1535796200598241372),(1410,1540298698834763798),(1411,99517815898244),(1412,1157563658807279743),(1413,1040433780048076967),(1414,76472675441732034132869265),(1415,3547445),(1416,125350030385157),(1417,1031424932129906845),(1418,130306356584580),(1419,130306356584585),(1420,684615869347307573),(1421,37783433323421443952320532),(1422,563003285439946777),(1423,217707194990636),(1424,12581165904211053658180),(1425,37783433354950489835978772),(1426,15200680126069894455316),(1427,4612172457770383466516),(1428,187475122028636),(1429,7221171720671603667255883295662148),(1430,13134635782615975370820),(1431,217709342736460),(1432,138001327235220),(1433,176480005750876),(1434,99517749108884),(1435,208915598639187),(1436,1878069770264944708),(1437,3023201),(1438,34156139369260889183354897),(1439,1535745066797285396),(1440,85767611424789),(1441,31132127499066211769253910),(1442,17249050736),(1443,12987079838376353505309),(1444,12987070831177568067609),(1445,8412224233509258264596),(1446,26297162157928486757777430),(1447,846811137941312940441556729943),(1448,1148555359906676919),(1449,208915598639155),(1450,10330415389651463372805),(1451,27808430166941764950343700),(1452,117657945514069),(1453,21476401184),(1454,10330424401798990340103),(1455,113263389155483),(1456,2629913),(1457,841876607301413200737071677508),(1458,1040435979809603759),(1459,27649359904),(1460,1153061709319880894),(1461,12618144956902162473030),(1462,945824577910313307724025806892),(1463,175929444081696),(1464,117656267792479),(1465,1139532216055480524),(1466,139103053717710),(1467,103366240837765),(1468,9445872513900143747260),(1469,108312969494662),(1470,8560320698775009263749),(1471,216190375977730056),(1472,11843025890646184722440),(1473,37783433354950489835978820),(1474,1153061708313157822),(1475,62870636653085369849487502),(1476,124807187701924),(1477,1878069770264682516),(1478,27917795360),(1479,124806717800596),(1480,1044931881580167208),(1481,1955580069388444942356),(1482,1040432131183132807),(1483,29319919505397767626555414),(1484,72845455256526777146785932),(1485,1135011021691650204),(1486,1031423832416747653),(1487,131403921899695),(1488,9445881522744773197999),(1489,100617462079638),(1490,4685968442362444513312),(1491,9335183005420965167254),(1492,13208364209916567396390),(1493,8560329705973257527431),(1494,131951059410985),(1495,999899734335553686),(1497,208915733127260),(1498,9445881522745175892149),(1499,4686035992510107721753),(1500,6494006103054195196039),(1501,954848893111279751),(1502,104465887043719),(1503,314470019275912684102266372134),(1504,12544348966810663952413),(1505,9445881516150320775340),(1506,93701196901639459355156502),(1507,37783101318059662709923844),(1508,238057085599776),(1509,140200014921881),(1510,140200014946457),(1511,1153061707238981804),(1512,9445872497403912110252),(1513,125355601207437),(1514,103366241173637),(1515,1747442840008957956),(1516,4612194980717127868448),(1517,126035128867289459990429732),(1518,3136320334185749331972),(1519,7221305374369186113955629134807062),(1520,27808430103891370167140360),(1521,29319919527918515347783700),(1522,15975348768584749056008),(1523,9335178522162772680869),(1524,1080994217999302821),(1525,77380661420845722727334094),(1526,123622995615113317506555912),(1527,1153061709319749822),(1528,13577880060690827116592),(1529,77380587534779238151790760),(1530,1787959290313760772),(1531,1837530776884428881),(1532,8412562074958963245224),(1533,10330320812410021150725),(1534,13208364209366676987945),(1535,1761364),(1536,77380661434356521609445582),(1537,1932097572764876832),(1538,1720444885033402462),(1539,12544348966810663755801),(1540,9445881522748665798861),(1541,1396163717401862163),(1542,1396149973036507155),(1543,12987079838376621506589),(1544,12987079838376621940768),(1545,1153061709319692478),(1546,314466089898014508338383159316),(1547,1148540514956067020),(1548,5192923331761277002917761473871892),(1549,8191322747111268819079),(1550,1026918033095172228),(1551,887303695062114436),(1552,9445872501803636400285),(1553,29058531360),(1554,108202698242202934377373737),(1555,7674638264415596716172),(1556,1823973793681547270),(1557,13208440776058035019846),(1558,911158024905821670478988050469),(1559,1720506457818873950),(1560,11437229051169969717255),(1561,53199119357155448965939336),(1562,53199119357155448965890183),(1563,12987016787981905797152),(1564,13023973324872827199510),(1565,12987070831176964505632),(1566,1711437685778686053),(1567,1032479775865302696979031826468),(1568,8892267488468502978700),(1569,208915598639163),(1570,118209782145156),(1571,14094753694022032146479),(1572,4132476041012858945552),(1573,564568668108900889777277214868),(1574,29058646048),(1575,1153060607526084765),(1576,3099395315889445421062),(1577,1148557009375576286),(1578,1153061709319749815),(1579,1153061709118578863),(1580,1139542110049312935),(1581,1396146124343336982),(1582,9408979013654204031144),(1583,15385147564608570695757),(1584,114861087508177387602452557),(1585,10330559509787811454981),(1586,841829755485587614731245502468),(1587,886471457437845056170932953120),(1588,1153061709319692471),(1589,1135029716073300092),(1590,13134568226422474448964),(1591,127005875388591),(1592,59157704398011392666285937046048768028),(1593,2515249074903823188992562502352900),(1594,77380587498732848476881044),(1595,945824576877196547209141010476),(1596,881516070503235683983752314957),(1597,16980598910),(1598,1153060609606778989),(1599,115465402853049207104331808),(1600,279245718563225617),(1601,1022576255403432186992226877477),(1602,114861087508179586827198532),(1603,1002816058141308189688016814086),(1604,14020966716625668907040),(1605,89464348029139843910148101),(1606,1391629878721429524),(1607,257506036793989633953746812936),(1608,115465402853036562720612384),(1609,115461676862978686790393950),(1610,14610325754071686414352),(1611,1720444884026376251),(1612,98967322140813),(1613,77380587633869974691815598),(1614,9408979020803647176885),(1615,222105241526313),(1616,8892375605650314944687),(1617,1148557009375109293),(1618,572024229194088480),(1619,959366238379032733),(1620,33853944789819434383802372),(1621,1783495277937418316),(1622,1531276106215891012),(1623,279240770760917012),(1624,4686035998008270356512),(1625,1860056472475123774),(1626,2140043011473245519876),(1627,1148550411634589793),(1628,1607835650211070020),(1629,1396172513025081391),(1630,37783101295547713229389892),(1631,37783433336941040001228877),(1632,421967249968925371922678417641454482661380),(1633,2941239),(1634,9445881516150320652460),(1635,77380661380303427724550301),(1636,1824027674583752780),(1637,13208337187768711651407),(1638,7674638256168252850309),(1639,175924880547857),(1640,824258248953798804),(1641,12544240884268098854917),(1643,33853944789819433645621292),(1644,846776247694631065),(1645,633902377990376543139486965910),(1646,9445872513900143747292),(1647,12654975401803033411664),(1648,1544804498559189054),(1649,1035923583082487945),(1650,15680241429891131244592),(1651,37782510954692559136620573),(1652,131404995559591),(1653,689131017068421252),(1654,111225344855152483302244369),(1655,14093884491596093440062),(1656,279807698175895011507852148768),(1657,196271215050844),(1658,37782510954696409709019158),(1659,3689691126247949647876),(1660,8412530547011919970436),(1661,62870636653085369849487496),(1662,68623971428218807656865558221071826988),(1663,8892375604550803300525),(1664,17181843687),(1665,1071984270166999137),(1666,1062977070912282788),(1667,17181843685),(1668,17114734821),(1669,5903665252851260727429),(1670,129757876101316),(1671,127008962543725),(1672,6457112614906776092808),(1673,100615448576132),(1674,12282159236),(1675,1040457421293019271),(1676,16980517093),(1677,8486358058452854882472),(1678,130857387728993),(1679,17181761765),(1680,272378244514564324466885181462),(1681,12654934865557425012774),(1682,8265136760400524206236),(1684,267426484283635822124312592404),(1685,1031423832416821381),(1686,100617260679303),(1687,13577312605488242360337),(1688,13134590746619634556964),(1689,29319919527921814218211350),(1690,4612122917624860639254),(1691,12617964804669589348377),(1692,1126026915805282482),(1693,169328482099220),(1694,1135037410910355612),(1695,12986944727638283100185),(1696,66498779337639292866560134),(1697,10330415389651731947542),(1698,1261061223655587860),(1699,12544222866020157857817),(1700,12655038445049581330454),(1701,945901049773382152848982024254),(1702,187470289715220),(1703,9445881516150320775343),(1704,9445881505701805949078),(1705,16980517033),(1706,1031427680908943508),(1707,9445881521099398504670),(1708,1387155418031472669),(1709,1067452079008948356),(1710,9445872502353392214173),(1711,8449599694789078581381),(1712,1153061708313141438),(1713,1153061708514320574),(1714,1544768760739938326),(1715,140204713058479),(1716,2924853),(1717,26297272838392927807053849),(1718,4501446951832146821140),(1719,761192459732680849),(1720,11843246591219194896409),(1721,1544781405996097556),(1722,279253416822439958),(1723,1544804499565822007),(1724,1720444884832075831),(1725,9335137996365948010660),(1726,1396185707164614678),(1727,1396185707164639254),(1728,1950128461331185702),(1729,1616862088905768998),(1730,8191322758109539254407),(1731,175926021431321),(1732,5111761501465224958596606862622853),(1733,8560329707622390735017),(1734,1261023840260243476),(1735,3136315825087020679188),(1736,1153061706366836926),(1737,1400686560898859058),(1738,11437553330685045284889),(1739,1135039063399170237),(1741,13577312605488242360361),(1742,229259247788082),(1743,77682818994189795419660457),(1744,38387453493361538668937248),(1745,72845344589573134576918664),(1746,1062977070777794597),(1747,175928370511901),(1748,8560329682331811217544),(1749,11807069268883231588400),(1750,1148557009375502556),(1751,126457663250599),(1752,1040432131183288470),(1753,16980517095),(1754,1031423831812808851),(1755,1031424932129874068),(1756,8560320698775009263765),(1757,84628017489329076144701465),(1758,15237433991081509568534),(1759,9408924944619749482641),(1760,6287802009404685512048074960191492),(1761,103367843513969610435764303),(1762,1837528577726980174),(1763,38386715538020300621275180),(1764,1040457421293019305),(1765,959367338091905181),(1766,1842018980395655174),(1767,1878069770600489028),(1768,9445881522748464226476),(1769,15237433991081979469849),(1770,9445872513898734149806),(1771,93089243672388033121927172),(1772,15385147558008279416877),(1773,39881687938962269401209586782362058898),(1774,1468229559052197894),(1775,4612235510914549547037),(1776,100617260572735),(1777,10330361346455935025169),(1778,9335097462319832539309),(1779,1153061709319692351),(1780,1400689311288770615),(1781,17114734824),(1782,17114734761),(1783,17114661089),(1784,14093884498193632993367),(1785,623994323909329235071697453192),(1786,131406002446470),(1787,8523413693228685508742),(1788,6752269527285920596103),(1789,140203907670242),(1790,38388006967745193492234290),(1791,633901773084879993742078394536),(1792,131957302001805),(1793,12987016787981436035104),(1794,1062976521022185685),(1795,307037240588872628475169177628),(1796,7748752081750438496603893685411872),(1797,17114734823),(1798,1391662868097286164),(1799,10921089541962360733732),(1800,1837521980522930254),(1801,83572547723273),(1802,17181843625),(1803,257522057164172478927826354196),(1804,28412966877236173258014740),(1805,1031421083033845924),(1806,4612100396325772959764),(1807,9445872508950931742893),(1808,12617996332616565071891),(1809,8560113501852780404871),(1810,255042852133805447216663412740),(1811,465523393665058907057361380230751223595012),(1812,1396163716931960851),(1813,13503584176538181550119),(1814,84122774061188),(1815,37783101313563211451826212),(1816,131947905556497),(1817,140204713033950),(1818,26296165952668867930267652),(1819,103366375415956),(1820,59152937982236026147248892085931458596),(1821,1720444884026613847),(1822,3763487110841554223108),(1823,38386900045993434027507756),(1824,29058646064),(1825,4612235519711112577072),(1826,1387155418434150425),(1827,1013429776953213073),(1828,123709689569425),(1829,139103321440310),(1830,1585320401457225760),(1831,14294892568),(1832,8560113505701406646407),(1833,5772050456),(1834,1157541660789178452),(1835,191870819483724),(1836,176475173437476),(1837,277325772619590373231051546670),(1838,8781695141205171814550),(1839,3136225744847934586905),(1840,76775645023141753464930473),(1841,6494015113553259995281),(1842,29319808824936074953621524),(1843,28412966877248818111520788),(1844,28412966877248818111553561),(1845,948300457214053257685785829461),(1846,1819630175009447968),(1847,13208364209916566986790),(1848,1072180899670766655730818007062),(1849,11363649242107862130708),(1850,1044931881915957381),(1851,1153060608667254963),(1852,103915929854108),(1853,8560329705974398263431),(1854,15717068780757343856017412),(1855,1783478785128718412),(1856,855784546058444950),(1857,1031423832416788613),(1858,9408965508355497320620),(1859,11437373172956055117849),(1860,3763541157889266212870),(1861,11437445230550093045801),(1862,14093884498193834369086),(1863,38388006967746293205024816),(1864,1950072384023330824),(1865,309519165997544756920166334510),(1866,15237433991081509568537),(1867,103367843486942513972305945),(1868,116561924366485),(1869,103374594950219900188172295),(1870,6235720159176139391109),(1871,12617996332616565317651),(1872,67103426624814251550908551),(1873,38387896242242555199545369),(1874,123708884181126),(1877,31131795439656287464644612),(1878,3763500621640436334596),(1879,1441205211233648665),(1880,1711436585126027349),(1881,1153061709118447799),(1882,25691666153874806527926278),(1883,279808000370424894123485380652),(1884,34155475169369098174210094),(1885,4686036006804967055413),(1886,1531274456680013892),(1887,1616862093603905637),(1888,4686035996358532849689),(1889,314473646385412919117069566022),(1890,1387164214124494889),(1891,4686036006804967112752),(1892,169328750534692),(1893,1396149973305188390),(1894,14093884496543895789647),(1895,1819630175210774560),(1896,10920940921525658525704),(1897,119996218021148796307800068),(1898,210015244632123),(1899,111225861386504544165945392),(1900,143617668984422448746939432964),(1901,13577312604388730732585),(1902,175929444253737),(1903,1711436585126060123),(1904,123323420671532149682978848),(1905,1842020078028251140),(1906,208915598770235),(1907,279803768650400363507559546924),(1908,14093884498193834369118),(1909,123323420617480157860151328),(1910,175928370511897),(1911,28413151353713248679698452),(1912,34155475169369098174210092),(1913,1787968085936906244),(1914,222109872152620),(1915,11363433065476853497862),(1916,13208422760010325221414),(1917,945894393560867997995703713830),(1918,240189082819664412155060797484),(1919,116561924366473),(1920,15976758422209103831069),(1921,14647097629632178044934),(1922,10330568516986596392967),(1923,807226369962101599172454383657),(1924,13577312602189103489072),(1925,1012738319093439253095324467204),(1926,115465033918169381509677135),(1927,79791723712386121001410564),(1928,37480242601799905253621788),(1929,846849518089057877544720277510),(1930,9408924968811890999441),(1931,1711436586065633325),(1932,240188478356786131135161884676),(1933,846840451219166216171825692679),(1934,945862663279975253389777682526),(1935,1783457341564633129),(1936,841829452995864751357164568580),(1937,10920940892388331790341),(1938,6937425968304082457275573987360788),(1939,1387164214124421140),(1940,126045569810015116986081365),(1941,1387164214124453908),(1942,1153061709319823535),(1943,140199880499254),(1944,13577312604388730724423),(1945,1387137825308483604),(1946,123324527485173324740878398),(1947,7305658333200229924999),(1948,12986944728737727963168),(1949,139103052759068),(1950,1992356458997481521156),(1951,2619680866042317545476),(1952,911158025053409146512668680231),(1953,1216014784571498502),(1954,77078245372382394145046678),(1955,119860458823823),(1956,7261375016351812373411957227986948),(1957,841829453254155232924540715084),(1958,14631403599),(1959,76473302878739515617616004),(1960,15237573608719084118071),(1961,3763563682484472832006),(1963,1819488887966720044),(1965,237713202851774116047855476780),(1966,235235811099388466403981189126),(1967,1085493419445690537),(1968,69292256571961900950876581057941094406),(1971,9445881521099398430892),(1972,1153061708514443439),(1973,6936791016166615302278),(1974,13134568226422474448932),(1975,12617964804666367746055),(1976,702640708921819161),(1977,92919001325584),(1978,6235720156976914792464),(1979,6491133674458167455261598349934598),(1980,3689754183243829649412),(1981,9445881522747390533813),(1982,9445872513899338105005),(1983,1148557006019731613),(1984,85767611654165),(1985,98966516178965),(1986,88520953921552),(1987,1148557008301310109),(1988,4649142508761272459342),(1989,6494042131851214160008),(1990,10330320810210796642311),(1991,1031427681043259561),(1992,12819292332),(1994,17114587340),(1995,1153061707440439475),(1996,9445872513898734067886),(1997,6678405983748827086872),(1998,6896266878942124263804720187064326),(1999,1387164214124494893),(2000,250091091902885959773685170182),(2001,1040432131384615062),(2002,767611684168205080125381959686),(2003,761196308224704647),(2004,14093884496544566591535),(2005,126034354081518715711144013),(2006,4259615216967070958768836034009184045644701724),(2007,1387168612171005997),(2008,83568588398613),(2009,67102135280663800793243798),(2010,111225861386506744799559727),(2011,7464206541237527723723230841716740),(2012,105015642824869),(2013,761192459464155268),(2014,222852783928999253625931096070),(2015,100617461899412),(2016,100617462055062),(2017,140203102314665),(2018,77380661434362018496241847),(2020,13023910283276955811888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753221,get4 s2753221 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753221 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x334407f810f1a25 0x27bc44a88f493df 0xb8459a8f90912b 0x88c52b86ce93df) (w 0x2ef418f86cf8436 0x298418181ef13de 0x24ca4f7c2e11b6e 0x3e4252bc0cb026e)) (q (w 0x21aa019c31d0066 0x22dc5d8c4331542 0xc7c10d8a4519a3 0x295c08b8a3f0066) (w 0x5d422589ef0196 0x3a4f7c89505c2 0x1b1470a4a5781fa 0x33c5d3864899ab))) (q (q (w 0x3e3c08b81e90a7a 0x33445228a3f15fe 0xc8c1108a7b126a 0x112c4f78fa31746) (w 0x24d644a82e102ea 0xc7c4f7c3691171 0x36dc36782e1166a 0x29840f782e10606)) (q (w 0x1b3c4f78bbc8d9f 0x24ca367c2e1166a 0xcc08b49338196 0x3a019c0cb1266) (w 0xc7c0198933947e 0x21aa019c0cb05c2 0x22dc21988b312da 0x80c08c8a451172)))) (q (q (q (w 0xcc18e82230436 0x225449a81750d9e 0x1b3c06589330896 0x4dc08b4033926a) (w 0x1b3c01980cb0012 0xce49a88950896 0x24d401987ad11e9 0x20dc77d4033911e)) (q (w 0x5d63dd87bd0fe2 0x37e2367c6c30911 0x13c12b47ad8386 0x100413382c9112b) (w 0x24743eb82a715a6 0xb9c32283250b2e 0x9a44d149338646 0x25b62cb864c926b))) (q (q (w 0x23ea4f7c1ed0f31 0x15f25d3c4f11aee 0x11bc48f4cd18bda 0x34da237c43308a6) (w 0xfbc1f583f519be 0xb0c12c4cdf8f8e 0x348e6918d369a4f 0x268a59fcb3f13d9)) (q (w 0xe1c7884d778422 0x36de0da8b569b33 0x3cd26fcc50b0781 0x1b6c4b5890118f2) (w 0x1a5c07887cf0c5e 0x276c2788e6b1552 0x10cc1ae88d9168e 0x23ea753c1b90966))))) (q (q (q (q (w 0x3c92754c4f11a92 0x1da44b5871b0f7a 0x1c461a4f118ec6 0x1f961a587e4986b) (w 0x99a7aac29b0359 0x29145078b890f32 0x283e12a82590532 0x233a7accf7b0611)) (q (w 0xcc44c4b2d965a 0x349e2cf8d269ec7 0x12c42788a050ce5 0x3d8c2438651115e) (w 0x165c2fa87609ecb 0x174c1b986b29ef7 0xadc47d861109d2 0x153400e89a31c6a))) (q (q (w 0x23ac329845118f2 0x3d444bd87e31012 0x209c414890b1022 0x22cc33b85371042) (w 0x3dec25888b515c6 0xa1c45c88af1bda 0xc141a082d50c82 0x14fc2198309171e)) (q (w 0x1dba71ac10702ee 0x153445985351ef6 0x233c41387e31a62 0x33cc2a64f938962) (w 0x2b8c7c98cf38c5e 0x22bc6f684b1116a 0x38d40e981e91172 0x3d8c243853f1eca)))) (q (q (q (w 0x3e9c1a881649c6b 0x49c7534351860a 0x22bc5d381251ecb 0x3dcc12c4f9390d6) (w 0x99c49e82770832 0x165c6818f7b0ba6 0x208440885371166 0x2b9c36d4f738cee)) (q (w 0x3bc27d1c8eb0772 0x183c3088269081e 0x340c7bd85d304ce 0x19547d188b30b2e) (w 0x3841c38f730ca6 0x20244f6844f01e2 0x20a448589d912f6 0xb8c33b8821104e))) (q (q (w 0xc245c7830505aa 0x2b8c45a84b30866 0x27b2778c53f1bda 0x3dce43580d91652) (w 0x103c15b82b11df9 0x24f430883290fa2 0x340c7bd85d304ce 0xe1c45985350b2e)) (q (w 0x1f8c2278d310a9a 0x10cc467882712f6 0x30fc40287cf0966 0x3bc40e981e919e6) (w 0x12cc45a8ae31ee6 0x22e443588af1bda 0x14fc2198e351f26 0x3eea3e8cf63090e)))))) (q (q (q (q (q (w 0xb8c66c4c3f80f2 0x22da679c34104ce 0x168c37447d18fa2 0x15742ad84b1070a) (w 0x7c42438b8f113e 0x41c21988a10b3a 0x1e436e864c8dd3 0x36d47d38b8f001e)) (q (w 0x234c0e1859d03e2 0x70c1a84e35820e 0x2e9c458811903e2 0x156a1a8c1071c6a) (w 0x2e3c1a3855d143a 0x16740f88d551a12 0x121c1a888b11172 0x1f4401981070dd2))) (q (q (w 0x156c1718d3c86a3 0x16746aa8b8f060a 0x156a374c8b103e2 0xf5405d4a1d962a) (w 0x168c2b08397183e 0x14413b867705a6 0x9545c4800f043a 0x58c0b086dd04b2)) (q (w 0x42c07e8d090c9a 0x274c41588b90b3a 0x2ec445784b108a2 0x1ba406c84871162) (w 0x1f441a884330896 0xd440f888b086a3 0xd0418443518fa2 0xd4445b46e9820e)))) (q (q (q (w 0x276c7358cee86a3 0x22cc25981b906ba 0x22bc278886b116a 0x38c469747d19132) (w 0x35bc5b488410ba6 0x4643e9880906e6 0x3d6427489590a42 0x22e425981b90d6a)) (q (w 0x1f44457886b116a 0x1f94219859f0b2e 0x2e9e2438309148a 0x87c12a80731bed) (w 0x2ec43e888b89763 0x2e9c051864d0d6a 0xc245c78a45090e 0x3a5d3c7e508ca))) (q (q (w 0x165c0b18255044a 0x1f946a987d11763 0x282697c10b01fa 0x14842748beb077e) (w 0x11440b0896b0f9e 0x12cc0dc86b50cba 0x21ac45788b9001e 0x354c5d880d90866)) (q (w 0x34bc08580fd0fca 0x203a050cba7090e 0x2844584ba78efa 0xa7403982568143) (w 0x87c322857d1bee 0x2ec61a58cf319b2 0x270e59589c316c5 0x196432b88eb1c71))))) (q (q (q (q (w 0x20d43a789010f72 0x1a6414382d51066 0xd741a58cf319b2 0x10cc3e884f10baa) (w 0x1f4629b81e903a6 0x2cae1f085cd0319 0x2b25b1ccb90a9d 0x2540368e31057a)) (q (w 0x35bc37e86ef1082 0x49456a86cd0e06 0xe8c1ce87d90232 0x13a44b889590a42) (w 0x2d8c1c483730b86 0x21ac14384b30372 0x22e4595834b148a 0x51c11984330fa2))) (q (q (w 0x2840e981e91132 0x354c45a8487115e 0xcc1a888b30a6e 0x165c0f48bb080db) (w 0x25640708f64812b 0x12cc0dc88d909e2 0x25443588af1172 0x1b42cb864d0d6a)) (q (w 0x10cc23284871132 0x1b601983510142 0x22ba056c3a30db5 0x2cac45c886b11b2) (w 0x41c17f84871aa6 0x2840f4806d01b2 0x1b6458803306a2 0xc245c786810ab5)))) (q (q (q (w 0xbfe0f88a0e8143 0x167437ecdb5187e 0x2102036c35100da 0x1f6c41643519cc6) (w 0x19443f5835d0246 0x238c47088610e07 0x22d46fe88b68fa3 0xc1416a87d10a6e)) (q (w 0x3ca4397891a8fa3 0x22747608833056e 0x19442ea835d0d2a 0x215c45b88b515c6) (w 0x364397c8b30a6e 0x10cc36288990fa2 0x10cc3e888988fb7 0x2264219872e8fa3))) (q (q (w 0x19342cf87d101b2 0x1b401982330fb6 0x1c0c45a472f9162 0xc1416a8857116e) (w 0x1f460dd88408e07 0xe9c12a8a4d00e2 0x3c3c2803b044a 0x13dc07f810f165e)) (q (w 0x3b0443584bb0952 0x2b8c3288aa11646 0x1c0c06c8857116e 0x1b401984331132) (w 0x1cbc2cb8a190ac6 0x25ac60347039162 0xc4c1a0876310d6 0x1904543835506e6))))))) (q (q (q (q (q (q (w 0x10cc184830505aa 0x2f143f5472f8246 0x1efc3db876b1222 0x123424a8b228fb7) (w 0x14143ed88fb19be 0xe1c09185170866 0x10cc39780d91a52 0x22cc45a8ae30a6e)) (q (w 0x22e435e8857116e 0x22e224ac89919aa 0x12542cb872f9bde 0x1b401987031162) (w 0x1b4232844b0912 0x1c0e14883b8892b 0x20442b7830d0d29 0x34c43ef89d9126e))) (q (q (w 0x38f2186c5370baa 0xc5c69b87db808e 0x1fa43ef876b1216 0x1d8c189489d8246) (w 0x113431b8bdb11c3 0x3b444e85530a9a 0x154e091843301be 0x54c0aa8f0f1a6d)) (q (w 0x2276091871b0f7a 0x22743b487e717bd 0x1f0437887570712 0x3b0427b85531646) (w 0x10cc328830d06ba 0x2d8a2a9c1230466 0x2b541dc87c1070e 0x1bc606f80ed0522)))) (q (q (q (w 0x3b7c3788f8908a1 0x34dc47d8ae7073a 0x242c4ec89d31052 0x34c43ef87e70f62) (w 0x37bc2cb88b30a6e 0x48c57185531172 0x226442b88b7116a 0x74c03680330866)) (q (w 0x3a443df4495892a 0x335424a88b08aa7 0x1b422584650912 0x1bc61a589c2892b) (w 0x11be07481b508dd 0x21ac4f2834b1661 0x1b6a3abc0d901d2 0xe8c1dc890d0d1e))) (q (q (w 0x2d5c24684f70e26 0x6d4733891f149a 0x35da347c1230866 0x13d46e3856f192e) (w 0x11bc435489d8baa 0x227445c865d13ca 0x24dc69b88fb073a 0x9cc2d3890b13b2)) (q (w 0x114c4e28d290f52 0x14dc44c81230866 0x74c18642738eae 0x193c34583010b46) (w 0x3cec4f2834b0c82 0x1a3c361851710d6 0x25b445985370866 0x354c45a87570d86))))) (q (q (q (q (w 0xe7425587c6861b 0x6d47338a4d16ae 0x21ac255c1230866 0xc3445c865d13ca) (w 0x22d413983870712 0x25b445987571aa6 0x122444c85170d86 0xcc232844b10ae)) (q (w 0xe02139c49500da 0x9cc458430d836a 0x1b7458b855a84e7 0x167429d8d8b12da) (w 0x33542e7449583e2 0x15742ad828107ba 0x7c42ce8b8f0612 0x156c01a8b148d1f))) (q (q (w 0xaac70d489d8aba 0x3c4418b8ec70406 0x22dc45c835d0246 0x22cc45a889910ae) (w 0x3f0c34780d919aa 0x112c24a81f10a7e 0x167432684890d86 0xcc232844b04e6)) (q (w 0xa74128403380da 0xc246818a4518b2 0x49c4ac406d971e 0x12cc07081b91d4e) (w 0x23e2139c4f10866 0xb8c4c0449586be 0xd04347c3030612 0x246e1638c3491c7)))) (q (q (q (w 0x3c2a4c0ce9b02ad 0xe745cb49c38f6e 0x2c56277840f141f 0x34a258bc4b116ad) (w 0x15ba598c38707a6 0x3a4a5b1c5d90422 0x134c1e04bb18b56 0xcc44744d38992)) (q (w 0x2c86590844e8067 0x2c844e9862f01a5 0x23a069c5a5089e 0x3a6c0aa408f8842) (w 0x18bc415866e97b7 0xe1c2278b2113a6 0x299c0ab466f8b5e 0x17e62fc86b29643))) (q (q (w 0x2f3a5efc3971475 0x20dc34d4c3f998a 0x119c3dd87bd0fe2 0x1a6e1ce84f70bc2) (w 0x2de262cc59d0c99 0x41c3784cb9948a 0x33166b383448de3 0x1d3c22982ef0a9d)) (q (w 0x26fa177c96b1202 0x3c2c6e2454f83c6 0x320c47d82db09ee 0x34a43db87a903c6) (w 0x10cc1778453138a 0xbbe07785370ca2 0x244417d85490ce1 0x320e3df87b7161e)))))) (q (q (q (q (q (w 0x11ac27b80411d11 0x1c543db815511f6 0xd7c6234cd58866 0xbec79581e31bae) (w 0x1dd441987b3161e 0x3e22623c45313c2 0x202423588fb1e62 0xbd43aa875b1216)) (q (w 0x38c07a8fb699b3 0xbd42358537008e 0x242c4088809062a 0x2084414876b161e) (w 0x169421987eb105a 0x3cc47ad4cdf85ae 0xc4c7cf846b11f6 0x2c3c485880519e7))) (q (q (w 0x1fa43ef89010ed6 0x10cc65e854b0976 0x194c31782d70b4a 0x2024679454b99be) (w 0x20a43b58b0f1216 0xb5c219882d1042 0x23ec79887c699e7 0x34a6485880908d6)) (q (w 0x113417a87550eb6 0x152c1c38cf30cee 0x16942198cdf0ca6 0x34a4414454b85ae) (w 0x3362679c4331042 0x10cc67986710c66 0x2bac25484bb01de 0x177c3084cd98066)))) (q (q (q (w 0x375c77182b10772 0x2c3c40481e303c2 0x48441688290ebe 0x34a61588fb48bbf) (w 0x38fc4d1839f08cd 0xbd416c8d291bae 0x34f632888b89a5f 0x2c6c4f082ef19a9)) (q (w 0xbbe25484330ca2 0x1cd266ac6c51169 0x282e5058ebb024e 0x33ca6aacfb10065) (w 0xe2469788650bbe 0x2c6c2298f2b0952 0x25ec4048d551646 0x209c4148b0f1216))) (q (q (w 0x10cc3f5882d1042 0x335469e80330b4a 0x335635e8517090e 0xd7448489651d0d) (w 0x239c43188a519e7 0xb5c5058cde9a7b 0x8cc07180f5066e 0x34a4416876b05da)) (q (w 0x19443f588291012 0x34ba505c5a50066 0x1d7c79584a903c6 0x20245058ad91636) (w 0x20844148b0f1216 0x10cc32887eb105a 0x22da505c5a50066 0x174c2c04b1b99aa))))) (q (q (q (q (w 0x337e111893299ab 0x34a627b839d1a41 0x20e44d18b0f1c89 0x3a3434d82690562) (w 0x10cc1aa8f911d8e 0x1a6e57584a90976 0x1f1a58dcb1b1161 0x24ac17a4d559e12)) (q (w 0x35de4c78f609257 0xbcc621835b0e55 0x2c3c4888dd90626 0xb5c3df87b70ed6) (w 0x1df45878f769b17 0x201e4b088069b6b 0xbd429c8ae71b99 0x2bd43f887bd0e8a))) (q (q (w 0x13d44c78f290e9e 0x1d8c3b3876909ee 0x19441ae8313103a 0x3c9229cc2d70866) (w 0x1d74485871b13a6 0x371e48489618eaa 0x14ec6fec2231bed 0xee405685729c37)) (q (w 0xb6c18f8d290406 0x258417a82d50c6e 0x4445985d50d36 0x4e409f800f1c36) (w 0x46429f8465116a 0x12a425d80ef0866 0x145c4a6803315d6 0x2b429c8898815b)))) (q (q (q (w 0x22e408c853f0066 0x114c5678670815b 0x15742ad83850b46 0x278438a81548ae7) (w 0x35ca70dc021002e 0xee470d8f0b14be 0x14ec45185d51a52 0x18dc16d81d30ae6)) (q (w 0x12ec25482f505f6 0x215419b8aeb12c2 0x38d67c88e809ae7 0x7b419086450ae5) (w 0x19442198fb30d36 0x22cc5d7803301de 0x2ac44358baf1cc2 0x167421988b5129a))) (q (q (w 0x145c29885291172 0x35ca2b9c6c50d7a 0x14fc17684330a72 0x1d1c31d469b8ca2) (w 0x3aec0938db51b9a 0x38c19b82d706ba 0xcde32882ed0866 0x20b441c87751a95)) (q (w 0x49417a8db5131e 0x194416b835d024e 0x34f434d83371132 0x167429f8233090e) (w 0x48c6e343378066 0x121c432863b81de 0x2b42b983371152 0x1af458d853f0066)))))))) (q (q (q (q (q (q (q (w 0x19da056c8b70d8a 0x24446e782f30a92 0xcde16b84b1131e 0x1e9c20ec1c10839) (w 0x13ac6e685210a3e 0x10cc7d18ae711d6 0x1f6a2b9c0f501c6 0x11ac47d831507de)) (q (w 0x377428f469b8866 0x23ea3a3ce7f153a 0x9623edcbb3150a 0xc4c15587631b3a) (w 0xb5c1ae80791436 0x2ac644f88db001e 0x1f6e25884f10fb5 0x2b642b980e30d35))) (q (q (w 0x1d8c3db87cf0fda 0x19bc19b801105ae 0x1f6c46f800f1152 0x4b455884b10866) (w 0x167c35d81330262 0x2ac608c80330c02 0x235a573c5971165 0x152e44f88d30a96)) (q (w 0x226458dc2d70d35 0x39fc0718ad50746 0x25ec23588fb08a2 0x2084413876b1216) (w 0x34c33b8389105a 0x12c433788b50b4a 0x46445884330066 0x1a34099854b01a7)))) (q (q (q (w 0x2b408c8ab10d8e 0x3ad456b454b8066 0x2a445d98045104e 0x19c2558c4b10866) (w 0x24443a782f30a82 0x28145584541931e 0x22e427887db1766 0x22bc25881470066)) (q (w 0x1a8c48e4a05815a 0x2b5e1118db1064a 0x210259ec1c11679 0x114406c8b3d1ade) (w 0x169433b882712f6 0x2ebe2588433116a 0x38c40e082bd0d3d 0x3646b788491a7b))) (q (q (w 0xcc5d788dd15b2 0x1aec45788498962 0x152e056854b140a 0x3e22502c0ad115d) (w 0x2ac43ed4baf87de 0x281458c80329563 0x2b1c007454b8a96 0x352e07988d89633)) (q (w 0x2b5a2a5c54b116d 0x26e46ac4d738b2e 0x367616b8a991373 0x119422581330911) (w 0x37760e18e9c9b8f 0x3c1ee80791479 0x1914174855d0ab6 0x2a340f689691c46))))) (q (q (q (q (w 0x371c2ce88b91a12 0xc2c55880ad0a96 0x12240198a05163a 0x2a3605684650896) (w 0x8c26e3c96105e9 0x954693861f1a3a 0x3c03c81f304b2 0x16743638131025a)) (q (w 0x398614c82309a4f 0x24ea731c25904aa 0x4c47318e6b83e6 0x14ec7358df29cc7) (w 0x349c35d815f1cc6 0x2a342a5859d015a 0x16ac7a040ad940a 0x20145fb83b9062a))) (q (q (w 0xe8c6bb8dcd0ec6 0x38c16b84b10466 0x2f1c33b415f8066 0x2c6c3b189111b9e) (w 0x12c456c80f501c6 0x57c47d84eb09de 0x11ac47d84ef09d6 0x218c07180f51b16)) (q (w 0x215443286bb15b2 0x14fc21987db015a 0x2c742588a8d0a96 0x2b608c8033140a) (w 0x20e20afcab11151 0xd740fa80431b6a 0x38c16b851b1d52 0x57c45c84b115b2)))) (q (q (q (w 0x2102021cb1d0466 0x3646b788b51a7a 0x1aec258803315b2 0x215c019853f0086) (w 0x2a345028b1d015a 0x10e45b854b0066 0x268a056c02114bd 0x2c8a0afc4bb0952)) (q (w 0x10cc3288df10c06 0x24dc3e7851f0962 0x10cc22887a912d6 0xe14687451b8962) (w 0x146e278851a8a97 0x180e0de84190a49 0x1ef43f888370e21 0x15043b147db8f76))) (q (q (w 0x194421985390626 0x2f0229cc35d05ae 0xdac57045419372 0x2ecc49c81f49153) (w 0x2b543c6874683eb 0x15cc58d81270d9a 0x1d8c3db87cf0fda 0x38c21983370cde)) (q (w 0xcde2588ad901ea 0x34ba2b9cf130a3d 0x320c587880903c2 0xbbc41688290ebe) (w 0x3bc21985a50fd6 0x2bac25484bb0ca2 0x1fac2ef875f1c36 0x12ec32880ef0b4a)))))) (q (q (q (q (q (w 0x37f2177caeb0952 0x10c70a45df827e 0x14e609185388cdf 0x11423a3c4930f8d) (w 0x274c69b88fb175e 0x1d7e3aa875d1216 0x215a4dcc48710bd 0x3e5c4b44a05890e)) (q (w 0x336445c811906e2 0x22d457188b105de 0x10c62c866f0a2e 0x2262177c033140a) (w 0x169466c8a5f8246 0x51c28b88b51416 0x2a360b881869417 0xcc505863b1131))) (q (q (w 0x48c219875e8c77 0x19bc177863a8ebf 0x336a177c8b7140a 0x22e41b88133139a) (w 0x22bc42b8ab10c77 0x19bc18580430066 0x2c74457466f85de 0x19be177866f0066)) (q (w 0xcdc30080d31091 0xcc457889910ae 0x316445840d38a7e 0x2422021c04301a6) (w 0x2c7444f85390ebe 0xbbc019804301de 0x39fa021c8b70cde 0xe8c71240d38e66)))) (q (q (q (w 0xcde1cd8cd485df 0x38ec1d1828f1f79 0x30ac6778efb1a52 0x10cc29b85d51f56) (w 0x1eec3f887b70466 0x14e647d87bd106e 0x2d8c3a581e11c71 0x1d3c3f887450cb2)) (q (w 0x1eec25784a31202 0x23ec4a88d290f6e 0x14dc16b84f10866 0x195c7d146598baa) (w 0x1d3c3dc87ef0512 0x20cc41a8b0f1f56 0x13c42198cef1072 0x1964092853705ae))) (q (q (w 0x19be20c86148cb3 0xbdc790802108a5 0x19ea3afc98f12d6 0x263c17a467b8382) (w 0x3664228484985ae 0x263c4b58d5908a6 0x282e1c38fa0939b 0x114c22880210f0d)) (q (w 0x263c4b58d5905ee 0xb5c21983130ec6 0x153e1c4854e8f0f 0x2ac616382c104cd) (w 0x19ea570cd6511f5 0x196a58dc1c112ee 0x3e7c2b985370422 0x2c3c48587cf0622))))) (q (q (q (q (w 0x1ecc3d4896b0ed6 0x106458d457385ae 0x1a642b582168cb7 0x1cc4485893716d6) (w 0x78c3b586cd1526 0x114c4df87b30f52 0x494093835d0866 0x15cc22842179d52)) (q (w 0xe1c1c486f48ad7 0x54c0aa81bb1b1e 0x15ce07789cd0e2a 0x282c37ac633188d) (w 0x282c6c749bf85b6 0x26fc2b9811d1417 0x10c33582330866 0x5522b9c03301de))) (q (q (w 0x48438a87b71ede 0x114c3fe84509527 0x2d8e36b8ef49637 0x114c22883891e31) (w 0x1e543964baf8866 0x1cb63fe84c30bb6 0x1e4417d841b1859 0x195c34b8ef506ee)) (q (w 0x114c1c3872d076e 0x25ac40488371e56 0x1ef40da81bb161e 0x38643df87b70f76) (w 0x19ac21988fb12a2 0xdde01980ef0086 0xe0a396c9bf1415 0x263c77a8775056e)))) (q (q (q (w 0x130c0da8d591546 0xe2477186d70f8a 0x3bc219845308a2 0xbd2261c121023a) (w 0x35342614791961e 0x474090872d0766 0x10c33580ef06ee 0xa5a261c4330066)) (q (w 0x3bd41f982190562 0x3cac2338e270e96 0x1b5c58787b90e62 0xe2441c88350d9a) (w 0x18cc16c86f50d26 0x1cb41d985db0986 0xcc07782330866 0xddc090811d0246))) (q (q (w 0x150c77a876c8433 0xe2436b84511e56 0x1244233429788a6 0x1e4c14b87551216) (w 0x114c22883891dc6 0x48408e80ef0866 0x2d8c34b42978cae 0x2c3c49b8f2b0512)) (q (w 0x3bc14b87b30f52 0xa5e32b8121023a 0x2e9450081bb0835 0x1d2c77a82b10bba) (w 0x7842d4882487e7 0x1b5c3d383f31e56 0xb6437a83891dc6 0xedc1da82970c6e))))))) (q (q (q (q (q (q (w 0xddc08e81210432 0x86601980ef0866 0x1f3c1448f190a41 0x2ebc3d9896b161e) (w 0x1f6214bc1bf01de 0xa5c20785230f22 0x238214bc1bf01de 0x13dc27a835d139a)) (q (w 0x2d321bbc2d70866 0x28e21dbc2130746 0x33b21f9c35706b6 0xd5c7ab4491857a) (w 0x13d41ae87868987 0x17762e3897e8a87 0x3544454834504ce 0x103c4ae86928d2f))) (q (q (w 0xa5c31989bf0bb6 0x386409084331cca 0xa5e07781bf09e2 0x25ac4f08f9d05f5) (w 0xe0c3ba86f5931e 0x1cc61f787fc8e5b 0x23ec3df8b0f1211 0x2aac6dd476d8246)) (q (w 0x1e1e16b81b51ab2 0x351438a898f1211 0x1e9e36188ae8f23 0xddc2a147fd8086) (w 0x10c278899886ef 0x337c42545438ffa 0x1fc409987111ade 0x212e3de88370f76)))) (q (q (q (w 0x22ca454cb450085 0x4cc3ed88e199be 0x22a444c885708ca 0x150c47d80430d6a) (w 0x394413a8e2292bb 0x119447049cd8c96 0x2802470c0430d6a 0x106415e82e91bc2)) (q (w 0x70c3d68f75001e 0x273400747ad9bba 0x38d46ee87ad01f6 0x150c47085d510d6) (w 0x1eb601987fd1a96 0x106415e8fc91595 0x22643d6885691c3 0x46402186c1116a))) (q (q (w 0x10c35a88b912ba 0x1efc3b58d7e8f5b 0xcc3d6854311f6 0x46406c8f7492bb) (w 0x150c454865b1f0a 0xcc3fe8d4b06ba 0x34724e6c7ad12ba 0xb1c160820115a6)) (q (w 0x89412b825500b6 0x19643af883280b7 0xd7416b843319de 0x22cc04b805a8cb3) (w 0x192c32c8ddd001e 0x21ac42080fb00f6 0x196c7c289cd1eea 0x1b0435a82ed1152))))) (q (q (q (q (w 0x49c08c85430086 0x1ff46a5895d024a 0x215c3d6835d0066 0x3474419854480b7) (w 0x22e22a2c85f0ebe 0x16e02186b500b6 0x3a2477d821519dd 0x39345fb840f0e6e)) (q (w 0x24dc3e78b6b0a46 0x1ea44b5890b13b2 0x56437a8714842b 0x8542298f210032) (w 0x39943b68233052e 0x47409088a90866 0x16c07781bf1c32 0x22e401987fd0a86))) (q (q (w 0x253202dc0430d6a 0x85601980ef09e2 0xa5e01980ef1299 0x150e0218d531169) (w 0x1dac6bf884b1131 0x3dd408c88fb0f7e 0x17544708841039e 0x11944b6886b1166)) (q (w 0x3cc06c868d00b6 0x150c14b82150066 0x85601980ef10ae 0xee214bc96d1165) (w 0xe1c3c68e110ad6 0x85c36686db15aa 0xd7427884330a9e 0x15ae7548125024e)))) (q (q (q (w 0x4841d1847908d5 0x10cc62c88b10ae6 0x13d427b854300b6 0x11e602d8297129a) (w 0x16c62c82191161 0x8664a684790a86 0x3ec00780971359 0x73c1cd8f751d3a)) (q (w 0x1f6c4208b6b00f6 0x21ac2ea811911c2 0x22c457384890a72 0x112c44c8c590c9a) (w 0x145c2a1805b08ca 0xcc10c8d4b09e2 0x49432c829688f3 0x8642788ea9024e))) (q (q (w 0xcc10a854308f2 0x18ec244421580b6 0x22644a68d530a2e 0x16c02184650896) (w 0x392c2444219842a 0x11e60a384650896 0x11e229cc3450d0d 0x86610c8043042a)) (q (w 0x11e628985f31c65 0x3cb41a2868713be 0xa5e02d82968a87 0xd422b9c2151171) (w 0x168c13c827f167a 0x1a1c3428b2b0942 0x316432e83450462 0xcf21a8cded116a)))))) (q (q (q (q (q (w 0x204c1f18187033e 0xcf60e18fa70d06 0x144c19e84dd0781 0xd441b985c30a16) (w 0x31646f6865d1f4e 0x2cf4420433d8386 0x12842d18279186a 0x197434386851656)) (q (w 0x27c4c64351916a 0xd441a2817f06e6 0x56c08280fb001e 0x316443581c3067a) (w 0x71405c409f9bda 0x183c59d852281f7 0x15cc04f885682b7 0x25346ce82970ac6))) (q (q (w 0xc2c02d80430866 0x1e4204fc0330432 0x34da0bfc12301de 0x114c22884930e62) (w 0x1d8c3b4896b0f7a 0x22e45f783551d0e 0x1db43c384e902fe 0x85410c809f01de)) (q (w 0x10c33580330866 0x30bc681404380b6 0x27e4ec823a80b7 0xbdc70b87550712) (w 0xb5c0ed85371502 0x274c257845082ff 0xbd46c7875d1496 0x11a210ac2d70866)))) (q (q (q (w 0x49c1db42199572 0x235468f88d2852f 0xd464dd8450867b 0xede3b5835d1d15) (w 0x17dc202840914ed 0xaa450f8a228ae7 0x183e2fe82a3054e 0x3eac3a7865705dd)) (q (w 0x10cc47d8d210f6e 0x464388463b8a6e 0x242c4ec893708d2 0xb6c1778ec28cb3) (w 0x1d0c04f47318c66 0x76c2a687e90fbe 0x2fba04fc2d70a6e 0x1ab632e86ad080a))) (q (q (w 0xc2418185550e1d 0xefc24b8bea8e1f 0x1a1c387810709c2 0x13862c7865d07c2) (w 0x2b222b9c5730c1d 0x2dec2ac460f9bea 0x3ecc0b685c70f32 0x17dc20484051326)) (q (w 0x1cde099853b0b1e 0x17f41d782a31445 0x174468b47378e6e 0x174609987370456) (w 0xc8a0dec1bd15c9 0x1e4611787378196 0x265a3d6c6371389 0x1d8c788898f03b6))))) (q (q (q (q (w 0x3bc0918e870ffb 0x1c7411b81549097 0x258410c87bf132e 0x10cc09182d711f6) (w 0x154c47d485f81de 0x55413787128aa7 0x265c0ea82370e9a 0x25841b08363062a)) (q (w 0x48c16b884b1e22 0x9be42f80ef0866 0x1ebc58787b10f2d 0x21d42a6484b8f66) (w 0x1d6c42587b11532 0x76c60c82fb0b46 0x217e15183249097 0xc5224bc4970781))) (q (q (w 0x1ff609182d70ffa 0x2c3c48085a30f2d 0x12843df87b70d16 0x21d6219895108d2) (w 0x23ec3df8b0f05f5 0x13d41dc48a983b6 0x29142ee8bce92bb 0x1ff22eecbef06e6)) (q (w 0xa8c2fd47fd81de 0x3d4706828892c3 0x49c10482189327 0xe243d68992935b) (w 0x3d3c2ae47ad81ea 0x17d42be49938ab2 0x1fc4220823a9377 0x1d8c3b389010e7e)))) (q (q (q (w 0x273616b81db0a6e 0x6ce03381b3191d 0x240422889d70f2d 0x1a223cbc98f12d6) (w 0x82c3fe49d78b9a 0x1ecc73887a88ffb 0x1fbc7374a0b88a2 0x80c41988350ebe)) (q (w 0x190432783270d26 0x28e655582fa943f 0x26ee1338b0b1375 0x99a525cf3514c5) (w 0xdac1334a818b82 0x298c79c8bae9573 0x1d7448589d312e6 0x3bc17d8e190eaa))) (q (q (w 0x6fc278843303b6 0x2646162899095cb 0x1d5448589371495 0x10cc2a782f70db6) (w 0xd7440e812505ae 0x2cc17b454f89e2 0xcfe19f82669497 0x37443d6809f1131)) (q (w 0x168c2e086190942 0x76c32e818d0d0e 0x160c45888b31172 0x16fc1e0409f8d82) (w 0x2b9e4ea88b88b7f 0x223c6d98433013e 0x3bc0df8be2813f 0x23ec79e84509617))))))))) (q (q (q (q (q (q (q (q (w 0x1d0c48589d31e36 0x2c2c3f487df0fce 0x3c9a3f3c43309e2 0x114459dc7b3161e) (w 0x2d8e0778b458866 0x2c3c4088f330f39 0x99c3f487df050e 0x170432786610a9a)) (q (w 0x1a1c54983890b46 0x20643cb89c50d16 0x20cc08c8c928f3b 0x13c4219879710ea) (w 0xdb467147978c82 0x70c045832302ca 0x19043cb80d90266 0x153442b85a30d0a))) (q (q (w 0x10cc3d687e71616 0x22cc29b81db0616 0x1e5e6a5886b09e2 0x23ac7088dcd137d) (w 0x1d0c48588111e36 0x193c2a687e90fbe 0x128c34586870b46 0x76c21987970942)) (q (w 0x1e723cbc8b30a6e 0x22bc243885701de 0x22cc0ed85370f2e 0x10cc05185831162) (w 0x1e5e04f86c11b66 0xd742c389cd1d15 0x22c445988990f3b 0x1f7e4b28e8a8f5b)))) (q (q (q (w 0x27c6d987970f59 0x17c46e8409f911e 0x212a3cbc345069a 0x19743cb886b01e6) (w 0x28c2c188b11172 0x3db23cbc6c10866 0x168c3d887e78b0e 0x76c17d8c190eb6)) (q (w 0x204428088d29023 0x253432e80ef1166 0x10cc3cb86c11172 0x592280c09f1b66) (w 0x1d6c06c873f1c1e 0x190410182f31022 0x3e44045832505aa 0x215c1a681330386))) (q (q (w 0x28c2c188b310d6 0x1b0421981db15ca 0xde23cbc8b11a96 0x4640a6832706aa) (w 0xd3c0bb8c711152 0x92c12282690406 0x1f143fc8c9f0b6a 0xb645b18f0b0dae)) (q (w 0x1cfc3d88a9305b6 0x263c1c48d6d1216 0x193c33087550eb6 0x204417d89c50c82) (w 0x10cc0ed85870a6e 0x22cc45880ef0cd6 0x18042808797129a 0xde604f86c11b66))))) (q (q (q (q (w 0x22646ce8cc510d5 0x255a280c4331172 0x3cc08c886b0396 0x27344088857062a) (w 0x19743fe82d70416 0x22cc45c8899115e 0x140457385831162 0xde43d686c10866)) (q (w 0x2ca04fc09f1b66 0x27c44741cb930a 0xde630c8dd0813f 0x114384896314c5) (w 0x6d443845019e7a 0x27e68c809e8c33 0x32ec71483570e55 0x7540ec876b1d16))) (q (q (w 0x10cc22883510f66 0x1a223cbc20b05ae 0xcda3d6c65f099e 0x27c43f43378406) (w 0xde62e08378813f 0x257a2e0c16d1319 0x163468247c586d6 0x20465a288b08ffb)) (q (w 0x1b2223cc4791171 0x1d0c578824b007e 0x119c55487bf0382 0x162c15d84f103b6) (w 0x2a2c3da84689033 0x206471e8047008a 0x22bc425c4f10576 0xf9c23c88b1116a)))) (q (q (q (w 0x3bc07a80e30782 0x11e640885630866 0x2f923fac4330fe9 0x2cf43f4820d0d92) (w 0x6342d187e70eb2 0x14dc45a82bb1172 0x38c07a88b30b0e 0x3bc4a681db01de)) (q (w 0x23ec3da824a90eb 0x23841d185010d92 0x22d415d85d51032 0x22cc2c385370f3a) (w 0x38c07a843309e2 0x14064a681db01de 0x33ba3cec0ef10ea 0xd741dbc3b71072))) (q (q (w 0x1e7445847b589e2 0x21d62d0864c8f3b 0x22e41e08f7f0d59 0x137423c88110f3a) (w 0x1e7604f84a1099e 0x22c4280c0ef0a01 0x137423c88110f3a 0x11e604f84a1099e)) (q (w 0x2fc2267c5f50689 0x31ec343479d900a 0x22e4796834492af 0x147476b495792ae) (w 0xaec2c589ff1d12 0x298c47d88b5008a 0x158c21984f10946 0x274c2298387115e)))))) (q (q (q (q (q (w 0x1d6c3ae890b1012 0x10cc0ed82fb0eaa 0x18f4327805a92bf 0x255c4af88b080b7) (w 0x204623c809f1022 0x1e7a0bfc58702fd 0x1ecc0ea8045161e 0x11443fa8add12a2)) (q (w 0x21d24abc4f10866 0x61a408c09f1022 0x2da471981a10332 0x204c1f184cf0333) (w 0x22e432e86870d06 0x203430a41a181b2 0xaec425840f0bb6 0x3ad2267c4f10b16))) (q (q (w 0xdec78d88fb06ba 0x1e6c3ba873b0f6e 0x22bc27884cf089a 0x76c15d858b0342) (w 0x10cc2b188b1116a 0x68607180f501de 0x1f9c0cc89010f39 0x1a0c40985a307c6)) (q (w 0x36445988b90cba 0x22d42c582bb03b6 0x27c23c88110342 0x2b2c36441999162) (w 0x1edc3e78f1b0496 0x10cc278879b0e76 0x76c07780e301ea 0x22d44a6858b0576)))) (q (q (q (w 0x22c40778501089a 0x11e440881a10332 0x20941794199813e 0x6e41c141a18b46) (w 0x237446988730576 0x11e63d9877d1676 0x11e44578a9910d5 0x3e040cc809f0866)) (q (w 0x185c45441998332 0x274c1258451029a 0x1d6c3ae873f1012 0x19ac21989ff05f6) (w 0x28140ed858b0576 0x5dc28b88b51162 0x2da223cc199013e 0x6d44a645018bf6))) (q (q (w 0x22d4458886b13fe 0x66404f84790a2e 0x185e0778a0488f3 0x11e2364caf31a61) (w 0x31520ccc1990c2e 0x66443f447989d2 0x185e7c887708333 0x3c6c30a85db1d11)) (q (w 0x242c39f880914c6 0xbec28e87550eb6 0x162c0ed82bb13fe 0x1fd425784a30ac6) (w 0x1e7621988b503b6 0x1ec46e183591c71 0x1d543ad890b19fa 0x81c2d4873105ee))))) (q (q (q (q (w 0x271426f86c90712 0xaec21985370baa 0x128c25784f10b16 0x1e7445981db0fea) (w 0x266445788b1116a 0x1cc60cc809f0d86 0x242c3ba830f11f5 0xbcc50b8755131e)) (q (w 0xc3e16b81db0576 0x11a42ed8ce50f75 0x373475a8e1117ee 0x128c27880ef0866) (w 0x1cec3db8f1a8f3b 0x11343ce879b0feb 0x76c18782bb0866 0x1d2a3cec4f10b16))) (q (q (w 0x81c2d4863b05b2 0x137c36486d71d6a 0x133c40c85d50746 0x10cc278830f0f3a) (w 0x76c07780e301ea 0xdea103c58b0576 0x81c3d3430f8eea 0x1cc44cc88b1116a)) (q (w 0x66643f8199013e 0x48408e853f0e59 0xaec0df87fb0866 0x144c4b08b68840f) (w 0x31541b889670b1e 0x38f2267c1330c9a 0x26b41a8812503b2 0xb5c3cb8a9d12a2)))) (q (q (q (w 0x147c20784cf1132 0x1ea44b5890b0f9e 0xd4629f843308a2 0xb54308880705e9) (w 0x37445d085830ba6 0x49410a463b8c9a 0x1cfc45988fb0b12 0x1d543ad8f2d1216)) (q (w 0x226416b89ad05ea 0xd341a285a30c76 0x12cc343868310d6 0x215c32e83510942) (w 0xaec29f84331172 0x63210ac8b5040e 0x36742e3886b068a 0x133c1b98899179e))) (q (q (w 0x13a445c88570b86 0x22d42198207042a 0x170c1b98f86840f 0x13a445788b910d6) (w 0x22ba10ac76d0f0e 0x81c4a682151c96 0x1cb2103c199013e 0x10cc3fd8121023a)) (q (w 0x171c7c8833e842b 0xb5c510433f8d12 0x81e4cc820686a3 0x133e42b84cf1131) (w 0x18ee2e284dd0d05 0x1a5c1aa811915c1 0x70c31d8f950b86 0x133c16b885710d6))))))) (q (q (q (q (q (q (w 0x133e32e80f301de 0x21ac1a28f7d179d 0x13a471985c3054e 0x3cc45c865d099e) (w 0x26641038199013e 0x1d7c187420790fe 0xd747548127024a 0x16da187c43305ae)) (q (w 0x184425784a3081e 0x200c79984511b36 0x175432c87550f52 0x19342c1858f1166) (w 0x22d415d830f1132 0x19ac21984f110fe 0x1842a9430f8a7e 0x4746e344cf8242))) (q (q (w 0xd7c3cf455385b6 0x2c3c549837b1e66 0x2c6c3d9896b0efa 0x22ca2dbc215036a) (w 0x447d689930a76 0x114c7908385079a 0x3bdc3ae89d308a2 0x20cc1bd846706be)) (q (w 0x10cc37a87750f6e 0x1a5e15d853f0cd6 0x17543088a1f18f9 0x23ec45983550232) (w 0x20142c1858f06f6 0x1bd434b87750f6e 0x8540da8f3b0aa6 0x226415d8433099e)))) (q (q (q (w 0x16da137c53f04de 0xaec13784f709ea 0x14fc3358433116a 0x5d4233426f861e) (w 0x5d62c4820d0746 0x81c187826f1299 0x83643f809f0332 0x1b5c2348ef519c1)) (q (w 0x38c07a84331d6a 0x17540ba84f101de 0x1a642ed83a682eb 0x242c49b8e8b14c6) (w 0x37343b98793121a 0xb5c1ae89ad06f6 0x163c0ba88b284df 0x13c4219830b0c9a))) (q (q (w 0x22cc32c873882eb 0x163c0ea805d0496 0x5d409981650b06 0x13c406c84330c9a) (w 0x3bc42b81c30576 0x22620bac0f310d6 0x22d415d817504de 0x5d643f84f10866)) (q (w 0x2532137ca3319dd 0x27c10680ef02ea 0x8520bac2070332 0x3472106c2bb037e) (w 0x147436542158ae6 0x33bc5008ba51066 0xc3e15d85890baa 0x347228ec74d1dd5))))) (q (q (q (q (w 0x22cc0e785538ba2 0x119432d830f1082 0x22d4278868d0866 0x370c2a988b2861f) (w 0x298c47d80450252 0xbd44ab87551216 0x70c04582d51b1e 0xc2c187835506be)) (q (w 0x13c4346843308ca 0x83442b8d4b10d6 0x22ca094c53f116a 0xedc08c81b1042a) (w 0x22641ae8ea906a2 0x21fc45a82bb0252 0x1b0c346846509e2 0x23ea094c6c3115e))) (q (q (w 0x1dcc4858a631e7e 0x3d4077843306f6 0x1572106c2bb09e2 0x192c007802b0052) (w 0xc9432282e9009a 0x4cc0e1808b02ca 0x21ac42b820d06aa 0x3cc07780d90616)) (q (w 0x22cc0e18214841b 0xd7475483b70232 0x83443588571132 0x3bc361868d08ca) (w 0x22d443f84f101e6 0x5d436188af0252 0x27e04f8199040e 0x1a1a094c1bf1ccd)))) (q (q (q (w 0x55a0bac3e1092e 0x18dc6c0419980c2 0x223a103cbbf1072 0x24307409f813e) (w 0xc3e1eb8812841b 0x1a0a1a8c6ad0a01 0xe5c4c9430f861e 0x125e2fa8aec876f)) (q (w 0xe0a280c5d71d6d 0xbca2a9c1c112ee 0x6d44ff457383aa 0x72e0e58aa28b6f) (w 0x35606a849d0891 0x24dc4c780b305e9 0x2ce1bd87730eea 0xb5c1ae897905e9))) (q (q (w 0xc60188c1e893b 0x5ca2e8c2e11d05 0x73478a41738b0e 0xde631083788d2f) (w 0x16d2310c4bd1c39 0x161c26f45b58b0e 0x1b2e3208c9289bf 0x1b22002c0051f49)) (q (w 0x76c11d46c98b0a 0x6be5ee81ae8477 0xe6237ac34b1349 0x118c2ab8d410012) (w 0xc0c32086890c8e 0xd2c089830909b6 0x118e6ae8c208733 0x1b22abc1c51235)))))) (q (q (q (q (q (w 0xd1419f406d8b2e 0x1cb66d988b4867f 0x3c398c22b1a59 0x1e1e5638d168ebf) (w 0x2b9a3cbcc5d1171 0x29123cbc7970b1e 0x1e5c04f479d98de 0x1e7e2508b568f2f)) (q (w 0x2caa401c1231b6d 0xd2c3f2818d04fe 0x1ecc5e48bee900f 0x12cc5f1845109d2) (w 0x22bc403886b0372 0x10cc232844b0912 0x201e15d86010d6a 0x12845f7843d1ba9))) (q (q (w 0x6d47348b5709d2 0x281432e84330246 0x201c4f2889910d6 0x22e432e86b50e5a) (w 0xb8c24c83c0887b 0x291413383e10d0e 0x17cc2fa86b50cba 0x14ec6f288b90ec2)) (q (w 0x375221ec43d0b1e 0x10f443f44998f3e 0x3aba21ec09f0f2e 0x32c190479786aa) (w 0xc0c0fb81171f22 0x1e7e1708aff147e 0x29143fd81191745 0x2e841b88d1a900f)))) (q (q (q (w 0x22e4406c2e10d6a 0x3d9a408c43d013e 0xa9c24c48139f2a 0x6fc2748e3317de) (w 0x197421988d50252 0x254a24cc1230d6a 0x13a43898bef121a 0x48c0948d451033)) (q (w 0x13a42e98e328253 0x48c2198eef1416 0x12ac43848258416 0x20942508b311362) (w 0x197421985370b0e 0x12ae35a820b0252 0x38cc46b85f11971 0x3bbc41284e90b12))) (q (q (w 0x1ad410581290cba 0x209627485dc8be3 0x26c443881b51cce 0x12ac46985f10942) (w 0x197424c820b0252 0x206473341298d6a 0x82c43581b5123e 0x48c09489e51166)) (q (w 0x215c44c86b50cba 0x10f440888b910fe 0xdac64d4129813e 0x2ff42e98c5716d2) (w 0xdae32e87a913b2 0x128425989b110d5 0x16841b584508933 0xdae45984331162))))) (q (q (q (q (w 0x17743bd84e91805 0xaec43581b90706 0x342427088b50696 0x21fc44c849906d6) (w 0x4a424389d51296 0x22e435a865d0896 0x4a604f843d1022 0x148a1b5c5050bb9)) (q (w 0x25cc6318b6b1d5a 0x20d441b871d0f72 0x2fe221ec4f11072 0x2f8c68e84a117ce) (w 0x10f434c86cb0ba6 0x23d41aa8a4515fe 0x386408c811d1746 0x158c21981bf099e))) (q (q (w 0x1cc47cd44ab89e2 0xb8446c884f13d6 0x17c646c886a89c3 0x12ac27085698ad2) (w 0x210404e80cc8957 0x14bc0d981170782 0x135426384d11e76 0xc0c5f981d30a4e)) (q (w 0x31bc5228aff147e 0x12242c188b50576 0x51c6d982e10c9a 0x1de41868870819b) (w 0x914007873f01fe 0xc8c1aa82030456 0xc0c0e98d1511ea 0x31bc5228aff147e)))) (q (q (q (w 0x235c46982bb0b16 0x36cc17080cd0d86 0x6ce3d3864c819b 0x119422580cd0b1e) (w 0x4a4255894d0956 0x393417740cd813e 0x1ee44b98c6316d6 0x20d441b843d0e3a)) (q (w 0x112432486cb1072 0x14f45fc827f0f5a 0xd544ed84f108ca 0x291457f81bf11ea) (w 0x112c0a3800d022e 0xc8c117800914f6 0x3e42186cba305c2 0x291457f830d03ee))) (q (q (w 0x46408e8ba311ea 0x13c40df84cf1c32 0x10f62b48856861b 0x13545f9430d861a) (w 0x343c844ab8696 0xc0c5fc811704c2 0x32ba263c2e1147e 0x1c4c4ec8ba90d22)) (q (w 0x46410181531c32 0x29147c88ba3063e 0x21ac0da84c70692 0x22bc2c386c30956) (w 0x22cc170844b1162 0x3f02263c147061a 0x133e5478b131a2a 0x1e7c268c1b5100d)))))))) (q (q (q (q (q (w 0x235c15d84cf10e2 0x1a2a267cd19028e 0xd2c26a8aff0aaa 0x1e7c268886a89c3) (w 0x193445a82bb09c2 0x131c68c84cf0d86 0x2534186844b028e 0x4a404f80cd061a)) (q (w 0x14cc1eb8e46819b 0x320440e884109d2 0xd2c62781c70d16 0x1b0c1ae886b1e76) (w 0xc360918ea9115e 0x82c10483cd1d11 0x243418b846f16ae 0x399c1f7871309ea))) (q (q (w 0xc340da8d6b123e 0x22641ae84330246 0x17541038cee861b 0xbbc32b8a34840f) (w 0xc0c588838705aa 0x4941a581070de2 0x13c47548a2d0be2 0x82c360835d0866)) (q (w 0x22cc68c88b10b0e 0x215c44c894d1b66 0x27c09480cd061a 0x2104476816488df) (w 0x46408386f50386 0x13c475485f10cb6 0x215c1ae8487115e 0x226423788b5061a)))) (q (q (q (w 0x21fc04f8129019a 0x4a67c8831e819b 0x2b9c186c5830085 0x2a02263c0cd08df) (w 0xd14343868b0cc2 0x11942258488899f 0x99a270c14709a3 0xcfc31e866113de)) (q (w 0x1384361864c8a4f 0xe5c2b04569861a 0x149c0f685c709ba 0x22cc13085851162) (w 0x4cc6ee8cdf1c6a 0x13760218d53116a 0x1194225885710d6 0x352c2b4868d061a))) (q (q (w 0x15a44a6888f1132 0x1db2293c4c7019a 0x223c0918ea906ee 0xecc2a743778cd6) (w 0x13c42b582170a8e 0x218210bcea9024e 0x151453a8a630ace 0x85c42487630f6e)) (q (w 0xd7411984330086 0x49409384f105ae 0x33bc45941259d52 0x346410a8833116a) (w 0x70c10b88b11092 0x464092886b0086 0x145c2788ea91a96 0xd74346823308ca))))) (q (q (q (q (w 0x149c1bb894d0616 0x49644780cd098e 0x253445c843d1131 0x49418689d50ad2) (w 0x3aa40d94217819a 0x22d20d9c30d0246 0x2546a988b30b0a 0x11942f888b10fca)) (q (w 0x215c37e82ed0066 0x131c0d9894d061a 0x3360668125042e 0x316405081630d9d) (w 0x15c2050c2ff03e2 0x1904193412585de 0x176c2ea8e3c82c7 0xbfc5378efe8367))) (q (q (w 0x85e29d81f10b22 0x179217fccc30ae1 0x162412243778372 0x10f60b881a88767) (w 0x1dd449b898f1495 0x72c1be44c78ee6 0x6e40df884e8397 0x348c31b8b4c8a4f)) (q (w 0x6ec59045458246 0x3efc04f454f80ce 0x15a626880cd01b2 0x1bc22b5c0d91f7d) (w 0x28c45883890b06 0x51c21981771cfa 0x49c68c86c105da 0x22c42c382728be3)))) (q (q (w 0x22642f8886b1166 0x9ce43f8d191b66 0x9ce1398ea91131 0x441a589a519d5) (w 0x3e1473e886b02ca 0x162c32d8ea71082 0x51c06c88b1116a 0x49c062811905da)) (w 0x2264278835d103a 0x62c87f04e6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,93702598165064096694992915),(3,220453289377796),(17,128450877253388956818538501),(22,127006949040225),(24,108313439338637),(25,761165517469425716),(33,92915712581717),(36,125730867955240634914242567),(39,117661570228361),(41,67103426665348848495566983),(45,115461677083684204045934686),(54,76473081301631801406685281),(62,756695457309204614),(69,104465887019161),(70,1720444885033271351),(71,68009789024702986265403524),(74,626467483240506871933845086361),(76,981896878684758151),(79,1139509673046237269),(80,76473118411317473172693161),(81,16980517096),(86,3689754181594427990053),(88,1475820599486753849348),(89,4685896367175616561172),(90,8412530502476195242009),(91,1927609366165757972),(98,344403642013716328066667885551545926459413),(99,12544200348019135275027),(100,126033542186047456325828627),(102,139094060081172),(105,1328615222764298316),(106,117661972979867),(107,118209647976595),(123,15717068780756244143063044),(124,25389360799403214108672004),(125,6493961058811382956168),(128,117110270566547),(132,689132662241525788),(146,59485062437019035182344139724971720708),(148,100617260728486),(157,12987070831177568526368),(173,279807698323500492044639010848),(174,4649007398023202455628),(175,37782363340203724858834988),(177,1130507972356915350),(185,13134545706772720951337),(186,77380661434362018697691324),(188,1441203012210237461),(191,31133566480215799031472148),(192,140202162446514),(197,38387896215219308503482400),(198,140204713017532),(203,1531277205727518788),(204,10330361346455935041543),(207,8228238735114278961292),(208,71632692189851552179437604),(209,12987070831176427241489),(211,8302034716959037333646),(215,6896328780477671077391603794493444),(217,38387564236863727164506116),(222,10330613552982870114321),(229,4685896367175616430100),(243,762601289300864691053749485574),(250,4686035998008136097847),(259,314470925970277392872976605222),(262,591805464999363113123472277637),(266,42207857216473472783721461436290089057),(267,76473118420332918764642473),(268,28412966863738020437475350),(282,96725502829749450922336293),(285,7261835529744121302002566739337220),(287,1589840494832894014),(303,216057927548972),(311,11474446833129337110590),(313,344405802009209478554961354238018882019349),(324,11363649242107861958661),(328,1842018978516606982),(330,89464348038143194538647559),(331,3800421137435417001991),(338,7047444454062500708488),(357,77380144848956864553394321),(359,1445708812874547232),(360,1080961229026295973),(375,31133160660864922755940356),(376,227796987340456418969676578828),(382,170977615298580),(383,11474343244840013709350),(390,128104446746709),(391,77380587633869427754893521),(406,15385134030717125541914),(408,1135011022027194523),(411,1044962114592628775),(413,124258908332187),(414,1153044656755081312),(415,76473782494107423305220253),(416,103915996954781),(418,139100905914525),(424,77380661434356521609183406),(434,4648863265240792809516),(436,140200551833772),(437,9445881522747860590773),(442,71335183677961894102401192),(443,436900847075852317),(444,9408979020804653916343),(460,139102516584605),(466,1468220762757849127),(473,89464680079540369936924708),(475,5132024103121443089840328007811204),(476,224306412503116),(484,32946549363266367393218604),(492,594278926303732231058777817224),(496,140204712763580),(504,4095636590559383044100),(505,2324537475457372700676),(507,2287643989510319243286),(517,257506036793998641153001570312),(526,101553901355195060925857825),(530,77380144799411770892746909),(542,8191340761509778399382),(544,107598235323386772274356229),(547,38388006967746290587664416),(554,7707625167042290613445145177653268),(561,1153060607123431581),(567,1139503622913712213),(572,1153061709319430239),(584,13577312604388730871825),(585,1531276106215890964),(586,1720444885033271343),(587,9408884439714383716527),(588,77380587633836983369572437),(589,9371954918370892693659),(590,571987392802979860),(591,1148538865957093533),(597,77380587534781986460991645),(609,222105577119788),(611,97020982920441166886633492),(615,9445872508950931685533),(616,123155503571029),(617,123709890871453),(620,121510330744989),(622,345768926333089107307091574263359904342101),(623,33249260523574189116170278),(624,123151141478425),(625,572025878327312416),(626,572025878327255072),(636,1837537923642941517),(637,1400667318371532822),(640,34156250045217882449068076),(644,139102919516317),(647,3712121695556600205401033850167304),(653,38388006967742993730805780),(654,7139687984254186004068029924999200),(659,85772108308513),(668,9445872513898734010525),(672,4612068869479248314397),(673,9445881522749269926045),(674,257522661221316976361771155481),(677,127008961830981),(679,2287612460463764455441),(681,436900846270545937),(683,779215654804922503),(692,9335061408230153052245),(693,100617461899285),(697,1387137825644060713),(698,8560320698774472663204),(699,5111761501465225093726588064071848),(712,1040457421158785193),(730,7383678546518012167724833513504809),(731,34155880885129485700243476),(735,1139543212782469326),(736,7010469897273833840782),(737,140204712902846),(744,1031424932129742981),(750,9445881522747860566197),(751,8523413693229625057431),(753,38387490413869084560539692),(754,436900847075852320),(764,9408965499558397722799),(769,12987016787981905371153),(770,77077913344508114605703313),(775,591805464999363113123472277638),(777,15680241429891399680048),(779,127005875339414),(780,1008892084880678937),(782,1143983031003308064),(784,562996686088282132),(788,5152328797761643523430703074508974),(789,77380661380312226703474833),(797,9445872513899338244253),(801,1022438075987951764),(812,8377088290750082539626954920484946),(813,508960090515554321),(819,1017933926738911410),(823,111225344864159682556985361),(826,1544804499364626494),(829,1441214009675595793),(830,111225787599528250737033264),(839,846776247426293908),(843,1148550411231920273),(845,56830784619348350871457587738250985476),(846,9482775003198496850098),(847,436899746758918176),(854,1153061709319626942),(868,34156213174254881670037540),(870,216055242866692),(872,562996686222671901),(873,1744982),(874,213858904293420),(875,222652312633348),(876,3318039),(877,224851335888900),(878,77682782100701645718757512),(879,563017030140936221),(880,1126024165952250003),(881,213861052039244),(882,1715922041267961924),(883,11843318661460032880688),(884,815247201072816281),(885,216060075294796),(886,17531416839961858464342022),(889,3318025),(890,139100368904339),(891,2400525),(892,3318029),(895,3350799),(896,3481873),(897,27203967239144241109311494),(898,220458121805900),(899,9408884439712303276198),(900,13208337187768711176199),(901,1992356458997280194564),(902,6896247072203837765527830072967172),(903,77380587557302184090968212),(904,7748766888976957276835357435682910),(907,3449113),(909,3514649),(910,3547417),(911,3219739),(913,3416349),(914,227806659927749071908561387532),(915,3514653),(916,3547421),(917,421966752096624259329823143097241952206852),(918,16980435056),(919,15571099774),(920,127005875388551),(921,3252519),(922,30829305680793252013326340),(923,824256599484965011),(926,1265558230038773780),(927,3481897),(929,3547433),(930,222657145061452),(931,841837311419579198601721118740),(932,704596),(933,222105241501740),(934,224854020571180),(935,1878068121400131634),(939,9335065910724698251285),(940,267426484283635801780595769380),(943,1040432131183100036),(944,1148548762434330850),(946,2810165),(949,3547447),(951,1148517422460141725),(952,1040435979809554582),(958,3547457),(959,3252549),(961,3219781),(962,3252551),(963,1040457420286345351),(964,3318085),(967,3318087),(970,3318109),(971,1441256890628964377),(972,9335097462319832473764),(973,15385052987364913618985),(974,9335092936727086932146),(978,8412530547011919970441),(981,2793793),(984,3481957),(986,314470925933356879279032803369),(988,3449175),(990,3514711),(992,1783494178157273166),(993,1445724206037114900),(994,17114325164),(995,4649011904371877331020),(996,563012082606710825),(997,14020912673430140526628),(1000,9663946777),(1002,175924612169745),(1003,8560329705973257527465),(1005,849282180840613479260470698078),(1006,38388006882169101574660118),(1007,11400551742402673942569),(1008,732915818180908979387086700552),(1009,3449189),(1011,13134568225872583925796),(1013,1711436586065731685),(1015,3449191),(1016,3481959),(1018,125732122554547016065908743),(1021,216190375977730068),(1022,1085497268072390820),(1024,13540018245290564829188),(1025,227807264501402406704572997652),(1028,3481969),(1029,9445872513899875238061),(1030,9408979014753715658920),(1033,9445881521099398283436),(1034,1148555905836744852),(1035,1148518522240204950),(1037,8264843990133075779605),(1038,38386863152510234679238678),(1039,15680218908594258329636),(1041,175925081907225),(1042,9445881522747860230239),(1047,13134568226422339821604),(1048,138000857333908),(1058,279252317310844960),(1065,810733705034899477),(1071,1076464776828543126),(1075,9445746397716005126301),(1082,1153053461439086760),(1094,59243416400319521383055493),(1096,105015844151461),(1098,70125593671962976278880422),(1099,100617260753062),(1102,8560320698774942154901),(1125,1035945576267300947),(1127,14020088513050473963612),(1136,4169459613798484394001),(1137,815247201408360596),(1141,12618036870511105556559),(1143,141304357945456),(1144,2892057),(1145,99517413433477),(1146,104465887043734),(1147,846776247090651269),(1148,1720444885033271358),(1149,1540282755446382614),(1150,1878069770868924493),(1151,1720444882952806462),(1152,3416421),(1153,279807698323500494243930701892),(1154,28412966809682178847457288),(1155,1387155418031472665),(1156,1387155418165714969),(1157,3383639),(1158,3383607),(1159,2547993),(1160,3416445),(1161,4612172460519632535584),(1162,37783433354953239219109920),(1163,37783433323428041827393568),(1164,33854018585804027250196524),(1166,1071984270166614182),(1167,10330568524683647590420),(1168,14093884496544566927422),(1169,1265563178176782358),(1170,1265563178176757782),(1171,1860056471401062422),(1172,38388006882169101574660121),(1173,103374521194786396806758420),(1174,959353042293014660),(1175,1153061709319864540),(1176,12544348973408069525524),(1177,76775312905161943320674454),(1178,6382978816356022435886),(1179,3383679),(1180,3137917),(1181,10268893316),(1182,309521886228302930912586989648),(1183,1387137825643929625),(1184,1387154318519672857),(1185,140204713017564),(1186,13208364209916567396422),(1187,1253460),(1188,688152),(1189,1253472),(1190,786456),(1191,2892061),(1194,13208364209916567248966),(1196,29319919527919614859411478),(1197,38387896273767753061204000),(1198,15053115173532311601228),(1203,140200014823574),(1204,140200014921878),(1205,3416405),(1206,17181761705),(1207,6567725519855788933144),(1208,29319919527919614859722784),(1209,3514721),(1210,2892097),(1212,20737146928),(1213,3449173),(1214,115465033918161135642271766),(1215,1153061709319864508),(1216,6937351691901245574968838457573383),(1217,12544348967910376710169),(1218,3137857),(1219,10846928735012546469897),(1220,2629943),(1221,4685720720192743718944),(1223,3416373),(1224,8892267488468502978696),(1225,626467786025566774630070681732),(1226,1860020734655873062),(1227,11363577185613537116185),(1228,17249050750),(1229,2433305),(1230,14130714927699797540944),(1231,9335137994716076212392),(1232,1855536379099480096),(1233,3320765255823988736044),(1234,103366241001619),(1235,117110606307475),(1236,117110136283270),(1237,15237582613719651237950),(1239,9445872506201682968733),(1240,9445872513898734067869),(1241,9445872497403912134830),(1242,70126220933327874010955926),(1243,154484940881940),(1244,125359425880088),(1245,77077581330138582339649705),(1246,25692699239112873404039188),(1248,1253462),(1249,1030089729150913121982588534788),(1250,257522057164249056065618214932),(1251,29319845709414273399390228),(1252,8781695141206178586793),(1253,1139510223473713300),(1255,210560637861920),(1256,20737032224),(1257,3514709),(1258,17114833128),(1259,626473226597592430477972045996),(1260,3383655),(1261,4685909893919564873760),(1262,999917328065290406),(1263,139103053660317),(1264,1878047778421514260),(1265,14093884496544566927454),(1267,115465033918152339079282710),(1268,85838345315523856779345932),(1270,12544348966810663755796),(1272,72845455265533976401526924),(1273,3210012722242485747737),(1274,1860016886029533206),(1275,3121461),(1276,14967038078),(1277,3121509),(1278,117107988676660),(1279,4169419053360532946964),(1281,176475173437460),(1282,1843224),(1283,3121463),(1284,1144046262788145329),(1286,13245334269153927553118),(1287,255044968012293734397450125334),(1288,3121473),(1289,38388006895683750760792096),(1290,2531625),(1292,16175128801),(1293,571987392802979862),(1294,70126147164364328347664516),(1297,127008962560166),(1298,169330361147412),(1299,33854018585810625662386222),(1300,314470623997072400450039939135),(1301,10921215642752396894246),(1303,1724930340168548422),(1304,1153061709319880926),(1305,3137847),(1307,3320765255821304053764),(1308,154484940767252),(1309,76171182117838041390874820),(1310,76171182140357687318487176),(1311,103366375415941),(1312,79172421296209),(1313,3449129),(1314,139100905971886),(1315,76471236595698683505442950),(1316,968374535333134468),(1318,26297272838392927807021076),(1319,79167588868105),(1320,210565000568924),(1321,194072191909980),(1322,4612235510914415722528),(1323,815235655193903236),(1324,623994323909329235074650570885),(1325,100615448477828),(1326,169328482099236),(1327,100061396803607),(1328,100617461989524),(1329,12618144956902162448454),(1330,1585320401323032593),(1331,154485544845344),(1332,563009333223620640),(1333,99517816225964),(1334,1441221703438303264),(1335,9335097462319832735908),(1336,11363577184513824161817),(1337,886458763938104537795170590758),(1339,76774980719648480066453646),(1340,563012082002665504),(1341,100617461874836),(1342,99516339626118),(1343,1126024165750956215),(1345,103366241173525),(1346,3121495),(1347,1153061709118447806),(1348,4685968444013389733913),(1350,8117553768722064375948),(1352,4686035998007800537158),(1354,4612235508165166907412),(1355,1139534965237235890),(1357,436900847075967008),(1359,563017030140674077),(1360,4686035991410394767380),(1361,279252317310812180),(1362,4612235510914550038560),(1363,9445818464106941382829),(1364,38386973855493775927328800),(1365,2531609),(1366,257522661627167870579594543126),(1367,25568870432),(1368,102266461036689),(1369,140204578291884),(1370,563017030878871584),(1371,563017030878756896),(1372,140200551760044),(1373,1855536379099578400),(1374,1026924081684324520),(1375,106389641590200916993515552),(1376,1711436586065731629),(1377,21476286496),(1378,945901042652929931547968520241),(1379,109413689344135),(1380,70126220951332925597876358),(1381,1585329197751713809),(1382,1873612350461542432),(1383,3121493),(1384,14021056788618216644628),(1385,1144046262788087982),(1386,218254266122244),(1387,77682892794679635771465878),(1388,563000536660877332),(1389,1873515038850056200),(1391,31131979875570177766735876),(1393,131956697178221),(1395,16980443262),(1396,584377824689863841435209760933),(1397,563000536660877337),(1398,8781695141208258961583),(1399,279807698323500495343442067494),(1402,15385147574503235821645),(1403,4685909891718528237593),(1404,127004800630824),(1405,855784546192687254),(1406,990909030103941189),(1407,103366375415972),(1408,98961750958101),(1409,1535796200598241372),(1410,1540298698834763798),(1411,99517815898244),(1412,1157563658807279743),(1414,76472675441732034132869265),(1415,3547445),(1417,1031424932129906845),(1418,34155954870289456265691158),(1419,309514329408786528776199782420),(1420,896316943107244164),(1422,563003285439946777),(1423,217707194990636),(1425,37783433354950489835978772),(1426,15200680126069894455316),(1427,4612172457770383466516),(1428,187475122028636),(1429,9408979020254293754028),(1430,7708197100478707265419444872773700),(1431,217709342736460),(1433,176480005750876),(1434,99517749108884),(1435,208915598639187),(1436,1878069770264944708),(1438,4169450606599229636625),(1439,309510702520422038815782387732),(1440,85767611424789),(1441,31132127499066211769253910),(1443,12987079838376353505309),(1444,12987070831177568067609),(1445,8412224233509258264596),(1446,26297162157928486757777430),(1447,846811137941312940441556729943),(1448,1148555359906676919),(1449,208915598639155),(1450,10330415389651463372805),(1451,27808430166941764950343700),(1452,117657945514069),(1453,21476401184),(1454,10330424401798990340103),(1455,113263389155483),(1456,2629913),(1458,1040435979809603759),(1459,27649359904),(1460,1153061709319880894),(1461,12618144956902162473030),(1462,945824577910313307724025806892),(1463,175929444081696),(1464,117656267792479),(1465,1139532216055480524),(1466,139103053717710),(1467,103366240837765),(1468,9445872513900143747260),(1469,108312969494662),(1470,8560320698775009263749),(1471,216190375977730056),(1472,11843025890646184722440),(1473,37783433354950489835978820),(1474,1153061708313157822),(1475,62870636653085369849487502),(1476,124807187701924),(1477,1878069770264682516),(1478,27917795360),(1479,124806717800596),(1480,1044931881580167208),(1481,1955580069388444942356),(1482,1040432131183132807),(1483,29319919505397767626555414),(1484,72845455256526777146785932),(1485,1135011021691650204),(1486,1031423832416747653),(1487,131403921899695),(1489,100617462079638),(1490,4685968442362444513312),(1491,3023169),(1492,13208364209916567396390),(1493,8560329705973257527431),(1494,131951059410985),(1496,37783101318059662709833774),(1497,208915733127260),(1498,9445881522745175892149),(1499,4686035992510107721753),(1500,6494006103054195196039),(1501,954848893111279751),(1502,104465887043719),(1505,9445881516150320775340),(1506,93701196901639459355156502),(1507,37783101318059662709923844),(1509,140200014921881),(1510,140200014946457),(1511,1153061707238981804),(1512,9445872497403912110252),(1513,125355601207437),(1514,103366241173637),(1515,1747442840008957956),(1516,4612194980717127868448),(1517,6937351691901245574964989965533191),(1518,3136320334185749331972),(1519,623994323909329235074583462020),(1520,27808430103891370167140360),(1521,29319919527918515347783700),(1524,1080994217999302821),(1525,77380661420845722727334094),(1526,123622995615113317506555912),(1527,1153061709319749822),(1529,77380587534779238151790760),(1530,1787959290313760772),(1531,1837530776884428881),(1532,8412562074958963245224),(1533,10330320812410021150725),(1534,13208364209366676987945),(1535,1761364),(1536,77380661434356521609445582),(1538,1720444885033402462),(1539,12544348966810663755801),(1540,9445881522748665798861),(1541,1396163717401862163),(1542,1396149973036507155),(1543,12987079838376621506589),(1544,12987079838376621940768),(1545,1153061709319692478),(1546,314466089898014508338383159316),(1547,1148540514956067020),(1549,8191322747111268819079),(1550,1026918033095172228),(1553,29058531360),(1554,108202698242202934377373737),(1555,7674638264415596716172),(1556,1823973793681547270),(1557,13208440776058035019846),(1560,11437229051169969717255),(1561,53199119357155448965939336),(1563,12987016787981905797152),(1564,13023973324872827199510),(1565,12987070831176964505632),(1566,1711437685778686053),(1567,1153061708514443436),(1568,8892267488468502978700),(1569,208915598639163),(1570,118209782145156),(1572,4132476041012858945552),(1573,564568668108900889777277214868),(1574,29058646048),(1575,1153060607526084765),(1576,3099395315889445421062),(1577,1148557009375576286),(1578,1153061709319749815),(1579,1153061709118578863),(1581,1396146124343336982),(1582,9408979013654204031144),(1583,15385147564608570695757),(1584,114861087508177387602452557),(1585,10330559509787811454981),(1586,841829755485587614731245502468),(1587,886471457437845056170932953120),(1588,1153061709319692471),(1589,1135029716073300092),(1590,13134568226422474448964),(1591,127005875388591),(1593,2515249074903823188992562502352900),(1594,77380587498732848476881044),(1595,945824576877196547209141010476),(1596,881516070503235683983752314957),(1598,1153060609606778989),(1599,115465402853049207104331808),(1600,279245718563225617),(1602,114861087508179586827198532),(1603,1002816058141308189688016814086),(1604,14020966716625668907040),(1605,89464348029139843910148101),(1606,1391629878721429524),(1608,115465402853036562720612384),(1610,14610325754071686414352),(1611,1720444884026376251),(1612,98967322140813),(1613,77380587633869974691815598),(1614,9408979020803647176885),(1615,222105241526313),(1616,8892375605650314944687),(1617,1148557009375109293),(1618,572024229194088480),(1619,959366238379032733),(1620,33853944789819434383802372),(1621,1783495277937418316),(1622,1531276106215891012),(1623,279240770760917012),(1624,4686035998008270356512),(1625,1860056472475123774),(1626,2140043011473245519876),(1627,1148550411634589793),(1629,1396172513025081391),(1630,37783101295547713229389892),(1631,37783433336941040001228877),(1632,421967249968925371922678417641454482661380),(1633,2941239),(1635,77380661380303427724550301),(1636,1824027674583752780),(1637,13208337187768711651407),(1638,7674638256168252850309),(1639,175924880547857),(1640,8892375605650314879142),(1641,12544240884268098854917),(1643,33853944789819433645621292),(1646,9445872513900143747292),(1647,9371986438618401284246),(1650,15680241429891131244592),(1651,37782510954692559136620573),(1652,131404995559591),(1656,279807698175895011507852148768),(1657,4685864854622742945817),(1658,37782510954696409709019158),(1659,3689691126247949647876),(1660,8412530547011919970436),(1661,62870636653085369849487496),(1663,8892375604550803300525),(1664,17181843687),(1665,1071984270166999137),(1667,17181843685),(1668,17114734821),(1669,5903665252851260727429),(1670,129757876101316),(1672,6457112614906776092808),(1673,100615448576132),(1674,12282159236),(1675,1040457421293019271),(1676,16980517093),(1677,8486358058452854882472),(1678,130857387728993),(1679,17181761765),(1682,8265136760400524206236),(1684,314470019275912684101796749334),(1685,1031423832416821381),(1688,13134590746619634556964),(1689,29319919527921814218211350),(1690,4612122917624860639254),(1691,12617964804669589348377),(1692,1126026915805282482),(1693,169328482099220),(1695,12986944727638283100185),(1697,10330415389651731947542),(1698,1261061223655587860),(1699,12544222866020157857817),(1700,12655038445049581330454),(1703,9445881516150320775343),(1705,16980517033),(1706,7464238729189706391120265895051312),(1707,9445881521099398504670),(1709,1067452079008948356),(1711,8449599694789078581381),(1712,1153061708313141438),(1713,1153061708514320574),(1715,140204713058479),(1716,2924853),(1718,4501446951832146821140),(1719,761192459732680849),(1720,11843246591219194896409),(1721,9482774998797564321942),(1722,279253416822439958),(1724,1720444884832075831),(1725,9335137996365948010660),(1726,1396185707164614678),(1727,1396185707164639254),(1729,1616862088905768998),(1730,8191322758109539254407),(1731,175926021431321),(1732,5111761501465224958596606862622853),(1734,1261023840260243476),(1736,1153061706366836926),(1737,1400686560898859058),(1738,11437553330685045284889),(1739,1135039063399170237),(1741,13577312605488242360361),(1743,77682818994189795419660457),(1744,38387453493361538668937248),(1745,72845344589573134576918664),(1746,1062977070777794597),(1747,175928370511901),(1748,8560329682331811217544),(1749,11807069268883231588400),(1750,1148557009375502556),(1751,126457663250599),(1752,1040432131183288470),(1753,16980517095),(1756,8560320698775009263765),(1758,15237433991081509568534),(1759,9408924944619749482641),(1760,6287802009404685512048074960191492),(1762,1837528577726980174),(1764,1040457421293019305),(1765,959367338091905181),(1767,1878069770600489028),(1769,15237433991081979469849),(1770,9445872513898734149806),(1771,93089243672388033121927172),(1772,15385147558008279416877),(1773,39881687938962269401209586782362058898),(1775,4612235510914549547037),(1777,10330361346455935025169),(1778,9335097462319832539309),(1779,1153061709319692351),(1780,1400689311288770615),(1781,17114734824),(1783,17114661089),(1784,14093884498193632993367),(1787,8523413693228685508742),(1788,140202699505868),(1789,140203907670242),(1791,633901773084879993742078394536),(1792,131957302001805),(1793,12987016787981436035104),(1794,1062976521022185685),(1795,307037240588872628475169177628),(1796,7748752081750438496603893685411872),(1797,17114734823),(1800,1837521980522930254),(1801,83572547723273),(1804,28412966877236173258014740),(1807,9445872508950931742893),(1808,12617996332616565071891),(1812,1396163716931960851),(1813,13503584176538181550119),(1814,84122774061188),(1815,37783101313563211451826212),(1816,131947905556497),(1817,140204713033950),(1819,103366375415956),(1821,1720444884026613847),(1822,3763487110841554223108),(1823,38386900045993434027507756),(1824,29058646064),(1825,4612235519711112577072),(1826,1387155418434150425),(1828,123709689569425),(1830,1585320401457225760),(1831,14294892568),(1833,5772050456),(1834,1157541660789178452),(1835,191870819483724),(1836,176475173437476),(1837,277325772619590373231051546670),(1838,8781695141205171814550),(1839,3136225744847934586905),(1840,1035927981732978822),(1846,1819630175009447968),(1848,1072180899670766655730818007062),(1849,11363649242107862130708),(1850,1044931881915957381),(1851,1153060608667254963),(1852,103915929854108),(1853,8560329705974398263431),(1855,1783478785128718412),(1858,9408965508355497320620),(1859,11437373172956055117849),(1860,3763541157889266212870),(1861,11437445230550093045801),(1862,14093884498193834369086),(1863,38388006967746293205024816),(1866,15237433991081509568537),(1867,103367843486942513972305945),(1868,116561924366485),(1869,103374594950219900188172295),(1871,12617996332616565317651),(1872,67103426624814251550908551),(1873,38387896242242555199545369),(1874,123708884181126),(1876,4685909891720541560854),(1877,31131795439656287464644612),(1879,1441205211233648665),(1880,1711436585126027349),(1881,1153061709118447799),(1884,34155475169369098174210094),(1885,4686036006804967055413),(1886,1531274456680013892),(1887,1616862093603905637),(1888,4686035996358532849689),(1889,314473646385412919117069566022),(1890,1387164214124494889),(1891,4686036006804967112752),(1892,169328750534692),(1893,1396149973305188390),(1894,14093884496543895789647),(1895,1819630175210774560),(1896,10920940921525658525704),(1897,119996218021148796307800068),(1898,210015244632123),(1900,143617668984422448746939432964),(1901,13577312604388730732585),(1902,175929444253737),(1904,123323420671532149682978848),(1905,1842020078028251140),(1906,208915598770235),(1907,279803768650400363507559546924),(1908,14093884498193834369118),(1910,175928370511897),(1913,1787968085936906244),(1914,222109872152620),(1916,13208422760010325221414),(1919,116561924366473),(1920,15976758422209103831069),(1921,14647097629632178044934),(1922,10330568516986596392967),(1923,807226369962101599172454383657),(1924,13577312602189103489072),(1925,1012738319093439253095324467204),(1926,115465033918169381509677135),(1928,93997672215712058747043860),(1931,1711436586065633325),(1934,945862663279975253389777682526),(1935,1783457341564633129),(1936,841829452995864751357164568580),(1937,10920940892388331790341),(1941,1387164214124453908),(1942,1153061709319823535),(1943,140199880499254),(1944,13577312604388730724423),(1945,1387137825308483604),(1947,7305658333200229924999),(1953,1216014784571498502),(1954,77078245372382394145046678),(1955,119860458823823),(1956,7261375016351812373411957227986948),(1957,841829453254155232924540715084),(1958,14631403599),(1960,15237573608719084118071),(1961,3763563682484472832006),(1962,8191151602079091572878),(1966,235235811099388466403981189126),(1967,1085493419445690537),(1972,1153061708514443439),(1973,6936791016166615302278),(1976,702640708921819161),(1978,6235720156976914792464),(1980,3689754183243829649412),(1981,1148544913740521641),(1985,98966516178965),(1989,6494042131851214160008),(1990,10330320810210796642311),(1991,1031427681043259561),(1992,12819292332),(1994,17114587340),(1996,9445872513898734067886),(1997,6678405983748827086872),(2004,14093884496544566591535),(2005,126034354081518715711144013),(2007,1387168612171005997),(2008,83568588398613),(2012,105015642824869),(2015,100617461899412),(2018,77380661434362018496241847),(2020,13023910283276955811888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753221 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22cc1058589040d 0x196c42081c9042a 0x207408c835d116a 0x13c4232889906ba) (w 0x22e413980c510fe 0x134404f8569115e 0x2d0442b40c5819a 0x85635a8824840f)) (q (w 0x326a139c3431579 0x9cc35a865d1ace 0x25fc13f83088ad3 0x16847968a4504ce) (w 0x9ce32682730ad2 0x17722b4c0d90d6a 0xaec1bb45dd8d6a 0x13a424c88b510d6))) (q (q (w 0x3424387834b0bba 0x33406c864d0ad2 0x31435a809f0cba 0xb3c33d437790fe) (w 0x17e2167c1c10832 0xc1a24cc51306e6 0x36f416a87391456 0x36413942198432)) (q (w 0x31404f86b5019a 0x1ad468f880c84e7 0x163c2f987608ad3 0x85410c45dd8a76) (w 0x177446a820b0b12 0xd2c627863b0782 0x10cc42e881b0246 0x227c35a865d01b2)))) (q (q (q (w 0x252c68488d70576 0x33404f82730ad2 0x3160628377110a 0x13541a58c4b18e9) (w 0x121c10342158d86 0x31406680d9042a 0x10842994215813e 0x63c04785328433)) (q (w 0x17141e081c70a06 0x31d434581f703f6 0x1b0c26a834b189e 0x31406680d9040e) (w 0x3142438215013e 0x27e7aa8a76811f 0x1dca062cef91241 0x260210aceaf1ba6))) (q (q (w 0x1ddc486890b0e2e 0x2c0442b42738ee6 0xe8c3854377819a 0x95c1738ab089ab) (w 0x11bc0474569863e 0x23c186864c8be3 0xc3426e88988bf3 0x23c22584651f06)) (q (w 0x17c434680cd06ee 0x70c08c8f7489bb 0x22d42788ea90cb6 0xd7406c88af1f06) (w 0x17c42fc86c109ba 0x121c1bb808f019a 0x6cc34c437786ee 0x25645548937024e))))) (q (q (q (q (w 0x2d1c0dc84b30f9a 0x25443580f101c2 0x22d42c288b300da 0x22c444c835d0146) (w 0x2842b5803309e2 0x119418688af08de 0x23c17684330896 0x13441bb80cd01b2)) (q (w 0x3343ab8a0480db 0x1d32036c06d06ee 0x1a3a047c2b70562 0x19141904095948a) (w 0x14ec57487fc8143 0xc9c1aa8698819b 0x15fc2c086450ba6 0x298c234839b0232))) (q (q (w 0xc36278890b126e 0x79a1bbca4517a1 0x31fc51441e784ba 0x20e472688ff0d26) (w 0x22ba12ec6310fb2 0x1346455846f8906 0x13760ed898f05f5 0x3aba2b5c92502a5)) (q (w 0x323417b44c7898e 0x2db217bc2db023a 0x274479945f198fe 0xbdc26386d71dea) (w 0x19403084f1037e 0x10ec08e856a898f 0x1b5c77a80b28ad7 0x18403284c703aa)))) (q (q (q (w 0x6fc278856b0576 0xbec0f18dd68167 0x3bd40e545f99e56 0x1dcc0d989aa8c6f) (w 0x13c40df8eaf174a 0x19860df8b4a8cb7 0x1a2e447887f116a 0x1a2c347c06d09a1)) (q (w 0x1472345c8571b66 0x24dc3ec8f331c76 0x1c54389871d131e 0x2e940ac835906be) (w 0x1222059c4f10166 0x14762dc899f1c0a 0x2ce15d81bf0165 0xbec7ca81d314dd))) (q (q (w 0xe0c3ba898f18aa 0x226405988b90d6a 0x174c28e88b50576 0x119428b81bf1a3a) (w 0x1b4268858f0a76 0x215c447887f0d16 0x1a2e7e485228a3b 0x54a348c4dd15b5)) (q (w 0x202c49746cb91e2 0x1b445546cf8cba 0x66c72480ba8de3 0xfe4060419b82e2) (w 0x24ca1fcc09d035a 0x25b437ec2231ae6 0x1c3e23281190e17 0x1484278899912d9)))))) (q (q (q (q (q (w 0x1c3c0a9871d0fb2 0x802387c4a1037e 0x8061288e7504fe 0x54c38d877b1d5d) (w 0x80413c8f908eaf 0x191429d8689063e 0x165c37e85df0c7a 0x1c3c4b6822308ca)) (q (w 0xa6c13342018a3a 0x191418f832f0537 0x1bf412885df04ee 0x74c4b682230b2e) (w 0x1474232820105f6 0x1bf408c8d448403 0x1d7438d896d08ca 0x1b4268851d0402))) (q (q (w 0x25b2100c899111e 0xadc77a44d18d86 0x160448e8b4e8a3b 0x23fc34983550ba6) (w 0x242c278830d0c62 0x7ac6d4430d926e 0x4fc09c800f1f22 0x20c0e3819a8e1f)) (q (w 0xdf428e83828337 0x215a3b6c6d70a3b 0xb6417a42018402 0x36f419b897c8f23) (w 0x9ac1c143379d2e 0x3514347479f85f6 0xb5c4db82010246 0x24dc19b42018402)))) (q (q (q (w 0xcde27881231216 0x22aa100c201111d 0x80442b468f8906 0x1b5c39980048403) (w 0x136c29c47a7963e 0x1eb6073886a8a73 0x1db23f2c38f0781 0x374075814f00c2)) (q (w 0x201e111830c8ffb 0x5243b645958b2a 0x1db606e80eb0242 0xfc2405c0570649) (w 0x55c236897d00c2 0x666090819887e3 0x1cae0ed81d50e55 0x201e434880710e1))) (q (q (w 0x190c18f802b0e1d 0x345409f8df70c8a 0x227c32686fd0446 0x1bf62cb848308ca) (w 0xe6c2e98af90b01 0x1bf4278846d12fa 0x24dc48585970466 0x46438588988dfb)) (q (w 0x1bf606c84650dfa 0x191402e870f063d 0x1c2c0df85df02ae 0x4642cb84650446) (w 0x1c4c23788990e16 0x1bf610084650dfa 0x6fc40384f11575 0x1bf425084db10e2))))) (q (q (q (q (w 0x165c10080e70906 0x15a415587968dfb 0x2b2c02e884304ae 0x1dcc38987cd02ae) (w 0xc3408c84f1037e 0x88c3858e55117a 0x1bf444d864d09a2 0x165c036866b08ca)) (q (w 0x15a615d8b7e89a3 0x1c743bd825d0ffa 0x3ac0df83f10e36 0x11a421c893701ba) (w 0x22c212ec90b09e2 0x1bf645a83f18b16 0x9762b1825d10fd 0x1ddc3cbca431da1))) (q (q (w 0x22c43b686d71dea 0x3ac2c1858f0cb6 0xaec0a5812101ba 0x1bf43cb88b0900f) (w 0x136c19f8ef50eee 0x21ac32d876d0dae 0x201c186805b044e 0x37407580e70576)) (q (w 0x52c09084f1126e 0x16e12e887f116a 0x55c45a87fd10fd 0x16c3898773037e) (w 0x2c3413086168297 0x1db443b884d038a 0x148429184a11c62 0x1f340a581190292)))) (q (q (q (w 0x39c06c805b0ee6 0x1344100889909e2 0x90a02dcdb308de 0x16c378414983aa) (w 0x352451989e680b7 0x11bc278835d1afe 0x16e378805b0246 0xe0c1be8359193d)) (q (w 0x16e02d888e8297 0x22e212ec2d70e55 0x3cb429c430d80b6 0x144c71944d18cba) (w 0x1ad426887ac8cb7 0x150a186c201061a 0x231c43686b50cba 0x39c02d806d061a))) (q (q (w 0x806447805b8402 0x215a186c43908d1 0x10ec74f42018402 0xaec15e883e89a3) (w 0x1cae0938c308a87 0x1db60ed882f1d89 0x13743cd80d915f9 0x92c50a82fa8f2f)) (q (w 0x1ff64bc8ec48f5b 0x3142403c2d71d89 0x34ea406c2fb05b6 0x20660a988119556) (w 0x48c0db80e71725 0x242c495481b85ae 0x54c38a8713131e 0x3362c680cc903b))))))) (q (q (q (q (q (q (w 0xfe40d2849b0359 0x358c6fc43f98136 0x302432e8dd50b86 0x17bc32d449b9ace) (w 0x207224dc49b16ea 0x18e4531458d81ce 0xb540d08e768cb7 0x28e40ac41a1864e)) (q (w 0x3372412c0e7103b 0x17ac22e87e50cbe 0x11762dc8d1d1a1a 0x2d3418a863505fd) (w 0x328c32e881285ff 0x18e417f46359812 0x330c5fe42ff8a8a 0x38cc1aa85d3062e))) (q (q (w 0x1a122a2c20b0b86 0x197e184864117d2 0x3da2409cd6905f5 0x48c40c483f8a26) (w 0xbfe09182fe9033 0xbf474348498416 0x212e796837685fb 0x20960da81db1049)) (q (w 0x92a434c8130fcd 0x22ca438cbad1c26 0xdda442c8b50b12 0xeec1cb43779c3e) (w 0x1f7c40348a99326 0x358c41f8ab88fbf 0x20fe1568380900f 0x234e614856b190d)))) (q (q (q (w 0x31ca41fc35f107d 0x6dc48f40e581ca 0x1474607874491ab 0x18c432c48d79c9a) (w 0x18fc63e465993c6 0x1db648087970eda 0xe0c1be82b70985 0x236672b84c48f2f)) (q (w 0x76c762880d0f35 0x23b60378164901b 0x2fea478c0651dc5 0x1945aa48ff80ca) (w 0x175c1ce89449237 0x242c70485229243 0x108c1e04925926e 0x1b6c21d846a9257))) (q (q (w 0x107428f492f9dc6 0x1ee4531441d8a42 0x24ce63f83e9106a 0xfe24a8c2b30705) (w 0x10c46af4953858a 0x14842538bf692af 0x175471d495f8a46 0x258e797888e92c3)) (q (w 0xf024b2c7450f2d 0x48c6a1496d9ac6 0x3ac06e86da92ef 0x196649b865892f3) (w 0x10b41eb83d50ab1 0x36f42b3846c931b 0xd6456f49939216 0x127e21f849e9333))))) (q (q (q (q (w 0x267e09083a308d9 0x1e5a4d5c43b1c41 0x26b60da8d8d1852 0x26b20f3c2d903cd) (w 0x6d443549819302 0x26de0da891e935b 0x223c45c835d0fbd 0x1f7e45988b110fe)) (q (w 0x223c45c87b51169 0x1b0445988af10fe 0x126c2d047b58d6a 0x1ed63da87df13aa) (w 0x1cec3b6c98f0ed9 0x1c5448085b48fbf 0x16d65bf81570566 0x68410187df048d))) (q (q (w 0x1fe41b685b50232 0x19ac06e80eb0db6 0x6fc2c381db0a6e 0x1a44412886b09b6) (w 0x209443584db099e 0x3a0d0c601037e 0x4e409f85b58106 0x71404d83f90172)) (q (w 0x136c26782c506da 0x18da162c0e710d6 0x131c17b82b30dae 0x1740328e13058a) (w 0x6fc0ed84650342 0x22bc45c84f110ae 0x1841d189048343 0x13c40d082c58242)))) (q (q (q (w 0x215c0df849b1172 0x136c3b641a1915e 0x39c1c1886b0eea 0xaec0df88b10cc2) (w 0x3ac2d4899887f3 0x1b245d284df01ba 0xfe445a40b38166 0x161c3da88990342)) (q (w 0x215c458887f1166 0x2ca0d0c8af090a 0x22d427885d50576 0x68435a86c11172) (w 0x21fc42b81db037e 0x121445988af1162 0xdda059c483111e 0x6865d18a7b08be))) (q (q (w 0x2c121bbc77b12c9 0x13c40918ea31a92 0x39341ac89a287f3 0x279c768883f181e) (w 0x24dc39f877b0fb2 0x1c6438d871d1216 0x24140ab839d0e26 0x126e27881b70b0e)) (q (w 0x279c263c3591d9d 0x1c74485893711a6 0x137e3ec87cd0efa 0x393462483ed1a51) (w 0x19c26f8c0f0a46 0x68408c849b00c2 0x22e427883f91132 0x161c29b86010c6a)))))) (q (q (q (q (q (w 0x21ac0db887f1162 0x22bc242885708c6 0x68645980b310ea 0x21ac3b987cd11ad) (w 0x1a2c20783990cb2 0x215c57b81bf1132 0x13c42ea84850576 0x1ad436088b9116a)) (q (w 0x22c443f85870342 0x120c05988b3115e 0x6863608d010167 0x85224dc6cf1095) (w 0x1ab4518835509d2 0x132c26b83c10be6 0x317415d88990936 0x21fc42b88b9116a))) (q (q (w 0x22bc05982010342 0x6e40e0883c842b 0x85624282148997 0x137e05984850401) (w 0xaec42b8af71131 0x121443f8635916a 0x135c22f865e8cc3 0x1e7226bcbf31bfe)) (q (w 0x2cc26b866105c2 0x22bc0d0821509be 0x89c4d48a46842b 0x8041708bbd063e) (w 0x222c1ae887c89af 0x18d631a88b889bf 0x2cc1aa84d709be 0x137e31a887e89af)))) (q (q (q (w 0x25cc4d586db12bd 0x1843b9877b1216 0xaec2878eaf00ca 0x22e445a86fd09e2) (w 0x149c43f886b10ae 0xe6426b84df05c2 0x121435a80b30402 0x120c0d08215115e)) (q (w 0x68620085fa8167 0x193210ac1d10a65 0x193226bc5971ae6 0x137e48e83250d46) (w 0x1732287c1151739 0xf842aa827f06f2 0x19345da8aff031a 0x15564c2869486f3))) (q (q (w 0x11421d8c3b108f5 0x1b0422e4635944a 0x197e077815288bb 0x3b62330c1b71bbd) (w 0x20b45624691840a 0x12743aa8b0f126e 0x127632882d705ea 0x1c662d2858b0c21)) (q (w 0x17ac23b8ac7075d 0x1db62be857f0646 0x15f42bd80590459 0x156c13e837480b3) (w 0x9f6709887e845b 0x176e27985db0d31 0x3b40ac801908ad 0x1f3c4b587d90e3a))))) (q (q (q (q (w 0x127e266849e8f6b 0x1f7e0ab801502a5 0x1fe610983a305fd 0x1c5c60687df0db5) (w 0x20963b98777121a 0x55c0d1803f146d 0x303418b84ef0fbe 0x24346e9871712e6)) (q (w 0xdf43b987770ef6 0x2df20d1c1231a6a 0xee241ec1fb171e 0x645ee484b894a) (w 0x56422b8451007a 0x1042b8487582a6 0xabc1588c488083 0x15c63288e42855f))) (q (q (w 0x163c2ae487d86ba 0x1dc41538e5c9117 0x2ec23b8c261044e 0x3b1a469c6550ca6) (w 0x6ec3ea49998576 0x46406c8a7a9353 0x28f24dfc15702b2 0xf5431449cd8056)) (q (w 0xb5c17e43d58776 0x18a62868c1685fb 0x21f24e8c6b506a1 0x1adc5bc49e38576) (w 0x38c78149e58cba 0x18fc2f783b093cf 0x19a21d8c6af0d62 0xd8464b49eb877e)))) (q (q (q (w 0x15bc1d2856c93df 0x15be1aa8eec874b 0xa2240fc62f103d 0x78c4c78901105e) (w 0xa263b28d3683c7 0xe0a3b2c44d0ced 0x378a417c2bd0376 0x12a43394a018376)) (q (w 0x285616b8d749417 0x285e06f80ed0dad 0x15fc2bd82a30bf9 0x287e04381848547) (w 0x1144591881f0f5d 0x129427789a2903f 0x18c42354a21896a 0x28a62618380944b))) (q (q (w 0x28ae6058e8701f1 0xa2621982891211 0x284633b8a1116dd 0x24443e54a2d836a) (w 0x1f643e78b0f0f97 0x24445a98ec49467 0x7043ea4a35931e 0x1f2e4c787ca8fab)) (q (w 0x148c14583571441 0x28861c1837d0a4a 0x1600280d309a1 0x34e29b858718cd) (w 0x28e606e81db05ed 0x149251ec61b1a19 0x14dc3ac4a47896a 0xff405c47598416)))))))) (q (q (q (q (q (q (q (w 0x2aac0ab40b98186 0x15621fec12314ba 0x298e2cc8a4b8b76 0xeca537c1d314b9) (w 0x70c0c743b38576 0x29de31987ea94eb 0x1ec4587882905e6 0x2a062d28d310fd2)) (q (w 0x106a545ce751a29 0x184430a85ab1cfe 0x1e143ff87a30bce 0x8e41f78f070f1e) (w 0x38a4147846b0416 0x3e451589ab0876 0xa3e03280610246 0x11a42358f091e0d))) (q (q (w 0x4847c682be8bcf 0x1d2c12f86d70ea6 0x18561c1837d0516 0xcc60c38331031d) (w 0x22323ffc53b1115 0x3c043e7488b872a 0xf4467b4a2b8fb2 0x5f422b80c700c2)) (q (w 0x274c0a988ff02b2 0xf46074871b0e4e 0x24401883e30ac1 0x2461568eae8063) (w 0x2a3e41f8cc90e95 0x2e92549c4f11961 0x3b1a306cda10c1a 0x3afc6154a9986ba)))) (q (q (q (w 0x38a421d8d92953b 0x2e9c3084aa985be 0x2b4c72e4aab96de 0x36c255cc4770ee2) (w 0x1fbc5394abd8286 0x12f45164a738ed6 0x15741ee89cc945b 0x31b24e6c1f30ab6)) (q (w 0x147a562c5a50b0a 0x340a529c4b114a6 0x39c44104acb970a 0x35419d4add905a) (w 0xcee16e869081ab 0x1a5441c8a731069 0x2b8621483c094e7 0x1492494c4f11251))) (q (q (w 0x50c23d46cb8d96 0x68e0df81a295cb 0x20ba574c8eb1345 0xc6c23d482f92ea) (w 0x143462949758c8e 0x27bc4d1450d8bde 0xba409e832295e3 0x24b6088892c95e7)) (q (w 0x2fa266c4cd1519 0x198c5f54a8d812e 0x1f942dd83e495f3 0x2bf635b8c0887cb) (w 0x1abc6ea82a71461 0x5046c24a318cba 0x2c163288dde9603 0x3212239c4730d65))))) (q (q (q (q (w 0x17f2585c9011222 0x41c42b4b0d854e 0x1d12588c88f10d6 0x19cc27b8ef507a6) (w 0x38ec60286950ce2 0x1d545878937105a 0x13c44924b1b8ca2 0xcbc13b829a924b)) (q (w 0x9f613e81548537 0x224c42d80e710dd 0x252425886729127 0x2c8641989110ca2) (w 0xc9a591c0190715 0x2bb61138aed054e 0x2cc6170832f0605 0x33c59880d111e9))) (q (q (w 0x38dc06588f4819f 0x33c32483330672 0x2272067c2e10a76 0x156c14083070206) (w 0x14ec113826703ee 0x1cda068c0cf05c2 0xc1a068c0d105c2 0xa060fb855b0502)) (q (w 0xa04133813915d9 0xb8429d80cf01a2 0x7ec44e8b9c819f 0x7dc44e828081a3) (w 0x15fa39bc2e10a76 0xb8429d822b158e 0x14ec06880cf001e 0x292c1e040d185c2)))) (q (q (q (w 0xce4324843f0fca 0x15e41d78057064e 0x328467f826705c2 0x10fe2f580d10a76) (w 0x3a2bccb7d001d 0x15e62bc8a4b83f6 0x10fc2bf8b318456 0x10fe068853b019e)) (q (w 0x33c29d8b310af9 0x116c2ae4b3181a2 0xda432481f70502 0x2bb41938ad30d52) (w 0x15e4115857f00ae 0x34406782e10a76 0x346598843f1662 0xa0629d80cf0af1))) (q (q (w 0x173a21fc3ad1755 0x156c1e083430bd6 0xd45bd8393060e 0x15721a1c53b001e) (w 0x99c33383431496 0x15fc2bd82270e6e 0x10fc14080cf05c2 0x173a1a1c53b01a2)) (q (w 0x19241138cd10cfe 0xf04333844304ce 0x156c44e8393060e 0x1cdc00781fb0aba) (w 0x10fc14080cf05c2 0x3441a183a90a76 0x3462218a96819f 0x69e0b884ff034d)))))) (q (q (q (q (q (w 0xa0633483bf0bf9 0x1f8209bc1371729 0x216a1a1c2e103a6 0x22b21d4c85900da) (w 0x1b4441444380da 0x163c067445b9102 0x19243548326819f 0x1b440798620864f)) (q (w 0x15e63f2855881e7 0x34322a0c4330a81 0x17ae3f287ff1ab6 0x8ac2c784df158d) (w 0xf7c68644df80ae 0x39043df43df87c6 0x1886173889087c7 0xdf433b828b0791))) (q (q (w 0xf266448c430706 0x14561dd83bd0a29 0x199e47f819915a9 0x19fe31e86651375) (w 0xc0a368c13111d9 0x1cde18481fb160e 0x128410ac42b0429 0x18160e886048fc3)) (q (w 0x10cc09184fb062d 0x20f608a883c89f7 0x222a1bcc6b506f1 0xb5c11d48598222) (w 0xf561ee83d48477 0xbda2a7c2b90a9d 0xf1c70342f781ba 0x1d662c387589117)))) (q (q (q (w 0x203213ec14704f9 0xabc72d480d931e 0x235e0dc88d6855f 0x19dc3e585a31b49) (w 0x11364888385089a 0x3264198827b031d 0x132427f8866831f 0x219e57a8f4a89ff)) (q (w 0x2872476c00917bd 0x26ee29d859103e2 0x223a50ec06d116d 0x9845cd4a4b819e) (w 0x194c2468672952f 0x6fc0918958958f 0x2cc632888ce960f 0x23ec7888fab0e8d))) (q (q (w 0x1ef43b1896b0866 0xd7453947478ed2 0x12ec2548f5c9677 0x1cac18a8d3708d2) (w 0x25ac486890b08a2 0x48c21987150e26 0x31925a0c0ef05ae 0x1e1445889d30f82)) (q (w 0x265c1d38a230eba 0x8dc1cd83ef1166 0x34dc23482030416 0x10cc486890b062a) (w 0x5540328f0505ae 0x48c03688b71682 0x3c4471443a781de 0x265c7398f21046e))))) (q (q (q (q (w 0x1941d387550f52 0x3bc5a08f0502aa 0x22dc091843305ae 0x3d4c23443a780da) (w 0x1dba1f7c1231a6e 0x141435e86b10bea 0xd7426188b904d2 0x1e161aa8155142e)) (q (w 0x2a1c29986631c91 0xd7445c85050d7a 0x223c3c28e1303a2 0x21ac3df871d074e) (w 0x12a425e88af07de 0x10cc25084b10976 0x48c0a3806d116e 0x2a523c2c8b306aa))) (q (q (w 0x2acc13484c3142e 0x1ac45438bc50bea 0xd7445c85050d7a 0x48c03688b70866) (w 0xc4c395878506aa 0x48c18a820b1166 0x51c232844b0912 0x22e42c18dee8f0b)) (q (w 0x21fc270835d0086 0x138609183130f0a 0x159c2b286751a6d 0x2bd462d8eb88acb) (w 0xd7409187b707c6 0xf8e76084f509ee 0x16ac25d80ed164d 0x34dc0238e891c7a)))) (q (q (q (w 0x22cc50c88b507c6 0xc5c27b84f50aca 0x37bc45c835d1d82 0x22dc21980330b06) (w 0xb74319812300da 0xce27082d705be 0x66448f8a171cd9 0x5521f1c71d0efa)) (q (w 0x9f2270c06501da 0x1c6c215818901b2 0x1da427f84c902e2 0x17bc10583170782) (w 0x2a1c35588b306aa 0x71c212887f1aae 0x1d1a13ec6bf0a0a 0xd542c183171506))) (q (q (w 0x107c6b1820b154e 0xf0445983e70bde 0x18f432086631bf6 0x331c5e7842504fa) (w 0x145c2828f69038e 0x223c09188b90d7e 0x9f644c887f074e 0xdc4212866312d9)) (q (w 0x14141f3c1c71d66 0x9f645c86bf04fa 0x18f43208dfb1a35 0x14147b48eb306e2) (w 0x26dc44c441f8d7e 0x27b43d9871d083e 0x51c13e886b040e 0x1b445b84331172))))))) (q (q (q (q (q (q (w 0x107e21589f084fb 0x99a2b2c6430ab9 0x159e32282e71ebe 0x10f628581c30879) (w 0x19d603381bb0815 0x263c73980eb0475 0x1d9c3f8873f0ec6 0xa8a3a3c3150477)) (q (w 0x1df411a4767875e 0xba404542358ed6 0x1db6111876c8117 0x1c4c38e87d91249) (w 0x3c60788f788f0b 0xa8c56483bb11d9 0x49c55647a98a76 0x41c7df41278746))) (q (q (w 0x1aec2f48aca8fe3 0x198c28586ae91db 0x265e0e486d092db 0x38ba4dbc2e10645) (w 0x27b62d2830503a6 0x23c60a988f102b1 0x27c615985b114d1 0x13ac1dc8bf7148d)) (q (w 0x1252523cee109de 0x1b8c5eb449589e2 0x29a60df8c3a8dc7 0x35d2541c4f11d81) (w 0x20945234a9585ba 0x1dec107882592e6 0x48c1588eaf07ee 0x20943bd420f837e)))) (q (q (q (w 0x48c13948258246 0x2ab650b874a84e7 0x20fc78b8f0d18ed 0x1df4488890b126e) (w 0x19443ec87cf0f9a 0x13c449985229597 0xacc5578f169267 0x20fc4c28494955f)) (q (w 0x1dec4b98924892b 0x12e434f49258ee6 0x12c475e469f8372 0x2d161ae8da69683) (w 0x135e26b84771b91 0xb2a5a3c9fb18d9 0x21c5cc42cb8b7a 0x2d3625c8d3e9697))) (q (q (w 0x29fe1338ab314fd 0x6e425c83c90a49 0x8c602682309567 0x1b8a57cc3bf15f1) (w 0x36e41844b4f803e 0x12cc4624b539712 0x2c3c11a8a5c96c7 0x205640a888e846b)) (q (w 0x33e219dc2df0675 0x141c57c4a5794ae 0x2df6258845096f3 0x3a2a3a3c20b0e8d) (w 0x32aa11dc2d70476 0x12c45494b8597ea 0x2564318818a972b 0xb5c3a34b9989e2))))) (q (q (q (q (w 0x2e6e1e78ca88e8f 0x6960d484070349 0x136026804b0649 0x21b2203cee51345) (w 0x23025d0c4b10972 0xe3c2e74bab81de 0x163c29d87ff0ab6 0xf443bd4baf83fa)) (q (w 0x7ec1ba43d196de 0x28ec2e783970ab6 0x98411483af0776 0x14ec02c857d0af6) (w 0xaa402b81ac80b3 0x10045698b0d1d4a 0x173e2c789ba8453 0x2c3c3dc865b05e5))) (q (q (w 0x196e6f88839106a 0x163c65085670ed9 0x202c68b45678a76 0x21145bd83550456) (w 0x33c44782d505d2 0x155477642d583a6 0x3c09c832106aa 0x22e432882d50f0e)) (q (w 0x186c2ac855b006e 0x14ec6818dfb0ba6 0xb5668f81bf0b1e 0x15642ad8461031d) (w 0x20ec2d184a1038a 0x213c3ea86710ce6 0x20cc36f877d1222 0x19446f884f11072)))) (q (q (q (w 0x63e242885110ca 0x21ea2aace531156 0x20cc1ed8df114ea 0xe1401b8dcf072e) (w 0x15642ad80cd045a 0x340c2e98d1f0c36 0x112c29d8dfb0b1e 0x12c456c80d901e6)) (q (w 0x37c2066c0cf111e 0x174c066886514a2 0x14ec6fd858f1a06 0xb5442b40cd8962) (w 0x155406689c1116e 0x340c2e9856705aa 0x22dc29d8dfb0b1e 0xe5445540cd819e))) (q (q (w 0xb562258948845b 0x345c26f86c71a3d 0x1b1a26fc0cd0a2e 0x4bc68f83210d46) (w 0x163c29d8d030a2e 0x17742f5412f85d2 0x1b840c785558cc6 0x3c097848910b6)) (q (w 0x174c28b80cf09be 0x3342c7853b1a06 0x63e2ef870a825f 0x14ec0c7812f116d) (w 0x1b842aa8280825f 0x2ebc13182610a76 0x259c56944df819e 0x3c1158d1700ae)))))) (q (q (q (q (q (w 0x12245d7826109be 0x33c0c7812f028e 0x163c29d8d030a2e 0x28cc290412f819a) (w 0x1a9c016847a89bf 0x2f7c1dd85fd064e 0xba42228aed0c92 0x11f421f8c45001e)) (q (w 0x163c29d8d03025e 0x11c4190402d819a 0x125c53f83690c8e 0x230a097c58f0a76) (w 0x231a193c8e5163a 0x6fc58e8ab70ca2 0x215c1938543116e 0x17f450482a9017a))) (q (q (w 0x340c240847d025e 0x145c1dd898d07be 0x168c066853b0b1e 0x7cc0148d0d0b92) (w 0x223c01683930ffe 0x18cc72c42a9819e 0x6fc45b8ab70706 0x74c2d1854310ae)) (q (w 0x33c44787ff03e6 0xa8c53f8449090a 0x89c1c98d0d0b92 0x241dd83af0afe) (w 0xef4066853b0b1e 0xc9e016800b0552 0x384c5d68b810fa9 0x74c1938887109a)))) (q (q (q (w 0x121410187ff03e6 0x17241518a7f0892 0x15fc11383931a1a 0x163c00483bb075e) (w 0xaa41de80cd0a76 0xc82193c02d0016 0xc9c06180bd0322 0x29fc1b482d10c8e)) (q (w 0xebc2bf82a3044e 0x17240f980290552 0xe4c4c68d0d0ffe 0x163c29d83bb07be) (w 0xb400480cd0a2e 0x22dc58e822c817b 0x14ec05e8a3b10ae 0x223c01680cd0b1e))) (q (q (w 0x10cc4564191819e 0x19dc413897b089e 0x120445b88ab0962 0x2dec2ad85a30322) (w 0x2f451d8a59070a 0x2c066858f0a76 0x2ae2016c02d0012 0x88c6e4818f09ae)) (q (w 0x2ae205ec58f0a76 0x11c430b40cd99d2 0x1e640c8c6791a72 0x10fc68f8b7b0ab6) (w 0xedc00585170912 0x163c01680bd019e 0x171c0c8422d8a76 0x10144ba822d1a1a))))) (q (q (q (q (w 0x3342bf82a30776 0x340c28b8d1f0912 0x2f4016858f0a76 0x171c13d818c819b) (w 0x22b4066812f0f32 0xb4100858f0a76 0x22a2066c899019e 0x1dc43cc85fd03f2)) (q (w 0x275405e81330c2e 0x14ec68180cf019a 0x33644c802d0b1e 0xb4097c2011159) (w 0x334242847d019e 0x22640168d191132 0xeec0048766805b 0x1ffc51d827f03fa))) (q (q (w 0x3362c7853b1a1a 0xf020c6c47f115d 0xb40c641918726 0x232410086c6845b) (w 0x347c29881ac84f7 0x19240d6c31b0632 0x2c13184490cd2 0x100c1ff83970aee)) (q (w 0x3a9406683bb077e 0x8ac2bd80cf0906 0x8ae29d858f0afa 0x8ac154c6c70679) (w 0x34e2115c53f0ac6 0x2c1408449035a 0x10242bb8bdf04c6 0x89c1dd83bf080a)))) (q (q (q (w 0x163c29d857f0546 0x15da005c483019e 0x2b4c130837507ba 0x163c29d80cd0016) (w 0x158c11582a9019e 0x37bc457400b8a7e 0xb4116858f0016 0x1b4464400b9132)) (q (w 0x4bc24384851156 0xb4067822d0016 0x2864457400b9132 0x2e016800b019b) (w 0x226400585670179 0x1f5c23b818e8017 0x1a8c18f802d8c8a 0x165c326822315ae))) (q (q (w 0xc7c0168324817b 0x2772016c5970446 0x2b4c58684050446 0x33e05e802d054e) (w 0x275a0c7c12f0d8d 0x254180845f04ea 0x25624486c7031e 0x191414d8fb90601)) (q (w 0x2f41538ad30fae 0x213a0c7c597005a 0x32ba0d6c8651542 0x214c0d680f31ee2) (w 0x3c01380770312 0x4fc09c819d0e1e 0x36c408c83550866 0x14c4016829b0c8a))))))))) (q (q (q (q (q (q (q (q (w 0x1b0c45b888f0a5a 0x120c45585970c9a 0x23342b888d081e7 0xaac016835501e6) (w 0x165c32686c3116e 0x2540c780f39162 0x2c341dd864d0536 0x2b4c3eb86450c7a)) (q (w 0x2c05e802d054e 0x88c54580cf0b2e 0x2b4c3eb86451b62 0x165c05e802d054e) (w 0x1f5c3228db10266 0x165c05e82a715a6 0x224c3ab4095805a 0x9ec10084cb10b6))) (q (q (w 0x2cd40c280f30d8e 0x2c640138077004a 0x6740c9870f1f22 0x1934155829b0272) (w 0x11dc099811906aa 0x296a012c597005a 0x165c11180251cea 0x397448e837100ae)) (q (w 0xb404a89c90afa 0x962cb800b0446 0x226202bc21f0e0d 0xd2c7b54025804a) (w 0x332428e40958dea 0x33e4d58666817b 0x3ce32984eb1229 0x21fa0c4c7c910fd)))) (q (q (q (w 0x624458418f804a 0x29f20c9c0250016 0x744152419d8e62 0x3b743bb8a4310e2) (w 0x2f4c1a08b6506aa 0x298418187a503a6 0x21fc0ce86fd05c2 0x2c0c9888f05c2)) (q (w 0x28140a380251132 0x22ac516886a8327 0x2814005848315c6 0x64e012887f0326) (w 0x22b20cec7c91161 0x121c0d6c20108fe 0x21ba100c193116e 0x12ac113c86d00da))) (q (q (w 0x94005820108fe 0x8060c988b70d86 0x1d0438d81b5137d 0x32c0618e130686) (w 0x14ac5dd811700fa 0x2fe45e982750a5e 0x2bfc51f8bf30606 0x19342c182e102ee)) (q (w 0x11fc1d4845b0d86 0x6b4170879d090e 0x121c012800b0402 0x120c0c988b71132) (w 0x28fc4d2875e80fb 0x32e1708c6f0682 0x3efa03ec07d1169 0x4de09b8a570216))))) (q (q (q (q (w 0x22da0c0c1810d8d 0x1b6c5234193833a 0x6b60df89fe833b 0x223a100c48110ad) (w 0x3bc0d6422b816a 0x119445a80b5111e 0x22c40c7800b0402 0x63e23e88ab0016)) (q (w 0x37c447d80450365 0x22aa022c4f116d6 0x22b40c9806d0166 0x2c01288b5031e) (w 0x22da0c9c02510fe 0x6ce05988b117b2 0x12140d980cb0a4d 0x2d472740cb90fe))) (q (q (w 0x4da065c87f0196 0x223c065848905c2 0x94005818f0326 0x9645a807d1132) (w 0x96012807d115d 0x9203ec0e70b6d 0x2b2c49940cb819a 0x4de09788b6819b)) (q (w 0x17c20c7cd010049 0x1b5a0c9c7cf1066 0x1d2c4d180eb073e 0x64c4c78ec905f6) (w 0x2abc24a8917094a 0x19440df8a39154a 0x6ce44781db09e2 0x3b1448c86390199)))) (q (q (q (w 0x245c0c9898f1d92 0x76c0d9865b155e 0x6fc55284a5092a 0x336278888f0ca2) (w 0x64e1708c6f194d 0x10fc30f8e75001d 0x32c01285931a06 0x6ce44c8af3031e)) (q (w 0x6ca116cb1d0455 0x22641118abd0c8a 0x215c116887e8367 0x2c4e088ad0366) (w 0x22da0d9c7490196 0x940c782238d82 0x15ba0d9c1b3045b 0x942ca802d0ee6))) (q (q (w 0xb60d988990196 0x28d41f4883316d9 0x2a44529887f04d2 0x22ac66f86170962) (w 0x158c42b84850266 0x63c35d88990c02 0x940d9846509e2 0x8b400588b10ca2)) (q (w 0x33443f42758196 0xbb44588275005a 0x32c300800b0ac6 0x2e11681b3004a) (w 0x32c28b81930911 0x1b7c43587f11132 0x6cc06584f108ca 0x223c44c822d0ca2)))))) (q (q (q (q (q (w 0x29f4436400b8016 0x3bb44c288f8805b 0x1aec00588b88197 0x22da005c025031e) (w 0x2f6c1f74025963a 0x12a4486890b0e36 0x2bac3aa875d0976 0x10cc09180ef1212)) (q (w 0x1c62066c06d116e 0x24c445b418f8576 0xac36e419380da 0x19344dd85911b3e) (w 0xc32015c58f0a76 0x244459641b389d6 0x3dea116c5a51202 0x9d608988e3171e))) (q (q (w 0x1ffc1c78d9716a5 0x225213dc53b0ab6 0x87c02b84990582 0x44c0f488e30cfe) (w 0x185213ac59704ea 0xe0c135874d148e 0x1c6c4b9877305e6 0x1d8c3b4890d131e)) (q (w 0xa0607580dd037e 0x1d343388dc50ce5 0x13bc488890b144a 0x241438a871304d6) (w 0x11c0ab83fd16fe 0xa0418a8735007e 0x48c4f9835b06ae 0x3ac06e82d7037e)))) (q (q (q (w 0x16c2b18233116e 0xfe005814705da 0x3512023c09d1865 0x2c091803f1022) (w 0x291c71882be807f 0x1b543a68a210ea2 0xd5c1ad871d0fb2 0x2c38d877b06fa)) (q (w 0x35140df87fb0466 0x83a140c00b0246 0x6fc523874d06b6 0xa067058280841f) (w 0x21344f4827510ed 0x1fec15b826d1186 0x1dec0c98281199e 0x1c5438d872312d6))) (q (q (w 0x2c09184651a8a 0x22d2136ce0b037e 0x1436d42759c16 0x25cc33b8a47096a) (w 0x54486890b1222 0x1dcc3ba877b04e6 0xadc2d6838316fe 0x48c119856304ea)) (q (w 0x83a002c1bf0016 0x9cc412897306ae 0x2a52140c1bf0ef6 0x302c05842a386ae) (w 0x55c74d87df0346 0x242c3ec876b0e3a 0x6fc151820f0f9a 0x1e9c26142a58246))))) (q (q (q (q (w 0x1f7c74d82a506b6 0x1dac38e890b02ae 0xa8c10787d90f9a 0x158c152c123037e) (w 0x22d4002800b0466 0x22dc4478e0b04da 0x22e42cb803f13aa 0x14ec4e685ce800b)) (q (w 0xaf42a9403f8b2e 0x113c00f804484db 0x242c49b897b09a2 0x101a00fc821104e) (w 0x12c400f40459582 0x7e278851b0866 0x2b6459c844d1161 0x13bc5d842a78962))) (q (q (w 0x1f3c1bd851f06b6 0x182c30482a70eea 0x19dc02186530b4a 0xa9e25886731886) (w 0x151c1c287ff1161 0xbcc021844f03a6 0x20b44138b0f12f6 0x7d445c8275054e)) (q (w 0x2c258859705ae 0x2ac2021c9490866 0x7bc182825905c6 0x35bc368812d001e) (w 0x2102096c07b0392 0x3640968a4114ca 0x20ac4bd89731262 0x19da096c4b1104e)))) (q (q (q (w 0x9d401f812d15c6 0x112c0fa88b91c16 0x2524258800b0cd6 0x165c4a68043111e) (w 0x1b44e040439382 0x10e4a48043116e 0x2522096c4b103e9 0x10e021894d16b2)) (q (w 0x20843b5890b0d35 0xcd42e14259905a 0x10a068c50701a2 0x152c33b40438402) (w 0x288a153c9111672 0x16ca029c0531d42 0x1fdc12d82ad0ffa 0xf4c1fa8745144e))) (q (q (w 0x19c40468695091a 0x8d441688391766 0x21da12dc2d70ca2 0x7c59842a99542) (w 0x2a9c3e2401f8962 0xe5c51e8bde85a3 0x14ec3358d1f090a 0xbce4a68d1d0b1e)) (q (w 0xc362fa8a6b0d39 0xccc0d481610605 0xb8c06a8d390672 0x1b1c28a85ed04ce) (w 0x347c2428449061a 0x14ec28b804303fa 0x3561de894d1a3a 0x19a435486a700a5))))))) (q (q (q (q (q (q (w 0xbac2bc84491a72 0x35413185c903ee 0x163c29d800b0616 0x4c4006894d1a3a) (w 0x1ffa006c3bd0776 0xbcc00680538aea 0x10c005830b0c1e 0x163c29d88570cd6)) (q (w 0x3474106894d1a3a 0x2c185853b0b1e 0x36458894d0086 0x1dac11a872b07e5) (w 0x142c65b40d585ae 0xd7447688b88353 0x164c4a6800b06aa 0xc2c3078d02841b))) (q (q (w 0x98e4a680430016 0x19da175c1c117b1 0xbce25885a51222 0x2e3c3b0864b1b55) (w 0x2004715430d9062 0x91412587f51e46 0x174c18681d3103e 0x201476d8611081e)) (q (w 0x22e417987750e76 0x158c2588433003e 0xaec00588ad129a 0x343e4888f0b4a) (w 0x25341758857128e 0x14fc37e88b5001a 0x7e021887f001a 0x2e8458881b91421)))) (q (q (q (w 0x1f24447810d020e 0x7c45a85a510fe 0x3442b894d0086 0x22aa086c601003f) (w 0x13c40c582458962 0x121470588b90ca2 0x8344568857129a 0x2b84315418b803e)) (q (w 0x70442181a90a26 0x253465b86bb0b26 0x8d43ec41a98bd2 0xb4211ac51f10fe) (w 0x6a42588235081a 0x32dc47685e909d2 0x2c4a680430d76 0x121410685930316))) (q (q (w 0x12c444041a990ae 0x6a445c825b03ea 0x10c0058563090a 0x4344568857129a) (w 0x1914131410d841a 0x210c0b289970f4a 0x4b444780430212 0x22e427887dd0232)) (q (w 0x83408684851c16 0x22b442b800b0b26 0x6e40d8800d0a7e 0x7c4a6818b0382) (w 0x7e0a089b4801b 0x22da006c2010019 0x1ad4518404393aa 0x22dc37889c08213))))) (q (q (q (q (w 0x22da006c00d090a 0x3442b410d8de2 0x62e61c8abe801b 0x6a604d83730355) (w 0x6a43b78341143d 0x1dba0b6c0ff02da 0x6ae0d48185010e 0x1dcc25a890b07dd)) (q (w 0x1b6c5b78a110876 0xa8c1078a470b5a 0x19409181bf1a6a 0x8f471441f580c2) (w 0x208c6a280f9051e 0x1c743a1890b1012 0x1f343e9877d0ed6 0x18403381f50fb2))) (q (q (w 0x19e15d812300ca 0x15a207cc7d9041d 0x2e62033c1bf00ce 0x6fc00641f586ba) (w 0x221c1528888841b 0x2a0c45b420f9106 0x8f61d68580846b 0x7d609181bf03e9)) (q (w 0x3e205ac0b510fd 0x266c64540f987c6 0x355447d425b89c2 0x242c40789e31d62) (w 0x1ce43a1891118be 0x98e15d81230e76 0xcec34882591dc9 0x242c75883ee84b3)))) (q (q (q (w 0x1c54389891118be 0x82412c80df02aa 0x96c2198ed10492 0x20c21741558246) (w 0x28da0c3cb5f030e 0x30346318b5d1c06 0x243438b897309e6 0x1dcc3bb877b174a)) (q (w 0x34744ed8eaf0ba6 0x22bc1ae81bf0576 0x3443f88b51156 0xacc54742598016) (w 0x1dec4f786991d5e 0xd74389871b126e 0x2864244428f837e 0x14a152c00d028e))) (q (q (w 0x162029c58f0a76 0x14a401f87a90452 0x347c6f786c30a62 0x2c1858489054a) (w 0x163c447800d028e 0x37a41894059831a 0x8a61ae86390c62 0xf8c3df880f0bcd)) (q (w 0x48c148814f0f26 0x53e03082bb0866 0x1edc16f81690191 0x1c141f78ad50e42) (w 0x48c25d84a90f82 0x8dc4fa40c98866 0x5a640f8b25164e 0x3b6c1f68ee50191)))))) (q (q (q (q (q (w 0x1eec4888809031e 0x12ec25483ef0f6e 0x554030814f02d2 0x162c15d826304b6) (w 0x32621981230b4a 0x12ec1c386e5119d 0x340a38488829f 0x32445a4155831a)) (q (w 0xcc603887f04fa 0x1efc3db876b12d6 0x10cc0918ec111f6 0x32651680c882d3) (w 0x3b947d48f171345 0x19441ae84f709ea 0x22e448888fd1072 0xcc6f787630ed6))) (q (q (w 0x2b8c064887f0b2e 0x2c0068169116a 0x3264568a190ac6 0x3240b4c443116d) (w 0x63402c81551162 0x213202cc46f1156 0x89411e40c99c62 0x32ca0aac597001e)) (q (w 0x5644da871309d2 0xeb412b805d0096 0x39ec244418f844a 0x3a11bc11314fa) (w 0x13c36383ad0dea 0x17d473a857f04ae 0x238c10f829d0bee 0x129c699404f846e)))) (q (q (q (w 0x194454f421f89d6 0x5e40a9423786ba 0xfa0bcc7730e26 0x165c44781f104f6) (w 0x22dc54188ac807f 0x164006800b08fa 0x382c6a988b91156 0x96e22e80b2847b)) (q (w 0xd542748dd316cd 0x8d445c88ed196e 0x22ac23e88ad04b6 0x3402c81bf0016) (w 0x8d645a823d0b26 0x16444780b50019 0x22d4705861c816b 0x12c4006800b037e))) (q (q (w 0x16411a872d116e 0x29e407c820e846b 0x158c25881bf0546 0x16411a866b0c02) (w 0x2c006812308ca 0x3e4033888081f3 0x48c02c82350ac6 0x21fa07cc00b001a)) (q (w 0x158c07c844b00ce 0x340918059046a 0x3402c8a830016 0x2c2400240678016) (w 0x3403385970c9a 0x8d433586010a2e 0x2c24326406780b2 0x180402c85170b2e))))) (q (q (q (q (w 0x7a07cc66b046a 0x55411283ad0d42 0x193447b89a5001e 0x145c0a384890b2e) (w 0x3444780f91172 0x7e02c80670da6 0x20b4239877d16b5 0x19dc2fa80570cfe)) (q (w 0x12c400f8341068e 0x122457188ab037e 0x16428b800d028e 0xfc2cb80670da6) (w 0x22e411a86010cd6 0x21d200fc88f01f2 0x1054207871d12f6 0x19dc489882d104e))) (q (q (w 0x21ac57188ab01d2 0xfc00f81bf1742 0x8d43358601001a 0x7e03386d300b2) (w 0x21ac45581b707a1 0x14fc006823510fe 0x1b4c5d0801f016a 0x2f7201fc05900ce)) (q (w 0x1c5c7a58b5d18c6 0x1d142618eaf0eee 0x184c3e94057837e 0x3e670184150b56) (w 0x130c3d9877d1d5d 0x29e407c874500ae 0x8d443f81bf0576 0x174c29f800b001a)))) (q (q (q (w 0x16400f80b51a3a 0xa44769405780ce 0x2e0a07ccb5d18c6 0x91c3c1860b071a) (w 0x24c0e986fb0486 0x1241e0829300a6 0x2b2418b839b0802 0x408f80610412)) (q (w 0x14fc005830b0076 0x2d468e858f0a76 0xed4033801f10fe 0x15c32984350916) (w 0x1f3c301873b0ec6 0x602c8235001a 0xee06f80ed035d 0xd6c048404996fa))) (q (q (w 0x46c6a240538e96 0x24e02986d70123 0x27bc13385f51171 0x8262e9800b0652) (w 0x20404980650045 0xed430180530df2 0x8240298a1703a6 0x34342ad838503ee)) (q (w 0x20ac75885a30b5a 0x402487af13a6 0x1dd438a87cf1066 0x2c0068235111e) (w 0x34742c7853b0a7e 0xfc0bb8059016a 0xed4033801f10fe 0x3ac2000c057086a)))))))) (q (q (q (q (q (q (w 0x25ac48881970a96 0x2d402c80570002 0x2d2000c067003e 0x7e033801f054e) (w 0x103c00f87cf14d1 0x16411a800d0002 0x16403387490962 0x2bc200fc0430003)) (q (w 0x176c15b82b10c0e 0x3044701852514da 0x1f3c3ba81bf06ba 0x2c00f88b91066) (w 0x7e11a8059001a 0x8e2cb858f0169 0x99c1f080d10781 0x22e42ee85f5148a))) (q (q (w 0x14ec68e8de504b2 0x16428b888f016a 0x1b401182350c02 0xfe000844b116e) (w 0x30541c38b850451 0x13c103845708a2 0x145c0a38d030ba6 0x6fc32682350c02)) (q (w 0x22e4005835d00b2 0x34669888f13aa 0x1b4011801f12d6 0x1482021c001116e) (w 0x74c5c74049847e 0xe1c4e3855101b2 0x13e29a84150b4e 0x15e06c89cb040d)))) (q (q (q (w 0x18e46558bf51ae9 0x13c02b8451182a 0xd7466980430c8a 0xac45c88b1037e) (w 0x25ac480803f13aa 0x340a3800b003e 0x8c11a8059111e 0x422588b700da)) (q (w 0x445b806d115a 0x3e641f08b72803f 0x2cc79685dd148a 0x223c0a3865d0912) (w 0x1445c84650a2e 0x3400f874900b2 0x445b88b90d6a 0x2c00f874903ea))) (q (q (w 0x2afa00fc059001a 0x249c0df8af70f9a 0x8e09184f11512 0x13cc65580f91c21) (w 0xd7415d828f174a 0x12bc68e85d3037e 0x8c3a480b510fe 0x8d400f800d0016)) (q (w 0xeec504402b80b2 0x15c0f4818f0b9a 0x18f43228b890d12 0x25447b8e7b02aa) (w 0x6fc1ae834b0dea 0x51c005848910d6 0x12843008517001a 0x1d2425982350d1a))))) (q (q (q (q (w 0x1b4c10b801f00b2 0xfe447802b0b2e 0x1bd447b85d302a9 0x1224435803f0696) (w 0x51c36987490966 0x7c02c8517001a 0x2c011888f0056 0x8e11a8059001a)) (q (w 0x8c45c86b50935 0x400f84a1116e 0xd5472f4001911e 0x34011c5c3003f) (w 0xae005800105ae 0xfe32e86b502e9 0x89c2598a2b0a41 0xac274803f068a))) (q (q (w 0x6fc00085f50be6 0x7c5b4402b801a 0x2c16b81bf0056 0x7e35a800d0002) (w 0x7c0df85110045 0x1d24369800b05ae 0x51c00082ed00b6 0x4ba00fc8b9001a)) (q (w 0x340a3800105da 0x397a00fc01f031a 0x8e16b81bf06ba 0x4176805b0e92) (w 0x7c005800d028e 0x19ac09b847f115e 0x4176800d028e 0xae5418004803f)))) (q (q (q (w 0x10e3288de91afd 0x32027c01f116d 0x2ffc0278001163a 0x34ea02bc8ad031a) (w 0xca02cc67113ee 0x22ac077891f121e 0x3400580010906 0xac02b403380ae)) (q (w 0xcc00688af0016 0x2dba015c0010312 0x245d782690502 0x120c4578d1d0c1e) (w 0xc2c11983a71156 0x119400f800105da 0x1804005800d00ae 0xac458858f0a76))) (q (q (w 0x148c5608ee680b7 0xd8441087cd1c9a 0xcdc278892906c6 0x22bc69a80050ca2) (w 0x163c02d887f0066 0x3402b81231162 0x1a3a002c02b0016 0x834015c8af019a)) (q (w 0x4006800b0ac6 0x7c45b800500ae 0x7e7d78670800b 0x15c0068a830015) (w 0x2c2b1802b009e 0x22e402b8001001a 0x1b8a000c00504ea 0x24e461e40058042)))))) (q (q (q (q (q (w 0xbd2006cee90017 0x263c4888b0b0eca 0x140479889448057 0x3b9475884bb02be) (w 0xce2c285a50cee 0x13e1ae826f1b29 0x18443c7826b1de9 0x20241d28e8d1a62)) (q (w 0x20a466589370fc6 0x2cc449e8821104e 0x16942ea8ebf0a6e 0x32f202bc6510b0a) (w 0xaa02dc5370b0a 0xae2d2891114ee 0x1b22033c35d1429 0x20615b85a903c2))) (q (q (w 0x2be2049c20b0765 0x256a04ac00109fa 0x2f5444740b38c62 0x3362898f44816b) (w 0x34610882131559 0x223a07ccac70791 0x144461f41138226 0x4de4f6888e825f)) (q (w 0x18e416c828b15d1 0x1e7c2528eed0706 0x2e2c485877b05ea 0x1c54389871b131e) (w 0x41c4474155837e 0x5d647a888e820f 0x1c540aa84b51715 0x10542d589128313)))) (q (q (q (w 0x65e172888e831f 0x5560df815502b1 0x7d632984a51549 0x8262d784171225) (w 0x223a106c6bb1ac5 0xdc44b6420f947e 0x46c00986d6842f 0x54c0ac817d023e)) (q (w 0x1df438e87290f2e 0x20b45684225836a 0xcac1b242278f66 0x894411837d0562) (w 0x1ca40bd877d14f2 0x1ca40be4225836a 0x223a114c4bd044e 0x7a44474235868e))) (q (q (w 0x8f6180888e83d3 0x223a11fc305111d 0xc0c447424391e6 0x966183888e848f) (w 0x223a12dc309111d 0x3fc447410f821e 0x3f607e888e81ff 0x223a081c103111d)) (q (w 0x454447410b8216 0x7be0f7888e822b 0xd3a131c2e1111d 0xb8c447426b85da) (w 0x7c60f8888e84df 0x223a0fbc1f7111d 0xbb40fe41fb83f6 0x9d61a5888e83fb))))) (q (q (q (q (w 0x223a13dc349111d 0x2bfc447427d9362 0xa3e53d888e8503 0x223a149c341111d) (w 0x2ddc447429d94c2 0xa9e5e6888e854b 0x223a168cb35111d 0x2e8c44742df948a)) (q (w 0xb8e5ce888e85c3 0x223a172cb89111d 0x35c44742eb971e 0xc06651888e81af) (w 0x223a181cca7111d 0x2c4c4474305977a 0xc26695888e860f 0x223a186cdcb111d))) (q (q (w 0x118c44743159b7e 0xc6e2e8888e8633 0x223a193c2ed1cf1 0x3e6c4474329993a) (w 0xcce3b7888e8657 0x223a19ac9a5111d 0x1ba444743379f1e 0xcee1cc888e8673)) (q (w 0x223a19ec36b111d 0x20f444743418dea 0xd1e1bc888e8687 0x223a176c2ed0661) (w 0x33fc4474331934e 0xd2e53e888e8693 0x223a1a7c737111d 0x26dc44743618a1e)))) (q (q (w 0xdae418888e86c7 0x223a1bacb53111d 0x5b4447402d805a 0x6ae0d5888e82db) (w 0x5c229863914e1 0x446043798032 0x14dc2ea83a48727 0xe66082888c872f)) (q (w 0x2f21cdc11b0dad 0xaec5a1439f8efa 0xe9e3e18b6e874b 0x57c4d183870459) (w 0x8b62d289111d62 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(2,3320792278522472734757),(3,220453289377796),(5,1724948484660797541),(6,4686036006804967432286),(15,114859316620756203868667949),(17,4685909890619016650777),(18,1134960438115999769),(21,126035128889807458127224885),(22,7822090597270244720668),(24,70126146921143557438939268),(25,63145794612920499007270168892291792940),(29,6896328780477671077391604264378374),(31,1148557008167354556),(32,108202698242201282962071559),(33,4686036005152478371862),(34,7707625171273863055013771471323182),(35,62568405198181712555810952),(36,38387453493361539474243616),(38,104465886683271),(39,314470925933343368480150691865),(41,1000352269387086021770032259097),(43,38388006967746293205270614),(44,4612235516959246426132),(45,4612194981816908349508),(51,571987392802848790),(54,16979255381),(62,4169419053360532922393),(64,4169459613248996679725),(69,104465886814355),(70,1720444885033271351),(71,224857711657009),(72,10330613560679451492371),(73,10920981455022487576612),(74,1153061708447359195),(76,981896878684758151),(79,76774980719650129333895310),(80,124807321936022),(81,16980517096),(86,3689754181594427990053),(88,1475820599486753849348),(89,38387453493361539474415648),(90,103366039478324),(91,1927609366165757972),(92,7637744768020833730696),(94,96718751551125146785382432),(98,7748766872050630666602952947908646),(99,12544200348019135275027),(100,1080943082923106385),(101,4686035998008270110745),(102,9408965491310919418006),(103,8052963448264860111160699103977497),(104,255041339906525182220868722709),(105,886471457400942560273295024160),(106,1072082370187096499327500173316),(107,118208037281844),(114,2515249074903823188994761794166790),(120,247615211824328711122280751125),(121,37782916796576830470152224),(123,15717068780756244143063044),(124,940931148534572090232270340128),(125,6493961058811382956168),(126,84122639949876),(127,86321663205428),(128,117110270566547),(129,117107988783156),(131,86321931657268),(132,140204712902876),(133,84122639835188),(134,14228095063),(135,86321663090740),(137,117108525670452),(138,117107988668468),(146,59485062437019035182344139724971720708),(147,257522661627167870578587910151),(148,100617260728486),(150,4686035998007800537143),(151,1153061708514386092),(155,440751388853116100960460701748),(157,12987070831177568526368),(164,89462466222551896017911816),(165,1819630179841286176),(167,37783433377473435775156301),(170,2535556245424212792756328995127304),(173,279807698323500492044639010848),(174,4649007398023202455628),(175,37782363340203724858834988),(177,1130507972356915350),(180,14362312789),(182,77077212075463598836686900),(185,13134545706772720951337),(186,104465886789684),(188,124522790793945286000713750),(191,31133566480215799031472148),(192,77682782150240144390021298),(195,4868323061667661521313334088073349),(196,695760084810712847835352735764),(197,21103786620222760761853058180589027350),(198,1761376),(199,4612194978517769363488),(200,1031444175261311109),(201,1531277205459083284),(203,12013690932),(204,10330568516987066195975),(205,68007870329103000978653317),(206,7139717699650942798592492047482884),(207,8228238735114278961292),(208,1080995317645107374),(209,37782510923154717495468049),(210,932349587209011350),(211,8302021207809422663822),(212,9408839372927153684625),(213,5172564151134035854089576382603316),(214,34155881083294467179618324),(215,6896328780477671077391603794493444),(217,1540284404982276118),(222,10330613552982870114321),(229,4685896367175616430100),(241,126034501659974902866935813),(243,93090977724882706120196102),(244,95119098552372),(247,92919806599220),(248,125905424130100),(250,563003286044237856),(251,125905692565556),(253,125905155432500),(254,774711505958502453),(256,1761304),(259,85772108210197),(260,37782658542159797596454929),(262,140203907473598),(263,103366375022644),(266,77380144799411771899355281),(267,140754602909879),(268,77379554490089513927573649),(271,3579078225696647258134),(273,17248952444),(274,1072094159796652154646406832148),(275,1945623764675502100),(276,4612068841989846761484),(277,8412152194057900466201),(278,69288544861295081010345010651770241068),(280,1035927981531652233),(282,103915459944500),(283,572025878662799389),(285,31133566376633007601950745),(286,103366039732276),(287,97867541938228),(289,95118292983860),(290,116556621946973),(291,103366039601204),(300,846774597487591476),(301,103365100077108),(302,51509349549918677013035279974718914564),(303,216057927548972),(305,12282388532),(309,851282595698409525),(310,508960090515701777),(311,12550823988),(313,11843201538727830822919),(314,139100905775156),(317,139100905906228),(318,9445872513898733871156),(320,103366375276596),(324,3210116313280386867225),(327,100615381483572),(328,1842018978516606982),(329,103915527053364),(330,89464348038143194538647559),(331,3800421137435417001991),(333,12819341489),(334,100616321007668),(337,32439284269078),(338,103363288014900),(339,140200014716980),(340,594258371649983508743396671508),(343,33853243727977340482306097),(354,31133308234798268361678855),(357,77380144830940816776470673),(359,508960090381336593),(360,97868145918004),(362,1744920),(367,139100905914420),(368,100617059221556),(369,1031422181135917108),(370,124807187562548),(373,124805576818740),(374,623988277066311086771828523061),(375,31133160660864922755940356),(376,227796987340456418969676578828),(377,15385147569556373119061),(379,3209972179399069605907),(382,3210012722242485690388),(383,31435871731111196889497625),(384,1148557009375043636),(385,959364588843016244),(386,104465886666804),(387,1031424931592904756),(388,1031422181739896884),(390,959367336950997044),(391,77380587633869427754893521),(394,9408924942419383951412),(396,1153060607123234868),(397,1031424930250530868),(403,103915594154037),(404,9408979020803647176756),(405,5608481308422950846488),(406,15385134030717125541914),(408,117110606028852),(409,1148513574035103796),(410,103364630306868),(411,1031427681043161140),(412,783716505653289012),(413,139102516387892),(414,9445881522747860590644),(415,76473782494107423305220253),(416,139098758209588),(417,1044961021926613044),(418,139100905914525),(419,140204712583220),(420,8892375604550803234868),(421,86321663098932),(423,1031427678694064180),(424,77380661434356521609183406),(432,1031441424602669108),(433,100616455241780),(434,4648863265240792809516),(436,140200551833772),(437,137999716352052),(442,8560320691626505961524),(443,129359232068292832569778208),(444,841892317138354110433968857093),(457,14227914836),(459,7261909813400476285068477719035982),(460,59243416400322270162124933),(461,14942110411429681086468),(463,130870905955238420970831904),(466,34155954712645874571542550),(467,37783101241478125596180500),(472,5192928280801130306443336580513926),(476,224306412503116),(488,279804675418570045929589809177),(490,628946386297930151885222052014),(492,594278926303732231058777817224),(496,140204712763580),(497,130869430089588641271906329),(498,4888627757517009094939016997478540),(499,77380661380305079206600861),(504,125351909728297),(507,2287643989510319243286),(508,4685936918815998140441),(517,257506036793998641153001570312),(526,871611341558262915737674432588),(527,72846082454832482526281868),(530,77380144799411770892746909),(542,9408825870374407446678),(544,107598235323386772274356229),(547,38388006967746290587664416),(550,1032512118910716580204273639445),(554,7707625167042290613445145177653268),(567,1744992),(572,1153061709319430239),(584,13577312604388730871825),(585,1531276106215890964),(588,140204511453359),(590,38388006967723750129573908),(591,140202431127709),(609,222105577119788),(611,14906410433261292822560),(614,8080633258976881049740),(615,9445872508950931685533),(617,123709890871453),(618,255041944849045820856086970372),(620,121510330744989),(622,1878056573507805204),(623,37782510954696407427350560),(625,572025878327312416),(626,572025878327255072),(636,1837537923642941517),(637,26297272838396777641328665),(639,1153045214363517085),(640,34156250045217882449068076),(644,139102919516317),(646,1148557009375387855),(654,1819630179841876000),(659,85772108308513),(668,9445872513898264248477),(672,4612077878327770497053),(674,631425892784452860511542124566),(679,279245718563242001),(683,779215654804922503),(690,70126147137343280272146580),(693,3468379716618840866835),(697,1387137825644060713),(710,28412966733120985450618902),(730,707145415577936006),(735,1139543212782469326),(736,7010469897273833840782),(737,140204712902846),(753,38387490413869084560539692),(754,436900847075852320),(764,11363649242107593523206),(769,12987016787981905371153),(770,77077913344508114605678737),(774,314470926191647330608160948256),(780,1008892084880678937),(784,860288146155643045),(788,140202699579596),(794,12545173129390964776980),(795,122106193677439773855449108),(797,9445872513899338244253),(801,1022438075987951764),(812,1022593785491953435013056020567),(813,314474552969070140199497277476),(815,10330559516384881221654),(816,4612235510914549522457),(819,983009019209883096316450643986),(823,111225344864159682556985361),(826,31433842382079911780335633),(829,1441214009675595793),(830,111225787599528250737033264),(837,279807698175895012607363776544),(839,1843284),(843,1148550411231920273),(847,563003285104361501),(854,1153061709319626942),(869,29319845686869884097708052),(870,216055242866692),(871,1153061709319733421),(873,1744982),(874,213858904293420),(875,222652312633348),(876,3318039),(877,224851335888900),(879,563017030140936221),(880,1126024165952250003),(881,3320792278522472734724),(883,11843318661460032880688),(885,216060075294796),(886,17531416839961858464342022),(889,3318025),(891,2400525),(895,3350799),(896,3481873),(897,27203967239144241109311494),(900,13208337187768711176199),(902,6896247072203837765527830072967172),(904,7748766888976957276835357435682910),(907,3449113),(909,3514649),(910,3547417),(911,3219739),(914,227806659927749071908561387532),(915,3514653),(916,3547421),(919,15571099774),(921,3252519),(926,1265558230038773780),(927,3481897),(929,3547433),(930,222657145061452),(931,31133566345106709893292054),(932,704596),(933,222105241501740),(935,1878068121400131634),(940,32644797613767974040444964),(949,3547447),(958,3547457),(959,3252549),(962,10367642179909597126688),(964,3318085),(968,169328750534676),(970,3318109),(971,1819630178901876768),(973,15385052987364913618985),(975,11807303344999421444116),(981,2793793),(982,31434026881047496273068040),(984,3481957),(986,13023815693936053395461),(990,3514711),(992,1783494178157273166),(994,17114325164),(995,4649011904371877331020),(996,563012082606710825),(997,1878069770264682532),(1000,9663946777),(1002,175928370339857),(1005,849282180840613479260470698078),(1008,77380144799411767671398493),(1009,3449189),(1010,1031444175731146949),(1011,13134568225872583925796),(1013,1711436586065731685),(1015,3449191),(1018,125732122554547016065908743),(1020,3837386685925652897799),(1021,216190375977730068),(1025,227807264501402406704572997652),(1027,1153061708514320556),(1028,3481969),(1030,1032473428561937776667439472646),(1033,196266382622740),(1034,1148555904158957620),(1035,1148518522240204950),(1036,3209981195944173182996),(1037,3579060193707361017881),(1038,1955517018993661739016),(1047,194071385808913),(1055,1441221702901375008),(1060,31435871731111196889522201),(1061,15053106167432971141196),(1068,69218862224589580804358277),(1071,1076464776828543126),(1075,567647482749549504034091789423825937645646),(1076,32644797613766874059014164),(1082,6896712539471997906047565113270292),(1086,4686036006804832837680),(1090,131956831232041),(1093,37480131907821365780660252),(1094,59243416400319521383055493),(1096,105015844151461),(1099,100617260753062),(1102,8560320698774942154901),(1125,1035945576267300947),(1129,4612240023311276949550),(1130,84628386433217747979804692),(1131,871606506408458838675701743645),(1132,37480131907821365579317276),(1136,4169459613798484394001),(1141,12618036870511105556559),(1143,141304357945456),(1144,123622995624112820179902484),(1148,1720444885033271358),(1149,1540282755446382614),(1150,1878069770868924493),(1151,10330361346456203501573),(1152,3416421),(1153,279807698323500494243930701892),(1155,1387155418031472665),(1156,1387155418165714969),(1157,3383639),(1158,3383607),(1160,3416445),(1161,4612172460519632535584),(1165,10330415394599735599109),(1168,108203030288100962368938063),(1169,1265563178176782358),(1170,11843381705806361255968),(1173,1085487370991141009),(1174,117108525670534),(1175,123625283020393902612987908),(1178,6382978816356022435886),(1179,3383679),(1181,10268893316),(1183,1387137825643929625),(1184,1387154318519672857),(1185,140204713017564),(1187,1253460),(1188,688152),(1189,1253472),(1190,786456),(1191,2892061),(1192,175924880678944),(1193,42207877481547381159018757182532493448),(1194,13208364209916567248966),(1195,8449599694784917708883),(1196,29319919527919614859411478),(1198,15053115173532311601228),(1199,123323420617480157859676189),(1200,14093884491596093415511),(1201,140198000640052),(1202,96718234938697844852711456),(1203,140200014823574),(1204,140200014921878),(1205,3416405),(1206,140754602909886),(1207,6567725519855788933144),(1208,29319919527919614859722784),(1209,3514721),(1210,8191322751510859112615),(1211,84628017354219986402648089),(1212,1842001386330562566),(1213,3449173),(1214,115465033918161135642271766),(1215,1153061709319864508),(1216,465559453355915472362194644924334820499478),(1217,12544348967910376710169),(1219,10846928735012546469897),(1220,2629943),(1221,4685720720192743718944),(1223,3416373),(1224,8892267488468502978696),(1225,124825465155388385798840342),(1226,1860020734655873062),(1227,84122572824711),(1228,4686036006804967112745),(1230,14130714927699797540944),(1231,12618036868861837647879),(1232,1855536379099480096),(1233,3320765255823988736044),(1236,175924612112401),(1237,1540282755445891091),(1238,10469253145),(1239,9445872506201682968733),(1241,9445872497403912134830),(1244,125359425880088),(1246,25692699239112873404039188),(1248,1253462),(1249,1030089729150913121982588534788),(1250,257522057164249056065618214932),(1255,210560637861920),(1256,9408979020254427988142),(1257,3514709),(1258,17114833128),(1260,3383655),(1261,4685909893919564873760),(1263,139103053660317),(1264,1878047778421514260),(1266,1148557009375502524),(1267,1787975784867209222),(1268,85838345315523856779345932),(1269,1144052860663226554),(1272,4612140932570307436576),(1275,3121461),(1276,14967038078),(1277,3121509),(1278,117107988676660),(1280,1261030437329993745),(1281,176475173437460),(1282,1843224),(1283,3121463),(1285,1711436586065551445),(1286,13245334269153927553118),(1287,255044968012293734397450125334),(1288,4612194984565083021344),(1289,38388006895683750760792096),(1291,1824004580007124998),(1293,571987392802979862),(1294,8322211925),(1296,7140200499893041555769980992454688),(1300,14906410393677867614240),(1303,1724930340168548422),(1304,1153061709319749852),(1312,79172421296209),(1313,3449129),(1316,968374535333134468),(1317,127008962437172),(1318,26297272838392927807021076),(1319,79167588868105),(1321,4612235510914549981264),(1322,4612235510914415722528),(1325,100615448477828),(1326,169328482099236),(1327,100061396803607),(1329,1085493419445952708),(1331,154485544845344),(1332,12987070831176964505625),(1335,169335864090677),(1337,314473646274736963220564008998),(1340,563012082002665504),(1344,4612194981816908029988),(1345,4686035998007800291353),(1346,3121495),(1347,1153061709118447806),(1348,4685968444013389733913),(1350,7674638256168252833927),(1352,4686035998007800537158),(1353,4686035998008136097824),(1355,138551150108828),(1356,4686036006804967055408),(1357,436900847075967008),(1358,4686036006804967432262),(1359,563017030140674077),(1360,4686035991410394767380),(1361,279252317310812180),(1364,4501446954581060010003),(1365,34156213174255427869024288),(1367,4612235513110284541984),(1369,940940827135494306750597283869),(1370,563017030878871584),(1373,1855536379099578400),(1376,1711436586065731629),(1377,21476286496),(1378,13134644792563942072388),(1382,1873612350461542432),(1383,3121493),(1386,218254266122244),(1388,563000536660877332),(1389,1873515038850056200),(1390,115154243070420634778779670),(1391,31131979875570177766735876),(1393,131956697178221),(1394,999917328870719671),(1395,16980443262),(1397,563000536660877337),(1399,279807698323500495343442067494),(1402,15385147574503235821645),(1403,4685909891718528237593),(1405,855784546192687254),(1406,1148557009375371469),(1408,999917328870793351),(1409,1535796200598241372),(1410,4686035998008269864989),(1411,29319919527919614859599897),(1413,15385147566807795408964),(1415,3547445),(1416,81917106159640),(1418,34155954870289456265691158),(1419,309514329408786528776199782420),(1421,11400659863432038375468),(1422,563003285439946777),(1423,217707194990636),(1424,1724948484660666392),(1425,1459212463857246217),(1428,187475122028636),(1429,9408979020254293754028),(1431,217709342736460),(1433,176480005750876),(1435,208915598639187),(1436,1878069770264944708),(1437,38387896273771601955577894),(1438,4169450606599229636625),(1439,309510702520422038815782387732),(1440,12544348973408069525572),(1442,1441221706256932893),(1443,14056905430107952029764),(1444,12987070831177568067609),(1445,72845455256526777952116878),(1446,12987070831176628543513),(1447,3320792278522472734741),(1448,1148555359906676919),(1450,10330415389651463372805),(1451,27808430166941764950343700),(1454,10330424401798990340103),(1456,2629913),(1457,9298113844446847803421),(1460,1153061709319880894),(1463,175929444081696),(1464,117656267792479),(1465,1139532216055480524),(1466,139103053717710),(1468,9445881515601102069975),(1470,12544348973407935283220),(1471,216190375977730056),(1475,62870636653085369849487502),(1477,1878069770264682516),(1478,27917795360),(1480,1044931881580167208),(1481,1955580069388444942356),(1482,4686035998007800537120),(1483,29319919505397767626555414),(1485,4132561619850535206916),(1487,131403921899695),(1488,954848891298914397),(1490,4685968442362444513312),(1491,3023169),(1492,13208364209916567396390),(1493,8486457093106046279701),(1496,37783101318059662709833774),(1497,208915733127260),(1499,4686035992510107721753),(1500,6494006103054195196039),(1501,954848893111279751),(1505,9445881516150320775340),(1507,37783101318059662709923844),(1509,140200014921881),(1520,27808430103891370167140360),(1521,29319919527918515347783700),(1525,77380661420845722727334094),(1526,123622995615113317506555912),(1527,1153061709319749822),(1531,1837530776884428881),(1535,1761364),(1536,77380661434356521609445582),(1541,1396163717401862163),(1542,1396149973036507155),(1544,12987079838376621940768),(1545,1153061709319692478),(1549,8191322747111268819079),(1550,1026918033095172228),(1553,29058531360),(1554,108202698242202934377373737),(1555,7674638264415596716172),(1556,1823973793681547270),(1557,13208440776058035019846),(1563,12987016787981905797152),(1565,12987070831176964505632),(1566,1711437685778686053),(1568,8892267488468502978700),(1569,208915598639163),(1572,4132476041012858945552),(1574,29058646048),(1576,3099395315889445421062),(1579,1153061709118578863),(1584,114861087508177387602452557),(1585,10330559509787811454981),(1587,886471457437845056170932953120),(1588,1153061709319692471),(1589,1135029716073300092),(1590,13134568226422474448964),(1596,881516070503235683983752314957),(1600,279245718563225617),(1604,14020966716625668907040),(1605,89464348029139843910148101),(1608,115465402853036562720612384),(1610,14610325754071686414352),(1615,222105241526313),(1618,572024229194088480),(1622,1531276106215891012),(1624,4686035998008270356512),(1626,2140043011473245519876),(1629,1396172513025081391),(1631,37783433336941040001228877),(1632,421967249968925371922678417641454482661380),(1636,1824027674583752780),(1638,7674638256168252850309),(1639,175924880547857),(1641,12544240884268098854917),(1643,33853944789819433645621292),(1646,9445872513900143747292),(1650,15680241429891131244592),(1651,37782510954692559136620573),(1656,279807698175895011507852148768),(1657,4685864854622742945817),(1658,37782510954696409709019158),(1659,3689691126247949647876),(1661,62870636653085369849487496),(1667,17181843685),(1668,17114734821),(1669,5903665252851260727429),(1672,6457112614906776092808),(1673,100615448576132),(1674,12282159236),(1676,16980517093),(1682,8265136760400524206236),(1688,13134590746619634556964),(1690,4612122917624860639254),(1691,12617964804669589348377),(1693,169328482099220),(1699,12544222866020157857817),(1703,9445881516150320775343),(1712,1153061708313141438),(1718,4501446951832146821140),(1720,11843246591219194896409),(1722,279253416822439958),(1724,1720444884832075831),(1725,9335137996365948010660),(1726,1396185707164614678),(1729,1616862088905768998),(1731,175926021431321),(1732,5111761501465224958596606862622853),(1734,1261023840260243476),(1736,1153061706366836926),(1738,11437553330685045284889),(1739,1135039063399170237),(1741,13577312605488242360361),(1744,38387453493361538668937248),(1745,72845344589573134576918664),(1747,175928370511901),(1750,1148557009375502556),(1751,126457663250599),(1760,6287802009404685512048074960191492),(1762,1837528577726980174),(1767,1878069770600489028),(1769,15237433991081979469849),(1772,15385147558008279416877),(1773,39881687938962269401209586782362058898),(1779,1153061709319692351),(1781,17114734824),(1783,17114661089),(1792,131957302001805),(1793,12987016787981436035104),(1804,28412966877236173258014740),(1812,1396163716931960851),(1814,84122774061188),(1817,140204713033950),(1821,1720444884026613847),(1823,38386900045993434027507756),(1826,1387155418434150425),(1828,123709689569425),(1830,1585320401457225760),(1833,5772050456),(1835,191870819483724),(1840,1035927981732978822),(1855,1783478785128718412),(1858,9408965508355497320620),(1860,3763541157889266212870),(1861,11437445230550093045801),(1862,14093884498193834369086),(1863,38388006967746293205024816),(1866,15237433991081509568537),(1868,116561924366485),(1877,31131795439656287464644612),(1881,1153061709118447799),(1885,4686036006804967055413),(1887,1616862093603905637),(1888,4686035996358532849689),(1889,314473646385412919117069566022),(1891,4686036006804967112752),(1893,1396149973305188390),(1894,14093884496543895789647),(1898,210015244632123),(1905,1842020078028251140),(1906,208915598770235),(1910,175928370511897),(1913,1787968085936906244),(1914,222109872152620),(1916,13208422760010325221414),(1919,116561924366473),(1925,1012738319093439253095324467204),(1926,115465033918169381509677135),(1928,93997672215712058747043860),(1934,945862663279975253389777682526),(1935,1783457341564633129),(1941,1387164214124453908),(1945,1387137825308483604),(1947,7305658333200229924999),(1953,1216014784571498502),(1955,119860458823823),(1956,7261375016351812373411957227986948),(1958,14631403599),(1960,15237573608719084118071),(1972,1153061708514443439),(1989,6494042131851214160008),(1992,12819292332),(1994,17114587340),(2005,126034354081518715711144013),(2008,83568588398613),(2018,77380661434362018496241847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753221 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca1d4cb9f0bf5 0x78431982f513ee 0xac40287ed1502 0x261c02040338b0a) (w 0x2c7c384873302a2 0x20b45878e450bf2 0xac401980590ce2 0x14dc07785a50706)) (q (w 0x1c543ba8a8103c2 0xae2c2802b0fda 0xa4a019c2eb0ab9 0x2a02020c1ab0352) (w 0x12d40c7405983c2 0x13f42648604831f 0x31b44fd84548353 0x242c38b80ce8357))) (q (q (w 0x369a067c7730eee 0x1d1459780cf098e 0x12dc25384f10372 0x2b54614856a819f) (w 0xd6477a8b1f0332 0x369c4a8883f11fe 0x6e406789250f0a 0x36c2b540cf89e2)) (q (w 0xeb631886de83c3 0x18d21d7c1c70849 0x3a321d9c98f12d6 0x360c77c400b8016) (w 0xede53983b58c66 0xd121ddc20b1675 0x1a0c34289df0932 0xa6c31343bd8cba)))) (q (q (q (w 0x11346e743bf96d2 0xe21e4c4b115b2 0x7e60fc855f0506 0x1582141c4b91715) (w 0x25f21eec5bd03ee 0x23c21efc90b126e 0x36e38b866701b6 0xfa6478819912f1)) (q (w 0x242c4ec895508cd 0xfb627785d7073a 0x5ee290894f02f5 0x393441b8e3b11b1) (w 0x11a44ac87cd0f7a 0x2c5427885d507be 0x13c42ea83de87df 0x19743528fc487bf))) (q (q (w 0xfd60fb825887e7 0x2c3c58d882d1581 0x241c13a43fd8ca2 0xffe3498f1d0c66) (w 0x2d12200c225044d 0x4b450e44039ae2 0x3e61f580f8825b 0x2874219896b10cd)) (q (w 0x373c2a487ca87d7 0x101e48884b10cee 0xe0a12cc0d904b1 0x200a053c0a70152) (w 0x287425e843301d2 0x300469281088153 0x102600086b516f2 0x1a1a10cc5030431))))) (q (q (q (q (w 0xc9e32e8351064e 0x52a1a8ca0d1855 0x3a20bc91b0dae 0x109643f807700e2) (w 0x17544ec89370189 0xcde19b887e818b 0x21e2217c6531415 0x207221acba116c6)) (q (w 0x105a21dc0eb00ca 0x1df438e8743052a 0x178c5d4838c852b 0x8e43c484af137a) (w 0x10dc1ac82b30482 0x52c60882db018e 0x10ec20b837d0706 0x1d544ec881d00c2))) (q (q (w 0x263c3ba897313a6 0xbec3ae871b02a6 0xe14201414b837e 0x1a2c1cf880e8473) (w 0x52a120c2bb1b36 0x1d145d28ef503aa 0x128c120840f0a32 0x6fc15d8589095e)) (q (w 0x2f8a120c0ef0baa 0x1c5c43a40b38166 0x2f43ba877712d6 0x33c420a840f0166) (w 0xf0431d826a873f 0x25b41308265007e 0x44e886ad0b86 0x1a5201fc6b50cba)))) (q (q (q (w 0x296c0ba4265933a 0x3bc5c9426b860a 0x7c60f8887e8807 0x10de07e8197047d) (w 0x21aa064ca410191 0x287221fc8ab0966 0x33ec19944439682 0x21fa222c991062a)) (q (w 0xe740af407380e6 0x95612a887e8893 0x113625c81b714a9 0x67e28984d9033d) (w 0x114e293861910b9 0x2c4222ac4331541 0x252c14781b9028e 0x66c0c244578266))) (q (q (w 0x211a0c2c083054a 0x21720cdc83b037e 0x2ee2152c1bb0382 0x21c00782811122) (w 0xd9c08780ff0526 0xa3c19182e11f22 0x66c0d8826302ea 0xc7a1b3c457054a)) (q (w 0x3e4414980291a22 0xb44123823f0106 0x66c1b38d15021e 0x115c0d88263054a) (w 0x109c269818686cf 0x20c666841f0842 0xa64007809b021e 0xdb418f8139027e)))))) (q (q (q (q (q (w 0x43c0c2418784c6 0x6c40c382931a2a 0x115c42b418586ce 0x6160c281878fa2) (w 0xa4c1218335001d 0x107e0ba836d1f22 0x155c5c38c1d0479 0xdb47c88293060e)) (q (w 0x25c0d38e4902ea 0x6140c3841f0012 0x26b40d8826306ce 0x22d20c2c45710ae) (w 0xb202bc8b300ae 0x1af404a402d93fa 0x61e4c18a1c812b 0x28720cdc2a50335))) (q (q (w 0x161449041a79522 0xd9e00089d0854b 0xe6220fc1cf1a15 0x73410c439980ea) (w 0x8665db8a1c839b 0x2872210c13b1439 0x1ae419e442795ea 0x49e1098126867b)) (q (w 0x28720cfc111033d 0x12940794457972a 0x9b620c826c81e7 0xefa020c1c50081) (w 0x76412e43bf8d6e 0xde6076837884bb 0x21fa1cbc585072d 0xb1c43f445b8b3e)))) (q (q (q (w 0xb26164887e858f 0x21fa0f5c1eb10fd 0x167443f41e983d2 0x118e2cd887e88bb) (w 0x21fa166c2cd10fd 0xb0443f42c38586 0x1ee03d887e8583 0x21fa03cc07910fd)) (q (w 0x1c443f407780ee 0x7be0f7887e80e3 0x21fa10dc21b10fd 0x7b443f421d843a) (w 0x7ce0f9887e83db 0x21fa126c24d10fd 0x94443f42218442 0x93e127887e84a3))) (q (q (w 0x21fa12bc25710fd 0x8cc117425384a6 0x7fe11981fe845f 0x16820fec23303f9) (w 0x28741f742338466 0x1c540cc841687df 0xf1417744718eea 0x1f642218d371876)) (q (w 0x37c07687b30f7e 0x34d42198b1707c6 0x30a1f1c1bf0246 0x11ce04282c700ee) (w 0x1b8423bc221001d 0xcca245c0a1064a 0x43c121836b0932 0xd6c5338bec821f))))) (q (q (q (q (w 0xbc431c87248487 0x4e00b80190026 0x1e5a178c4b10ced 0x9c2b244959406) (w 0xb0461344978052 0x24c1ab825c8933 0x1cfc1888e291976 0xb5c3aa875b121a)) (q (w 0x8bc18f40938416 0x48c3a3425d952e 0xae3e4802a8623 0x95224dc9cf0d29) (w 0x95a252cb911cc2 0x95e19283230c42 0xc94253c21b04cd 0x12ae40b836905ce))) (q (q (w 0x25a44b382e908ed 0xff62ea83fc898f 0x3a264c1f10539 0x1cc03c824d086e) (w 0x327c2618eca849b 0xda418244cb8566 0x13460f781e9001e 0x37aa26bc45b0145)) (q (w 0xa6c12844e188b6 0x3aac09244fd863e 0x12a43368d6d05b6 0x274c3f384510b62) (w 0x1d6c3ae89d90f62 0xbec1c383890eaa 0x14dc2c381db138a 0x1eb2092ca1d0866)))) (q (q (q (w 0x2b7a032c06503b2 0x1dcc49b80c51daa 0x162415d8ef506f6 0x53420b40c58baa) (w 0x1cfc38d87750496 0x3ccc3ad875d131e 0x19436b80c503aa 0x267a062c2bb0b12)) (q (w 0xdc0fe414d89e2 0x118c0f88560806f 0x21c163828483fb 0x7b42ad424b83da) (w 0x9fc5c844178b8e 0x7ac23b427984f2 0x7a4140425784ae 0x8840a2836284ff))) (q (q (w 0x9ee13d827e828b 0x2262047c08f0771 0x61442a427f98d2 0xe842b64451837e) (w 0x30404480988743 0x2d2a04cce49151a 0xb7419644779e8e 0x1c7c12f81670caa)) (q (w 0x9420b3c2bf0ea6 0xaf4337425f8406 0x92e2e3824a857f 0x10bc59785ab0ced) (w 0x2cdc5be432d8f82 0x140e258896b1222 0x93e18e829b049d 0x18bc67b85d70741))))))) (q (q (q (q (q (q (w 0x19dc33985ab178e 0x24442588dcf085e 0xa141eb842c863b 0xb1c04380c30172) (w 0x11e1638046810f 0x9841b7885f1d09 0x1acc0d089748187 0x190406183250642)) (q (w 0xa1611a83f48343 0xd3a1d0c2e51139 0x12d461b434f8696 0x142c0b8804087af) (w 0x2fdc744892e8083 0xbc20b8c40f082a 0x335a1facdd91736 0xdc445343cf879e))) (q (q (w 0x143e16b8572882b 0xbc46e78c43079d 0x2421e7c9110962 0x28a2048c6d7142e) (w 0xb1c5c345138996 0x1aac04e83fb0f8a 0x21a1fdcbeb0d5e 0xdcc3e2829303d2)) (q (w 0x36bc02a847a810f 0x7c4231825280ab 0x6860d0832084a7 0x11ee45881f310b1) (w 0x6820f3c7eb03cd 0x3d1c06041a18286 0x368c49581c51b46 0x5bc0d240c1859a)))) (q (q (q (w 0x12ac130836682df 0xd9e16c8aa2834b 0x6961f984750349 0xc9413482e7094d) (w 0x31ac0d043f38642 0x68645388e9082a 0x1a244d185cb1e99 0x86c133834504d2)) (q (w 0xc84192864105ce 0x9a61aa835906be 0xafe33d8ba7057d 0x69645c81a50211) (w 0x103c04744158942 0x1de223acda1174a 0x146405e808f19ca 0x175423a80bd89e6))) (q (q (w 0x12bc25180011166 0x105407781bf06ce 0x50c284826888eb 0x128c250847504d3) (w 0x22d41008415095e 0x2443cf84c2882b 0x11d63be871d161e 0x422253c5110211)) (q (w 0x1284284c8b913f2 0xd9c05e81ca8a2b 0xffa05ec4af0946 0x1f342d18b0f126e) (w 0x103c291815b0fb2 0xbea0adc5d509e6 0x1dd44c789e1015a 0x1d144d1851d0102))))) (q (q (q (q (w 0x2f41ac835f02b6 0x128c25088a30baa 0x40df80ef095e 0x105428a82010046) (w 0x71406040bd916a 0x2f626b80bc8183 0x278417d8f2b0159 0x324463340ad931e)) (q (w 0xffe3ec87f31072 0x128c4d180ad1719 0x28a20ac367095e 0x8c10040a38b06) (w 0x142644c84a10a12 0xa1c24d864f067d 0x72c2798415011e 0x12bc25184a106ce))) (q (q (w 0x175407788b104d2 0x69445988570b0a 0x42848481116a 0x128c25780bd0146) (w 0x6fc10040a38942 0x1df428e40a38146 0x236426283ff0f2a 0x28e0518bfe817b)) (q (w 0x16fa0d2c4a710c9 0x14344a181090a0e 0x11f4051843e8397 0xadc00e8cc08147) (w 0x32ec52e8d3b06ae 0x1dac5878eed0706 0x193200ec2d70efa 0x11f4122426988ba)))) (q (q (q (w 0x100c1cd8494848b 0x22da19fc0ef05ae 0xcfa051c0a3048a 0xcfe16b8403023e) (w 0xd9e1aa83f31de9 0x5ca1cdcf9115f5 0xfce45881db1026 0xec431f805502c5)) (q (w 0xdc40a1820d0d5e 0x18a202ac6bb0002 0x197408486b50c76 0xec600088b282c7) (w 0x22e21ffc4a711bd 0x3ec21ffc3ff02c6 0x40d044038902 0x6920d0c40302fe))) (q (q (w 0x12840d08481035a 0xffc45b41a18806 0x21a20d0c4a10342 0x58c2d188dd03b6) (w 0x68447288e71286 0x215a0b1c4030942 0x58e24081630482 0x22d20a5c1db0295)) (q (w 0x2ffc259886b02c6 0x58e1d882450146 0x18f46bd80370ab1 0x1b042cc85b919ba) (w 0x133c13088b1006f 0x68645b84a10d82 0x215a02ac51100a9 0x72c45c8fb10296)))))) (q (q (q (q (q (w 0x12040d088b70942 0x58c5ff844b087e 0x28e05182450762 0x1c420b1c34d0495) (w 0x22ba0d0c7ed1066 0x26a2051c47f0146 0x18920d2ca0116c2 0x2242dd8c410bfe)) (q (w 0x3d220d6c1c50852 0x86c1cd41cb8a02 0x2860508325082e 0x74405c80990b69) (w 0x22fc11d889a8133 0x3e2a11dce530726 0x175413242418582 0x1c540098b54848b))) (q (q (w 0x4e07383b3067e 0x1f643da811f08e9 0xb3c20c86030d96 0x26ca125c0ef037e) (w 0x1482132c2c1068a 0x1f6428e8e031992 0xc9638d871d0ef6 0x1ac4b587cf0c05)) (q (w 0x1b640958003018e 0x1c32001c03d0de6 0x1dd44c7896b06f2 0x197c01e80030a3a) (w 0x3bc0df832502b2 0x148407c85248007 0x1c74488877b0fb2 0xf4201ec7150e36)))) (q (q (q (w 0x3e44050407d80fa 0x215c0118002818f 0x28c5ff88b508ca 0xe45c847f115e) (w 0x3bc0df82bb073d 0x221442b88b30baa 0x22d423e88ab0002 0xc45c847f115e)) (q (w 0x7141fd40038146 0x4c4fc884110d6 0x9fc45a868d0496 0x28c32e86b5037e) (w 0x11f445580030002 0x215c455802510ae 0x4e23f88af08fa 0xef4011c5c70f89))) (q (q (w 0x3bc0bf88b11826 0x6fc03e886b04fe 0x22d400088b30d6a 0x11f442b88ab004a) (w 0x11fc0018013115e 0xf40ac40038146 0x6d41d98ada8027 0x1204001403d81de)) (q (w 0x12745d588608007 0x3bfa03ec35d1d76 0x7b45c8856107aa 0x3e613082c90b7a) (w 0x4ae12882311721 0x2c740bfc4d7116d 0x346445b41ed9156 0x11f44558b1d0463))))) (q (q (q (q (w 0x22aa125c857031a 0x11f40f64025804a 0x98642b818d03db 0x22c445580ef0295) (w 0x98412580011166 0x63445c847d0006 0x379c11d414b90ae 0x8ee00186bb08ca)) (q (w 0xecc3b18e8b1131 0x8ec0778c1306aa 0x11f435d80011166 0xc0a58d0903da) (w 0xc0a580550146 0x215c0c6847d004a 0xf3448140038902 0x15646c888b07a6))) (q (q (w 0x28e1ce84f71d85 0x52e1e683c71205 0x19441ce84f706a1 0x7b672b84c0831b) (w 0x7b20a5c3d30295 0x8ee50e848d09e2 0x7b40dc80e70c6d 0x1560a580550e8a)) (q (w 0x1bb41af82b106f5 0x1d3c3f782d91752 0x20cc41a83a30efa 0x123c4b083511072) (w 0x8ec02780550cae 0x14dc0a58081143a 0x77c4e1404f8baa 0xb6c7638ef5015a)))) (q (q (q (w 0x391417a82fb011e 0x1d1421980ef07fa 0x195402240558772 0x1ec42ec85011052) (w 0x14dc2d28c6d1206 0x78c38a8b54808b 0x1145a786e31646 0x54a022c5a500b2)) (q (w 0x6fc2c640598312 0xfb420789a08103 0x52e3738382815b 0xe7448587c711f5) (w 0x77e48482890eaa 0x4a02cc1bf00b1 0x4e0df80e70972 0x59a0f1c6bf07cd))) (q (q (w 0x263c48880dd003e 0x10c3b182fd051a 0x48c6ca835d1436 0x32d200fc65105ae) (w 0xf2c624404386b2 0x1dd44f48b4d014e 0x2dc5c5872712e6 0x13ac27784b90026)) (q (w 0x12d4104401381ce 0x39346288172814f 0x1efc3ec87e9029a 0x3bc0ed8587052a) (w 0x6f205bc1bf01ba 0x1a4a0a6c9a916c2 0xdb44a94167945e 0xe41c8842c82e7)))))))) (q (q (q (q (q (q (q (w 0x11cc04281eb0172 0x168c4894039858e 0x12e41d68970810b 0x76c1e740b98372) (w 0x137c3e7828b0566 0x12c42108a9b0bca 0x195454f41bd943a 0x7ae3a289a30986)) (q (w 0x244459c840707e9 0x7b62588ad901ea 0x8ee61e8a071af9 0x215a0f1c50503c5) (w 0x2aea125c3df14be 0x13e0568659009e 0x193413485831162 0x98600088b309e2))) (q (q (w 0x5644af80171e15 0x1c4c3e682fb1282 0x6843ed8659131e 0x20408e811901ce) (w 0x284458401789e2 0x5c306858506aa 0x175406282610c96 0x47409088b3116a)) (q (w 0x407380810232 0x5e42b84f10cd6 0x6864358b051171 0x22dc0d08b711171) (w 0x1b44a341a18006 0x1c4c4bb4261915a 0x215c0db824b1132 0x22d442b81b7002e)))) (q (q (q (w 0xc456886b1166 0x68445788b90002 0x5c0db8856802f 0x98200bc8af10d6) (w 0x21ac0dc81a10006 0x2dd200bc017115e 0x22641b883270d5a 0x215c43588ab1036)) (q (w 0x1b400b86b50002 0x1b44a38003115a 0x6864578003115a 0xba40618ddb16a1) (w 0xdc4099864105ce 0x30e00084e91796 0x92e456881b10ad 0xb5c4568541128d))) (q (q (w 0x22dc43580030496 0x20b4559424b8342 0xa0c11287750f9e 0x12e434684eb09de) (w 0x1a112c0e7116a 0x1c8417c817d0036 0x4840b58b0f0e52 0x1f643198655023a)) (q (w 0x7d43308cf502f6 0x39c0db82251692 0x12e400188ad10ae 0x6e46738946800f) (w 0x92c44c80070186 0x68400b88b710d6 0x76421d4007915e 0x54c1ef8712802f))))) (q (q (q (q (w 0x179409080428037 0x48406240439536 0x6e278801b0ad6 0x1a3a062c0031159) (w 0x5ee062816b943a 0x22aa0d0c2190d1d 0x9a424188b10056 0x6d40d088b90d7a)) (q (w 0xae00088b3018a 0x3ccc49f87910395 0x1dcc3ba89d9131e 0x2dbc03284ad097e) (w 0xac44282bb074e 0x39c000817b1166 0xae00388b5036a 0x21ac0158a05000d))) (q (q (w 0xfbc08c80c6800f 0x148472680bd0872 0x196442087cd02c6 0x175450e817711c2) (w 0xfe444c84f1037e 0x24b44ab800e8057 0x28408c813f07de 0xac30683550202)) (q (w 0x6fc2ea84db02ee 0xae1fc889909e2 0x13c40df8585009d 0x22c422e802a809f) (w 0x22bc1fc8899009e 0xc3c05f402b8762 0x714132809b1c02 0x35d44208355007e)))) (q (q (q (w 0x48c29c84e904da 0x1ad4084894305ae 0x136c45c88990cba 0xc45680070056) (w 0x1264420403f837e 0x12ac187826d032a 0x14e413484791c02 0x1ad408489430d9e)) (q (w 0x136c01f88b90cba 0x1c00188ad0056 0xe4176402b915e 0x22da01cc1110106) (w 0x28744a4402b8056 0xc01588ad007f 0x13e3b98b6e8057 0x6ca032c1bf07be))) (q (q (w 0x52c3b9888b1216 0x13a42d18b6f0bca 0x287445c81091286 0x3643fd40a18576) (w 0x2c5403280a0817b 0x162426d81bf02ee 0x20e44b040658762 0x6c4bc8c2317ee)) (q (w 0x6fc2ea868b0242 0x6e15d858909e2 0x2da42d185d31555 0x226435a894306e2) (w 0x48c00d82bb1172 0x136c1d8858900ca 0xac00188ad000e 0xfc45788b7037e)))))) (q (q (q (q (q (w 0x22b200dc003115a 0x6c001802b821a 0x22b450e868f116a 0x125c6c4401b8006) (w 0x19608881f3072a 0x20643cb827312f1 0x2fe68984c68143 0xe5425080850ac1)) (q (w 0x1174032c06503e6 0x112c33580451162 0x16c212847a808b 0x22c2042c5190192) (w 0x1142c1858500ca 0x2fc00886e3010a 0x1dfc05088990202 0x1c73f87450772))) (q (q (w 0x6fc00d844b0cd6 0x13c445c84ef09d6 0x6fc0c780c50762 0x9a445840458036) (w 0x19ac346800d0d8e 0x3744cf819c80cb 0x20643df87d901d6 0x79a00ec1bf003a)) (q (w 0xa2c15b83650caa 0x3bb41c1899f1356 0x1df458789111216 0x6fc3ec87cf0f9a) (w 0x109401c4085803a 0x1c0e28101017e 0x1484250801b0cd6 0x22e400e8899010a)))) (q (q (q (w 0x9b41d8884100ca 0x6fc00d80c5008a 0xfa200ec8b5115e 0xe63bb83b90e2e) (w 0x13bc0df8b6f031e 0x7d401c404589d6 0x6fc5b780ad031e 0x444283b1008a)) (q (w 0x22bc00e80c50036 0xfa406983b8803b 0xe638a87cf0fda 0x120c16a801d1169) (w 0x13d40dd801e803b 0x7e0918ec100ce 0x19ac012c025115d 0x1292022c01b003a))) (q (q (w 0x1ec4cb8b0f14de 0x7041968841105a 0x1edc36b879711d6 0x38c07a89e70eea) (w 0xa5c56c83c901b2 0x12c4219830b05ae 0x4140c881f880cb 0x12ac21e80cd00f2)) (q (w 0xdc426386410c8a 0x1b1c0e18bcb0266 0x117403288990c9a 0x445588b110ae) (w 0x6c00e866b000e 0xc02288ad115e 0x223471640658762 0x3640e98165132e))))) (q (q (q (q (w 0x1ec0e781931a62 0xe14420897b0fc6 0xbc402d8b3d104e 0x161445588570962) (w 0x1c1d880650b4a 0x22b4457801b003a 0x1d8a02dc003008a 0x3546e087f3063a)) (q (w 0x82c04982970a1e 0x38c21987c905ae 0x1962588ad901ea 0x1ee27880c31171) (w 0xd541b889991171 0x265c20f800f0116 0x1ec13688410266 0x2b6406c80651132))) (q (q (w 0xec445588570962 0x22bc456805b110a 0x1c0008003008a 0x77a022c01d0036) (w 0x12ec0a3807d0246 0x119a02dcaeb0952 0x22d2032c46909aa 0x1a40a44045808a)) (q (w 0x1bbc3ea8dc10996 0x1b343ba87630e76 0xa5c10581ed0dae 0x38c58e843305ae) (w 0x36441d4406981ea 0xdc429986b10c82 0x435e85051d66 0x1f600e88aa80f7)))) (q (q (q (w 0x145c000805b1131 0x12a425d805480b7 0x10cc32880a315d6 0x22e40e3807a80ab) (w 0xec402a8aeb0942 0x1c03e83b100b6 0x31400d8045003a 0x22d40228517129a)) (q (w 0x20c26680c0800f 0x190c531401b80ee 0xdc410683c10fca 0x298a00ec6bb042e) (w 0x1a5c31e84e707b6 0x1b14759821703c6 0x5cc12b839a808b 0x15621282cd1722))) (q (q (w 0x13a427789351785 0x28c42f78b7280b7 0x193203bcafd1c66 0x1f6003807b88b6) (w 0x31444c812300cd 0x6d400f889e80cf 0x180445b8067037e 0x1c03e86c50d82)) (q (w 0x1f435d88b9018a 0x88c03e401f800e 0x442454067800e 0xd9c19086d70c82) (w 0xe0c76682ae810b 0x1efc3de877d106e 0x3741778b9708da 0x7d4328805901d6))))))) (q (q (q (q (q (q (w 0x32c1ac8a93096a 0x484042405989e2 0x180402c8119023a 0xd54003801f0762) (w 0x31403384f10196 0x22bc0338b1d1156 0x19e003807d0d8a 0x15468a81110035)) (q (w 0x114c0cd80250202 0x51c00180670362 0x1b1436086bb08b6 0x22e400f800700fa) (w 0x6e003807d0d76 0x31400fc3f91131 0x22aa012c46f0762 0x314012889919e6))) (q (q (w 0xf043f28a62804b 0x19e68488b080ab 0xc4444c407d9172 0x1c01280c500fa) (w 0xda012c3b10036 0x1b0426d89af069a 0x10a01bc0070b72 0x2040f080cf002e)) (q (w 0x21aa021c4f1037e 0xde00d88b1006e 0xee40ea85e10cb5 0x3b8c36b874b05de) (w 0x4841af8359096a 0x2a4c0fa8017023a 0x6fc45b80590196 0x1374238405989e2)))) (q (q (q (w 0xdc0ed80b705ee 0x10c27881bf0762 0x180402c80c50036 0x3141d8801b000e) (w 0x6f4455403788de 0x1c30084f1037e 0x10e01b80c50036 0x1660d684ff0781)) (q (w 0x16201bc0371155 0x1b140e6842b0b32 0x22bc43588411162 0xe740b340598002) (w 0x162040c4f70bc2 0x10c3468007024a 0x2b6425081a51542 0x28741d8801b01de))) (q (q (w 0xde06280370866 0xf2021c3e50781 0xdc45c403d897a 0xa0c3e78b48806f) (w 0x4e0df80e70026 0x2d3a02cc4eb03e9 0x20343cd82c509de 0x7445885870072)) (q (w 0x13641e183b101b2 0x180400d801310d6 0xf0457e88b700b2 0x1aec10b8371041a) (w 0x6fc0038025006e 0x10c1f9401d818a 0x1e2c21480890716 0x5540c488f1149e))))) (q (q (q (q (w 0x4c43584d9003a 0xf0c57e88b7002e 0xdc410b820d0782 0xec400d80c50c02) (w 0x9401b86bb037e 0x22ac23788ab000e 0x114527803c8027 0x4940f188b110d6)) (q (w 0x1c00088b3115e 0x1b422580250036 0x31450e8b1d01de 0x215c009c0370026) (w 0x6e0098948802f 0x107200bc487002d 0xbc200ec7a31cfe 0xe1c2d78443159e))) (q (q (w 0x1edc0324025943a 0x22e41e4812d09e2 0x1c22d84331162 0x2b6407a80e30762) (w 0x4c4568a1d0962 0x1c033801b0006 0x2ecc5428064806f 0x38c21988b909e2)) (q (w 0x28742588ad901ea 0x6c0018013115a 0x18041d880690762 0x12c401b8ad9000e) (w 0x6c00188ad143a 0x4e00388af00ce 0x2b640e089e71929 0x20422b83a314a6)))) (q (q (q (w 0x180432881a709e2 0x9450e84b10866 0x6c0098007115e 0xec445c8003115a) (w 0x1fd44f3801c806f 0xda00ec58711d6 0xec201bc00709c2 0x2b643db87cf003a)) (q (w 0x9401b81db080e 0x180445784b10026 0x6c2198a1d000e 0xe00b8003115a) (w 0x212a003c21b063d 0x78c44c4013896a 0x3e440b78266802f 0x6e04e84231696))) (q (q (w 0xb0c10e807104a5 0x8c4bf401d8006 0x12dc1bb402397de 0x48c46a86cb0e36) (w 0x8844fe4025837e 0x98c19b84c909fa 0xde001845d03e2 0x2dd201cc46107b9)) (q (w 0x36b403b83bf080a 0x1ad42dc859913ca 0xb7c14f84fc807b 0x7c4131833704d6) (w 0x22ba021c00308ba 0x400fc8b3003e 0x11741a18043008b 0x120c23e88ad05aa)))))) (q (q (q (q (q (w 0x235a021c003116e 0x2b432c87730f9a 0x6fc4358885116a 0x13c400088990676) (w 0x4459800307f2 0x10c68c8483115e 0x22dc23e88ad05aa 0xf601e88b88087)) (q (w 0x250a032c45d15cd 0x1ab47ca8b750b8a 0x1ad41d283550b86 0x1ad418c886b036e) (w 0xf409188b9116a 0x226201ec00300ca 0x19600188b9068e 0x194237803d1165))) (q (q (w 0x22dc16a80430002 0x156a01ec47d115a 0x17541dd404385ca 0x65c081823e80cb) (w 0x1a6322834880cf 0x132033c00300cd 0x88412882550536 0xc0898284809b)) (q (w 0xe3c6cb855a80e3 0xf4335803305d6 0x1a403840338006 0x152034c0030b32) (w 0xccc4038c570c7a 0xc35d849f00d2 0xa4c00e803280ab 0x1214229819b0226)))) (q (q (q (w 0xd0c0f88067001e 0x1f200ec00308ba 0x1dec56140678a7e 0x54c54b871b0256) (w 0x19c01980d90226 0xf43358123003e 0x7416a86d30002 0x11740f883750906)) (q (w 0x21aa00ec8990006 0x26246c34033846e 0x48c105886b062e 0x120c00f894880d3) (w 0x1c636980010896 0xf0c02d83ad160d 0x12e4106896d0782 0x1a4435835506b6))) (q (q (w 0x6fc69a82a300aa 0x1aec091803d08de 0x7403882d51172 0x13a02ac3b10da6) (w 0x13e0df820b1d2a 0x13c50885190295 0x2c541d2835b1762 0xa8c44288b50576)) (q (w 0x401e81bf1a6a 0x7416a80550246 0x4459846f0da6 0xc14007401d9132) (w 0x98c1b889690272 0xe47c8404f8006 0x166468a8175051e 0xc00e826306c2))))) (q (q (q (q (w 0x111c1aa826a8073 0x61400088b31172 0xd8445a82bb0006 0xdc01e803904c6) (w 0xd840278003003a 0x76001801d04c6 0xde00780790949 0x265201cc01d1155)) (q (w 0x2a7c1be87730c66 0x1624032403d8372 0x82c2c483b480ab 0xa1202dc5d500aa) (w 0x19600183490c8a 0x10cc0c980f1089d 0x10a038ca1d0962 0x7c45c8827704f2))) (q (q (w 0x244421740438006 0x16ac1ab87cf0a02 0xb3c2928a7919e2 0x12c40e08419167a) (w 0x1f60df84e480ef 0x21600181c50889 0x2446218c8900a5 0x1df438e891116ba)) (q (w 0x6fc3ec87cf0f6a 0x351c3d5896480a7 0x2c43da80191c06 0x36340ac811b023e) (w 0x259200cc4b3037e 0x1c743bd87d91c06 0x660df80190e36 0x22e2044c6231721)))) (q (q (q (w 0x22b401c8d09025a 0x22d442b88990902 0x24e1d0825a8117 0x1f204ec23910d5) (w 0x1f445c40a18962 0x1f601c84e10962 0x293c13b825917c1 0xb2c31683850c8a)) (q (w 0x7dc2de83dd0692 0x29a4456840d025e 0x22e402983e30d76 0x6fc2cc80011166) (w 0xe403e80a10962 0x226404582310006 0x74049407d916a 0x804456408b8006))) (q (q (w 0x28601c8a1d0127 0x103c3ba896b00e1 0x1c602c869f0706 0x5842818acd0175) (w 0xc4137823f01b2 0x14419c826705a6 0x2e4402182550532 0x10dc01b800900e6)) (q (w 0x12c403e86010002 0x215c001845d03e2 0x13bc46983ea8063 0x179402c82870eea) (w 0xd3c1498b6f1422 0x1dc4204037932e 0x21ac58880370576 0x12c415d89c100e2))))))))) (q (q (q (q (q (q (q (q (w 0x14fc30088851166 0xc442b80030002 0xc601c807d0142 0xc0f8845d0115) (w 0xe640878190806f 0xc083804103f6 0x3c49d85c08087 0xa4c3e2809b0086)) (q (w 0x41c4cb834f046a 0x22e4420886b0006 0x6e424088ad025a 0xc601c80310382) (w 0xb0406b84251721 0x117401b82930912 0x10e001801d03e2 0xc644c803110ad))) (q (q (w 0xaec02a86331315 0x2742b040518416 0x1a34363868104ea 0x1c600186010a2e) (w 0xc01b8275116d 0x21044178a6880ef 0x145c03b80430192 0xc403e81470c02)) (q (w 0x89c45b40438072 0x1df4137823f01b2 0xaac13b838306a6 0x275421a8a970256) (w 0xe403880431172 0x7c422e80370c9a 0xc403e81bf0002 0x22e201bc003003a)))) (q (q (q (w 0x8a021c1bf00a2 0x22dc35a82750a22 0xdc45581690086 0xc03e8031003a) (w 0x318c5ae80908047 0x1dd43b187150a26 0x90c36a4043837e 0x6bc3c0878b00c2)) (q (w 0x310c07680df071a 0x25ac4888493195a 0x1494207815d0086 0x29e4029813b1c06) (w 0x82c15d84b107c6 0x1022021c1bf00a2 0x8c45b80538a22 0x22ac45c804302d2))) (q (q (w 0x145c29f803700a2 0xc403e81bf0c02 0x226400088b3003a 0xc6001823c8047) (w 0x91a01bc003047d 0xc12d40438006 0x1c6001811280a3 0x42a03bc00301f9)) (q (w 0xc08a407d8006 0x24600181968117 0x98a04dc00303c9 0xc13a409d8006) (w 0x28e001827c8143 0x5d2056c0030501 0xc14740b18006 0x2ee0018292816f))))) (q (q (q (q (w 0x83a05fc0030539 0xc15340c18006 0x31600182d08187 0xb82063c00305bd) (w 0xc17140c98006 0x33600180d68197 0xc02069c0031029 0xc11540d58006)) (q (w 0x376001830281af 0x2d2071c0030609 0xc18340b58006 0x3ae001830881cf) (w 0xc52077c0030619 0xc07b40f18006 0x3de001831881eb 0x258a07ec0030635))) (q (q (w 0xc19441018006 0x416001832a8207 0xcd2083c0030665 0xc19e41098006) (w 0x43e00183408217 0xcea088c003068d 0xc19841138006 0x46e0018b10822b)) (q (w 0x292a08fc00313f9 0xc1b141258006 0x4be00181368257 0xb2099c00306d5) (w 0xc07f402d8006 0x4de001816c81ff 0xf7209cc0030695 0xc0f8413b8006)))) (q (q (q (w 0x54e001826a8293 0x6120aac00303dd 0xc0f441598006 0x586001843682bb) (w 0xcda0b1c0030499 0xc26441678006 0x5be001827a82db 0x7f20b9c00309a1)) (q (w 0xc0a241758006 0x5ee0018450828b 0x102043c003010d 0x1b1413440038006) (w 0x61601188ae8083 0x62642b80231295 0xa4447d84f9035d 0x25ac3de80ed01be))) (q (q (w 0x1da4788839d0746 0x48c18b84fb0ec6 0x11fc0c241918416 0x65e00e802a832b) (w 0x3c444b584270075 0x13ec18b83a30ec6 0x1040c2403b8246 0x204105803a8337)) (q (w 0x14fc45588ad0866 0x19441ae8189003a 0x65c0cd80011166 0x57c5ab4197832a) (w 0x41a0cdc21101a2 0x3a6403241079ed2 0x741d781070276 0x22ac054886b0a0a)))))) (q (q (q (q (q (w 0x1b1445688b9003a 0x6240ca81970b32 0x19644c88b5030a 0x3a09dc01d0911) (w 0xaac12f41978122 0x2041ae8a990076 0x117445688b30866 0x6240b486510002)) (q (w 0x19429f81490072 0x16c1c9403b832a 0x1541d8405b803a 0xec02d81690ca2) (w 0x54201dc065032a 0x1d2c06886d700c6 0xc4c60686331582 0x84c48689110e2e))) (q (q (w 0x1dcc3ba87770422 0xa8c15e838107ee 0xe7452640558376 0x10cc50e80d10336) (w 0x104c1dc405b8246 0x52c25d84a90522 0x6ec2d68a790ff6 0x11245ab4063857a)) (q (w 0x130c02d8a1705fe 0x10cc50e87f900c6 0x6ec1ab835b0246 0x20c12080ba80b7) (w 0x1174397818480c7 0xec45c40818076 0x128456e86728107 0x3584299864f0ba6)))) (q (q (q (w 0x71c1aa8e49150e 0x19d40c8886b1082 0xaec45681230152 0x14fc455820b0a0a) (w 0x180444280950076 0x62435e810b116e 0x1940408001032a 0x8c0c28083003a)) (q (w 0x8e44c80011166 0x118c063821b09f9 0x27400e88c3118a 0xee01181670292) (w 0x99c19781430161 0x86c06388e501f2 0x117432684fd11de 0x524092809d003a))) (q (q (w 0xec0b4802302ce 0x3f40b0800e8077 0x1222032c0230292 0x13403288630082) (w 0x52400e820108ba 0xe6a040c02302ce 0x7468480f90286 0xb40bb8a97024a)) (q (w 0x5b40a48463009a 0x20e335802302ce 0xd544ac81190161 0x2e842788a13075a) (w 0x10468488bd118e 0xb40bb80831176 0x744618463009a 0x5640b3816d0292))))) (q (q (q (q (w 0x5d2016c03b0046 0x45c01a80270112 0x99c19780b1027a 0x2ec3268d0901f2) (w 0x7423184fd0436 0x59c0a48125013a 0x8c040814702da 0x11740c0864c804f)) (q (w 0xec335809d004e 0x4ea013c47f0046 0xd60408027028e 0x27407580ff001d) (w 0xaa2040c02302da 0x233447381390866 0x11740208def009a 0xec0168027006a))) (q (q (w 0x5b406c81670292 0x31c0c040278046 0x117432684fd0436 0x18040b38149013a) (w 0x9e23f8023004e 0x4ea016c03902d2 0x11740268065004e 0xd601181670292)) (q (w 0x22b4082845510c9 0xe4013816d01b2 0x59c0268065005a 0x117401a8def0292) (w 0x864435402d8046 0x37bc01688ad1172 0x11740268081006a 0x59c0a480270072)))) (q (q (q (w 0x39c7c840278046 0x1204011801d1776 0x2dc09580c9045e 0x9c09281430162) (w 0x39c5dd402d8046 0xd60648f91045e 0x2da016c02d1159 0x740588323006a)) (q (w 0x8c0138125013a 0x1b1422b88ae803b 0xe401181591a0e 0x19c01ac8b5005a) (w 0x10654b822e8077 0x13606080eb04b9 0x239c02783710012 0xe403680350076))) (q (q (w 0x8c092809d005a 0x2f40654009804e 0x7600e81191a2a 0xb401c84571299) (w 0x7201ac02302b2 0x27401a801d828e 0x8c01382bb02b2 0x30c45c40358012)) (q (w 0x13201dc0350046 0x25bc0278371027e 0x49404e830b10ca 0xe40368023004e) (w 0x7401d8035005a 0x2740ac80090576 0x22c4004c0270046 0x45405a800e803b))))))) (q (q (q (q (q (q (w 0x22c0aa80368047 0x2ac02f8f42804f 0x554028402d815e 0x45408f8035801e) (w 0xd609c80348073 0xe1c2d78b031a8d 0x554524403b8972 0x51409c80bf016e)) (q (w 0x22dc25884e4809b 0x1340df88990e92 0x3e44058404f8402 0x3040ae8d1500bf) (w 0x86c44b4065815a 0x13e02788ac80cf 0xce0278033116d 0x4ac19789eb1b5d))) (q (q (w 0x19457286490162 0x2a8427484310286 0x21cc074809d0dbe 0x14f434688bf1142) (w 0x19600486510002 0xdfa036c6df10d5 0x31243be8355014a 0x8a4113803b0162)) (q (w 0x81c4358143089a 0x13cc3a4817b1132 0x215c032806d09da 0xcc45b8651086a) (w 0x13c300847d0902 0x12c402b4033915a 0x22dc000801d0e92 0x1fca019c8af0066)))) (q (q (q (w 0x1bac3c68397189a 0x161425084af02b6 0xee1ae81bf13b6 0x3cdc04f83ab07b1) (w 0x13a40a081c5012e 0x2104212803b0092 0x80c15f81bf1156 0x22d42c285d5076e)) (q (w 0xd4240885706ba 0x7402680a1021e 0x22b426b868d0da6 0x22b402688990066) (w 0x6201dc0011166 0x17a00cc35d057e 0x6444c816f0286 0x175405984ed09e6))) (q (q (w 0x22cc103886b0b0a 0x22d40a388ab087e 0x24c00084d7037e 0xcc45686d3003a) (w 0x80200cc8af0076 0x22bc004801901ae 0x31c01c4019915a 0x62019c21b0442)) (q (w 0xc2c0224039807e 0x4a201cc0390032 0xce04e803302de 0xe40bf88e5114a) (w 0x22dc26b88c28073 0x6423281690072 0x13c4590808c8073 0x6454180390032))))) (q (q (q (q (w 0x4b4455403b8072 0x19c44c403f8032 0x27444c404581ba 0x1944278806d008a) (w 0x11601d80390032 0x13c444c81591961 0x13645580498962 0xe401d80450032)) (q (w 0x17941ac8f1e8073 0x31c06782871536 0x7fa01dc1bf09e2 0xc2c00f4045818a) (w 0x2b5401d401f8032 0x22cc43582c503c2 0x7fc00881bf09e2 0x405f80c50086))) (q (q (w 0x329201dc009013a 0x38c32483550c9e 0x27401d811f08b2 0x13c436080f71132) (w 0x240df80010a7a 0xb5400f88b7116a 0x7e00080390032 0x1b2027ca831131)) (q (w 0x210202bc65109e2 0xc7c14c82a101f6 0xbc014814d06aa 0x2dc0ff8119194a) (w 0x1c407780dd018a 0x6fc027809d00ae 0xe400c84f105aa 0x7e004801f0ca2)))) (q (q (q (w 0x434455812d0091 0x310200fc01f0032 0x31405d81ff005e 0x2404e80bf0086) (w 0xe60ae80508053 0x48c57b818b1511 0x7c00c84f1037e 0x2262021c2d506ba)) (q (w 0xce02188b70066 0x17540a983551749 0x226401d88b30116 0x44c0df80330576) (w 0x13c402182d5116e 0xce000801f0032 0x7445984f10019 0x6400f80330002))) (q (q (w 0x340868018801b 0x134006803e803f 0x22bc00f800d0032 0x3200cca05001b) (w 0xbba00fc8ad08fe 0x1d8c4b58fab19a6 0x21241058aa9062e 0x10cc09185370b0e)) (q (w 0x2402280368067 0x371406d8b2e806f 0x13dc27a85af0eee 0x329455a84e306fa) (w 0xee00e8651003e 0x109c47c8f0d12b9 0x1dd436d890b126e 0x3b406f81210ee6)))))) (q (q (q (q (q (w 0xae4640854f0702 0xfe50e86510866 0x10e50e86511949 0x318a022c92302ad) (w 0x285c36b83890e7a 0x1262198121023a 0x11470c8061142d 0x1c540cc8a16808b)) (q (w 0x38fc0af842716ae 0x3bd4024804509ee 0x2abc219835f06b2 0x7400f8a1d0ca2) (w 0x34362807a808b 0x136241800c8093 0x13d442087e10065 0x1a4760854f09d2))) (q (q (w 0x1b1400088ab1166 0x743288049001a 0x641ae801f0246 0x7c232804d0056) (w 0x310400d402b9132 0x4e40c183c1027e 0x10ac10a802909fe 0x21ac42081c7075e)) (q (w 0x10c01d803f09d2 0x640248159008a 0x120c4558a1d0d8a 0x22d400f802b001a) (w 0xc7c02080228033 0x6e04e800101c6 0x8e1ae800b0031 0x15343d080210d99)))) (q (q (q (w 0x240420d8c0b158a 0x20cc15e8cbf0ed6 0x35e474782451072 0x1944006851706ba) (w 0x14dc2ea818d0b4a 0x7c00c8a9d0746 0x43400f40218b0a 0x244dc800c8053)) (q (w 0xce243800c8057 0xac019802110c1 0x8600080290032 0x134010803310a9) (w 0x8ec16e808e8043 0x53c27b84f510fa 0x8c46088cb1d82 0x7c2328123003a))) (q (q (w 0x226432880010032 0x8602680290042 0x3600f816b0019 0x80c18f83550015) (w 0x17542c28ebf1752 0x3400c8021013a 0x445980091162 0xf0428581028017)) (q (w 0x1adc06a880716ea 0xe7405c400d95fa 0x1044507401989de 0x2c8c585401f89de) (w 0xad43bf877516fe 0x268c59785b1199e 0x861ad81bf014e 0x146401682710aa1))))) (q (q (q (q (w 0x264c48087011646 0x1dcc3ba877916fe 0x16c466782b50efe 0x4c4d18b2f0dfe) (w 0x68c1ad8537096a 0x4e09181bf003e 0x268c2d88b33199d 0x7c01080130412)) (q (w 0x6fc09181a306b6 0x19dc1e28b468027 0x244a00fc5af1226 0x12e40f58c490b62) (w 0x48c02d80548043 0x3c06986e08047 0xdbc0034029823e 0x2c45c4007813a))) (q (q (w 0x57412780ac8057 0xc8c18f804b06d2 0x9c06e80290442 0x1f3a013c007013a) (w 0x5e2014ce0311fa 0x2602016c1231ba6 0x1df43b5871d1216 0xce09187d90f9a)) (q (w 0x1fec01dc27301c9 0x148c207808f12ca 0x87c01683570066 0xb625b81bf0246) (w 0x13bc4b2803b0049 0x87c25b802d0a32 0x1482012c1bf0246 0x64a016c1bf0066)))) (q (q (q (w 0x19dc06c882712f6 0x21040e481650067 0x22d45718585167a 0x2450e84b11166) (w 0x251c4e088af003a 0xac24384e10002 0xbba01fc1350077 0x64c63c886b01c2)) (q (w 0x13a44bd87e307f6 0x23ec0d9846b104e 0x4cc32587b70cee 0x5540e482f3094a) (w 0x4c4420801100fa 0x14dc2c28b3d1276 0x22c445988b515c6 0x138408c80010962))) (q (q (w 0x22bc0b480090866 0xec4a3803f115a 0x22d2008c02b090e 0x2445888b3025e) (w 0x22dc45584b10077 0x27540488077115e 0x1cc0b1800f090a 0x4243801100f2)) (q (w 0x2caa008c02b09c2 0xe600484e10072 0xe2008c01110ad 0x28c41b9845f018e) (w 0x9401684e90b86 0x1ad4457886b0da6 0x22d445b84830226 0xac27080111132)))))))) (q (q (q (q (q (q (w 0xfe16082668073 0x1aa01cc0391155 0x1bbc5bf87fb002a 0x4c0c786eb011e) (w 0x48c0798b150546 0x6fc23e88ad0ff2 0x22cc458858515c6 0x22d400888990002)) (q (w 0x2401c802b09c2 0x2c02009c8ab08de 0x57431480310c8e 0x2cac1f0803513be) (w 0x1384050810f0146 0x5600486b50cba 0x138400a89f90811 0x145c22588b9116e))) (q (q (w 0xc6005801302d2 0x22d200ac01500a5 0xd201cc02b09c2 0x21c60d800f00c6) (w 0x27e406681c5084a 0x2b8c2c28b3d1082 0x145c00088b11166 0x138400980310962)) (q (w 0x2400580390056 0x2d5c58a8702801f 0x10cc09180f3024e 0x22cc45685370b0a) (w 0x3c00e85a50052 0x4c25881bf0002 0x3e01c80110062 0x51c43582070801)))) (q (q (q (w 0x4401c800f0016 0x226401880130962 0x135c00a88da801f 0x112c0b488b708fe) (w 0x56005800f0026 0x2643328047007d 0x4dc1fd84d3084a 0x71c2828e490a66)) (q (w 0x2a4011886b1082 0x1af404a8585115a 0x22bc45888b308fe 0x4400980011172) (w 0x5400780390c02 0x3e44c800b0012 0x2ec056810902e5 0x22aa003c00f000e))) (q (q (w 0x429e802b004e 0x4ba008c009001e 0x4e2d2809d0066 0x1fa00acb29030d) (w 0x1244138809b0dee 0x1f8c404817d1a62 0x20a41c383890e52 0x19dc0d5882d104e)) (q (w 0x2b8c435858501b2 0x22dc45888b30076 0xac0888007086a 0xe430080110896) (w 0x3c0ac809d0002 0x5445640238012 0x2b8c435847f097a 0x138400888af140a))))) (q (q (q (q (w 0xac08888b7000e 0x1e0048023001e 0x2b1415280051a61 0x81401e40058b4a) (w 0x19d2007c00706b6 0x6a008c0070572 0x368c495401586e2 0x6e0e280f1010a)) (q (w 0x1f644d18c611441 0xab448089110ef6 0x1c5438d871d0566 0x48c0df81570816) (w 0x8e004800701ae 0x82013c49f0035 0x21ac25c800f003e 0x34d4011805d004e))) (q (q (w 0x210400688b70546 0x82c4248011073a 0x22c42c388990246 0x22bc4a480d7037e) (w 0x1c45a802b0762 0xbc0cf400d8012 0xdc05b836f1a9e 0x1aec077807101ba)) (q (w 0x44400a8007013a 0x1c01588b5001a 0xda006c8ab0906 0x1c03a806f032e) (w 0x13a4012802c802b 0x22dc089854510d6 0x22cc45880d70246 0x8600480070002)))) (q (q (q (w 0x8e00483f1000d 0x22dc01081111131 0xac4a4800d115e 0xf5c00281708043) (w 0x25cc64581990cfa 0x240452187171012 0x1de43bd890b13b2 0x8c3b987750eee)) (q (w 0x342d280d701e6 0x6fc5b78009000e 0xaec01088b1115e 0x240038949001a) (w 0x112c002c8ab0906 0x863ea8006801b 0x38a40c9844101e9 0x1dd4486896b1202))) (q (q (w 0x82c09380210ee6 0x1400384330a6e 0x6400f81ea8043 0x16425889f1001e) (w 0x1c00281b9143a 0x9247798c24801f 0x1d8c39d87ed1c52 0x75c0ee822d163e)) (q (w 0x2bbc2ec85d70eb2 0x8c2d285370416 0x208200cc005000e 0x14dc00c8ee51ea2) (w 0x1c2d282bb0866 0x35c42b4019800a 0x12040048007115e 0x35a00fc47f08ca)))))) (q (q (q (q (w 0x24002800707c6 0x54001801a8047 0x21ac08d80211082 0x742c38857001e) (w 0xac00f88ad115e 0x8c4574003800e 0x1400f81690006 0x1222001c0011166)) (q (w 0xc015801f0202 0x30c46f4003801a 0x3e00580091142 0x5600e80191169) (w 0x3c45a80131131 0x22b445784b1002a 0x14001801f02d2 0x22cc006801f0912))) (q (q (w 0x7c45640038002 0x3e2438002801b 0x141408383af08ed 0x21040e8842b0352) (w 0x48c054801110d6 0xc36288b9140a 0x3400e85870416 0x2e003800b000a)) (q (w 0x7c0b480190019 0x2c45a8005003a 0xa005c0011166 0xdc40584011940a) (w 0x2c01581191132 0xc00580168027 0x21ac1038b3e802b 0x4c44c8159002a)))) (q (w 0x5a400780110056 0x340058433003e 0x37bc0154005800a 0xc00080050466) (w 0x9000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h32 h36 h44 h58 h59 h64 h79 h92 h100 h108 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have good : Claims4 f s2753221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z934 u81 81),(R u101 Z1996 101),Z2859⟩,⟨⟨(R Z271 u5 5),Z4023,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u85 Z1111 85),(R u124 (R u108 Z2259 108) 124),Z3199⟩,⟨Z492,(R (R Z1336 u92 92) u122 122),Z2416,Z3395⟩,⟨Z706,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2645 u123 123),Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,Z2046,Z2896⟩,⟨⟨(R u79 Z344 79),Z4057,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1167 85),Z2329,Z3245⟩,⟨Z521,(R (R Z1390 u92 92) u123 123),(R (R Z2458 u44 44) u64 64),Z3446⟩,⟨(R u79 Z766 79),Z1784,(R Z2696 u100 100),Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3906 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1008,(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨⟨Z404,Z4117,Z404,Z404⟩,Z1214,Z2350,(R u124 Z3301 124)⟩,⟨(R u79 Z556 79),Z1532,Z2548,Z3514⟩,⟨(R u32 Z797 32),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2794,Z3746⟩⟩,⟨⟨⟨Z149,Z3933,Z149,Z149⟩,(R u85 Z1060 85),(R u108 Z2158 108),(R u121 Z3138 121)⟩,⟨⟨Z466,Z4150,Z466,Z466⟩,(R u121 Z1265 121),Z2377,Z3333⟩,⟨(R u108 Z604 108),Z1566,(R Z2593 u122 122),Z3572⟩,⟨Z901,(R u101 Z1939 101),Z2823,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,Z944,(R u101 Z2000 101),Z2871⟩,⟨⟨Z288,Z4032,Z288,Z288⟩,(R u21 Z1130 21),(R u108 (R Z2271 u100 100) 108),(R Z3209 u122 122)⟩,⟨Z498,(R (R Z1340 u92 92) u122 122),(R u79 Z2421 79),Z3417⟩,⟨Z720,Z1732,Z2654,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,Z981,Z2053,Z2908⟩,⟨⟨Z372,Z4064,Z372,Z372⟩,(R u85 Z1171 85),Z2335,Z3252⟩,⟨(R Z533 u15 15),Z1447,(R u108 Z2467 108),Z3458⟩,⟨(R u79 Z773 79),Z1808,Z2766,Z3707⟩⟩,⟨⟨⟨Z113,Z3910,Z113,Z113⟩,(R Z1014 u28 28),(R Z2112 u97 97),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z429,Z4124,Z429,Z429⟩,Z1221,Z2359,Z3317⟩,⟨Z566,Z1544,Z2560,Z3521⟩,⟨(R u79 Z808 79),(R u37 Z1908 37),Z2798,Z3756⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3945,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1076,(R (R Z2193 u44 44) u59 59),(R Z3155 u117 117)⟩,⟨⟨Z472,Z4167,Z472,Z472⟩,(R u121 Z1277 121),Z2382,Z3341⟩,⟨(R (R Z642 u5 5) u15 15),Z1592,Z2606,Z3578⟩,⟨Z920,(R u37 Z1959 37),Z2837,Z3783⟩⟩⟩,⟨⟨⟨⟨Z35,Z3833,Z35,Z35⟩,Z954,Z2020,(R Z2881 u64 64)⟩,⟨⟨(R Z298 u69 69),Z4039,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1142 21),(R u37 Z2284 37),Z3231⟩,⟨Z503,(R (R Z1363 u28 28) u59 59),(R u79 Z2427 79),Z3430⟩,⟨(R u79 Z755 79),Z1756,Z2677,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z988 u81 81),Z2064,(R u57 Z2924 57)⟩,⟨⟨Z384,(R (R Z4106 u36 36) u100 100),Z384,Z384⟩,(R u32 Z1191 32),Z2341,(R Z3262 u123 123)⟩,⟨(R u79 Z543 79),(R u85 Z1481 85),(R u108 Z2480 108),Z3500⟩,⟨Z777,(R (R Z1814 u97 97) u100 100),Z2771,Z3713⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3922,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1037 u92 92),(R (R Z2140 u44 44) u58 58),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z447 65),Z4132,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1230 u96 96),Z2369,Z3321⟩,⟨(R Z586 u28 28),(R Z1548 u96 96),(R Z2566 u58 58),Z3545⟩,⟨Z818,(R u37 Z1912 37),(R Z2804 u117 117),Z3760⟩⟩,⟨⟨⟨Z173,Z3952,Z173,Z173⟩,(R u21 Z1082 21),(R u108 Z2200 108),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z477,(R (R Z1309 u28 28) u30 30),Z2388,Z3353⟩,⟨(R u79 Z648 79),(R u79 Z1598 79),(R Z2618 u59 59),Z3613⟩,⟨Z924,(R u37 Z1970 37),Z2841,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z960 u17 17),Z2031,Z2886⟩,⟨⟨Z333,(R (R Z4053 u36 36) u100 100),Z333,Z333⟩,(R u85 Z1156 85),(R u101 Z2307 101),(R (R Z3236 u59 59) u64 64)⟩,⟨Z512,Z1378,Z2437,Z3436⟩,⟨(R u79 Z760 79),(R (R Z1761 u97 97) u100 100),(R u124 Z2684 124),Z3665⟩⟩,⟨⟨⟨Z87,Z3886,Z87,Z87⟩,Z995,(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨Z400,(R (R Z4113 u36 36) u100 100),Z400,Z400⟩,(R u32 Z1199 32),Z2345,Z3293⟩,⟨(R u79 Z550 79),(R u85 Z1488 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3508⟩,⟨(R u32 Z793 32),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2790,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3929,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1041 u92 92),(R u108 Z2147 108),(R u57 Z3118 57)⟩,⟨⟨Z459,Z4139,Z459,Z459⟩,(R u57 Z1242 57),Z2373,Z3326⟩,⟨(R (R Z591 u28 28) u44 44),(R u32 Z1557 32),(R Z2588 u122 122),Z3566⟩,⟨Z897,(R u101 Z1935 101),Z2813,Z3764⟩⟩,⟨⟨⟨Z181,Z3959,Z181,Z181⟩,(R u85 Z1106 85),Z2214,Z3186⟩,⟨Z484,(R (R Z1313 u30 30) u58 58),(R Z2406 u15 15),Z3378⟩,⟨Z684,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2639,Z3617⟩,⟨Z928,(R u101 Z1986 101),Z2852,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,Z936,(R u101 Z1997 101),Z2862⟩,⟨⟨Z284,Z4024,Z284,Z284⟩,(R u85 Z1112 85),(R u124 (R u108 Z2261 108) 124),(R Z3205 u122 122)⟩,⟨Z495,(R (R Z1337 u92 92) u122 122),(R u79 Z2417 79),Z3399⟩,⟨Z715,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2647,Z3633⟩⟩,⟨⟨⟨Z61,Z3874,Z61,Z61⟩,Z971,Z2047,Z2900⟩,⟨⟨(R Z349 u69 69),Z4058,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),Z2330,Z3246⟩,⟨Z522,(R (R Z1391 u92 92) u123 123),(R (R Z2460 u44 44) u64 64),Z3452⟩,⟨(R u79 Z770 79),Z1785,Z2753,Z3691⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3907,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1010 u28 28),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨⟨Z405,Z4120,Z405,Z405⟩,Z1215,Z2353,(R u124 Z3302 124)⟩,⟨(R u79 Z557 79),Z1533,Z2551,Z3515⟩,⟨(R u79 Z804 79),Z1905,Z2795,Z3747⟩⟩,⟨⟨⟨Z152,Z3936,Z152,Z152⟩,(R u85 Z1062 85),(R Z2168 u122 122),(R u121 Z3143 121)⟩,⟨⟨Z469,Z4152,Z469,Z469⟩,(R u121 Z1268 121),Z2378,Z3334⟩,⟨(R u108 Z606 108),Z1571,Z2594,Z3574⟩,⟨Z903,(R u101 Z1941 101),Z2824,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,Z2009,Z2872⟩,⟨⟨Z289,Z4033,Z289,Z289⟩,(R u21 Z1131 21),Z2276,(R Z3210 u122 122)⟩,⟨Z499,Z1341,(R u79 Z2424 79),Z3424⟩,⟨Z721,(R (R Z1734 u33 33) u36 36),Z2660,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,Z2057,Z2910⟩,⟨⟨Z377,(R (R Z4103 u36 36) u100 100),Z377,Z377⟩,Z1182,Z2336,(R Z3258 u123 123)⟩,⟨(R Z538 u15 15),(R u21 Z1461 21),(R u108 Z2472 108),Z3491⟩,⟨(R u79 Z774 79),Z1809,Z2767,Z3708⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3911,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1015 u28 28),Z2117,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨(R u65 Z434 65),Z4126,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1224,Z2361,Z3318⟩,⟨Z567,Z1545,(R Z2562 u58 58),Z3524⟩,⟨(R u79 Z810 79),(R u37 Z1909 37),Z2799,Z3757⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z3949 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1077 21),(R (R Z2194 u44 44) u59 59),Z3158⟩,⟨Z473,(R Z1282 u81 81),Z2383,Z3342⟩,⟨(R (R Z644 u5 5) u15 15),(R u79 Z1595 79),Z2613,Z3579⟩,⟨Z921,(R u37 Z1960 37),Z2838,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3835,(R u1 Z36 1),(R u1 Z36 1)⟩,Z956,Z2021,(R Z2883 u64 64)⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4040,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u21 Z1143 21),(R u37 Z2287 37),(R (R Z3232 u59 59) u64 64)⟩,⟨Z504,(R (R Z1364 u28 28) u59 59),(R u79 Z2428 79),Z3432⟩,⟨(R u79 Z756 79),Z1757,(R u124 Z2678 124),Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,(R u57 Z2067 57),(R u57 Z2925 57)⟩,⟨⟨Z387,(R (R Z4107 u36 36) u100 100),Z387,Z387⟩,(R u32 Z1193 32),Z2342,(R Z3263 u123 123)⟩,⟨(R u79 Z544 79),(R u85 Z1482 85),Z2485,Z3501⟩,⟨Z788,(R u37 Z1873 37),(R Z2776 u53 53),Z3715⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3923,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1038,(R (R Z2141 u44 44) u58 58),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z449 65),Z4133,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1232 u96 96),Z2370,Z3322⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1550 u96 96),(R Z2567 u58 58),Z3546⟩,⟨Z883,(R u37 Z1913 37),Z2806,Z3761⟩⟩,⟨⟨⟨Z175,Z3953,Z175,Z175⟩,(R u21 Z1083 21),(R u108 Z2201 108),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z478,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2390,Z3357⟩,⟨Z651,(R u79 Z1599 79),(R Z2619 u59 59),Z3614⟩,⟨Z925,(R u37 Z1971 37),Z2849,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,Z967,(R Z2033 u36 36),Z2887⟩,⟨⟨(R u79 Z334 79),Z4054,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1157 85),(R u101 Z2317 101),(R Z3237 u59 59)⟩,⟨Z515,Z1381,Z2439,Z3437⟩,⟨(R u79 Z761 79),Z1765,Z2686,Z3666⟩⟩,⟨⟨⟨Z88,Z3895,Z88,Z88⟩,Z996,(R u57 Z2080 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z401,Z4114,Z401,Z401⟩,(R u32 Z1200 32),Z2346,(R u124 Z3295 124)⟩,⟨(R u79 Z551 79),(R u85 Z1490 85),(R u121 Z2516 121),Z3509⟩,⟨(R u32 Z794 32),(R u101 Z1889 101),Z2791,Z3721⟩⟩,⟨⟨⟨Z139,Z3930,Z139,Z139⟩,(R u21 Z1044 21),Z2152,(R u57 Z3124 57)⟩,⟨⟨Z460,Z4140,Z460,Z460⟩,(R u57 Z1245 57),Z2374,Z3327⟩,⟨(R u108 Z595 108),(R u32 Z1558 32),(R Z2589 u122 122),Z3568⟩,⟨Z898,(R u101 Z1936 101),Z2814,Z3773⟩⟩,⟨⟨⟨Z184,Z3960,Z184,Z184⟩,(R u85 Z1107 85),(R Z2222 u123 123),Z3187⟩,⟨Z486,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2408 u15 15),Z3384⟩,⟨(R Z694 u30 30),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2641 u123 123),Z3618⟩,⟨Z929,(R u101 Z1987 101),(R Z2855 u117 117),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,Z941,(R u101 Z1998 101),Z2863⟩,⟨⟨Z285,Z4025,Z285,Z285⟩,Z1128,(R u124 (R u108 Z2265 108) 124),(R Z3206 u122 122)⟩,⟨Z496,(R (R Z1338 u92 92) u122 122),(R u79 Z2418 79),Z3403⟩,⟨Z718,Z1712,Z2648,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,Z972,Z2051,Z2906⟩,⟨⟨Z369,Z4061,Z369,Z369⟩,(R u85 Z1169 85),Z2332,Z3247⟩,⟨Z528,(R (R Z1392 u92 92) u123 123),(R (R Z2461 u44 44) u64 64),Z3454⟩,⟨(R u79 Z771 79),(R (R Z1787 u33 33) u36 36),Z2764,Z3694⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3908,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1011 u28 28),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z408 1),Z4122,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1218,Z2354,(R u124 Z3307 124)⟩,⟨Z558,Z1536,Z2553,Z3517⟩,⟨(R u79 Z805 79),(R u37 Z1906 37),Z2796,Z3749⟩⟩,⟨⟨⟨Z155,Z3939,Z155,Z155⟩,(R u85 Z1066 85),Z2170,(R u121 Z3144 121)⟩,⟨⟨Z470,Z4163,Z470,Z470⟩,(R u121 Z1271 121),Z2379,Z3337⟩,⟨(R Z612 u92 92),(R Z1579 u15 15),Z2601,Z3575⟩,⟨(R Z904 u17 17),Z1957,(R Z2829 u53 53),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,Z946,Z2011,Z2878⟩,⟨⟨Z290,Z4034,Z290,Z290⟩,(R u21 Z1133 21),(R u37 Z2278 37),Z3211⟩,⟨Z501,Z1352,Z2425,Z3427⟩,⟨Z722,(R (R Z1735 u33 33) u36 36),Z2674,Z3644⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z983 u81 81),(R Z2058 u100 100),Z2911⟩,⟨⟨Z378,(R (R Z4104 u36 36) u100 100),Z378,Z378⟩,(R u32 Z1187 32),Z2339,(R Z3259 u123 123)⟩,⟨(R u79 Z539 79),(R Z1470 u30 30),(R u108 Z2473 108),Z3495⟩,⟨(R u79 Z775 79),Z1811,Z2768,Z3710⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3914,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1031,Z2135,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u65 Z437 65),Z4129,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1227,Z2362,Z3319⟩,⟨Z570,Z1546,(R Z2563 u58 58),Z3525⟩,⟨(R u79 Z812 79),(R u37 Z1910 37),(R Z2802 u117 117),Z3758⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3950,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u21 Z1079 21),(R (R Z2195 u44 44) u59 59),Z3166⟩,⟨Z474,Z1288,Z2385,Z3351⟩,⟨(R u79 Z645 79),(R u79 Z1596 79),(R Z2615 u59 59),Z3591⟩,⟨Z922,(R u37 Z1961 37),Z2839,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3837,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z957 u17 17),Z2025,(R Z2884 u64 64)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4041,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1144 21),(R u37 Z2290 37),(R (R Z3233 u59 59) u64 64)⟩,⟨Z505,(R (R Z1365 u28 28) u59 59),Z2429,Z3433⟩,⟨(R u79 Z757 79),Z1758,Z2680,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,Z990,(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨Z389,(R (R Z4110 u36 36) u100 100),Z389,Z389⟩,(R u32 Z1196 32),Z2343,(R u124 Z3291 124)⟩,⟨(R u79 Z545 79),(R u85 Z1484 85),Z2488,Z3505⟩,⟨(R u32 Z789 32),(R u37 Z1875 37),(R Z2777 u53 53),Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3924,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1039 u92 92),(R Z2142 u58 58),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z450 65),Z4134,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1235,Z2371,Z3323⟩,⟨(R (R Z589 u28 28) u44 44),Z1553,Z2580,Z3563⟩,⟨Z894,(R u101 Z1932 101),Z2811,Z3762⟩⟩,⟨⟨⟨Z178,Z3954,Z178,Z178⟩,(R u85 Z1103 85),(R u108 Z2203 108),(R (R Z3183 u30 30) u58 58)⟩,⟨Z479,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2394,Z3359⟩,⟨(R Z669 u69 69),(R Z1601 u96 96),Z2630,Z3615⟩,⟨Z926,(R u37 Z1972 37),Z2850,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,Z968,(R Z2034 u36 36),Z2893⟩,⟨⟨(R u79 Z335 79),Z4055,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1159 85),(R u101 Z2320 101),Z3239⟩,⟨Z516,Z1384,Z2450,Z3439⟩,⟨(R u79 Z762 79),Z1782,(R u124 Z2688 124),Z3668⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3896,(R u1 Z90 1),(R u1 Z90 1)⟩,Z999,(R u57 Z2083 57),(R u121 Z2939 121)⟩,⟨⟨Z402,Z4115,Z402,Z402⟩,(R u32 Z1202 32),Z2348,(R u124 Z3296 124)⟩,⟨Z554,(R u85 Z1493 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3510⟩,⟨Z795,(R u101 Z1891 101),Z2792,Z3722⟩⟩,⟨⟨⟨Z141,Z3931,Z141,Z141⟩,(R u21 Z1046 21),(R u108 Z2154 108),(R u121 Z3132 121)⟩,⟨⟨Z462,Z4144,Z462,Z462⟩,(R u57 Z1248 57),Z2375,Z3328⟩,⟨(R u108 Z598 108),(R u32 Z1560 32),(R Z2591 u122 122),Z3569⟩,⟨Z899,(R u101 Z1937 101),Z2815,Z3774⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4018,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1108 85),(R u124 (R u108 Z2252 108) 124),Z3188⟩,⟨Z488,Z1319,Z2411,Z3385⟩,⟨(R Z697 u30 30),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z2642 u123 123),Z3619⟩,⟨(R Z930 u81 81),(R u101 Z1988 101),(R Z2856 u117 117),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3828,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z943,(R u101 Z1999 101),Z2869⟩,⟨⟨Z287,Z4030,Z287,Z287⟩,Z1129,(R u124 (R u108 Z2268 108) 124),(R Z3207 u122 122)⟩,⟨Z497,(R Z1339 u122 122),Z2420,Z3412⟩,⟨Z719,Z1729,Z2651,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,Z980,Z2052,Z2907⟩,⟨⟨Z371,Z4063,Z371,Z371⟩,(R u85 Z1170 85),Z2333,Z3251⟩,⟨Z532,(R Z1393 u123 123),(R u108 Z2462 108),Z3456⟩,⟨(R u79 Z772 79),(R (R Z1788 u33 33) u36 36),Z2765,Z3696⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3909,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1013 u28 28),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z421 1),Z4123,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1220,Z2358,(R Z3314 u96 96)⟩,⟨Z565,Z1543,Z2557,Z3519⟩,⟨(R u79 Z807 79),(R u37 Z1907 37),Z2797,Z3752⟩⟩,⟨⟨⟨Z158,Z3944,Z158,Z158⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2191 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨Z471,Z4164,Z471,Z471⟩,(R u121 Z1274 121),Z2380,Z3339⟩,⟨(R (R Z640 u5 5) u15 15),(R u79 Z1591 79),Z2604,Z3577⟩,⟨(R Z906 u17 17),Z1958,(R Z2832 u53 53),Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3832,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z953,Z2019,(R Z2880 u64 64)⟩,⟨⟨(R Z296 u69 69),(R (R Z4038 u36 36) u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1140 21),(R u37 Z2281 37),Z3227⟩,⟨Z502,Z1358,(R u79 Z2426 79),Z3428⟩,⟨Z723,Z1755,(R u124 Z2675 124),Z3645⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z985 u81 81),(R Z2060 u100 100),(R u57 Z2923 57)⟩,⟨⟨Z379,(R (R Z4105 u36 36) u100 100),Z379,Z379⟩,(R u32 Z1190 32),Z2340,(R Z3260 u123 123)⟩,⟨Z541,(R u85 Z1475 85),(R u108 Z2474 108),Z3496⟩,⟨(R u79 Z776 79),(R (R Z1813 u97 97) u100 100),Z2770,Z3712⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3918,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1036 u92 92),(R (R Z2138 u44 44) u58 58),Z3105⟩,⟨⟨(R u65 Z441 65),Z4131,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1229 u96 96),Z2365,Z3320⟩,⟨Z576,(R Z1547 u96 96),(R Z2565 u58 58),Z3543⟩,⟨Z814,(R u37 Z1911 37),(R Z2803 u117 117),Z3759⟩⟩,⟨⟨⟨Z172,Z3951,Z172,Z172⟩,(R u21 Z1080 21),(R u108 Z2198 108),(R (R Z3179 u58 58) u64 64)⟩,⟨Z475,Z1296,Z2387,Z3352⟩,⟨(R u79 Z647 79),Z1597,(R Z2616 u59 59),Z3608⟩,⟨Z923,(R u37 Z1969 37),Z2840,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3841,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z959 u17 17),Z2026,(R Z2885 u64 64)⟩,⟨⟨(R u79 Z331 79),Z4049,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1154,(R u101 Z2304 101),(R (R Z3234 u59 59) u64 64)⟩,⟨Z507,(R (R Z1366 u28 28) u59 59),Z2435,Z3434⟩,⟨(R u79 Z758 79),(R (R Z1760 u97 97) u100 100),(R u124 Z2682 124),Z3663⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,Z992,(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨Z393,(R (R Z4112 u36 36) u100 100),Z393,Z393⟩,(R u32 Z1197 32),Z2344,Z3292⟩,⟨Z546,(R u85 Z1487 85),(R u57 Z2490 57),Z3506⟩,⟨Z790,(R u37 Z1879 37),(R Z2778 u53 53),Z3718⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3928 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1040 u92 92),(R (R Z2143 u44 44) u58 58),(R u57 Z3117 57)⟩,⟨⟨Z455,Z4137,Z455,Z455⟩,(R u57 Z1239 57),Z2372,Z3325⟩,⟨(R (R Z590 u28 28) u44 44),(R u32 Z1554 32),Z2586,Z3564⟩,⟨Z896,(R u101 Z1934 101),Z2812,Z3763⟩⟩,⟨⟨⟨Z179,Z3957,Z179,Z179⟩,(R u85 Z1104 85),(R u108 Z2205 108),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z480,(R (R Z1312 u28 28) u58 58),Z2399,Z3375⟩,⟨Z671,(R u32 Z1614 32),Z2636,Z3616⟩,⟨Z927,(R u101 Z1985 101),Z2851,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,Z2045,Z2894⟩,⟨⟨(R u79 Z343 79),Z4056,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1166 85),Z2325,Z3241⟩,⟨Z520,(R (R Z1389 u92 92) u123 123),(R (R Z2456 u44 44) u64 64),Z3443⟩,⟨(R u79 Z763 79),Z1783,(R u124 Z2691 124),Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3900,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1001,(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨⟨Z403,Z4116,Z403,Z403⟩,Z1205,Z2349,Z3298⟩,⟨(R u79 Z555 79),Z1496,Z2541,Z3512⟩,⟨(R u32 Z796 32),(R u101 Z1895 101),Z2793,Z3724⟩⟩,⟨⟨⟨Z146,Z3932,Z146,Z146⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u108 Z2156 108),(R u121 Z3137 121)⟩,⟨⟨Z463,Z4147,Z463,Z463⟩,(R u57 Z1251 57),Z2376,Z3331⟩,⟨(R u108 Z600 108),(R u32 Z1562 32),(R Z2592 u122 122),Z3570⟩,⟨Z900,(R u101 Z1938 101),Z2816,Z3775⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4022 u36 36) u100 100),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1109 85),(R u124 (R u108 Z2255 108) 124),Z3193⟩,⟨Z491,Z1331,(R u79 Z2412 79),Z3390⟩,⟨Z703,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z2644 u123 123),Z3620⟩,⟨(R Z932 u81 81),(R u101 Z1995 101),(R Z2858 u117 117),Z3824⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
