import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597475) (lf 57349) (lf 57349)) (lf 56628540137479) (lf 57179302821896) (lf 69826438291535)) (node (node (lf 92918464454789) (lf 139650862661696) (lf 92918464454789) (lf 92918464454789)) (lf 3154436111) (lf 15101206733) (lf 8523833403)) (node (lf 1482901) (lf 30239992635415) (lf 15101305037) (lf 3318163)) (node (lf 10403111055) (lf 11732696719620923932718) (lf 130307766132933) (lf 3277149))) (node (node (node (lf 1597587) (lf 16912769148) (lf 1597587) (lf 1597587)) (lf 97318121824421) (lf 1794255) (lf 16040960209)) (node (node (lf 13892722831) (lf 17047249022) (lf 13892722831) (lf 13892722831)) (lf 1369121227842879504) (lf 16577716441) (lf 563017030879117372)) (node (lf 12282159251) (lf 4094124083) (lf 1843423) (lf 3244315)) (node (lf 1297089473536073744) (lf 17114325175) (lf 495453140528185382) (lf 3285391))) (node (node (node (lf 13221601413) (lf 100067638165556) (lf 13221601413) (lf 13221601413)) (lf 10994736881380318609442) (lf 15906480325) (lf 1007715)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (lf 11879653521) (lf 16711884953) (lf 141304358953199)) (node (lf 720660063086346376) (lf 68723839311925) (lf 436900847076114464) (lf 3326251)) (node (lf 123708011454617) (lf 1153027620096835744) (lf 15638257893) (lf 125353990062096))) (node (node (node (lf 13355835527) (lf 125356540198966) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 14966972615) (lf 17114783975)) (node (lf 1243006692703223812) (lf 33538661834789) (lf 1126021967399051418) (lf 141304358772929)) (node (lf 12684845205) (lf 139101174472877) (lf 1859683) (lf 3342661)) (node (lf 99517413531813) (lf 1026932878448541828) (lf 1925347) (lf 125354526933016)))) (node (node (node (node (lf 548871) (lf 15033720928) (lf 548871) (lf 548871)) (lf 96218610196615) (lf 630851) (lf 13503584176538449985582)) (node (node (lf 756688309476966532) (lf 15302418532) (lf 756688309476966532) (lf 756688309476966532)) (lf 4058562945784431820814) (lf 1008921229322190992) (lf 17114816731)) (node (lf 30238247673863) (lf 30239925518358) (lf 2072797) (lf 3211535)) (node (lf 855771900466610318) (lf 140200686117051) (lf 1062977070778040484) (lf 3293535))) (node (node (node (lf 2483101701) (lf 12215189558) (lf 2483101701) (lf 2483101701)) (lf 97318121808009) (lf 1053962173398220994) (lf 17248936113)) (node (node (lf 13892968591) (lf 15772418144) (lf 13892968591) (lf 13892968591)) (lf 11879702697) (lf 16577667223) (lf 1153060609606910140)) (node (lf 1237127) (lf 4501284810151336230938) (lf 1827035) (lf 3195173)) (node (lf 1843361) (lf 35738356260897) (lf 135805189808295) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 123157382692916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433763) (lf 8707854109071898083468) (lf 67076786634802)) (node (node (lf 3422740499) (lf 16644923512) (lf 3422740499) (lf 3422740499)) (lf 3959857203) (lf 6376104027) (lf 9445881521099733975230)) (node (lf 972865490711134344) (lf 11658900736126696767532) (lf 141302345490641) (lf 3326257)) (node (lf 319523) (lf 680003) (lf 136904835915945) (lf 136349106503696))) (node (node (node (lf 7305658333200028598407) (lf 136351656640566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 14966972559) (lf 16577781943)) (node (lf 10268876947) (lf 32988906012692) (lf 1567305453124927564) (lf 141304224555201)) (node (lf 12684894357) (lf 16980091061) (lf 8634112179769926238370) (lf 3195211)) (node (lf 125906229469349) (lf 12027736546106338197510) (lf 68726792429613) (lf 136349643374616)))) (node (node (node (node (lf 1106053) (lf 15436374118) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 745539) (lf 17114718415)) (node (node (lf 13758505101) (lf 1925187) (lf 13758505101) (lf 13758505101)) (lf 11745419407) (lf 14832836757) (lf 2072701)) (node (lf 100615582834835) (lf 855784546461073558) (lf 69825498701903) (lf 3277077)) (node (lf 999903581619536014) (lf 12953575599) (lf 1892455) (lf 3309923))) (node (node (node (lf 4630683653) (lf 15033761888) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957412) (lf 7315529805) (lf 17248886993)) (node (node (lf 2951623176328392572936) (lf 126459138850916) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 106114751766697) (lf 135254830153878) (lf 2089087)) (node (lf 18143619768341) (lf 12550824091) (lf 2089183) (lf 3227943)) (node (lf 12953329809) (lf 35738289045536) (lf 9076843046387410583718) (lf 10939924496))) (node (node (node (lf 4764803079) (lf 15772057652) (lf 4764803079) (lf 4764803079)) (lf 1925307) (lf 7449747535) (lf 2056419)) (node (node (lf 12013707411) (lf 17047576702) (lf 12013707411) (lf 12013707411)) (lf 12282405043) (lf 6376087635) (lf 141304359002361)) (node (lf 1269907) (lf 139101174472891) (lf 141302345441489) (lf 3326269)) (node (lf 1368227) (lf 1859779) (lf 16712016041) (lf 10939990040))) (node (node (node (lf 13745036271621) (lf 13087801408) (lf 13745036271621) (lf 13745036271621)) (lf 15906349229) (lf 6510223437) (lf 140754200477928)) (node (lf 10268876933) (lf 103915996881045) (lf 15101305051) (lf 9482770506747171569856)) (node (lf 990895282853200020) (lf 35738356244535) (lf 55531981545509) (lf 3342667)) (node (lf 125906229436549) (lf 1035941177349128326) (lf 15906676941) (lf 1376419)))) (node (node (node (node (lf 1204359) (lf 1925283) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 1679555) (lf 140203773452463)) (node (node (lf 1216014781417381894) (lf 16644595832) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 8781505959783715618958) (lf 14497120404) (lf 68726792364093)) (node (lf 1253527) (lf 1107989974220062870) (lf 140202833862875) (lf 3227927)) (node (lf 53328528744465) (lf 140200551866551) (lf 61029808136231) (lf 3309933))) (node (node (node (lf 11074084997) (lf 1925288) (lf 11074084997) (lf 11074084997)) (lf 1044931881915941000) (lf 14027432133) (lf 1071986469257216176)) (node (node (lf 7674638247921714299016) (lf 138553766936676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12953460909) (lf 2040025) (lf 69827176546366)) (node (lf 17593863946260) (lf 35738222026805) (lf 53332690051105) (lf 3195179)) (node (lf 15100813465) (lf 1153027620231151792) (lf 66527500755045) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 105565330604086) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 14027448519) (lf 17114800375)) (node (lf 801725406134829203) (lf 12282388627) (lf 16846135515) (lf 17249067257)) (node (lf 14698373275) (lf 106115557138605) (lf 9445746397716005191840) (lf 3326271)) (node (lf 55528894341157) (lf 11953940561512599404548) (lf 876643) (lf 105563317338136))) (node (node (node (lf 84122371432583) (lf 12885778496) (lf 84122371432583) (lf 84122371432583)) (lf 3288719399) (lf 12396644407632502292496) (lf 8523849851)) (node (lf 10268876933) (lf 846776247694688404) (lf 15101305037) (lf 3227907)) (node (lf 12819112091) (lf 69823350956079) (lf 468429893160960036) (lf 3277139)) (node (lf 1368103) (lf 5436383241) (lf 15906480301) (lf 12215148598))))) (node (node (node (node (node (lf 155653) (lf 1335363) (lf 155653) (lf 155653)) (lf 10846928735012479320070) (lf 57179973926920) (lf 69826438291503)) (node (node (lf 92919001325701) (lf 15033172035) (lf 92919001325701) (lf 92919001325701)) (lf 7449468967) (lf 123709085556881) (lf 17114833147)) (node (lf 12147925125) (lf 34638307581975) (lf 16980386013) (lf 3326211)) (node (lf 12819062935) (lf 11732696719070832541742) (lf 128108474179749) (lf 3342685))) (node (node (node (lf 873787397950718084) (lf 17046683683) (lf 873787397950718084) (lf 873787397950718084)) (lf 92919941079177) (lf 1925327) (lf 16040960177)) (node (node (lf 113811198713999) (lf 125359358771296) (lf 113811198713999) (lf 113811198713999)) (lf 1369129474381414416) (lf 14967054487) (lf 68726725247036)) (node (lf 1237139) (lf 8254890043) (lf 140202833862863) (lf 3211553)) (node (lf 1319065) (lf 17114325167) (lf 495452590436827174) (lf 3309935))) (node (node (node (lf 11074183301) (lf 105565196386356) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 13758931085) (lf 1007699)) (node (node (lf 1543675923) (lf 138553901154406) (lf 1543675923) (lf 1543675923)) (lf 12953460881) (lf 15101272217) (lf 141304358756543)) (node (lf 7969714099905612644488) (lf 68723839311917) (lf 53332622934048) (lf 3178801)) (node (lf 123708011454609) (lf 1597507) (lf 128108608659625) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 126456051843126) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 16040714439) (lf 2089207)) (node (lf 1243022085866012676) (lf 33538661834773) (lf 1810525) (lf 17249050873)) (node (lf 12684845197) (lf 16980123837) (lf 6913040483) (lf 3227975)) (node (lf 95119098552453) (lf 1630279) (lf 2056427) (lf 126454038577176)))) (node (node (node (node (lf 286739) (lf 15301640227) (lf 286739) (lf 286739)) (lf 127005338443943) (lf 745549) (lf 17114718439)) (node (node (lf 9731940485) (lf 15435874371) (lf 9731940485) (lf 9731940485)) (lf 11879702695) (lf 6107586579) (lf 17114816699)) (node (lf 1252013892092182534) (lf 34088551759894) (lf 16980353229) (lf 3244303)) (node (lf 999887088542466190) (lf 106115691372719) (lf 1044961022799544484) (lf 3318163))) (node (node (node (lf 4630585349) (lf 12886278208) (lf 4630585349) (lf 4630585349)) (lf 128104447385737) (lf 1679437) (lf 17248919785)) (node (node (lf 927837190414786694) (lf 136354475212896) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751783057) (lf 14966907031) (lf 1153060609606779068)) (node (lf 1499287) (lf 12819341499) (lf 17114587355) (lf 3227941)) (node (lf 10805780625) (lf 35738289143856) (lf 9076870068535266394310) (lf 3219847))) (node (node (node (lf 1105927) (lf 125356405981236) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 1695823) (lf 2056439)) (node (node (lf 5570224147) (lf 16912449643) (lf 5570224147) (lf 5570224147)) (lf 3557187603) (lf 6241869907) (lf 9445881521099197104318)) (node (lf 972865490711117960) (lf 11658900734477227950124) (lf 123709890961617) (lf 3178813)) (node (lf 417827) (lf 811075) (lf 16712016101) (lf 138548129792016))) (node (node (node (lf 1122313) (lf 138550679928886) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 8781650092566125265038) (lf 2023607)) (node (lf 12147925139) (lf 29140413874196) (lf 1567320846287716428) (lf 17249018081)) (node (lf 14832607393) (lf 16980091053) (lf 1876069) (lf 3244363)) (node (lf 125905424130181) (lf 15503843527) (lf 13429720636300764741676) (lf 138548666662936)))) (node (node (node (node (lf 1204357) (lf 876579) (lf 1204357) (lf 1204357)) (lf 100617059360903) (lf 876635) (lf 17114718383)) (node (node (lf 11610988677) (lf 1597547) (lf 11610988677) (lf 11610988677)) (lf 16040452263) (lf 14564237461) (lf 68727732019293)) (node (lf 10268893331) (lf 1107989974220161190) (lf 1576312652513886286) (lf 3293461)) (node (lf 999903581216882830) (lf 140200686117039) (lf 61029808365639) (lf 3178861))) (node (node (node (lf 4630814725) (lf 15302197348) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 6241755205) (lf 17248886961)) (node (node (lf 2951695242168969035784) (lf 15301697636) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 97318390276241) (lf 135254427353238) (lf 69827243663423)) (node (lf 13745439023113) (lf 16845856923) (lf 17114587343) (lf 3309863)) (node (lf 15100813457) (lf 35738154827808) (lf 9076870068535266164902) (lf 11275468816))) (node (node (node (lf 2617434119) (lf 136351522422836) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 6375989319) (lf 2056371)) (node (node (lf 10403111059) (lf 138555109113976) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 8255168603) (lf 17249067261)) (node (lf 1532059) (lf 12685107381) (lf 141302345375905) (lf 3211583)) (node (lf 1466531) (lf 1613893) (lf 1925227) (lf 11275534360))) (node (node (node (lf 1677795333) (lf 123158187999296) (lf 1677795333) (lf 1677795333)) (lf 15906218125) (lf 5436448785) (lf 140754200477912)) (node (lf 12147957909) (lf 103366241173668) (lf 16980353243) (lf 3162371)) (node (lf 990895282853200012) (lf 69823350956091) (lf 59930162274341) (lf 3293521)) (node (lf 6641602578041397330052) (lf 5436399685) (lf 15906676909) (lf 12080021539)))) (node (node (node (node (lf 1335431) (lf 16643981347) (lf 1335431) (lf 1335431)) (lf 8486322024707362447522) (lf 1794253) (lf 140203773255855)) (node (node (lf 1216014783430647814) (lf 16912449603) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1450033) (lf 14765555860) (lf 68727664902236)) (node (lf 100615582834823) (lf 9076653868811560468630) (lf 15101321435) (lf 3277079)) (node (lf 53330676293657) (lf 17114325179) (lf 495453140528414790) (lf 3342701))) (node (node (node (lf 13221568645) (lf 16644374648) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 14832771277) (lf 1153052362329948336)) (node (node (lf 7674638256168252850316) (lf 139653278580836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686289) (lf 1777817) (lf 69827176415294)) (node (lf 13745371906056) (lf 68723839311931) (lf 53332689952801) (lf 3244331)) (node (lf 12953329809) (lf 1153027620231151776) (lf 7047274597) (lf 9664225296))) (node (node (node (lf 11208302727) (lf 12214362166) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 14966989007) (lf 16712130791)) (node (lf 1220629) (lf 12550824083) (lf 14832853147) (lf 141304358969537)) (node (lf 12550627475) (lf 12953559221) (lf 9445746397716005126304) (lf 3350935)) (node (lf 55528894275589) (lf 15369609413) (lf 1007723) (lf 10201096216))) (node (node (node (lf 92918464454791) (lf 15772155968) (lf 92918464454791) (lf 92918464454791)) (lf 4228259887) (lf 15101206735) (lf 8389615707)) (node (lf 12147957909) (lf 103366241058964) (lf 16980386013) (lf 3252619)) (node (lf 14966595739) (lf 69823216705591) (lf 486444291670442020) (lf 3342675)) (node (lf 30239724199943) (lf 7047094281) (lf 139104127590573) (lf 12885426211))))) (node (node (node (node (node (lf 548869) (lf 1597603) (lf 548869) (lf 548869)) (lf 10847144907794593103878) (lf 57179973910536) (lf 13503584176538450182222)) (node (node (lf 92919001391241) (lf 15033983072) (lf 92919001391241) (lf 92919001391241)) (lf 4228243471) (lf 14027432081) (lf 16980599003)) (node (lf 1237015) (lf 34088551858214) (lf 16980353229) (lf 3350935)) (node (lf 12819062927) (lf 106115691405495) (lf 130307497435301) (lf 3211615))) (node (node (node (lf 1089541) (lf 17046986878) (lf 1089541) (lf 1089541)) (lf 128104984289447) (lf 1794243) (lf 17248936169)) (node (node (lf 11745222791) (lf 126458870415456) (lf 11745222791) (lf 11745222791)) (lf 106114751783081) (lf 16577667271) (lf 141304224768189)) (node (lf 12282159251) (lf 4228341811) (lf 17114603743) (lf 3293473)) (node (lf 1319057) (lf 9371810785588751548590) (lf 128108608413863) (lf 3342703))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 15906611405) (lf 1007667)) (node (node (lf 3422724115) (lf 139653412798566) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 16711884953) (lf 9445881521099734106334)) (node (lf 972865490711134356) (lf 68723570810925) (lf 53332622835744) (lf 3211569)) (node (lf 1335331) (lf 565315) (lf 16712016103) (lf 9664552976))) (node (node (node (lf 13355901063) (lf 12214689846) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 13893165199) (lf 17114783927)) (node (lf 10268876947) (lf 33538661720085) (lf 68725987057755) (lf 17249050849)) (node (lf 14832328845) (lf 12685058221) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 125905692598437) (lf 6912860231) (lf 1941613) (lf 10201423896)))) (node (node (node (node (lf 548883) (lf 15302156388) (lf 548883) (lf 548883)) (lf 100616656707719) (lf 647235) (lf 16040911055)) (node (node (lf 112709673787525) (lf 15436636262) (lf 112709673787525) (lf 112709673787525)) (lf 12819243183) (lf 1522266157645053970) (lf 16846119099)) (node (lf 1252030384766599174) (lf 105015642742935) (lf 1826911) (lf 3178773)) (node (lf 999903581619568790) (lf 12953575607) (lf 1062975421309026468) (lf 3162467))) (node (node (node (lf 1409392645) (lf 1376323) (lf 1409392645) (lf 1409392645)) (lf 128104984289417) (lf 5436448837) (lf 17248919761)) (node (node (lf 1187857) (lf 138553498501216) (lf 1187857) (lf 1187857)) (lf 12953460911) (lf 135254830153926) (lf 1139548160517701820)) (node (lf 12282159239) (lf 16845873339) (lf 17114587343) (lf 3326245)) (node (lf 12953329817) (lf 35738289143840) (lf 9076870068535266394278) (lf 83572547584016))) (node (node (node (lf 1543577607) (lf 126455917625396) (lf 1543577607) (lf 1543577607)) (lf 1925295) (lf 5436465223) (lf 2023651)) (node (node (lf 10134659219) (lf 16913358972) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 8255152219) (lf 9445881518900173848766)) (node (lf 1269787) (lf 106115557187765) (lf 141302345474257) (lf 3277117)) (node (lf 811043) (lf 1614019) (lf 15638241449) (lf 139647641436176))) (node (node (node (lf 1140924423) (lf 139650191573046) (lf 1140924423) (lf 1140924423)) (lf 11611185293) (lf 1712209) (lf 2039929)) (node (lf 1220755) (lf 32988905898004) (lf 15101305051) (lf 17249018049)) (node (lf 846764701211852940) (lf 9298023808194401697964) (lf 59930162520133) (lf 3260747)) (node (lf 99517413499013) (lf 13893165191) (lf 13429788191944845393964) (lf 139648178307096)))) (node (node (node (node (lf 1335429) (lf 1925155) (lf 1335429) (lf 1335429)) (lf 127005875364007) (lf 12175328519692063703106) (lf 16040714415)) (node (node (lf 13758734477) (lf 1925315) (lf 13758734477) (lf 13758734477)) (lf 16040583343) (lf 14765719748) (lf 68727732019261)) (node (lf 10268893319) (lf 1107989974220161174) (lf 1576329145188302926) (lf 3326229)) (node (lf 1318945) (lf 17114341567) (lf 61029808365607) (lf 3195245))) (node (node (node (lf 9463472261) (lf 15436415078) (lf 9463472261) (lf 9463472261)) (lf 1044928033423917192) (lf 7315497029) (lf 1153052362330144976)) (node (node (lf 6493974569610265067656) (lf 15772450916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686313) (lf 135254830006422) (lf 69826438225983)) (node (lf 18143619768329) (lf 9224227824150620029082) (lf 1843297) (lf 3326247)) (node (lf 15101075617) (lf 106115557105825) (lf 9076870067985174806694) (lf 98965710602256))) (node (node (node (lf 4764917767) (lf 138550545711156) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 7449731143) (lf 1859763)) (node (node (lf 12013723795) (lf 139654620758136) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 6376087579) (lf 141304359002337)) (node (lf 1794203) (lf 139100906021045) (lf 9445746397716005191888) (lf 3277119)) (node (lf 1859747) (lf 6778626117) (lf 893035) (lf 98966247473176))) (node (node (node (lf 1677860873) (lf 125357211287616) (lf 1677860873) (lf 1677860873)) (lf 8707709976289488437388) (lf 53331750395921) (lf 136905708339416)) (node (lf 1253525) (lf 103366241173652) (lf 1810651) (lf 3187075)) (node (lf 990895282450497676) (lf 35738356211759) (lf 486445941139456068) (lf 3162451)) (node (lf 8412490009117514285188) (lf 4765294601) (lf 16980484301) (lf 12080930868)))) (node (node (node (node (lf 1597575) (lf 16644333688) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 1925325) (lf 9372022478413690945710)) (node (node (lf 9731956871) (lf 16913031292) (lf 9731956871) (lf 9731956871)) (lf 35737416622097) (lf 120960776175764) (lf 68727664902204)) (node (lf 10268893319) (lf 1531963) (lf 15101321423) (lf 3293463)) (node (lf 53330676293649) (lf 12819292335) (lf 495453140528414758) (lf 3211631))) (node (node (node (lf 10000375941) (lf 16912810108) (lf 10000375941) (lf 10000375941)) (lf 483373) (lf 15906513101) (lf 1153052362061512880)) (node (node (lf 7674638256168252850312) (lf 15435915366) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751733905) (lf 16711950553) (lf 69826371108926)) (node (lf 17593863946248) (lf 68723570860085) (lf 53332555735073) (lf 3260715)) (node (lf 15101075617) (lf 9445602264933595480224) (lf 8121032807) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 13087719478) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 16040730831) (lf 2040055)) (node (lf 29138736029715) (lf 6863008549520194945170) (lf 16846151899) (lf 17249067233)) (node (lf 10805797013) (lf 139101174472885) (lf 9445746397715736690848) (lf 3178821)) (node (lf 10773132750418740527108) (lf 13758931077) (lf 1941739) (lf 13087473688))) (node (node (node (lf 92919001325703) (lf 136352327729216) (lf 92919001325703) (lf 92919001325703)) (lf 7449485359) (lf 123709085573265) (lf 8389615675)) (node (lf 12147925125) (lf 1499191) (lf 1843421) (lf 3260675)) (node (lf 12819112087) (lf 69823216672815) (lf 486445941139210276) (lf 3178845)) (node (lf 56628540203047) (lf 57179973926980) (lf 9298226494919463764140) (lf 12886237248))))) (node (node (node (node (node (lf 155655) (lf 15033172003) (lf 155655) (lf 155655)) (lf 100617059377319) (lf 647245) (lf 13503516619794991923246)) (node (node (lf 684626317392527492) (lf 15301640259) (lf 684626317392527492) (lf 684626317392527492)) (lf 7449600047) (lf 15101206673) (lf 16980598971)) (node (lf 30238247673875) (lf 34088551858198) (lf 1810637) (lf 3293449)) (node (lf 14966546575) (lf 12953575611) (lf 1062977070778040516) (lf 3244383))) (node (node (node (lf 1409359877) (lf 12080971828) (lf 1409359877) (lf 1409359877)) (lf 128104447402121) (lf 1925339) (lf 17248936145)) (node (node (lf 13892706439) (lf 15033262176) (lf 13892706439) (lf 13892706439)) (lf 97318524493969) (lf 14564253847) (lf 1153060609606910172)) (node (lf 12282159239) (lf 8254906427) (lf 17114587355) (lf 3178789)) (node (lf 1581217) (lf 1581121) (lf 131407143297191) (lf 3252619))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 1925293) (lf 14832738445) (lf 811059)) (node (node (lf 5570207763) (lf 16643981419) (lf 5570207763) (lf 5570207763)) (lf 3691421747) (lf 1794139) (lf 9445881521099734106302)) (node (lf 972861642219094152) (lf 11658630518499585720364) (lf 53332488618016) (lf 3244337)) (node (lf 303139) (lf 581699) (lf 15638257833) (lf 15771762704))) (node (node (node (lf 13356032135) (lf 15772074038) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 16040845519) (lf 2023655)) (node (lf 99516071190675) (lf 32988906012708) (lf 68725987057741) (lf 17249050817)) (node (lf 14832607387) (lf 139100905971885) (lf 15504023779) (lf 3162443)) (node (lf 99517145063557) (lf 6912794631) (lf 68726792429645) (lf 15771828248)))) (node (node (node (node (lf 9518817198302440767492) (lf 15435874339) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875314855) (lf 745551) (lf 16040911023)) (node (node (lf 11611021453) (lf 876611) (lf 11611021453) (lf 11611021453)) (lf 12819226791) (lf 14832836805) (lf 9372081034554964132026)) (node (lf 10268893331) (lf 135801968320663) (lf 69825498701915) (lf 3227925)) (node (lf 999903581619568782) (lf 140200686117047) (lf 1062977070777794724) (lf 3228003))) (node (node (node (lf 2483200005) (lf 1597608) (lf 2483200005) (lf 2483200005)) (lf 792726454291169416) (lf 6241787981) (lf 17248919729)) (node (node (lf 44533509398537) (lf 139653010145376) (lf 44533509398537) (lf 44533509398537)) (lf 11879702673) (lf 122060287819926) (lf 1153060608667254972)) (node (lf 1253401) (lf 12819325083) (lf 1827023) (lf 3211559)) (node (lf 15100813465) (lf 292768064666468384) (lf 8781695141208057757862) (lf 9663963152))) (node (node (node (lf 2617319431) (lf 12080472116) (lf 2617319431) (lf 2617319431)) (lf 1532067) (lf 6376005711) (lf 2023603)) (node (node (lf 10403094675) (lf 17046683755) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 6241869851) (lf 9408965512754617893054)) (node (lf 155037179535378) (lf 12953559227) (lf 123709890896033) (lf 3309885)) (node (lf 1351843) (lf 1630403) (lf 136904835899561) (lf 10200834072))) (node (node (node (lf 1677795335) (lf 12885450816) (lf 1677795335) (lf 1677795335)) (lf 15906218149) (lf 6510223439) (lf 1153058410315186392)) (node (lf 12147925139) (lf 103915996995749) (lf 139103322218715) (lf 17248821441)) (node (lf 990879889287708812) (lf 1564735) (lf 59930162520101) (lf 3293515)) (node (lf 125906229502117) (lf 15503777927) (lf 16980484325) (lf 1376291)))) (node (node (node (node (lf 1597573) (lf 1335403) (lf 1597573) (lf 1597573)) (lf 127005875298439) (lf 1695949) (lf 140203773452495)) (node (node (lf 918828891648401540) (lf 16643981379) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452239) (lf 14765719700) (lf 68727731888189)) (node (lf 12282175639) (lf 1107986125593821334) (lf 15101321435) (lf 3211543)) (node (lf 35736342700049) (lf 12819325111) (lf 56631493189671) (lf 3244397))) (node (node (node (lf 10000343173) (lf 1376363) (lf 10000343173) (lf 10000343173)) (lf 1044931881915957384) (lf 7315628109) (lf 1153052362330144944)) (node (node (lf 7674566190327676371080) (lf 136354743648356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 1843417) (lf 69827176546398)) (node (lf 18143619751945) (lf 1548349) (lf 53332690051153) (lf 3162411)) (node (lf 12953329817) (lf 869299194305052832) (lf 1908841) (lf 100065222246416))) (node (node (node (lf 4765048839) (lf 139650057355316) (lf 4765048839) (lf 4765048839)) (lf 3288703013) (lf 7449862223) (lf 137455464104114)) (node (node (lf 12013756563) (lf 139654889193596) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 14967087323) (lf 141304359002305)) (node (lf 14698111123) (lf 16980091067) (lf 8302034753247350751392) (lf 3309887)) (node (lf 1351717) (lf 6778560517) (lf 909419) (lf 100065759117336))) (node (node (node (lf 9739988966106397196292) (lf 126456722931776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1433647) (lf 6510223377) (lf 2056315)) (node (lf 99516071190661) (lf 99517749035156) (lf 16980353243) (lf 3195139)) (node (lf 990895282853150860) (lf 69823350956087) (lf 486445941139456036) (lf 3227987)) (node (lf 8412526040113556504708) (lf 5436399625) (lf 16980484269) (lf 12214255651)))) (node (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 1695939) (lf 17248936173)) (node (node (lf 11745239183) (lf 17046683715) (lf 11745239183) (lf 11745239183)) (lf 35737416605713) (lf 14967054535) (lf 68727664771132)) (node (lf 12282175639) (lf 4228358203) (lf 17114603743) (lf 3195163)) (node (lf 1297071879269580816) (lf 140200551833775) (lf 468430992672604198) (lf 3244399))) (node (node (node (lf 11074117765) (lf 17047027838) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 14832738501) (lf 1153051262549885104)) (node (node (lf 7674638256168252833928) (lf 15772467302) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460905) (lf 15101272217) (lf 141304358985967)) (node (lf 17593863929864) (lf 35738221977645) (lf 53332622934096) (lf 3309867)) (node (lf 106113677861009) (lf 1153027620231053472) (lf 8121032805) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 123157516910646) (lf 11208351879) (lf 11208351879)) (lf 3020201997) (lf 14027448463) (lf 16712130743)) (node (lf 29138736029701) (lf 1482805) (lf 14967070875) (lf 17249067201)) (node (lf 12684894363) (lf 12953559213) (lf 9445746396616225063072) (lf 3293509)) (node (lf 10773348923200854310916) (lf 15369543813) (lf 1958123) (lf 123155503644696))) (node (node (node (lf 84122371432581) (lf 138551351017536) (lf 84122371432581) (lf 84122371432581)) (lf 4228243495) (lf 14027448465) (lf 8523833435)) (node (lf 1220741) (lf 34638307680279) (lf 139103322218701) (lf 3293443)) (node (lf 14966595727) (lf 11732417495893935570990) (lf 125909316706469) (lf 3244381)) (node (lf 56628003266567) (lf 43985163288584) (lf 1957999) (lf 548899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcdc46cc5090d59 0xc44327831891b7 0x7b41b282fa8623 0xb4418a431981fa) (w 0x3f40f382fa91bb 0x238633c86ba91bf 0x238e135826d02d9 0xe261c4839304a5)) (q (w 0x25a472c6430d75 0xd6c17a48e78886 0x198c29684ac91d3 0x1bd439381de91d7) (w 0x16b2476c00f0de6 0x4f2477c64f0caa 0xb1c18348f180ea 0x23d634186a691e7))) (q (q (w 0x46447bc6630961 0x21542f7884a91f3 0x23f60d7814891f7 0x23fe1c3839104a5) (w 0x166a480c1ad0291 0x3ec24b49038ac6 0x241e3d58768920b 0x94a484c6830d55)) (q (w 0x1eac39c490b8746 0x243e1ca86c8921b 0xc52488c3a10621 0x161a489c6650742) (w 0x19ac18a49158bde 0x246633c86b6922f 0x1aa248dc6790d71 0x22d4129491d8d06)))) (q (q (q (w 0x247e0e781e103d2 0x19e4490c3770d75 0x249610482529247 0x1c7a493c21100d1) (w 0x784129471f8f56 0x24ae15882529253 0xc12496c2c705d5 0xf02140c2850502)) (q (w 0xdbc1d84285857e 0xb2435b8382925f 0x17bc35749318c8a 0x1c06380871c9267) (w 0x105439f878b0edd 0x184c129471d8482 0x83418b49358bbe 0x24e60f082fa926f))) (q (q (w 0x24ee0d68395077d 0x1d0612087050e81 0x24f61c6820d0621 0x15e249fc2d90629) (w 0x1a1c12949418c8e 0x23e629888f89287 0x1c624a2c1a30285 0x142424b47198f4e)) (q (w 0x252616882f4928f 0x8a132c26504a5 0x1aba44cc81d1132 0x2536285894b8bea) (w 0x3624a7c1510045 0x3b416c895182a2 0x83c33485b292a7 0x255e1b482f492ab))))) (q (q (q (q (w 0x94a4acc2070621 0xafc11c43998732 0xddc1d8495b83d2 0x257e33f86ba92bb) (w 0x15524b0c1ad0281 0x199418b496389fe 0x1cfe39f824092cb 0x62a4b3c6590ce5)) (q (w 0x118c30e496982aa 0x25b608082f492d7 0xc5a4b7c15709c1 0x7440e987f90cd6) (w 0x255e168895692e3 0xc124b9c6790d3d 0xd044b9497586ee 0x25e6346865692ef))) (q (q (w 0x181c20a89070f39 0x25d4322892092f7 0x25fe34186c492fb 0x3c39d87a70df1) (w 0xd541b382529303 0x260e1a0869c86ab 0xb9a494c92905ed 0x19042bb4985858e)) (q (w 0x262619b869c930f 0x13824c5c2d105ed 0x13824c6c15509ee 0xcdc1d7498f82aa) (w 0xcdc17a49918d5a 0x265632383049327 0x94a4cbc2c70609 0xe921abc35706d6)))) (q (q (q (w 0xcbe0c8818b065e 0x362381c7050e05 0x179434d470585aa 0xe5c13582529333) (w 0xb4446e82f705ea 0x1a3416b86569337 0x255e07e8956933b 0x265a4cfc6790d35)) (q (w 0x66c2a149a186ee 0x11642fc84289347 0x26961e7863d0c6e 0xeca4d3c68b04a5) (w 0x6943dd49a98682 0xefc1af88fe9357 0x4f24d6c1a70782 0x11b42a349af820a))) (q (q (w 0x26ce0d383ba9363 0x1be637d86f9001d 0x18e237dc1530319 0x10d434d49b58bca) (w 0x26e614d83b0936f 0xbca4ddc46d0c71 0x82c12949bd85a2 0x27061b786b8937f)) (q (w 0x1aea4e1c15302e5 0x260412049c58a22 0x271e0f789bc9303 0xba24e4c4770a8d) (w 0xb6c32b49cb8c8a 0x1cec12049cd8d16 0x273e32085748e77 0x94a3b5c76b0829)))))) (q (q (q (q (q (w 0xd4c12949d1869a 0xcb449449d386ca 0x263a196c5e30ca6 0x222494c6890a56) (w 0x35c16e49d58072 0x275e047827485bb 0x1eca4ecc1530669 0x1bcc00749db80ea)) (q (w 0xcdc1db46f38dea 0x27761b788dc8deb 0xeda4d3c5e3134d 0xfe42a249df8362) (w 0x278e34186c693c3 0x125a4f2c2c70611 0xf4c1ff49e789c6 0x27ae1ef858a93d3))) (q (q (w 0x1b3a4f6c1a702ed 0x37c09f49ef8742 0x27ce0d383b693e3 0x2436120890d0f09) (w 0x5c24fac4b90ce9 0x23c05d49f782a2 0xba4322869e93f3 0x5c4045894e93f7)) (q (w 0x253e249848f02ee 0x1f324fec2bb0175 0x4140c849ff834a 0x280e06d849a9403) (w 0x2542502c2d90cad 0xe6c367495181da 0x28264d38253140f 0x5c2505c4c50ce9)))) (q (q (q (w 0x5440c44a0d82aa 0x28460d18144941f 0x195a509c06b0805 0x1e1250ac3330662) (w 0x1454483c415120e 0x281e3458a06942f 0x1f324e8c35913a1 0xd7c1294a198356)) (q (w 0x11042c4434f869e 0x10f431b4a1b8b16 0xaac4e84a1d8c7a 0x2f250fc3bf0776) (w 0x14742564a21813e 0x28960de83be9447 0x12ca513c5170959 0x2262514c66b024a))) (q (q (w 0x19e446a4a2b824a 0x158c2ce4a2d8d3e 0xb4c0fa82f2945f 0x75c17d4a31848a) (w 0x1804301871c9467 0x28de0fc859c946b 0xeec1e082b911fd 0x28ee290855c9473)) (q (w 0x157623d851d0ab9 0x156251ec5010abd 0x169418b4a3f89e2 0xdc0a245a58966) (w 0xa2c1df4a418292 0xa2e1ac89d111fe 0xeec1e082b711fd 0xaac04f82989487))))) (q (q (q (q (w 0xd644e8828b11fe 0x12dc258428b9486 0xdc01c82fa948b 0xc340318218948f) (w 0x17bc3544a49851e 0x99614682649497 0xbca526c0fb0931 0x195417b4a4f8caa)) (q (w 0x1c0e381800e94a3 0x16c2529c6610b59 0x29562b385c10cce 0x64252bc217062d) (w 0x27405e4a59813e 0xe661cf839894b7 0xc5a52ec1f105ed 0x297e16888dd051e))) (q (q (w 0x28ca530c51f11ed 0xa440c84a33866e 0x2372531c39d0622 0x158c2cf4a658732) (w 0x266e52f899a94cf 0x1b1a532c66514c9 0x17c05a4a69934e 0x13ec24b405f80b6)) (q (w 0xd841a8825294d7 0x29b632986c686a3 0x1262537c5670b55 0xe341884a718076) (w 0x1b2430989a694e7 0xdbc3644a758d9a 0x29de3228677060e 0x182c503890b14e9)))) (q (q (q (w 0xe6c364490b8cc2 0x1b3253cc9a704a6 0x7d2365c6cb0c96 0x239a0fac03f04da) (w 0x74452446cd8082 0x7d60e781f491cf 0x1a3a10dc1d10435 0x177c30e468f8bc6)) (q (w 0xfc61e783f08c3b 0xf822b4c3d10ad1 0x74410c43e1879a 0x87e0e8821e8433) (w 0x17f210ec1d10439 0x73c0f945fd8bba 0x7de0e781f683e7 0xb724b5c5df12d5))) (q (q (w 0x19744fa42dd8662 0x27d625d8a4c8663 0x17b2132c1cf04c9 0x17542f545ed8baa) (w 0x80e0e482028bd7 0x1232102c1c90409 0xf141ec448d8792 0xfa61e383e887b3)) (q (w 0x18220eec1c703b9 0x175c30246098bae 0x181e2eb86068c0b 0x77a2b2c5d90ac9) (w 0x49c49e41df838e 0x269612389a4927b 0x290a127c24f1461 0x175c51a4a318362))))))) (q (q (q (q (q (q (w 0xa2e0d8828a946b 0x24c24a7c3cd129d 0x71c4764931858e 0x1bfe37f800e91db) (w 0x3a37bc6f7001d 0x1cdc120400f8dfa 0x1cde39c82408dfb 0x1052120c73d0481)) (q (w 0x1da420a47398ece 0x1d9e3b684148e7b 0x10523b4c76f0829 0x1ddc24644158ee2) (w 0x1dbe3bc848c8edb 0x12323b8c77b0919 0x1e3c2b2448d8eea 0x1dde3c885648eeb))) (q (q (w 0x1bf22b2c78d0ac9 0x1ea439c46fd8f52 0x12363d4848c8e73 0x1ca22b2c7a90ac9) (w 0x1eac3ca47298f56 0x1bde3d586f68ef3 0x1cf239bc7ab0e6d 0x1e9c387473d8f56)) (q (w 0x1cae3d3872a8e1f 0x1d8a398c7a70e61 0x1e9c3b647638f4e 0x1dd63d387748edb) (w 0x902007c7a1001d 0x1e843b342418f42 0x1c1e3c587068ecf 0x1c92389c78b0e25)))) (q (q (q (w 0x1e2c3af47258f16 0x1dce3c587728ebf 0x1bfa3bdc78b0f11 0x1e2c3b446ff8f16) (w 0x1d663ad87588ed3 0x1cd2396c75b0e59 0x1d6c38a47358eb6 0x1d463ad87508e2b)) (q (w 0x8a3a4c75b0e91 0x107c011475b912a 0xf361e68022883f 0x8a3c4c8010045) (w 0xf0c011478b9126 0xf3e1e780228787 0x8a1e8c3d10045 0x109401144198832))) (q (q (w 0x1e364178022884b 0x8a3c7c8890045 0x2274011479190e2 0x1e8645080228f2b) (w 0x8a3d3c85d0045 0x1f7401147a9911a 0x1f7644280228f57 0x8a400c8470045)) (q (w 0x8421440238f7a 0x1ef640284288043 0x10a200bc0170851 0x20643de401d803a) (w 0x1d6e40c875a8853 0xb722b4c1d50ad1 0x7143c442dd83a6 0x1e2e40b878a8f13))))) (q (q (q (q (w 0xf421e1c8030785 0x7343bb43d183aa 0x15960e685648eef 0x1e323bac1cd0ee9) (w 0x20343c7478d8fe2 0x1e463fe87908f1f 0x1e823cac8210f29 0x1fe43d347a1904a)) (q (w 0x1ea640887a88f4f 0x1f723d5c7d10f55 0x1fd440047bd9012 0x8e3d880228fbb) (w 0x2602400c1a5129d 0x2262402c2cb0592 0x232400b801d0042 0x20be33485b09033))) (q (q (w 0xb1c1744847841e 0x21c616a82f690bb 0x3e43c6488583d2 0x10d438e488981d2) (w 0x15dc2bc85d504b6 0x171c3058636911b 0x22560f382f69127 0x218244ec5bf1175)) (q (w 0x11ec2aa48a18b7e 0x212a4c0c523129f 0x16fc45c4a438b7e 0x182c2e388ee9493) (w 0x17cc10589a694f7 0x182c44986c70b5a 0x29f62e685670cc2 0x182c53fc20f0b59)))) (q (q (q (w 0x2a0e28486ae9503 0xc5a542c3d30935 0x17e335812d00be 0x93c169804305e5) (w 0xbec0fa8176849f 0x15dc320869a950f 0x2a2e0eb85789513 0x1abc35582691285)) (q (w 0x197425c867284d3 0x2a3634186c89287 0x93e169824f05e9 0xade15b82ab04a5) (w 0xeda547c1070df1 0x11b405d4a9186de 0x257e287895e9527 0x2762359c6b30c91))) (q (q (w 0x2a5e3438a9585a6 0x263254cc6b50a89 0x3624c6c6850a52 0x2a7616a8a9b8246) (w 0x1f2254fc0eb02a2 0x2a8640e88c9056e 0x2a8e086800f0e35 0x2a9608382cf060d)) (q (w 0x2a9e33185311519 0x2062546c6631519 0x9043a64aa98a4e 0x2740c8434b8696) (w 0x2ab600787109557 0xf0a557c1a50f71 0x2ace0778ab18206 0x2ad629785291031)))))) (q (q (q (q (q (w 0x5c00e80210f21 0x2ae604580be956f 0x1e8255dc6450609 0x2af64688017003a) (w 0x2d255fc3950779 0x2b0e04e8ac1811e 0x71c0e685771015 0x2a3e0848a8e958b)) (q (w 0x195a563c1d71379 0x4b43d04ac985aa 0x176c34e88ca9597 0x1d2c1a34acd8baa) (w 0xe041208754959f 0x36c24b4381863e 0x110c02083e095a3 0x2b4e08081770936))) (q (q (w 0x285a56ac5db0d35 0x2b5e4b9869f0cf6 0x12ba56cc2cd0c91 0x19f434f4adb8a5e) (w 0x2b7e33186ce95bb 0x2b8609181291131 0x1ae2515c12d1455 0x2472571c27b04fa)) (q (w 0x36c09f4ae58dae 0x2ba60d38abe95cf 0x2bae39c87930bd9 0x2bb62ea825b0862) (w 0xef2575c5d515d5 0xf8c2014aef91fe 0x2bce12d8aea95e3 0x9ec13c8abb15c5)))) (q (q (q (w 0x2afe36f8abe9577 0x25fa57ac6fd0e85 0x17642bb4af78da6 0x2bee3698a8c95f3) (w 0x2bf609681250f29 0x2bfe13d82790615 0x1a8a56ac5d515a9 0xcec56e4b0184b2)) (q (w 0x2c160d88abe9607 0x179c21689cf0d35 0x2ab655680e2960f 0x2202584c1a7157d) (w 0x1542cf4b0b8a62 0x9f413c8a2e961b 0x2c462b18576961f 0x2c4e22984570b35))) (q (q (w 0x2bba586c0531619 0x209446887cd0362 0x2c56305863c95df 0x13aa58bc5630ae9) (w 0x21ba58cc7670f02 0x2c7644d8b1b8dce 0x1ada579c43715e5 0x1aea58fc5db0bae)) (q (w 0x2202590c3730d02 0x235a591c6d30dce 0x2c8e591887f0dbe 0x1b2a592c4370ae9) (w 0x1dfc2754b278c16 0x2ca62b18b0c8eff 0x1ada595c3370759 0x2cb6288854508a2))))) (q (q (q (q (w 0x1a7257cc5d515f1 0xeb2597c5e904b2 0x4045424b3186e6 0x71c0e685791667) (w 0x1a4c2b78648966b 0x273e4e7869c8d27 0xf3259bc0c31559 0x11dc2024b39808e)) (q (w 0x17a44c38b2e9677 0x2c0612d8b00930f 0x1e52597c60b0d9d 0x182c2d94b3d8206) (w 0x14344704b3f8cc6 0x2d0e0d88a5a9683 0x2ce25a2c1010935 0x4ac18d4b39839e))) (q (q (w 0x2d2628684ae968f 0x1b2255bc87b156d 0xf8c5a44b4b8dbe 0x2d3633b86ce9693) (w 0x2d2a5a7c2c30f99 0x17642ba4b4b872a 0x1a0435c4b518baa 0xd9c2fb891c96a7)) (q (w 0xabc127825286cf 0x59405d491d8576 0x74297847f0316 0x2ea5aac129013a) (w 0x27025abc0a108fe 0xfac23549c18bfe 0x14bc050847f0c1a 0x2426369890896b3)))) (q (q (q (w 0x69c53a82b90779 0x17aa5adc6df072a 0x181a5aec7690f32 0x5c3c74b5f8f4a) (w 0x1b3c18684b496c3 0x1b3c47384b496c7 0x2cc619d8b3091cf 0x16b25b2c3790761)) (q (w 0x38a10ac60f042a 0x1d541c14b678186 0x7d44ea80be8707 0x2a1c17d850716aa) (w 0x7d648e81a50202 0x1c723aac6510d9d 0x13dc40c491d9642 0x1a1c35649d58a16))) (q (q (w 0x1b7c1c48a7496d3 0x15dc32086a096d7 0x1a8612d825704b2 0xae4156838914d1) (w 0xf5c2004a698dbe 0xd6c080894896db 0x126421f83e096df 0x4c0778b71892e)) (q (w 0x11fc0d280b68027 0x113c2a14b738142 0x25fc14a8a7896eb 0x10021b3c367151a) (w 0x7459c4a8d87a6 0x2de600b83e096ef 0x2dee24b8499087e 0x274c5bec3a314e9)))))))) (q (q (q (q (q (q (q (w 0x143c3b44b7f86ca 0x143c3b54b818a22 0x132428a4b838a22 0x23440108abc970b) (w 0x22d400e8b60957b 0x2e1e25c849696c3 0x244a5c4c531113d 0x138c2a149138256)) (q (w 0x287c14a89d09717 0xa2e0d88a310516 0x94a23ac4750a8d 0x151215cc2b9055a) (w 0x1b144684a1f88ee 0xbda5c6c5df0bc6 0xae41dc4b8f8ca6 0x2e4e0dd83c09723))) (q (q (w 0x4145cac3e30969 0x2e661ad82fa972f 0xf025cdc53116d5 0x3bc1e74b9d8586) (w 0x2e8633d869a973f 0x8625d1c3430765 0x2e962d885ab0526 0x15a25d3c50d0a89)) (q (w 0xb444894ba98bc2 0x2eb604881769757 0x23d62fa850511e9 0x2ebe157809f0175) (w 0x2ec630983a30d8d 0x2ece08089d305e9 0x19ba5dac09d0169 0x2e425dbc6590db2)))) (q (q (q (w 0x1d459d424f849e 0x2ee622985449723 0x184c5a64bbb87fa 0xd944e9869f0732) (w 0x1cb40ee4b4d866e 0x9742ba841507ae 0x2a2435186410cf6 0x11bc5dd4bbd8d36)) (q (w 0xeb413d82a09777 0x2efe2f486990766 0x2efc2be8a33139d 0x2e445dd84150e92) (w 0x13940808b4507a6 0x20b441b84e309ce 0x2d9c09e4a339056 0x2d9e1eb83f9027e))) (q (q (w 0x1ea2350c6a11745 0x2f405f809d0116 0xbe25d1c1a5153e 0x2c3c1d84bc18202) (w 0x15d25e2c3751787 0x28225e3c3d50bce 0xb0415487c70f62 0x94a3d8c639056a)) (q (w 0x18e450382b50552 0x26d616089b49413 0x22625e4c5310d9d 0x15d253dca7b0422) (w 0x1d143878bbf16ce 0x1394273873d0ed6 0x2ccc5a84bcb88ee 0xd0c03981dc96a3))))) (q (q (q (q (w 0xf8c4e7857d0802 0x1cac2d58bbf16ce 0x1dac2b087450e1e 0x13942738bcb0e7a) (w 0x26d42ba4bcd88ee 0x2f341e283cb0f76 0x26d623b846d0c16 0xff25e6c44107c1)) (q (w 0x1cda5e7c3c7078a 0xeb43a2837106ea 0x2f462f48699177e 0x2c4a5e9c1d70465) (w 0x2e142a24bd58ac6 0x1394273873d0f0a 0x138c44b8b510f0b 0x2f5e344898e970b))) (q (q (w 0xff25eccb130a89 0x1ac450b4bdb87ca 0x28263058a0897bb 0xa825bacb750a8d) (w 0x7f41824af595ea 0x8041844bdf86ea 0x1cec37f8a8f17c3 0x11342cd4be38e7e)) (q (w 0x2f665ec844d88a2 0x1e42504c5c71411 0x2f405f809d0116 0x1ec040879097cb) (w 0x2b5c19b81f497cf 0x11dc50b87b3098e 0x151c2a1846d08e2 0x4bc2df8a3316ea)))) (q (q (q (w 0x20e441b87f10d62 0x14d43788833105a 0xf2c2ba41f59076 0x1ec42f28bbd078a) (w 0x2c1c56a846d08ee 0x1ec628685c70c16 0x216c2bc8b4d158d 0x200c44883c50796)) (q (w 0xbd416286489467 0x2eac43181010ac6 0x2b5c33d84d1066e 0x14343d88a33142e) (w 0xb7c56a8b070a86 0x151c22786630d62 0x1ea2519c5bf0a86 0xb0454f8ba300f6))) (q (q (w 0xfe409f4ac78f86 0xbcc06d81d70af2 0x158c32482c505ea 0x134419b88df158e) (w 0x2b5450b8ad70cf6 0x243256bcb0708da 0x10444458515178a 0x11dc56b44118ffe)) (q (w 0x150c35084110a8e 0xb7c3d88ad51606 0x150c2a386630d62 0x1a865198b750b7e) (w 0x237c3c7807b14b5 0xb040d2869f066e 0x285c54f87c10cf6 0x150c236847108ee)))))) (q (q (q (q (q (w 0x22cc4438b750a8e 0x26d2350c6b10d42 0x264c4e747b18b8e 0x2d9c5df82d10202) (w 0x158c38a874910c6 0x139c16f8bcb082a 0xbda38ac47709ca 0x15e4168810103ae)) (q (w 0x24361e283cb10b6 0xb7c23787b10e29 0x2d445ee4715921a 0x2ccc5dd490d921a) (w 0x1c542a2890d1327 0x138c33185bf16a2 0x237a38ac4e509ce 0x158c34e8ac7066e))) (q (q (w 0xf142ba490d8c82 0x1ec45e8890d1796 0x2cd433182df08ee 0x1c545a8846d09c6) (w 0x1c5623786a109c6 0x15145e78993142d 0x138c3588b510e2a 0x1c5635084e509ce)) (q (w 0x1ec621c84411411 0x2ea38ac5bf0e29 0xe8c04f818f02c6 0x11b4486cad313a6) (w 0x285c2a28531034a 0x2e445dd87c10582 0x22cc45a880d0d62 0x2d645b04993910e)))) (q (q (q (w 0x11dc50487c10882 0x22d4406866308da 0x1ec45b049b58a62 0x26d42a28a170896) (w 0x22c42988a9f17ae 0x2d141e989930b7a 0x203445a88b3110e 0x138c27384e50e2a)) (q (w 0x1a8633186b10d42 0xd605e80350175 0x20645aa80a11132 0x24340d288c90a0e) (w 0x285c54f81a5098e 0x231c40e86b10a1a 0x11c423688971192 0x150c23b87c908de))) (q (q (w 0x1c5623b87c90582 0x1ec646f8a7b05e9 0x17f238ac7150a8d 0x243622083e10632) (w 0x264e2e3860b0c71 0x18e405e82270531 0x274c30983a3013e 0x89e16081a515a6)) (q (w 0x207423684770f92 0x20624dac4e31192 0x14345048bd70872 0x151422588c9103a) (w 0x2d1433186b1170a 0x2f6c3c24a3389c6 0x1ac44da8a331182 0xf4c45b8897118e))))) (q (q (q (q (w 0x2cfa3c2c4e3168a 0x274c40c820b07d6 0x28245eb87b10872 0x20743318531153e) (w 0x16dc2dd88c11192 0x4045a2890d0f0a 0x1a8445b871509c6 0x1c5614f83b28d43)) (q (w 0x14d437886a103e9 0x1a8629384ac83eb 0x2a7c5578be717c9 0x11b423b87b90582) (w 0x7723c2c82b0a8e 0x1ff411347b184c2 0x8e2113c82b10f6 0x10141f0806b03ce))) (q (q (w 0x89c23686310872 0x24345c887b90582 0x138c4158b4507a6 0x21f443a85bf0f0a) (w 0x7d629a86f103ea 0x7840f389250849 0x8dc11c8a07156e 0x18c4313848508fe)) (q (w 0x2a7c1608be717ca 0x1ff443d8b0b0f72 0x6540cd81991056 0x1bc433186b103ea) (w 0x171c54041f58a6a 0x189e23183f0844f 0xbd23c2c199143d 0x19944f1490d81e6)))) (q (q (q (w 0x26d637286a6924b 0x295a504c5ef0d4d 0x17cc1c44a338cd2 0x19843058a6894af) (w 0x29a602e83f094b7 0x2b9236dc6db12cd 0x184c1a883b90c46 0x84c188462393c6)) (q (w 0xa4c2d3821c8427 0x27c0c4429380ce 0x29ee371867292cf 0xfc2540c11f0965) (w 0x12cc2588ac788c2 0x166a572c65d15af 0x16f441a4b0787ca 0x51402c814a9617))) (q (q (w 0x2cd604780be9667 0x2cfe2f981ef0b11 0x1e325a6c5670b11 0x125a5aac10301de) (w 0xd944e34b61896e 0x297607e8a5c938f 0xeca5b3c12d0965 0xc12580c3431602)) (q (w 0x1eea5bac1c90396 0x121c1ff8b8580ea 0x2ef61e283c708da 0x20b25dfcb850279) (w 0x159c32b4bc5850a 0x2f461bb889e9797 0x125a5ebc6790c91 0x1eea022c495008a))))))) (q (q (q (q (q (q (w 0x1ac03a8237057a 0xbd416a8b3897bb 0x66c09c4be585f6 0x2fa65f2849a97cf) (w 0x20b25f5c0cf0785 0xb1c3244bed8ba2 0x1b2a5f7c3cb0792 0x3e45f54bf18c26)) (q (w 0x222c2dc859a97d7 0x227c36285ff0c16 0xf241e386490cf2 0x221a5f9c8870796) (w 0x16fc035882d12b6 0xf1c1fe83ff0b6e 0xd8c355495b878a 0x2fd61d3889b163a))) (q (q (w 0x19e444f8663121d 0x1b4c5e883ac921f 0x2f4635686a7066e 0x221c5fbc5bf0ae9) (w 0xf2c1e285e50bde 0x222a5fdcbd117f3 0xddc2dc889f1216 0x224440183ad0aea)) (q (w 0x17bc44383cb078a 0x6cc2ab490b8bca 0x1b94243855a97fb 0x2cbe3308b2e97ff) (w 0xf1c30485a31116 0x1e9444f83cb081a 0x223c3ff829f0e82 0x14243418bfa853f)))) (q (q (q (w 0x300e0f482fa9803 0x3016330860b0d89 0x1cea600cc01113d 0x23cc19c810b0e32) (w 0x34004888f0ffe 0x223c3ff834a980f 0xec412c8abb180e 0x2b62604c12f075a)) (q (w 0xf2c1e48c0b8646 0xb1459c82f8981b 0x3d432489f5153e 0x30246038679108a) (w 0x4bc1e583c91576 0x30341d88259066e 0x12ec47c4c07875a 0x301c604c89f11f3))) (q (q (w 0x1fc25d8142980f 0x1eec0a883c301e2 0x303e08c8195033a 0x303c60383771811) (w 0x301e42d886f1106 0x303e25f8beb092d 0x301a608c0831059 0x5441e14c0f981e)) (q (w 0x184429186ca9827 0x8400b83c2982b 0x303a60cc47b182f 0x20b2603cc0709fa) (w 0x2143dd4c0f83ce 0x220c1ff8477105a 0x5040a2806b0986 0x34c1e283c7035a))))) (q (q (q (q (w 0x12ec608814a81a7 0x2fac06983c3035a 0x199c25940d3980e 0x301e1b186ae97d7) (w 0x3062608c1ad0289 0x300c4164c198902 0x303e60783c29837 0x35e60780d711d1)) (q (w 0x7e4474ca671115 0xafc11c822f0b8e 0x16fc200882d00d6 0x307644383c5078e) (w 0x35c60e835b1835 0x14cc36540d79566 0x19dc3244c1b8c22 0x77a60ec3cb0792))) (q (q (w 0x3fc1e14c1f8e56 0x19dc5fa4c21819e 0xf2434885090c92 0x2f2611c2c70796) (w 0x2e244874c258376 0x227c33b86df184f 0xf2c1e486490cf2 0x21141638c231136)) (q (w 0xbea06bc85b01ae 0x7c41ef849b02ce 0x2ac2611c1510786 0x308e6118ab1819e) (w 0x179441685cd0b1d 0x75c24d84e30d46 0x5441e182e707be 0x211416383411842)))) (q (q (q (w 0x1042610c86f1846 0x11b42a1829b1326 0x220c5e7819b0766 0x227c447840d096e) (w 0x18a431282308823 0xc2453b86cf03f2 0x104447b81050306 0x1a4c44f8b890cc6)) (q (w 0x20b40eb81d90bca 0x15d433b86790cfa 0xd042df864905ce 0xf141e48845058e) (w 0x21bc61088870796 0x216c06987db01ae 0x10045b98b848823 0x12645bd81650076))) (q (q (w 0x22441e385bf092e 0x5546108887078a 0x35c44d80d30fb6 0xb0455c462990b6) (w 0x10043dd89ab00d6 0x16fc5e7846d08ee 0x18a425b8883105a 0x308444383c5078e)) (q (w 0x304c42d80d71136 0x104644d84111562 0x18a627d84b70089 0x29de0a884110786) (w 0x3034558c2590695 0x2ae61d883ad1576 0x2aec16682c71561 0x19dc1d88649075a)))))) (q (q (q (q (q (w 0x1ffc1e4850917f6 0xddc34883cb111e 0x2e1655982f49563 0x220c0cd8ab11801) (w 0x35c437841114ee 0x34e42d80d30fb6 0xeaa06bc6831761 0x1d409f441186ee)) (q (w 0x12c423084b294ef 0x197425c84b09763 0x303604281409803 0xddc1d64c138356) (w 0x125c21f84989843 0x2fb65f683309847 0x3002069c0d3112e 0xd041d64c298a5a))) (q (q (w 0x30b615a8a1c9857 0x222c617c5ff0b35 0x30664488c189863 0x227a619c4fd0ab1) (w 0x303c17b4c359246 0x12b403284b0981f 0x30e632e84b9186f 0x30ee28689231711)) (q (w 0x8ca61ec05d0965 0x12d261fc06b0582 0x1bac3374c418252 0x1622621c65d097a) (w 0x18c2594c458bde 0x31260d48558988f 0x312e2f785f507c1 0x2efe0ca81b3177d)))) (q (q (q (w 0x17fc3dd82c10c79 0xff42cd846d08ee 0x31361e583c5078e 0x4a404e89ab0321) (w 0x1eec1b783771712 0x31463a182a0989f 0x2bfc12c82cd15e9 0x313c1d883ad060e)) (q (w 0x223c3ff813d00ea 0x1f6c0cd885b01a6 0x1eec03d8b42989f 0x21144ad846d08ee) (w 0x227c33c8649058e 0x20b458e82bf0dbe 0x2d0e43783cb0792 0x225c42d80d3189e))) (q (q (w 0xfb425a4c4f97da 0x315655886f098a7 0x66c1d385350d62 0x34c5f688971686) (w 0x1cda62bc7db10b6 0xeb43ce867d0686 0xc0c0fe86090c92 0x226c2cf859b0602)) (q (w 0xfbc44586d30b7a 0x315c44f8663096a 0x1ffc1e4840d078e 0x66c08283cb111e) (w 0x2fb444b8c4f1686 0x313e3ed885b01a6 0x313c5c4853118a9 0x1f6c5a183a70336))))) (q (q (q (q (w 0x216c5f6889701a6 0x3d44a34c4f8a6a 0xe9c3788c558976 0x3ec6084c578a6a) (w 0x23fc1db4c598976 0x2fbc62c884498b7 0x21bc58d889b0cf2 0x23e444f811d18ae)) (q (w 0x216c5f680d3189e 0x313e62a889a9637 0x31644228bef0cf2 0x315e47c889f023a) (w 0x7262ccbf90d5d 0x24141f68c2309b6 0x143442284af01f6 0x224433c892317de))) (q (q (w 0x302462784bb023a 0x216c0698c5710de 0x302603e882c89b7 0xa2c3dd847712b5) (w 0x1b2a145c8911006 0x19e4613495b8c22 0x59405f4c2797ea 0x14fc2a1846d032a)) (q (w 0xafc03d8c2709c6 0x19dc41687850f76 0x1f6c145884517de 0x226c2848bf4984f) (w 0x14345f78677121e 0x2fd623b87ba921f 0x309c487828b1089 0xdbc33186c88517)))) (q (q (q (w 0x19dc33c83ad113e 0x243e61d8bef0682 0x2fcc2b482c50cad 0x20b42de8c4d0b9a) (w 0x224425a83ef1116 0xeb419b896c8ad3 0x193c331889f06ee 0x21bc0cd890f108a)) (q (w 0x136c3ed80d30516 0x216c5f688971636 0x1a3c5bf896c97e7 0x2fcc2b486530666) (w 0x4a448788451876 0x2244401889b02aa 0x34c145886f0336 0x225c58d84db0fb6))) (q (q (w 0x2ac2199c85b17da 0x1a0c44f87db0336 0x15a644b828b10de 0x14bc24d84410039) (w 0x2e2c35586a702c2 0x66c26f850d1122 0xcdc1b5890a82c3 0x58428486ab0d4e)) (q (w 0xa2c437819b0ad2 0x2c6c26d87db01a6 0xccc42d8bed112e 0x454604814282c3) (w 0x29c0c8428b81ea 0x58425b88828667 0x223c3ff8ab889b7 0x1b9444144df86ee))))))))) (q (q (q (q (q (q (q (q (w 0x242e3258c368ad3 0x140c2ac815f0d55 0x220c26d890b0ad2 0x220c29080d302c2) (w 0x2efc2ab415f82c2 0x167c27c846d0602 0x16f400e8649179e 0x199c1f686791116)) (q (w 0x298461b84af113e 0xf2444883c7096e 0x136e09485210796 0x15a61f7821114a9) (w 0xa2a487c5bd1116 0x130c26d87db035e 0x226c0aa84db0fb6 0x34c5f6889702be))) (q (q (w 0x34e0b0888310b6 0x300a0afc1150281 0xafc31f416186b6 0x21bc61a889a89b7) (w 0x143437786e50dba 0x30624b6c5570abe 0x2ef44b64ab1803a 0x2ae448287da9573)) (q (w 0x2ae625b885b0352 0x1c1258dc5cd1059 0x1552382c11301ce 0x13f455c4b7f8a3e) (w 0x2e2e34382b89573 0x2ac25dec01d182d 0x2ef2558c47b1122 0xf1c2004bbd9122)))) (q (q (q (w 0x2fce0358bbf878a 0x3026240850112d9 0x2fbc33b851709c1 0x13f44b68ab101a6) (w 0x2ae442281a91812 0x2f5a4b6c85b096e 0xc1a558c3cb0792 0x2f5e1638ab986ee)) (q (w 0x1382604c0e90785 0x172433a4c1789e2 0x30661a082e68b93 0x2fa604c0f91811) (w 0x30d62428c278122 0x8e262bc5d10661 0x142462c4c5d83ae 0x2c741b18bed112e))) (q (q (w 0x2daa62cc86f1136 0x224440182431712 0x200c1a7889f0cc6 0x2d6a62fc86f1122) (w 0x198c43788031712 0x2f1262fcc5f113e 0x2114437835b034e 0x316462f867917de)) (q (w 0x2d0c42d4bc590b6 0x2fb444b896d1106 0x2acc54d8c0e9687 0x192442282c51686) (w 0x1b7c44f867917de 0xf244378c59178a 0x2d0e42d80d30796 0x226c34e825b15e9))))) (q (q (q (q (w 0x227c5c4807515f6 0xdd417f8377027a 0xcdc1d683b306de 0xb1432282cd170a) (w 0x2d0c0cd888f0ffe 0x2bee42d896d1106 0x187c31283df0b1d 0xdbc36486cf03ea)) (q (w 0x19e444f83ad0cc6 0x1a4461d86490cee 0x66c1d383cb0792 0x220c5a1882d03ce) (w 0x2e265f6885b12da 0x35e33186d301ad 0xcdc5c483691135 0x2bd25c2cafb170a))) (q (q (w 0x2362447c88f0ffe 0x66c42d83771656 0x194c4b688831686 0x227c369836695eb) (w 0x138c2a1850d15ea 0x22444018bf917a2 0x25b44418b430336 0x193c5f6889710b6)) (q (w 0x22c0b643678ca6 0x1a5c4e487bb1356 0x226c5c48649066e 0xf2457d8b8506ce) (w 0x2acc0cd80d30796 0xd9e4b688831686 0x2acc1b38a9d0785 0x16fc2bc436781a6)))) (q (q (q (w 0xf2c1e281e9110e 0x20b40eb8bed112e 0x18ec2e38c309357 0x17b434881f50c7e) (w 0x774160872d0f36 0x179423687bb04c2 0x15d45e78b910af2 0x141e388870b7e)) (q (w 0x220c20483cb078a 0xe9c5f6889712da 0x222a396c2df1686 0x8cc0fc82110b3e) (w 0x2e4403587bb0582 0x1cb458d890f177e 0x225c1e583c5078e 0xd9c4b6888317da))) (q (q (w 0x2f421b3c82d1356 0x19dc42d85ef0a12 0x223c0fc829e8e5b 0xa6c0eb82570462) (w 0xecc173836f06ea 0x19e433e8c3b075a 0x2c6c396889b0682 0x220c5f786770336)) (q (w 0x21141638b4312da 0x8c2396c85b06ce 0x1b3c14f862503f2 0x764331888f0d92) (w 0xdbc1ba829b03ae 0xeb41d982e7113e 0xd0433c867d1876 0xa7e33b885b058e)))))) (q (q (q (q (q (w 0xa7c44d850917f5 0x19dc0cd872d110e 0x2d0c4b6888317de 0x2fb444b8367108a) (w 0x1f6a14fc82d10b6 0x19e444f829f11f2 0x226c42d836797de 0xa2c1e146258a12)) (q (w 0x34c38284bb07be 0xa2e14f87db13ea 0xa7c3ed81190285 0x1c1401d83e08e0b) (w 0x3ec4fa8c230516 0x1f6a145c29f0fb6 0x151c5fa829f0356 0x25b4441828b032a))) (q (q (w 0x1f6c31288450976 0xf0a0d5c4e3053e 0x12b2145c07d0106 0x3cc0b8462587e2) (w 0x8642d64705836e 0x1cb625d89048433 0x241614f87db0356 0x216c48283671089)) (q (w 0x16e42ba43679136 0x2fda487c3cb078a 0x2fb444b83cb078a 0x35c1ab49ab8bca) (w 0x224440186d30d5e 0x1ab206bc3670356 0xb1c1b381ab183a 0x223a54ec9ab10b6)))) (q (q (q (w 0xb9c0ce888f84ae 0xd5c13b83ad0756 0x22444018bef0d02 0xb1c1b3896d1106) (w 0x26ac06b889f06ee 0x2a7654e833710b6 0x2a744378b1d180d 0x26ac1b386910356)) (q (w 0x242426f889e9357 0xda40798171032a 0x6ac14f87db01a6 0x26ac42283670d22) (w 0x1c1443744df90b6 0x1f6c069836909be 0x21141b381ab053e 0x223a069c8871356))) (q (q (w 0x26840ce83ab04f2 0x2c741738bd106ee 0x1ab43538681066e 0x35c5f78c1d113e) (w 0x220c4828845058e 0x1a440d5885b12da 0x34e1b380d30bde 0xc5c18882d704c9)) (q (w 0x20b41078235046e 0x34c44885bd1116 0x6ae07a849881af 0x83c14582d9062d) (w 0x34c2de888b105a 0xa2e07d82f684cb 0xeaa14fc6691115 0x99406b436786de))))) (q (q (q (q (w 0x996335831a81af 0x80c03b87070e65 0xbf40048005015e 0x1b4c353400581a6) (w 0x182203bc6830bde 0x19944f740af8506 0x1b46368867289bf 0x1c160fc820f11d1)) (q (w 0xc5a383c4fb0929 0x174540485b841e 0x2fcc0a4488f8cd6 0x197c2e88a0a91d3) (w 0x141b38310920b 0x167c5e781f90506 0x171c4458bbf0b36 0x34c1e583c70b6e))) (q (q (w 0xf1c3824005825e 0xa6c1d5436781a6 0xd9c188823106de 0xf2c1e2857903ae) (w 0x225c00285bf01a6 0x21bc069882d120a 0x52403e8c08800b 0xd9e26181c1028a)) (q (w 0x1c16069893d1811 0x2140ca8a1f0f75 0x14343828147028a 0x220c33584bb0962) (w 0x12c21b3c0d306ce 0xd9c41647058cd6 0x2522002c00506cf 0x34c1a0884501ea)))) (q (q (q (w 0xd9c4374905866e 0x282a002c005120a 0x221a1b3c65f0b96 0xba232fc0051636) (w 0xdbc4228315058a 0x51c1d680db01f6 0x6540698bbf00d6 0x225c06b84bb11d2)) (q (w 0x221c48280d306ce 0x34c335865f000a 0x1eec23b8bce8cbf 0x23a40e081bf1106) (w 0x35a32fc65f10de 0x34c2db85bd053e 0x35c25d865e81af 0x221c0698367112e))) (q (q (w 0x34c08f8c4f000a 0x35e28f86c4800b 0x167a14fc26d03e5 0x83c44583678b7a) (w 0x34c1e583c703f2 0x23a62de859a8cbf 0x1622482c7730e65 0x1a34502493d8be6)) (q (w 0xf6c59c8253177a 0x200c2c4858703ca 0x2ef24b6c0d31122 0x17cc2f88253133a) (w 0xfac1f7860f12da 0x200c2b38a550b5a 0x83c2e3866b1122 0xb045e9480381a6))))))) (q (q (q (q (q (q (w 0x1ac03a87bb0af2 0x200c44385bf177e 0xf2c1e285c7041e 0x143ed882d01a6) (w 0x17b434886f092db 0x15e42f282610c76 0x10241e583c5121e 0x2fe437844098cda)) (q (w 0x221c58d8c4d0c72 0x1e9430486b10812 0x80c39787350ef2 0xb042ff828308da) (w 0x1eec2cd859f179e 0x222c2de8bbf00ea 0x12dc441882d12da 0xf2c004840d078e))) (q (q (w 0xe9c33680d305fa 0x262a204c0050fb6 0x124c2c5440d83d2 0x2f742de8bbe8ef3) (w 0x197c40185cd1116 0x21bc00287db105a 0xf142bc48038812 0x2fcc117490f8796)) (q (w 0x197c48781d7057e 0x200c443882d0b7e 0x2a52204c40910de 0x269c4e9865f8736) (w 0x200e15d82af04a6 0x249a443c6670961 0xbca487c3ef013a 0x24aa493c1e905a6)))) (q (q (q (w 0xaa411b492b854a 0x19842d5496d8416 0x267633385ac9317 0x26ae21b84c90829) (w 0x27be1bd837d0e39 0x166c2cf82830405 0x282e2b38846940b 0x2da2540c10105ed)) (q (w 0x1eaa54ac25306ae 0x1f9c00b801d0042 0x24961cc8924953b 0x1a9c138832b04a5) (w 0x45c1884ab38d56 0x201640282e895eb 0x2512350c6630d41 0x3a424c4945822a))) (q (q (w 0x2c6e1a2869e95f7 0x2ac1f584690969 0x2c761f9853e88d3 0x2040f182b30465) (w 0x282e2e18a0a9657 0x1a8a5a1cc1f0e75 0x2da61a282e704c2 0x208a5c2c2d50f11)) (q (w 0x72c60c4b8992ea 0x3943c44bbd838e 0x1fca5e2c1451482 0x22143c44bbd977a) (w 0xc225e7c07d0106 0x1e225e8c1cb0392 0x3f43c44bd3824e 0x2fb62e887ee97bb))))) (q (q (q (q (w 0x29325f9c1c513a5 0x7340e3857907a6 0x2fd62e687ee949b 0xbd244ac1031129) (w 0x4940778a5f065a 0x24da196c66b05a2 0xcb43c48937825a 0x2ea43358657112a)) (q (w 0x7145fa87ef0b8e 0x4ac18b432d85a2 0x2fde2f28ac497eb 0x3de07380f70f11) (w 0xc5c10680eb17b9 0xdc11a4bf985a2 0xc345fdcbd303ce 0x2f72604c0cd065a))) (q (q (w 0x334604831300c6 0x2fea5eec2d117f2 0x2f7419680cd061e 0x2fce40a8bf2861f) (w 0x8c25fcc2d105e6 0x2fe41038311051a 0xc42196c30f065a 0x1e225fcc207073a)) (q (w 0xc4419a820d019e 0x7845fc8253072e 0xc3c196804305e2 0x20540e28bdd0c96) (w 0x4845e940cf85a2 0x2fcc103839d0622 0xb4417a82f703ce 0x25d2067c7ef019e)))) (q (q (q (w 0x1e22187c1cb0392 0xcb600b801d0042 0xcd6305866113c5 0x278e1b78aa71045) (w 0xee452582bf049d 0x93e40a81c506ba 0x33c3fb89e316e9 0x2a9e1b78b7493c7)) (q (w 0x7141278b8b0771 0x1fdc553835d102a 0xc3c3fd424f819e 0x33c3fb89e3049e) (w 0x243e03d890e849f 0xff2127c6d3049d 0x1d9c3b749e3886a 0xedc54b892a9717))) (q (q (w 0xd7440a81c5034e 0x1fec5ba836f0fde 0x1fdc1278823061e 0x1b64338424f819e) (w 0x2e2432e87ef0ba2 0x7240e580cf0fee 0x2fb43768670952f 0x19c654b87fb0cba)) (q (w 0x2054294852f0659 0x17fc5ca85a2952f 0x198c0e681c90d96 0x2c9a2d1c6dd0a62) (w 0x14c42d1880f0dba 0x16242f989a68b47 0x170432881e90416 0x7d42e085ad0fde)))))) (q (q (q (q (q (w 0x182c36786cb0ca2 0x93c40f83a7038a 0x168c40385310cc6 0xc240828b7506de) (w 0xc3c41181cb0392 0x1f3c06787f70ce2 0x12d41f183668b47 0x4142988663039a)) (q (w 0x208c0e581c90612 0x1fdc338881b061e 0x168c4074367819e 0x23e4411436786ce) (w 0xd9c06787f7061e 0xd9e08c8886861f 0x52c08980830f11 0x168e25f81c1028a))) (q (q (w 0x27441da820b045d 0x20c0f3814b05f6 0x71408984a70f12 0x3dc18787fb102a) (w 0x287c3d743b587de 0x5142868195037e 0x3dc2d188070962 0xed425d830f0ff6)) (q (w 0xed63f783ef0cce 0x12ec52681611015 0x1fbc18787fb01f6 0x84407b8bce82c3) (w 0xafc52a81e90472 0x5842db85bf1016 0x1fec338881b0fde 0x2e1207bc3b5061e)))) (q (q (q (w 0x82c4e882f3148e 0x71411882390422 0x58618787fb102a 0xed618789f30ff5) (w 0xa6402e809f010d 0x82c307896d0b66 0x5840f383b513a2 0xdbc3f782bf0b8e)) (q (w 0x1fec40a81c516ea 0x1fdc07b8667061e 0x41425a40f7819e 0x168e0d68c5a82c3) (w 0xed21a6c34d124d 0x2a9c18787fb06b6 0xd3449580cf0fee 0x20540e2830f0ff6))) (q (q (w 0x198c5cd434d8fde 0x2e2a493c815038a 0x19e44b986490996 0xcdc1ac89271046) (w 0x1fbc22a82bf076a 0x2dd42ce859f06de 0x72c0e48b110bce 0x1ffc0e681c70016)) (q (w 0x1fec127881f1026 0x203c40585b9061e 0x1fdc338881b01ee 0x8da067c34d019e) (w 0x2ef207bc2bf0b8e 0x13d4196424f819e 0x1262187c8150a0e 0x202c2bc834d87a6))))) (q (q (q (q (w 0x224a1dac1cd038e 0x2c22338ca7d14ae 0x1b7c3384927866e 0x1fbc40587fb14b6) (w 0x16f42df824f101e 0xbaa338c815038a 0x33c3f981c70396 0xcdc28486aa92db)) (q (w 0x2936292855893a3 0x13aa52bc45b0abd 0x66c1d944eb885e 0x2a9e62b87ee94fb) (w 0x2c9e40f824f0ff5 0xcb2508c1191421 0xf8c509432d902a 0x185421c832c9427))) (q (q (w 0x7cc15486370c7e 0xd5c2c48587008e 0x24cc328868506d6 0x20540e285ef1412) (w 0xcdc17341c5819e 0x33c3f981c70396 0x71628481c483e7 0x36c24d83d30af5)) (q (w 0x17940e681c712da 0x71440581f30d5e 0x17dc35741c58a12 0x15ee25b8a6a83e7) (w 0x1424357893317ed 0x71c0e582e7066e 0x33c3f981c50b6e 0xd8c4a641c5903e)))) (q (q (q (w 0x71612781c4902b 0x69c0e282850ff5 0xcdc0e287fb0fde 0x33c3f981c705ce) (w 0x1b4c40f41c58396 0x2a9c40d81c50ce2 0xcb41f58a0a849f 0x25d434283db0fee)) (q (w 0x17bc3fd86ad0936 0x72c0e486e70a12 0xe43c44285838a 0xc5c11b823105b2) (w 0x282c10783ef094e 0x1a3c32b46718cce 0xb7650a82dd02aa 0x5b40b88447152d))) (q (q (w 0x4140d382dd031a 0x2dd418482dd86de 0x1bc415f86710fee 0x159c1278823050a) (w 0x16fc407880b0cce 0xcdc0e485b70b7a 0xbac25b80db05ce 0x2a9c40d81c50fde)) (q (w 0x33c3f981c70396 0x2f4416e8b74849f 0x33c33885670fee 0x12dc0e28aa70de2) (w 0x1db45c142dd8cce 0x204c3ff800b0a1e 0x14fc2ff89ba8ce3 0x179434c86710d6e)))))))) (q (q (q (q (q (q (q (w 0xb744058ac5178e 0x36c17383370b8e 0x93c40381c705d6 0x192425b86f1057e) (w 0x7340e5881f0cf2 0x71406787f30fde 0x2c7216ecaa71046 0x2c442bc86710d32)) (q (w 0x1a3e0e681c7178e 0x19c409b84350809 0x18e4236853f0a8e 0x24ce33c869b0bca) (w 0x24cc27384e51715 0x17fc347880b0b9a 0x203c2cf859d08aa 0x19e415f864905ba))) (q (q (w 0x2c0e4881f0de2 0xb9c40987ff039a 0x201c0e381cb05d6 0x1fcc0e287ef096e) (w 0x2a9c411824f019e 0xcb423f86388017 0x23642ce86850bfe 0x17bc1ed82c1101e)) (q (w 0x202c3d785cd050a 0x126c1e985791722 0x724411800b0a12 0x36c1738337039a) (w 0x201c0e381cb05d6 0x33c3f987ef096e 0x1b4c593400b849e 0x714005824f8dbe)))) (q (q (q (w 0x2c25d87ce8017 0x5244478bc48017 0xa1608f800b035a 0x206c2b585bf0769) (w 0xc3a16ec00b154e 0x202c505849707d6 0x11216ec00b05ba 0x2d9c499878909c6)) (q (w 0x16741f185ff1452 0xb7440785bd0b3e 0x201c4b680db0c92 0x7340e581c90dde) (w 0x1f3c335800b038a 0x19e4553881b050a 0x25b406d8947103e 0x1b9c0e242858016))) (q (q (w 0xb9c347859e85bb 0x1734407880b0c92 0x71c0e581c90b8e 0x16dc06787f3039a) (w 0xb7616e881f0cf2 0x71416e86ef100d 0xb7415f828485bb 0xb7637781c4850b)) (q (w 0xa143fb81c71259 0x19c2067c0cf0fe6 0x138c2a1854708e2 0x207c33c8649092e) (w 0x30443e781310dce 0x72c0e48309020a 0x1fdc00581c5039a 0x36c16e8807050a))))) (q (q (q (q (w 0xc3c24b40cf819e 0x19ac25884b308c2 0x72c0e489750fee 0x1fda005c7fb0016) (w 0x36c00589750256 0x33c3fd81cb0392 0x93c0e2400b92da 0x2e3f7800b1046)) (q (w 0x1dda002c0050fb5 0xf2c3ba40cf8796 0x71e1e58564838b 0x1b420e4c6d30669) (w 0x1b9c40a41cb8cb2 0x93e36e8980839b 0x28ba142c5b914cd 0x16e459442dd8b72))) (q (q (w 0xcb61618b04861f 0x2d9a113c661044d 0x19ac49b43358cd6 0x1596094890e876b) (w 0x2c42338c5d51355 0x64572468f8b72 0x11a633384688033 0x261a2d2c6690b49)) (q (w 0x19ac5b146d184ae 0x1dde33188e68eeb 0x16ca311c6d70c45 0x2dda2d7c5af0c9a) (w 0x4ac42c45b38042 0x1e260ed82ea8daf 0x1aba3d7c6d512fd 0x11b420147cf8882)))) (q (q (q (w 0x7f418f8be28fb7 0x1fbe0058309060e 0x1fce18f83210609 0x9f413d89950b39) (w 0x11c2c183e08fef 0x47408987a08b07 0x1ffe27185468ff7 0x642403c103173d)) (q (w 0x39c0a2480b8346 0x79c5cc480f8226 0x1afc32b481381f6 0x186436746bf8d82) (w 0x205607d8b988d83 0x12641e681ad1665 0x204c07d82f505aa 0xd6c40a81cf0976))) (q (q (w 0x204e0188404835b 0x7400b80210045 0x295c2ac48158f8e 0x207e28186ac9037) (w 0x208e24085010ab5 0x223e26584d10a7d 0x1dba383c4b70e0d 0xd0c34f48e789a2)) (q (w 0x24ce0cb8714921f 0xc1c18280530215 0x3bc4428012926f 0x18c03384ae910b) (w 0x16402e84ae92db 0x148409188869303 0x26562df83fc930f 0x26ae2a2842f0a85)))))) (q (q (q (q (q (w 0x19be32e86e30cdd 0x22324ddc00b1469 0x2c379488d8016 0x3e005800e8de7) (w 0x1c0a37bc00b0ded 0x2c37c47038016 0x1bfe00586fe8df3 0x1d0239fc00b0e7d)) (q (w 0x2c39d47418016 0x1bf600586fc8e77 0x90239bc00b0e6d 0x2c55142418016) (w 0x2476005891c9417 0xd2a38ec00b0e39 0x2c556434b8016 0x28a60058b36942b))) (q (q (w 0x2a3a1c0c00b0701 0x2c5f14a358016 0x27be00589ee94af 0x2d0a402c00b1009) (w 0x11bc38e400b8016 0x29ae076878c94cf 0x1fa253dc65d14f5 0x812547c4b90976)) (q (w 0x1e02399c6ff0e66 0x1cfa275c4eb0ece 0x1c9c0ef47678dfe 0x2a5e23b87ca8f03) (w 0x2a8e39d87310405 0x8400b801d0f79 0x1c0c20a4aa79152 0x142c27b8a9c955b)))) (q (q (q (w 0x7f41be8996958b 0x5d40bd817695cb 0x1f3e21f87ce82f7 0x19f433d85e70e39) (w 0x5da582c69f0d46 0x26fa588c27304e2 0x26040a149bf83a2 0x47c3824b1d823a)) (q (w 0x1ce43be84e88e0b 0x23b2267c4cf0efb 0x23b617382e9005e 0x16c2593c1d905cd) (w 0x2cde333821107de 0x1b3a5a1c27d0c0d 0x19a442d4b638732 0x2d9e10785b490b7))) (q (q (w 0x1aa25bac2bf1071 0x29fa5bbc5dd0bc6 0x17042d64a7f8cd2 0x16b403385aa970b) (w 0x2e6e07981409713 0x20e25cfc0f30fcd 0xfbc6204bbd841e 0x2f3e4798866978b)) (q (w 0x446088811b0eb5 0x46e32e8c390c49 0x195a5e8c33d10b9 0x2f4e2f085e30cd6) (w 0x70c2af4bdd85a2 0x2fb633086c697c7 0x17843348bbd0b59 0x199c2d54bbd8bbe))))) (q (q (q (q (w 0x2d7a5f9c5e10bbe 0x1d440a4b5f8e82 0x10740ca81c3027a 0x2332213c4270846) (w 0x31c3244bf791b2 0x1d6c088893e97f3 0x194030880a8223 0x194030832e9017)) (q (w 0x8661f78218927f 0x20e25fdc4fd0ab5 0x25744334c098b8e 0xa6c33385ad041e) (w 0x21ec2f085df1072 0x24bc3674c0f96ea 0x178c60788d10cc2 0x2dd443d85df0536))) (q (q (w 0x303e16087c6925f 0x21ec4978c1d833a 0x20e42e3883916ea 0x178c353492f9152) (w 0x247c2c44c1f8bba 0x1774128824d116a 0x177c53f491f8bc2 0x3ac3ad4a7f8bc2)) (q (w 0xeac19b82fb01fa 0x178c33086cf06de 0x2dd443d829b0bbe 0x30c641c82210422) (w 0x25d419b82c505e5 0x88461888d10822 0x21ec41c829b03f2 0x17842ef899d16ea)))) (q (q (q (w 0xd0440f88cc85e7 0x178c1d583371863 0x2dd443d829b0bba 0x234433086ce9877) (w 0x177c2f1836f06ee 0xbcc61d8850989b 0x2dd443d8c4d125e 0x2142179c8390b8e)) (q (w 0x4ac4334c319862 0x19a44978a4505e6 0x14c4179c2f310ce 0x30ee4be88d0925f) (w 0x14345ba887b125e 0x17842d681f905e6 0x24be60486670bbe 0x1f9c40f819b1151))) (q (q (w 0xcdc1a08149119a 0x21441d883ab032a 0x169418882d106de 0x219c1078a7f045a) (w 0x178c255849f125e 0x2dd443d829b0bba 0x2d9a116c2f31072 0x16962f085df0cd2)) (q (w 0x24be2ef8c090b5d 0x7e4112898b1875 0x177c2d28867125e 0x20e45ba887b0bc2) (w 0x8b611682f30a1a 0x2dd443d8c1d1151 0x23341a0885085e7 0x65c3f3881f121a))))))) (q (q (q (q (q (q (w 0xcdc17982c10f8e 0x178c1bb84110762 0x2dd443d829b0bba 0x65c60745a58c9e) (w 0x16943358866921b 0xcdc1a08bf6925f 0x23425b3c5dd0bc6 0x24be4978bf78cc6)) (q (w 0x303e5ba8b6710f5 0x2f261bb8bc911a1 0x66c3f38af510ce 0x30ee1b785df0bc6) (w 0x177c2f1851f0d9d 0x12d404e83f0989b 0x1f9c0c881970f8e 0x219c57a812b0a42))) (q (q (w 0x22a462688d10822 0xecc1b781951876 0xa6c2118c0f0756 0x2dd443d822d125e) (w 0x140c37286ae95eb 0x30ee60e83b0981f 0x2f22627c1e70eb5 0x2f262ef85e306de)) (q (w 0x316612e82630aed 0x316e07981190281 0xb043e381970fce 0xa6c5e483b1032a) (w 0x317e4288b7510f6 0xb441da8c4f0469 0x219c1688317024a 0x2bd4428892f18be)))) (q (q (q (w 0x317e1688bf4989f 0x1f9c03d81970f8d 0xbec07580f30eb6 0xeac1d88337148e) (w 0x8a462f88671792 0x24bc57a8851189e 0x8a65ba887b0536 0x24be03e880f0eb5)) (q (w 0x291e5e4837717ed 0x177c2f1866301ad 0x2bd60cd83b081af 0x20e25e4c12b0621) (w 0x198c36342298452 0x2fde2ef85e30d8f 0xa6c5fb836f1875 0x2fde41c8b7510f6))) (q (q (w 0x30ee072810f1825 0x2fde114863317ed 0x7760ee872b0e75 0x22a406b86330451) (w 0x174441c422997ee 0xddc5e4886697ef 0x4ac25a4c4f86de 0x24fc0ca83b098bf)) (q (w 0xa6c211824d07e2 0x23441bb82fd045a 0x12d45ba887b0452 0x23441bb89b8927f) (w 0x30745ba887b0452 0x2dd443d85211152 0x8a42d288d09373 0x24fe41c89b9127e))))) (q (q (q (q (w 0x1f9c41c890d0761 0xddc14d893f0232 0x2dd443d822911a2 0x24fe2e68838921b) (w 0x26e62598a690285 0x178c1688c3105e5 0xcdc5ba887b0bba 0x313c1d883ab17ea)) (q (w 0x2dd443d829b1072 0x219c335822911a2 0x19c19a4229921a 0x311a10dc21d0436) (w 0xc3410f42f380ce 0x313425b8a6112da 0x8a4116824d0a3e 0x14c43ba430d8cc6))) (q (q (w 0x178c179821f07e2 0x8a4211824d0bbe 0x219a3bac663045a 0xec4523865705a2) (w 0x66c1d98b6710a2 0x22a43ba84bb0fce 0x17842f18663061a 0xc365ba887b0536)) (q (w 0x177411282210b11 0x12b2110c2290bc2 0x19ac10683f10a42 0x8a425b821b0846) (w 0xbca3bac24d045a 0x1dd4433821f0b4a 0x8a412684b70436 0x86e116830d11a2)))) (q (q (q (w 0x1bc427186b51321 0x67431a85470a8a 0xb043e3848908ee 0x89411088b5145e) (w 0x108c20e85df0bc6 0x8a40fc829b0bba 0x21ec10d88a90cda 0x8b445f85bd16ea)) (q (w 0x86e41c830d11a2 0xfc2110c7410f49 0x75c173422d80ce 0xc360cd8b9e85e7) (w 0x232411482250661 0x1a7210dc8390436 0x13944dd42258cf2 0x16965fb83308453))) (q (q (w 0xf0235ac21b1449 0xe345e4477586b6 0x25b607a8144921b 0x2dda4c8c06107e1) (w 0x6ec3ba4a2586c6 0x86c211841d0912 0x107406b848894c3 0xe5436340d78846)) (q (w 0x1b1e36f85df0bc6 0x109e10d84270ee9 0x41429084b7095d 0x177c60486368eeb) (w 0x28d2534c21b0bba 0x16645c1840300e6 0x265c48d88e5060e 0x2dd616388910ba6)))))) (q (q (q (q (q (w 0x2dde06f80dd14ad 0xef419b82e9164e 0x6c45ba836f06f6 0x19e45e38ae50c92) (w 0x21441638a25119a 0x173445a856314c2 0x122423688910ba6 0x22a436388d10b6e)) (q (w 0x18ec2118637117e 0x107410d85dd0bbe 0xefa512c87b1072 0x122443381bb071a) (w 0x17742ef863b0846 0x21ec512841d0436 0xf8c3ba8426944b 0x1f1c03a846d0806))) (q (q (w 0x18dc2db863b090e 0x109e2ee85df0436 0x192400788e70d6d 0xc2433c80dd0b32) (w 0x1c1c3ba88cd0276 0xf8c448856307ae 0x298616383d307ce 0x22d25cfca350e75)) (q (w 0x109c4288a61127e 0x1b1c4688403080a 0x22fc23686370b6e 0x18ec24387c700ea) (w 0x109e10d85dd0bbe 0x1ad4256836f1681 0xf4c38384b7119a 0x100c20283e30cd6)))) (q (q (q (w 0x1f1c03a842710ce 0x11b45348a25090e 0x177c31b863b0b6e 0x1b1c468821b0bba) (w 0x1d6a213c7e710f6 0x16a403381e71592 0x100c03582370472 0x17842f1891f0b7e)) (q (w 0x1694464846d0436 0x17742c345a987c6 0x97439d46b58bc2 0x4cc51a892d05d2) (w 0xb1c44885d300e6 0xf4c35a88b4927f 0x24fc20183ff0b7e 0x265c184837d06f6))) (q (q (w 0x2144163899d03f2 0x11b42f085df0b52 0x8641f185a51192 0x17841268bf30cce) (w 0x17742ef821b0c72 0x86636388d105fa 0x2e0c3b584e50a7d 0x2fe22d4c8910ba6)) (q (w 0x28d437c813b059e 0x8e24cec40507ae 0x267403583f51516 0x22441f383e50b52) (w 0x16e45e386790436 0x28962d288c90ac6 0x7e4530c06b046d 0x16e451282850806))))) (q (q (q (w 0x86c31c846d123e 0x1b1c46885dd0bbe 0x16944648219117e 0x29a61a28b26944b) (w 0x29a438e89bb160d 0x2f1c4478b7506f6 0x22442e985630c92 0x16f433c8ae5058e)) (q (w 0x24fa545c5a51192 0x1fba49fc13317a2 0xb9c3f7c0dd068a 0x7e411981d7125a) (w 0x1ac039893f0612 0x22d435a83d3080a 0xb1c57285bd1516 0x22442e98a2510a2))) (w 0x177c10d863908da 0x22fc36388d10bba 0x20e42d288c90432 0x433)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(5,32040223829836485148057604),(7,1805979735667294212),(9,125358822563987),(11,1053962173398220933),(12,1121522765549191315),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(26,7674638256168252850309),(34,14765719685),(47,55314924080981030422544519),(59,140204712960220),(87,1648386740299874343),(103,222108194734179),(105,1491011),(107,1153061708111683728),(123,1040437628137422984),(136,74357608731798882516779140),(141,1121522765952385230),(175,720660062952030343),(176,135254830006295),(189,1004423675800354956),(213,14497120409),(214,106115020169369),(226,218259904036963),(227,213861857525859),(228,140204712976574),(229,140204713124056),(230,16980222145),(238,32038674276312695781498884),(239,1315106069726666756),(249,1153060607593250989),(250,5213203264880092526808255773286425),(251,1026919682631049348),(257,1324087980348203014),(258,1324114368627269638),(265,855784546259615879),(266,9076843046387410460847),(268,71032952060873119315189785),(269,1925297),(270,1035923583082487942),(271,1035927981531652230),(272,1652879341253935148),(274,69827377856572),(275,1148544913740587177),(276,21104030009139818081447655068085469228),(278,126457663250599),(288,1806001728584532012),(295,1148541614803321039),(306,855784546461073558),(308,633901773306272447823716139170),(320,30239925592079),(322,544992186539229222),(325,99517749035161),(329,131404995559591),(335,810740302977540228),(347,8633945523490613641361),(348,1053948428160475298),(366,544996034964398118),(377,90713736257586),(390,8670784948096169680929),(391,544992186538844167),(392,104465886920854),(396,12148121733),(406,140200686092433),(407,628940642424331266672850813070),(408,2040040),(409,8191286718314249896071),(410,118760544854151),(421,37480611392548597437677612),(422,14496727109),(423,1053948428361777314),(424,9335106449725394895010),(426,9335106447525834768546),(427,1139539361270186146),(435,127008492945561),(448,38085074315869460290191404),(449,14757962747159199006766),(452,9408893426020367302818),(460,9408893424920318804130),(474,100617260703879),(481,80273342496835),(486,887298196832829572),(487,896305396087570564),(488,124804368744580),(492,1459221259950268420),(496,125358017388676),(500,1468229558850871302),(504,126457663250566),(516,14563614787),(518,1031424932129874068),(520,571992890830938160),(522,15053020595190753755202),(524,923326993851793540),(527,932334193106534532),(530,986377388634980484),(531,140753260183616),(532,119860593524899),(550,468430992672694351),(564,8523179470862012244102),(570,436899746557460497),(582,213861052080146),(615,32040076413527476763377691),(621,9445795942808658911401),(623,1148555359906676919),(629,307041169708493862060008505410),(686,1153045214162182304),(690,127004935594119),(692,127008962322567),(701,16980385940),(705,128106796458149),(721,70729281737441757120184473),(722,2040043),(724,980519540191959535191451091020),(727,1071984270166769830),(729,8634058124478226407589),(740,1121531562649387177),(757,1639370194458083372),(758,1639378441399271468),(766,1135037413527748780),(770,1648386740300070990),(771,1648378493358686254),(772,1648386740299874350),(782,1144045712428351662),(785,77078356160948071067795618),(786,9076834034239682494598),(787,131407076188294),(788,16980385925),(815,1148555356550946997),(823,139104932921560),(824,15053034108739421585474),(839,544994935452770340),(841,37782953708079925550268453),(848,140202431152326),(857,4685972948162437439538),(863,1157565308007628978),(864,77078245480481981489201327),(867,17114685633),(869,1153061708313116862),(870,108313439240333),(872,563007134804353069),(875,105563250229302),(877,140204444418241),(889,1751936540138848260),(890,869299193499615293),(891,1769950938648330244),(892,1787965337157812228),(893,999903583431557270),(894,1751958533056086060),(895,1823994134176776196),(896,3318039),(897,1842008532686258180),(898,122060287697049),(899,16980385988),(903,3252501),(905,3318037),(906,292766964148076561),(908,3252503),(910,262470492037476332793191841836),(911,3219739),(914,3318049),(916,3219749),(917,3252517),(918,14765432985),(920,3252519),(921,30830043577577798159613956),(922,3350823),(923,1769972931565568044),(924,14352044320389790793794),(925,1783483730447679532),(926,14499618272979467206722),(927,1819512527466643500),(928,1842030525603495980),(932,3350833),(936,3350845),(938,9408947493957323702462),(940,3350847),(941,129202415255684),(943,3318085),(945,3252551),(947,262463237744553761983627837444),(948,14942340130748496445506),(949,14610298737421724516418),(950,218259098591250),(951,219908366032914),(952,224306412544018),(953,3318097),(954,15101116439),(955,77078245444448235057119399),(956,8560320698775277699221),(957,3318111),(958,32040076413534073967444034),(959,1783493628401500236),(960,1747451633954234372),(962,53332622385169),(964,454892702778163205),(965,80273342496875),(966,92368775725188),(967,1026900988382969956),(968,864771401797632064),(970,1134987379439861884),(976,1143994578694602878),(979,819735405523927094),(980,1035908187637710950),(981,684627416702812184),(983,9408979023553500029150),(984,1315111018065862660),(990,1008886589873487968),(999,1153060606586691772),(1005,114905944997896),(1006,810728206269186100),(1015,1393940871746887660064433215174730312338022404),(1017,33539064520742),(1019,3837386668333064380454),(1021,1143998428126150782),(1023,121502545084448),(1024,8006774240481503223942),(1025,9408893419422357930129),(1026,2150098844208105591415719610859524),(1027,896315842521899142),(1029,999908531435151495),(1031,972877036053012627),(1033,468418343120994309),(1034,981897982155816976),(1036,1117012568181407864),(1037,9445746396616225054880),(1039,1139548160517742780),(1041,1153045214564819104),(1047,8560329705973257527462),(1059,8560329705973257527465),(1069,1040432131183288470),(1070,32989040254996),(1080,99516809379987),(1090,118759403888787),(1091,127008492945558),(1092,92369245610118),(1094,17282012711237326575327518455906025508),(1095,53332421533776),(1097,9445881513402145570985),(1098,99517749076101),(1100,1116972980930379896),(1102,1144039658134380649),(1104,1026920778719633462),(1132,139105000063164),(1133,139105000063037),(1134,1107989974220185750),(1135,103366241099909),(1136,69827377741886),(1137,779213455983067284),(1138,69825297276990),(1139,219908701577234),(1140,544996034964373574),(1141,140202229752006),(1142,247607957346947703477347958790),(1143,1071984270166614182),(1144,17593863946257),(1145,34088551882774),(1146,140754603188429),(1147,140202632478870),(1148,2089113),(1149,1067452076055625780),(1150,1013428673683046536),(1151,1053948428495978658),(1152,972883632652992648),(1153,495453140528439366),(1154,2760999),(1155,12950091770787864870978),(1156,140204712886460),(1157,138003609223303),(1158,12953510054),(1159,563017029805154349),(1160,140200014823574),(1161,17114259634),(1162,1139538264443338948),(1163,104465887019158),(1164,69827377872990),(1165,69827377872958),(1166,21103644601263457654040081686669410348),(1167,1058473467928977508),(1168,572024229194113079),(1169,572025878461554743),(1170,633902378470239620021729198242),(1171,140200685994045),(1172,17114562779),(1173,8633945523490613698722),(1174,30240126828564),(1175,581897107136870470169104818308),(1176,96113661366432238636785710),(1177,292766964148019217),(1178,1148549309102653602),(1179,10256668958399333072914),(1180,846776247359185044),(1181,1153061705292841113),(1182,1044961022799356068),(1184,468429891147554852),(1185,2097401),(1186,972861642084778119),(1187,16980312212),(1188,103366375415956),(1189,1153060607593390268),(1190,140754468577468),(1191,9445746397716005191887),(1192,11946606739),(1193,12282151059),(1194,8781695141206178586793),(1195,139100503318661),(1196,855784546259771542),(1197,1153061707239252158),(1198,571992890495336480),(1199,69825498669118),(1200,869278850789572744),(1201,77380587521269540660576461),(1202,1148518522240155798),(1203,7010550965915685666961),(1204,999919524538138766),(1205,1144045712428294318),(1206,118757994471574),(1207,1126021967399051411),(1208,10939973686),(1209,69827377725500),(1210,571992890495352870),(1211,572025878327337013),(1212,1108009767845454002),(1213,274854729019115366590001463342),(1214,572008834085085222),(1215,9445881522749001547998),(1216,122060287320199),(1217,563017030878896181),(1218,32989040255012),(1219,127008694272147),(1220,103912238432364),(1221,9408911461862038323398),(1222,2072795),(1223,137453853442267),(1224,126457663250575),(1225,9408902454111483855017),(1226,544991085618315332),(1227,34088551882790),(1228,130300517498972),(1229,74357571806784438798565524),(1230,540388671507006692236244387443382914449414),(1231,69827377856604),(1232,571992890495377446),(1233,436900847075991577),(1234,77380034150470326601253037),(1235,1148555905367113890),(1236,562985691106377760),(1237,53332622811168),(1238,1153050160420749474),(1239,83015275585544),(1240,114905475416096),(1241,140750441922748),(1242,1139548160517742812),(1243,563017029805252677),(1244,609136020532956205764878450836),(1245,314470321470415540720478142508),(1246,103366375415972),(1247,8634116660276118233255),(1248,131404458352762),(1249,990895284665188492),(1250,572024229395554366),(1251,125906363785389),(1252,53332488224785),(1253,67623992074260),(1254,1148553160077828243),(1255,4612172464368527114300),(1256,140754468945981),(1257,1053946228801650850),(1258,1139547059999326328),(1259,8707709976289488437393),(1260,1126004373065261234),(1261,92368640614409),(1262,1107986125795016767),(1263,869299194305052817),(1264,436900845532217353),(1265,490949539357368390),(1266,30240126844950),(1267,14496727133),(1268,108307264618504),(1269,1044961022799282309),(1270,990898033511268492),(1271,2576128490155799620174094440783916),(1272,238708374114467845),(1273,106115624304816),(1274,13154820249),(1275,990895282853150867),(1276,7674638263316085088398),(1277,563000534983155732),(1278,7674624745369370738828),(1279,139648782286864),(1280,999903581619470359),(1281,14765555733),(1282,88859885128367218314625030),(1283,1148553160883421371),(1284,1153060609606852828),(1285,2435213424755130548228),(1286,990912327162527892),(1287,855771900198150286),(1288,14496768148),(1289,109410601730128),(1290,2435204416456364179460),(1291,38085074455495893286748226),(1292,1144002826306830352),(1293,1044961022799618212),(1294,1153052362061488304),(1295,53332622442513),(1296,7674638264415596716168),(1297,1108009217888477382),(1299,1108009218089877702),(1300,2435204417556077133828),(1301,1116993323036344440),(1302,9372062950879570657340),(1303,495453140528439334),(1304,9445786914167584997521),(1305,1040432131183132807),(1306,14647012062339038109700),(1307,752161617890566242),(1308,9445786914167584997536),(1309,1153045214162190496),(1310,9445746394416664912032),(1311,9445746397715938082976),(1312,972865490711134341),(1313,1026919679208005684),(1314,135255031529622),(1315,129196978855991),(1316,1135032458745421929),(1317,1153060609606852796),(1318,9445881507354093748384),(1319,124807187701924),(1320,124806717800596),(1321,9408911461862038323366),(1322,127008962560166),(1323,144296838723706290810476723457673614475268),(1324,8191210148874247389329),(1325,9408893446911222489250),(1326,125906229543045),(1327,1107986125795221654),(1328,1044931881915957257),(1329,999899734335553686),(1330,77077654900917355112841366),(1331,2150175605558518084890695901233196),(1332,563005482315694125),(1333,92368977051780),(1334,9445881518900173586611),(1335,9076870068535266418886),(1336,118757189034117),(1337,106115154362518),(1338,77380661402821425928437922),(1339,17593863929873),(1340,633902378211967181993612247202),(1341,16980582616),(1342,436884902009765913),(1343,1058473471284535465),(1344,12148162724),(1345,140754468831420),(1346,14765162565),(1347,68916889132202542184530068),(1348,4612172464368527310884),(1349,39048648551717710916572515160019083289),(1350,108308875231240),(1351,14563606552),(1352,869298093987987519),(1353,6493974569610265067601),(1354,76473266007791356970631330),(1355,1134986279256858705),(1356,4685972947612547407904),(1357,97866870849683),(1358,981897982155882520),(1359,1482899),(1360,9150454357554480742416),(1361,32038674285319895036256262),(1362,34088551653395),(1363,1008926177124515936),(1364,9408956492908831801464),(1365,8191210140627239051399),(1366,262470492037476332790507159556),(1367,105563921317904),(1368,69827377520690),(1369,633901773896631326170330546338),(1370,136354408792184),(1371,981897982156210240),(1372,571992890495352854),(1373,69822679752751),(1374,1144034165945630846),(1375,1148524020469465248),(1376,6494033124651959435400),(1377,6494033124651959386247),(1378,1139532215585275928),(1379,126458804101254),(1381,9371770231199187894398),(1382,16912310332),(1383,14314961665113761153068),(1384,14765719573),(1385,1026941673937477792),(1386,8389484636),(1387,1108011966667079814),(1388,549493036112371767),(1389,118761148956822),(1390,68725651243067),(1391,1148555359906676926),(1392,136349576364152),(1393,69827176046639),(1394,572013781216305199),(1395,81915763957768),(1396,1153061705292939440),(1397,37480722203628425615786028),(1398,37480722203630075017445425),(1399,633902074024950215651345022992),(1400,109408386940936),(1401,37480722217145821701881905),(1402,436884902143983641),(1403,1148557009711120606),(1404,58830852235300),(1405,118760410390675),(1406,1135007721545826428),(1407,30239858483222),(1408,563000535318634528),(1409,68725651284027),(1410,2535563674273558801107693089439788),(1412,140200686092464),(1413,126455112474729),(1414,468430992672219143),(1415,468430992873758767),(1416,1067474069577007252),(1417,468430992672809039),(1418,9445881511203122577584),(1419,486445941273698372),(1420,37480611536681379444654146),(1421,563017029805056045),(1422,8191327234217752035463),(1423,8523702366),(1424,69825297129531),(1425,141295700901952),(1426,3837377684776262672452),(1427,454896551270432813),(1428,468430992873545735),(1429,8560068465856640852101),(1430,572024229395554336),(1431,1148555359436914878),(1432,572025876515348512),(1433,972865490711117959),(1434,7674638263316085088392),(1435,1044962122310951047),(1436,108312969494662),(1437,468427692124020744),(1438,9297974246605583335548),(1439,1044961022799421613),(1441,1648378493358686257),(1442,14765555893),(1443,1107989974220161190),(1444,118757322907719),(1445,1148555360443547841),(1446,1062977070912282788),(1447,1144020420103487504),(1448,990891431005323365),(1449,69826370846779),(1450,99517077823622),(1451,932341890627543180),(1452,15503843473),(1453,9408947485158948700322),(1454,269902968788186869195566759980),(1455,33551602663459632861003820),(1456,15101296788),(1457,5172633493308538258687149508755618),(1458,571992890025566240),(1459,129196978839605),(1460,563000534513369133),(1461,77078097852481246535712930),(1462,468429891281420293),(1463,12953510069),(1464,125358822293636),(1465,113809185407112),(1467,144296838723706290810587421937615168020501),(1468,8634103167071704154309),(1469,8634103167072375259284),(1470,77380661402821424921804962),(1471,9445881507354093748432),(1472,122408425186410819356295234),(1473,119688342092277903713206338),(1474,9076870067985376362662),(1475,16711909524),(1476,9076870068535266394247),(1477,32039855007562595975053330),(1478,1153056760309465214),(1479,138000857333908),(1480,468427692124086289),(1481,1153027620096835729),(1482,135254829613127),(1483,135254828965911),(1484,106115020128404),(1485,815239503753166984),(1486,1153027620096704657),(1487,2150098843603716468584700197396484),(1488,68726725247067),(1489,69520909288624140028280934),(1490,609136625549358428175966994566),(1491,122602056712224),(1492,15436906723),(1493,17114259637),(1494,8117490733720645304465),(1495,936844940499099788),(1496,135254427426966),(1497,1053941830553813154),(1498,6493974569610130817159),(1499,140204444549336),(1500,436893149622231072),(1501,468427692862636064),(1502,129208187412663),(1503,6979870728),(1504,103366241173668),(1505,31435871794158843363450912),(1506,135255434182791),(1507,563007134804754509),(1509,1126035162276864178),(1510,130307430326404),(1511,1058445972151377942),(1513,15772082354),(1514,468430992874135631),(1515,571992890495377430),(1516,3837386691975785865248),(1517,468430991464718404),(1518,15772082357),(1519,463906499438460975),(1520,463901001544548359),(1521,77379554481080115716956305),(1522,887312492832915590),(1523,436884899660742676),(1524,990895284262436998),(1525,127008090144918),(1526,9445881521099197178046),(1527,67074706038837),(1528,1153061707239112879),(1529,129208187412678),(1533,1153045214564843680),(1534,8302034753247350751377),(1535,9335065933273747423377),(1536,16711925910),(1537,1031427680908943508),(1538,1153061709118496990),(1539,1153060608667254977),(1541,441397847553171511),(1542,6235720156976914792593),(1543,139104060448956),(1544,972883632652992660),(1545,761192459732680849),(1546,1153061707440578750),(1547,1126023616800710810),(1548,562985691106394148),(1549,140754602811582),(1551,140754468823260),(1552,571992890830938144),(1553,14497194132),(1554,7674714826158011170952),(1555,7674768869354546274440),(1556,140204444344470),(1557,562985691710398496),(1558,9445804950007712161961),(1559,1076417492459208774),(1561,1153045214564909216),(1562,923334691372802184),(1563,135254830153863),(1564,16711925895),(1565,92919001407633),(1566,1108004265656393863),(1567,8560050449808729710601),(1568,135254830006407),(1569,16712007905),(1570,1139538264443338916),(1572,1153045214564942040),(1573,139104127328388),(1576,1747423596542001168),(1577,1108007568016588935),(1578,2072729),(1579,2039977),(1580,468429893160902701),(1581,99516540985480),(1582,1044931881915711525),(1583,135254830006455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10142bc806b18b9 0x26ec0fc82dc8d6b 0xb9c16282c90626 0x158c2f486b50ae6) (w 0x23242de821b1122 0xb1417946b58b4a 0x1ad445a8bd30b12 0x25cc34e84e509ce)) (q (w 0x21440dd83b7066e 0x17842ee866b17ba 0x22fc1c686790436 0x219c2448839177a) (w 0x177c31c846d0432 0x86c2ee8423083a 0x1bbc45486c711a2 0x86643d86e7119a))) (q (q (w 0xb2c09d80cb0c91 0x10141eb86f901ba 0x1ad637a82e885e7 0x1f1c06e82cb0376) (w 0xbcc03980750df2 0x22441f383e50b52 0x158c5e386790436 0x16a249fc8d1117e)) (q (w 0x1bc3008a050e62 0x2f1c49f84030b36 0x219c1c688bf0ac6 0x3743b6493f91a2) (w 0x26ec19282e90c92 0x17a447086b70ed6 0x25cc34e853709ca 0x1f1c0dd83b7066e)))) (q (q (q (w 0xe3449f846f08ee 0x86c44885d310ce 0x22fc2b18bc70cf2 0x1c0c3b8432591a2) (w 0x25cc06e84e5127f 0x2a92512c89110ba 0xcf41db8a5706de 0x15e40ed8a25066e)) (q (w 0x22442e983e707e6 0x29a45728a8b0436 0x158c33c82c70c92 0x37c5124ac9834e) (w 0xdbc4af4a2590ba 0xcdc19e83b70e3a 0x2b241428201144a 0x2f1c10d88910ba6))) (q (q (w 0x29a4545846f15ca 0x158c33c82c70c92 0xc942d288c9034e 0xc9645f88d10b6e) (w 0x1ec62bc87b10ae9 0x1cac4ce807307ea 0x22441f383e50b52 0x26762b18bc70cf2)) (q (w 0x2f4060809d0eb5 0x16a40f381b10df2 0x1d4300822f0f8e 0x7e4100806b00e6) (w 0x267414284030b36 0x158c5e3821b1122 0x23244288bdd10ce 0x316438e45a98b4a))))) (q (q (q (q (w 0x14dc324869f059a 0x2384301876b0eda 0xdbc552891b12be 0x1f1c0d8835b076e) (w 0x219c2d4846f08ee 0x2f1c192885117ba 0x173445f88b50ac6 0x86c44885d30b8e)) (q (w 0x23342db86310cf2 0x22a436388d10dce 0x37455643258dde 0x1b1e16482e68b53) (w 0x21ec10c83251071 0x144430086b68433 0x1f9c10c8426864b 0xeb41b78ade8433))) (q (q (w 0x109e2ef85e30682 0x1a442d283a703e9 0x214448f856b03eb 0x1bc42a2850d084e) (w 0x66c29a83a70d22 0x28a2512c7e70b4a 0x289441c4a698062 0x17742ef863908da)) (q (w 0xa82512c2190436 0x1cf428687450f0a 0x2f6458284e5084e 0x22d42b186d1178e) (w 0x16f444885d30b9a 0xd041d983ad04f6 0x8640cd85a51192 0x7d2213c8390fce)))) (q (q (q (w 0x109c41c88510b9a 0x14d437887e7144a 0x169410c83a70d22 0x6942b58ad283eb) (w 0xcdc42884e3123e 0x291c1d689970a8e 0x11b4244886703f2 0x171c4c98a7f0b5a)) (q (w 0x1774211841d0bbe 0x66c29a821b0bc2 0x7d445f88390cc2 0x1a441d385350de2) (w 0x7d63f385a50432 0x16f420183e3095d 0xcba213c5a51192 0x22fc53f8b370156))) (q (q (w 0x65c09e8105084e 0x154424387c700ea 0x18e423685490aa6 0x1774211824d0bbe) (w 0x1b741d3821b0bc2 0x4f418782f2884f 0x1cdc3a282a100ea 0x2cc41d98ae30e76)) (q (w 0x17a42b188910ba6 0x169446483410d3a 0x12dc2ab42f38cf2 0x15460ca85498a42) (w 0xd044b984e305e6 0x289618786fe8aa7 0xb2c03a813d13e2 0x132c3b9864908f2)))))) (q (q (q (q (q (w 0xecc571871d0e7e 0x158c44885d31662 0x23241a0869d0bd2 0x11342a886790b4a) (w 0xd044b984e30aa6 0x15462b18bc71152 0x1dd22a9cbdd10cd 0x1dd609e840307c6)) (q (w 0x2a9430186d10ecd 0x174c1bb891b0762 0x154c368cb311122 0x21443ba807300de) (w 0x1dd627e85488aa7 0x2b262a98a8b832a 0x219c1f080250da1 0x107425b8bdd0932))) (q (q (w 0x36c45a813d061e 0x21442d288c9027e 0x11e44828a04960b 0x1d403783f70da2) (w 0x158c2268bc700e6 0x2a2c45a88a9160a 0x22fc45a85511592 0x16dc31885c70b9a)) (q (w 0x22a436e88d1084e 0x154637e8792884f 0x20e2318c2cb1415 0x8643f381f5084e) (w 0xb64090895083eb 0x22a424387c6884f 0x154a368c19b032e 0x121c06b88d105e6)))) (q (q (q (w 0x22fc2db86d108da 0x20e42e688b50b8e 0x177c10d86370c76 0x26741fe40d78bba) (w 0x2f745a2886707a6 0x151c27182f310a2 0x23443318b8c85e7 0x22a42a2850d05e6)) (q (w 0x173445f88b501ae 0x11b436888390b8e 0x7d431b863b0b6e 0x86410d85dd0bbe) (w 0x10cc2a340d78fce 0x15e20fac471080a 0x30c37c83d7005e 0x224409e813f061e))) (q (q (w 0xbce2b185a51192 0x219c502866b1729 0x1cc44488105146a 0x21441b488d88aa7) (w 0x1be42a9813901ba 0x2e0c179807300de 0x22442ee85d30bc6 0x151a179c50d0ac6)) (q (w 0x154e23883d5164a 0x241643382c517a5 0x133426589210c92 0xbcc2a18b190a86) (w 0x174c2b18bd90aa6 0xbce0cd88cd1122 0xeb417383771209 0x162442881d716ce))))) (q (q (q (q (w 0x177445a85cd123e 0x1bdc3a245e18bc2 0x22d6150807300de 0xf8c55d82590806) (w 0x2b41d883ad154a 0x11b4244837717e6 0x171c53f863910ce 0x177c2f082f3117e)) (q (w 0x22442ee8423083a 0x66c36988d10436 0xbce46686e51152 0x66c17985bf0bc1) (w 0x1b4c37288d11152 0xbce46685a51192 0x1d420283d30e0d 0x169623684870f8e))) (q (q (w 0x22a42a384e30d4d 0x16dc23686d10b4a 0x20e417986370c76 0x178c10c80d7119a) (w 0x1f9c10d85dd0bbe 0x8661b98b5281af 0x207a179c2830e81 0x16962ee85e306d2)) (q (w 0x177633d84c90d35 0x177e33e833d0d39 0x30aa2f0c4fb183d 0x1cdc39745e38336) (w 0x1b460958a448d4f 0x1b42353c6a70409 0xdcc39f46d18cd6 0x169446647e786f2)))) (q (q (q (w 0x87402d8b9a8b4b 0x290449780d7049a 0x6bc290836711fa 0x12fc335811f062e) (w 0x2aa10ec0d705a2 0x934609814100fa 0xcbc07980d70846 0x8ba197c24d01ae)) (q (w 0x1d6c0fc808303ce 0x41408781150616 0x86c0d78839065e 0x14341bb86b101ae) (w 0x21ec10e88671246 0x1bbc1df41158b4a 0xe3406b81c10436 0xcbe1ad83b6843b))) (q (q (w 0x1d6a1b3c0f301ad 0x35c0a48a411302 0x12fc40785210232 0x45606b81150382) (w 0x22a446686e50bc1 0x16960d780d6897f 0x35a072c0e501ad 0x178645484c38986)) (q (w 0x51403e80e50eb5 0x20e42f081491482 0x22a406b8117035e 0x115c264877c81cb) (w 0x219c1bb89230d72 0x1a744b9843701ca 0x21ec25f86790682 0x45442888910ba6))))))) (q (q (q (q (q (q (w 0x20c3ad40e59152 0x3044599814b021e 0x217406d84c31072 0x45442880d70382) (w 0x2512087c21d10ce 0x104366875b00f2 0x12740b8817702a2 0x35c12384fd01ea)) (q (w 0x43c19b84c300f3 0x22a407280d70382 0x20c442875a81cb 0x169441c8b330296) (w 0x22a406b84c306ce 0x456370893a821f 0x1b540dc85031499 0x169403c41af81ae))) (q (q (w 0x94412381af06da 0x43c07288d11152 0x35c10d81150bc2 0x1e607288d11152) (w 0x1672072c25705cd 0x139c23a410f8c82 0x9fc143859c822b 0x1fc54f875a835f)) (q (w 0xc340a087c700b6 0x1e406b8195033a 0x237418b836f075a 0x19ac06b811f05a2) (w 0x20c25d814680ff 0x834174875b01b6 0xc5418882c505b2 0x19ac06b811f1072)))) (q (q (q (w 0x21ec1b7807f10a2 0x1d6c16283b48373 0x30ec06d80f105d2 0xeb40ce87c71826) (w 0x20e406b811f00f2 0x21ec03f88510372 0x24dc007871a80ff 0xb9c02980c3005e)) (q (w 0xb1c42e88f3132e 0x21462d88510373 0xeb40ca819d0f8e 0x1e406b812f1122) (w 0x1fc4338839148e 0x654197407f90f6 0x138c39641c18436 0x1e406b81c10a86))) (q (q (w 0x25820e0c07f06de 0x44404182e901b6 0xc4418a820d058a 0x20e41b7811f0cd6) (w 0x704428807f01ae 0x2ac507875a843b 0x504041808500fa 0x35c211824d032a)) (q (w 0x6fc60640ab81b6 0x2ac2a284770f8e 0x1e606d80d700f2 0x1d6c0fc8083045d) (w 0x41408e81130612 0x75c03c80d70436 0x219c163885d05ce 0x1fc41c836f043a))))) (q (q (q (q (w 0x35a03cc1c110a2 0x6b406b40ab836e 0x4420d6c07f1072 0x35c188820d01e2) (w 0x502078c38d0cd6 0x83408880830156 0xe3406b866b0622 0x6e443340f181e2)) (q (w 0x1e4097889101e2 0x35c41c81ad10a2 0x47c5e7407f80fe 0x1e406b807f020a) (w 0x8ba03cc1ad10a2 0x27d203fc1f903ae 0x79c06b841d07c2 0xcdc1b38c0305f6))) (q (q (w 0x2144078c83900f2 0x4445b380788223 0x6dc4b6411190f6 0x44406b81418976) (w 0xdbc05583b6835b 0x1e419b821b060e 0x219c16381050222 0x214406b81ad023e)) (q (w 0x11dc3ff407981e2 0x3c60fc89968157 0xe92088c42307e1 0x44403e880b1202) (w 0x12bc25888f70cce 0x93441c84bb0e0a 0x1e428680d704a2 0x192203cc0d70232)))) (q (q (q (w 0x115448c40d7899a 0x6b60d987cc8223 0x2ada0dcc5e90d39 0x1a720dfc4f10a02) (w 0xddc35c41c18cfa 0xd24120874c8437 0x2d6c1af8a74843b 0x9360cd8546848f)) (q (w 0x94619f81d905d9 0x16c2186c3430371 0x7441294217842e 0xc5418b83850716) (w 0x1764324432f80f2 0x27403443678bb6 0x1a0418f86ba883b 0x33e3b480ce8847))) (q (q (w 0x1cea23ac33d0d8d 0xb3417f83010512 0x12fe322869a85ff 0x130e37286e710e5) (w 0xc4a14fc03f053d 0x2e122d2c1d303a2 0x174e33085670c16 0x161a2f0c6510b0d)) (q (w 0x23ec363c5670b82 0xe22366c84b109a 0x1e4129438980f2 0x1b5603c88fe84a7) (w 0x26b238dc0791335 0x1e41ab474d80f2 0x1d6e03c89d286af 0x28e21a7c079069d)))))) (q (q (q (q (q (w 0x1e41cc47c780f2 0x1ffe03c8a308733 0xd521a8c07906a1 0x1e453c435580f2) (w 0x203e03c8a649017 0x9a200bc079002d 0x1e415b426980f2 0x7603c801c856f)) (q (w 0x2dea010c0790041 0x1e45b5481f80f2 0x214603c8b789073 0x188a433c0791765) (w 0x1e415c462380f2 0x21ee03c8a5a8573 0x2492448c0791565 0x1e449548a980f2))) (q (q (w 0x200e03c8802917f 0x168a464c0791529 0x1e42d945a380f2 0x233603c8b628b67) (w 0x232a03cc079137d 0x174c40848d195aa 0x23ee0e8880d104a 0x1f7247fc67d15b1)) (q (w 0x49c1884901802e 0x247e1ba873e920b 0x2b3a492c60b1315 0x743d4492b8dfa) (w 0x2aba497c0170042 0x74480493b834e 0xe224a2c0211203 0x25461dd83c10562)))) (q (q (q (w 0x173449ec1e51279 0x25b6377874c92c3 0x22fe36a88bf076d 0x266e00b80210f19) (w 0x94a4cec3a317e1 0x22c02449ad8746 0x274e1a086a2937f 0x23b2507c64505cd)) (q (w 0x95c1d54a318ae6 0x1cfa51cc2e711da 0x1a7a520c339067e 0x73c17b4a47941e) (w 0x158c2bc4a4d83a6 0x19841d186c094b7 0x7c00a87a68d83 0x94c04987a694cb))) (q (q (w 0x5dc0b8815302a2 0xcec1d64a6594ca 0x29fe04f80b494f3 0x2a2e15482b504a5) (w 0x23c54ac15304a5 0x2abe1ab817702e2 0x94a4dec1e91379 0x28121cbc39d072e)) (q (w 0x6643dc4ab38ac6 0x2b3e27b8ab69593 0x1a610480a500d1 0x2c9a1d7cb0f075d) (w 0x19ec3244ad9867e 0x182c15a8636960b 0x744cd4b078b8e 0xe161c282529337))))) (q (q (q (q (w 0x812592c2d110b5 0x54c45f4b2784fe 0x25a599c171117f 0x5b41db8447057a) (w 0x111e45f86d51666 0x8ba45fc20d1209 0x1f40af490580d6 0xe161c5838482bf)) (q (w 0x48609081270f79 0x9741c5c2570765 0x2d0621783fc9667 0xb9a5adc2870c0d) (w 0x11ec2ad4b6384c2 0x94a5b5c6e516cf 0xeaa37dc3970df6 0x17bc2f04b7595c6))) (q (q (w 0xdfa2f0ca090b9a 0x1daa5bcc7370ea6 0x167445e4b7b8e62 0x17642eb81f9041e) (w 0x2e361638366970b 0xa1c5cac2631255 0x2ece049816c9737 0x111a5dec0750f91)) (q (w 0x237e1ad88df1272 0x1a8a307c60f0b59 0x269c32f493989c6 0x6744e4465f84a6) (w 0x2b0e03d8ac29793 0x2f3e2f785cd0b11 0x197a5e8c2bf076d 0x1f43ca465f8eb6)))) (q (q (q (w 0x1d6c17d4bd38106 0x17fc2d64bdd81e6 0x196c2e44bf18d72 0x196e1598ac28b93) (w 0x82561c1fd0b39 0x210a280c4f10a02 0x9dc3994bf386c6 0x186e30d86ce97eb)) (q (w 0x202a5fbc19711e1 0x14cc5544b7d96fa 0x2fe62fb86d49553 0x13c627885011201) (w 0x2dd2280c0750805 0x272c4c1490186f2 0x1bc09d4b758682 0x302637c87869807))) (q (q (w 0x162a606c34110b9 0x173c33a4c138c9a 0x307e19b8a90983b 0xc241c0c27f0701) (w 0x15462a885ea9863 0x5ba2afc4810abd 0xd3c4a84c3b82aa 0xa941df4951836e)) (q (w 0x8c21c9c9510726 0xe4a4a8c1cf03a2 0x8043b34393836e 0x31360ce8a1e988f) (w 0x2f2627c6e710f9 0xcfc0ef4c5b8142 0x94a62ec2e905d6 0x247a159c2b3054e)))))))) (q (q (q (q (q (q (q (w 0xcdc0bb491f86e2 0xb5c307825298c3 0x19a41cb831b0caa 0x319612e821c98c7) (w 0x11dc2014c67863e 0x142e2858ace98d3 0x238a134c28d04d1 0x29412948e382a2)) (q (w 0x31ae03185b0959f 0x2c1a30cc6190b59 0x1e430c4c6d8bee 0x18fa30cc66104a6) (w 0x16f443b4c6f8bea 0x182c3068abc98e3 0x31d62fb825298e7 0x1382510c2af1441))) (q (q (w 0x184c454415982b2 0x1ab2270c35706d6 0x26b2454c68509ee 0xe5c0c8439b8736) (w 0x2d362e08b4c935b 0x1c7263bc6ff1481 0xb4444a4c7984ee 0x31ee25d8704912b)) (q (w 0x8523bac1a90ee9 0x199446642158cd2 0x46e25c811a919b 0x1b3262fc66b18bd) (w 0x1b4c27046cd8d22 0x1c6e526871a89c3 0x91a3fbc1fd0fed 0xdec5a94247872a)))) (q (q (q (w 0x111e0d38446949b 0x16145f480111799 0xbd432986ad0936 0xda408082fb0a12) (w 0x196e0d2865a8023 0x91a46fc1a711bd 0x1a1c63a42478dbe 0xd5c355c6ab0d5e)) (q (w 0x2d4e0cb8a768d5f 0x2fa632586530635 0x29661cb8a590df5 0x186a63ac1550319) (w 0x20ca30dc5330746 0xea44e54c7d8b7e 0x193432a83149397 0x32061bb882898ff))) (q (q (w 0x1b4c0e48c6d0731 0x2a2c4d286188393 0x7240ea822698db 0x22ec2dc88c48393) (w 0x22c62de88b09907 0x18fa642c5bd1149 0x26c61d9829b1362 0x218a643c5bd1099)) (q (w 0x16fc4584c898b7a 0x20943058a529163 0x1f82529c1d103aa 0x16fc4064c8b8b7e) (w 0x8f419c88ec901b 0x323e16582ea991b 0x94417681db1009 0x13cc282899a9923))))) (q (q (q (q (w 0x325607689469927 0x1272603c509180d 0xab41de4c978086 0xc5a357c3630d5e) (w 0x20aa64cc1d303a2 0x3fc0bb4c9b8dce 0x9a41e04c9d8116 0x9041c142698776)) (q (w 0xa3614682528707 0x327e1ee80ff0935 0x27c2650c0810169 0x27042d64ca380e6) (w 0x1ab4328867717d2 0x27063348c630bee 0x32962b381eb13d5 0x4ea653cbcd0d59))) (q (q (w 0xf5c4a04905920a 0xf824a0c1db0f12 0xac2bc4ca98872 0x32b614e8af49957) (w 0x1abe6038bf90d5d 0x1f725fcc2c905d1 0x3b44fb4caf81da 0xcfc1c582ec93ef)) (q (w 0x32c654a818e8717 0x192c328867717e1 0x6ce0d98bfe97e3 0x10a400e80210799) (w 0x32ce1ef83db17ff 0xeb265ac8510935 0xf8c2354cb78336 0x27041b58c629973)))) (q (q (q (w 0x9a24e0c20f0b8e 0x4dc2024cbb837a 0x32fe3ae83d8997b 0x33062848685131d) (w 0x32ee1b186e91975 0x2532661c429079d 0x14144a2494d89c2 0x1c340704cc589e6)) (q (w 0xb9a663c0050de6 0x2aba664ccc7005e 0x27405b4aaf834a 0xb1c664885c9997) (w 0x14240d382689993 0x11dc3e1426986c6 0x74c0ea8656999b 0x17843428cb2999f))) (q (q (w 0x1d463445e19412 0x146628c8c049413 0x9a2355c3510d55 0x187431d4cd19012) (w 0x3356156835099a7 0x2f6266bc37b0e7d 0xabc1294cd98ac6 0x217c090831a855f)) (q (w 0x2fca090c36f06ee 0x2c7c4674bf386d2 0x2d6e5ad86b699b7 0x136a321c64311ca) (w 0x24c407244db8dce 0xdc435340e58542 0x2396479830906ea 0x292c27183371361)))))) (q (q (q (q (q (w 0x17bc34180770da6 0xff401583d880ef 0x19442da49318806 0x37c06e87028b6b) (w 0x215c08088de9363 0x2aba525c8251102 0x76c6554cdd8926 0x16fc43a4cab93e2)) (q (w 0x33862de88c499bf 0x21ca671c5bd0fc5 0x2db2668c4c319a2 0xc42004b6d80e6) (w 0x32361648c8c99cb 0x1ab2673c2bd13bd 0x30c66344418882 0x1b8e3718c4e99d3))) (q (q (w 0x313e15086fd0e85 0x1aea640cc81107d 0x94a675c68106f6 0x1a2c10a85ab134a) (w 0x21ec5f686510d12 0x26961c786df0c16 0x2fb645e8b25106d 0x19ac40b85c71349)) (q (w 0x269645e8865119e 0x21e44c181c91195 0x176c2ea8837134a 0x72645e8865119e) (w 0x724427812b17d9 0xf8c62f41c990ca 0x21942ec85d70b36 0x21924d2c51f0b7a)))) (q (q (q (w 0x271c4074bed8256 0x28dc188480f902e 0x260c43c838f0b7a 0x175c2ed85d51196) (w 0xe3c31149c78bb2 0x188e467881710f2 0x1aa203bc5b700ed 0xe7c36185fb06ae)) (q (w 0x7e418884b50732 0x1dc2cd859d07c6 0x271c34186230336 0x175c40b880f109e) (w 0x1de467866b0bb2 0x219441b8b851221 0x2fb403b88b30b72 0x7244d288a710ca))) (q (q (w 0x260c4654077919e 0x12e436d81cb10f2 0x72646785db0baa 0x231c0e48bab109d) (w 0x1de467886500ee 0x1f920e4c4b70959 0x14c4382407780ee 0x219446780770976)) (q (w 0x213c4c1887880ef 0xe7e06d857a8397 0x20da311c60d14dd 0x16f445e46a9937a) (w 0x1e2a36dc20f170a 0xc52407c125025a 0xd5435443158256 0x4ac335881714be))))) (q (q (q (q (w 0x1aa64ab880e86ab 0x22f40fc85bb145d 0x20dc354885b062e 0x19ac2eb83551166) (w 0x277448d435585a2 0x175c1aa88cb0256 0x175c47443558cd6 0x270445e46a98bb2)) (q (w 0xf8c46585090d52 0x29cc43c84b51306 0x19ac40b85d50db6 0x336c095850d0bb6) (w 0xd5442788370d62 0x30021aac86500ee 0x231c58f850d0256 0x1de432807706aa))) (q (q (w 0xc6a1aac0df0df1 0x10d42f546a9823e 0x1b6e15d8252886b 0x28ba407cac70965) (w 0x193c4ec481783fa 0x13bc624485b8c96 0x4f45cb840289df 0x1cc163863091d3)) (q (w 0x4e409f82e9009a 0xe9614a83a48c63 0x32ea488c5171981 0x206c214495789f6) (w 0x13ec1b181bd0f9e 0x255c37484b70e0e 0x118c14c49119222 0x7440e7890492af)))) (q (q (q (w 0x5c401e8096920b 0x198c3d7403d82e6 0x116400e83f0812f 0x13be28b84ee8f5f) (w 0x262a4d2c4f51251 0x4e24e0c61707d6 0x1cea4e3c13d004e 0x245a4eccb011606)) (q (w 0x29444f54917871a 0x139420a41f183e2 0x13c028859e93bb 0x2d8251bc30f027a) (w 0x2bfc1d84a5f8202 0xb34027876694df 0xc1c18589c7027a 0x12b2539caa514de))) (q (q (w 0x138c5a24ac7879e 0x4f4514813e95ff 0x28dc2bc83d707f2 0x18fa5c2c5bf0ac6) (w 0x2eae2e389930de2 0x2fb629685271289 0x2d324a8c2bf12a1 0x31544104c498bde)) (q (w 0x1e9c1bb8a529977 0x74c00f836f0d52 0x744333801b002a 0x17fc48d8a528d53) (w 0x7440ea86670b5a 0x1e444088cbb0d52 0x1aa600f801b002a 0xbe2660c4fd0929))))))) (q (q (q (q (q (q (w 0xcdc1a087f501ea 0x2d0266dc1cf03a6 0x171c3f84b418866 0x333a354c6a91022) (w 0x96448e48118d06 0x241e483851299db 0x333a04bc51f012d 0x24e424e4cef8d12)) (q (w 0x73c0e9828a9273 0x7540e785888517 0x47c4078c7a99e3 0x24e2407c4bb0cd6) (w 0x2f6a49cc3d30ae6 0x198c408444d889a 0x19dc3318cce9023 0x138c4b9869f0f42))) (q (q (w 0x336c42e80db092e 0x6c00f80150976 0x5440787a71976 0x1aa42c8801b003e) (w 0x6c00a801f0f22 0x1aa414587f48d53 0x17bc2c6428b8fa2 0x1c722c6c1d5039e)) (q (w 0x119425a46a988a6 0x168265dc1910cc6 0xa2a66dc20107ce 0x1f4408c87d10282) (w 0x1f461f881c88283 0x2542679c45907e1 0x73c50d4cf58ba2 0x74c54041d583aa)))) (q (q (q (w 0x2d1c3d34a1b839e 0x540e9801f06ee 0x2a061b781d10036 0x2e825e0cbc10fe9) (w 0x1a5c1744cf789ca 0xdbc2f146458c8a 0x33e628f8a448d2f 0x12b467981b51475)) (q (w 0xcdc1a08bc09477 0x1f425e0c1cf03a6 0x25923e8c4210a2e 0x13f452f49658256) (w 0x147c3318a3a94bf 0x4144b84a3b8dc2 0x4ac52c4cfb8272 0xf3c08c84b494b3))) (q (q (w 0x33fe25c849899fb 0x5b2680c09f069d 0x13140d54d03811e 0x131628b8c368357) (w 0x1a243458c6d1315 0x301430585c70ca2 0x29a409f498b8dba 0x121c5f14c6d827a)) (q (w 0x10fc2204be38dde 0x37437b44418ca2 0x341e2b18a371a0b 0xebe2b181af075d) (w 0xc9c446825703b9 0x341d783b3075a 0x772006c5630006 0x2f0a0eec3230006))))) (q (q (q (q (w 0x15da193c563035e 0xc9c1a581dd0d2a 0x134c006832318b2 0x374062864906ce) (w 0x1262006c5630272 0xbec062cc230b06 0x79c0808b7083bb 0x66c52543af83d2)) (q (w 0x215c25c83ae8b07 0x139c2a343af91aa 0xfac311469588e2 0x223604e80b88c47) (w 0x291a1d7c3af107d 0x138c28488d70682 0x325e0238c969787 0x6ec05f845f0169))) (q (q (w 0xefc13586d488bf 0x9ae0d887ff057a 0x196c3d080ed11c5 0x48c09487a08fff) (w 0x11c0218cfe91c7 0xed42e48ad69a13 0xbac16282c710da 0x14a455e8c2301b6)) (q (w 0x34244718c010a5e 0x20fc0eb84b90cba 0x32ca1d7c8d5075e 0xb5c12945c98a5e) (w 0x7ac41f4d09865e 0x159c59b883e9a17 0x1e82686c5b719c2 0x3436686883f03d6)))) (q (q (q (w 0x215c687c1e9107d 0x21b41da883e9a23 0x215c06d81d7125a 0xbac16280430f42) (w 0x3b40eb80db10ae 0x13f424b4d0f9a1e 0x34566878d138976 0x6542a384771431)) (q (w 0x1fec24b84e30286 0x343c25d8499008e 0x1f3250ccd15115e 0xf4c41f80851676) (w 0x22bc68784bb0932 0x21650c806b1a2a 0x12cc26b84611965 0x338450cc667110e))) (q (q (w 0x125c02387fb010a 0x343c1d784bb0932 0x13643118cb2810b 0x199c50c80d50cae) (w 0x1fee2bf8ce11a1a 0x343c24c804711c5 0x3456160883e9677 0x18e431a8b4f0de1)) (q (w 0x118c23384ae8c6b 0x1f3423f8634969f 0xff45a4853e9a2f 0x2d3c27a85b29693) (w 0x14245a4846d0c6a 0x1fb433685351722 0x16141e98c23010a 0xebc06287fb09c6)))))) (q (q (q (q (q (w 0x343c24c84971676 0x31427e88ae818b 0x2ab2062cd0f092e 0x11bc23884c70182) (w 0x16cc3d0806f00e6 0xfac1f7840107fa 0x233c33384b507c6 0x1fee02383d3113e)) (q (w 0x25ac37882971849 0x20fc16086350c7e 0x10041fe806b08da 0x22bc5c887cd07c6) (w 0x261409987ee852f 0x7a442b82c7125a 0x227c4678073107e 0x33da31ac8c503ae))) (q (q (w 0x1be43cb876b0bd6 0x261406e80df068a 0x11c41f38d11125a 0x18d4202840108de) (w 0xa5c25a866b10da 0x75c44f88cf11ae 0x16141e9856b0cda 0x22bc1ed87fb118a)) (q (w 0x1fb41d780c5096e 0x261442b4297810a 0x21b419b883f03d2 0x12d4325866b0d5a) (w 0xf4c0eb840107c6 0xa5c062848f0b0a 0xa9c4ab84b48c6b 0x23243258cb30146)))) (q (q (q (w 0x23641b781f91152 0x4cc19b88f30612 0x2094163892d130a 0x80c2638b7a8147) (w 0x25ac2d085b304ee 0xb0431c85ff08c6 0xff4236846f08e2 0x21b433584b507c6)) (q (w 0x23141e9889f119e 0x79442b80a3107e 0x18d4037883f03d2 0x123c2c281d7052e) (w 0x1fec1e98b910f9a 0x31425b88af07b6 0x215a051c0850fda 0x195c16282ef05ce))) (q (q (w 0xa6c236863f0d4a 0x22040cd83b30a8a 0xa5e0eb833706c6 0xa5c35686850b91) (w 0x12dc45780850fda 0x143424785850afe 0x345a14bc0c50942 0x14a42d942a788ce)) (q (w 0x2e442c2866d054e 0x28c14b88af07a6 0x12dc1d780850fda 0x25e2051c0c507b6) (w 0x16ac03c8c7305b6 0x36214bc66714aa 0x3664b781570ca6 0xa5c24f83eb0b66))))) (q (q (q (q (w 0x3384686883f03ca 0x15fc1ed848f0146 0x28e06283af1a1e 0xa5c1f584f51579) (w 0x1b1c41f826f0be2 0x55e6708d0d0ace 0x284316861f1971 0x14ec57787cd0806)) (q (w 0xa5e28681370332 0xa5c2a38471142d 0xa5e225889f119e 0x14bc05086d50321) (w 0x1e142a187cd032a 0xbac44082bf052e 0x20fc0f4885713a6 0x19ec19b84f5157a))) (q (q (w 0x235c34d84bf0d46 0x20942f2826f0bde 0x126c0ab84e303ae 0x12dc45780a31a1e) (w 0xebc04287ed018a 0x66c2238880852f 0x2a40c442a7904a 0xd3c0b386d5157a)) (q (w 0x66c153888109ea 0x4f20b3c825032a 0xd52153c06f00a6 0xa9c502892d01ba) (w 0x18243d2879f0e6a 0xf8c2cf859b0506 0x150c2868b13096a 0x7ac0f2885702ce)))) (q (q (q (w 0x138c0eb889f03d2 0x19342b088c5107e 0x55c14b85870d8e 0x22bc0518d0f0936) (w 0x2143f680c5096e 0x343c24d8507075e 0x173441f40858146 0x342c4714085810a)) (q (w 0x3160928aca8147 0x2e92042c0a30109 0x13d400b40a398d6 0xfac51141578a0e) (w 0x11c5b841678cce 0x23146418a5a852f 0x18e42d38236854f 0x100403585c71a2a))) (q (q (w 0x1fb45c887cd07c6 0x2e40bf80be85df 0x8ac11185b082ff 0xbbc25a82c102fe) (w 0x158c3e688c50cce 0x75c2bc8b910ac2 0x5fe45787ed07a6 0x2f34221843911c6)) (q (w 0x12ec25b889d07c2 0x88e02388bb052e 0x21411180f50fd9 0x22ea14bc3af107e) (w 0x10e40bf42a7854e 0xf845e685210886 0x4bc1538887113a 0xf4c45d81d7052e))))))))) (q (q (q (q (q (q (q (q (w 0x20fc1118493008e 0x11c47183af010a 0x3b41da87a082ff 0x24b4175886d058a) (w 0x40442b422381b6 0x20fc0eb80430446 0x157a021c17f0932 0x142424d422389f2)) (q (w 0x36c1a088d7052f 0x220417582ef85ce 0x111e107890c86ab 0x138c50283f30a8d) (w 0x36c683849b0e5e 0xb14168885705d6 0x28dc1eb82fd113e 0x13942f644678ac6))) (q (q (w 0x1e6428685410943 0x1bfc37c84b50ed6 0x3041f183f307ca 0x7e43d082550b3e) (w 0x119c18b83b5065e 0x19ac44f88cf146e 0xf5c1ea868f0ac6 0x1f343ff81f688cf)) (q (w 0x6542c1819905be 0x227445d81d708ce 0xb5c4ac825288cf 0x119c0f1832f070a) (w 0xa9c095866b104a 0x1fb40eb8447118a 0xe1625b88af0976 0x151450287350ce1)))) (q (q (q (w 0x2f641fc83f50a8e 0x4f40618a0a888f 0x28dc1eb8447027e 0x231415385630d1e) (w 0x111e0cd88bb113e 0xfd41f98ba711d1 0x215c5e1849a87eb 0x4f406d8105164a)) (q (w 0x22bc440819b027e 0xd0437c877e88cf 0x215c1aa82ed0596 0x227c0828133164a) (w 0xf540eb82fd088e 0x151c264806f07ae 0x22040cd83f90a8a 0x227445d84bb0fda))) (q (q (w 0x21441f817f070a 0x10c25b88af075e 0x12fc5018138897f 0x119c1fc854709c6) (w 0x66c0eb82fd088e 0x12dc45783851102 0x227402184bb0fda 0xebc042883f02fe)) (q (w 0x79c0628b2488cf 0x191c2338578818b 0x111c062885706aa 0x75c17e83851102) (w 0x12dc45784bb0fda 0x5fc44e88bb0086 0x3161d78085107e 0x215c49682c705dd))))) (q (q (q (q (w 0x14142228baa85df 0x34542638b59157a 0x11dc2388a170f9a 0x151c2a1846d08de) (w 0x19b444f88cf09c6 0xd56457819b074e 0x2d4c3d085650f99 0xd5424d80db01de)) (q (w 0x98c12d83b286ab 0xfe42668546870b 0x41c245813d0c92 0x11163b486ff059e) (w 0x1cfc48f8a790bd9 0xf5c1c284450f32 0x1a3c5ec8a3707aa 0x23141538563064e))) (q (q (w 0x66c17781e706aa 0x1fb40eb889f119e 0x10c25b88af0976 0x20fc0bf889d1176) (w 0x31443683af010a 0x239c265854285df 0x1116250854286ab 0xfcc09e83010b3d)) (q (w 0x134c2a3864907f2 0x1dac1aa84450ce2 0x2f6437c800f0e06 0x4e406e8a4a8603) (w 0x154c1eb8301020e 0x158c3478a37054e 0x75c44f88cf0b22 0x12dc45784bb0fda)))) (q (q (q (w 0x20fc44e88bb0086 0x31443683af010a 0x2c12153c79905de 0x42409e430186aa) (w 0x138c24d435580de 0x15e41fc83f38a8e 0xcdc0d38bd0888b 0xdbc4408a4b130a)) (q (w 0x31443682ef03ae 0xbfc1804447907e 0x26415186050bda 0x1c2c23784770ed6) (w 0x2663cf87970e8e 0x12d42b2880710ad 0x111428687cd125a 0x100c2a280750266))) (q (q (w 0x15dc2bc83f50132 0x22bc0eb88cf104a 0x28d408282ef096e 0xa9c4628667001e) (w 0xd542238aa50dfe 0x12ec3f680c510da 0x20fc0bf889d0086 0x227c1d780851176)) (q (w 0x15b453084008133 0x16c41f18881057e 0xa8e2b086670b8e 0x9ac59184e51511) (w 0x11bc23b876b0f9a 0xf8c1518a610806 0x7e42e382bf0b62 0x2643238561060a)))))) (q (q (q (q (q (w 0x22bc0eb88cf104a 0x28d41778881096e 0x1bfc15388c50cce 0x21b41aa8447154a) (w 0x10c25d87ed018a 0x21445d883f113a 0x26aa04cc89f075e 0x264203840b0a2a)) (q (w 0x22bc44f8a350f0e 0x10c25d87ed096e 0x292a04cc0c510da 0x1fb404c807313e2) (w 0xbbc41f80430976 0x191c06d84448133 0x2641838139027a 0x12ec3f681d7088e))) (q (q (w 0x22ec02184b7115e 0xebc042817f113a 0x277a04cc0c510da 0x1ccc06e885706b6) (w 0xaf4183830906de 0x11143e686470ac6 0x4e409e80db00ea 0x9ae1aa889f138e)) (q (w 0x111446b86410371 0x339c19b82f106ba 0x4cc3e6892d10ae 0x8ec13586d500ea) (w 0x6e6412825503ae 0xfc46b850902ed 0x26140fb8337068a 0x209452588df034e)))) (q (q (q (w 0xfe12a888103ae 0x2640dc813f01b6 0x12dc45784bb0fda 0x5fc44e88bb0086) (w 0x21b41d78085107e 0x2661778881018a 0xc1c184803f0701 0xb1c4c280db0262)) (q (w 0xbbc04c8583125a 0x12ec3f681d7119e 0x20fc02184b7115e 0xfe062886d010a) (w 0x3062021c567105d 0x30c41834085858e 0x31621683d88133 0x15520bfc5170961))) (q (q (w 0x32ca0dcc47b0dd6 0xafc118423b8a52 0xa8e27a849684d7 0xbb2153c0ef092d) (w 0x2512177c25904ae 0xbc626b845b0876 0x138c17fc0f5092d 0x120c23e89448603)) (q (w 0x47408987dc86bb 0x12e42e8866e875f 0x101e03a840487eb 0x31ba216cb570c39) (w 0x48c5634445890a 0x2e72223c8870252 0x12044a244678376 0x13c42ac447d88f6))))) (q (q (q (q (w 0x1002241c55d1046 0xfbc19a44a187ce 0x12fe1ca89b2866b 0x24aa266c531048d) (w 0x27ba269c37b06fa 0x1fd43a644f18bd2 0x145642982bf0dda 0x25122a0c155031d)) (q (w 0xab41a7455982aa 0x145441342ad8f8e 0x12c426e86568a2b 0x195a068c0cd01a2) (w 0x126426c8a1901aa 0x159c33380d1092e 0x356333862281a3 0x136665985f10d8d))) (q (q (w 0x1f7406880d5128a 0x159c4138b37194a 0x137652185b7190e 0x123c659852901b1) (w 0x3b424d40d98926 0x179433c869b09c6 0x157e366858710aa 0x3542de85bf01b2)) (q (w 0x2cdc65287dd0246 0x321c2b388270b6e 0x186226ec4dd1486 0x137442b457f939a) (w 0x32943ee893d0afe 0x199c2b38827166e 0x16dc3fa8c871486 0x157c09180d889bb)))) (q (q (q (w 0x215c06a85910ad6 0x32943ee86670afe 0x159c2e0893d166e 0x32cc2af40d98fea) (w 0x16442b580d901a2 0x199c2bf885701aa 0x24f459b8ca50fba 0x209c3fa85670b82)) (q (w 0x1a8461b83f081a3 0x1cc03786f881b3 0xedc680818e8abf 0x93612688428aff) (w 0x25122c1c6df1809 0x2740c5458589ea 0x16ce23f85848b4f 0x151c21d81990f6a))) (q (q (w 0x16ca2e4c4e308da 0x12ec25745b38876 0x16cc24484590232 0xbc429a85c90faa) (w 0x153c24145b38876 0x16cc424854d0a96 0xddc26942f185e2 0x2c4016813e89a7)) (q (w 0x12e4256402d80e2 0x2c622c80718cba 0x30122a5cb0d17c1 0x14bc4a2454d97da) (w 0x48c3ee454f8a52 0x172629888568b67 0x174608c854f095d 0x1aaa302c66315ed))))))) (q (q (q (q (q (q (w 0x14b4302461d8dce 0x170406a46238c22 0x18b65ad86ba81ab 0x11bc35b845507f9) (w 0x11f42aa44558a22 0x101402883e88c6b 0x69452c43e987fa 0x1444237853e8cdf)) (q (w 0xe14599857c8ce3 0x2462347c8430336 0x25cc18f869b1736 0x57a350c67911c2) (w 0x14520afc1b701ea 0x31c5c546a589ba 0x9b411746ab89a2 0x2740c880b50daa))) (q (q (w 0x14343fa81290362 0x1512366c2bf00f6 0x21340eb884b170a 0x8dc07b822f0b9a) (w 0x1f54422807b0d9a 0x3de28a82bf02be 0x12c4228c6d1721 0x1f5407b87b500ea)) (q (w 0x2aaa07bc6a502be 0x1ed42988129072a 0x28d20afc1950332 0xfbc5f546a596da) (w 0x332c03d88268d9b 0x1ed42218439034a 0x14342a78785092a 0x3082385c129095e)))) (q (q (q (w 0x15a441347478336 0x1a822b4cc871486 0x153c4b446a18336 0x6c405e8485128a) (w 0x1b523bfc7850f6a 0x6c405a8191011e 0x28243da47878fea 0x1841f1850d0f0e)) (q (w 0xafc3bf806500ba 0x17403083ed0ad2 0x15a6413884300ca 0x19ac16c8125062d) (w 0x3e607c8a70862f 0xebe1d78083104d 0x3e41e98afb0fb9 0x17444c083e30802))) (q (q (w 0x141c03584bb0a9e 0x174625d82ff09ba 0x33fc61184d717fd 0x1743ee80e9170e) (w 0x300407c84b31762 0x12ec2e888530cba 0x1b8424140e9875e 0x27243da40f98a3e)) (q (w 0x3a407a8146875f 0x332a074c1190976 0x110c09481a5187a 0x125407683e10fba) (w 0x11b42718045170e 0x1e142a285430f6a 0x1454421819b0cba 0x1f54424850d0cda))))) (q (q (q (q (w 0x51e4a186eb01d2 0xeba2e8c0ff195d 0x2dc401d804116e6 0x1bac424819b128a) (w 0x210c07487d51286 0x1264611866d0a2a 0x46a1d7c49709c6 0x17440a383af0842)) (q (w 0x17f20a3c1471872 0x3341e7427384e6 0xebe0388c391802 0x19b428a89a31085) (w 0x143461c85d08eff 0x212407487d50efe 0x1dfe27189430dd6 0x30e46008123079d))) (q (q (w 0xf7c2a787f500e2 0x51c3bf8c230932 0xebc1ed854e8eff 0x1dfc0228b87092a) (w 0x1b320a3c7f5028e 0x1b360a385d10252 0x153c03883eb0b09 0x51c3668c23092e)) (q (w 0x51e283854e80e3 0x2a6a2c2c1290b65 0xb04413415b82b6 0x15f612e857c8b67) (w 0x21520a3c147092d 0x15a41f846cd8a12 0xe9c2c28b4f095e 0x173431f86390de2)))) (q (q (q (w 0x212442986b10582 0x1b344cf85e50d22 0xf7c5c888270f6a 0x3a43ea84dd01a2) (w 0x138c1e9807110a6 0x2fa068c84905e2 0xec02081a50b66 0xf4c5c883e10f6a)) (q (w 0x212426e82f101a2 0x214c0a380e90faa 0x34624c849700e2 0x3420a3c1af0d71) (w 0x346611849709fa 0xdfa2b4c6a10a85 0xa1c211871d0686 0x1d5c33c86bb1232))) (q (q (w 0x17466546a18ed2 0x1f542e8870b034a 0x2e443da80d101d2 0x12541e984390886) (w 0x137407487d51092 0x1b36283807110a6 0x2d4c3da835d0ee9 0x34420d86cd01b6)) (q (w 0x88a1aec0e90faa 0xd7442181bd0dde 0x13d44c7435d8d9a 0xfb4385c9450d9b) (w 0x153c09484af1216 0x3461ae80d10ba2 0x196c0348a950315 0x1a60d28129013a)))))) (q (q (q (q (q (w 0xd3c04f83910321 0x200419b87471086 0x3a43ea87f50936 0x210406884b71092) (w 0xd762e881a518be 0x5bc15e81810169 0x16145f3808b1086 0x3a43ea835d020a)) (q (w 0x69406884b71092 0x1a63fa80690ba2 0x9344a282bd18b5 0x1a427182f109ea) (w 0x1ac5c887b5034a 0x209c1fe83e3080a 0x214c26e84b71092 0x34407487d50972))) (q (q (w 0x1260f180488eaf 0x196c04785d10fba 0x1fd4337812b12a6 0x1e1e27a8c3a8eff) (w 0x2dc178845900d1 0x1ac3c389450142 0x1f5403a87b5034a 0xfb403447c781d2)) (q (w 0x62c0a881650fba 0x16140d2806b0142 0x1f5403a87b50116 0x13d424d416581d2) (w 0xf4c3e38165128a 0x15640c541658eae 0x1a4094809d07da 0x6940b284910ba2)))) (q (q (q (w 0x1f5403580750f6a 0x1f720b2c0d101d2 0x1b5432d808f1942 0x2840c5819102a2) (w 0xaf432586cd128a 0xf8c42187b5096a 0x6540cd8199020a 0x59409f813b0806)) (q (w 0x3a43ea84dd0fea 0x12dc42484b910a6 0x2d5a0b2c82701a2 0xe9415c86d5011e) (w 0x62c0c8846b02a6 0x69433584a9094a 0x1ac05b43a58142 0x4142c2813b0116))) (q (q (w 0x2ebc36d4491834a 0x196e04580350953 0x5440a983ed0fba 0xe94248818b096a) (w 0x3a43ea87f50142 0x1b6e0d280d10d62 0x12460d284910315 0x1744129808f0f0d)) (q (w 0x1a34248809d013e 0x1b6c4a281550d9a 0x3a43ea87f5034a 0x59423b87b508da) (w 0x59606884b71092 0x83c2e38b2b18c5 0x27405087dd07e2 0x117c4a244918fea))))) (q (q (q (q (w 0xaf40d8808b0f0e 0x5942c2808101b6 0x1d5e12c83b08db7 0x66c1bb8a730e8e) (w 0x1fbe0cc88f08f8f 0x1fbc3da86db104d 0x317c42087c71086 0x213c4228105094e)) (q (w 0x12dc42480e90faa 0x2842ac46db81a2 0x2ea2acc191031a 0x5b40bb818505e2) (w 0x1b5415b808f06be 0x66c4218559070e 0x32da0b6c7f5032a 0x210c247808f18c2))) (q (q (w 0x21041c6877f0cde 0x1fd42ac836f154a 0x211450a806b104e 0x5b44e3813d00de) (w 0x36c36d87ef0f6a 0x1f5406884b71092 0x1ed40d2816501d2 0x34425b88490fde)) (q (w 0x31b20c2c0e90faa 0x11dc5c8840300aa 0xdbc4af876a85e3 0x1c3c0d2855908de) (w 0x402a80e30806 0x30c099884f108a 0x192c1d2870a81c7 0x100423683e3096a)))) (q (q (q (w 0x1ed40718c6d080a 0x4cc09881f505e2 0x21140b286db030a 0x1ac407487d50fea) (w 0x214c25b884909ba 0x212a071c0d10972 0x126c42683db170a 0x10041f184b50cce)) (q (w 0x28a4636802f080a 0x214c26e80db108a 0x38c28380d10972 0x1f540988133020a) (w 0x2c44224416581d2 0x694337846d07a6 0x15442084030802 0x1fd409981650212))) (q (q (w 0x137406d80e90faa 0x141c06884b910a6 0x126a0b2c0e30122 0x5bc0a887dd07ba) (w 0x1bc09e8195030b 0x36c07487d50096 0x59407180910a0e 0x27c24280ba85e3)) (q (w 0x210c0a9834f056e 0x6540cd816f02ee 0xe1e04887f5027a 0x27c3ee804904a5) (w 0x2fc05a8439013a 0x6940b781530566 0x12606080910fea 0x1ac0138a15104e)))))))) (q (q (q (q (q (q (w 0x141c0b282f1070e 0x38c07487d5108a 0x34425b884901b6 0x3a409f87d482cb) (w 0x141c0d2818485e3 0x38c1f785d10122 0x54c1598826830b 0x1740d280b50316)) (q (w 0x129c0c283f100c2 0x24420b80d10fea 0x12a405d418581c6 0x2740c58153090a) (w 0x69404887f50252 0x1ac03488268567 0x17441ae8105070e 0x212407487d50566))) (q (q (w 0x141c0b280d1096e 0x2e42034c18501c6 0x36c2a384e3150a 0x66403a847705e2) (w 0x3a43ea80690f6a 0x214c25b884909ba 0x13aa034c0d10972 0x126a071c95f11c2)) (q (w 0xf4c1fc816595ce 0x5ec5d7834e830b 0x6c43fa85d10122 0xace04e80ba82f7) (w 0x6c4048817b82f6 0xd7627182f18586 0x257c35e828319d9 0xddc3a3897d15ea)))) (q (q (q (w 0x2114420835d1086 0x10ac28687d5109e 0xe1e1a184ea86bb 0x17346598c7f0b0d) (w 0x212c0c2868e874b 0x89442a85f5074a 0xe1c1d9825b104e 0x138c2978529123a)) (q (w 0x1ed4236835d0a7a 0x38c1bc836f0f0a 0x128c2a7842b08de 0x212426e80690a1a) (w 0x34425c8853096e 0x211442780e90faa 0x337422440e39086 0x69404885f5175e))) (q (q (w 0x138c3fa84e510aa 0x61417880e2830b 0x1f543c287b509c6 0x1a42a780e90a1a) (w 0x34425b884908da 0x21540e6884281c7 0x38c2a185690336 0x212407487d5109e)) (q (w 0x153c28680d1096e 0xb0c0bd40e380d2 0x270a0bdc091090a 0x61615582b7069e) (w 0x66c271817b1085 0x38c2a2853f032a 0x14343c287b50a9e 0x34425b884900d2))))) (q (q (q (q (w 0x209a034c0e90faa 0x27c3ee80b50102 0x5dc0b7834f02a2 0x3e2068c5d10fea) (w 0x38e0348857096e 0x57c3fa818501a1 0x38c424806910ae 0x34607487d5032a)) (q (w 0x244045858502d9 0x57c2e8853101a2 0x1f540ca80e31092 0x1ed4034885701d2) (w 0x65407188490332 0x1f52068c0e90faa 0x1ed423683e30a02 0x72424185550386))) (q (q (w 0x3a425b851f0dc2 0x137403488570cc6 0xf7c24d40e38a2a 0x215c3318b4a81f3) (w 0x1b7c4ad415f80d2 0x215c3448945072a 0x209a0afc15f00d2 0x5b603180f781ee)) (q (w 0x5b425a806701ed 0x19e03488570cc6 0x1b7c41c85f9160d 0x215c33187f5104e) (w 0x3de20b83f100d2 0x209c50a80490f69 0x4f44e387ef00d6 0x211442083550272)))) (q (q (q (w 0x12d462f87d5020a 0x57c03385d101ee 0x215c068866301d2 0x14c4071884900d2) (w 0x126271806910ae 0x1c72033c25914e5 0x1a42e440d1870a 0x3de36988f481c7)) (q (w 0x1b24448829512fd 0x3dc42b415f8d06 0x2e1a0b6c85500d2 0x5ee25c8045075e) (w 0x215c25b86dd0c69 0x70e07184e300d2 0x121404880610171 0x1ac3da82c1096a))) (q (q (w 0x4fc5a98827020a 0x198c06d85d10272 0x21240cd806910ae 0x3a43ea841b0386) (w 0x73607180491086 0x17403085b30171 0x1a442b86631882 0x3a43ea8b910f6a)) (q (w 0x38c0bd885309ba 0x100214ac7f509c6 0xaae2af813d172e 0x1dac14a87dd0182) (w 0xf7422184391776 0x13940e6849b07a6 0x21140e188490336 0x1a442b8663109e)))))) (q (q (q (q (q (w 0x10ac07487d509ba 0x38c0bd88530836 0x210c0b687f509c6 0x26944a2416d8092) (w 0x1a442b81cd87da 0x215c3318c4102da 0x251214ac0e300d2 0xb044d281a516ae)) (q (w 0x1045c887b5104e 0x215c24d83d307c2 0x3a43ea816d00d2 0x38c0bd885309ba) (w 0x17442b587f509c6 0x57a14ac849052a 0xaac3b5415f8da6 0x1f741e980c11776))) (q (q (w 0x21142e880f90936 0x1a442b8663109e 0x1f5402488430336 0x5ec42984dd01d2) (w 0x1263fa84e301c6 0x12d2155c9351199 0x212c0248129039a 0x212427384e5052a)) (q (w 0x38c0af885502da 0x1a442b866309c6 0x15343e840498fea 0x70c36e8c370d12) (w 0x215c3318049096e 0x126071816d00d2 0x19ca071c12918a5 0x198c42984b90db2)))) (q (q (q (w 0x15e20b6c06910ae 0x21342b1828500fe 0x209c2e685c71096 0x4f403583f900ff) (w 0x1004035807e8387 0xc9c37c89d880ff 0x171c425884d061e 0x209c42788450b9a)) (q (w 0xfe409f80c30062 0x151c1f181c300fe 0x1b4c42a819b0c66 0x215c07487d50092) (w 0x70a03fc4dd00d2 0x12d4082813d07ee 0x215c331863300fe 0x1240cd854700d2))) (q (q (w 0x5b426e80e90faa 0x127c25286ce80ff 0x2c3c51b876682db 0x37c68241c38ac6) (w 0xcac133828c839b 0x37c014892c851b 0x12ac18d429593e2 0x171c10788ef0b5e)) (q (w 0x276c09d42b78cd2 0xf74046844885e3 0xc6e07782f8811b 0xcae30f86210aa9) (w 0x85e33483ef042d 0x161a096c12d1465 0x13244bd435d9966 0x1aec35c827d08ae))))) (q (q (q (q (w 0x10dc3488acd0756 0xd044b986791306 0x13b427c899a870f 0x9ec218871c874b) (w 0x2c0c1d983ad0d46 0xc7c5ca441b9602 0x194434586188893 0x127e5e08cb68907)) (q (w 0x240a251c5bd11f5 0x2fea057c285015e 0x1b742928023090e 0xeb44048195032e) (w 0x20444108bc1093e 0x5400d828b0ffa 0xeb2252c36f003e 0x198c67c44a98262))) (q (q (w 0x15142728a668957 0xc2226ec9ab0a86 0x1b3a275c307164e 0x13e633b8641185e) (w 0x8865a18abb0441 0xd0c1d5825b0d39 0x267c21889e28a03 0xa1c48c45159682)) (q (w 0x153e0a9818e8a9b 0x1b422acc5c31949 0xb6c0ad45698a42 0x6ce28181b282b7) (w 0x245a081c10303e1 0x19ac5a341f18256 0x9a6373826885b7 0x111a2bcc5331975)))) (q (q (q (w 0x116c05844478cce 0x11262ea84488163 0x61222dc5d716bd 0x37464741858376) (w 0x16ce1ba8a6e8b0b 0x26e22e4c50d19f9 0x40454345d19762 0x188656a89d88c33)) (q (w 0x1a82319c5b9146d 0x2b5420d4635963e 0x70e2dc81c28837 0x72a339c5bd1185) (w 0x1a2428c41cb8baa 0x179411245198dba 0x1a3e1cc8a748d07 0x1a3a350c3431265))) (q (q (w 0x12941cc468f8cca 0x14944c54399872a 0x1aee2de892e8a4b 0x33e1b380cf0c91) (w 0xd1411282611309 0x19ec264869e86cf 0x1b6e12b85768da3 0xc7e190831f060d)) (w 0x1b541a7808f02e5 0x147c61b43218722 0x6e18cc6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,548888),(5,32040223829836485148057604),(6,141574580498314734954767695205386313449491),(7,1805979735667294212),(8,2072757),(9,125358822563987),(11,119860593524869),(12,1121522765549191315),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(22,2951623180726640427013),(26,7674638256168252850309),(30,66498447197157976790220944),(31,17047003262),(33,8560329707622524969126),(34,14765719685),(36,12080357428),(47,55314924080981030422544519),(51,17613609744134922034277388468646780950),(52,12080635956),(56,136903694647348),(59,876598),(60,1040433780048076967),(63,77682081092876352958767156),(66,562985691240636452),(70,8707854109071897665669),(75,140204713033953),(76,311992928795593608199726792726),(81,609136625549358428175966994583),(85,121502544691217),(87,906210194384796718875747663942),(88,16711819471),(98,1459221260285812740),(103,2474706541639984282934696663859250),(104,18112881600840249774432616872984035360),(105,1491011),(106,15504023759),(107,441403896880578610),(108,77078097834466849771421902),(113,135254830080135),(114,52842978957345136779839813279340150800),(116,12080848948),(120,91813382119477),(123,17114833101),(124,125908846542981),(129,127558718234757),(135,554003234286264358),(136,572025878461669447),(138,563003284902903825),(141,136904634515662),(144,4990027413439234661082624713826367),(150,127005875388551),(160,1335320),(163,38387896273771601955930159),(171,14832746629),(172,1126021967399051451),(173,12550570131),(175,9408979023552426246306),(176,135254830006295),(178,990899672308719624),(179,127008694272207),(182,9408965508355161907390),(189,136904097628322),(191,1108009218089877654),(194,8117436684477937098892),(213,16711712921),(214,1144038011215790096),(215,468430992672546863),(217,139103322226833),(220,9187491980684071469263),(223,1013431426019229760),(224,68726724984891),(225,1349339381350536310497796526711815125044707332),(226,218259904036963),(227,213861857525859),(228,135255031529670),(229,864790092891242603),(230,14499438108649850052614),(234,127558718431395),(238,1049457473051074708),(239,1315106069726666756),(248,12953510066),(249,1153060607593250989),(250,468427692728123400),(251,1026919682631049348),(257,1324087980348203014),(258,1324114368627269638),(265,855784546259615879),(266,1044962122311065775),(267,1044962122311065735),(268,69826370871355),(269,572024230267854903),(270,37480611406061045989883948),(271,1035927981531652230),(272,2576140874392781205153698860638252),(273,1153045214162165920),(274,69827377856572),(275,1148544913740587177),(276,21104030009139818081447655068085469228),(278,126457663250599),(285,125909048344773),(288,1806001728584532012),(291,1148553159809441954),(294,58035080606268482583429145),(295,1148541614803321039),(296,454899300049461268),(297,102266259734690),(306,855784546461073558),(308,16980123810),(309,1044941227764793508),(313,1135037413527748749),(320,30239925592079),(322,544992186539229222),(325,12886237208),(326,105016045478050),(329,131404995559591),(330,247727118711201797),(331,16980148372),(335,98967322140813),(337,14698610836),(339,120960776052883),(341,77078245372370848803291298),(342,1153027619358523552),(343,837766849014022289),(345,7674638256168252833927),(347,8781690633207967834281),(348,106115355779234),(365,104465887019174),(366,544996034964398118),(375,29140346839060),(376,756683903913345044),(377,15089936610131060293671),(383,14765719705),(384,14496768093),(390,563017030409134125),(391,544992186538844167),(392,104465886920854),(394,135252682399922),(395,12282282131),(396,12148121733),(397,846776247694688403),(399,33539064520726),(400,66498041382293656504058001),(402,572024229798355023),(403,3837386693622905561120),(405,8818611144054810575064),(406,140200686092433),(407,9076667379610442629270),(408,2040040),(409,8191286718314249896071),(410,127008090022023),(421,37480611392548597437677612),(422,14496727109),(423,106115557081250),(424,1139516821281816738),(426,30238717452295),(427,139100905914530),(430,8707908163813708087502),(435,572025875844210733),(448,38085074315869460290175015),(449,38085074311363111413989420),(450,59927746158624),(451,38388006918186353922916405),(452,1148524020670759074),(453,292763115857379348),(457,9445881489758484709529),(459,105015642783906),(460,140200551833772),(461,140200551743650),(463,16980385813),(466,123709890871464),(471,1121518363878793348),(474,100617260703879),(481,80273342496835),(486,887298196832829572),(487,896305396087570564),(488,124804368744580),(492,1459221259950268420),(496,125358017388676),(500,12027745566500336549956),(504,126457663250566),(505,882786897335287840),(506,16980582569),(515,468418346275250193),(516,14563614787),(518,1031424932129874068),(520,571992890830938160),(522,15053020595190753755202),(524,923326993851793540),(525,2535529008627506978150144409042976),(526,7305658333200229924999),(527,932334193106534532),(529,69825297096763),(530,986377388634980484),(531,1499283),(532,119860593524899),(534,628945781760990156851004973196),(538,1639370194458026028),(544,1139535514053419196),(546,9445872504002122743953),(547,1040453574210109572),(548,4021678473083544305710),(550,468430992672677956),(554,4686022491057880162372),(557,4095636594410358423596),(559,7637821338010592051336),(563,140750441906321),(564,8523179470862012244102),(570,68723436593188),(574,1013429776953016372),(577,77078282310919730769502370),(582,213861052080146),(584,4036652651588958421321560961966132),(591,6014201571313411670041),(592,468430990658830343),(593,734156016614973540),(594,140200619008163),(596,2398355985746165424149),(597,17114603670),(607,140754602696892),(609,141304223498304),(610,1108009218089877639),(614,140204242903202),(615,32040076413527476763377691),(617,38387305766268418042265644),(620,1040457422635385037),(621,9335115478366401601705),(622,2535563673064706714421764238442528),(623,1148555359906676919),(624,1148557005885464738),(629,10847144912743133528070),(631,1153060607929049304),(632,172884213794315999364966709914395323392055),(636,631423777164660360175984369734),(640,563017027993190445),(645,1139532215585603648),(650,572025879132741702),(652,140203236532443),(658,1148544913673363618),(672,999919526551486606),(676,123709823778976),(677,3837386691972967055367),(678,572025878461538351),(679,999903583431557262),(680,32947139744644019507281964),(681,3837377684776531107872),(684,127008962322565),(686,1153045214162182304),(687,1787965337627672585),(690,127004935594119),(692,1843383),(700,1148531717184946326),(701,16980385940),(702,3984965149812410785837),(703,549703715124060718528118079633),(705,1148555359436914881),(706,29139474259987),(710,139103590449315),(721,7121289985950399873177),(722,135252682399907),(723,8191075029339883053191),(724,17614096554156082120614521895129235460),(727,1071984270166769830),(729,292764215503224854),(730,9261373541367915528358),(740,74354915340510592469336159),(744,74357424381439091349307540),(745,140203236565158),(750,68726725271643),(751,68726724976693),(752,9445872502353862181033),(753,4612122903329531928601),(757,1639370194458083372),(758,1639378441399271468),(766,1135037413527748780),(770,140204713033950),(771,1648378493358686254),(772,1648386740299874350),(775,9076843046387410395302),(780,8412706192895818137760),(781,1148555360443424943),(782,1139531664957227170),(784,14610384306913283522592),(785,17114833103),(786,9076834034239682494598),(787,131407076188294),(788,16980385925),(790,13503588686185123004494),(792,2435240462846508867604),(793,36573806527539157284364295),(794,2576175533086661015109635825705014),(801,13503588675189469765710),(802,563017579627978772),(813,62871005538427247334113413),(815,1148517422460141730),(823,999899734134243473),(824,69825498677327),(825,1135033558257049705),(833,130300651741244),(839,9445881505702342918306),(841,37782953708079925550268453),(842,68725986926624),(843,7047219239441146486809),(848,562985690569318417),(850,982955826990459509779267264535),(851,32040297616812779986280454),(852,2150170653798176453410861072367660),(853,32040039475003333070569493),(855,9445872497404247556256),(857,4685972948162437439538),(858,58337681351875366213795860),(861,8486484171888549372009),(863,1157565308007628978),(864,1148555359436914863),(867,129757876101316),(869,1153061708313116862),(870,16779034843),(872,68725852823612),(874,106115691282594),(875,105563250229302),(877,3984965149814423953453),(880,140202833805447),(881,141304223694912),(889,1751936540138848260),(890,869299193499615293),(891,1769950938648330244),(892,1787965337157812228),(893,67102135280663800927486102),(894,1751958533056086060),(895,1823994134176776196),(896,3318039),(897,1842008532686258180),(898,122060287697049),(899,16980385988),(905,3318037),(906,292766964148076561),(908,3252503),(909,1107986125795016852),(910,262470492037476332793191841836),(911,3219739),(914,3318049),(916,3219749),(917,3252517),(918,14765432985),(920,3252519),(921,30830043577577798159613956),(922,3350823),(923,1769972931565568044),(924,14352044320389790793794),(925,1783483730447679532),(926,14499618272979467206722),(927,1819512527466643500),(928,1842030525603495980),(931,4685909879624235933721),(932,3350833),(934,140750441808034),(936,3350845),(938,9408947493957323702462),(939,292768064733552672),(940,3350847),(941,103915996954786),(943,3318085),(945,3252551),(948,14942340130748496445506),(949,14610298737421724516418),(950,218259098591250),(951,219908366032914),(952,224306412544018),(953,3318097),(954,1843408),(955,77078245444448235057119399),(956,8560320698775277699221),(957,3318111),(958,32040076413534073967444034),(960,1747451633954234372),(962,53332622385169),(963,120407261872268),(964,454892702778163205),(965,80273342496875),(966,92368775725188),(967,1026900988382969956),(968,864771401797632064),(970,1134987379439861884),(976,1143994578694602878),(979,819735405523927094),(980,1035908187637710950),(981,684627416702812184),(983,1035947775090065607),(984,88255422209552704338296836),(990,1008886589873487968),(995,314468810091672001110385827862),(999,1153060606586691772),(1005,114905944997896),(1006,810728206269186100),(1011,14905541226988472623148),(1015,53327991848977),(1017,33539064520742),(1019,468430989786751023),(1025,1148517422661386385),(1026,2150098844208105591415719610859524),(1027,896315842521899142),(1029,77380661402821424854696098),(1030,125355265302633),(1031,126456119369862),(1032,17114833059),(1033,468418343120994309),(1034,981897982155816976),(1035,4058752127208975163439),(1036,1117012568181407864),(1037,9445746396616225054880),(1039,1026940576305102996),(1041,1153045214564819104),(1052,9408947485158948569250),(1059,8560329705973257527465),(1064,1026940575633998021),(1069,135802438254779),(1070,32989040254996),(1075,99517749117090),(1080,99516809379987),(1085,1148544911525945506),(1090,118759403888787),(1092,92369245610118),(1094,7674638247921580048519),(1095,53332421533776),(1097,9445881513402145570985),(1098,100617462030469),(1100,1116972980930379896),(1102,1144039658134380649),(1104,1026920778719633462),(1112,126459139006569),(1114,163422896224259102404061036553),(1119,104465886945415),(1124,9335115471767049961634),(1128,16912310364),(1132,139105000063164),(1133,139105000063037),(1134,1107989974220185750),(1136,69827377741886),(1138,2150187977402165231818591191613446),(1139,219908701577234),(1140,74357128729086765144678408),(1141,140202229752006),(1142,247607957346947703477347958790),(1143,1071984270166614182),(1145,34088551882774),(1147,140202632478870),(1148,2089113),(1150,1013428673683046536),(1151,563003834994483255),(1152,572024227247915055),(1153,495453140528439366),(1154,6494015111894663348244),(1155,32040076422541273222185026),(1156,140204712886460),(1157,138003609223303),(1159,563017029805154349),(1160,16980385985),(1161,17114259634),(1162,1139538264443338948),(1164,69827377872990),(1165,69827377872958),(1166,21103644601263457654040081686669410348),(1167,14905446628856175190060),(1168,572024229194113079),(1169,572025878461554743),(1170,1148545463832297670),(1171,140200685994045),(1172,17114562779),(1173,32038895677780574549164076),(1174,30240126828564),(1175,1035947774888738918),(1176,11953958589105986699334),(1177,292766964148019217),(1179,10256668958399333072914),(1180,65287455058441276850929701),(1181,10805051408),(1183,3320787768321882767364),(1184,468429890140667909),(1186,981897982156111924),(1187,16980312212),(1188,103366375415956),(1189,1153060607593390268),(1190,9445881522746249633954),(1191,9445746397716005191887),(1192,127556302217379),(1194,8781695141206178586793),(1198,571992890495336480),(1199,69825498669118),(1200,125909249401001),(1201,77380587521269540660576461),(1202,140200014921894),(1203,7010550965915685666961),(1206,123708011577506),(1208,10939973686),(1209,69827377725500),(1210,571992890495352870),(1211,572025878327337013),(1213,274854729019115366590001463342),(1216,122060287320199),(1217,563017030878896181),(1218,32989040255012),(1219,127008694272147),(1220,103912238432364),(1221,9408879932815751585954),(1222,2072795),(1224,126457663250575),(1225,9408902454111483855017),(1226,544991085618315332),(1227,34088551882790),(1228,130300517498972),(1229,119860593524904),(1230,140754602934447),(1231,69827377856604),(1232,571992890495377446),(1234,2089179),(1235,1148555905367113890),(1236,562985691106377760),(1237,53332622811168),(1238,67102135271651103980306574),(1239,83015275585544),(1240,15089733919008555704326),(1241,140750441922748),(1242,1139548160517742812),(1243,563017029805252677),(1245,314470321470415540720478142508),(1246,1031427681043259561),(1247,7231862348606625349765),(1248,1148545463832297679),(1250,572024229395554366),(1251,17593863946245),(1253,4538191810746502094868),(1255,4612172464368527114300),(1256,140754468945981),(1258,1139547059999326328),(1259,8707709976289488437393),(1261,92368640614409),(1262,1010196854899879905402200621122),(1264,436900845532217353),(1266,30240126844950),(1267,14496727133),(1268,108307264618504),(1269,1044961022799282309),(1270,990898033511268492),(1271,2576128490155799620174094440783916),(1273,106115624304816),(1274,13154820249),(1275,120958896832659),(1276,7674638263316085088398),(1277,563000534983155732),(1278,7674624745369370738828),(1279,139648782286864),(1280,999903581619470359),(1281,14765555733),(1282,88859885128367218314625030),(1283,1148553160883421371),(1284,468427692258304017),(1285,2435213424755130548228),(1286,990912327162527892),(1287,67623992074276),(1288,14496768148),(1289,109410601730128),(1290,2435204416456364179460),(1291,38085074455495893286748226),(1293,1482915),(1294,1153052362061488304),(1295,53332622442513),(1296,936844940499099784),(1298,1002768005627685544232784904196),(1299,1108009218089877702),(1300,2435204417556077133828),(1301,1116993323036344440),(1302,9372062950879570657340),(1303,495453140528439334),(1304,18112131092258351762118115267283402758),(1306,14647012062339038109700),(1308,2028404388097684947838993942331398),(1309,9408875429215721758854),(1310,9445746394416664912032),(1311,9445746397715938082976),(1312,14905446628856040955950),(1314,135255031529622),(1315,563000534983155748),(1316,1135032458745421929),(1318,69826370822199),(1319,124807187701924),(1320,124806717800596),(1321,127558852305022),(1323,144296838723706290810476723457673614475268),(1325,468430992873914404),(1326,125906229543045),(1327,1843381),(1329,999899734335553686),(1330,544750443514487765663128535094),(1332,2545947948336170573830),(1333,92368977051780),(1334,9445881518900173586611),(1339,17593863929873),(1340,562985691710447648),(1341,16980582616),(1342,436884902009765913),(1343,6494042131851214160008),(1344,1107975127054164031),(1345,140754468831420),(1349,102266461036706),(1350,108308875231240),(1351,14563606552),(1352,869298093987987519),(1353,6493974569610265067601),(1354,95669055668379),(1355,1134986279256858705),(1356,4685972947612547407904),(1358,981897982155882520),(1359,1482899),(1360,9150454357554480742416),(1361,32038674285319895036256262),(1362,34088551653395),(1363,1008926177124515936),(1364,1148554259388268664),(1366,262470492037476332790507159556),(1367,9335043388883439091857),(1368,69827377520690),(1369,88859885128368867582066694),(1370,136354408792184),(1371,981897982156210240),(1372,571992890495352854),(1373,69822679752751),(1375,1148524020469465248),(1376,6494033124651959435400),(1377,4058752127208773836847),(1378,1139532215585275928),(1379,74357129233535011038216324),(1380,7084198295981418356761),(1382,16912310332),(1383,837764099563708551),(1384,14765719573),(1385,1026941673937477792),(1386,8389484636),(1387,1108011966667079814),(1388,454899300049502253),(1389,118761148956822),(1390,68725651243067),(1391,1148555359906676926),(1392,136349576364152),(1393,69827176046639),(1394,572013781216305199),(1396,1153061705292939440),(1397,37480722203628425615786028),(1398,37480722203630075017445425),(1400,109408386940936),(1401,37480722217145821701881905),(1402,436884902143983641),(1404,58830852235300),(1406,1135007721545826428),(1407,13154820189),(1408,563000535318634528),(1409,68725651284027),(1412,140200686092464),(1413,126455112474729),(1414,468430992672219143),(1417,468430992672809039),(1418,9445881511203122577584),(1419,486445941273698372),(1420,37480611536681379444654146),(1421,563017029805056045),(1422,8191327234217752035463),(1423,8523702366),(1424,69825297129531),(1425,141295700901952),(1426,1040432131384615062),(1428,468430992873545735),(1430,572024229395554336),(1431,1148555359436914878),(1432,572025876515348512),(1434,7674638263316085088392),(1435,1044962122310951047),(1436,108312969494662),(1438,9297974246605583335548),(1439,1044961022799421613),(1440,57180846399558),(1441,1648378493358686257),(1442,14765555893),(1446,129757876101284),(1448,990891431005323365),(1449,35735805788177),(1450,99517077823622),(1451,932341890627543180),(1452,15503843473),(1454,269902968788186869195566759980),(1456,15101296788),(1457,490925348289396781),(1458,571992890025566240),(1459,9445746397716005118112),(1460,563000534513369133),(1461,9335065933273747808416),(1462,468429891281559557),(1463,12953510069),(1464,125358822293636),(1465,113809185407112),(1466,563009331411722260),(1467,144296838723706290810587421937615168020501),(1468,32038895686787773938122796),(1470,9445881518899099697314),(1471,9445881507354093748432),(1472,122408425186410819356295234),(1473,119688342092277903713206338),(1475,16711909524),(1476,9076870068535266394247),(1477,32039855007562595975053330),(1478,58829375463477),(1479,138000857333908),(1480,468427692124086289),(1481,1153027620096835729),(1484,106115020128404),(1487,2150098843603716468584700197396484),(1488,68726725247067),(1489,69520909288624140028280934),(1492,15436906723),(1494,8117490733720645304465),(1495,936844940499099788),(1496,135254427426966),(1497,6936754982421592703109),(1498,6493974569610130817159),(1499,140204444549336),(1500,436893149622231072),(1501,468427692862636064),(1502,1116971880478351369),(1503,6979870728),(1504,89618586804285),(1506,135255434182791),(1507,563007134804754509),(1508,53332488495121),(1509,1126035162276864178),(1510,130307430326404),(1511,1139536614974103716),(1513,9297920205609078169724),(1514,468430992874135631),(1515,571992890495377430),(1516,3837386691975785865248),(1517,468430991464718404),(1518,815247201072857241),(1519,463906499438460975),(1521,1013430876934512785),(1522,887312492832915590),(1523,436884899660742676),(1524,1130507972356915350),(1527,67074706038837),(1528,9261310487120478986302),(1529,139100905013300),(1530,52894268041190080233127940),(1531,35735805804561),(1532,32989308690452),(1534,8302034753247350751377),(1535,981897982156251268),(1536,16711925910),(1537,13745371906055),(1539,140754468831425),(1540,1580799754298769412),(1541,441397847553171511),(1542,562985691240636436),(1543,139104060448956),(1544,972883632652992660),(1545,1112516666678870180),(1546,1153061707440578750),(1547,1126023616800710810),(1548,562985691106394148),(1549,140754602811582),(1550,1121531562515169449),(1551,869291495843684413),(1552,571992890830938144),(1553,14497194132),(1555,7674768869354546274440),(1556,140204444344470),(1557,562985691710398496),(1558,9445804950007712161961),(1561,1153045214564909216),(1562,923334691372802184),(1563,135254830153863),(1564,16711925895),(1567,8560050449808729710601),(1569,16712007905),(1570,1139538264443338916),(1571,17614360195764928077432756408097587204),(1572,139103724937380),(1573,139104127328388),(1574,53332622712849),(1575,3910970979345934680080),(1576,1747423596542001168),(1578,2072729),(1579,2039977),(1580,468429893160902701),(1582,88255274473445787856699396),(1583,14899790007),(1585,70126220757663846895992982),(1586,37480611406061045989883941),(1587,37480611406062145702838309),(1588,468427692258238472),(1592,1035933475532513344),(1594,999919526551486614),(1595,2150098845719558045365482201071620),(1596,433311053604868139712348897324),(1597,14899667097),(1598,125355600846953),(1600,1144014372185055295),(1602,1035951067718557792),(1603,1035926878462746676),(1604,1035927977974374454),(1605,1026904286045216792),(1606,30225580753349873957486598),(1608,2150185501824687082370019671310342),(1609,139103053660328),(1610,16980312211),(1611,120960775921797),(1612,135252212474006),(1613,141304224088128),(1614,990895282853126277),(1615,14765629573),(1617,29139205824517),(1619,76473782489603824617488516),(1620,125358352932996),(1621,31435797993665150559920133),(1622,3578961118363446878225),(1624,67102393535080832861208718),(1625,125908712800453),(1626,8412706209390170570900),(1627,436884902144081945),(1630,3837283092687386517525),(1631,1747451636101980164),(1632,15101264068),(1633,65894058146399393546289284),(1634,1139532215585505332),(1635,108097937136992260),(1636,2213857015963320467462),(1637,7674566190327542120583),(1638,1035907085978312785),(1639,16779231395),(1640,139103254085696),(1641,633902075611559374769184178350),(1642,1139516821281841314),(1643,122106193731488467680346156),(1644,3837386693625053306912),(1645,495453140528062471),(1647,1026926276277772352),(1649,1035911485299957784),(1650,468412845562855429),(1652,108099036849946628),(1653,69825297080375),(1655,140204243116195),(1656,129757943210147),(1657,126457864577158),(1658,136902151053475),(1661,734116428223029268),(1663,16711712916),(1665,6936754982421592703121),(1668,74356059173766546995822742),(1673,15100747924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218a385c5cb1885 0x14840d9470f8cd6 0x12045b5892e8367 0x140c2ad898d0a06) (w 0x140e0d485210dca 0x2462088c4530221 0x2362229c451089e 0x13cc35d455b86ae)) (q (w 0x18dc22e85e10a0a 0x16dc2f784db0dce 0x117658582bf1162 0x2ebc15d839b1961) (w 0xa1c2d044db8176 0x314200450584fe 0x146c51f40c58806 0x1aee27e817a8bc3))) (q (q (w 0x1f2a3b3c56910d5 0x55460b477f80ea 0x1fee0cc87ca8fa3 0x28a3ffc6df1629) (w 0x199c29484b518be 0x52c4428bd28147 0x12ec0d1883d01f6 0x34c14a8c7681f7)) (q (w 0x1e945a1480185fa 0x8644e282050e6a 0x8661a583230fe6 0x246c19d89c50441) (w 0x86412c83770cf2 0x1f1c084880104b2 0x257455d82fd01a6 0x66c3a38377154a)))) (q (q (q (w 0x8862848b448433 0x5b2191c5b9162d 0x26ec0a3416d8526 0x1fd412342938ac6) (w 0x14c403488570cc6 0x1e92123c06910ae 0xfc451342f385e6 0x20be1ee849c8e6b)) (q (w 0x28f2157c2bb055d 0xebc5b848418352 0x22162e58bb6875f 0x1c2443c55f0279) (w 0xe1411240718972 0x267c224869e9123 0x23c4fe44498cf2 0x233603488569153))) (q (q (w 0x116a2abc4870aad 0x108e33889730846 0x1b3a46cc0e90fa9 0x11bc2a248df97d2) (w 0x1f7604e87dc91c7 0x150a20dc41b0a8d 0x12440c848f18092 0x317c4138427034a)) (q (w 0x1a442b83a10256 0x2f243da88f10a1a 0x212446c819b0092 0x57c3118cc48923) (w 0x23d61f181c891b3 0xec413c827d0b41 0x15a424848fb8a0a 0x17fc0fc88de8923))))) (q (q (q (q (w 0x237e332859b0b3e 0x139c29f84310d35 0x5b6329816c8a7f 0x124624882471085) (w 0x1bf2486cb811231 0x2cd4129491786ea 0x210c0cd88f0926b 0x212407487d5048e)) (q (w 0x198c3fa88d891e3 0x23c4286806910ae 0x131c283894491b3 0x136c4fb87dc927b) (w 0x24f44a28091011a 0x143403488570fea 0xcdc2ee85e5098e 0x136e47886d1034a))) (q (q (w 0x184431d807f0c71 0x285c2ee85e509b6 0x11c423b87b50582 0x215c4138845109e) (w 0x113c236850d00d2 0x236442a88f1049a 0x212442180490faa 0x1ffa03fc0e9048e)) (q (w 0x1fa074c2bf0b8e 0x23d44814097812e 0x321c331807f0a3e 0x1c6426807110a6) (w 0x147c36e87f51015 0x87a123c66300fe 0x8c411c821f80b6 0x93615a85cd03ca)))) (q (q (q (w 0x91c12680711095 0x184c2ff88270922 0x1794024869a80e3 0x1a24545847d0c76) (w 0x198c36286770d16 0x1c404b88550a3e 0x209c03f87f50dba 0x149442b4049919a)) (q (w 0x1fd4413804900d2 0x424601404980fe 0x1c6232899080d3 0x26da03fc52316cd) (w 0x3bc59e40978866 0x9360838a56848f 0x2cfa23ec67f0c59 0xca2248c5670b82))) (q (q (w 0xb3634082cd06f6 0x136e527877905f5 0x512291c6e512c5 0x61453f45258976) (w 0x13d45064779869e 0x58c4b3834e8f6b 0x115c5ae4163834a 0xd3a3eac8e10d72)) (q (w 0x102444b47dd8722 0x1ffe26c8ab68feb 0xa9e15380450f21 0x1f42156c2ad0e99) (w 0x1fdc144451b8a36 0xdf4140860303fa 0xa2614a8a348503 0x30ca3a6c33d15b9)))))) (q (q (q (q (q (w 0x9fc63241bd837a 0x1f461848307063e 0x311a2dac5b50d9d 0xb1c479830904fe) (w 0x202e5f284988fef 0x209e02d80590621 0xbb2421cb6f0091 0x21161a2822504c2)) (q (w 0x25ca424c0fb0fd5 0x8a2425c8e1183e 0x37c2d4422989ce 0xba406e88ec8b53) (w 0x14ae2958c74909b 0x12d2427c3430e81 0xcc2429c3eb0a5e 0x1d6c0bb45c58b8a))) (q (q (w 0x18341f585ae90ab 0x215e080871a8c1b 0xc6a466c4270f19 0x4045cc431b85aa) (w 0x55c41748d98092 0x5e40ba482f802e 0x256283809502ee 0x6420bac37114f1)) (q (w 0x135419441798362 0x23b622b845b12f6 0x2b6a405c80b0091 0xe8c0c748f18232) (w 0x1d6c681418f813e 0x5440c783a38cbe 0x1b041d1418f81d6 0x1b121d1c68902aa)))) (q (q (q (w 0x1c2404d48f58a66 0x5860b0813c8137 0x122384c75b0091 0x404024493d8022) (w 0xcfc55d86a69287 0x25d41d6833912ba 0x2516163819b06ee 0x33aa342c6851795)) (q (w 0x14a455349539706 0x69c37682ac92af 0x27bc51a88f28ddb 0x1bb63f886ec92b3) (w 0x65409f80751275 0xd04610495b874e 0x32fa4b3c19b12c7 0x2d8c34e49698e72))) (q (q (w 0x3bc438496b868a 0x48c094879081df 0x245e1b8891690e3 0xd2a4b7c65d144d) (w 0x4643e94979863e 0x1ecc4ed8c6892fb 0x566294815892ff 0x1224c7c9db0279)) (q (w 0x149c4cd435b86b6 0x268e5c887b29323 0x30424dbccb30929 0x19dc4cc49b98232) (w 0x6ec1618c269333 0x272657f80489387 0x69c3f886df0559 0x3d429242ad907e))))) (q (q (q (q (w 0x1cc06f813a939b 0x2766091878c93a7 0x277e1df8cd50775 0xd1c4708b810e9d) (w 0x27bc31a474f89a6 0x3fc3c349e391c2 0x121404e899b0f1a 0xaec5ab80bf016a)) (q (w 0x694414866f011e 0x157c4ed8a350182 0x4fc09c806b00e6 0x20b45c1850d0fe2) (w 0x35463e49f1906e 0x200402449fd9616 0x1f1c0088abb0212 0x32044ae8aa50e8e))) (q (q (w 0x1ac441b882d1052 0x196a3e3c82b0336 0x694337878d048a 0x11944bf87f1084e) (w 0x317c1f183ed08b2 0xd4044465b8a5e 0x1746794801817a 0x1c404789f9016a)) (q (w 0x1c46798800816b 0x1b540aa8188941b 0x19405e84850f5e 0x6ec05a8a0d00ba) (w 0x1fc4038897f0586 0x108a506c3e3025e 0x143c4af8919050e 0x1e342838c9c8847)))) (q (q (q (w 0x6340aa84271336 0xdbc4f788290256 0x6c41568837105a 0x1e340ab8c9c9433) (w 0xd1c4cb8829084e 0x25ec11f8283066e 0xe9c1f78a191236 0x1d4419b897f0362)) (q (w 0x108c4f1850d082a 0x98c41688370b22 0x19c428a899f12e6 0xfac50683e3055a) (w 0xe444ef4347941a 0x324c64d86ae8847 0x6c41a3883d07d6 0x28344bf83a70fe2))) (q (q (w 0x6c4211434787c6 0xe9c3f88c9b0c3a 0xf8c41e84e312fe 0x1e743164423868e) (w 0x1abe23785370e7a 0x1d4664e89f70f19 0x1f7404589d902c5 0x6ec3f887510ef2)) (q (w 0xfbc357840300d6 0x2d04211867909ca 0x16444bf834709c6 0x20dc41682ad141a) (w 0x1d24072434787c6 0x139420a897b0eb2 0xd5c3ad883d0092 0x11b42378801013e))))))) (q (q (q (q (q (q (w 0x1fc441b882d0a8a 0xa6c19b81a5015a 0x22443f340e584f6 0x285c58c87690847) (w 0x30d44cd46af8992 0x1abc288883f134a 0x39429b840300d6 0xcdc1d98cb70536)) (q (w 0x20dc41681a50ea2 0x25fc2c8819b025e 0x20ac1f18b4109c6 0x3961f783eb068e) (w 0x3e41ee87871969 0x6940ab808b0936 0x2884157893482af 0x1fc43c6808902b6))) (q (q (w 0xfac1f78157034a 0x3fc535408988da 0x25fc09783ef0112 0x66c072854707c6) (w 0x2642044c3471056 0x1fc4311815f01ee 0xe6c41f40e58cc6 0x90c53181910f8e)) (q (w 0x6944a38aaf094e 0x56e1a387f10a12 0x28d40648ab318b9 0x1cec37f87270e5e) (w 0xce452086fd0e6e 0x18c447d807300de 0x36c09f81390716 0x20b4008815b0092)))) (q (q (q (w 0x20d4038819b106e 0xd1c415897f0112 0x46286883d07c6 0x266c1b784610a9d) (w 0xa6c157809115ea 0x6944c680bd016e 0x22403887f100d6 0x11b441e83e312fe)) (q (w 0x20ac0cd80110a8a 0xf4c50140b7868e 0x138c05b8401027e 0x66c1f180110a86) (w 0xf62008c3471056 0x1ce4381875d1652 0x2de2a184e5082a 0x17743cd8b290869))) (q (q (w 0x188438e87410df2 0x2dc29b8b031602 0x7d423780310186 0x1004201813f027a) (w 0x17aa05bc19b11f6 0x13442ee879b001a 0x11c438e87410abe 0x2c0c580862108de)) (q (w 0x326099819b0a8e 0x2d141b785e30091 0x12740d284a70322 0x138c29b83fd07a6) (w 0x25fc03880db0192 0x4405b819b11f6 0xd1c4158089106a 0x1434416883707c6))))) (q (q (q (q (w 0xec414d80b48193 0x64441f836f0736 0x1fc45a081a513e2 0xf8c4bf808900e2) (w 0x32409c81050a1a 0x4ce1a3882b0336 0x17743cd8ab30bd5 0x1c743a08731146a)) (q (w 0x2c04310846f08e2 0x4e409985471606 0x1cc0cd88fb0192 0x20d400880b700de) (w 0xf8c1a3882b0112 0xe0a064c82d106e 0xc741a189e3123e 0xa6c15783b315ea))) (q (q (w 0x11bc3b481a5017a 0x15144d584e508da 0x2dc03580c90a86 0x20b44bf801111f6) (w 0x66c1f187f1106e 0x1c441a83471056 0x172c13940118112 0xabc31e863b0172)) (q (w 0xd0450789828113 0x2e64448d12816f 0x122064c0f50fa5 0xd044a1413394be) (w 0x14740dc415b9056 0x9ce24085228373 0x99221ac53116f9 0xdbc17482c5045a)))) (q (q (q (w 0x20a409584b3075a 0x197420b85c510ba 0x1bb4415883d0682 0x8b625c8c2301b6) (w 0x308c116819b0191 0x326376882b0972 0x12e402481011845 0x3cc02440c98192)) (q (w 0x8b61a089fa81e7 0x2ec4132c5291335 0x122230c65d1802 0x4ac5aa882912c6) (w 0x20ac0cd84610252 0x27ec02444618dda 0x5ec61c84e316aa 0x56c06d87f10a62))) (q (q (w 0x1f4c230883f0dda 0x56e41e80f50192 0x5760c9815d0321 0x17420adc4b902b5) (w 0x66c3e981190982 0x1bb441585c5032a 0x149c06c417b8cba 0x22141d740d98842)) (q (w 0x1b120c9c4b90fe2 0x263c36c80890d16 0x414058817b0fe2 0x64c01d846508c6) (w 0x266c614852d11d6 0x197425c8cff01b2 0x25f42e280c902b6 0x171406c899b1852)))))) (q (q (q (q (q (w 0x22625c865d0192 0x12419b81dd0ce9 0x1c14414896312e6 0x12e432e86ed1056) (w 0x266a058cb8709c6 0x77626b81938a5e 0x3240bd883d0162 0x22441f815b170e)) (q (w 0x1045b9898e8113 0x414091878d0076 0x7746008c390236 0x5ec2e280890fa6) (w 0x56c5c38cff0192 0x2c616a80488113 0x306a064c4e50a85 0x215208dc36f0db2))) (q (q (w 0x2743c641018202 0x99c13889f9011a 0x5440a9834f06da 0x1fc40b78177155e) (w 0xa340c4408d8122 0x164157815302e6 0x1e3404e8ccb0176 0x2ebc04680ff01da)) (q (w 0x283a046c0910fe2 0xe141d9898304ae 0xd94024415b867e 0x6260f6804882f7) (w 0x1220eec1e10091 0xc6402441e185ee 0x99e46e804883db 0x122138c2f50091)))) (q (q (q (w 0xbe402442af86b2 0xbd617d804885ab 0x12207ec0fd0091 0x39c02440eb81d6) (w 0x79e0f3804881cf 0x122168c2d10091 0xd4c02442d385a6 0x7a60f4804885ef)) (q (w 0x7da0f7c1ef0091 0xda402441f785be 0xbee38d804885f3 0x12218cc9f50091) (w 0x2a7c024435394a2 0xd965a2804886b3 0x1221b4cad30091 0x4c024436d9292))) (q (q (w 0xebe43380488027 0x122230cba30091 0x1034024446594ba 0x12763968048881b) (w 0x122259c8030091 0x225402444d1900e 0x14de59280488a47 0x1222a7c65f0091)) (q (w 0x2f7402445cb937a 0x186630c80488ba3 0x122081c1030091 0x2d4402446219436) (w 0xa7e16f829e8cbf 0x1220e5c2df0395 0x2e3c02440fb81f6 0x88611080488ceb))))) (q (q (q (q (w 0x122357c8490091 0x215c02442a7854e 0x136e26d80488db3 0x12218dc31b0091) (w 0x12440244247848e 0x63e0c780488923 0x1221d1c3a30091 0x40402440ef81de)) (q (w 0x23616f808c8093 0x1ae44708457120d 0x1ddc2d741018cf2 0x270430b89550ca2) (w 0x195a16fc3eb0a5a 0xb5232bc68b05a6 0x26da345c2d305ee 0x198c25a46ed896e))) (q (q (w 0x1c6e19d884e8e0b 0x1b6a396c1a91045 0x27bc48d46db84b6 0x1a2429386c48e93) (w 0x312c38346c58cc6 0x22b23accc0f0c52 0x1f3c5ff475b8ece 0xd4437484ef1036)) (q (w 0x1c1c27d8629036a 0x15a43fc8859096e 0xde41be875b19a2 0xbf436b41b584ee) (w 0x3fc494882e8dd3 0x59c3fe84fd088e 0x1ff4223475d896e 0x1bc3ed4767896e)))) (q (q (q (w 0xdf41bd86a70eea 0xd9c2df88f313ca 0x18a42ac887f10ea 0x164443c88590ece) (w 0x7241f18a45020a 0x22042e2887d0cce 0x199c52286e90eba 0x16fc3ff88748dd3)) (q (w 0x20aa3aec5c510fa 0x30dc0df82a70dd2 0x199c25b81670a42 0xa9e32781e0837f) (w 0x9143e48aa11581 0x28e419f86a68dd3 0x2f5c4bc4767991a 0x17aa3bbc377075a))) (q (q (w 0xd0434f8983086e 0x1f6e5c084dc8f9f 0x1e023fccb2d0e39 0xa1c4cb4781922e) (w 0x24b443542838506 0x1fee3fd87ea8fff 0x11ac50380a904a5 0x163a299c6110a66)) (q (w 0x2562400c5f303de 0x14445c18539052a 0x1d52401c2fd01a6 0x37437c464d8c9a) (w 0x108e21183ac8eab 0x31f44fe84d91335 0x260447e48079616 0x12dc29081190172)))))))) (q (q (q (q (q (q (q (w 0x125c0668ac68173 0x5fc2628517008a 0x27f44038667074a 0x33625b87f11616) (w 0x4e417881950aad 0x5fe08284b715a2 0x5fa178c47b0ee9 0x1f4c29082f1074a)) (q (w 0x11b45fe417f8172 0xf4c20083fd13b6 0x12bc1f184fd092a 0x2e43e980cd096e) (w 0x305205cc52102fe 0x14438140cd8dba 0x5ec0c482d482ff 0x7be0f782d48313))) (q (q (w 0xbc6259808b16ad 0x23628384850119 0xa541508a3517ed 0x1d0c39d819b0706) (w 0x20b441b827b0dfa 0x56c2f183410766 0xab441588310336 0x12c40b68310874b)) (q (w 0x14c4095891318be 0x20ac33183711052 0x1f4c2f183a506de 0x20fc156882b11f2) (w 0x1fe20b6c0b91062 0x139c272825b1662 0x260c0cd89010766 0x96e33c834112e6)))) (q (q (q (w 0x184038808f08d1 0x1bec06d819102ee 0x14344f881a7096a 0x20a448c866b0256) (w 0x20dc1b789ef050e 0x139427384e3105a 0x1863f88277069e 0x16fc414834718bd)) (q (w 0x23843ea850d1006 0x139c20a874100c2 0x13944168679165a 0x12c4664287906e) (w 0x374419870301f2 0x17a441480db01be 0x10541438367108a 0x1a7c27184e709ca))) (q (q (w 0x20b412d882b044a 0x20c433c8b2d106e 0xd1a143c16d0172 0xb8c62f80cf0b7e) (w 0x27c435586031052 0x238435c850d1006 0x2cb4416883700c2 0x266a030c3450cf2)) (q (w 0x1ed441a808d16b2 0x16fc14987b301b6 0x17ac23b89f1034e 0x1844cf85470a86) (w 0x20dc39c871d0f26 0x20c433c8b2d105a 0x1861a283370172 0x182067c50f0191))))) (q (q (q (q (w 0x20ac14380cf0d2a 0x2e4418816d04b6 0x5ca030c837105a 0x2d3427a8155053e) (w 0x23ca0b9cb0b100e 0x317c09a88291522 0xb0c0b98347080a 0x267c2f285e71066)) (q (w 0x139c23880970a1a 0x96c41586790a7e 0x65441b882d02da 0x2e441881990f66) (w 0x2e042a6895e82e7 0x1e4c3cc8b5d0dfa 0xa1e34c85eb0ce2 0xdbc22582650321))) (q (q (w 0x23844f18129013a 0x138c27285390ea2 0x2e4418882d106e 0x212a132c337032a) (w 0x6643d982c3032a 0x1ae2149c0b91062 0x20a44f7829f8506 0x14342878c5f0e3a)) (q (w 0x23413286710526 0x65433c882d106e 0xd1c1a281990f66 0x267a149c0b91062) (w 0x16fc046828704ca 0xcdc1a281730526 0x20b40b6825b1056 0x6643d98195106e)))) (q (q (q (w 0x5ce05c883100c2 0x11aa0c9c5290325 0x201c050847f068e 0x64c05c88311336) (w 0x9940aa857e84cb 0xdbc04682c30326 0x14e448c88e10bfe 0x6643d981730d3e)) (q (w 0x19e43f88061032a 0x20c40b6825b1056 0x18641b882d0172 0x5ce0d383210afd) (w 0x266c403865b1051 0x5cc0a68155059a 0x2e4418808d0326 0x69c3f8831d0572))) (q (q (w 0x5b419e87850f66 0x77a046c0b91062 0x2e0c355872b0d26 0x139c06f808d0a22) (w 0x11d434f82e909c6 0x8f419e81c10592 0x20dc12d882b00c2 0x19e405c8831105a)) (q (w 0x12ec180406182da 0x1002046c0610fa6 0x50c1f1806b069a 0x266c403811911e2) (w 0x6dc24b850709ea 0x23434f83411056 0x1843e984bb01ea 0x1b62030c16d0cf2)))))) (q (q (q (q (q (w 0x2ce2046c66b023e 0x24842868b1d06b2 0x19e44b9833705aa 0x68c3278663107e) (w 0x23441481191762 0xc0418c82a31336 0x18407984bb1846 0x12ec07989b91056)) (q (w 0x1654303408d80c2 0x1e8c11f87f311fe 0x2e0c5c0874f0eda 0x19c441685470862) (w 0x23844af891b154a 0x1a7c41b826309a6 0x141c5d6411f8cf2 0x6643d982650287))) (q (q (w 0x134c48d85ff023e 0x20dc4cf869f04c6 0x69c3da8679074e 0xd6c15688431052) (w 0x20c404687d31286 0x1b5208fc0610172 0x12d40c8864f03de 0x64c09483ed014e)) (q (w 0x1042218cb30f1a 0x138c0bb83650c32 0x69c1ac87b5023e 0x1843f8894306b6) (w 0x94c13b871a814f 0x1da40a9826d0846 0x139c0b88177082a 0x2bd208fc0cf09c6)))) (q (q (q (w 0x10c438e837915c6 0x47c4cf8547121e 0x20dc33c8b31019e 0x47e0cd882d0fe2) (w 0x11dc23580a10f65 0x1844008854708da 0x2e4418819b100e 0xcca0a6c99b0326)) (q (w 0x9b459c839b0252 0x534271817706ca 0x1fc417a811f107e 0x2343e980b91062) (w 0xd644a180a71056 0x266c225819300c2 0x14cc23f898e823f 0x64424b8105094e))) (q (q (w 0x198c0a6839b09c6 0x20c4415819b0fe2 0x2a40c989430172 0x13943b440a99336) (w 0x20fc4b9842309ce 0xcdc0bd87090152 0x20dc4cd844b023e 0x66c030882d0fe2)) (q (w 0x2343e980a71056 0x268a054c0b91062 0xecc052829b0176 0x31f43c68049066e) (w 0xf74221843906d2 0x141c1b283d307b6 0x20ac0cd87f10152 0x20c404687d3014e))))) (q (q (q (q (w 0x12603083590172 0xd941e988071721 0x1ecc05580b91062 0x66c0308049034a) (w 0x2343e980a71056 0x28a024c0b91062 0xffc2db8b0b07c6 0x1ecc4ed8b9108ee)) (q (w 0x169a051c0b91062 0x6940ab878d0252 0x1b341e986510146 0x13d429481550936) (w 0x1f4c1ac80490842 0x1260308943011a 0x12441e850901c9 0xd8c0dd8c9c80c3))) (q (q (w 0x317c3e3408d8a12 0x2e443d9808d0326 0x31f41e983dd0022 0x20c407f80f90936) (w 0x31543e985090172 0x18441f8049107a 0x17d415d88c8811b 0x24423680bb175e)) (q (w 0x317c28681930a8a 0x1e34403809d0022 0x1fc4213898d034a 0x1f4c0cd808d0a12) (w 0x20c4024883d18aa 0x1f1c41840118172 0x20f462a87d30172 0x186030883f0092)))) (q (q (q (w 0x2634286880711d1 0x276c335819b0f0a 0x12441e8c550fa6 0x18400887b308ee) (w 0x4605c8831074e 0x1fc400882691055 0x29ea008c049107a 0x4441d80498972)) (q (w 0x20c43f886ba80c3 0x184008883b0112 0x18404488310a42 0x2fe2008c0111076) (w 0x1a2428d40618672 0x23612b89848113 0x12f44b784c507e1 0x1d5c1d640a38cba))) (q (q (w 0x2b8c13c810e814b 0x171421080a2814f 0x2a6301891a8147 0xc7c18581fb1255) (w 0x14c47940ab8212 0x9ec6484053932e 0x2e60cd8cb70766 0x15f2072c4550ed5)) (q (w 0x13fc4a5411f84c6 0x5b61528010829b 0x5c60e981cf05a9 0x23920b9c4811081) (w 0x5de16380070186 0x420c9c6630869 0xa7a0e0c5b7166e 0x3fc0ab41ef86fa))))))) (q (q (q (q (q (q (w 0xed409287aa82af 0x9964a1836c83f7 0x7ea136c40d0021 0x7ee16885370a46) (w 0x12620f2c1e50021 0x25840084037806e 0x173400842878ace 0xa7e28a8b808527)) (q (w 0x1a7c19b834104c9 0x99633c838d0fb2 0x8a4151c1330fbd 0x1f6400283410676) (w 0x10dc29c877c854b 0x132415283ad044a 0x246c280860104ca 0xdbc3f2800511c2))) (q (q (w 0x99633c838d0fb2 0x141c381fb0021 0xdbc13287e30fb2 0x172c00841fb871a) (w 0x7ec1d087ec84cb 0x83e107801083f7 0xa9628f898b0021 0x10141fe802702fd)) (q (w 0xab61bb838682ff 0x1bca15cc49100f1 0x335a171c1070212 0x282a180c37d06ce) (w 0x171c008430b80aa 0x1c6c5718b64863f 0x33c3b484150846 0xc8633c819d022a)))) (q (q (q (w 0x42199c1e70021 0x77400842398472 0x1f603e8010868f 0x421a6c5cf0021) (w 0x7a400842118422 0x39c05881e083d3 0xdb619b85a281cf 0x42117c22f0021)) (q (w 0x2f243e4420b8416 0x12cc59a854e874b 0x307400843ff9442 0xe4e1c980108843) (w 0x13042e281130031 0x8d611a80108033 0x14b44e086510b05 0x171c21e8aa70847))) (q (q (w 0x202443d889301d2 0x4430586df0d8a 0xdd41b88b9e81d3 0x1e44cb830904aa) (w 0x75c118802f03f2 0xb1c1a08c1910ba 0x28d45fb87be80f3 0x16fc4c98b6d090a)) (q (w 0x2a9c45185e50e76 0x258434e825507c6 0x1a2424185ab1382 0xdc4597864d0cee) (w 0x220c453836f06ea 0x281c54585c51156 0x21cc2e38605115a 0x182c330853101d2))))) (q (q (q (q (w 0x10d647c87df1012 0x26fc1d18c3510a1 0x79e0f380fd0102 0x2d642b287bd0ab2) (w 0x6540cb87bf06b2 0x281c5458435075a 0x198429880e910e6 0x23e43ef88090c16)) (q (w 0x15940f387bc8747 0x281c5458b59034a 0xd64404860b0cc2 0xf8c352873a83cf) (w 0x2fdc1d88161053a 0x79c3df819700ea 0x220c45388a30b7e 0x1f7c2e288ab0cc2))) (q (q (w 0xe8c1a1833b11f2 0x14c43058605115a 0x174a0f3c0e910e6 0x14c450381e70572) (w 0xb520f3c60b0cc2 0x2e240ee87bd01fa 0x2cbc32686530906 0xcdc1ac81e706de)) (q (w 0x23e43ef80790746 0x18144568a071516 0x182c4418809114e 0x171c07488730cc2) (w 0xe6203cc85f0a62 0xadc55386c3185a 0x171c16f860b0a4e 0x194430584df00f2)))) (q (q (q (w 0x1e60088079044e 0x255a0eec4d105a9 0xe241de41e78a5e 0x115c22d42278dbe) (w 0xae60178ce8856f 0xcee47982df80a6 0x169418982070e11 0xed4008434385a2)) (q (w 0x3cc0ca85248713 0xb441c44117822e 0x2ce409382128713 0x109c24d82a7073a) (w 0x13f44a18621075e 0xd0c008412785a2 0x18841d78271073a 0x49e09382d11286))) (q (q (w 0x84e3d6819b0f7d 0x6760cb819d0fbd 0x1eac02fc2bb00bd 0x17c3de434385a2) (w 0x7b404783430336 0xd6464c8267072e 0x654168866b0256 0x45c093819d0426)) (q (w 0x45e106801080bf 0x144a093c8bf0021 0x25c191420d8816 0xf3c62f42678bce) (w 0x536372814c8687 0x10a21cbc5cd1229 0x101a1cec5170a3a 0x2f8c2aa802308da)))))) (q (q (q (q (q (w 0x138c5e087910dde 0x33c42f2869b044a 0xf341e9839d096e 0x16f43d083db0cf2) (w 0xe8e38588990f52 0x32cc51d84a50199 0xf3433184b719de 0x16b4271832a819b)) (q (w 0x1e841d1899f0cce 0x1794622879503a2 0xe7459c83d10b12 0x7561e681d5096e) (w 0xf340e885d30199 0xa4c1e6814103aa 0x75636e8b7e819b 0x3360668ca90ee9))) (q (q (w 0x2a0a195c2330021 0x1ff40cd83b3066e 0x3343de829b057e 0x105c669439d879a) (w 0x9241ce83e11952 0xf343d483230bca 0x1bf2124c78f07a6 0x2bac3c9850f1642)) (q (w 0x10dc2a3439d8bda 0xc9c5ec839d0862 0x92437387fd0336 0x9842b183c30f16) (w 0xf4c3d4832314b6 0x1e843c783cd1042 0x204400880cd0f7a 0x1112124c3cd1042)))) (q (q (q (w 0xe8e37382c3063e 0x1ae44af8ae312f5 0xe8c3fe8a8115ea 0x2e4422a842b0046) (w 0x199c66783e10cee 0xf0c3c582490b22 0x1ef440887a107a6 0x20341e68821019a)) (q (w 0x30fc2004249879a 0x2e441f180230022 0x2ce41e983d10b62 0x3343de83cd03a2) (w 0x2034333831f0747 0x41456b43af879a 0xed606d8493120a 0x5bc0c381810969))) (q (q (w 0xf340dd80bb076a 0x105c1f88443087e 0x1b4406440bb8582 0xa843a2873d0193) (w 0x66c1938bc10766 0x41c01787028303 0x33c09e813f082a 0x14f429d884a819f)) (q (w 0x100420283e7019e 0x1e840d880bf00d6 0x2ec33586630f4e 0xf0c3c581810f22) (w 0x179c52d8261079a 0x158c2268ca9162e 0x8c16083e10886 0x1e3c3d483d31722))))) (q (q (q (q (w 0xebc00880cd0f7a 0x2ee1e68249101a 0x207405fcc570021 0xf340a083cd0176) (w 0x2f0413587908177 0x1e540e88011044a 0x17941e88b39188a 0x16dc05d83cd19e2)) (q (w 0x2ec2b584a2819f 0xeb20c0c3cd019e 0x1ff40cd8bc10236 0x33bc659801112a2) (w 0x5040c0881d0cb2 0x31143ca80cf104a 0xf3459c83d10b6e 0x33e05d80cd0f7a))) (q (q (w 0x46e4108bcf0021 0x33c2e086670745 0x128438141818176 0xb5406e80df0abe) (w 0x139419b84150ed6 0xc944cf822509ce 0x1e420c3c0db0cf2 0xf3419b8bc1065a)) (q (w 0x14f4586813c8377 0x1dac0bf87030abe 0x113427384e5082a 0x6ec34e86410d46) (w 0x2e4401180dd01be 0x1ea42f28187104a 0x1ef406781410302 0xf4c59c81d3019a)))) (q (q (q (w 0x9261e6878b0786 0x1e9c03583030279 0x442ce840d0466 0x29f40d7829b0c12) (w 0x1ff43d1819b093e 0x1904226835b0ed2 0x1a8c34e84e709ca 0x61c12482d5066e)) (q (w 0x7440e985e50b02 0x5040c087a901b6 0x3343de80bb019e 0xf0c1e98b39079a) (w 0xa4c67841818f16 0xf3405d8181030f 0x267c2f281868303 0x8c4fd81bb0f42))) (q (q (w 0x33c05d83cd1722 0x61e06687bd07a6 0x1ac09f853d0809 0x442e682c10466) (w 0x8c0e88b39030e 0x33c05d83cd1722 0x188406687bd07a6 0xf340c08141079a)) (q (w 0xf3459c83d10236 0x33638380bb8176 0x2c62067c3850739 0x151c2a2811b8a1e) (w 0x154c067857507f2 0x1ea42b1832717b2 0x1ac16082330b8e 0x73c5a9813f0046))))))))) (q (q (q (q (q (q (q (q (w 0x1ef40cd880d03a2 0x20443d0878b019a 0x1e3c1e187fd0022 0xa2c3ca80bb0b1a) (w 0x60606d8296819b 0x3363ca80bb019a 0x1e5406683f51039 0x46c2a340cd8022)) (q (w 0x11dc3c2855317b2 0x2e4a08dc5630332 0x8c15f86e706c6 0x25442e387a90236) (w 0x50467a8899101a 0x16343c783c30f16 0x33448887bd0176 0x502066c0110f2a))) (q (q (w 0x2044412411b825e 0x9a4066c795019a 0x31543ca41878f2a 0x1e5405d82208377) (w 0xf441cb801083a3 0x2e044f041d38176 0x154c0678a410646 0x16fc2b1832717b2)) (q (w 0x171c42387a6819f 0x1e84067892f128a 0x2e419b85091212 0x4fc09c8011009a) (w 0xf443c581d30f1e 0x106421283cf0786 0x1ef402488990336 0x6040c387910e0e)))) (q (q (q (w 0x107c0dd87ab03a2 0x2e605d8795019a 0x79a066c68d02b1 0x67410940cf8a42) (w 0x61e2ed81ca82b3 0x136203fc6dd00fd 0x198c06c419d882e 0x6ee24289c281b3)) (q (w 0x15420e5cc991a11 0x2ec4e441d18baa 0x79e301881683a7 0x2d72109c3c90d55) (w 0x1f740b142338baa 0x63e00f818e82c7 0x2ba053c27d014d 0x19e448040af8b72))) (q (q (w 0x9860d887788493 0x18ca135c01505e1 0xac4008428b8ac6 0xac615a80108537) (w 0x420f1c1e30021 0xafc00842b5857a 0xafe2e18010857b 0x42160c2c10021)) (q (w 0x20c00842a98552 0x20604080108107 0x4203dc07b0021 0x8240084207840e) (w 0x7ae0f580108413 0x42115c22b0021 0x8dc00842318462 0x8de2eb88ec8023))))) (q (q (q (q (w 0x19e1d880670759 0x1e82178c1e90b15 0x291c4cf8337044e 0x161c0eb81e50bca) (w 0x2ec17880b90b16 0xc52113c2bd07a2 0x1e9c16283238cd6 0x126c06d892d05d6)) (q (w 0x69c36a822709c6 0xbc42c581d704de 0x107c1e8835d0176 0x1e42113c293084a) (w 0x17940eb8227016e 0x107c212835d0b16 0x2ec14982f10172 0xaf4008422787a2))) (q (q (w 0x9be10785b08023 0xdfa0a3c603028d 0x19243a9848b14ae 0xd04170819f0e6e) (w 0x13944b98543067a 0x1c945c0876911c2 0x162a170c679028e 0x1b544f9432d8526)) (q (w 0x1bc44b982bd066e 0xdfe05c86910f42 0x205411581a51441 0x184c23684770c72) (w 0x66c12985470552 0x1b7c33187910cae 0x2a741a385fd06fe 0x2ec4e482270632)))) (q (q (q (w 0x109420c869107a2 0x2e43de81cf083e 0x9ec23a83828457 0x7dc12a8cb70766) (w 0x2140cd83410f16 0x1ef411381d70172 0x107c20c8425153a 0xc4a0fbc6b1039e)) (q (w 0x203a189c66514da 0x1b7c1c9437f8b22 0xe1605c83410f22 0x12ec38e89390899) (w 0xf0c32488ff0cf6 0x16f42b18bc70f16 0x31c66343938172 0x36c0ec8392872f))) (q (q (w 0x21744c281db072e 0x16f42b182c70a96 0xa0c5614393825e 0xdfc3d383850726) (w 0x2ec18c85630b7a 0xdb435180b886ff 0xaf407a849b09c6 0x7942f280b70f22)) (q (w 0xcb42c381cf03ae 0x2e41e880bb0526 0x6dc08c89cc816f 0xdb605c83410f22) (w 0xf441bf89250f51 0x172435b4385879e 0xf4433385ab0bfe 0xe5e05c8679079e)))))) (q (q (q (q (q (w 0xdb41c9880f0f4d 0xdfc3d08679028e 0x16fc05c87a90ac6 0x1e821b6c0b70f1e) (w 0xdb418f8385072e 0x2de08d80b70f1e 0xc6208dcb810c59 0xbc205bc0bb016e)) (q (w 0x19a4137436d8526 0x226405d81aa84df 0x16fc3c740b7816e 0x294c1e785aa8357) (w 0xdfe3d083d10c16 0x1ea41c6820f0621 0x1c0c51a830f0f4e 0x1e2c1e184150ed6))) (q (q (w 0xe1608280b70f56 0xe142378bb90805 0x7d406e82e50192 0x2e42df813f027a) (w 0x2dc3d580bf1132 0x11bc1f9439383b6 0xb942af80c90ed6 0x1e2c1e180db01ba)) (q (w 0x2e405b87ab0176 0x1a7449387a0872f 0x15142b986450a22 0xaf42378bbb0a8e) (w 0x2fc44c80b90b7e 0x1e9c67d8342873b 0xd0e05b87ab020e 0x2e0c1d1cb090f41)))) (q (q (q (w 0xf0c28683430abe 0xaf405b87ab0f16 0xc7c333837e8687 0x2c5c08387a90c6a) (w 0x139434c83f9070a 0xcdc1a185430a8a 0x1eac05c81390786 0xe121a1c5bf016e)) (q (w 0xd0c17480c90596 0x2e41cb8139073a 0x2dc3d580bf1132 0x15da1c9c39303b6) (w 0xbac17686470d32 0x151c2718a03072f 0x16fc34a83930176 0xe7605c80bf1132))) (q (q (w 0x3742af83850279 0xe5c3b5838581be 0xe4c3c583c309ca 0x2dc3d585bf0d2a) (w 0x11bc05c80bf1132 0x143c1d14397873a 0x2fc1c288988747 0xf0c3b580b70f56)) (q (w 0x25041a143858f16 0xcdc1d18385027e 0x11bc1cb8543148e 0x16fc34a8393073a) (w 0x1eac05f88990172 0x89a1a1c2bd016e 0x73e3c7832d039e 0x89e1e880bb0686))))) (q (q (q (q (w 0x73e1e880bb039d 0xbac3d382c503e1 0x81c1a741f1925a 0x8bc4b88343876e) (w 0x8be17e812b071a 0x99c2b1832505c1 0xcf439f86790d4e 0x217413f8381009e)) (q (w 0x8bc3d388f313ca 0x1e2c1e1806b026a 0x66401182c3032a 0x7c40ec81db03ae) (w 0x2fc44c81ab0172 0x2dc3d582270ad6 0x246a027c791039e 0x2c2414187a10602))) (q (q (w 0x1bfc19b833d0e76 0x424083885d146a 0x8c161878b0786 0x7c40ec81db0332) (w 0x73c027813b044e 0x2dc3d580b90f22 0x25c41a1831083b7 0x76c3d381f1871a)) (q (w 0x654027813b020a 0x89c0cc80230586 0x13e05b87ab0f22 0x76e17e812b03e1) (w 0x25cc2ff85391231 0xc7c333837f0b5a 0x1dba0f8c3d10172 0x23fc007869f0996)))) (q (q (q (w 0x158c3fb82010cfa 0x26140ec81f10f52 0x37406f878b0786 0x76c3d389e503f2) (w 0x6540cc80230586 0x73c113804f0262 0x2dc3d580b90f22 0x183466185b0801f)) (q (w 0x1fdc3d4831f0cce 0xd1419e87b50286 0x27940fc800f066e 0x37409881db0f4e) (w 0xb0c02780db01be 0x89c0ca81990046 0xf443c583c30f22 0x3e05b87ab0172))) (q (q (w 0x2ab2027c31f06fd 0x324420d80dd09ce 0x158c1458bd91956 0x9ec064804f0f52) (w 0x1e3c0d583b3196e 0x1e8433181f7065a 0x3c0cd834104b6 0x2ec3c583c30a6a)) (q (w 0x2fc44c80b907a2 0x3302007c0b70f56 0x1ef4027c0bb096e 0x14840de400f801e) (w 0x73e05f8898837b 0x119a0f8cae3189d 0xbd20fbc00f06b6 0x8c1ad81f70456))))))) (q (q (q (q (q (q (w 0x1ef433681991286 0x1eac0e7800f009e 0x250c17a4227816e 0x1b7c3d08973066e) (w 0x3c0e9866d0456 0x8ae0e780b9009e 0x8ac0fb84770045 0x1ef40e982270a8e)) (q (w 0x1a9a011c00f009e 0xc241098a15001a 0x41409c85b3138e 0x143432782c5096a) (w 0xf0c0b883cf04e2 0x113c5808b030f16 0x74c34a85430a8e 0xdb40d583550f1e))) (q (q (w 0x13c3de819b07a2 0x2dc3d580bb001e 0x106a006c1cf0172 0x2ee2a3844f0da2) (w 0x2ec19b89430019 0x3c0e983c30a86 0x1ef43c8819b0172 0x3605b87ab009e)) (q (w 0x317c1e78bc10175 0x3c0e983c30a1a 0x13c3de819b0172 0x74c2a180b70f56) (w 0x13c3de819b001e 0x1e9a027c0b70f56 0x8c3c8804f001a 0x83c18f832a801b)))) (q (q (q (w 0x19ca027c2c10047 0xcaa021ca490086 0x2de63182b103ca 0x19cc021806500ba) (w 0x10e41081171492 0x1960958821016d 0xe601c83170019 0xe463185f31699)) (q (w 0x292433980650256 0x622021c0431042 0x2eca032c65301fa 0x5f41cd818302f6) (w 0x186c2a740b781fa 0x2e607e81ed0cea 0x240a05dc2930c71 0xaa412941718c02))) (q (q (w 0x1b4c4a6417b8562 0x105c4ea8c9e8307 0x6ae25e81b88313 0x6e62f883db0b1d) (w 0x77a0c2c1850565 0xb2423a82e9005e 0x74e3948737067a 0x4ea0dfc1bf10ed)) (q (w 0xcc2028c05100aa 0x7ac4f541ed869a 0x89e15f856703ef 0x782115c3df0631) (w 0xb0461a422f83d2 0xde01d803684cf 0x4e00980b1045d 0x5440a98acf039d))))) (q (q (q (q (w 0x24b2058c18d0322 0x2fe2019c0330062 0x1ec5da4153867a 0x2a61bc80a8845f) (w 0x1e00380dd1009 0x240c48c81af0d51 0x19e42b189bb0d72 0x17a40ec8576835f)) (q (w 0x21cc07488a484ff 0xd7c0c940e9915e 0x198c26642b39012 0xb0e1c789b2857f) (w 0x2a9a159c2b3097d 0x22b4311898d01ee 0xbd61f8870485c3 0x16c12983470471))) (q (q (w 0x81c189405b8412 0x1044f643138c26 0x142414b85ef179a 0x10606d8363180e) (w 0xc5e18f820b0c1d 0x1a3a18cc51d129d 0x5ec31d41f383e6 0x17cc158863e8663)) (q (w 0x65c47443438526 0x11b424387cb00ea 0xa4c0f4858e86bf 0x147c370862486ff) (w 0x17c41bf43818cc6 0xbcc05743859966 0xe02142c2851206 0x12dc0e486cb08c6)))) (q (q (q (w 0x16c11841c98a3e 0x7400b800c85e7 0x7623d80178042 0x7c00a801b001d) (w 0xe0626287348043 0x88c2f0855d002d 0x6f625b81bc8447 0x1622111c4b70445)) (q (w 0xe5e2fd839383ca 0x1f603e8083001d 0x2d021cec33303c1 0x31721d1cb1907c6) (w 0x189c25643af8c8e 0x198c36486cb1216 0x77c3958796876b 0x15e429580168787))) (q (q (w 0xf3e0c388ca879b 0x1f5a126c38b0499 0x2b7a02fc19b00be 0x19440c9839b0c3e) (w 0x14c4178837f1002 0x132c06b41938526 0x13745ea871c81af 0x1a5406483710f02)) (q (w 0x2f7c1a08c2b02b6 0x3034042802f058e 0x20c00642f18b7a 0x1a2c15482f30472) (w 0x39c14980f30ba2 0x1b6c48f408383d2 0x1da438d83b3075a 0x33640e9437f882a)))))) (q (q (q (q (q (w 0x9ec15087450e7a 0x178c4d4815b0192 0x1fda1e8c19b0682 0xdc448f8781144a) (w 0x2141a0815b075a 0xf8628188c287b7 0x5a1e1c3c30f9d 0x7e411843f18142)) (q (w 0xe5429883b487e7 0xb0c189834e872b 0xb0e36f87d7071e 0x1f0a189c2af15d1) (w 0x13dc0f9438f834a 0x60c27080170a4e 0x4e20c1c6d30c46 0xbf406981f38512))) (q (q (w 0x54c0e88b748513 0xfd61e18474876b 0xed406f83830cfa 0x74c3a282a1022a) (w 0x56c53e83ad04f6 0x2a08ac3410336 0x21744968153068a 0x52603e81488017)) (q (w 0xed610788ef12c9 0x1b7c3628423002d 0x194436043f98c16 0xfe2203c661062e) (w 0x1b7c305831f143a 0x4a420e43f9857a 0x8461f7821100f6 0x38419d89170e19)))) (q (q (q (w 0xed2205c177005e 0x282a206c31f0c16 0x30c1844419961a 0x1b7c15942cf859e) (w 0x1a7c131869a8567 0xc2619d808484c7 0xb1c5ef824d17cd 0x26bc382424d8336)) (q (w 0x22d219dc3e307ee 0xc24606441b80ea 0x57c27980168613 0x107633180f70c46) (w 0x2040b78151001d 0x30d4283809100f6 0xd4006400f8582 0x11fc05081290246))) (q (q (w 0xdbc0078017079a 0x56418489a50582 0x303417880db032a 0x23e43eb87e30fd6) (w 0x50420e80d3079e 0x5ac01b814a85e3 0x30dc009880b001a 0x198c25d849d01e6)) (q (w 0x2c0c1f18284806f 0xdfc09484e5096a 0x15d45ec800d0bd2 0x158c19383d307ba) (w 0xe1428387e106ca 0x1ac44d28359002e 0x1e720b5c7e50cc6 0x158c05787b10e52))))) (q (q (q (q (w 0x3e41b287e107a6 0x2be01289430d62 0x2c040c982850fc1 0x2bc271848f1606) (w 0x12d41f183ed001a 0x1abc33186b111ee 0x112c1ac87e5083a 0x324068869c815f)) (q (w 0x194c33b82d5066e 0x3419980b70d9e 0x41409485b302ea 0x5ac2258611015e) (w 0x198c34a894306b2 0x2be20e86af0fca 0x5c0068091045d 0xfb400640b782ae))) (q (q (w 0x11fc050826b08d6 0x269416080b70c22 0x2bc0ca8159031e 0xdc3eb87e319c6) (w 0xde0a080d305e2 0x1f7a057c8f90fb1 0xde057803711f2 0x23a401580070835)) (q (w 0x932015c46f1776 0x66c14a885d0672 0x34612b891e815f 0x290465b83b3130a) (w 0x2f7c05780dd0dfe 0x21ac1aa82c7052a 0x5060cd80d31186 0x177c2b98b9107a1)))) (q (q (q (w 0xe0c08a869508ea 0x56c06988631912 0x66c4d485e304f6 0x3741aa86fe82af) (w 0x55c6068295123e 0x66c0a085e302b6 0x5061e780d30d62 0xa6436788a9134d)) (q (w 0x7e4308847f0142 0x23cc4f2801706de 0x56409882c1001e 0x37c4d283db032a) (w 0x22b460680db01ba 0xf3c0a088a510be 0x34c3318021083a 0x1072010c037025e))) (q (q (w 0x6941ff41579022 0x2e4400687cb00f6 0xd941e9843907ba 0x2e20b5c3590a0e) (w 0x5c071800d0666 0x198c4d2835902d6 0x5ae1ef81928173 0x840ab86730171)) (q (w 0xa4c19540b9806e 0xcec142419383d2 0x139458185471602 0xc9c2b18bd906fe) (w 0x16f40cd86950d62 0x18c02c8192849b 0x339202cc3ed096a 0x4fc4748a290676)))))))) (q (q (q (q (q (q (w 0x1eda031c663027a 0x2e44006806b111a 0x110c1ee817b00c6 0x195c14583d30872) (w 0x141c5d4886106ca 0x34c3318017070a 0xa161ac89a510c6 0x1edc14cc1a504d5)) (q (w 0x2184145806300ea 0xa14071800d02d6 0x198c4318c8906b2 0x69405b428581a6) (w 0x1f04184c2c105e3 0x26941ac8017070a 0x2344271865e8657 0x1f02126c5bd049a))) (q (q (w 0xd64006816b0532 0x1d4126832b01c6 0x198c2de835500c6 0x66c069828502ae) (w 0x1ac23087c282af 0x10e40bd80631722 0xd9432b835507a6 0xe142838ba91162)) (q (w 0x9364d28663002e 0x1d43e1847f08c1 0x22c41aa806300d6 0x281c006817b02d6) (w 0xd64126861101c6 0x66c05c828502ae 0x8401b80d30cc6 0x1d418487be8173)))) (q (q (q (w 0xd544d2835900c6 0x55e642885f01a6 0x63c4d282c1016d 0x4bc0ab819502b2) (w 0x1d414c87be82af 0x38c1ac8063001a 0x32031c3550cc6 0x6540ac818f04d6)) (q (w 0x217c0ab80e300c6 0x34c33180b9190a 0x8601b8021025e 0x7c00a801b0019) (w 0x6e0cc8a76802b 0x7e615813111e5 0x27941b781f90b69 0xfac25a810511e6))) (q (q (w 0x1002031c6630c2e 0x8443940b98abe 0x24ec1334157802a 0x174504818f8f72) (w 0x4a400b84b507c6 0x1764d2866301c6 0x285c0c7844b002d 0x1514272806b00ea)) (q (w 0x93634a854711d2 0x5c4388081031d 0x15e20c7c7b905ea 0xd44fc88710736) (w 0x24ec160818f0142 0x5423684770f72 0x11ac50980bc806b 0xb0423f86110142))))) (q (q (q (q (w 0x6540cc87b9031e 0x269402e8035049a 0x1ac401b802110fe 0x55c1e780d30cc6) (w 0xafa133c015083a 0x23a2133c267002a 0x18e423684850efe 0x66c4d280170bf2)) (q (w 0x21ac43f87eb00c6 0x23e4305841d0cc6 0x31346284285802a 0x9ec0158a170e72) (w 0x178c53e80c90d2a 0x21643eb83410336 0xf3c06986630d62 0x3032015c015083a))) (q (q (w 0xa663ec80850816 0x37447483750835 0x30340cd85e314fa 0x93217ac6630682) (w 0x11b424282f51592 0x1ac400b85f90c72 0x9543318a0702f6 0x269400a841d079e)) (q (w 0xa1401580630532 0x1644069841d079e 0x5ec47c83f9063e 0x198c503825304aa) (w 0x5413384070c16 0xa1651a89e48057 0xdd41b881f90e76 0x75c017801f0462)))) (q (q (q (w 0x1f7c1a0808510ba 0x229c42f88ad01d2 0x5ec12982550056 0xc7c47c8407140e) (w 0x1ac413385910c16 0x54069841d0cc6 0x1ee4135818e8057 0x3412681950332)) (q (w 0xd644d2805d006a 0x21fc43c86630d62 0xdc0108015083a 0x5401580d302ae) (w 0x1b7c1898838806b 0xac3318035057a 0x25400b4035802a 0x19432a8b2f1382))) (q (q (w 0x2694384800d05aa 0x543318bc506b2 0x281c12983471286 0x182c18f8037880e) (w 0x54331802b006a 0x12241a789d68057 0xd0c31b81b90c22 0x16dc45885f303ca)) (q (w 0x20e412186df057a 0x31c201ac0150cc6 0x107401a8ce30282 0x5447c802b190a) (w 0xac0108c7080bb 0xabc26d4021802a 0x8436f8839072a 0x198c02e88b103d2)))))) (q (q (q (q (w 0x8600a802b0b6e 0x10e43ae8a031819 0x5c2fc86390876 0xfe42db8063134a) (w 0x228420e8a4902f6 0x198c5038253050e 0x8401584070c16 0x843058037002a)) (q (w 0x54331802b0b6e 0x2fa40fb8afc8043 0x184c10382ab0c9a 0x54149841d0496) (w 0xde07f80f88057 0x17fc35f85610b35 0x269c12986cf05ae 0x198c1cc868f0056))) (q (q (w 0xb0c3ec402b802a 0x177a02ec01505fa 0xe4a031c23d0466 0x22e4149802b0be6) (w 0x230c46f85610ac6 0x317c1f183a1083a 0xe3a015c0150256 0x15cc46f87e31722)) (q (w 0x177c01783c30ade 0xe0c23a81530cfa 0xecc1d6827b02b6 0xe8417e86b10682) (w 0x282449d4065832a 0x1dc63d806500ba 0x1c40c883e305fa 0xac09583a118be)))) (q (q (w 0xe0c2b183f480bb 0x37c0ad84f911be 0xd0447d83ad0c62 0x229415988730fbe) (w 0x6440ca802b00ba 0x23dc1f180710fea 0x19b41d0812b18be 0x1dc63d86630d62)) (q (w 0x84206802105fa 0x338c08a8c708057 0x19cc64285bf006a 0x1dc63d841d0d62) (w 0x54015802105fa 0x6b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,548888),(3,2150098844208105591415719946510340),(5,309517050045161398259471777796),(6,9798992004),(7,923325894474473525),(8,127556302192776),(9,118757189115956),(10,163),(11,14631420108),(12,16711360659),(13,53327991832593),(14,123709689569484),(15,37781330218940160974987285),(16,1148541065181446265),(17,1040432131049029768),(21,9408848405962314022965),(22,2951623180726640427013),(25,37936842579973),(26,9408875428666368008245),(27,15369732229),(28,824250002347991174),(30,66498447197157976790220944),(31,17047003262),(32,140754468478997),(33,76170886749221838834835561),(34,14765719685),(36,2072825),(39,1040432130243567752),(40,39034340671495),(41,34088551882759),(44,74357387514998381761060916),(45,70124560519169266597027892),(47,5608247083309310836769),(48,35738087759892),(49,309515236287600690278674423861),(51,262463238002880242657853120534),(52,30238247649287),(56,15436669071),(59,876598),(60,140203236524128),(61,9731907719),(62,84122438541365),(63,1148541614803247264),(64,9731907717),(65,125904954269748),(66,562985691240636452),(68,17114603739),(70,270246217769164845),(74,923342939589288084),(75,68727664648261),(76,311992928795593608199726792726),(77,1765453937969848326),(81,16711950555),(82,35738289020960),(83,572014334193311791),(84,572025879065534511),(85,2150093893052706548143910258155527),(87,2150190462954056241911740909166612),(88,549702807765550169407727108216),(90,8486398587000874860689),(91,8043708254428364685457),(92,119989724834808638916993042),(93,1071986469055889584),(95,249),(98,11953958589105315053572),(100,563003285842657312),(102,14765744315),(103,14966947936),(104,122105418783589787157012517),(105,1491011),(106,15504023759),(107,53882311630898),(108,140203169374424),(113,135254830080135),(114,65799361959462409428094531511872159810),(115,90170222338100),(117,10000425012),(119,11007057972),(120,91813382119477),(121,10268876852),(123,17114833101),(124,125908846542981),(125,138548733771828),(126,10000310324),(128,314474552821491685659863695422),(129,127558717841460),(135,554003234286264358),(136,69827377619015),(138,2555893127110155823973395090284569),(139,12282290311),(141,67299590962999948704284397254835011650),(143,468429891147636781),(144,4990027413439234661082624713826367),(147,12752183431),(150,127005875388551),(153,1843252),(161,923341288442593425),(163,4686022491058282971183),(164,7969714099905612628021),(166,139103322087612),(169,68723436593172),(172,1008889889078911009),(173,562985691106353184),(174,999903580948439182),(175,9408979023552426246306),(176,9076797992236174483464),(177,7121294481851969314957),(178,990899672308719624),(179,127008694272207),(181,1148543809933582388),(182,12953460911),(184,4685941425715100115014),(185,140752589619405),(186,562985691509088288),(187,262474118335225248024327528467),(188,8191223667918795579534),(189,12483698850),(191,123616502338688522714783762),(192,16980148245),(193,140204712583330),(194,544756488549360165234882478215),(195,105561505751093),(196,1139547058924986488),(201,1031421082832273460),(206,127008962724045),(213,136904298954959),(214,1144038011215790096),(215,172884213733463819398723349341585698930732),(217,16980385937),(218,572025328839942191),(220,127558718431396),(221,112712895045768),(222,17181712577),(223,1013415476120256537),(224,127008760717417),(225,1349339381350536310497796526711815125044707332),(226,218259904036963),(227,213861857525859),(228,9445881518899637002430),(229,9076667379610174193814),(230,14499438108649850052614),(231,80273342496888),(232,4021840609816753848364),(233,118781573940592283442593836),(234,1148541614803321040),(237,106115154444448),(238,60150996303330420731199540),(239,1315106069726666756),(240,97867541938228),(241,11611185285),(243,4685941425715099918383),(244,15369281588),(245,15369281669),(246,2040037),(247,572024226576769071),(248,38387896255731911054688272),(249,119988322814696793961603092),(250,468427692728123400),(253,860288144343277592),(257,1324087980348203014),(258,1324114368627269638),(259,12282355879),(260,11745419399),(261,15503581351),(262,1576312652513787981),(263,15503646887),(264,15503335559),(265,3911137631225992806421),(266,1044962122311065775),(267,1044962122311065735),(268,38387305941928595390128153),(269,572024230267854903),(270,37480611406061045989883948),(271,1035927981531652233),(272,16980148276),(273,17181712544),(274,69827377856572),(275,15504023685),(276,2576175538225075449395465035399212),(277,125904350126132),(278,563000535318700052),(279,792721505079361671),(280,127555161342116),(282,127554490237064),(283,166076240164900497029823776396364323602476),(284,127555161325704),(285,125909048344773),(288,1806001728584532012),(291,1134989028707237940),(292,572025876515356719),(295,1148541614803321039),(296,454899300049461268),(297,102266259734690),(301,314474552821496176064613228569),(304,66498041373286456242569352),(305,68727664771117),(306,125906699345972),(308,16980123810),(310,125906363514932),(311,1044962122311188663),(312,103366039601204),(313,1139534415682797773),(319,4612154448320548741165),(320,4685941425712012869679),(321,61026586763311),(322,119988322814696794364256260),(323,15504023725),(324,14646962521644095184916),(325,4464575992126815543303),(326,105016045478050),(329,1908965),(330,247727118711201797),(331,16980148372),(333,12953460909),(335,8214690364031748049416943219294274),(337,83569326587928),(338,140203236532386),(339,135800693096500),(340,1450159),(342,38388006918186353922859061),(344,1450157),(346,12953460881),(347,4095636603756207259692),(348,166646381895917574),(350,1581233),(351,17114341538),(352,1450129),(358,571990141984759834),(359,30239120072723),(360,12282388532),(361,12550823988),(362,846774597487591476),(365,104465887019174),(366,544996034964398118),(367,18740379584585983085174805),(368,140202765942880),(369,14351864157159685283844),(375,29140346839060),(376,981897980276785297),(377,70124560519167617329586228),(379,12685107252),(380,16980090932),(381,1107986123714625588),(383,14765719705),(384,122106193817080500637327413),(389,2619734925730520383492),(390,563017030409134125),(391,544992186538844167),(392,104465886920854),(394,135252682399922),(395,135255434215599),(396,1153045214430691535),(397,103365100068916),(399,1908967),(400,314474552821496182661750202385),(401,12752183474),(402,572024229798355023),(403,3837386693622905561120),(406,125909249589412),(407,9076667379610442629270),(408,9445804952206936850594),(409,11074052148),(410,127008090022023),(419,11611185204),(421,37480611392548597437677612),(422,16712016101),(423,106115557081250),(424,1139516821281816738),(425,124805576818740),(426,30238717452295),(427,139100905914530),(428,1204276),(429,12953559092),(430,8707908163813708087502),(431,5111776354629818002942074632544281),(435,572025875844210733),(436,1026941673937305652),(438,125909249589300),(448,9076834035889151344846),(451,38388006918186353922916405),(452,12282028084),(453,292763115857379348),(459,1139538264443338925),(461,140200551743650),(462,97866468073524),(463,16980385813),(465,492737616247167572035269935170),(466,9150233644883486933057),(471,88255274626574772458389508),(474,1148548762434330807),(488,170158797841039025614125119613850603429904),(492,1459221259950268420),(493,170161290184095932169109175170791037353988),(496,126458937704550),(500,12027745566500336549956),(504,119860458823823),(505,127555161325607),(508,17114652865),(515,140203236507823),(516,14563614787),(520,571992890830938160),(522,15053020595190753755202),(524,257522661627073279591102693380),(525,19949084011750378711433225),(526,140204712902818),(527,932334193106534532),(528,136905708314840),(531,1499283),(534,628945781760990156851004973196),(544,1139535514053419196),(547,1040453574210109572),(548,38388006873149258003284014),(553,69827377635407),(554,4686022491057880162372),(557,4095636594410358423596),(558,1139537162514931817),(559,7637821338010592051336),(562,125906027847732),(563,140750441906321),(570,68723436593188),(574,13503588675189469831246),(582,213861052080146),(590,14765203508),(596,2398355985746165424149),(597,17114603670),(609,141304223498304),(615,32040076413527476763377691),(616,896305396288897076),(621,8560320693825529217076),(629,10847144912743133528070),(631,1153060607929049304),(632,172884213794315999364966709914395323392055),(640,563017027993190445),(641,139103657795686),(642,468430990793498671),(645,1139532215585603648),(650,572025879132741702),(652,140203236532443),(672,999919526551486606),(676,123709823778976),(677,3837386691972967055367),(679,1148513574035144756),(681,3837377684776531107872),(685,1139548160517324962),(687,1787965337627672585),(692,1843383),(701,16980385940),(706,29139474259987),(724,2150158270771006118239077379776518),(727,1071984270166769830),(745,140203236565158),(750,68726725271643),(751,68726724976693),(753,4612122903329531928601),(757,1639370194458083372),(771,1648378493358686254),(774,127558852665510),(782,1139531664957227170),(785,17114833103),(788,16980385925),(790,13503588686185123004494),(801,13503588675189469765710),(806,1148548762098712766),(823,999899734134243473),(824,69825498677327),(825,1135033558257049705),(833,130300651741244),(834,9335160513814328991922),(837,102815344263220),(841,37782953708079925550268453),(842,68725986926624),(843,7047219239441146486809),(848,562985690569318417),(851,32040297616812779986280454),(855,138546787024920),(857,4685972948162437439538),(858,58337681351875366213795860),(867,129757876101316),(870,16779034843),(874,106115691282594),(875,105563250229302),(881,141304223694912),(884,614076596539639125725982687248),(886,1031448024491704526),(890,869299193499615293),(891,1769950938648330244),(892,1787965337157812228),(894,1751958533056086060),(895,1823994134176776196),(896,3318039),(899,16980385988),(900,103915527094324),(903,135805121904694),(905,3318037),(906,292766964148076561),(908,3252503),(910,262470492037476332793191841836),(911,3219739),(914,3318049),(917,3252517),(918,140752589668557),(920,3252519),(921,30830043577577798159613956),(923,1769972931565568044),(925,1783483730447679532),(927,1819512527466643500),(928,1842030525603495980),(931,4685909879624235933721),(932,21104030006664844438919634463823945772),(934,68725651234869),(938,119988322805674200805720068),(940,16980385980),(941,138546787385398),(942,8523377660035163037760),(943,3318085),(945,3252551),(947,1182078347344515516690720959719303668396343302),(948,14942340130748496445506),(949,14610298737421724516418),(950,218259098591250),(952,224306412544018),(953,3318097),(954,1843408),(955,2576173060832437462390002493423638),(957,3318111),(962,53332622385169),(963,120407261872268),(964,454892702778163205),(965,80273342496875),(983,1035947775090065607),(986,120409141018772),(1000,307041168638452087100130238486),(1005,551278538441917069414191843611657147613216),(1006,106115691421858),(1011,14905541226988472623148),(1015,53327991848977),(1017,33539064520742),(1018,16644776003),(1019,17614360195764928077464281604348329988),(1021,9297843639466133823521),(1023,9297978736455073431572),(1026,2150098844208105591415719610859524),(1033,468418343120994309),(1036,1117012568181407864),(1039,1026940576305102996),(1043,104465886683271),(1058,572025875709927444),(1062,247607957346947703477348016134),(1065,135255434059926),(1069,135802438254779),(1070,32989040254996),(1091,14647012049694654382098),(1095,53332421533776),(1100,1116972980930379896),(1102,1144039658134380649),(1104,1026920778719633462),(1108,936843840987472014),(1112,126459139006569),(1124,9335115471767049961634),(1132,12953354292),(1133,139105000063037),(1136,69827377741886),(1137,53332622827552),(1139,219908701577234),(1140,74357128729086765144678408),(1143,1071984270166614182),(1145,34088551882774),(1146,9445881521099734106319),(1148,2089113),(1158,1002769819828112259811612655682),(1160,16980385985),(1164,69827377872990),(1165,69827377872958),(1166,21103644601263457654040081686669410348),(1167,14905446628856175190060),(1169,572025878461554743),(1174,30240126828564),(1176,11953958589105986699334),(1177,292766964148019217),(1179,10256668958399333072914),(1181,10805051408),(1182,2072628),(1183,3320787768321882767364),(1184,468429890140667909),(1185,1220660),(1187,16980312212),(1193,980486898419940576772554711095),(1197,106113676812308),(1198,571992890495336480),(1199,69825498669118),(1203,38388006895667805359087641),(1204,262473514794756239832709087236),(1205,563017027187785773),(1206,123708011577506),(1209,69827377725500),(1210,571992890495352870),(1211,572025878327337013),(1217,563017030878896181),(1218,32989040255012),(1219,127008694272147),(1220,103912238432364),(1222,2072795),(1226,544991085618315332),(1227,34088551882790),(1228,138004615110748),(1230,140754602934447),(1231,69827377856604),(1232,571992890495377446),(1234,2089179),(1238,67102135271651103980306574),(1240,15089733919008555704326),(1242,1139548160517742812),(1247,7231862348606625349765),(1248,1148545463832297679),(1250,572024229395554366),(1253,4538191810746502094868),(1255,4612172464368527114300),(1256,140754468945981),(1257,29138736037893),(1258,1139547059999326328),(1262,1010196854899879905402200621122),(1266,30240126844950),(1267,14496727133),(1268,108307264618504),(1275,120958896832659),(1277,563000534983155732),(1279,139648782286864),(1280,999903581619470359),(1282,88859885128367218314625030),(1283,1148553160883421371),(1284,468427692258304017),(1285,2435213424755130548228),(1288,14496768148),(1295,53332622442513),(1300,2435204417556077133828),(1301,1116993323036344440),(1302,9372062950879570657340),(1303,495453140528439334),(1304,18112131092258351762118115267283402758),(1306,14647012062339038109700),(1312,14905446628856040955950),(1314,135255031529622),(1316,1135032458745421929),(1318,69826370822199),(1323,144296838723706290810476723457673614475268),(1325,468430992873914404),(1330,544750443514487765663128535094),(1332,2545947948336170573830),(1340,562985691710447648),(1342,436884902009765913),(1350,108308875231240),(1351,14563606552),(1353,6493974569610265067601),(1354,95669055668379),(1355,1134986279256858705),(1356,4685972947612547407904),(1361,32038674285319895036256262),(1362,34088551653395),(1364,1148554259388268664),(1367,9335043388883439091857),(1368,69827377520690),(1369,88859885128368867582066694),(1370,136354408792184),(1372,571992890495352854),(1373,69822679752751),(1375,1148524020469465248),(1378,1139532215585275928),(1382,16912310332),(1386,8389484636),(1388,454899300049502253),(1392,136349576364152),(1394,572013781216305199),(1398,37480722203630075017445425),(1400,109408386940936),(1401,37480722217145821701881905),(1402,436884902143983641),(1404,58830852235300),(1406,1135007721545826428),(1414,468430992672219143),(1417,468430992672809039),(1419,486445941273698372),(1420,37480611536681379444654146),(1421,563017029805056045),(1423,8523702366),(1424,69825297129531),(1425,141295700901952),(1430,572024229395554336),(1432,572025876515348512),(1436,108312969494662),(1449,35735805788177),(1451,932341890627543180),(1452,15503843473),(1456,15101296788),(1460,563000534513369133),(1466,563009331411722260),(1467,144296838723706290810587421937615168020501),(1468,32038895686787773938122796),(1472,122408425186410819356295234),(1473,119688342092277903713206338),(1477,32039855007562595975053330),(1478,58829375463477),(1480,468427692124086289),(1488,68726725247067),(1496,135254427426966),(1501,468427692862636064),(1502,1116971880478351369),(1503,6979870728),(1506,135255434182791),(1507,563007134804754509),(1508,53332488495121),(1510,130307430326404),(1515,571992890495377430),(1516,3837386691975785865248),(1517,468430991464718404),(1519,463906499438460975),(1524,1130507972356915350),(1527,67074706038837),(1528,9261310487120478986302),(1529,139100905013300),(1530,52894268041190080233127940),(1531,35735805804561),(1540,1580799754298769412),(1541,441397847553171511),(1542,562985691240636436),(1545,1112516666678870180),(1548,562985691106394148),(1552,571992890830938144),(1562,923334691372802184),(1563,135254830153863),(1570,1139538264443338916),(1572,139103724937380),(1574,53332622712849),(1578,2072729),(1580,468429893160902701),(1582,88255274473445787856699396),(1583,14899790007),(1585,70126220757663846895992982),(1586,37480611406061045989883941),(1587,37480611406062145702838309),(1588,468427692258238472),(1592,1035933475532513344),(1595,2150098845719558045365482201071620),(1596,433311053604868139712348897324),(1597,14899667097),(1605,1026904286045216792),(1608,2150185501824687082370019671310342),(1610,16980312211),(1611,120960775921797),(1614,990895282853126277),(1615,14765629573),(1617,29139205824517),(1619,76473782489603824617488516),(1620,125358352932996),(1622,3578961118363446878225),(1625,125908712800453),(1627,436884902144081945),(1630,3837283092687386517525),(1635,108097937136992260),(1636,2213857015963320467462),(1638,1035907085978312785),(1640,139103254085696),(1645,495453140528062471),(1647,1026926276277772352),(1653,69825297080375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19341b785e300f1 0x16b40218cdf1916 0x182c1fc820f0ba6 0x198c01585b7006a) (w 0x540108c7b083a 0x7841998afc8057 0xe24168824705f6 0xbec26884b4806b)) (q (w 0x3f41ce405d802a 0xe2402e8125001a 0x198c010802b05a2 0xae0be81c88043) (w 0xac02ec0150549 0x8436e84ab0446 0x2d462f40218cc6 0x196659849a8057))) (q (q (w 0x2172010c5310041 0x7c203cc92d18ca 0x317205acb310642 0x2f2074c6f90186) (w 0x1d5414440bd87e2 0x2f20a0c355052a 0x5a05ec1a5186a 0xb0461a80bd08fe)) (q (w 0x175c10d807682af 0x4ac0e5417d8bb6 0xd420c7c29b02da 0x272c35e41c9840e) (w 0xe5c46441cb8d6e 0x5428585ef03c3 0x22a429789ac83cb 0x694095847f0142)))) (q (q (q (w 0x319c17541f7802a 0x640a4423385d2 0x660d181190982 0x22c047839b0161) (w 0x2c3408640b1802a 0x5260d281568233 0x4fc3db81a380d6 0x68c3e6423d96a6)) (q (w 0x159c0f04247827e 0x78600a831f0bde 0x2d4c09f81a30f91 0x144430086bc8347) (w 0x99e32986ac849b 0x1ab44648651072d 0x541ab88b70bde 0x57c07b8aa884d7))) (q (q (w 0x257a07bc0150cc6 0x2e443e4415f86ee 0x185405d847f04f7 0x9ac154898d1032) (w 0x2c5c45b82930bde 0x2c642158433086e 0x1a44460824d02be 0x31543f48897118e)) (q (w 0x138c07b88d506ee 0x2c6428888e28533 0x5865de81608537 0x2ad440c8b5907d6) (w 0xa6c2158667131a 0x231c348829902be 0x3dc46a819b112e 0xa6662a87e909c6))))) (q (q (q (q (w 0xa6e44b88c70535 0x109c16081f705e1 0xa9650f87c883ef 0x131c28782ab83ee) (w 0x1fa407b88d50336 0x7dc13d42af98aa 0xace62a87e9131a 0xaca13ec27d08b5)) (q (w 0x21a4157829b0866 0x1fa40cd86910532 0x138c07b88d518aa 0x161c0238ae08533) (w 0x192c32884b5188a 0x18e43d78c2111b6 0x9ac2f782a90c2a 0x235446085bb116e))) (q (q (w 0x206455a85b701ee 0x199c0b042af931a 0x20641578b5907d6 0x1fa40cd898d156a) (w 0x116431c416198aa 0x2ad440c84b50c2a 0x17bc154898d0256 0x16dc2dd88b704d6)) (q (w 0x263440c42af8cd6 0xabc460820f0c1a 0x16dc215816110d2 0xaba0b0c4e30532) (w 0xb6c32a835d082e 0x17bc103895f06de 0x23542dd88b704d6 0x81e26385b701ee)))) (q (q (q (w 0x90c0e086510ab5 0x28ac2138c63001a 0x183440c85f50312 0x21a410388c1041e) (w 0x58414d84c702be 0x3dc46a82990b6e 0x1fa40cd869109c6 0x126024801518aa)) (q (w 0xff20afc8f90fd1 0xf9403288b70b76 0x1dac1e9844b08de 0x36c06f86f90936) (w 0xd544d28c0d01ba 0x139c44b88c710d2 0x57c460819b09ca 0x586271804911a6))) (q (q (w 0x2ef423b89e90935 0x6440ae81a50f92 0x317c1f1807102bb 0x235429883a10256) (w 0x138c46a815f02c2 0x75c078823082c3 0x221a078c2c71832 0xdd41b8873b146a)) (q (w 0x303465180dd01e2 0x234c44b88c710d2 0x9541da831f0336 0x281c203817b04a6) (w 0x58418f860b0a62 0x12446a866302be 0x2a3c17f40f1802a 0x14a4155415f8fd2)))))) (q (q (q (q (q (w 0x5860af819b0a1a 0xf8c038869702b9 0x19ac0958161096a 0x1c60af896710d2) (w 0x10e42428bbd02c9 0x57655a85f90c7e 0x126a0b0c69705b5 0x3fc0f180230076)) (q (w 0xac40ae8bc5039e 0x83c213812b18c6 0x57c0cd896710d2 0x540388667063e) (w 0x3c435886f100e3 0x234c29a83a709c6 0x8ea024c0bf0092 0x140c45240f18a5e))) (q (q (w 0x28c0b9801682bb 0x28e25e81ab0dd6 0x694294802b0cdd 0x5a4111402b802a) (w 0x57e2bd87590dca 0x20641c0864b0d99 0x14843ba848108f6 0x12445584b70b22)) (q (w 0x1142234165817e 0x138c0b288c10a42 0x2fc02488ab096e 0x1ec0064049802a) (w 0x1b74396801682cb 0x147c04481a900fe 0x13bc18c801680ff 0x3620b4c6e504e6)))) (q (q (q (w 0x93c24080170a32 0xd1438e40d983aa 0x16a20b9c85d02a6 0xef20c4c3e507ce) (w 0x9a20d4c1a70722 0x6a430e41ab802a 0x1b8c15e801506c6 0x12405f887d09c6)) (q (w 0x27dc3ee818c8353 0x540d3812302a2 0x2f14113800c831b 0x50443441cf8cce) (w 0x14e45c181a703b6 0x225c463804910fa 0x5043b541d589ce 0x204130414191c6))) (q (q (w 0x540d38c9d0116 0x27dc0b1816e840f 0x540d380ed02a2 0x1b5455a854081db) (w 0x1ec37481bb02ae 0x2b84076800d013a 0x5040cc87c9040e 0x5444b88c7034e)) (q (w 0x5460d381da8283 0xaf4455814110d2 0x21f427182bd03aa 0x234c27284e70092) (w 0x199c5e241419156 0x1214048818482af 0x1fa2048c015034e 0x50605f81a90282))))) (q (q (q (q (w 0x21f40a082bf11a9 0x50600a80bf0092 0x5be28b851d0dd9 0x21f415e896d0281) (w 0x50405180150092 0x44c03e40a389c6 0x6dc051814b028a 0x28c0978a8f01ea)) (q (w 0x28c00c804910fa 0x22c040845e8033 0x69c050819115c2 0x63c0a84049856a) (w 0x28e434807d8cd6 0x81c57080ed0019 0xc440e483b88227 0x50600a812b071a))) (q (q (w 0x51628384f5002d 0x44a0a5cbbd027d 0x5c2a084f5013a 0x1260d38ab50092) (w 0x24628380910225 0x44a0a8c89703e5 0x8bc089c01709ea 0x12436a808f16ae)) (q (w 0x5440cc87c90122 0x1cec00a81a7057a 0xcf44608ae5068a 0x22ac15f88d510ba) (w 0x231c0d588d30fd2 0x2a5401e4151802a 0x244024403d802a 0x84404881128093)))) (q (q (q (w 0x1fa40a5811396b2 0x44c3e4414b82a2 0x1fa4455814b0332 0xd1439d411382a2) (w 0x11c45c1414b867a 0xd5437c85430a8e 0x235444b88c70032 0x20620a8c015057e)) (q (w 0x1b543da808f16ae 0x1f2404880490fba 0x37c06e81510332 0x22ac3f4811301b6) (w 0x28c00a81a7057a 0x188c4ea80f68093 0x11c463c8aae8123 0x151c33887c90a1e))) (q (q (w 0x225c4638bc90a86 0x1d1c19f8339002a 0x14244c681a301b6 0x66c00c897711a6) (w 0x2b840588b568147 0x2f40078081002e 0x11b416089a5034a 0x150c2a387c90a1a)) (q (w 0x2c60cd80191792 0x244469822d01b6 0x21f400c80a311aa 0x26340fb40a39156) (w 0x3de43483a5017b 0x1c43e484f503ed 0x234c378854708ee 0x66c00c86b101ee))))))) (q (q (q (q (q (q (w 0x28c43488ab10fa 0x3de00c822c80e3 0x3dc06d80b111a9 0x1c446a818311a6) (w 0x28c43488ab10fa 0x1263f48049002a 0x1b52038c01504a5 0x5438440a3802a)) (q (w 0x3de00a834e8163 0x107a089c01506a1 0x542a74151802a 0x61600a8c628307) (w 0x2aba0c7c0150c39 0x5433741a3802a 0x6de00a84468353 0x156a0ddc0150519))) (q (q (w 0x540b141c9802a 0x75600a81dc82c7 0x5ea041c0150105 0x54179417b802a) (w 0x77600a833083b7 0x5aa02dc01500b5 0x1bbc0de4015802a 0x6f643e804902d7)) (q (w 0x12dc27d816f02d1 0x5be0af804882d3 0x12dc27e80d91459 0x6f41a080490032) (w 0x2f6a00cc16f11a6 0x12ec00c404988de 0x5be07a8a1081b3 0x218a00cc0d90032)))) (q (q (q (w 0x1f442f40d980fa 0x54408e8bb0837b 0x6605f8018823b 0x546118821f0471) (w 0x6120f9cbf70f99 0xf4c6094185841e 0xefc0b68112843f 0x14240d141138776)) (q (w 0x8b615c89848447 0x44c23383610145 0x22c3c381488227 0x6c4089408b8102) (w 0x1d40a487b88227 0x2040b2422f80d6 0x1d40a487ca82cb 0x94006423b80d6))) (q (q (w 0x22e07f808a849f 0x17cc047842d0c6d 0x392129c2430576 0x139434985730eda) (w 0x25cc112867909ce 0x261417e80d3058e 0x8fc10287f281cb 0x1d2c37b83490e5e)) (q (w 0x34c3e882e3020e 0xa12102c25d05fa 0x7bc0a5823f8d4e 0x9741028679067a) (w 0xb1c03482eb0f12 0x1cea130c2fd01a6 0x8fe17e80d3047e 0x12a4174426986aa))))) (q (q (q (q (w 0x53c51a872084d7 0xdec194850f11e6 0xbf4069868119d6 0xba406e8985005e) (w 0x223c2464273858e 0x77c39381c70c92 0xa1628688e8838f 0xa6603a828d8f0a)) (q (w 0xa6e1f3806f0805 0x5fe1f4817f0ec9 0xaae001810d13a5 0x8fa157c6670e1d) (w 0xace42e8069068a 0x4fc03780731009 0xae6505813c856b 0x2bc2155c2ab03bd))) (q (q (w 0x12dc3ba84af08da 0x2d4c43b42bb8a42 0xadc48d42bf8f86 0x13aa15bcb7911c2) (w 0xb0e00180010216 0x230c10c81ab10ed 0x312445142d7914a 0x8140cc8789115a)) (q (w 0x21741638075027e 0xb8e49681d700d2 0x32178c1ab0f95 0x8140a2802513ee) (w 0xbc45ac82110362 0x24b4034833705c6 0x8161d382c710ba 0xa360cc84770519)))) (q (q (q (w 0x199c14242f38cce 0x22b454b87fb0f0a 0x6ac142c075015a 0x44e373811285eb) (w 0x5c00685290319 0x6c40a2800f040e 0xbd41788b590422 0x81616b820501b6)) (q (w 0x1efa171cb5305c5 0x872178c7b90432 0x25d44cb87f306fa 0xbc4160823103f2) (w 0x24b412e81d705c6 0x87618f82c710ba 0xbce03a82f310e5 0xd544ae8abb0e65))) (q (q (w 0x2b4179815912ea 0x3c00b42f5858e 0x2d6449d82ff931a 0x2fd4111430990fe) (w 0x25d41bb88ad00a6 0xbd417883090432 0x87406d80df01ba 0xb1c06982d7040a)) (q (w 0x66c4c6823c840b 0x6c3db811310b2 0x6945ac82fe843b 0x126c1e98b910f6e) (w 0x218c10e80db0a12 0x816102885f10d6 0x6fc3ba852106bd 0x9aa111c6670eb2)))))) (q (q (q (q (q (w 0x88c1bb8bd7066e 0xb1c1f0816b037e 0x57c4354223840a 0x2312102c2050446) (w 0x44c3e642238042 0x8446b804105c6 0x88c1d38b230032 0xb8c12340418032)) (q (w 0x2bd413c8a408227 0x1bfc48f8cb7132e 0x2b644c6811301ba 0x66c45d8355052a) (w 0xfc46b88811892 0x641638021115e 0x10600c82230082 0x104089c02110d9))) (q (q (w 0x1f32020c0d30032 0xe7c4408b530366 0x6401088d71222 0x10610280410367) (w 0x81615e86e70281 0x2f43e18ccd0531 0x230c10288770336 0x81617e82af114a)) (q (w 0xe410b86550259 0xc7c15e80110462 0x2f43dc4011841e 0x4b600882f30073) (w 0x75c01182b10309 0x1cc0828a0b0b0a 0x4fc09c806b00de 0x2fa211ec31f05fa)))) (q (q (q (w 0xdac0e48017012a 0x256121812b131a 0x91e09e830b0801 0x1e7c3b58b8308f9) (w 0x5fc23882470abe 0x3740c083d31776 0xbf40cd823d01be 0x327c0908bf082ff)) (q (w 0x17dc00b82670d5a 0x4ac0c2898d06d6 0xabc096850902fe 0xc7c107860d05fa) (w 0x32540064121840a 0x1eec0278509192e 0x220c5c8833500d6 0x4841e287f5177e))) (q (q (w 0x48610280190cda 0x23c0078787002d 0x4ac0c281a501b6 0x21fc0cd87cb047a) (w 0x484456889b050a 0xc7c107860d0022 0x1042b48041040a 0x1f34035804e811f)) (q (w 0x1f32090c01b027e 0xf4c5c8812d817a 0x22040cd81210302 0x4446b88af007e) (w 0x6411180190042 0x106020808f0ad2 0x5f4047c1ab10f1 0x1044658021119e))))) (q (q (q (q (w 0x9e43b340418032 0x26844ae8aa500a6 0x282a090c2c706ee 0x37c06e87ef0096) (w 0x109c15f87c3001a 0xdc0908863017a 0x117443b819b0a12 0x6445885bf114a)) (q (w 0x6433985031116 0x5fe10e885e806f 0x3542b3831703c9 0x16dc00c81ab19be) (w 0x7820c0c0370cce 0x66c13b88a30a12 0x4840348aa50ece 0x5fc16383771342))) (q (q (w 0x4c4090406981a6 0xc5c0f0412197ae 0x48445085670a12 0x642df818100d2) (w 0x34c02080370cce 0x3340ce801680d3 0xa1c18b814500e2 0x2924066c0d50ace)) (q (w 0xdc333801900d2 0x2ce436340698082 0x17bc62482d9042e 0x1d7466f86850ace) (w 0x1f02090c6670b6e 0x340eb8227009e 0xfbc50580c10b0a 0x143425884b50812)))) (q (q (q (w 0x1cc1fd81050a8a 0x4fc09c806b00de 0xbf433385bf0336 0x782027c01916a6) (w 0x5fe4518567042a 0x5c0c285f50129 0x13c06d898d0256 0x1834090850902fe)) (q (w 0x1a410780110086 0xdc00c85bf0b6e 0x1a1c0bd40438082 0x2f3465489b50c7e) (w 0x1c1c27d862902d2 0x73a027c5b70dca 0x292425b8521130e 0xdc0218019009e))) (q (q (w 0xfc62440378082 0x235a021c021113a 0x64021804f8042 0x6da021c0190446) (w 0x1b1c023818f091e 0x312443c850d062e 0x1adc33385670bde 0x1dc46588b30436)) (q (w 0xdc2ed85d7117a 0x6402085bf0086 0x181c2878748806f 0x19e434a8b2d0c5a) (w 0x37429e81c68083 0x21744c2897301be 0x10e1b382c70cf2 0x1db4473840f0c85)))))))) (q (q (q (q (q (q (q (w 0xc06e82b2808f 0x9040e28649008e 0x104021833d0296 0xd9c16381d30f3a) (w 0xa22021c67903de 0xd543ce879f039a 0x19e40f783670082 0x4c413080e480d3)) (q (w 0x39600c85bf020e 0x100c5c084530c59 0x1e9409b80570a2a 0xc043a082b3047e) (w 0x274c47989e506f6 0x16fc034c06901ca 0x96c1b381ef0086 0x19e445e88a510c6))) (q (q (w 0x32072c0d30032 0x89c2868bc5031a 0x22cc58f866709c6 0x10e021818715aa) (w 0x6c3c582070f89 0x14341728bc5031a 0x2c7c57c866709c6 0x1a440c38ad5159a)) (q (w 0x16fc03480190b7e 0x7bc15683670086 0x39406986790032 0x1a633380cc8087) (w 0x33ac2f384c90201 0x3362ef874d06f6 0xaca080c29504d1 0x48600c85bf1282)))) (q (q (q (w 0x267c20a84c90c59 0x100c200856d08a6 0x279402b86490a2a 0x374098823f008e) (w 0x68403a812101be 0x1cec3d287230202 0x3343a087370482 0x39403488a30b7e)) (q (w 0x34c1568367058e 0x10c453867903de 0x1a4a021c0370032 0x32406e80579716) (w 0x54c23a85df0e9a 0x19e4596833d0592 0xd142f482248193 0x486103800c819b))) (q (q (w 0x2d6450581450182 0x25043db804d0422 0x34c00d8139027e 0x6403488611142) (w 0x1e7c5c1862c809b 0x5145ac87b68183 0x12c02a8a651412 0x3042af86f9027a)) (q (w 0x13406d80df01ba 0x32415b827701ee 0x69c33c8695165a 0x228403b825b10b2) (w 0x34c0348861019a 0x48c076404b8032 0x2d640a28207001a 0x12c0cc87b70422))))) (q (q (q (q (w 0x1dc42f825b10b2 0xdc06980e50086 0x12e06c88768087 0x136008806910e9) (w 0x340f180810045 0x109c3dc82b10422 0x4436b82f3030a 0x1342df831f05fa)) (q (w 0xbf403b825b0096 0x584437404b8032 0x19241078011058a 0x12c1e483cb1116) (w 0x11b44ca404b8cf2 0x74431f857307c6 0x9541588c1904de 0xb6c0c282c50caa))) (q (q (w 0xdbc2f284370256 0xde41b9898312e6 0x1bc44398341070e 0x229418f820f0022) (w 0x19b4021804b1106 0xdc33c86b10d22 0x5ac0df40438032 0x12e0218037055a)) (q (w 0x1eda026c16b10b1 0x2914243810517ee 0xabc02685210eea 0x12e02180d30096) (w 0x16fc64880510801 0x74416585730abe 0x211417482ed0e76 0x19e44c184370492)))) (q (q (q (w 0x13600c834112e6 0xa1c028c12b0309 0x15a40254055863e 0x279c4b940438086) (w 0xe340d383b7066e 0x5144fb81208097 0x2afc3e6821116b2 0x8444040c1857a)) (q (w 0x36603a828c8193 0x30407b820b0461 0x69c034889d01b2 0xc7c0108667007e) (w 0x30600c80c9057a 0x324060816b115d 0x10c11180190042 0xdd408040c18032))) (q (q (w 0x95c2f1818706e2 0xd041d3808514fa 0x5943e640858336 0x109c15880d90046) (w 0x4ac01f889d030a 0x154334831f0042 0x6411180850226 0x15601088ae8047)) (q (w 0x7ca011c0190046 0x29143ba8105090e 0x8c02e86670a42 0xdc06080190446) (w 0xa244a940238086 0xde17e80d300f2 0x10545c180d70a85 0xdc06e89b10df2)))))) (q (q (q (q (q (w 0xa0414a8bd90aa6 0x158c2a582fd01a6 0xde00c85bd058e 0x2a944af893f1815) (w 0x1e411982e91282 0x10e17e80d3058e 0x8cc0eb83f30609 0x16f414082fd0ffe)) (q (w 0xaf400c8023058e 0x2ca02ec2930356 0x1512042c07508ee 0x4145c181631526) (w 0x27c0d3813d03ea 0x14a42a040b381ee 0x1f2c04f80b30476 0x34c1aa86f9010a))) (q (q (w 0x3dc0d382bd05fa 0x2842978a00813f 0x1f2c11d8017027a 0x28c04f80850f6a) (w 0x95412b825f0372 0x16f44c2884d03ae 0x6ac0d382fd01a6 0xb1c1aa82930ad6)) (q (w 0x164c35b40858032 0x6242a1867f01ae 0x8ec0fa80c51706 0x1d8404283370f6a) (w 0x16f41aa89b10df2 0x69c17e80d3058e 0x36c2b580190356 0x2612042c0dd01be)))) (q (q (q (w 0x7e411881d70dea 0x4c447989e506de 0x8c149805d010a 0x261202ec1a7057a) (w 0xdec52b81d918b2 0x37c06e813111e6 0x158c01b854b0086 0x6416385bd0502)) (q (w 0x22e201bc2fd01a6 0xfca021c1ab00ba 0xc743f981d702f6 0xb1c03c82e9125a) (w 0x68c30a80ba80bb 0x10143dc846d0582 0x126c03283d31722 0x17bc117805d01b6))) (q (q (w 0x21d44c685090526 0xa0401b804310fe 0x6401182c70b7a 0xdc66888ac806f) (w 0x6ac03e886a806f 0x19ac06c80388087 0x16f4021887f10b2 0xe601b80190046)) (q (w 0x21cc42f82bd0281 0xdc01c88ad0986 0xdc04788ca806f 0x21fa01cc16b006f) (w 0xde01b803902be 0xdc02781ab0191 0xcf413940378032 0x10e1638b768073))))) (q (q (q (q (w 0x192402ec48b035d 0x1fdc0058563178e 0x19e45f7804313a6 0xb1c2de828106ce) (w 0x7444cf40658032 0x1e2420284710a7a 0x19451a81350066 0xa0439d80430512)) (q (w 0x2fbc1b382c70b7a 0xe600c80390cf2 0x4e406e89b10ee1 0x336c2ce85390606) (w 0x2b5458f8b8d1236 0xe420985d70bb2 0x6433c8bef0b7a 0x24642c980d68073))) (q (q (w 0x1da40e885dd133e 0x100420283e508e6 0x4d40d080330f12 0x1943928289146a) (w 0xa040a9873f0e76 0x2fbc1b382c70b7a 0x133a032c0190cf2 0x293416684370c02)) (q (w 0x10c19e85df0e9a 0xe4453806580ca 0xb1c140836717de 0x1e633c80190b7a) (w 0x11c42f3829b0555 0x23841148b81133e 0x2de4380872b1236 0x1dc2de873f0e76)))) (q (q (q (w 0x21600c884502a6 0x1c042af81190275 0x191c0a3873f0e76 0x642de858505d6) (w 0xdbc35a408f80ee 0x180c0a3891b0c8e 0x16f449d808f010a 0x6c03c82bd0cf2)) (q (w 0xdc011884502a6 0x51c55140858032 0xf1c00483cb0b3e 0x16f40a98845010a) (w 0x1e403b86790032 0xa7a042c023006e 0x2de437f88e107ce 0x32f2047c5bd0e7e))) (q (q (w 0x25e2388695012e 0x2464282850f0311 0x19e404b86031236 0x18a04fc0190b7a) (w 0x177c3a684e500ae 0x2e202bc2c908ea 0x13940c4876b12d2 0x37c19280cd1636)) (q (w 0x16f433c809701ba 0x27c02b808f0032 0x37406f832500ee 0x642de8679012e) (w 0x34c3fa804a80c7 0x19b404280db00c6 0xdc03c82bd0032 0x8c03c81bd0046))))))) (q (q (q (q (q (q (w 0x120400e404b806e 0x12e0b5804a803b 0xa041b3803900c9 0xe600c85bd058e) (w 0x1ee4160802b03ed 0xe442c85910036 0x2162032c87910de 0x21e443780390ad2)) (q (w 0x21ca032c06510e6 0x216403280630ad2 0x12c43c886f0072 0x2e8201cc0370046) (w 0x11c429e81730bd6 0x1e243cd8049080a 0x1d0414a803300e6 0xb1c0a985bd14ae))) (q (q (w 0x6442e892d04ba 0x1c442d84b48097 0x162419685f301e2 0xf8c45d85610526) (w 0x1684517859d06de 0x9dc0fe8283132e 0x26408281070096 0xb1c467889f0b7a)) (q (w 0x24b412e81d70042 0x12e00c885d066e 0x12c45786ef0781 0xaf442e895b066e) (w 0x12e00c80210192 0x12c031c07d0225 0x1a6a025c0190192 0x1e5c0c485eb09ca)))) (q (q (q (w 0x43c2d08a2f0d2a 0x7f41418131146a 0x642de8a570fee 0x19616380dd01be) (w 0x11bc024829b1461 0x177c3a6843700ae 0x16f4032833d08ea 0x12616380dd0032)) (q (w 0x1d8420a84511261 0x152c0c489b10b36 0x190433d84e703b2 0xd144b58b69130a) (w 0xb1c00c85bd0092 0x5ac45780630093 0x8444f88cf0096 0x8c01b80390192))) (q (q (w 0x8340e540378032 0x10041f2859908f2 0xa242af8033080a 0x1cec52b87730ef6) (w 0x97419c8a41015e 0x21744d080d3154a 0xb1c1408377125a 0x2d4c0be85bd05fa)) (q (w 0x1acc57a40398032 0x3174150856305ba 0x1cdc551872b0e8a 0x2bd2025c0190e76) (w 0x12a02bc0a706f2 0x282c19c82cb0196 0xe45a9817d056a 0x1cc037838b0272))))) (q (q (q (q (w 0x16f402b819b027e 0x1434590404b8032 0x19ac2cf84b11546 0xf1c06983cb0fea) (w 0x41403780570096 0x66c09c813f0716 0x640be85bd0cda 0xebc586404b8072)) (q (w 0x4ec0868001061e 0x1cac00c85bd0abe 0x1efc05e885e80c7 0xcdc3ad875900cb) (w 0x18c001800700e7 0x2d4c39f873b0e02 0xeaa003c0370046 0x16f405381b500e6))) (q (q (w 0x8c025803916a6 0x5f40038019006e 0xdc030804b0072 0xc8c42f40078046) (w 0x18c0af875a80c7 0xeac1b782e9058a 0xe4003833f05de 0x1e01180370096)) (q (w 0x1c06985691105 0x1e01b80230096 0x37c3a3835518ed 0x16f402b819b01ba) (w 0x1d7c1ec40398032 0x1f9c0fa82470386 0x29f465b841b06e6 0x15c0cd80dd01be)))) (q (q (q (w 0x640be80390b7a 0xf9c14580c48097 0x1cec3af86ff0abe 0x12c19c8a4100c7) (w 0x66c06e80df02fa 0x12e00c85bd00ae 0x28142ce83f71531 0x1bc0e6872f0406)) (q (w 0x4f2037c0190b7a 0xb9c323806f0832 0xcfc0528a7d04ae 0x37c0be80390096) (w 0x16f402b819b01ba 0x251c44d40398032 0x6433680390fea 0x31dc135403981b6))) (q (q (w 0xa041bb8ab900a6 0x12e06e80df058e 0x1d7c37f83e70189 0xdcc3f3841b0386) (w 0x16f41d683b3036a 0xca426a814e80af 0x1cdc1648b210d02 0xeac15087450e3e)) (q (w 0xf540b8847880df 0xf9c14d8401018a 0x1ce3af87730dfe 0x1f9c1d580a700dd) (w 0x15c0cb813700e6 0x37406f80190b7a 0x16f4031873e80af 0x29c0da83b080c7)))))) (q (q (q (q (q (w 0x1de00c85bd00c6 0x2c4c0ff8c090a25 0x1ae4320867f021e 0x1cc52086030d7a) (w 0x1dc0cb81370752 0x5f42de80570672 0xe406e80df0032 0x1d6c0af806480af)) (q (w 0x12c02b833f1266 0xe400c817d0b7a 0x15e0118037000e 0x15c441815f1135) (w 0xdc01180070072 0x243988ab2800f 0x13439d81d1078e 0x16f46068153108a))) (q (q (w 0x25cc11284370152 0x18a01cc0190682 0x1f9a026c0a91662 0x65c09b806f00e6) (w 0xd0405485bd009a 0x96c01c80dd01be 0x3c06740578032 0x6543df885f0352)) (q (w 0x56c35080db16c2 0x96c025805704aa 0xd044b984e30b7a 0x640be80070072) (w 0x2a8a007c023006e 0x167c09b82c902b6 0xf2c5df8ab117de 0xe400783c70012)))) (q (q (q (w 0x5f400380a90cf2 0xdc00c80230b7a 0xb040158148800f 0x1ac004c0210f9a) (w 0x2bc0898019027e 0x645a985910336 0xae17088ae801f 0xdc011800f0366)) (q (w 0x84467400f800e 0x22bc03582ba8073 0x2601080090256 0x27ec089843707a2) (w 0x3c1a08c0d16ea 0x1c01c85bd0b22 0x64011803716a6 0x12e010889e801f))) (q (q (w 0x261453e80d1196d 0x66c1aa86ff1482 0xb1c0d98bdf0056 0x15e00c804b0072) (w 0x8433580d90259 0x37c06e80570226 0x15e00c85bd009e 0x13c02b839f0055)) (q (w 0x106c15c402b8032 0x29f40ad83270516 0x37c0cd8049022a 0x12c01c834101ba) (w 0x1012024c0190b7a 0x1e0c274842f0866 0x2da4100867b1362 0x4dc02189e512d6))))) (q (q (q (q (w 0x7c1ed83710262 0x642de82c717be 0xaea00fc0dd01be 0x4ac00488af00ea) (w 0x12400f81130042 0xe4025800f0056 0x16f42c88037000e 0x1faa003c0190046)) (q (w 0x1c3ec80098356 0x4441ea811a801f 0x11dc33c8c69080a 0x15c422a83e8803f) (w 0x13ac37c80cb0c92 0x67c23b801f00da 0x1e943f080411282 0x1a439887630e4a))) (q (q (w 0x7bc0a5873f0e82 0x1400781530cf2 0x24b442e82c70fca 0x1f5c00c80210fda) (w 0x1c3f187d90022 0xae0b587de8047 0x8e00387d90046 0x1cac39882c303bd)) (q (w 0x19e40f7814b0e32 0x75c624885d0fd6 0x1fb43f187e5125a 0x1f5c16380190042) (w 0x8c64585bf000e 0x1f8c3ec80110032 0x9744964023800e 0x31243f5403790ba)))) (q (q (q (w 0xdc011403983ae 0x1f8c3ec80110fae 0x53401e4023800e 0xb041d8819502b2) (w 0x9dc55d8ac50562 0x75c353860d0462 0x14c19b833903f2 0x21744d0892d0fd6)) (q (w 0x1f9400282ad06ee 0x843f687e3063e 0x3201bc019000e 0x72407f8651042e) (w 0x17dc1218427012a 0x83c306812b030a 0xb1416d403d863e 0x10e1a081fb05d2))) (q (q (w 0x83c021803d0fd5 0x1c3f180370fae 0xe43f040378046 0x1c12882ed108a) (w 0x1f8c0118037067e 0x6400380210fda 0xd74279818e8047 0x3542b385ef062e)) (q (w 0x2201bc667063e 0x1a9c1674009800e 0x7c013806d01c2 0x1c943d28041033e) (w 0x1439f87410e26 0xcf42738236803f 0xdec5268ceb0e9a 0x1403487e1003e))))))))) (q (q (q (q (q (q (q (w 0x7bc16380230fca 0x843f680090cf2 0x1f6400887d70032 0x1f6401580070fc6) (w 0x31c0234009800e 0x1cec12081c50c92 0x1e741438071063a 0x8c3f281ef03a6)) (q (w 0xc5c00887d7058e 0x1fac33c86670ace 0x843f687e3006e 0x322c2df80070032) (w 0x1c3ec80190012 0x47c1e982968013 0xdc3f081d9130a 0x843f683670fd6))) (q (q (w 0x6400880070fae 0xdc1b387ea803f 0x1f5c004801f1916 0x1fb43f187d90022) (w 0x36c00380190042 0x329c24d40098046 0x2b140348025066e 0x331c664860d17e2)) (q (w 0x26840bb805303f2 0x1fb43f1831f06ee 0x8c06d87e50042 0x4600380190012) (w 0x18340c285f70129 0x443eb820f0256 0x36c00387e3063e 0x31c47340118046)))) (q (q (q (w 0xb9c2ff86931232 0x74416d82c511de 0x1f5c21b8241041e 0x9244b9836f06e6) (w 0xd041c382ad1306 0x1400887eb0cf2 0x8c3f1831f0fca 0x2400380210fda)) (q (w 0x23420840118032 0xc7c028401f867e 0x4412a801f0fae 0x1c01087ed0fc6) (w 0x2432004c0190012 0x10144f2859908e2 0xa4008c10b0802 0x1400180010066))) (q (q (w 0x1bfa011c0190b7a 0x152c5e3864900ba 0x1c5c011800b0ac6 0x24b40a987370e7e) (w 0x19e457282c7000a 0x42005c0190b7a 0x140018033004e 0x2462008c0190b7a)) (q (w 0x19242ca8597053e 0xb1c33c82cf018e 0x42011c0190b7a 0x1c4401180e10002) (w 0x2b9400282410e7e 0x11d416f83068003 0x2008c2c706f6 0x2c00887370e2e))))) (q (q (q (q (w 0x843f68ae50fca 0xac00c8009000e 0x600780070fb2 0x1c3eb807d0fb1) (w 0x18bc11840018002 0x19dc4e886ad0c56 0xcdc2b181d70c92 0x32c40280e9125a)) (q (w 0x1cac49b80030186 0x2f7c39b873b0e2e 0xddc0298bd7058e 0x143f289a103f2) (w 0x843f680090a12 0xe00380010032 0xc19c822d00c1 0x1fb41bb805317ae))) (q (q (w 0x6400080070042 0x14441d18c5e8007 0x31345e4850d0a1e 0x143ef80bd0f5a) (w 0x16f401087ed0fca 0x1c3f580190012 0x1f5c00387eb02be 0x400387eb0006)) (q (w 0x303416f89848007 0x2e1a0837717ae 0x247438e85391661 0x4633c832509ca) (w 0x1f5c00885690fbd 0x25cc4c184370016 0xc05486790682 0x243f280050002)))) (q (q (q (w 0x1c00c80210fda 0x49416c832e8003 0x158c13f40038cd6 0xec341858e800b) (w 0x1f8414981eb0472 0x49c001800d000a 0xd141b387d7071a 0x16f43ec82bd001e)) (q (w 0x6401087ed0012 0xe0008255000e 0x2f43d681590e29 0x7c3eb833f02be) (w 0x843f680030002 0xc52002c0070032 0x19e44b581fb058a 0x1f5c33580050fd6))) (q (q (w 0x1fb40008003003e 0x600c80070042 0x32001c15d1185 0x32cc07c80f101c6) (w 0x1e27389dc800b 0x2608884531329 0x12ec50880f50001 0x12ec0b740018002)) (q (w 0x1ed40a180168017 0xa4c1a98c44801f 0x472008c00103d2 0x3cc0f48013054e) (w 0x4e000822b0976 0x3ec00080f30021 0x166454640118002 0x25d41b6841b149a)))))) (q (q (q (q (q (w 0xb1432a8abb0696 0xb544ae80a5154a 0x226c2de83ad066e 0x443f5819b1196) (w 0x40f4804f06ee 0x403488c31286 0x21ac33580348023 0x22b2008c0010022)) (q (w 0x4600080110266 0x4443f81e911b1 0x46000893d0002 0x64a00cc0011279) (w 0x4154820900f6 0x1194075800c803f 0x4168838904da 0xb5432780048047))) (q (q (w 0x263428489430442 0x234a002c0010636 0x12008c01103da 0xbe4008800103d2) (w 0x214a002c0010022 0xcdc00740118cce 0x6942f2847f044a 0x5ec3d686370c7a)) (q (w 0x18044a1868b0642 0x1f943f1891b0bfe 0x135c61b400f8002 0xa9c0738017001a) (w 0x4c25d849d0456 0xa4c0dc800f01e6 0x40f4800500d2 0x1bc41bb82fd01a6)))) (q (q (q (w 0x1ac400286910a6a 0x4e0008082801f 0x4c3ec800f0545 0x40f488d90002) (w 0x9e01087ec801f 0x3e00987e9001e 0x14041908a7903e1 0x34c1bb8af50336)) (q (w 0x2e42014c67905fa 0x26fa015c0d9043e 0x7c00683df0102 0x1a2c0d2825300e2) (w 0xa4c0f4894306b2 0xa43dc801f8002 0x14149802b0d62 0x21e2014c00103d2))) (q (q (w 0x1a44378802902fa 0xa6358800f000a 0x54410480ef0019 0xa415e81030462) (w 0x40f482fd0526 0x16440028679064a 0x13423688128053 0x56431e807516a6)) (q (w 0x1a2c00f817b0f7e 0x140455285ff1286 0x1bc443983770436 0x4bc17e80d30d22) (w 0x19e4358800f03d2 0xa4c4538591000a 0x48c0c840338002 0xa3c043800d0362))))) (q (q (q (q (w 0x54411c82090522 0xcc15e81030462 0xa414981b9019e 0x3c0f4812f05fa) (w 0x21da014c0010b22 0x1a445e821911b2 0x4014800f03d2 0xd603488a48067)) (q (w 0x2bd2014c0290066 0x66c28089c5016a 0x19e417e80d306ee 0xcc46c8c708067) (w 0x140f48069117a 0x16f401a80010b7a 0x7a014c00f0052 0x8400286910de2))) (q (q (w 0xac3e688d900d2 0xa4c02a800f0042 0xae00081e90052 0x2e443f78a690035) (w 0x1a411140358002 0xa6014802b0b7a 0x4ca015c00111b1 0x4cc01440378002)) (q (w 0x7c5de40298002 0xa7439b809a8073 0x257459886a1005a 0x1f2423b801b1452) (w 0xbf40698109003e 0x66c19286b1118e 0x1403488c10cf2 0x6e0008029001e)))) (q (q (q (w 0x1a40148039001d 0x6c09e402d8d62 0x1bc4016800f0336 0x143588691074e) (w 0x21a00dc0291156 0xa445708ab502f2 0x8e4125839100b6 0xaf40a882310206)) (q (w 0x4bc17e801b10fa 0xa4c0dc8029001e 0x3e000806903d2 0x269444c80591031) (w 0x1a2c0bd8359002a 0x6e455486631286 0x401481e90526 0x4cc014800f11aa))) (q (q (w 0x4077400f8002 0x8c00987d6802b 0x1a400f4013801e 0x17c59683210f6e) (w 0x1a4401588590de2 0x217c43280d3025e 0x44c33c86b103d2 0x40098005001e)) (q (w 0x209a002c0010266 0x45c11882350376 0x1601180048027 0x119444c82930025) (w 0xb440f48265002a 0x4002800f10d2 0x10844a182a6800b 0x3e000800503d2))))))) (q (q (q (q (q (q (w 0x2c417b82a903b5 0x3400784db0002 0xd3408181e9002a 0x23d2002c001000a) (w 0x4138400f8c22 0x5600089428027 0x3f200dc00101d5 0x4169401f8002)) (q (w 0xa600082f88047 0x2c2016c00105f5 0x41ac40398002 0xf600083688077) (w 0xd6a020c0010695 0x451440438002 0x1260008bf2808f 0x1122025c0010305))) (q (q (w 0x4110404d8002 0x14e00086ae80a3 0x75202bc0010155 0x419940598002) (w 0x176000834680b7 0xe2202fc00105a9 0x7c00640018002 0x1864ce804a803f)) (q (w 0x522031c0551155 0x27403d818b02aa 0x32032c1a50252 0x694034c0650116) (w 0x143428883210f5a 0x64029803b11c2 0x34c1bb800b0fca 0x1ac00587d680d7)))) (q (q (q (w 0x1b600587e880d7 0x1ae035800b0fb1 0x2f6467582131815 0x10409f81f50ac6) (w 0x22e4524841b0432 0x2aec0be82590066 0x66c57a83ad154a 0x1f02019c00506ee)) (q (w 0x151a037c0051722 0x1bc2ba8af315da 0x1be0cd82190b2a 0x16bc0ab8b3900b1) (w 0x1bc2db88b111de 0x27140fc850d0bfe 0x1a043f98ceb149a 0x5f44af82590082))) (q (q (w 0x66c4ae83ad1576 0x69400283d306ee 0x14240148051007a 0x16600286910076) (w 0xca037c9c504f9 0x1f6c3f3403380b2 0xc840f883b106f2 0x1a54598830d165a)) (q (w 0x2e443db40598cf2 0x14401e83d3034a 0x21ac00285090052 0x218443288a100b2) (w 0x140cd80d30066 0x1d41ea84048067 0x150c1508b8108ee 0x1bf439f80070e86))))) (q (q (q (q (w 0x16612681e70e82 0x1be33c806f1235 0x1ce34a87db0e7d 0x2cc412c805900dd) (w 0x231c0cd895d075a 0x1660028377116e 0xeb4598825900dd 0x16ec1bb819b12ba)) (q (w 0x16600288b700b2 0xf41e981a504f5 0x14469850900a2 0x66c1d6833700b2) (w 0x11040e0406f86ee 0x440128017001a 0x1fcc08281090e66 0xa740208777154a))) (q (q (w 0x14401e81a50f92 0x66c01d8509131a 0xcdc12c88d3118e 0xddc45b85bb1182) (w 0x25741d6806f000a 0x21a402c83770336 0x4603580d30066 0xd4284893b0079)) (q (w 0xd540028cdf0092 0x1be4032824e8067 0x257c470876b0a1a 0xf2028c03b154a) (w 0x1cc27185e91312 0x1441bd837d009a 0x1a5401a87b91276 0x2cb443c8cdf06aa)))) (q (q (q (w 0x21d4019887f0cf2 0xf2019c87d000a 0x1402480598a12 0x179c02b80508093) (w 0x14e4131899f12e6 0x14633c88e1138a 0xcdc00484f1139d 0x139424d803d07a6)) (q (w 0xdf402684e309ce 0x337c024887f00a2 0x6540cc80150f72 0x216443c887d0066) (w 0x34c035801110ea 0x55c0014009800a 0x14340128a5b001a 0x33ac023802f0062))) (q (q (w 0x106c020813f0076 0x96455d8aa50b7e 0x19c08483b1075a 0x1f7c4518377114e) (w 0x296a001c0050016 0x106c1eb813f005e 0x115c37f845b0b72 0x2cc4491891b0e7e)) (q (w 0x2aec12c81090006 0x229c1d883ad00ce 0xddc00587df154a 0x162001c0051146) (w 0x1a2008c0050052 0x248c28680258076 0x6540ac8011115a 0x22ac439800b0006)))))) (q (q (q (q (w 0xe069800910be 0xb4004c01b003d 0x6095866b0002 0x28c1db40038006) (w 0x1c40b68043034e 0x10c02e80130046 0xc009c0150056 0x640294003817e)) (q (w 0xe01b80028033 0x2402284ed103d 0x14840ab81b702ce 0x22ea004c005096e) (w 0xc00288b70042 0x7e00180268037 0xc008803513fd 0x842dc819b0516))) (q (q (w 0x2d4c0d685488023 0x18a438380db1952 0x4402a84fb0af6 0x34c00280030042) (w 0x6400d8003009e 0x235404888d28023 0x7a008c0030022 0x66036800b8016)) (q (w 0x94294852f016d 0xec3e682c1034a 0xd400fc0030042 0x64069819b0516) (w 0x152011c01b0b72 0x8e0018023006e 0xa92013c3751959 0x2f2446380071626)))) (q (q (q (w 0x2b435080270e82 0x1e0cd8175118e 0x1c3e481a50049 0x442b180d30a62) (w 0x6c2dd886911aa 0x1e00180230032 0x1844007899903b9 0x7400b824509c6)) (q (w 0x224396806100fe 0x4436e851f0cc6 0x1c031802311aa 0x7a000c0010006) (w 0x2274004806301b2 0xc00088c50cce 0x16010800b000a 0x19542fc89c1002d))) (q (q (w 0x16c049805f04ea 0x34025803902f6 0xec0ab8407140e 0x198400a8531134a) (w 0x4460860b063e 0x2fc001800511aa 0x220401f802a8003 0xe01080030002)) (q (w 0xc000801310f9 0x17e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h20 h28 h36 h44 h58 h59 h64 h78 h79 h92 h100 h106 h107 h120 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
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
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3990,(R u1 Z3 1),(R u1 Z3 1)⟩,Z956,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2823⟩,⟨⟨Z179,Z4078,Z179,Z179⟩,(R u21 Z1141 21),(R u120 Z2051 120),(R u57 Z3118 57)⟩,⟨(R u106 (R u78 Z504 78) 106),Z1355,(R u78 Z2370 78),Z3326⟩,⟨(R u79 Z761 79),(R Z1577 u15 15),Z2579,Z3746⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1016,(R u101 Z1895 101),(R u120 Z2888 120)⟩,⟨⟨(R u79 Z335 79),Z4102,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1205 u20 20) u56 56),(R u107 Z2202 107),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z550 79),(R u21 Z1452 21),(R u107 (R u79 Z2415 79) 107),Z3445⟩,⟨(R (R Z801 u14 14) u15 15),(R u79 Z1598 79),(R (R Z2619 u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4034,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨⟨Z406,Z4151,Z406,Z406⟩,(R u120 Z1227 120),(R u107 Z2259 107),Z3242⟩,⟨(R Z612 u92 92),Z1513,(R (R Z2457 u44 44) u176 176),Z3525⟩,⟨Z822,(R Z1658 u92 92),(R u120 Z2674 120),Z3910⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4057,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),(R u101 Z1995 101),(R u121 Z3036 121)⟩,⟨(R (R Z481 u14 14) u42 42),Z1293,(R Z2325 u105 105),Z3300⟩,⟨(R u78 Z703 78),Z1541,Z2488,Z3641⟩,⟨Z920,(R Z1761 u100 100),(R u101 (R u85 Z2745 85) 101),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4000,(R u1 Z11 1),(R u1 Z11 1)⟩,Z968,(R u37 Z1874 37),(R Z2830 u56 56)⟩,⟨⟨(R Z191 u100 100),Z4088,(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z1154 u151 151),(R Z2059 u100 100),(R u121 Z3143 121)⟩,⟨Z520,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u106 (R u78 Z2374 78) 106),Z3384⟩,⟨(R u79 Z771 79),Z1583,(R Z2589 u122 122),Z3755⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4018 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1027,(R u101 (R Z1904 u69 69) 101),(R u120 Z2894 120)⟩,⟨⟨(R u79 Z346 79),Z4136,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u120 Z1215 120),(R u107 Z2206 107),(R Z3206 u122 122)⟩,⟨(R u107 (R u79 Z556 79) 107),(R Z1470 u157 157),(R u107 (R u79 Z2421 79) 107),Z3489⟩,⟨(R u79 (R u78 Z807 78) 79),Z1609,Z2640,Z3866⟩⟩,⟨⟨⟨Z87,Z4041,Z87,Z87⟩,(R u85 Z1065 85),Z1957,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u1 Z420 1),Z4157,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1242 57),(R u37 Z2278 37),Z3260⟩,⟨(R Z616 u92 92),(R Z1524 u14 14),Z2469,Z3551⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1677 1) 37),Z2682,Z3915⟩⟩,⟨⟨⟨Z139,Z4062,Z139,Z139⟩,(R u85 Z1106 85),(R u101 Z1999 101),(R u121 Z3040 121)⟩,⟨(R u106 Z489 106),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2351 u14 14) u42 42),Z3306⟩,⟨(R u78 Z709 78),(R u78 Z1545 78),Z2537,Z3663⟩,⟨Z924,(R Z1791 u43 43),Z2771,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4004,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R u37 Z1882 37),(R u120 Z2840 120)⟩,⟨⟨(R u78 Z288 78),Z4092,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1167 85),(R u106 Z2156 106),Z3158⟩,⟨Z541,(R Z1388 u92 92),Z2390,Z3417⟩,⟨(R u79 Z775 79),(R u79 Z1587 79),Z2594,Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4025 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1037 u92 92),(R u37 Z1908 37),(R u120 Z2902 120)⟩,⟨⟨(R Z375 u136 136),Z4141,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1219,(R u107 (R Z2219 u105 105) 107),Z3211⟩,⟨Z566,(R u85 Z1490 85),(R u107 (R u79 Z2427 79) 107),Z3501⟩,⟨(R u79 Z811 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2644,Z3899⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4045,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1073 85),(R u37 Z1961 37),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z440 65),Z4161,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1265 121),(R u37 Z2287 37),Z3291⟩,⟨(R u79 (R u78 Z645 78) 79),Z1530,Z2478,Z3604⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1704 65) 101),(R u120 Z2691 120),Z3921⟩⟩,⟨⟨⟨Z152,Z4066,Z152,Z152⟩,(R u85 Z1111 85),(R u36 Z2022 36),(R (R Z3100 u92 92) u122 122)⟩,⟨(R u78 Z496 78),Z1331,(R u78 Z2359 78),Z3313⟩,⟨(R u78 Z720 78),Z1554,Z2551,Z3670⟩,⟨Z929,(R Z1814 u100 100),(R u120 Z2791 120),(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,Z983,(R u101 Z1890 101),Z2850⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4098,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1180,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3178⟩,⟨(R u107 (R u79 Z545 79) 107),(R Z1392 u92 92),Z2411,Z3425⟩,⟨Z795,Z1592,Z2613,Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4029 u20 20),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1041 u92 92),(R u101 Z1932 101),(R u120 Z2908 120)⟩,⟨⟨Z402,Z4146,Z402,Z402⟩,(R u120 Z1223 120),(R u107 (R u106 Z2252 106) 107),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1501,Z2439,Z3519⟩,⟨(R u78 Z816 78),(R Z1654 u92 92),Z2649,Z3903⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),(R u101 Z1985 101),(R u121 Z3026 121)⟩,⟨(R Z455 u105 105),(R u121 Z1277 121),(R u101 Z2310 101),(R u120 Z3295 120)⟩,⟨(R u78 Z654 78),Z1537,Z2484,Z3612⟩,⟨Z901,(R Z1737 u42 42),(R u37 (R u21 Z2719 21) 37),Z3925⟩⟩,⟨⟨⟨Z172,Z4073,Z172,Z172⟩,(R u21 Z1130 21),(R Z2035 u56 56),(R u57 Z3106 57)⟩,⟨(R u106 Z500 106),(R Z1339 u122 122),(R u106 Z2366 106),Z3321⟩,⟨(R u79 Z753 79),Z1562,(R (R Z2565 u58 58) u178 178),Z3703⟩,⟨Z936,(R u36 Z1831 36),(R u120 Z2795 120),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3991,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z957 u20 20),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2824⟩,⟨⟨Z181,Z4085,Z181,Z181⟩,(R u21 Z1142 21),Z2052,(R u121 Z3132 121)⟩,⟨(R u106 Z505 106),Z1358,(R u78 Z2371 78),Z3327⟩,⟨(R u79 Z762 79),(R Z1579 u15 15),Z2583,Z3749⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4015,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1018,(R u101 Z1896 101),(R u120 Z2889 120)⟩,⟨⟨Z336,Z4133,Z336,Z336⟩,(R (R Z1208 u20 20) u56 56),(R u107 Z2203 107),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u107 (R u79 Z551 79) 107),(R u21 Z1456 21),Z2416,Z3470⟩,⟨(R u79 (R u78 Z804 78) 79),(R u79 Z1599 79),(R (R Z2620 u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4035,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z408 1),Z4152,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1228 120),(R u106 Z2262 106),Z3247⟩,⟨Z613,Z1515,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3545⟩,⟨Z823,Z1659,Z2677,Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4058,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),(R u101 Z1996 101),(R u121 (R u107 Z3037 107) 121)⟩,⟨(R (R Z484 u14 14) u42 42),Z1294,Z2329,(R u120 Z3301 120)⟩,⟨(R u78 Z705 78),(R u78 Z1542 78),(R u57 Z2490 57),Z3645⟩,⟨Z921,Z1765,(R u101 (R u85 Z2746 85) 101),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4001,(R u1 Z15 1),(R u1 Z15 1)⟩,Z969,(R u37 Z1875 37),(R u120 Z2837 120)⟩,⟨⟨(R u78 Z284 78),Z4089,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1156 85),(R u57 Z2083 57),(R u121 Z3144 121)⟩,⟨(R (R Z534 u15 15) u43 43),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u78 Z2375 78),Z3385⟩,⟨(R u79 Z772 79),Z1584,(R Z2591 u122 122),Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4019 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1031,Z1905,(R u120 Z2896 120)⟩,⟨⟨(R Z349 u69 69),Z4138,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1216,(R u107 Z2214 107),(R Z3207 u122 122)⟩,⟨(R u107 (R u79 Z557 79) 107),(R u85 Z1475 85),(R u79 Z2424 79),Z3491⟩,⟨(R u79 Z808 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2641,Z3868⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R u85 Z1066 85),Z1958,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z421 1),Z4158,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1245 57),(R u37 Z2281 37),Z3261⟩,⟨(R Z617 u92 92),(R Z1525 u14 14),Z2472,Z3598⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1678 1) 37),(R u120 Z2684 120),Z3916⟩⟩,⟨⟨⟨Z141,Z4063,Z141,Z141⟩,(R u85 Z1107 85),Z2009,(R u121 (R u107 Z3041 107) 121)⟩,⟨(R u78 Z491 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2354 u14 14) u42 42),(R u120 Z3307 120)⟩,⟨(R u78 Z713 78),(R u78 Z1546 78),Z2541,Z3665⟩,⟨Z925,(R u107 Z1808 107),(R Z2776 u56 56),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4005,(R u65 Z21 65),(R u65 Z21 65)⟩,Z979,(R u37 Z1885 37),(R u120 Z2841 120)⟩,⟨⟨(R u78 Z290 78),Z4093,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1168 85),(R u106 Z2158 106),Z3166⟩,⟨(R u107 Z542 107),(R Z1389 u92 92),(R (R Z2404 u15 15) u43 43),Z3418⟩,⟨(R u79 Z776 79),Z1588,Z2606,Z3810⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4026 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1038,(R u37 Z1910 37),(R u120 Z2903 120)⟩,⟨⟨(R Z379 u136 136),Z4142,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1220,(R u107 (R Z2220 u105 105) 107),Z3226⟩,⟨Z567,(R u85 Z1493 85),(R u79 Z2428 79),Z3505⟩,⟨(R u79 Z812 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2645,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4047,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z443 65),Z4165,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1268 121),(R u37 Z2290 37),(R u120 Z3292 120)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1532 78),Z2481,Z3608⟩,⟨(R u85 (R u65 Z873 65) 85),Z1712,Z2700,(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4070,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1112 85),(R u36 Z2024 36),(R (R Z3101 u92 92) u122 122)⟩,⟨(R u78 Z497 78),(R (R Z1336 u92 92) u122 122),(R u106 Z2361 106),Z3317⟩,⟨(R u78 Z721 78),Z1557,Z2560,Z3694⟩,⟨Z930,(R u36 Z1819 36),(R u120 Z2792 120),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,Z984,(R u101 Z1891 101),Z2852⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4099,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1182,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z546,Z1393,(R u79 Z2412 79),Z3427⟩,⟨Z796,(R u79 Z1595 79),(R (R Z2615 u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4031 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),(R u101 Z1933 101),(R u120 Z2909 120)⟩,⟨⟨Z403,Z4147,Z403,Z403⟩,(R u120 Z1224 120),(R u107 (R u106 Z2253 106) 107),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1504,Z2444,Z3521⟩,⟨(R u78 Z817 78),(R Z1655 u92 92),(R u36 Z2650 36),Z3904⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R u121 Z3027 121)⟩,⟨Z459,(R u121 Z1280 121),(R u101 Z2311 101),Z3297⟩,⟨(R u79 Z656 79),(R u78 Z1538 78),Z2485,Z3613⟩,⟨Z903,(R u106 Z1755 106),(R u37 (R u21 Z2720 21) 37),Z3926⟩⟩,⟨⟨⟨Z173,Z4074,Z173,Z173⟩,(R u21 Z1131 21),(R u120 Z2045 120),(R u57 Z3111 57)⟩,⟨(R u106 Z501 106),(R (R Z1340 u92 92) u122 122),(R u106 Z2367 106),Z3322⟩,⟨(R u79 Z754 79),Z1566,(R (R Z2566 u58 58) u178 178),Z3706⟩,⟨Z953,(R u36 Z1837 36),Z2797,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3992,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z959 u20 20),(R (R (R u36 Z1844 36) u44 44) u164 164),(R Z2827 u56 56)⟩,⟨⟨Z184,Z4086,Z184,Z184⟩,(R u21 Z1143 21),(R u120 Z2053 120),(R u121 Z3137 121)⟩,⟨Z512,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 Z2372 106),Z3328⟩,⟨(R u79 Z764 79),Z1580,Z2586,Z3752⟩⟩,⟨⟨⟨Z35,Z4016,Z35,Z35⟩,Z1022,(R u101 Z1898 101),(R u120 Z2890 120)⟩,⟨⟨(R u79 Z343 79),Z4134,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1213,(R u107 Z2204 107),Z3188⟩,⟨(R u107 Z554 107),(R u21 Z1458 21),(R u79 Z2418 79),Z3473⟩,⟨(R u79 (R u78 Z805 78) 79),Z1601,Z2630,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4036,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z414 1),Z4153,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1235,(R u106 Z2265 106),Z3258⟩,⟨(R Z614 u92 92),Z1518,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3546⟩,⟨Z830,(R u37 (R u1 Z1666 1) 37),(R u120 Z2678 120),Z3912⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4059,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),(R u101 Z1997 101),(R u121 Z3038 121)⟩,⟨(R u78 Z486 78),Z1305,Z2332,(R u120 Z3304 120)⟩,⟨(R u78 Z706 78),(R u78 Z1543 78),Z2511,Z3651⟩,⟨Z922,(R u36 Z1771 36),Z2753,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4002,(R u1 Z16 1),(R u1 Z16 1)⟩,Z970,(R u37 Z1878 37),(R u120 Z2838 120)⟩,⟨⟨Z286,Z4090,Z286,Z286⟩,(R u85 Z1157 85),(R (R Z2086 u42 42) u43 43),(R u121 Z3150 121)⟩,⟨(R (R Z538 u15 15) u43 43),Z1384,Z2382,Z3412⟩,⟨(R u79 Z773 79),(R u79 Z1585 79),(R Z2592 u122 122),Z3765⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4020 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1034,(R u37 Z1906 37),(R u120 Z2899 120)⟩,⟨⟨Z353,Z4139,Z353,Z353⟩,(R u120 Z1217 120),(R u107 (R Z2217 u105 105) 107),(R Z3209 u122 122)⟩,⟨(R u107 Z558 107),(R u85 Z1482 85),(R u107 Z2425 107),Z3496⟩,⟨(R u79 Z809 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2642,Z3895⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4043,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1068 85),(R u37 Z1959 37),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z434 65),Z4159,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1248 57),(R u37 Z2284 37),Z3262⟩,⟨Z618,Z1527,Z2475,Z3602⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1692 65) 101),(R u120 Z2686 120),Z3917⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4064,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1108 85),Z2011,Z3052⟩,⟨(R u106 (R u78 Z492 78) 106),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 Z2356 106),(R u120 Z3308 120)⟩,⟨(R u78 Z718 78),Z1548,Z2547,Z3666⟩,⟨Z926,(R u107 Z1809 107),(R Z2777 u56 56),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,(R u37 (R Z1888 u5 5) 37),(R u120 Z2842 120)⟩,⟨⟨(R u78 Z293 78),Z4094,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1170 85),(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3167⟩,⟨(R u79 Z543 79),(R Z1390 u92 92),(R (R Z2408 u15 15) u43 43),Z3420⟩,⟨Z777,(R u79 Z1589 79),Z2607,Z3811⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4027 u20 20),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1039 u92 92),(R u37 Z1911 37),(R u120 Z2906 120)⟩,⟨⟨Z400,Z4143,Z400,Z400⟩,(R u120 Z1221 120),(R u107 (R Z2222 u105 105) 107),Z3231⟩,⟨Z570,Z1496,Z2435,Z3506⟩,⟨(R u79 Z813 79),Z1646,Z2646,Z3901⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4048,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R u37 Z1970 37),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z446 65),Z4166,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1271 121),(R u37 Z2291 37),Z3293⟩,⟨(R u79 (R u78 Z648 78) 79),Z1533,Z2482,Z3610⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1724 36),(R u37 (R u21 Z2710 21) 37),Z3923⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4071,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1128,Z2026,(R (R Z3102 u92 92) u122 122)⟩,⟨(R u106 (R u78 Z498 78) 106),(R (R Z1337 u92 92) u122 122),(R u106 (R u78 Z2362 78) 106),Z3318⟩,⟨(R u78 Z722 78),Z1558,(R (R Z2562 u58 58) u178 178),Z3697⟩,⟨Z932,(R u36 Z1822 36),(R u120 Z2793 120),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,Z985,(R u101 Z1892 101),Z2858⟩,⟨⟨(R u79 Z331 79),Z4100,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1190,(R (R u106 Z2169 106) u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u107 Z547 107),Z1447,(R u107 Z2413 107),Z3428⟩,⟨Z797,(R u79 Z1596 79),(R (R Z2616 u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4032 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1046 21),(R u101 Z1934 101),(R u120 Z2910 120)⟩,⟨⟨Z404,Z4148,Z404,Z404⟩,Z1225,(R u107 Z2255 107),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1507,Z2450,Z3522⟩,⟨(R u78 Z819 78),Z1656,(R u36 Z2655 36),Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4052,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R u101 Z1987 101),(R u121 (R u107 Z3028 107) 121)⟩,⟨Z462,Z1282,(R u101 Z2316 101),(R u120 Z3298 120)⟩,⟨(R u78 Z698 78),Z1539,Z2486,Z3632⟩,⟨(R Z904 u20 20),(R u106 Z1756 106),(R u101 (R u85 Z2736 85) 101),Z3927⟩⟩,⟨⟨⟨Z175,Z4076,Z175,Z175⟩,(R u21 Z1133 21),Z2046,(R u57 Z3112 57)⟩,⟨(R u78 Z502 78),Z1341,(R u106 (R u78 Z2368 78) 106),Z3323⟩,⟨(R u79 Z756 79),Z1571,(R (R Z2567 u58 58) u178 178),Z3742⟩,⟨Z954,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2804,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3999,(R u1 Z9 1),(R u1 Z9 1)⟩,Z967,(R u37 Z1873 37),(R Z2829 u56 56)⟩,⟨⟨(R Z189 u100 100),Z4087,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1144 21),(R u120 Z2057 120),(R u121 Z3138 121)⟩,⟨Z515,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u106 (R u78 Z2373 78) 106),Z3357⟩,⟨(R u79 Z765 79),(R u79 Z1582 79),(R Z2588 u122 122),Z3753⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4017 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1025,(R u101 Z1901 101),(R u120 Z2893 120)⟩,⟨⟨(R u79 Z344 79),Z4135,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1214,(R u107 Z2205 107),(R Z3205 u122 122)⟩,⟨(R u79 Z555 79),(R u21 Z1462 21),(R u107 Z2420 107),Z3488⟩,⟨(R u79 (R u78 Z806 78) 79),Z1606,Z2639,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1064 85),(R u101 Z1940 101),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z415 1),Z4156,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1239 57),Z2276,Z3259⟩,⟨(R Z615 u92 92),(R Z1521 u14 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3547⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),(R u120 Z2680 120),Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4060,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),(R u101 Z1998 101),(R u121 (R u107 Z3039 107) 121)⟩,⟨Z488,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2343,(R u120 Z3305 120)⟩,⟨(R u78 Z707 78),Z1544,(R u121 Z2516 121),Z3661⟩,⟨Z923,(R u36 Z1775 36),Z2770,Z3935⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4003,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z971,(R u37 Z1879 37),(R u120 Z2839 120)⟩,⟨⟨(R u78 Z287 78),Z4091,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1166 85),(R u106 Z2154 106),Z3155⟩,⟨(R u79 Z539 79),Z1387,Z2385,Z3415⟩,⟨(R u79 Z774 79),Z1586,(R Z2593 u122 122),Z3769⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4021 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1036 u92 92),(R u37 Z1907 37),(R u120 Z2900 120)⟩,⟨⟨Z372,Z4140,Z372,Z372⟩,(R u120 Z1218 120),(R u107 (R Z2218 u105 105) 107),(R Z3210 u122 122)⟩,⟨Z565,(R u85 Z1487 85),(R u107 (R u79 Z2426 79) 107),Z3500⟩,⟨(R u79 Z810 79),(R (R Z1630 u64 64) u160 160),Z2643,Z3898⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4044,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1069 85),(R u37 Z1960 37),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z437 65),Z4160,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1251 57),(R u37 Z2285 37),Z3263⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u78 Z1529 78),Z2476,Z3603⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1698 65) 101),Z2688,Z3920⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4065,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1109 85),(R u36 Z2016 36),(R Z3099 u122 122)⟩,⟨(R u106 Z495 106),Z1319,Z2358,(R u120 Z3310 120)⟩,⟨(R u78 Z719 78),Z1553,Z2548,Z3668⟩,⟨Z927,(R u107 Z1811 107),(R u120 Z2790 120),(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,Z982,(R u101 Z1889 101),Z2849⟩,⟨⟨(R Z296 u69 69),Z4097,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1171 85),(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3168⟩,⟨(R u79 Z544 79),(R Z1391 u92 92),(R u107 Z2409 107),Z3424⟩,⟨Z794,(R u79 Z1591 79),Z2610,Z3813⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4028 u20 20),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1040 u92 92),(R u37 Z1913 37),(R u120 Z2907 120)⟩,⟨⟨Z401,Z4145,Z401,Z401⟩,Z1222,(R u107 (R u106 Z2250 106) 107),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z576,Z1500,Z2437,Z3517⟩,⟨(R u78 Z815 78),(R Z1653 u92 92),Z2647,Z3902⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4049,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1077 21),(R u37 Z1972 37),(R (R u121 (R Z2945 u105 105) 121) u122 122)⟩,⟨⟨(R u65 Z449 65),Z4167,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1274 121),(R u101 Z2304 101),Z3294⟩,⟨(R u78 Z651 78),(R u78 Z1536 78),Z2483,Z3611⟩,⟨Z883,(R u36 Z1728 36),(R u37 (R u21 Z2716 21) 37),Z3924⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4072,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1129,(R u36 Z2029 36),Z3105⟩,⟨Z499,(R (R Z1338 u92 92) u122 122),(R u78 Z2365 78),Z3319⟩,⟨(R u78 Z723 78),Z1560,(R (R Z2563 u58 58) u178 178),Z3701⟩,⟨Z934,(R u36 Z1825 36),(R u120 Z2794 120),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,Z988,(R u101 Z1894 101),(R u120 Z2887 120)⟩,⟨⟨(R u79 Z334 79),Z4101,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1196,(R u107 Z2201 107),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u107 Z548 107),(R u21 Z1449 21),(R u107 Z2414 107),Z3443⟩,⟨(R (R Z798 u14 14) u15 15),Z1597,(R (R Z2618 u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4033 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),(R u101 Z1936 101),(R u120 Z2911 120)⟩,⟨⟨Z405,Z4149,Z405,Z405⟩,(R u120 Z1226 120),(R u107 Z2256 107),Z3239⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1511,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩,⟨Z820,(R Z1657 u92 92),(R u36 Z2661 36),Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1082 21),(R u101 Z1988 101),(R u121 Z3029 121)⟩,⟨Z473,Z1288,(R u101 Z2317 101),(R u120 Z3299 120)⟩,⟨(R u78 Z700 78),(R u78 Z1540 78),Z2487,Z3639⟩,⟨(R Z906 u20 20),(R u106 Z1758 106),(R u101 (R u85 Z2742 85) 101),Z3931⟩⟩,⟨⟨⟨Z178,Z4077,Z178,Z178⟩,(R u21 Z1140 21),(R u120 Z2047 120),(R u57 Z3117 57)⟩,⟨(R u106 (R u78 Z503 78) 106),Z1353,Z2369,Z3325⟩,⟨(R u79 Z759 79),(R Z1574 u15 15),Z2577,Z3745⟩,⟨Z955,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2806,Z3989⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
