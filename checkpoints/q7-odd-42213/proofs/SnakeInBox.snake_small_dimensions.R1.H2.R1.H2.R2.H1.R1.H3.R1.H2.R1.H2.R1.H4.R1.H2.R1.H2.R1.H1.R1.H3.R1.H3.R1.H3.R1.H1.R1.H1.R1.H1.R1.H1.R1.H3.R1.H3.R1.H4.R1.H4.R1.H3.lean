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
private def s2522652 : Store4 := (node (node (node (node (node (lf 57349) (lf 1925307) (lf 6107586579) (lf 3260715)) (node (lf 92919001391241) (lf 29140413874196) (lf 12913288357932669026382) (lf 105562780467216)) (node (lf 100615582834823) (lf 140200551866551) (lf 131407143297191) (lf 15033761888)) (node (lf 1581217) (lf 876635) (lf 114248139091603012690067514) (lf 126458199326806))) (node (node (lf 1409359877) (lf 15906349229) (lf 47834259308566) (lf 3178821)) (node (lf 13892968591) (lf 104465886920854) (lf 17114587351) (lf 105563317338136)) (node (lf 17593863946260) (lf 1153027620231151792) (lf 876643) (lf 876596)) (node (lf 1335331) (lf 7315628109) (lf 140754603065566) (lf 983140))) (node (node (lf 1543577607) (lf 1450033) (lf 6376104027) (lf 3342675)) (node (lf 10403094675) (lf 68723570860085) (lf 123709890896033) (lf 12214255651)) (node (lf 1532059) (lf 11953940561512599404548) (lf 13503516619794991923246) (lf 139650191573046)) (node (lf 56628540203047) (lf 5302181903) (lf 3293443) (lf 17046683772))) (node (node (lf 13356032135) (lf 11879686289) (lf 15101305051) (lf 3309933)) (node (lf 30238247673875) (lf 69823350956079) (lf 486445941139456068) (lf 876579)) (node (lf 12819062927) (lf 963883583311200390) (lf 1071986469257216176) (lf 819267)) (node (lf 128104984289447) (lf 53331750412305) (lf 3326231) (lf 128104984289447)))) (node (node (node (lf 548871) (lf 4094042157) (lf 1777861) (lf 3211569)) (node (lf 112709673787525) (lf 34638307680279) (lf 15101321435) (lf 123154966773776)) (node (lf 14429642899) (lf 17114325175) (lf 127558852591782) (lf 1925288)) (node (lf 15100813465) (lf 1794253) (lf 68726792364093) (lf 14362312790))) (node (node (lf 4630683653) (lf 4228259887) (lf 122609976533143) (lf 3227975)) (node (lf 6493974569610265067656) (lf 4094124059) (lf 53332690051153) (lf 123155503644696)) (node (lf 119307280507017) (lf 1153027620096835744) (lf 1941613) (lf 17046683700)) (node (lf 811043) (lf 14832738501) (lf 140203706269886) (lf 15772467302))) (node (node (lf 4764917767) (lf 1369129474381414416) (lf 6376087635) (lf 3293533)) (node (lf 29138736029715) (lf 68723570810925) (lf 8302034753247350751392) (lf 548899)) (node (lf 846764701211852940) (lf 5839118407) (lf 16040911023) (lf 123158187999296)) (node (lf 100617059377319) (lf 14027448519) (lf 3211529) (lf 100617059377319))) (node (node (lf 1140924423) (lf 12953460881) (lf 1843421) (lf 3285391)) (node (lf 47832447000599) (lf 11732696719620923932718) (lf 486445941139210276) (lf 983075)) (node (lf 999903581619568790) (lf 5436399625) (lf 1007715) (lf 876611)) (node (lf 8560081976655523119240) (lf 6510223377) (lf 3293473) (lf 8560081976655523119240)))) (node (node (node (lf 1335429) (lf 7315365933) (lf 120960776175764) (lf 3326269)) (node (lf 13758472325) (lf 34088551858198) (lf 140202833862863) (lf 9664659472)) (node (lf 14429905047) (lf 35738356260897) (lf 66527500755045) (lf 12214255668)) (node (lf 10805780625) (lf 1925327) (lf 68726725247036) (lf 15033262176))) (node (node (lf 11074084997) (lf 7449468967) (lf 118761685827734) (lf 3260747)) (node (lf 7674638256168252850312) (lf 8254906427) (lf 53332622934096) (lf 15771828248)) (node (lf 972865490711134356) (lf 680003) (lf 13429720636300764741676) (lf 117659958689846)) (node (lf 29140078338053) (lf 15906480269) (lf 17248821441) (lf 983147))) (node (node (lf 10134560903) (lf 106114751783057) (lf 14967087323) (lf 3293535)) (node (lf 10268876947) (lf 12953559227) (lf 9445746396616225063072) (lf 14362001443)) (node (lf 990895282450497676) (lf 6912794631) (lf 17248936169) (lf 15772155968)) (node (lf 127005875314855) (lf 14966972615) (lf 3227925) (lf 127005875314855))) (node (node (lf 1677860873) (lf 3959873587) (lf 53332690034775) (lf 3187075)) (node (lf 10256777027746147745798) (lf 140200686117051) (lf 56631493189671) (lf 17046683683)) (node (lf 35736342700049) (lf 57179302821896) (lf 811059) (lf 983107)) (node (lf 483373) (lf 14027448465) (lf 3309861) (lf 483373)))) (node (node (node (lf 1335443) (lf 15906250925) (lf 47834326425623) (lf 3277119)) (node (lf 9731956871) (lf 104465886920854) (lf 14967070935) (lf 10939990040)) (node (lf 18143619768341) (lf 35738289045536) (lf 15638257833) (lf 14362001460)) (node (lf 15100813457) (lf 6241787981) (lf 69827176546398) (lf 139653010145376))) (node (node (lf 11074183301) (lf 12819243183) (lf 123709622509721) (lf 3293521)) (node (lf 5570207763) (lf 12819325083) (lf 53332488618016) (lf 1376291)) (node (lf 1269787) (lf 1613893) (lf 1957999) (lf 12214689846)) (node (lf 10773348923200854310916) (lf 6376005711) (lf 3195139) (lf 17046683755))) (node (node (lf 11208351879) (lf 97318390276241) (lf 68725987057755) (lf 3228003)) (node (lf 1253525) (lf 35738356244535) (lf 59930162520101) (lf 819235)) (node (lf 12819112087) (lf 98531217821735768159698950) (lf 17248886993) (lf 14362001475)) (node (lf 8486322024707362447522) (lf 16040714383) (lf 3211543) (lf 8486322024707362447522))) (node (node (lf 92919001325703) (lf 29140480991253) (lf 69825498701903) (lf 10939924496)) (node (lf 118207768879251) (lf 12953575599) (lf 468430992672604198) (lf 12886278208)) (node (lf 1297071879269580816) (lf 745549) (lf 8389615707) (lf 17046683715)) (node (lf 1532077) (lf 15101206673) (lf 3326247) (lf 1532077))))) (node (node (node (node (lf 155653) (lf 1053944579064430754) (lf 12470404365078690807826) (lf 3309867)) (node (lf 756688309476966532) (lf 32988905898004) (lf 12913288357382577635406) (lf 9664225296)) (node (lf 118207768879239) (lf 17114325179) (lf 130857454854342) (lf 1376356)) (node (lf 1843361) (lf 12175328519692063703106) (lf 68727732019293) (lf 14362173526))) (node (node (lf 2483101701) (lf 15906218125) (lf 51682885550102) (lf 3227973)) (node (lf 927837190414786694) (lf 1531963) (lf 17114587343) (lf 10201096216)) (node (lf 13745371906056) (lf 1153027620231151776) (lf 1007723) (lf 1925172)) (node (lf 303139) (lf 14027432133) (lf 140754603065534) (lf 1015908))) (node (node (lf 2617319431) (lf 35737416622097) (lf 6241869907) (lf 3178845)) (node (lf 10403111059) (lf 35738221977645) (lf 141302345441489) (lf 12215148598)) (node (lf 1794203) (lf 13758931077) (lf 13503584176538449985582) (lf 12885450816)) (node (lf 56628540137479) (lf 7449862223) (lf 3318163) (lf 56628540137479))) (node (node (lf 7305658333200028598407) (lf 106114751733905) (lf 15101305051) (lf 3342701)) (node (lf 47830433718291) (lf 69823216705591) (lf 486445941139456036) (lf 1925155)) (node (lf 14966546575) (lf 1035941177349128326) (lf 1153052362329948336) (lf 1597540)) (node (lf 128104447385737) (lf 6510223437) (lf 3195163) (lf 128104447385737)))) (node (node (node (lf 286739) (lf 7315267629) (lf 14564237461) (lf 3244337)) (node (lf 11611021453) (lf 30239992635415) (lf 123710025162959) (lf 126453501706256)) (node (lf 118209782145171) (lf 17114325167) (lf 1071984270166769830) (lf 1376376)) (node (lf 12953329809) (lf 1925325) (lf 68727664902236) (lf 139652339056726))) (node (node (lf 4630814725) (lf 7449485359) (lf 122060287959238) (lf 3162443)) (node (lf 7674566190327676371080) (lf 8254890043) (lf 53332690051105) (lf 10201366552)) (node (lf 119307817394313) (lf 1597507) (lf 68726792429645) (lf 105565330604086)) (node (lf 1351843) (lf 15906480325) (lf 17249067233) (lf 15436021862))) (node (node (lf 4765048839) (lf 106114751783081) (lf 8255168603) (lf 3342685)) (node (lf 29138736029701) (lf 11658630518499585720364) (lf 9445746397716005191840) (lf 1597475)) (node (lf 990879889287708812) (lf 6912860231) (lf 17114718415) (lf 12885721152)) (node (lf 96218610196615) (lf 14966989007) (lf 3293449) (lf 96218610196615))) (node (node (lf 1677795335) (lf 3691421747) (lf 15101305037) (lf 3309935)) (node (lf 47832446984211) (lf 11732696719070832541742) (lf 1892455) (lf 1335416)) (node (lf 999903581619568782) (lf 5436383241) (lf 1007699) (lf 1925187)) (node (lf 1044928033423917192) (lf 12396644407632502292496) (lf 3178789) (lf 1044928033423917192)))) (node (node (node (lf 1597573) (lf 11879686309) (lf 1761367) (lf 3162431)) (node (lf 13758734477) (lf 30239925518358) (lf 15101321423) (lf 9664692240)) (node (lf 118209782145159) (lf 35738356162593) (lf 7047274597) (lf 12885426228)) (node (lf 12953329817) (lf 1053962173398220994) (lf 2089087) (lf 15772418144))) (node (node (lf 13221568645) (lf 4228243471) (lf 122060220711062) (lf 3293515)) (node (lf 7674638256168252833928) (lf 4501284810151336230938) (lf 436900847076114464) (lf 10201530392)) (node (lf 972861642219094152) (lf 811075) (lf 13429788191944845393964) (lf 123157516910646)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 141304291655872) (lf 1925240))) (node (node (lf 11208302727) (lf 12953460911) (lf 14967070875) (lf 3318163)) (node (lf 10268876947) (lf 12953559213) (lf 6913040483) (lf 14362632278)) (node (lf 990895282853150860) (lf 56630687948871) (lf 17248936113) (lf 12885884992)) (node (lf 127004935774343) (lf 16040714439) (lf 3277077) (lf 127004935774343))) (node (node (lf 9739988966106397196292) (lf 3691405331) (lf 69825498701915) (lf 3219847)) (node (lf 10256777044238822162438) (lf 106115691372719) (lf 61029808136231) (lf 17046986878)) (node (lf 53328528744465) (lf 57179973926920) (lf 679987) (lf 1597560)) (node (lf 483375) (lf 15101206733) (lf 3211559) (lf 483375)))) (node (node (node (lf 1597587) (lf 12684992677) (lf 52232641372183) (lf 3309887)) (node (lf 11745239183) (lf 12752183462) (lf 17114587355) (lf 11275534360)) (node (lf 13745439023113) (lf 35738154827808) (lf 1925227) (lf 15033172020)) (node (lf 15101075617) (lf 7315529805) (lf 69827176546366) (lf 15435874404))) (node (node (lf 13221798021) (lf 12819226791) (lf 15101272217) (lf 3162451)) (node (lf 5570224147) (lf 1548349) (lf 141302345490641) (lf 1376419)) (node (lf 155037179535378) (lf 6778626117) (lf 69826438291535) (lf 15772074038)) (node (lf 95119098552453) (lf 7449747535) (lf 3227907) (lf 17047576702))) (node (node (lf 13355835527) (lf 11879686313) (lf 68725987057741) (lf 3309923)) (node (lf 10268876933) (lf 69823350956091) (lf 55531981545509) (lf 1335396)) (node (lf 14966595727) (lf 127008023109831) (lf 17248886961) (lf 14362894422)) (node (lf 8486285992611741450374) (lf 8781650092566125265038) (lf 3227927) (lf 8486285992611741450374))) (node (node (lf 84122371432581) (lf 33538661720085) (lf 69825364451415) (lf 11275468816)) (node (lf 10268893319) (lf 140200686117039) (lf 495453140528185382) (lf 1376323)) (node (lf 1297089473536073744) (lf 647235) (lf 8389615675) (lf 17047249022)) (node (lf 1925293) (lf 1008921229322190992) (lf 3162411) (lf 1925293))))) (node (node (node (node (lf 548869) (lf 1417261) (lf 14832836805) (lf 3326251)) (node (lf 9731940485) (lf 1499191) (lf 123710025195735) (lf 13087408144)) (node (lf 118209782161559) (lf 12819292335) (lf 130857454854310) (lf 15436415078)) (node (lf 10805780625) (lf 1695949) (lf 68727732019261) (lf 15772336214))) (node (node (lf 4630585349) (lf 1433647) (lf 122610110881991) (lf 3293509)) (node (lf 1187857) (lf 4228358203) (lf 9371954918371161194702) (lf 13087473688)) (node (lf 17593863946248) (lf 9445602264933595480224) (lf 1941739) (lf 983092)) (node (lf 319523) (lf 14832771277) (lf 140754602934462) (lf 17046683748))) (node (node (lf 4764803079) (lf 35737416605713) (lf 8255152219) (lf 3244381)) (node (lf 84672462880915) (lf 68723839311925) (lf 141302345375905) (lf 12885426211)) (node (lf 12684845197) (lf 112163408068740) (lf 17114718439) (lf 13087801408)) (node (lf 10846928735012479320070) (lf 7449731087) (lf 3326211) (lf 10846928735012479320070))) (node (node (lf 1122313) (lf 12953460905) (lf 1810651) (lf 3211631)) (node (lf 30238247673863) (lf 69823216672815) (lf 468429893160960036) (lf 1335403)) (node (lf 855771900466610318) (lf 5436399685) (lf 1153052362061512880) (lf 15435874371)) (node (lf 792726454291169416) (lf 5436448785) (lf 3244315) (lf 792726454291169416)))) (node (node (node (lf 548883) (lf 4094009381) (lf 1777813) (lf 3178813)) (node (lf 13758505101) (lf 34638307581975) (lf 140202833862871) (lf 9664552976)) (node (lf 12282159239) (lf 9371810785588751548590) (lf 130857387475110) (lf 1376380)) (node (lf 15100813457) (lf 1695939) (lf 68727664902204) (lf 15033204832))) (node (node (lf 9463472261) (lf 4228243495) (lf 999917878962077846) (lf 3195211)) (node (lf 7674638247921714299016) (lf 4228341811) (lf 53332689952801) (lf 126454038577176)) (node (lf 720660063086346376) (lf 565315) (lf 68726792429613) (lf 12214362166)) (node (lf 1368227) (lf 13758931085) (lf 17249067201) (lf 15436054630))) (node (node (lf 2582715319200744800263) (lf 97318524493969) (lf 6376087579) (lf 3211615)) (node (lf 1243006692703223812) (lf 11658900736126696767532) (lf 9445746397716005126304) (lf 1335363)) (node (lf 990895282853200020) (lf 6912925767) (lf 17114718383) (lf 126456722931776)) (node (lf 127005338443943) (lf 16040730831) (lf 3244303) (lf 127005338443943))) (node (node (lf 1140924421) (lf 3959857203) (lf 1810637) (lf 3342703)) (node (lf 47832446984199) (lf 106115691405495) (lf 61029808365639) (lf 1015843)) (node (lf 999903581619536014) (lf 57179973926980) (lf 1007667) (lf 1597547)) (node (lf 1044931881915957384) (lf 15101206735) (lf 3195173) (lf 1044931881915957384)))) (node (node (node (lf 1335431) (lf 12685025453) (lf 52232641470535) (lf 3211583)) (node (lf 918828891648401540) (lf 34088551759894) (lf 17114603743) (lf 139647641436176)) (node (lf 7896026202252887867526) (lf 35738289143856) (lf 8121032807) (lf 548916)) (node (lf 15100813465) (lf 1679437) (lf 69827243663423) (lf 15033368672))) (node (node (lf 11074117765) (lf 7449600047) (lf 15101272279) (lf 3342667)) (node (lf 1204243) (lf 12819341499) (lf 53332622934048) (lf 10201563160)) (node (lf 972865490711134344) (lf 1614019) (lf 15906480301) (lf 12214632502)) (node (lf 55528894275589) (lf 1695823) (lf 3162371) (lf 1015915))) (node (node (lf 13355786375) (lf 11879702673) (lf 122060556427418) (lf 3342687)) (node (lf 1220755) (lf 105565801365676) (lf 106993846205060452603936802) (lf 15033172003)) (node (lf 12819112091) (lf 56630151012359) (lf 16040730801) (lf 12885917760)) (node (lf 127005875364007) (lf 13893165199) (lf 3293461) (lf 127005875364007))) (node (node (lf 84122371432583) (lf 33538661834789) (lf 53332690001999) (lf 3277179)) (node (lf 10268893331) (lf 12953575607) (lf 495453140528414790) (lf 1376308)) (node (lf 53330676293657) (lf 57179973910536) (lf 67076786634802) (lf 1015875)) (node (lf 876603) (lf 123709085556881) (lf 3227943) (lf 876603)))) (node (node (node (lf 873787397950718084) (lf 11611185293) (lf 51682885648454) (lf 3326271)) (node (lf 13892722831) (lf 12752183446) (lf 140202699579599) (lf 10200973336)) (node (lf 18143619768329) (lf 141300197744829) (lf 893035) (lf 819252)) (node (lf 106113677861009) (lf 6241755205) (lf 69827176415294) (lf 876644))) (node (node (lf 7231862348606289805445) (lf 11745419407) (lf 123159866687640) (lf 3227987)) (node (lf 3025491222364862709779) (lf 35738222026805) (lf 123709890961617) (lf 426019)) (node (lf 155037179789339) (lf 5167947781) (lf 69826438291503) (lf 12214796342)) (node (lf 94569074278532) (lf 6375989319) (lf 3252619) (lf 1015928))) (node (node (lf 11208417415) (lf 106114751766673) (lf 1567305453124927564) (lf 3178861)) (node (lf 1220741) (lf 35738356211759) (lf 59930430971941) (lf 15435874339)) (node (lf 10403111055) (lf 118211393151111) (lf 1153052362330144976) (lf 15033172035)) (node (lf 8486322024707295297670) (lf 1712209) (lf 3277079) (lf 8486322024707295297670))) (node (node (lf 92918464454789) (lf 32988906012708) (lf 69825364418639) (lf 9664102416)) (node (lf 12282175639) (lf 17114341567) (lf 495452590436827174) (lf 1597608)) (node (lf 1319065) (lf 745551) (lf 8523833435) (lf 123159664394326)) (node (lf 1433763) (lf 6107619411) (lf 3195179) (lf 1433763))))) (node (node (node (node (lf 155655) (lf 3288703013) (lf 14832836757) (lf 3178801)) (node (lf 95117487743109) (lf 34638307680295) (lf 140202833862875) (lf 117657408552976)) (node (lf 12282159251) (lf 140200551833775) (lf 1071984270166769830) (lf 1376363)) (node (lf 12953329817) (lf 1679555) (lf 68727731888189) (lf 14362280022))) (node (node (lf 2483200005) (lf 3288719399) (lf 119311441649815) (lf 3342661)) (node (lf 44533509398537) (lf 4094124083) (lf 1843297) (lf 117657945423896)) (node (lf 17593863929864) (lf 1153027620231053472) (lf 1958123) (lf 1015860)) (node (lf 417827) (lf 15906513101) (lf 1153061708313116862) (lf 15435915366))) (node (node (lf 2617434119) (lf 1369121227842879504) (lf 6241869851) (lf 3277149)) (node (lf 1220629) (lf 68723839311917) (lf 9445746397716005191888) (lf 12886237248)) (node (lf 14832328845) (lf 1630279) (lf 16040911055) (lf 117660629778496)) (node (lf 10847144907794593103878) (lf 4058707078566841466894) (lf 3350935) (lf 10847144907794593103878))) (node (node (lf 13745036271623) (lf 11879653521) (lf 15101305037) (lf 3244399)) (node (lf 47830433718279) (lf 11732417495893935570990) (lf 486444291670442020) (lf 1925283)) (node (lf 999887088542466190) (lf 4765294601) (lf 1153051262549885104) (lf 15436636262)) (node (lf 1044931881915957412) (lf 53331750395921) (lf 3211553) (lf 1044931881915957412)))) (node (node (node (lf 9518817198302440767492) (lf 7315234853) (lf 1810629) (lf 3277117)) (node (lf 11610988677) (lf 34088551858214) (lf 15101321431) (lf 15771762704)) (node (lf 14429642887) (lf 1581121) (lf 1908841) (lf 17047027838)) (node (lf 15101075617) (lf 1794255) (lf 68727664771132) (lf 126458870415456))) (node (node (lf 10000343173) (lf 3154436111) (lf 122060287959190) (lf 3244363)) (node (lf 7674638256168252850316) (lf 4228341787) (lf 53332555735073) (lf 10201423896)) (node (lf 7969714099905612644488) (lf 581699) (lf 68726792233005) (lf 13087719478)) (node (lf 1351717) (lf 14832738445) (lf 141304358772929) (lf 139653412798566))) (node (node (lf 9597689991) (lf 11879702697) (lf 4501428942933745877018) (lf 3244383)) (node (lf 1243022085866012676) (lf 11658900734477227950124) (lf 9445746397715736690848) (lf 1597603)) (node (lf 990895282853200012) (lf 5839052807) (lf 140203773452495) (lf 12885778496)) (node (lf 100616656707719) (lf 14027448463) (lf 3178773) (lf 100616656707719))) (node (node (lf 1677795333) (lf 3557187603) (lf 1826911) (lf 3252619)) (node (lf 10256632912558071889926) (lf 12953575611) (lf 61029808365607) (lf 1335420)) (node (lf 1318945) (lf 43985163288584) (lf 811091) (lf 1925315)) (node (lf 1044931881915941000) (lf 123709085573265) (lf 3227941) (lf 1044931881915941000)))) (node (node (node (lf 1597575) (lf 11879686285) (lf 52232641470487) (lf 3244351)) (node (lf 1216014781417381894) (lf 105015642742935) (lf 140202699612375) (lf 10200834072)) (node (lf 1253401) (lf 35738289143840) (lf 8121032805) (lf 1597492)) (node (lf 12953329809) (lf 5436448837) (lf 69826438225983) (lf 15033401440))) (node (node (lf 13221601413) (lf 4058562945784431820814) (lf 14564384921) (lf 3178833)) (node (lf 1543675923) (lf 12685107355) (lf 53332622835744) (lf 139648178307096)) (node (lf 972865490711117960) (lf 1630403) (lf 130307833036972) (lf 126456051843126)) (node (lf 10773132750418740527108) (lf 5436465223) (lf 3187075) (lf 1925244))) (node (node (lf 10134610055) (lf 106114751766697) (lf 1810525) (lf 3162467)) (node (lf 10268876933) (lf 1564735) (lf 59930162520133) (lf 15033720928)) (node (lf 14966595739) (lf 56630687883271) (lf 17248919785) (lf 139650862661696)) (node (lf 127005875298439) (lf 14966972559) (lf 3326229) (lf 127005875298439))) (node (node (lf 92918464454791) (lf 33538661834773) (lf 69825498701911) (lf 83572547584016)) (node (lf 100615582834835) (lf 140200686117047) (lf 495453140528414758) (lf 12215189558)) (node (lf 53330676293649) (lf 647245) (lf 8523849851) (lf 1597564)) (node (lf 10994736881380318609442) (lf 14027432081) (lf 3309863) (lf 10994736881380318609442)))) (node (node (node (lf 1089541) (lf 12684992653) (lf 51682885648406) (lf 3350935)) (node (lf 11745222791) (lf 12282282134) (lf 14967038159) (lf 100065759117336)) (node (lf 18143619751945) (lf 869299194305052832) (lf 909419) (lf 15435874356)) (node (lf 123708011454617) (lf 7315497029) (lf 69826371108926) (lf 1925220))) (node (node (lf 1105927) (lf 8781505959783715618958) (lf 1794139) (lf 3277139)) (node (lf 10134659219) (lf 68723839311931) (lf 141302345474257) (lf 1335348)) (node (lf 1269907) (lf 6778560517) (lf 13503584176538450182222) (lf 12214829110)) (node (lf 1368103) (lf 7449731143) (lf 3260675) (lf 17046683768))) (node (node (lf 13355901063) (lf 12953460909) (lf 1567320846287716428) (lf 3244397)) (node (lf 1237015) (lf 69823350956087) (lf 59930162274341) (lf 15436374118)) (node (lf 12819062935) (lf 127008023044231) (lf 1153052362330144944) (lf 15033983072)) (node (lf 92919941079177) (lf 6510223439) (lf 3293463) (lf 92919941079177))) (node (node (lf 92919001325701) (lf 32988906012692) (lf 12913153249393756520526) (lf 100065222246416)) (node (lf 14429659287) (lf 12819325111) (lf 128108608413863) (lf 14362673238)) (node (lf 1319057) (lf 745539) (lf 8523833403) (lf 14362116182)) (node (lf 1925295) (lf 5839151123) (lf 3244331) (lf 1925295))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10722c0c5230b01 0x15dc2ce47c3869a 0x86c10e81488f8b 0xbc417d8202843b) (w 0x1f1e2b5859c85e3 0x6e23e4c3ad0129 0x3c2da85b70bd6 0x1f3607481208f97)) (q (w 0xa423e7c0710249 0x12241c947d18ada 0x15cc20f47d38926 0x1f5e13582908fab) (w 0x723ecc0ff085d 0x1d523edc0f501f6 0x4d23eec797031e 0xbe410147df8312))) (q (q (w 0x61c09a47e185de 0x1f9626984f48fc7 0x1c023f3c6730c59 0xc2c10147e98876) (w 0x1fb633985fc8fd7 0x1d023f7c56f0839 0xa623f8c2fd05ea 0xc2414e47f38612)) (q (w 0x1fde2bb85988feb 0x16623fcc48f085d 0x1ff620e87fb8ad6 0x16723ffc5770b35) (w 0x200e2bb880185be 0x3ba2f1c6730bc5 0x5f40b248058bb2 0x202612b8202900f)))) (q (q (q (w 0xa3a405c26b0501 0xca2117c233045e 0xb5c18c480d84ca 0x170e2e185de901f) (w 0xe0c30186530c65 0x73c14f45df83ee 0xf041e287fc9023 0x61c17e83268783)) (q (w 0x7dc2e38604878b 0xbd40e782988c0b 0x204e0e780628ffb 0x1f6240ac57109c9) (w 0x5f409747d98942 0x176e33785da902f 0x80a2f0c5c70bc1 0x1dcc00e42138426))) (q (q (w 0x4fc06247738dd6 0xa6240dc0d51033 0xc04101481d8392 0x1c6c0cf8712903f) (w 0x1df40cf87469043 0x6540c987489047 0x209e16f8318904b 0x4b2414c57d0b39)) (q (w 0x180c0fb482b830e 0x20b60a181668c07 0x1f6a417c265064d 0x1f6e07f86d30eb6) (w 0x20c60d6829f0d85 0xa3a419c5770b1d 0xb14419483585be 0x20e606b8136906f))))) (q (q (q (q (w 0x5941e884530949 0x19c42fd445382da 0x129606681f70b9e 0x20ee1c187e70cc9) (w 0x15b4400483d8a82 0x19bc2dd483f906a 0x1632420c00f0bfe 0x6fc1494843858a)) (q (w 0x211e135827c908b 0x1072424c56909c5 0x50c22a484b88ee 0x213e2b8828e909b) (w 0xc32428c26b051d 0xc360b681670572 0x162a2e2c5c70b89 0xb7c42845c78aee))) (q (q (w 0x2156176832290a7 0xd8242bc1750969 0x8642ae4859866e 0x8662ae85370aca) (w 0xc6a1b0c3d106c1 0x3a4211485b858a 0x1a0a42fc47710bb 0xb4c3f0486182fe)) (q (w 0x218e0c08329064e 0x3a432c1810645 0x14da2ddc5bd0b76 0x14de2af8565074e) (w 0x19b22dec14102d1 0xe7c2c548678c0a 0x21ae1ee856090d3 0x1672436c141029d)))) (q (q (q (w 0x21040fb486f88f2 0x21c61f484b89083 0x7da439c56d04fd 0x15a427045ff8bfe) (w 0x18be317838290eb 0x213243bc56b0b1d 0x5fc05948798936 0x21f6038867a90f7)) (q (w 0x3a43fc56d0b39 0x10822dac5b70b6a 0xaec18f45b781d2 0x220e06f84229103) (w 0xe4a442c1d10df1 0xb6c43348878286 0x16642ce82350a82 0x2226135829290cf))) (q (q (w 0xa4a445c0e90525 0xc242d4488d8ae6 0x22460658126911f 0x1fb60fb87ed0c99) (w 0x532449c06110b1 0x22c0574895827e 0x9fc2b6858e912f 0x226e23b84b09133)) (q (w 0x227637f84770e1d 0x16a244fc4770969 0x221439548a18606 0x228e03d80aa910b) (w 0x532452c0df0259 0x4fc0b248a78286 0x22ae0be81309153 0xd82456c06506e5)))))) (q (q (q (q (q (w 0x19321b0c3370852 0x120c214c3830fce 0x228e04288a28fcf 0x108215bc2b705a9) (w 0x8f405148af81be 0x22c607e87f4847b 0xb4616882d30405 0x5b40b483d5110d)) (q (w 0x1042443c3370fa6 0xe9c2af48b38672 0x15bc27a48b58aca 0x26c05848b78842) (w 0x22ee245842a9173 0x10aa45ec19b064d 0x15dc3df48bf890a 0x12542d248c18b1e))) (q (q (w 0x231626984f69187 0x231e02f8061053d 0x232629d853d0bbd 0xb42465c56f09f1) (w 0x2336193832905e6 0x94c10182d110a9 0x1f4a42ac8cd04be 0x1f823e9c7170e46)) (q (w 0x2336191832904be 0x133a467c48f099d 0x132a245c3ed0916 0xb5c3e248d188c6) (w 0x10c427f829e91a7 0x4d4017813089ff 0x235622b8410805f 0xc8c194825d0fc1)))) (q (q (q (w 0x2366465842091af 0x10ba46dc34d0845 0xd3421048dd886a 0x84e11c821291bf) (w 0x3a470c0550a11 0x26c0b645c58b8a 0xc1e183881e91c7 0x2ca40fc48d085d)) (q (w 0xd40a948e587f2 0x23a626984f891cf 0xbd414c48eb869a 0xa4416b85a491db) (w 0xc0c2d248ef8ada 0xdc3e448f18406 0x16602c823c8f93 0xd8a0ecc1ad03b1))) (q (q (w 0xcd41a2423d866e 0x7760d681dc868b 0x6f20edc1ad03b5 0x6ac10941bd8356) (w 0xd8e28e85328427 0x712298c51d0a61 0x6940e341c5834a 0x100e1988402838f)) (q (w 0xd621a0c32d0681 0x68c0db4359865e 0x14ce28f8542836f 0x150229fc51f0a7d) (w 0x148426a45418a3e 0x6e60d181b889ab 0x228a2a1c10d0ff9 0x144c47541918322))))) (q (q (q (q (w 0x221e0c188868ffb 0xf02451c18b11ad 0x147c46443c188fa 0x1f2e0d187ca9193) (w 0x3a2e0c5c1001d 0x16fc00745b98b72 0x16fe2fd81f6801f 0x7da2fdc5fd03ed)) (q (w 0x18ac1c141f78c02 0x180631683828bfb 0xe0a315c6310705 0x18d41c1462d8c66) (w 0x18c631e84028707 0x100a319c63f0805 0x18ec20146358c82 0x18ee32c84d48807))) (q (q (w 0x135231ec65b09a9 0x19d42c044d58cae 0x184e33886128b03 0x17f22dfc6710b7d) (w 0x19c420145fd8ce2 0x135633884d48807 0x16e22f6c6730bd9 0x19cc2fd45b98ce6)) (q (w 0x180633986008bf7 0x17ba2e8c66f0ba1 0x19bc2fa45ef8cde 0x188e33786228beb) (w 0x18c2314c66f0c51 0x19bc31d46318cde 0x3e334800e8c77 0x18aa0fbc66903ed)))) (q (q (q (w 0x194c2e5462b8cd2 0x175632985d48b97 0x18922f4c6530bd1 0x194c31c46258ca6) (w 0x18fe32986488c73 0x1702320c6530ca1 0x194c31645c18ca6 0x187630f861c8c5b)) (q (w 0x175a2fcc61f0bf1 0x187c30845d78c3e 0x187e3b7801c8c23 0x721c6c38d0039) (w 0x1b2c00e4335866a 0x19463b6801c8c93 0x72195c32b0039 0xe1c00e4337866e))) (q (q (w 0x194e37e801c870f 0x7232bc7630039 0x1ddc00e46598e8a 0x19a63bd801c8cb7) (w 0x72337c75b0039 0x1d9c00e46718e5e 0x19d6352801c8ce7 0x72352c75f0039)) (q (w 0x1a1400e46cb8e2e 0x6e00d8392803b 0xe4a342c6cf0725 0x5c1c940138026) (w 0xe4e3738684802f 0x192230fc6e70c3d 0x1b9432841a18342 0xcae366832a8c93))))))) (q (q (q (q (q (q (w 0x135231ec1a90c79 0x6a431d44d58352 0x194635d86528c77 0x1962329c6db0cad) (w 0x1bbc32d46578d8e 0x196e37986688cb3 0x19c2334c6d30cdd 0x1b7c339466f8d86)) (q (w 0x19ce34c86748ce3 0x1b2a33ac6d70d49 0x19e400e46858d7e 0x9bc1368840803b) (w 0x5c00d87728cf3 0x1422352c7b30026 0x124400b46cb83a2 0x9ac13f46cf890e))) (q (q (w 0x1bf6183829c8dcf 0x1c5e06980db0ca1 0x157a397c34d0e3d 0x16ea3a2c5190a8a) (w 0x107c21183ff069e 0x1d7e28b87a48eb7 0x131a3b1c5170e69 0x1c723b3c49107da)) (q (w 0x145c3d1476d8a2e 0xa6c18082128edf 0x74428c81ed03d6 0x1dde0e885048427) (w 0x15a42c5477b8a8a 0x94410148d789c6 0x3842dd425d84ba 0x23ce16b831e91d7)))) (q (q (q (w 0x15d2414c4731051 0x165c25b45958b2a 0x31608480c491eb 0x1bac3d9825d0d21) (w 0x3cc00785dc91ef 0x23ee139829091f3 0x15cc14848fd81c2 0xb3c0fb860e91ff)) (q (w 0x240600785d2859f 0x1a92481c17f0d01 0xa3a482c49f0932 0x5c32d49078ada) (w 0xc92484c7bb0026 0x22c054490b85fa 0x1b62487c099121b 0x24460d181a909c6))) (q (q (w 0x1ed2475c0e511d5 0x244e28e85230b1a 0x186248ac60d0595 0x245e15282e903ee) (w 0x24661d680370689 0x15d248dc5230b15 0x15ec2c7491d84e2 0x4240878772923f)) (q (w 0x8a4115859a9243 0x249629c85629247 0xdca493c1811215 0x241c4914929868e) (w 0x242a483c229044e 0x16fc303490b8b5a 0x18de2fe86369257 0xa52496c52109c5))))) (q (q (q (q (w 0x246a497c229044e 0x8242c8491b8a3a 0x24ce15f891e9263 0x14ac1cb88750b15) (w 0x240648080ce926b 0x13e249bc1811215 0x89c46249398092 0x134c271493b8456)) (q (w 0xef41e184f4927b 0x24e60238938927f 0x15924a0c02909c9 0x134c27049438a8a) (w 0xc8617b8320928b 0x251e315864708bd 0x252622180b90805 0x252e291851f0b31))) (q (q (w 0x253616d857f0b39 0x253e3aa85ad0f81 0x117a4a8c3a109c1 0x134c49c46458c8a) (w 0x12dc1dd859892a7 0x1474496495588f2 0x14b4104858c925b 0x256616d831692af)) (q (w 0x15d24adc4df06e9 0x16322c1c58309b2 0xf7c1b9487590ea 0x257e05b890092bb) (w 0xdd24b0c03b0669 0x21244ab496387d2 0x82c49848498a5a 0x25962a285a89263)))) (q (q (q (w 0x16724b3c46f0f89 0x6ac4b0496985ae 0x25ae08882a092c3 0x15024b6c5ad0b49) (w 0xbf44b6496f8cce 0x25c62bf859a92db 0x25ce04e83f1015d 0xfc42a3835b07b5)) (q (w 0x14c24bac49f013a 0x15024bbc62d0cc2 0xa5c21949798cda 0xbc42d1497b8b52) (w 0x256615f895892fb 0x7562a481d50a09 0x6c00980170cd1 0x1864175497f8f0a))) (q (q (w 0x26064a685de8c33 0x260e2d6825f12f9 0x24924c2c33f06e1 0x62c19249258a52) (w 0x5fc055498784d2 0xdc24c4c09d07e2 0xc2c2d2498b8672 0x11e4239862c931b)) (q (w 0x11e4239862e931f 0x1eec00d89089323 0x264e25087789213 0x12e23fac1110fe9) (w 0x94c10143e787ce 0xfa425b425f84be 0x149c2d087ba932b 0x26661a38432932f)))))) (q (q (q (q (q (w 0x15e42c5499b81be 0x267e23784b6933b 0x54a10cc54b0431 0x26c05749a1811a) (w 0x26405449a384aa 0x258e0388962934b 0xdb44d3c3bd096d 0x1ac09249a987be)) (q (w 0x26b649d83189357 0x14ac27049af85ba 0x12842d449b18676 0xeae1d583449367) (w 0x26d6197832d06d9 0x24fa4dbc1af03d1 0x24fc25b49b989a6 0x26f61a5836c9377))) (q (q (w 0x91a4dfc6250cc1 0x704147492b9256 0x70c14949c185ba 0x17fc2e088eb1387) (w 0xedc27a49c58c06 0x26ee4dd89c78776 0x2cc04c80850cad 0x26bc3f649c98162)) (q (w 0x1b241bf87650906 0x1fb6332853286ff 0xb6058802d015d 0x26be28c85450ac1) (w 0xa6a4e5c2450635 0x70c27c49cd8392 0x125c215435586aa 0x1dee28c877a939f)))) (q (q (q (w 0x14c21b0c05f06c1 0x26524e8c5bf0cba 0x3ec32849d382e6 0x15144c149d581ea) (w 0x275e02a823c9307 0x1fe621c80ff0ff1 0x10ba029c05311c1 0x26c0b248e1820a)) (q (w 0x10bc1e8823c93b3 0xd2c27a49db8862 0x277e28a870493bb 0x27860988051026d) (w 0xf124f1c0ff0261 0x232c3e149e58b5a 0x37c14c81bf1197 0x1f144f3c8db05ae))) (q (q (w 0x1ff24f4c34d0a2a 0xf742b149eb837e 0x38c07385c493db 0x27be31783830eb6) (w 0x10c21e0c3c1078d 0x11c425a49f18226 0x24c418d49f388b2 0x69c14749f5858e)) (q (w 0x1c434149f7834a 0xcbc1ee83f906de 0xcbc2db49f9865a 0xb5c3ff49fb8662) (w 0x15dc2ba49fd8a72 0x28060ba812093ff 0xcaa501c9fb0eb1 0x9ac2ba40c18182))))) (q (q (q (q (w 0x1de2502c3330662 0x36c0604a079096 0x1d9428884f48183 0x1de42d085390a8a) (w 0xcc419785750aee 0x280a504c7610666 0x6342644a03886a 0x28361fc84cc9417)) (q (w 0x14cc27e89650ec9 0x1de4199837b065e 0x27d427ec6050cda 0xb7416b87690d92) (w 0xeca507c2d905be 0x11b41a18a1187ee 0x21404e85290026 0x5dc18886830b22))) (q (q (w 0x5f40b6876b141e 0x26c3414a0f85ae 0x1b3410282450406 0x161c18d84fd0ed6) (w 0x5b41958a0f0956 0x15d40a0817d027e 0x37c144828d08de 0xcc41978421083a)) (q (w 0xb5c19987690d92 0x283e16c82df05ba 0x1da4364824509f9 0x283e507877489fb) (w 0x1682050c0a102d9 0xcbc4254a138a8a 0x89c2524a158662 0x9fc2bd84ab1262)))) (q (q (q (w 0x21442ba8317062a 0x1b24198826b058a 0xccc00680050ed2 0x1dd420e8715094b) (w 0x50c198832f141e 0x24c63a1872d022e 0xaf407885db0bfd 0x243b486c90fae)) (q (w 0xaac48e400d801a 0x241c00687148bb7 0xc5c18c8209022e 0x1f6621b87d8801b) (w 0x1d640068a0f8ef2 0x1ec21b812e801b 0x1a0c09f832b01ae 0x1ee07f816f02ee))) (q (q (w 0x1ec00682df141d 0x24c43ac87430eba 0x1082006c72d0eba 0x4ba03dc331065e) (w 0x24c606084110066 0x24c2507c07f0df5 0x62403d80df0876 0x24c600687f90eb2)) (q (w 0x24c6498813f0655 0x285e2a584910b4d 0xfb400d80130655 0x3423489309433) (w 0x24c60188136801b 0x286e097806506e1 0xfa437d80810d05 0x19421d875d06de)))))))) (q (q (q (q (q (q (q (w 0xcbc0c3812d0262 0x20aa061c0c3065a 0xcc419788af141e 0x3406080c30656) (w 0x10dc50781369057 0xcac0c3882b0eb2 0x3600680c10186 0x16b4060c2650789)) (q (w 0x20ae0c381308187 0x282507c3f31431 0x23a43b240a18926 0x287624a85a69433) (w 0x287e2a584a30b4d 0x24da2c2c5850ee9 0x1dd42bb877904ca 0x288619883330aea))) (q (q (w 0x1de42a685ad12f9 0xb4c16887750aee 0x1b342ba86fb1442 0x9ac19983310ed6) (w 0x6e24bec7150e5a 0x26bc1bf4a218bde 0xc6c1ee84b50482 0x10d43ae89b502ea)) (q (w 0x1de43ac876906f6 0x154c2a881e686ff 0xa4c47785a9037e 0xdfc21780df02be) (w 0x14a42c187791326 0x15ec37d81af0366 0x15d413e84e10aee 0x1c5413582c50a2e)))) (q (q (q (w 0x1d64199832d0662 0x25f43a1876113f6 0x1dd4396800d0d46 0x57e16f8314801b) (w 0x10c21bfc071024d 0x4b21e8c42f07a2 0x25f60c288ef8102 0x1dc2511c2df062d)) (q (w 0xb1418b400d801a 0x289e29c84f4944b 0x132a507c76b141d 0x10743ac4a2988d2) (w 0x28b640187789457 0x10ba517c19b0999 0x264a518c42b00be 0x7a2519c46f1006))) (q (q (w 0x10ca51ac06504ce 0x1742184a37821e 0x28ee0c184ca9473 0x107251eca150eb9) (w 0x200a51fc331065e 0xae43f54a4188ee 0x2ac0b680b1042e 0x19434181850132)) (q (w 0x26d41b883dd07d2 0xcb43b586cd065e 0x1fae28b8760842f 0x37c10bc46f042e) (w 0x27ec351807b083a 0xcbc5038331065e 0x1cb43b8800d0662 0x264430816c940f))))) (q (q (q (q (w 0xb5c16f8993021e 0x91a430c6830eb2 0x9c44954a438c0e 0xc5c148892f0412) (w 0x49403888610632 0x281c00687690d92 0x218635181750e5a 0x15dc2ba826b0e29)) (q (w 0xcc43ba85ad0ef2 0x2184522c7430666 0xd7421948618e5a 0x129c2c985b2948f) (w 0x29263968a45061e 0x19942bd82c70bf5 0x7042998575062e 0x13e427a828b051a))) (q (q (w 0xd7c3b285150eea 0xdec1978a490866 0xccc3b486c90662 0x2184522817501be) (w 0x343b88a070eb2 0x16ca430c6a30e5a 0x291418788610942 0x281c3ac84a70e5a)) (q (w 0x15dc502871490c3 0x1f643bc8775148b 0x281c3ac88611493 0x292439648618e5a) (w 0x292603c86fa940f 0x28543bc82170839 0x1d6407d8331065e 0x85e3b8800d140e)))) (q (q (q (w 0x27ec2bb89930eb1 0x1dd41358a09140a 0x218410b86a30e2a 0x4ba10bc72d0ee2) (w 0x218606c80fb1492 0x1d6424784351461 0x6244304a0793f6 0x1a8c21d8a070d46)) (q (w 0x1d74396800d140e 0x280c396400d842e 0x218624a84cc842f 0x85e10b843b0d45) (w 0x16ac3a18a2d0ee9 0x1324268846f0b62 0x281e00b8a0e9407 0x281a504c48d098d))) (q (q (w 0xdc2503c3ed0ed6 0x194507c32d065e 0xfcc2358a02942b 0x11bc2428a2a945b) (w 0x34198832f08aa 0x28b42348a03140e 0x85e39682170306 0xf361e583cd0b4d)) (q (w 0x27fe199833113fd 0x11ac501c1830991 0x28ae16f8290940f 0x29260748a2d84d6) (w 0x1152525c0d30655 0xb1413e445588c6 0x292e06d8a4a949b 0xfdc527c08d0165)))))) (q (q (q (q (q (w 0x294e0d781ee94a3 0x1de43a1899312d9 0x291439689fb0eb2 0x24aa4c9c72d0eea) (w 0x79a495c7690d92 0x16a427e8551037e 0x6bc0d9892b0b4a 0x1de416b82dd0482)) (q (w 0x28cc18b831b04fa 0x9ac16285770af6 0x5d43b087750e5a 0x1d744fd8759140a) (w 0x1cb438a8993042e 0x12943a144fd8df6 0x24ae3ec8758894b 0x1d7416b82fd0949))) (q (q (w 0x129627e872d042e 0x264e27e81850d45 0x1a8a519c23d0855 0x24aa522c4fd01b2) (w 0x264c09780df00f6 0xdb403283e90d06 0x1a8c196832f141e 0x9ac4ff877909fa)) (q (w 0x1cb438a82170eba 0x5a2495ca450eea 0x37c2378993094a 0xfa403d841d0d06) (w 0x24ac21b89b50eb2 0xcc419789ff0ef2 0x9ac27e86a3001a 0x1d743ba872d0e2a)))) (q (q (q (w 0x1fac3b8400d842e 0x1444270400d801a 0x10ba10bc333065a 0x74414f44a58932) (w 0x1cb60ca813089fb 0x37c08284210eb1 0xc523f5c331065e 0x172c2fb492b85ae)) (q (w 0x1405381c500e6 0x1600682850012 0x28624c9c2310a65 0x1de250cc1bf03a2) (w 0x107400684771162 0x1fca522c331065e 0x24ac14c4a55837e 0x26d40df8231000a))) (q (q (w 0x1d9450784f509f2 0xccc197850f0a32 0x2862002c117001a 0xc52495c00d065e) (w 0xa640f382d70482 0xcb427281af1256 0x1428b800d0666 0x163a186fb0ee2)) (q (w 0x4c409a80791495 0x292a495c43b033e 0x1a0a2a1c00d0a86 0x4c4040816f132a) (w 0x10bc23785430266 0x1d745228759086e 0x142a1c6fb1256 0x24ae1628714800b))))) (q (q (q (q (w 0x1449585430e85 0x343f587750ec2 0x150e24685a0800b 0x7443b2851509f1) (w 0x34199832f037e 0x24ae28a84f48fd7 0x744120851903d1 0x16142ba4a19801a)) (q (w 0x6bc50c831b04ea 0x13942708065023a 0xcc4197851706e2 0x143518333065a) (w 0xcbc19884210df6 0x464158831689c3 0xaf4136827f0aea 0x6cc0e285f30bf6))) (q (q (w 0x23a427a84e50462 0x1d8427087650a22 0x1b24198832f0842 0xccc19680090ed2) (w 0x14351800d050a 0x26da158c7150eb2 0x1c434184e504ce 0x1d8428b8a0f00ca)) (q (w 0xccc196851903a2 0x1435186fb001a 0x14a42d985628663 0x14cc2c98761042e) (w 0xf740e285f90cda 0x26d413385390462 0x1c434184f509f2 0xcc43b28515141e)))) (q (q (q (w 0xdec19784350df6 0x3414283330012 0xac400286a3061e 0xccc19684e4842f) (w 0x99450a81e48563 0x145c3f582b1035e 0x85c3a187610df6 0xe141f68218842f)) (q (w 0x1f5414942198b56 0xb6405b88408563 0xcb614789c10526 0xe0a198c24b1011) (w 0x142a270c3a10882 0xb942ef450b8a8a 0x8c40e2458585c6 0x12da341c4f509f2))) (q (q (w 0xa423b0c373023a 0x13823b4c0e90faa 0x9fc2c680270b8a 0xa623f5c27d0b1e) (w 0x19e413f480981fa 0x205e07d88168cf3 0x10ca420c2c90b1d 0x26d6051835b07ae)) (q (w 0x7a24dbc3650961 0x285603e81bb04b2 0xe842c1820f13a1 0x17fa4e8c58f0b1a) (w 0x83c2c84a199442 0x2932510c2c904fa 0x1af4522c1a3034e 0x295e30088049497))))))) (q (q (q (q (q (q (w 0x273252cc34d09f1 0x69452c49cd85e6 0x44c4084a598352 0x296e088829e9023) (w 0x6823fdc7fb083d 0x68600980170036 0x18ca52ec39f06d9 0x11bc2d34a5f8c56)) (q (w 0x11dc2cc4a618a72 0x20ec2994a638aee 0x14141e9885894cb 0x13f607e84fc94cf) (w 0x1b72534c51514b1 0x13f635c8a6909fa 0xb5c18f82650d71 0x27de362819313ee))) (q (q (w 0x27dc36084fd0dd1 0x68c522827d0576 0x68227ec1a70d7a 0x686371846d08ca) (w 0x1b2a371c5170db1 0x7b402989f794ce 0x1412029c1d104ca 0x14640294a458a8e)) (q (w 0x1b8c52c86b90dba 0x1ba452586c50826 0x14c44586c080a7 0x69c0d284fd0d2e) (w 0x6860d088b280a7 0x1ba227ec2bb126d 0x16b419146e38dc6 0x68c0d382809117)))) (q (q (q (w 0xd3442e48b38d7a 0xe6422f485d88ee 0x215e23b885688bf 0xc6a029c0530dd9) (w 0x292c3624a5982ea 0x3fc4554a698dda 0x22b61a388ac9157 0x1042525ca4b0dd9)) (q (w 0x29ae0a989199232 0x604525880d0d89 0xaec52586c50d72 0x69c35e81a304fa) (w 0x11cc3188990901b 0x14c37086c90016 0x12c429c886a8017 0x14a42c4800b0b32))) (q (q (w 0x146436c89111362 0x1b8c36a81a304fa 0x1b4421a85b304ca 0x1bb42bb857500a6) (w 0x1af435c81a9034e 0x26da364c6f1101a 0x24f4272800b0b12 0x1b860d481a31362)) (q (w 0x1b74435c4f90db2 0x1bb42bb85750d92 0x69c13e81a9034a 0x1af421a86d50346) (w 0x1bc437180530da2 0x1b8e2d68a688d93 0x1392364c80d0d92 0x68c28b8a450342))))) (q (q (q (q (w 0x1b6436486e90352 0x145443541a183a2 0x15d413e81a10dba 0x16c436a88b3018e) (w 0x6a40d181a7034a 0x15dc35e86e9101a 0x1b8427c41a18dda 0x1b7436c857504fa)) (q (w 0x68c0d381a50a32 0x15dc28786bd0352 0x16c436a46d98dda 0x6860d0880d0db2) (w 0x202a36cc5b11019 0x1af40d086c10346 0x12e41f1800a8dbb 0xaec5358457096a))) (q (q (w 0x6042bb857504fa 0x20ac34b81190dda 0x69c0d2829301be 0x1b0436481a90346) (w 0x1b6436a86bd0342 0x16ca005c6dd018e 0x1b24406842f091e 0x68602986d10b26)) (q (w 0x68441a81110d81 0x14c36881a7034a 0x2032005c00b0d8a 0x1ae400586f10dc6) (w 0x1600286a28017 0x18ea029c3330c79 0xccc26a41a18666 0x6964fd80048347)))) (q (q (q (w 0x23a20d3c5ab0ecd 0x144446241a98a22 0x18ee288895289ab 0x138231ec9f90009) (w 0x144449e44e18a3a 0x8661c882188d2f 0x2722351c2071091 0xe6449a46b982fe)) (q (w 0x1b06088872a8d7b 0x2832362c1b50501 0xf741b946c98b56 0xffc07184208da3) (w 0xa3a36cc34d0dab 0x13da36ec2a5054e 0x1b861158229109e 0x134c371c34d09e9))) (q (q (w 0x1bb607481228dd3 0x107a378c0430389 0x1934240476781c6 0x1de43dc880d8c02) (w 0x3ac13982929093 0x10ec0cf8136909f 0x11dc4b4831e90d7 0x3d433a48b38aee)) (q (w 0x11ac26648e981f6 0x1124258491187e6 0xbf446149358886 0x24f622486329187) (w 0x272a4a9c2c70b1d 0x11c078496982e2 0x10b24dbc291051e 0x10b202ec05d00c2)))))) (q (q (q (q (q (w 0x16624e4c05100aa 0x166a4e5c57d08f6 0x11f42ef47d18fa2 0xdb24fcc00b08f6) (w 0xe6425a49fb8a2e 0x2c4334a0d896e 0x232600588c890cf 0x3a2dac00b0b69)) (q (w 0x2c2dc400f8016 0x171600585c48b73 0x17022ddc00b0b75 0x2c30145c18016) (w 0x181600586048c07 0x16fa2ffc00b0bfd 0x2c2fd45bf8016 0x7de00581f68bf7))) (q (q (w 0x23e23adc00b0eb5 0x2c4c048f98016 0x177e00585de9303 0x2402167c00b059d) (w 0x2c4af49018016 0x245e005891692bf 0x2712475c00b11d5 0x2c4f749c58016)) (q (w 0xcb6005832c93df 0x19e22c2c00b0b09 0x2c3f546798016 0x274600589d08fd7) (w 0x177a005c00b1431 0x10dc3c34a1987be 0x17dc0e34a458d66 0x18ac3234a4b8b82)))) (q (q (q (w 0x1704301445f88be 0x17042fb81c48c8f 0x6e2534c0b71272 0xfa43494a6d8bd6) (w 0x17fc2fa81c494df 0x4c00b867494e3 0xe0a539c7930036 0xd241b64a758b8a)) (q (w 0xb944284a7787be 0x55c0a94a798382 0x14ac2ef415782a2 0x163c2c8857b0af2) (w 0x88c110815294f7 0x17f4321845c8447 0x1f2a223c44714fb 0x1f2e13e827f004e))) (q (q (w 0x29fe23e83490839 0x9f2402c5b91009 0xd7c2844a818366 0x11c43174a8383a6) (w 0x8ac2a04a8588ea 0x9ac0748290950f 0x2a2e0e8850c9513 0x2162546c2650e11)) (q (w 0x1842814a8f80aa 0x1432548c5270a0a 0x2a4e29381d7118e 0x28da54ac1d10e11) (w 0x1f5c39d4a9786be 0x4d405f81369533 0x3dc080861e817f 0x21ae06d886a9537))))) (q (q (q (q (w 0x141254ec0d90259 0x141a54ac527152a 0x3a41584a9f868e 0x2a8e29385029543) (w 0x220a4bcc60512f1 0x16da441c2a1068e 0x4b2552c2930ae6 0x2a6c14e4aa781ae)) (q (w 0x2aa6075841e9537 0x2aae293846f111d 0x2162556c4690999 0x14643844aaf9522) (w 0x744413873a9563 0x149c38482410a0a 0x16a2559ca8d0ea2 0x90455987bb101e))) (q (q (w 0x203e54687510a4e 0x5dc559c2670d1d 0x2a343a8880f156b 0x1e4c38485190e12) (w 0x1dde2938776901f 0xa3a55bcab10a09 0x2144391487f90fe 0x3a447f85b69573)) (q (w 0x2af616287b69577 0x1d441208abf862a 0x16a43dd4ac1951a 0x2b0e29382d705be) (w 0x1d445618ac10e45 0x44439d4ac1951a 0x203e40788dd1582 0x14344078a9310b1)))) (q (q (q (w 0x149c560873b03a2 0x2ada407c7090722 0x203a549c52700c2 0x20fc3dd4ab78942) (w 0x11bc5468751156e 0x149c28281bf101e 0x13fc3bb4ab79562 0x21642128ab70e76)) (q (w 0x1c241c883611526 0x149c5454361901e 0x149c5588506884b 0x13fc0f0850289ff) (w 0xd861b087090a4e 0x29ea27fc1711565 0x112c2c084810956 0x108420f857506a6))) (q (q (w 0xa4c0e185bb07fe 0x7dc2ff84d30ed6 0x160628d85fb0c9a 0x1604076828d0659) (w 0x9fc16c81b3036a 0x146c18a831b04fa 0x9ac4e082410ed6 0x2a343a883610f52)) (q (w 0x2a3455e87508b03 0xb7c4d987ba901f 0x1ac4404873b1367 0x2a2e16b852702ea) (w 0x2a4e293848d0b51 0x1eec0af896b0e75 0xb5c54587931526 0x90440783150636))))))))) (q (q (q (q (q (q (q (q (w 0xc6a545ca8d0ea2 0x20243588abd09fe 0x1d4412082df0e76 0x16a227fc2d7151a) (w 0xb5c27f87bb092a 0x1d441208abf0a4e 0x2ad418c4ab3951a 0x1e4c54687510482)) (q (w 0x20243584ab59566 0xc6c2c081750e76 0x2ad416b84ff101e 0x2a2c3c28ab30f26) (w 0x2a343a882410f3e 0x149c16b89b289ff 0x83410884e28b03 0x13fe27f8722901f))) (q (q (w 0x20224d9c5270a85 0x5d418c4a8b8612 0xaf416186049567 0x2ade3e387c2956b) (w 0xa7a55fc47d0fd5 0xd344654ac181fa 0xd5c07688d89197 0x13fe27f87089587)) (q (w 0x2b1606880f512f9 0x4ba563c1110865 0x27c24ebc43113ae 0x7660ed81d900c2) (w 0x7720edc0611471 0x10d440f805d052e 0xd840ff848d1526 0x12844bd405d89fe)))) (q (q (q (w 0x149c0ed81dd047a 0xd8427f839103fe 0xc6c55e8722852f 0xa5c21b86b102ea) (w 0x1d44120805d0f26 0x1ff43cf405d951a 0xd843d484ff037e 0x17602e8785052f)) (q (w 0x73c11e848f0855 0x13fc21a81d90722 0x7720ecc1ff06c2 0x7fc21a81d903b6) (w 0xa5c3c2836109fe 0xfec2d9855c83b3 0xe2c29381e104ce 0x76427f85250722))) (q (q (w 0x176384805d151a 0x14cc0ecc6050cd9 0x776030823c83b7 0x16320f0c34d0f09) (w 0x17042fb42978aee 0x116446443618d06 0x157602e88bc89ff 0x207e3e1856f0dc5)) (q (w 0x4c245ec2f512d5 0x16c11e497b81b2 0x26cc0f083729473 0xe2c34783fb00e2) (w 0x168a0f0c3dd0722 0x26ce2d6852705fa 0x14942938ab10abd 0x1bc4754a8d80ba))))) (q (q (q (q (w 0xa44279899106e6 0x146c42887ff0f8e 0x2712549c26b0ed6 0x2a04558c0cb0192) (w 0xb8c19282bb04fe 0x15d40c58a9305ae 0x1edc2bb89b114f2 0x1e7c269872304d6)) (q (w 0xfec1ee876b0a36 0x1e4c4d987bb0a1e 0x158c1c8855f0f52 0xe2c02e85250a4e) (w 0x10b43c24ac98ea2 0x2b3617a83269597 0xe441fd873b032e 0x17429285270ac6))) (q (q (w 0x2b263a88ac90716 0x157421582d712cd 0xd343c284350f6e 0x1a3c0388373068e) (w 0x2a343d48ac907f2 0x157c2b1850f07ba 0x1eec02e85250a4e 0x157635887511366)) (q (w 0x202c13f820d0bfd 0x146c037811b11d6 0x1e7a4b3c26b0ed6 0x259c1b98a8d8a2e) (w 0x214414982e505c6 0x1c8c1358505037e 0xd1c3d983dd0a4e 0x149c02e85611546)))) (q (q (q (w 0x259e4d987bb0a4a 0x264431784590961 0x7b2551c76b0a36 0xb245404ac980ca) (w 0x177c46489dc959f 0x24d454982e3159e 0x146c26985751362 0x15dc53c826b0ed6)) (q (w 0x1e7c4eec7b30a2a 0x1742b083dd0e46 0x26cc3dd85250a4e 0x27a24b3c9670f52) (w 0x19452949e988ee 0x1352529c37509ca 0x9b414d88c9037e 0x14b452984df04fa))) (q (q (w 0x145402e876b09a6 0x116422d879f0f66 0xc7c15d88330b1a 0x15dc02e8723032e) (w 0x1c2454a87a905ea 0xf744b3873b07f6 0xe441c585270ac2 0x26cc3dd805d0a4a)) (q (w 0x1d443db85b10f26 0x48c05d85748717 0xcfc2dd80c904de 0x220413f496786ea) (w 0x32413781971103 0x1bc03885bb0d1e 0xd441a58aa312ce 0x26c42bb805d0ed6)))))) (q (q (q (q (q (w 0x294e3dd87a909a6 0x14ec34185f51545 0x294c1b984f500d6 0xbd43d484d31362) (w 0x18c2529c7bb0e76 0xab413f85750192 0x1f142cc862f1192 0x163425484590a5a)) (q (w 0x65c18f82bb1066 0x294c1ef83e90d1e 0x146c39d82f513d2 0x26c42bb805d0ed6) (w 0x1eec3d987a909a6 0x2a4e2e2863494a7 0x1b9c41980c908b2 0xb5c47e4a958ed6))) (q (q (w 0xaec160831f138a 0xd9427281b5152a 0x1743b5851b06a2 0x2b3c53c89dd10ba) (w 0x134c2bb826b0aea 0x32c54a4aa38302 0xb5c4144a958dce 0xaec160831f0bbe)) (q (w 0x2a8c0d481c3152a 0x26c402e876b0a36 0x27741ef8a7910ba 0x15dc1358575159e) (w 0x294c3d9818109a6 0x1c8c3d487bb0a1e 0x26cc3db85190f3e 0x29d242ec5b10f26)))) (q (q (q (w 0x9b413e49dd8192 0xe2c42e870894a7 0x14ec2cc438b8ea2 0xe2c2ae485d88f2) (w 0xb5c2d4438b8d62 0x149c16283170abb 0x257e014895e952b 0x11bc30489d3048d)) (q (w 0x29ec22c8a950c02 0x134c35189b11376 0x14543b5851b0f3e 0xb1418d83170452) (w 0x1ac41c581750f66 0xc3c25385b30e46 0x160455c46a38716 0x141439d8859037e))) (q (q (w 0x14643bb85031522 0x1ea438483910a4e 0x2b2a351c38b0d46 0x14541b98347069a) (w 0x28c1864a918f66 0x1cec07487851506 0x37c54887a90eee 0x1a3c0388171024a)) (q (w 0x12ec26284c307f2 0x7fc293856107ba 0xc3c02e85250722 0x18ec4b3430d8b56) (w 0x18241238071024a 0xc6c49185ff0bf6 0x134c3b5851b12b2 0x1ecc162858d0a5a))))) (q (q (q (q (w 0x10d426444bb8aee 0x47c33c44c3891e 0xdcc29e806f00d6 0x130c3c2834d0dd2) (w 0x1dac28d84bb02de 0x1634296883308ae 0x1702262c2c50aee 0x49444887778c76)) (q (w 0x15d41f5826f00e2 0x177c30184430c72 0x146c4ac831b1246 0x163429684d30ed6) (w 0x259e2bb87b3058a 0x1e1422084430f85 0x259c0b784c314fa 0x20cc22b84c5138e))) (q (q (w 0x1e4c3b5851b058a 0x130a262c4d31362 0x11ec20e44c388d2 0x1c8a4b3c34d07fa) (w 0x14643d4879f098a 0x1eec186850f0ab2 0x1972186c7930b56 0x9bc47c44c58b7e)) (q (w 0x18de31b83ea8ab3 0x1ac4351830d0e11 0x41c40d430d8716 0x1e4c1fc868e8d47) (w 0x1c8a541c17502e2 0x7843dd84bb8976 0x143c54183dd07f2 0x1c243cf85190f52)))) (q (q (q (w 0x149c02e855f0ac6 0x12ec4cb41e18a4a 0x7843c984b708de 0x1c2428c87a90f3e) (w 0x158c28783dd1506 0x1494293830d0abe 0x786358838b00ba 0xf8c1ba839d0971)) (q (w 0xcec4a884b8861b 0x16e4304438b87c6 0x91c037806b0977 0x7860f087b68a4b) (w 0x1812358c2db12e1 0x11042c5479f8462 0x39c2e249518af2 0xb042c6499781c6))) (q (q (w 0xd1c2124a838af6 0x17c42c4a918f52 0xe440e884250532 0x2a560ba8a24884b) (w 0x26aa551c34f0b75 0xcec1b649ab81ce 0x11dc55587ba9573 0x1140218aa49557)) (q (w 0x17ec2f94acb81d2 0xee41de836c959f 0x2372569c33915a3 0x2b3c0e34ad58222) (w 0xb8416d8602959f 0x1742d8832695af 0x2b6617a81e1033e 0x78256dc18903c1))))))) (q (q (q (q (q (q (w 0x10ec0f04add81a2 0x187a570c79315bf 0xbc098807915ba 0x6243848ae1026a) (w 0xbe3c981e101fa 0x166c1e1844114f9 0xbc39d82df1006 0xb142c688330742)) (q (w 0x146c3a887b70aee 0x187a017c7230ed6 0x278409b80f500fe 0x31c56f87091056) (w 0x1c8c0f0819f0dce 0x205a4f0cad90e76 0xdc3e4861f00ea 0x10440a68153027e))) (q (q (w 0x7840fd846901b2 0x278415d8adf00eb 0x1e4c01781e1033e 0x205e0df8294805f) (w 0x1d21e2c5af0789 0x8040fd82d515b6 0x1741e28ae10f26 0xbc3dd879303c2)) (q (w 0x11c0758abe805f 0xb1442982910f8a 0x146c16f87b70aee 0x13da03ac26b0ed6) (w 0x232c3d441fb8ad2 0x104c4048425037e 0x1f0c548420183c2 0x80416b87c71096)))) (q (q (q (w 0x1d439d802f08ee 0x1d639187bb0e12 0xbc23b82f50401 0x17fc2e880cc8403) (w 0x16344e8820f07fe 0x9f43db80270aee 0xb9418f82bb0dce 0x17428d82d705c6)) (q (w 0xf1613581e1022e 0x1cec1e287c50f6d 0x1eec23b81870402 0x7843848723005e) (w 0x140a03ac0750ea2 0x6fc5454201955e 0x1dec3d488cb078b 0x1d455581e10e12))) (q (q (w 0x1fc5534425805e 0xf9e22d83e68ef7 0x17fa3c9c0ed0b75 0x146410047bb85b2) (w 0x91a100c3910a4e 0xc5c304820702ee 0x3ac14685b9062a 0x270446581c311b6)) (q (w 0x9f401382010f52 0x9ac209876b04fe 0x1c2439184250e76 0x8063918abd005e) (w 0x1d410089b30ea1 0x1ea60e18ac28403 0x116c2f78a7b0371 0x1dac28d85df0bfe))))) (q (q (q (q (w 0x12ac18d451b805e 0x1edc28d82071442 0xbc13582d905ba 0x3ac25d82468a37) (w 0x89c103817701da 0xc5418b88510522 0x9fc13e80270a36 0x109439d826b0ed6)) (q (w 0x80423884750e46 0x1d4455e802f0ea2 0x8d427b44258e46 0x16b42d344bb845a) (w 0x804237842505fa 0xa7203ac52700ea 0x1d43c281e1020a 0x204430f420185ae))) (q (q (w 0x1a3c4be8ac501ae 0x414017831702ee 0x1c240f080750f0a 0x1772212c7510402) (w 0x2dc01389b7001e 0x1f5c428827d008e 0x1c8c28dc26b0dce 0x16040f081170ed6)) (q (w 0x109439d80750f0a 0x1944c544258ea2 0x28c454861e8a4f 0x4b403f808100f2) (w 0x7841c881ff02de 0x67447741ff818e 0x7fc25b83e90d1e 0xbe06381e1005e)))) (q (q (q (w 0x187c0df807f03c9 0x37c08180f90526 0x6bc01781e100ba 0x1cec13586e704fa) (w 0x1d43c282d70402 0xbe39184250e12 0x2a6a0cec19303c1 0x7fe17a81e101ae)) (q (w 0x2a6c03f819d0259 0x7fe0ff82f503c2 0x1dac0ff851b0e75 0x1c8c0178075022e) (w 0x7fe21281e10e12 0x7fc06f81051531 0xbc03a878503c2 0x6bc0f2402f8e46))) (q (q (w 0x2af401741ff837e 0x25ea100c7510e46 0x109621b83918326 0x8040f080750f0a) (w 0xb5c0ce831e8a37 0xbc15d805d0522 0x1cec13580df0402 0x1e140f0851b020a)) (q (w 0x2142017c72300ea 0x10dc217405d837e 0x1d43c281e1033b 0x1e1407f802f08de) (w 0x1eca017c1e100ea 0x1082017c02f151a 0x1d64cb85c506ae 0x1fda0f0c4450ae9)))))) (q (q (q (q (q (w 0x11f420e8201877e 0x146e24a86c8888b 0xba22c0c52d0b19 0x15ec2c645dd8c2a) (w 0x1a3e16f859a8c3f 0x1712384c4f30529 0x183a391c383069e 0x12e2307c2cd03ee)) (q (w 0x6cc141473b82ea 0xb1c2c047518586 0x1dae17b829c8b03 0x80a3c2c1d70a11) (w 0xa7c17682f3035a 0x15d23d9c02f053a 0xe0a3dbc5230a42 0x26403148098afa))) (q (q (w 0x15fc152859c9153 0xfcc00b80a291df 0x13340b683ed07f2 0x18b4029497b805e) (w 0x262e1608a5280a7 0x17fa4d9c39f0b21 0x9c4144828b046e 0x26de02083728513)) (q (w 0x108205ec0eb0179 0x3ac47d49d181d6 0xbc601782f091f7 0x1f82101c02f0405) (w 0xbc43147e1805e 0x14de017853690c7 0x221a168c02f05a1 0xbc4664887805e)))) (q (q (q (w 0xc1e0178306919b 0x23c2451c02f1145 0xbc37e48f1805e 0x84e01782128dfb) (w 0x972009c02f0025 0xbc00b425d805e 0x6e017801a802f 0x97a367c02f0d9d)) (q (w 0xbc4c1425f805e 0x215601788549307 0x2012017c02f0661 0x1962198c005016e) (w 0x15ec48e480581ea 0x61c0c786a8923b 0x294e009868493c3 0x180a53dc10d0531))) (q (q (w 0x15142814a8d85ba 0x24562df89149523 0x180a54cc5851019 0x6044814a9b8452) (w 0x2a9e1328acc9207 0xb42555c5190a15 0x9942d389370a9a 0x294a557c2fd0b5a)) (q (w 0x2afe00d8abd802e 0xc8c194825705e1 0x2b1606f81309587 0x1202566c5b110c5) (w 0xc7a56cc37706f2 0x1942017c7e1005e 0x80a56dc0130036 0x24e4341430b8616))))) (q (q (q (q (w 0x2b7e162859095bb 0x1f2a570c56d04f9 0x81c18a4ae389be 0x180a572c27d0f96) (w 0x163a573c2bd0586 0xd3c2104ae995c2 0x134c2724aeb81da 0x64008866e95db)) (q (w 0x80c047866e95df 0x54c0a68141027e 0x14e42d34aef95de 0x2bce15f831695e3) (w 0x2a2178c2f1064d 0x11044064af58136 0x19e033812495ef 0x34606880d70ce9))) (q (q (w 0x80a06bc1410405 0x1a0a17fc30505fe 0x5cc3404af989a6 0x2bf62f98af895f7) (w 0x18a57fc3d30b41 0x2a02031c1cb013e 0x15e42ba41cb8586 0x2b6e00b8ada9503)) (q (w 0x71a176c2ed0405 0x213c47d8b01845a 0x2c160e8829a9607 0x534017c141005d) (w 0xebc1318094960f 0x1f845838149063e 0x1940f243af805e 0xbb617982ec960f)))) (q (q (q (w 0xdb2179c2070635 0x8d42a04b098732 0x2c36107827c9617 0x2c3e2cd8a870629) (w 0x2152588c3ed0999 0x16f410148558b62 0x16c44174b1385fe 0x16c43aa4b1585ea)) (q (w 0x2c664918314962f 0x129c3ee8b17154d 0x17ec30a82e68fbb 0x9fc10681b8954f) (w 0x13dc3d34b1b8502 0x148428f81bf03a2 0x2c7e13587b6963b 0x1dca396c0fd0e59))) (q (q (w 0x1422590c10d020e 0x84448a4a6794ce 0x2072591c235122b 0x1c4348481d85da) (w 0x3d407d8772964b 0x2ca62a48504964f 0x21c2595c4570b21 0x124c352487182ee)) (q (w 0x2cbe0b98690965b 0x243a598c39b06d9 0x3d4337490f80ee 0x2cd6132831e9667) (w 0x243a59bc0790cb5 0x70427b490f84b2 0x118c235801a9673 0x2cee0b887ce88d7)))))))) (q (q (q (q (q (q (q (w 0x1a92478c98d11e1 0x14da4c6c4870922 0x14de16882d30a9a 0x11ae231846b1579) (w 0x2c6255ec0710cf9 0x21cc4214b1985c2 0x1ac0914b3d858a 0x20125a0c0e7167f)) (q (w 0x14e4283480581f6 0x2d160b886909687 0x2cca5a3c2c50dcd 0x3d432d4b3381f6) (w 0x231c19b4b4981f6 0x41c0868658918f 0x2d3615d88f29697 0xa4c5a7c22d122d))) (q (q (w 0x1316262853096a3 0x1a922dec3030b79 0xfcc2684b5387da 0x28ee24a8a3a96ab) (w 0x2d3a5abc1430295 0xb445614b598592 0x64c16883289587 0x2b0e0c98ac296b7)) (q (w 0xc9a5aec5f51509 0xbee56182fb0496 0x2b0e0d581ad03cd 0xbea5afc2c9122d) (w 0xd4c53a42fb8326 0x70c3234b6186ae 0x2d0e1a38b4296c7 0x6e25b2c1771329)))) (q (q (q (w 0x2d9e13f82810586 0x93612c824d0405 0x54a546c2d91519 0xbfc1504b698576) (w 0x183e106860e96d7 0xfa41b94b6d854a 0x2dc602d885896df 0x80a5b9c13f0439)) (q (w 0x14543a6409f813e 0x22e612a88b896eb 0x23225a1c1bf1685 0x2dde2ce859905b6) (w 0xa72185c3030615 0xf8425b4b7985fe 0x2df62e08ae696f7 0x177a5bfc49b15b5))) (q (q (w 0x10dc4704b8184da 0x2cce07e8b329707 0x146a461c5af1185 0x60c261451b831a) (w 0x2f613980bc8987 0x1f7242ac19b10a9 0xcbc5b047dd861e 0x1b860e086e096c3)) (q (w 0x2c0a017c181005d 0xb8c4b84b03800e 0xebe0c083ae92e3 0x219a29bc5ad0a6d) (w 0x144c37448679296 0x2f61ff80bc8dd3 0xdfa487c17f121d 0x12245964b8582e2))))) (q (q (q (q (w 0xbfc4718b12965b 0x2e1e0a1816891c7 0x2e260c18b2d0999 0x121c367801b14a5) (w 0x145c38146cf8922 0xc46188887294a7 0x212c43f8b430b3d 0xb7c37b487388ee)) (q (w 0x1e9428887ae90ff 0x1e6e28a879a9717 0x2e3642583470a11 0x1c7a5c7c5150f1d) (w 0x43432d4b918a2a 0x2e5628a87369727 0x1b7a5cbc5170f19 0x1e6a5ccc6db0a22))) (q (q (w 0x1514282479b8a2e 0x2e760d686f31737 0x1b6a5cfc5170d55 0xaf43e54ba18a2e) (w 0x9bc1404ba383e2 0xa0c0da8678974b 0x39c20f47518ea2 0x2ea656b8316974f)) (q (w 0x15925d5c1070d09 0x6b414f4bad8a92 0x3740a94b7996f2 0x2740b64baf810a) (w 0x18660fb86189763 0x27da11cc2390405 0x1bc44849f783a2 0x14e444185069767)))) (q (q (q (w 0x15ac3e3859905ae 0x48a441c477171a 0x15f42274b07960e 0x2052227c47b07fa) (w 0x15f60da86c5067e 0x139240ac3a30689 0x178c09e4b8d804a 0x22a209ec41f089a)) (q (w 0x14644414bb580ee 0x9b413f4bb783a2 0xd1c29c850c9773 0x2aea286c4230ff6) (w 0x3a43e88539153e 0x17ca3e8c0e9102e 0x71c1ff80bd027a 0x1ac03782a51496))) (q (q (w 0xa4c37686e7045a 0xa14006826b1512 0xffc525413d81d2 0x2a7e5a187fa902f) (w 0x1a125a1c85f0562 0x35444a4bbb81aa 0x107c1728816912b 0xa1400687690562)) (q (w 0xbcc141481781d2 0x3a45a142f38586 0x35c0b54b4388ee 0x11dc3e38872977b) (w 0x2efe025842290e7 0xdc25e0c0ed0526 0x7444414bc3868e 0x2f1e0ba8316978b)))))) (q (q (q (q (q (w 0xdd41b9833b0e45 0x283c08d807a8e47 0x1d6c1df896e9793 0xdd24b7c4230ff6) (w 0x18841a04bcb823e 0x2f3e1cb8370979b 0x1f1a5dbcbb70de9 0x25bc3fd841f046a)) (q (w 0xac45df881692df 0xe4c19b481781d2 0x2f461358844977f 0x107a5e9c43d0821) (w 0x2f5e23d8bd587fa 0x16d45ecc5cf0199 0x9c13e4bdb800a 0xffc5544bdd97b6))) (q (q (w 0xcc41ff841e9553 0x264055433197b6 0x2f861f98ada97bf 0x1b9a5f1c02717b5) (w 0x22da5eec26b17ba 0xf8c55c4be595e2 0x2f9e2b987c29573 0x2dba422c8450a11)) (q (w 0x121c5094be980e2 0x2fb617e8a1e97d7 0x2bc2530ca61116d 0x3a455d88b705ae) (w 0xfb424984ce95e3 0x2fc6074812497df 0x3a4578846f0845 0x2fce171860295e3)))) (q (q (q (w 0x1f1a5bfc4a316fd 0x232c46d87c3051a 0x2fde11885de97eb 0x80a5fcc4d31375) (w 0x2aa45ed425584aa 0x2ff607e88ec97f7 0xa6a5ffc56b0f85 0x2c2c2cc4c0183ae)) (q (w 0x1f1e2b587c71617 0xd342b78add0845 0x5bc1934c038f86 0x301e1f18382980b) (w 0x1e9a3c9c0eb0f25 0x2b3a604c51f0dd2 0x1f5c14982dd05b2 0x180411887ec9817))) (q (q (w 0x1fb660486e90ffa 0xdcc1b680250681 0x30243118a849813 0x2bac021888c981b) (w 0x27461ff89d0911b 0x2bae1a687a917b6 0x1cc2e489d10b71 0xd1c20d88448b93)) (q (w 0xdcc01285c8908b 0x141a687a906da 0x27461a68af08b93 0x303e06580c90b89) (w 0x30462b7841509e9 0x2e3644881b51719 0x3046608899309f1 0x2e4a5c0cb8104fd))))) (q (q (q (q (w 0x145c3a54b93820e 0x30560c786f89827 0x189a60bc18d0999 0x1cbc5784c19932e) (w 0x23fe47f88de9837 0x270a60ec46f11b5 0x2a342ff85c10f26 0x34c59b4c1f85b2)) (q (w 0x26160378984966f 0x308607383570845 0xd823b3c3ff0ecd 0x13ea1b0c34d0db2) (w 0x22da611c8b7051a 0x3a455d88db0b2e 0x2e8e1368ba2984b 0x16e419e806f06e1))) (q (q (w 0xf0c240880d0c9a 0x22dc21183fd0a3e 0x3a43d485b7001a 0x120636c834d050a) (w 0x193628188930a09 0x1322449c2df0fa1 0x2dc5ed4c2782de 0x91c2df86069853)) (q (w 0x21fe43f870e9857 0x16720c2c1850261 0x9f2616c57f05c6 0x17cc0da85fb057a) (w 0x3b40e581c71496 0x9ac42888fb0522 0x16b42a285a2985f 0x1e9c39c87b905ee)))) (q (q (q (w 0x1d3c42187b49863 0x1c84291851d1862 0x1e0c08887389863 0x1c1c58e87f29867) (w 0x30cc3ce85110e72 0x30c63d887b91862 0x1d3a619c4350855 0x28ba61ac7211086)) (q (w 0x14543d34c378b62 0x24aa58ec1d1163a 0xa82495c5210a3e 0x148c2cd82d7163a) (w 0x1e0c38381110a3e 0x2c763d887391862 0x14c2618c1050541 0xee43f7439f873e))) (q (q (w 0x98410147ef938e 0x10c424f823c9873 0xf5c02780a29877 0x13e0948169100e) (w 0xdca051ca310479 0x266e09281299336 0x104037826b0ab1 0x1566090812704fe)) (q (w 0x2c1e0d681ab160d 0x30f61e480170479 0x140a61fc46510f1 0xcd2620c54f06b6) (w 0x482089c1130216 0x27e2621c1250042 0x17fa622c2c7057e 0xa72623c9f51266))))))) (q (q (q (q (q (q (w 0x2fec1984c4985ea 0x2fee22c83828663 0x255423b8857141a 0x17ec30a82eb0aee) (w 0x13e2175c1750c0a 0x18ec0928043008a 0x24be49783189897 0x49413880430c8d)) (q (w 0x24bc14882951886 0xcdc2154c4d91fa 0x314623e8a7c989f 0x16cc2b34c5388f6) (w 0x2f924d7c519135e 0x63c58a4be5892a 0x127424b8abe962b 0x2b0e1328ac2893b))) (q (q (w 0x30c433782df1739 0x54008801905ae 0x1ffc5ce4c31835a 0x30c40d685050a72) (w 0x299a618c6df0dde 0x195c61881ad002a 0x6400a80110dbe 0x30c616286be94cf)) (q (w 0x31561fe84410839 0x1aea584c39d1611 0x299e53386df0a32 0x11fa62bc3a114f9) (w 0xe941c944298852 0x104262cc4cf0996 0xa3446d4b2b9656 0x10ec6138af298b7)))) (q (q (q (w 0x1fb436b88c915ae 0x3154254852d0c5a 0x1b342c7858d08ae 0x1ba461884eb0dca) (w 0x1fbc1ee84d31362 0x11bc1a686ef0a2a 0x15dc2bc87ec95e7 0x26043f64c2789d6)) (q (w 0x16345798c550a5a 0x1b343f78c270b1e 0x30c41a684eb0dca 0x1ff411884d31362) (w 0x2bce37785150dd2 0x1d441b6802515d5 0x2bcc1b980430d0a 0x1b3461886e5069a))) (q (q (w 0x1b6c37487fd0462 0x1bbc34c8a670a2a 0x5400880190cae 0xffc2dc4aeb8dd6) (w 0x1bc453485f30842 0x10c342875115d6 0x2bcc1b9836d004a 0x134c37487fd0462)) (q (w 0xd3428a8c310db6 0x195c37286cd0dde 0x299c00a80110032 0x2e0a534c6eb0d32) (w 0x2bae21b81051876 0x2bce19c84df1655 0x18cc00783550c55 0x1b342c184430172))))) (q (q (q (q (w 0x26f21aac4d30dca 0x15e42ef862b938e 0x25141aa89330b1e 0x6cc0638af3036a) (w 0x30c44d888470dce 0x134c21b86e50d9a 0x19bc13585111382 0x44275866915d6)) (q (w 0x195c3778019002a 0x299c00a80190022 0x1bac53486bf0db6 0xef42ef43558d32) (w 0x5b41ec85a88db7 0x70c1a884fa87b3 0x299e28a8372938f 0xd52534c26503c9))) (q (q (w 0x19a43ed8699084a 0x1a6400a80110032 0x1a641c88354884b 0x1941f48a668723) (w 0x3644be812d003a 0xe4421d86d7069a 0x5400880190d76 0x1bac1aa8699030e)) (q (w 0x25f656183548723 0xffc2cb8b5f0fd5 0x237c45b84230ad6 0xa4c3d481c1069a) (w 0x1b9436686ef0522 0xe4406f826b061e 0x10962878355084a 0x64212897d0ca1)))) (q (q (q (w 0x30ca212c0150022 0xf2411e46cd847a 0xbd459982988dcb 0x4400c84250cde) (w 0xd5434c81ad002a 0x6ac53444258d7e 0x299c0328651035a 0x5400880190ee6)) (q (w 0xd54212834b07be 0x19a43ed842c8357 0x4400c846f08fa 0x273c62c497d802a) (w 0x2f92533c439091a 0x1b4c1c880df05fa 0x1b5c0cf85af14ce 0xd2c34c83550356))) (q (q (w 0x6400887730a2a 0x5421283b5047a 0x1fdc377439189d6 0x299a534c47d14cf) (w 0x29a4334843912fa 0x8f41c886f30a76 0x4400c81ab0dae 0xed42758699002a)) (q (w 0xd2421141ab884a 0x15b42c3827e8723 0x10e616b8a94884b 0x23722c3c4690821) (w 0xe94265497d891a 0xe3c24286cc94cf 0xff423d8ba68d9b 0x32c064845d0b82)))))) (q (q (q (q (q (w 0x63c430463f8c7e 0x37c41845af8b5e 0x44447148618242 0xcdc3ed843294d3) (w 0x26c1684b2b8826 0x235606388d49667 0x116c22c84750bbd 0xff44a8841c96bf)) (q (w 0x10ec06c8410974f 0x2f9622b845914e6 0x284a2c3c43b0b0d 0x15ac2104c278b56) (w 0x4944af81269877 0x316606485b892bf 0x16ac21d84691475 0x134c25d89ac9477))) (q (q (w 0x8a416c8b5e935b 0xc6c18b84b9096e 0x2c0c5ae8aa896bf 0x1bc035836096bb) (w 0x317e22d84b898bb 0xf3c0544c6187c6 0x4c21e7c1970166 0x2cde5a48135166e)) (q (w 0x62459b80db1261 0x9161228a8c9263 0x1f8259bc4750845 0x228c13183270436) (w 0x3545b948a38316 0x196a5b9c90f0cb6 0x1c3a631c109021e 0x11c0924c6584ce)))) (q (q (q (w 0x11940094c6780d6 0xd6c45d4c6988da 0x6f410d81569177 0xd1420783ad085e) (w 0x2e2c576440f8076 0x318c2074b8b8f5e 0x14040f6440f8076 0x19428c8c650ac2)) (q (w 0x258c34a834706e2 0x56c05945018d6e 0x77c284415b815a 0x10cc133815b03c6) (w 0x134c34a87af0a02 0xce40d784e512c6 0x318c0f1c7990d6e 0xd141d583ad0746))) (q (q (w 0x103c21b84350ebe 0x1ada207c03b0f4a 0x1c3c207850181b2 0x2e2c3d24c6b8f7e) (w 0xeb41d181e29717 0x1d7c1a283ab091e 0x1e946358117085e 0x1c3c207840b0076)) (q (w 0xee01d8c630f7e 0x1d0406a88110cb5 0xe439480c71016 0x76a0f1c70f035e) (w 0x134c27c87e50462 0x1ee41a3835b0f5e 0x127c21541db876a 0x11b4232890903b6))))) (q (q (q (q (w 0x1ca42968ae90582 0x78c208845711ae 0x1e9401d875f035e 0x119c5aa403b8f7e) (w 0xee01d87c083b7 0x78e13e82c50f81 0x74445e43ab8eae 0x22f622c8362881f)) (q (w 0x18bc330846f0966 0xd2c2e085bb0866 0x13e405a834706ca 0x1ecc0df865b040a) (w 0x1ee4625829f1022 0xcec34b84d30ef2 0x2dcc0de44b3867e 0x12cc0b781730d2a))) (q (q (w 0x12ce3af87a5035e 0x44425981bb0f65 0x6bc20787af1716 0x10d43cc84370d6e) (w 0x1a0c2fc84e0881f 0xdac1b384b9096e 0x2dc47c44b39376 0xcfc2598127024a)) (q (w 0x2e2c26986971896 0x5d43d287790f5e 0xd944cf899a8967 0x31944d7436786ce) (w 0xdcc1ee83e90d2a 0x16ec32247b38f32 0xeac141826f058a 0x6bc3bc811b0e52)))) (q (q (q (w 0x1104035833f0676 0x5d41b584b70972 0x1e9421b86b70eae 0x1e643df870f081e) (w 0xc6a322c03b086a 0x14b42e0826d1536 0x3241d582c5152a 0x191409087290f82)) (q (w 0x1ee429487b300d6 0x104c14284b30ef2 0x5d41b3833f035e 0x1e643d2840f0eae) (w 0xec21b86b7086a 0x13943df870f0ebe 0x1ca41d5857109c6 0x1e9401d81af081e))) (q (q (w 0xeae3df870f0ebe 0x78e394826b03c5 0x103e108820b0635 0xeac3a081af03c5) (w 0x24f422184b483c7 0x191645e84b48967 0xd94092828b09f1 0x112c25c857506d6)) (q (w 0x18bc259864509c2 0x26ec2dd800f0b8a 0x48406487288517 0xe2c19f828b01c2) (w 0x134c34b8c4b1716 0x6bc3bc87b909d6 0x1e6421b86b70826 0x1d7c3d2803b086a)))))))))) (q (q (q (q (w 0x19841d587410f7e 0x112e2598a808517 0x12ce03580e50249 0x1ca43e08589108d) (w 0x138c272836b0972 0xaec0c08b348c8b 0xb5c3ab8729108e 0xeac3a081e3035e)) (q (w 0xa2422547b38e1e 0x25c124853f06c6 0x17341ef83e90c5e 0x25e333865f0c16) (w 0xd9c04b864506e5 0x6bc3dc84e309ca 0x78c21a87990826 0x1704145800f11d6))) (q (q (w 0x1d0425987b311fa 0xec21b86b70756 0x1de43df87a50ebe 0x135c5648370812f) (w 0x14241a3875704ca 0x116446b42498a32 0x18bc34a88a3129e 0x2b241b983df07d2)) (q (w 0x99428483470492 0x15c414781bf0a32 0x6bc3dc86f3012e 0x78c3ab84350f32) (w 0x170414587af11d6 0x1d0425987b311fa 0xec21b86b70756 0x1efc3d2870f0ebe)))) (q (q (q (w 0x120c50640978ef2 0x193c04b837706f2 0x1e64209877911d6 0xec21b86b7086a) (w 0x1ca204bc3ab0e82 0x1adc04b806f1122 0x191204bc03b086e 0x25c14881250ae2)) (q (w 0x10dc35b81af0f66 0x1e9401d84350f32 0xeac3a087bf0ebe 0x211c16487c0812f) (w 0x25c124c1af0e52 0x2d3a04bc3ab0e82 0x92614882930492 0x202c13588470232))) (q (q (w 0x1ee40f180970e52 0xec21b86b7035e 0x1c3a01dc3ab0e82 0x89410180978376) (w 0x17040a486030282 0x1bcc00f80350072 0x4840b787790f72 0xa0c164826d04de)) (w 0xa042b98421008a 0x37c09181af0f82 0xe65c9878b0e52 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(5,32040223829836485148057604),(6,1491011),(7,1805979735667294212),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(22,7674638256168252850309),(23,7121289983751175291035),(28,5152261934490604203835767658848276),(29,139652406485118),(39,537323407446474332455985873033),(41,262474119626695511910847709250),(44,113260906021007),(46,91813382119477),(49,7305698876042572267655),(51,144128933447737351),(58,1012666085185398941849200246788),(61,5839020054),(75,1144009424181960830),(79,837764099563708551),(80,8301967182757513920662),(81,8486502191785355886791),(94,391843405895991315),(95,972865490711109768),(96,1153061705292783769),(97,140200685936793),(98,118207835963539),(104,1008890439170834528),(107,95669055668379),(137,7932987261437885997188),(148,8191322699826899116040),(158,3763527634444456501268),(171,1004423675800354956),(173,8228184702363708260488),(175,571992890830938160),(194,972861642219094161),(200,936832844864536709),(206,122060220342422),(208,218259904036963),(209,213861857525859),(210,5839020087),(211,1148541614803321039),(212,544992186539229222),(213,10939588632),(219,1315079681447600132),(220,1315106069726666756),(222,11544076420),(226,1324087980348203014),(227,1324114368627269638),(229,454899300049502253),(234,127558852468911),(236,1652879341253935148),(237,1153045214162165920),(238,126457663250599),(240,441403896880578610),(251,1806001728584532012),(253,554003234286264358),(255,792726452276879397),(256,572025878461669447),(257,102266259734690),(265,1148544910854791304),(267,14563614787),(268,140203303641295),(270,779213455983067284),(273,1067474069577007252),(279,30239925592079),(284,860289795288826018),(286,126457663250566),(290,122105418783589787157012497),(292,5152140597625562779041678913585174),(294,837766848812695697),(298,837766849014022289),(302,869296994543485073),(303,106115355779234),(331,69827377856572),(344,423386197419933718),(347,105565801250971),(359,37480611392548597437677612),(360,106115557081250),(373,1393940870750392606209846071949543447072178201),(374,869299743725289634),(376,77380661164105355702321312),(377,292763115857379348),(381,9445881489758484709529),(383,105015642783906),(387,1148522920622260386),(389,140200551743650),(390,468427692728123400),(392,4538191810746502094868),(400,9445881489759759950000),(405,80273342496835),(406,144296838723723621971026709771024144056324),(408,3468379712220525805572),(410,887298196832829572),(411,896305396087570564),(416,1459221259950268420),(418,13691822212),(426,12886237208),(428,12027736550504854511622),(432,2109625644049759123721647493791748),(447,17593863929873),(449,15053020595190753755202),(451,923326993851793540),(453,3837377684776531107872),(454,932334193106534532),(456,51682885623830),(457,119860593524899),(463,1639370194458026028),(471,58337607546889627984101508),(480,38387453479846891496267846),(482,140200014716967),(486,1153061706366836926),(487,7637821338010592051336),(488,118761685901462),(492,9408839390521353044118),(499,563003284902903825),(513,1751949738842415122),(519,59927746158624),(530,563017579627978772),(532,262472306053458114634320543810),(540,7047219239441146486809),(546,572025877991931983),(547,32040076413527476763377691),(551,572007736318550042),(553,628941247698974383220416757902),(554,123709958086810),(559,307041169708493862060008505410),(565,1013431426019328052),(576,38085000704551694606196761),(581,9445746394417134690464),(590,1148540514956050484),(594,120411020517526),(601,30238717452295),(605,468430992672546863),(609,15101255888),(610,32947139744644019507281964),(618,544996034964398118),(624,15053034108739421585474),(638,140200685994045),(639,21104030009139818081447655068085469228),(640,139647976980504),(645,1148545463832068262),(646,8523143429417253658646),(653,140202833838225),(658,163422896224259102404061036553),(659,108311090102342),(664,1639370194458083372),(665,1648386740299874350),(667,9408884418820978376866),(672,1648378493358686254),(673,1153061708313141463),(684,25994340362177373765050388),(686,140203706269759),(702,468429890140667909),(704,563017030409134125),(705,37782953708079925550268453),(706,2576128490155799620174094440783916),(707,123708212715668),(714,4685972948162437439538),(727,1148541614803255489),(730,1751936540138848260),(731,391858252256043033),(732,1769950938648330244),(733,1787965337157812228),(734,1148539963320828054),(735,1751958533056086060),(736,1823994134176776196),(737,3318039),(738,1842008532686258180),(739,69827377856604),(740,31435871731116694447521808),(741,3318025),(744,3252501),(746,3318037),(747,3350805),(749,441397847553171511),(750,14462814842529937571886),(751,262470492037476332793191841836),(752,3350807),(753,3219739),(756,3318049),(758,3219749),(759,3252517),(762,3252519),(764,3350823),(765,1769972931565568044),(766,14352044320389790793794),(767,1783483730447679532),(768,14499618272979467206722),(769,1819512527466643500),(770,1842030525603495980),(775,37480611406061045989883941),(776,3350845),(777,3187007),(780,38085074311363111413989420),(782,3350847),(783,68726724984891),(785,3252549),(786,3318085),(788,3252551),(789,468430992672677956),(790,14942340130748496445506),(791,14610298737421724516418),(792,1787978535861379090),(793,1801489334743490578),(794,1837518131762454546),(795,262472305868950137102397882384),(796,3318097),(797,544992186538844167),(798,15101206595),(799,67294743390343628106073905321132367893),(800,3318111),(803,262463237744553761983627837444),(804,80273342496875),(806,1071984270166900942),(808,92368775725188),(809,80273342496868),(811,864771401797632064),(812,80273342496892),(813,1143994578694602878),(820,963850593599782998),(823,819735405523927094),(824,1035908187637710950),(825,684627416702812184),(826,1008886589873487968),(828,2150098844208105591415719610859524),(833,88859885128367218314625030),(834,80273342496820),(839,572024230267854903),(843,544994935452770340),(849,1499283),(850,119860593524856),(856,69826370871355),(860,62871226962398830050476096),(862,563007134804615245),(864,968379483134885942),(866,454892702778163205),(868,9408852909568585629841),(869,1044962120432017577),(870,1035951624051941510),(871,1148541615004549172),(872,114905944997896),(874,47833453633555),(876,56630687506451),(877,2150170653798176453410861072367660),(878,33539064520742),(880,468430989786751023),(881,495453140528414807),(882,126457864577158),(883,32989040254996),(884,60480052568151),(886,391843405828882440),(888,1324087980348203017),(894,1148518521837469846),(900,4095641094161963606038),(907,92369245610118),(913,144297005587169337887797071298041693143044),(918,1013428675696337044),(919,126449676247092),(925,436899746759057433),(930,9445881513402145570985),(936,2150185501824687082370019671310342),(941,14647138180723541983236),(943,139646433435753),(944,31435650401713008331137047),(945,100063679160374),(947,51682885181459),(948,423386197889835033),(949,140200686051478),(950,8121032756),(951,8322490473),(953,80273342496888),(955,1002768005627685544232784904196),(957,761196308224721029),(962,1044962120432017543),(969,14647106643980540108804),(973,15436030057),(975,15089936610131060293671),(980,468430991934283783),(987,7181320242),(989,119687567144360528807575596),(993,56631157776466),(994,69827377741886),(995,13503588675189469765710),(996,108313439240333),(997,247607957346947703477347958790),(998,391843406298685460),(999,17593863946257),(1000,70126220505415531538866201),(1001,123710025072692),(1002,51682885394454),(1003,34088551882774),(1004,17114521753),(1005,84122774044758),(1006,1013416031312748668),(1007,1013428673683046536),(1008,106115691282594),(1009,972883632652992648),(1010,495453140528439366),(1011,311992929939422362203222278210),(1012,119308287156320),(1013,170161456337575601869779096912309474443270),(1014,4665266200863350616088533407465538),(1015,3837386685927398170694),(1016,106115690905654),(1017,140200014823574),(1018,17114521783),(1019,69827377872990),(1020,15101255833),(1021,572017632124526614),(1022,56631627538470),(1023,69827377872958),(1024,572024229194113079),(1025,572025878461554743),(1026,84122774044796),(1027,855768601864618126),(1028,123315119627687931564097602),(1029,30240126828564),(1030,311992929976338370547801489474),(1031,468429893160902701),(1033,59848580340445931772117127),(1034,14027366532),(1035,38387158331941710465277956),(1036,10067542163),(1037,1228947),(1038,58337423092961339508015254),(1039,495453140528382039),(1040,725163659089150004),(1041,7895931627206777421888),(1042,88520954478656),(1043,571992890495336480),(1044,69825498669118),(1045,972883632652992660),(1046,999919524538138766),(1047,1153027620230996128),(1048,10939973686),(1049,69827377725500),(1050,571992890495352870),(1051,572025878327337013),(1052,972865490711019653),(1053,13540387581146570522690),(1054,274854729019115366590001463342),(1055,572008834085085222),(1056,563017029805056045),(1057,563017030878896181),(1058,70126220361300344066990130),(1059,32989040255012),(1060,76771438557433324471173196),(1061,572010484829143110),(1062,14899970267),(1063,47832447107091),(1064,34088551882790),(1065,571992890495377446),(1066,123708011634850),(1067,4685909894469454929945),(1068,117661570228358),(1069,562985691106377760),(1070,572024229798355023),(1071,4685909891719534927897),(1072,734116428223029268),(1073,140750441808034),(1074,140750441922748),(1075,38387896237737305700835372),(1076,563017029805252677),(1077,1013416029299212421),(1078,990895284665188492),(1079,572024229395554366),(1080,53332488495121),(1081,70126220505421030774784055),(1082,4612172464368527114300),(1083,68725651431484),(1084,17114562779),(1085,936845489248239752),(1086,92368640614409),(1087,1144014372185055295),(1088,58337681351875366213795860),(1089,70126220757660545743331415),(1090,1040437078246555702),(1091,1013422079700615318),(1092,30240126844950),(1093,1148524020603781280),(1094,391843405627465735),(1095,140203706269879),(1096,238708374114467845),(1097,70126220505415531740192793),(1098,120958896832659),(1099,7674638263316085088398),(1100,563000534983155732),(1101,572010485164728400),(1102,1144031964371361887),(1103,572010485164728352),(1104,140203706269883),(1106,720660062952030231),(1107,990912327162527892),(1108,7305658333200229924999),(1109,118761685459092),(1110,109410601730128),(1111,83018967040070),(1112,17114259609),(1113,477901681171653233395792355415),(1114,1153052362061488304),(1115,4058752127208035762198),(1116,936844940499099784),(1117,1040455223477985487),(1119,1013430327178879174),(1120,1143983032882659388),(1121,17114603713),(1122,495453140528439334),(1123,896316942033502340),(1124,314470321470415540720478142508),(1125,468430992404308006),(1126,1153027620096721056),(1127,9445746394417134698656),(1128,9445746397715938082976),(1129,105011884302430),(1130,118760409899029),(1132,3837386685926659637270),(1133,56631157776406),(1134,123709958054038),(1135,56630687973398),(1136,999917878961954969),(1137,67102135271651103980306577),(1138,8301827554674377588872),(1139,8117414159882596286597),(1140,1008890439305035872),(1141,14647012062339038109700),(1142,106115154362518),(1143,69825297096763),(1144,1153061707238965410),(1145,869298093987987519),(1146,4685972947612547407904),(1147,869296994543140880),(1148,25994340335139282386731012),(1149,47832917008403),(1150,34088551653395),(1151,463918594536169494),(1152,2435204416456364179460),(1153,10805051408),(1154,122609976574072),(1155,69822679752751),(1156,1144034165945630846),(1157,1148524020469465248),(1158,6494033124651959435400),(1159,95119098388615),(1160,1153045214564819104),(1161,876604),(1162,32947139582506186584784942),(1163,38085074315869460290191404),(1164,120960775782541),(1165,8389484636),(1166,563003834994483255),(1167,68725651243067),(1168,118207634505848),(1169,69827176046639),(1170,1153035865628205165),(1171,1153061705292939440),(1172,109408386940936),(1173,66527634972742),(1174,58830852235300),(1175,2398355982998862823446),(1176,76775091553232561210859646),(1177,68725651284027),(1178,53332421533776),(1179,140200686092464),(1180,468430992672219143),(1181,468430992873758767),(1182,1801492083522560018),(1183,468430992672809039),(1184,3837377684772437008389),(1185,9445881511203122577584),(1186,486445941273698372),(1187,37480611536681379444654146),(1188,1751951388109856789),(1189,8523702366),(1190,69825297129531),(1191,141295700901952),(1192,68726725271643),(1193,563017029805154349),(1194,572024229395554336),(1195,563017030409003053),(1196,572025876515348512),(1197,4021858637960634998792),(1198,468427692862652424),(1199,20856405592774857411592198),(1200,108312969494662),(1201,468427692124086289),(1202,140203236507838),(1203,69825901322327),(1204,292766964148019217),(1205,118210252169382),(1206,17114579137),(1207,38387158331941711203450884),(1208,69826370822199),(1209,932341890627543180),(1210,127008023109777),(1211,269902968788186869195566759980),(1212,33551602663459632861003820),(1213,5192853998656006587547736383684758),(1214,140202833797270),(1215,981902380337037398),(1216,21103644601263457654040081686669410348),(1217,1148544911525945506),(1218,468429891281559557),(1219,1153027620231151761),(1220,113809185407112),(1221,68723436593188),(1222,1148541615004549240),(1223,122408425186410819356295234),(1224,119688342092277903713206338),(1225,1648386740299874343),(1226,53332622442513),(1227,15089828501747556081668),(1228,122060220317767),(1229,67103315556981958162718728),(1230,68726725247067),(1232,8117490733720645304465),(1233,936844940499099788),(1234,6493974569610130817159),(1235,436893149622231072),(1236,468427692862636064),(1237,47830903496711),(1238,3837386693622905561120),(1239,71335146761945853747134633),(1240,563007134804754509),(1241,563000536124137532),(1242,69823398966405338145874054),(1243,468418346409451527),(1244,468430992874135631),(1245,3837386691975785865248),(1246,468430991464718404),(1247,2990405),(1248,463906499438460975),(1249,463901001544548359),(1250,144296838723706290810476723457673614475268),(1251,495453140528062471),(1252,999917878961578119),(1253,69826371084375),(1254,106115154436265),(1255,1148538315999994054),(1256,77380660763244850986803225),(1257,53332622385169),(1258,92369245626500),(1259,569517707998561897618575900820),(1260,7010550965915685666961),(1261,1035946675980648582),(1262,17614096554156082120614521895129235460),(1263,126455112474729),(1264,106113677393944),(1265,972895727750684820),(1266,140200685994137),(1267,55312193634059060834254911),(1268,55313042283380487756718167),(1269,91816133959767),(1270,1153052362329686097),(1271,2150168177918503742550628370685956),(1272,972895730301067399),(1273,563003285842878496),(1274,563000535318634528),(1275,8560329699375181013126),(1276,2576128491667288936085707345477676),(1277,544991085618315332),(1278,131404458352765),(1279,69827377520690),(1280,436884899660742676),(1281,1013431976714764496),(1282,67074706038837),(1283,1013431976446263501),(1284,77380661308244735987212496),(1285,8302034753247350751377),(1286,53332622811168),(1287,6979870728),(1288,8707854107422026244236),(1289,140754603008222),(1290,8560068465856640852101),(1291,1153061707440578750),(1292,2150175605558518084890695901233196),(1293,534838459649448171793478631492),(1294,1153061708313141438),(1295,140754602811582),(1296,563000534513369133),(1297,571992890830938144),(1298,562985691710398496),(1299,1076417492459208774),(1300,1153045214564909216),(1301,571992890495352854),(1302,571992890495377430),(1303,9445746397716005126337),(1304,122060287959175),(1305,8486502191785355886726),(1306,8560050449808729710601),(1307,122060220711047),(1308,126457663250575),(1309,17114603673),(1310,123153825849411),(1311,6308945987),(1312,4686035998007800373303),(1313,1747423596542001168),(1314,119305065381912),(1315,999917328668999815),(1316,4685864843627626668057),(1317,30830043577577798159613956),(1318,562985691106394148),(1319,7674768869354546274440),(1320,923334691372802184),(1321,11275280489),(1322,140200014692391),(1323,17614096554156082120619024945135108102),(1324,436884902009765913),(1325,14429905062),(1326,490949539357368390),(1327,262470492332655769768214151186),(1328,5192928265382676990855906528378902),(1329,572025879535558743),(1330,311994441502525245713119985710),(1331,77379554490087315038904480),(1332,67103315912816914985123985),(1333,990910677895086228),(1334,1747451633954234372),(1335,79173159493713),(1336,32038674285319895036256262),(1337,1008926177124515936),(1338,262470492037476332790507159556),(1339,468427693399597124),(1340,572013781216305199),(1341,104465886920839),(1342,32040076413534073967444034),(1343,69824827506767),(1345,68726724976693),(1346,119687567288493311217205314),(1347,1648378493358686257),(1348,391847256133115929),(1349,140200014823577),(1350,14905446628856175190060),(1351,117661570228361),(1352,140203303690438),(1353,27204004155144888637243396),(1354,4612122903329531928601),(1355,127008492937351),(1356,17614218290707897049534109230584750124),(1358,87971199107208),(1359,574473998380395573308752715798),(1360,423386197419933721),(1361,14647106646730057334788),(1362,3210048751038498021398),(1363,32038895686787773938122796),(1364,51682885427219),(1365,1148544911861424294),(1366,1153045214564843680),(1367,1148539963723554978),(1368,144296838723706290810587421937615168020501),(1369,436884902143983641),(1370,15089914069593136472110),(1371,572013783833829438),(1372,468429893093924934),(1373,391851654649405465),(1374,79168327065609),(1375,119860593524788),(1376,12282282137),(1377,127556302217379),(1378,972865490711117847),(1379,122060220711095),(1381,391843405828792327),(1382,123708011577506),(1383,32040297616812779986280454),(1384,57180980633668),(1385,108308875436111),(1386,123709958054071),(1387,14905541226988472623148),(1388,1576329145255452749),(1389,119860593524904),(1390,88859885128367218314625047),(1391,563009333223759925),(1392,67623992074276),(1393,18112131092258351762118115267283402758),(1394,2028404388097684947838993942331398),(1395,14905446628856040955950),(1396,563000534983155748),(1397,1035946124077375622),(1398,468430992873914404),(1399,544750443514487765663128535094),(1400,633902372972501819284898897945),(1401,65287455058441276850929701),(1402,6494042131851214160008),(1403,311992929976338372197068931138),(1404,88859885128368867582066694),(1405,7084198295981418356761),(1406,118478567708927282362368006),(1407,1153061707239252167),(1408,1324114369768120326),(1409,1324114371378864147),(1410,127006345191593),(1411,6494015111894663348244),(1412,57180846399558),(1413,110621398517228527652814911),(1414,490925348289396781),(1415,906210496653136089734894305340),(1416,9445746397716005118112),(1417,67102135280663800927486102),(1418,123708011634857),(1419,141302344679488),(1420,572024227247915055),(1421,10773348928149528936452),(1422,7181353014),(1423,58829375463477),(1424,100615448461432),(1425,274855635860936928313903366196),(1426,79172890468361),(1427,84122774044792),(1428,127558852403366),(1429,67103315818230876375924868),(1430,123710025072760),(1431,648584323548848153),(1432,490949539155984452),(1433,869298642804154511),(1435,436896997912920086),(1436,4058752127208773836847),(1437,35735805804561),(1438,563009331411722260),(1439,13745371906055),(1440,47830433693703),(1441,70126220505421030774726681),(1442,648584321401364505),(1443,562985691240636436),(1444,1143998428126150782),(1445,100615448461436),(1446,869291495843684413),(1447,38085074315869460290175015),(1448,2555846072693576652372803670343702),(1449,1013429776953213048),(1451,990912325283381388),(1452,311998672742776795077575876647),(1453,9445602257236074447001),(1454,262474119515960996575675080723),(1455,170158797699022539169002621727426616852512),(1456,262474421489161483201370275844),(1457,17614360195764928077432756408097587204),(1458,53332622712849),(1459,88255274473445787856699396),(1460,990879888884990013),(1461,824253300950188182),(1462,37480611406062145702838309),(1463,468427692258238472),(1464,117661570228367),(1466,1035933475532513344),(1467,2576168108166656024956687278940204),(1468,12282331286),(1469,436900846203306001),(1470,2150098845719558045365482201071620),(1471,140202699489448),(1472,17614096554156082120646062487361650708),(1473,122060220588185),(1474,35735805788177),(1475,999919526551486614),(1476,9445746396615688159352),(1478,31435797993665150559920133),(1479,1035951067718557792),(1480,126451958226996),(1481,1144014920800567422),(1482,1035927977974374454),(1483,123153423343712),(1484,126454776930409),(1485,140203303690406),(1486,127558852305022),(1487,83571004743704),(1488,10939736169),(1489,30225580753349873957486598),(1490,29139474219027),(1491,563009333156831302),(1492,122106193731489567527501856),(1493,824241753930367028),(1494,9445777927860393476271),(1495,990895282853126277),(1496,8191286718314249896081),(1497,29139205824517),(1498,7305671852795540676743),(1499,8523219990611120283700),(1500,32989308690452),(1501,81922609938484),(1502,67102393535080832861208718),(1503,65894058146399393546289284),(1504,423386197420032007),(1505,109408386842632),(1506,70126220757662195010773079),(1507,436884902144081945),(1508,468422194498838549),(1509,3837283092687386517525),(1510,1747451636101980164),(1511,468418896635412488),(1512,91812912341014),(1513,8265132254600799387796),(1514,51683154124822),(1515,69825095983126),(1516,1747409850968719364),(1517,108097937136992260),(1518,2213857015963320467462),(1519,7674566190327542120583),(1520,1013429776953229480),(1521,166646381761675270),(1522,539804124335290324980006101083),(1523,56631157776435),(1524,468427692258304017),(1525,1153061707843379419),(1526,140754602811585),(1527,1153045214162182304),(1528,391843406298685448),(1529,122106193731488467680346156),(1530,4685941425714630418487),(1531,2251609936497372893390938084573223),(1532,3837386693625053306912),(1533,1010196854899879905402200621122),(1534,106115154362521),(1535,67626878091351),(1536,127006345191559),(1537,10847153946333620658230),(1538,1153027620231053345),(1539,123314344747334449559617602),(1540,11953958589105986699334),(1541,2150187977402165231818591191613446),(1542,17614380562366242903174474958121779266),(1543,15089733919008555704326),(1544,60814736648292622923026492487753121862),(1545,105561237299264),(1546,123706333732928),(1547,9445746397716005126289),(1548,11990775497364351410180),(1549,5192928277471935186997798081298457),(1550,122602459422742),(1551,1182079706313987707294388824990926874981056516),(1552,463922444504342535),(1553,33249297426088228964261943),(1554,38387232159450402956697625),(1555,140203236532446),(1556,108099036849946628),(1557,3910970979345934680080),(1558,69825297080375),(1559,17614340000019892293845105676510470190),(1560,89618586804285),(1561,123709958054086),(1562,864759856120037483),(1563,1013431976714698945),(1564,837766849148240017),(1565,67625804152854),(1566,1035947775090065607),(1567,2089179),(1568,1148545463832207567),(1569,17593863946245),(1570,21104029996757999467943174895263260718),(1571,119688268305298858082418720),(1572,12953510038),(1573,299612925378856203508879925255),(1574,2150098845719594947859730302967830),(1575,67103352950414751847989380),(1576,2576128491969815615468933743214658),(1577,314468810054909132747471159362),(1578,51133398310982),(1579,32947139726638968994381890),(1580,118779396986059571631013892),(1581,3800452665382124576807),(1582,257522661627167861782427672585),(1583,563003285104599072),(1584,68725986926624),(1587,21442624430087),(1588,14832746629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522652,get4 s2522652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52404b802f0e1d 0x31c5c980350302 0xd82017c6f30072 0x1de458287af06ae) (w 0x9f42b8801f050a 0x13842c64039835e 0xe4387409795d2 0x6bc13e85730842)) (q (w 0xaec39480df0f16 0x1bcc017821b05da 0x1d43d740398076 0xef404b81d504de) (w 0x15cc3ea82d10842 0xe4287827d0ada 0x6bc3bc86f3003e 0x1ca406f878b0f82))) (q (q (w 0x6f401d802f0576 0xbe01d802f0436 0x9940c087f1063d 0x20741684039850a) (w 0x1c3c37980390436 0x2d64423402f805e 0xc3c3dc8a890526 0x6bc3e0826b01d2)) (q (w 0x1d0401d878b0e52 0xd24424402f805e 0x293201cc4210882 0x2c0c067409784d6) (w 0x2c040008acb0dda 0x2a342fd85d50be6 0xa4416e82d90526 0x19c12341bd81d2)))) (q (q (q (w 0x17ec2e0860901ce 0xc6c18b82290c06 0x46401c87d480cf 0x2ba4065806702ea) (w 0xb14137826d0506 0x6bc3bc87b90e52 0x15cc3ab878b0f82 0xec3e0852d0a56)) (q (w 0x8a430c4039805e 0xe601c87a48077 0x15b401c88430e51 0xe601787570f82) (w 0x6bc01c8a4d0e51 0xbe01787570f82 0xe63cc843b1261 0x9b418b89570075))) (q (q (w 0x293404b831b0ada 0x1ee439487a5058a 0x4b201dc7c1035e 0x3640b781d59692) (w 0x52c15b815283c7 0x78c01a81bb0437 0x78e06c816f061e 0x75434a80351311)) (q (w 0x11943cc890902ee 0x5bc0f1846908da 0x5dc01c403581b2 0x1c3c01a80810d2a) (w 0xd601786b70076 0x211a01ccb510521 0x3f43a0826b0492 0x1ca40d787b901be))))) (q (q (q (q (w 0x211c15d83ae8077 0x23b409f8741043a 0x1e432d81af0de6 0xec3bd812d03be) (w 0x1adc39480d90326 0x1c3c01a8757005e 0xd61cb8340805f 0x2afa01dc0d90b0d)) (q (w 0x75622883cb074a 0x77e1fa83ef157d 0x1a120f1c5391439 0x2afa10ec10301f2) (w 0x424627424987e2 0x2afa144c42f021e 0x132a145c3ed07e6 0xade245891108d6))) (q (q (w 0x2192176c35f13e1 0xb44192435785fa 0xd8e250896c86c3 0x2afa1b3c14302d5) (w 0xfdc55f43778286 0x233412982d08757 0xebe431818104a7 0x16ea1e5c0a3139d)) (q (w 0x5aa1f7c06f00d6 0xa2a0b5c31f1666 0x1cec38943f588c6 0xfc42328abe8843) (w 0xe940b9867d0897 0x114622b83dd0972 0x10b2225c3a50895 0xfec1e480ff086e)))) (q (q (q (w 0x129c228869d0896 0xada1fdc3a503aa 0x1c6c25f84bd0982 0x1c6a15bc1d507f6) (w 0x30fc12443fb88d2 0xf7425c81770cfa 0xc9a124c3a508ae 0xbf42d685a70aaa)) (q (w 0x12e4124816f0e26 0x115c1ee83f50e36 0x226c1fd41d583aa 0xadc38c81d50e52) (w 0x2eba0eac45707ba 0x24e44e142498576 0xe9624e8a12856f 0xfd624c849f157d))) (q (q (w 0x1ca21fdc1090d09 0x27455f444b8942 0x11ae585859c88a3 0xf7c2cc83bf06d9) (w 0xa2c26343bf88f2 0xdd402283588907 0x5fc534435986da 0x11e41ef84b0893b)) (q (w 0x162c59187f6897b 0x15dc3e28833054a 0x133c0ea84ca897f 0x112405c8a5e8983) (w 0x1c544af89628893 0x10ca29fc071007e 0x1c9a02bc05b00ae 0x1556518846f0f8a)))))) (q (q (q (q (q (w 0x288a2c3c35f0861 0x5d425f45cd82ea 0x62c1fb80b08c17 0x6fc41f871304c6) (w 0x19f404c8077176a 0x10b423783f513a6 0x20b2322c6f5021e 0x2c41fb8abf07ea)) (q (w 0x193e4e9867d0316 0x2a40b6808b0fc1 0x19f2376c6bf0316 0xd1c23786ed17d2) (w 0x193c02f805500b6 0x16c1ae876d04ca 0x1bd4389805f00aa 0x42e085829e8c9f))) (q (q (w 0x87610e807f0de9 0x11b421b83f5085d 0x2f0c21846ed843a 0x36439dc4110672) (w 0x19421b876d0dda 0x1c7210ec21d0e4a 0x36409946ed8a5a 0x3fc21b821d0ef7)) (q (w 0x1ece06e8bba843b 0x2afa408c46d07e9 0x43c1fd481d88ce 0x20b613386f487f7) (w 0xfec39d806502b6 0xeb41a189630cfa 0x1c6c20883390746 0xfd43b6821d0d3a)))) (q (q (q (w 0x56e3928811091e 0xdc0bf882d0165 0x258c1a2867d0066 0xd1c1b683dd0672) (w 0x1db4019c3390856 0x56c10e869d0e36 0x200c25f473b8e4a 0xa541388bf69023)) (q (w 0x11cc2c287ff0522 0x1c4440884791022 0x37c108852b0222 0x1c9c38e88330b8e) (w 0x1cec2088457085e 0x56c39087150e36 0x204625d859a8e77 0x19f241fc4690e75))) (q (q (w 0xdb403883dd1416 0x10ac19c834706e2 0x1a7439d883f0822 0x56c392876d043a) (w 0x10441a183fa8e77 0x11b439d815b085e 0xb7c327415b8e76 0x56c3d986450aaa)) (q (w 0x155610e869d0e4a 0xb9a305c60b0969 0x8d447785df058e 0x186c2bb859d0fee) (w 0x103c56b461b8c5a 0x186c327858d02ea 0x182c22c862d0f66 0x10bc218846f0b3a))))) (q (q (q (q (w 0x56c39087150aaa 0x87434e8577072a 0x1eca218c7250e36 0x10c442e871f0b0e) (w 0x1c9c38d815b0aee 0x19f40ef84c28863 0xe2421880c7170a 0x77e10e869d02b6)) (q (w 0x66c2aac5b103b5 0x77e21881df0e26 0x56c0ef810f0f65 0x10c6232884c83bf) (w 0x10b41ae8645957e 0x56c3d983f5021e 0x35c0b3415b83be 0x43c04c890f00c6))) (q (q (w 0x574054406382fe 0x214389814b04c6 0x10cc06f83fb1402 0x10d438d821d0d3a) (w 0x18c3d9817f02b6 0x6ec01e40638d7e 0x22c3d9868501af 0x1274088881b121e)) (q (w 0x11945ab41df8d7e 0x7541e480628c9f 0x193c55f809d0156 0x1c433e817f00ca) (w 0x18a39dc21d0d3a 0x4fc0a3868506ba 0x5fc032809d02ce 0x1c433e808507f6)))) (q (q (q (w 0x1cec322821d0d3a 0xd741bb8166828f 0x1ecc031810f0132 0x19f40bf8147080e) (w 0x87434e806500e2 0x4a4091414782b6 0x87434e876d028e 0x2aa094c6f50e4a)) (q (w 0xfec091808500ca 0x30e2055c17f01be 0x21401681479346 0x5041ae8685080f) (w 0x2ac0b38433027e 0x87434e86bf013a 0x19f41ee864502fe 0x10d438d812907d2))) (q (q (w 0x28545b540ab82b6 0x1a1411e81d10a32 0x4a635f8099013a 0x21432783cf157d) (w 0x1f406382630316 0xc621fdc0ab07f6 0x31342e686458412 0x1f3a39dc17505be)) (q (w 0xfec37a47cf82e6 0x1cec38987cf0cfa 0x37c2138ac70e22 0x87434e87210e2a) (w 0xfee0ad84350e36 0x5b40b4809d06ed 0x5840ea80ae86ef 0x22c169814902a6))))))) (q (q (q (q (q (q (w 0xddc17787e104ba 0x1afc0b781750e26 0x22c5b48bc68293 0x77c24e8713080a) (w 0xb5c47e871105ea 0x19437a86bf06ee 0x49403587151202 0x1f3c33e81491886)) (q (w 0x10d438d80c707f6 0x2ac10e869d02b6 0x1c6c3e7867d02fe 0x87434e815b086a) (w 0xdcc024895e8293 0x18ba0b0c3e912c6 0xddc1ef82d71052 0x33c1b985d102fe))) (q (q (w 0x1c8438a80010092 0xdc20eac0b70236 0x7540efc95f1332 0x46418681610cfa) (w 0x2ac1fd81490236 0x1db410e869d0e2a 0x56c39284350e36 0x1db438a81de8157)) (q (w 0x46408d80df0e4a 0xeca0a4c21d0d3a 0x12741ee83390446 0x1c441b9837102fe) (w 0x46c0a480e50092 0x31c10e869d0d7e 0x23423687250eda 0x1bb430141498156)))) (q (q (q (w 0x1f142c6871105c6 0x1c9c112849d0aee 0x1c4c15d82d105a6 0x5bc0ba899102a6) (w 0x33c09285d50ba2 0x1c54003800100d6 0x87434e86bf0e42 0x10d438d80c7072a)) (q (w 0x2ac046846d02b6 0xfdc05740cf8292 0x504168825d0136 0x5d40a581530e26) (w 0x23435f812502de 0x1a1406b820282c3 0x2a41d180990136 0x52c0a0824d0166))) (q (q (w 0x2d404686bf02fe 0x19401089010dea 0x11b40a480cf02c2 0x2ac10e869d0e2a) (w 0x56c21a871b018e 0x16342948a108137 0x1a141a187270aee 0x52c0a9813f0576)) (q (w 0x1ecc046846d02fe 0x1bd2067c0ab06be 0x2a40b38141049a 0x8f402d805502fe) (w 0x56c35f8427019e 0x33e055808d070a 0x5041fb8147015d 0x1afc087809902ce))))) (q (q (q (q (w 0x1bd206bc17f011a 0x37c0b0806500c6 0x1a7406b87b30866 0x56c21a871b043a) (w 0x33c055846d0136 0x1c41f4899a80c7 0x1a74031867d02e6 0x10d438d876d043a)) (q (w 0x117a031c15b0e4a 0xb4204dc8290f8a 0x1ecc04681571346 0x2ba055c18b0d7e) (w 0x2ae05580cf8132 0x35e134818b011a 0xb1c22f414788ae 0x82c14b87268293))) (q (q (w 0x12bc4c081490636 0xe541ef809b05c2 0x1c6c031846f07ea 0x1c54390815b086a) (w 0x1164393409b8e26 0x52406b809a8293 0x1a744e9867d08ae 0x18c1fa821d08de)) (q (w 0x56c21a871b07ba 0x26c30587268137 0x1c6c10e869d0e42 0x18c237815b086a) (w 0xfdc13480aa8137 0xb4443640ab811a 0x1c4a06bc25104ba 0x5bc0ba84570156)))) (q (q (q (w 0xfd404d84b70962 0x18c23789d30cfa 0x1a740ad84350e36 0x25b43944063843a) (w 0x26e39484a100c6 0x82462640ab80c6 0x1c8438a8bc71566 0x52610e869d02ea)) (q (w 0x112a0adc9af0de9 0x16ac241416180c6 0x115c0318729086a 0x20b4056416782c2) (w 0x19f451b805500b6 0x1db410e869d12c6 0x14120eac1610e4a 0x155c15c82030476))) (q (q (w 0x77e1d981510a6a 0x9040ef83b102b5 0xb5c5e383190576 0x8f42a28a1312ca) (w 0x1ca421784330812 0x5843d9838500c6 0x1c6c0ba86bf08ae 0x87434e838902ce)) (q (w 0x21ea0adc0ab0e26 0x1bd4032808d04ce 0x37c3e781250cfa 0x59c38d817502b6) (w 0x1c4c10e869d0712 0x2af44cd415b8156 0x5d40ad83dd07ee 0x1a741c481670e36)))))) (q (q (q (q (q (w 0x1db40558713043a 0x2b20adc1610e4a 0x19437a826700ae 0x2341fb81d512be) (w 0x1c6c0ba853f0cfa 0x56c01f8a31086a 0x1c943b687130e2a 0x87434e80ab02c2)) (q (w 0xd7461f8abe80af 0x28dc02b80630e52 0x5fc10d40ad82c2 0x1a14042803d0376) (w 0x1940358901016a 0x310c092867d0dea 0x1c5406f81210f9e 0x1a74389871b02ea))) (q (q (w 0x1c444758148807b 0x18bc2d4888f05ae 0x30fc55f83b507a6 0xf42198347130a) (w 0x1c8438a840d0812 0x1c4c02b80630e52 0x1db410e869d0156 0x116c22b81610e4a)) (q (w 0xf638d80ad08b2 0x1ecc01e80330821 0x1a7438d8057015a 0x584392876d043a) (w 0xce393871d08ae 0x16ac51883a50d99 0x1ca4019843502ce 0xce0b0805700c6)))) (q (q (q (w 0x207201ec10f148d 0x7fc272405788c2 0x1c7438f84d30352 0xdac056c6f50a32) (w 0x2b20a4c12500ca 0x311a056c37100ca 0x1c7c31d89ad0b76 0x1c8438a85190e3a)) (q (w 0x49c05b80290dea 0xd1c0a480ad06d6 0x1c9c0ba855b0972 0x1db410e869d0066) (w 0x4941b48148815b 0x156c056843301be 0x1a7401981750972 0x2b6392876d043a))) (q (q (w 0x134c49d8c4b0c8d 0x56e0658c588293 0x8e20b0c3b70fdd 0x202a0b3c2b5042a) (w 0x75644880cb0046 0xd20efc87d0245 0x83c26f839f137e 0x13ac3f641ff8056)) (q (w 0x23bc11a81d88447 0x11ec4e587c508d6 0x15bc56e42398aee 0xeca11dc423083a) (w 0x1e12044c3430112 0x110441e424d86be 0x16742cd822b0786 0x210c1d08913062a))))) (q (q (q (q (w 0x94616288330aee 0x976230846715b5 0x1644114839b0bbd 0x27d4499831b062e) (w 0xae61528914856b 0x8b42b5858b0b1e 0x3a43b48aa1083e 0xba415780bc85df)) (q (w 0x17d40ba811f0c2e 0x1b641b48b010972 0x11dc42788fb045a 0xe8441d40bd9552) (w 0x15dc419858d161e 0xf0c2bb858f0882 0x1afa157c7ff0f8a 0x264c3f24377952a))) (q (q (w 0xfe460b439f8352 0xec60cc86c8874b 0x125400e83f91559 0x1b5c0b781710b56) (w 0x1bbc6188377062e 0x4400a83550d8e 0xc5a1dbc2d70032 0x116450c43f58232)) (q (w 0xfee50684b5096e 0x10161488b010525 0x15a4204ca270b51 0x2a1c48381d8881b) (w 0x171c19e8b3083b3 0x23243018b090b82 0x82c2c6433d8a7a 0xa3a213c2c7062a)))) (q (q (q (w 0x105c138891d09de 0x23ec47f847b067a 0xa14006851f0f8a 0xcf220bc7a9069a) (w 0x165c55487c307fa 0xd343d4841705c6 0xcf6142800d0a3e 0xeec298833f06d9)) (q (w 0x297220bc51f0c5a 0x112e58485c70736 0x105c1dd89b70b75 0x10741fe83ff0bbe) (w 0x27e433187f70846 0x105e30186050bfe 0x1f1422fc2350fed 0x120e2d68bec88c3))) (q (q (w 0x312229fc48f15a9 0x10ec3ef45578222 0xf6625183d88ab7 0x25e215cc51d0571) (w 0x5fc471459d8a3e 0x191e1a48b368c17 0x1d6a06bc19701ad 0x3245d246c9947e)) (q (w 0x1bb616e892e8d9b 0x275a3adc46f1655 0x246c623478587a2 0x1fb62888c4a8f67) (w 0xad230dc94b0c35 0x14440a442b59236 0x1fbe28a87ac8293 0x30d23e4c7c90435)))))))) (q (q (q (q (q (q (q (w 0x16ac5f5481b8a3a 0xaec2948296903b 0x20ee18385a4905b 0x25a241fc3070535) (w 0xedc1834849858e 0x1254613484d85fa 0x1edc0298574909f 0xe0c23d846a80a7)) (q (w 0x211a3dbc8090cda 0x20261648297041e 0x21b62bc84410b1d 0xa9615382a50521) (w 0x1f84168808b029d 0x123451842a785f2 0x228e1f684c890f7 0x22f62478a67119d))) (q (q (w 0x1fda100c3bd0401 0x2ef21dec3bb0772 0x2bc4d182610616 0x8b411a84fa919f) (w 0xdcc01a837091af 0x238e29c888e806b 0x2342476c17d170d 0x28c21548d18912)) (q (w 0x242629f873e8147 0x115248ac0710d25 0x5cc34944558286 0x1fee27987fa925f) (w 0x7d40f882d91899 0x24c64e08c1e83eb 0x223249dc49b0b49 0x16b44a1488d8082)))) (q (q (q (w 0x11dc4f38ab69287 0x7545be4957869a 0x2a1a4afc285001a 0x21bc0e385f90cda) (w 0xb3c15586dd0d62 0xafc43781d88557 0x82416f85770ffe 0x3944af82090556)) (q (w 0x241c142800d0e76 0x173416f88fd104e 0x14444a241d982ea 0x14b440782968413) (w 0x11dc22c84be8557 0xb3e23b8460857f 0x12fe26988c91021 0x304239dc79f0cd9))) (q (q (w 0x144c38e479f8ade 0x14e452a84fa904f 0x1c4446f80df0a2a 0x1ca434e834d0b6e) (w 0x16dc388888f08ee 0x1ca4237869d069a 0xf8c1b9486f88ee 0x1994333860107de)) (q (w 0x11d4238886f0f3e 0x145438a872108ee 0x1e7e34e86d9069a 0x21be31785f50475) (w 0x1d84074816107c6 0x1e7c3e1842307fa 0x1a7428a87150e42 0x14ec437479f869a))))) (q (q (q (q (w 0x1c54390844b184a 0xd3427a83fd0e4e 0xdca437c5150ade 0x199c30083ef179e) (w 0x1bc2483c5330cca 0x1ac2dc85f315e2 0xeec3158373004a 0x21bc39485ab120e)) (q (w 0xff438d87150e42 0x13e427a823107fe 0x21be28a856f069a 0x112c29d880114ad) (w 0xff42b5834d0a2a 0x1b3c260480187fe 0xdd2367c5ab03b6 0x257235ec33b0d7a))) (q (q (w 0x13ac397495d8692 0x25e61a1841092bf 0x49212ac26104a9 0x26ac2e2498987de) (w 0x186c20782969327 0x12d450682eb08b2 0x256416789550f8a 0xbae23b857702ea)) (q (w 0x15dc2e382b90b1d 0x26665db87288573 0x37c37a81d10541 0x1f1410082d70846) (w 0x139a4cfc47d0e4e 0x7c2c581b7073a 0x41c34285ef0a56 0xa8460085ff13f2)))) (q (q (q (w 0x1c8416b82db05c2 0x6de2bb85810e2a 0x6dc150856f115d 0xd1c29c859b05ae) (w 0x160443386cb0a0a 0x267c2bb84eb0e3a 0x1c4c39381d10a32 0x315c14b41b7962a)) (q (w 0x1c6c0db86f489cf 0x1c620dbc7291332 0x1ca40db86cb80c6 0x22be1fc84c8836f) (w 0x16724ccc3bd0c6d 0x267e25e883311de 0x26be0e887f3036d 0x95e12b8b3b0e25))) (q (q (w 0x19f412b851903cd 0x74403f807d0d3a 0x6da12bc9af01be 0x95c5d549b78426) (w 0x95e4d789b700a2 0x6ec10980511755 0x84e0db89af04ae 0x1afc10983071609)) (q (w 0x12da0dbc6f5036e 0x264342421387be 0x27e453e895284af 0xb845c8872f0896) (w 0x1fdc4e5859b08fa 0x1c6438a87210d62 0x1c9403187270aee 0x2002183c1b7094e)))))) (q (q (q (q (q (w 0x1f0c2b7886f1272 0x1c9438a872111b6 0x311453e88328d63 0x112c358886f88f6) (w 0x1c543908b910e5e 0x1c643928727094e 0x1c7c29d853d00c6 0x2002183c307036e)) (q (w 0x236c465884b008e 0x6dc38f8b910e5e 0x1c8438a828505d6 0x18c393871908ee) (w 0x1c6423b87f70e4a 0x1c6a175c0630e4e 0x3ba175c2eb060e 0x1f0c2f0804707fe))) (q (q (w 0xf8c25683831196 0xa7c4f5871c81df 0x87438c81b70e3e 0x12e2183c69d01fa) (w 0x1e7c38c42b5856a 0x178639284b50066 0x1a8c0bf812902d9 0xc240888ac70dea)) (q (w 0x178423782eb0e52 0xcc438867d022e 0x5d40db871f0e32 0x45c3cf871b060e) (w 0x1c7c392871b060e 0x146c33e4129836e 0x2bdc0b0837300e2 0xbac39487150e42)))) (q (q (q (w 0x2c2422b8129094e 0x14540198719069a 0xc1e0db871f0e4a 0xec19c8ad114f9) (w 0x1c5439083070d3a 0x2c242208129094e 0x14540198719069a 0xc1e0db871f0e4a)) (q (w 0x1bd4086890f0c15 0x10342c782490d0a 0xc243518719069a 0x1afc0b8867d0a7e) (w 0x145409482eb0e52 0x5bc39281b70e3e 0xdb419c803a821b 0x1c64264834d07ba))) (q (q (w 0x43434e821d0876 0x1c7c28a846f0252 0x1c940b78307036e 0x1c62086c12908d2) (w 0x9261a3872f1866 0x1786113822b09f5 0x1454269893f073d 0x25441dc880c8d0b)) (q (w 0x1a1433185311812 0x24cc4fa86050cda 0x2b6428a87b30c46 0x1c5439086050caa) (w 0x1c944fa8933094e 0x235c2f083188cab 0x1c9428a86550bc3 0xc1c38f8727021a))))) (q (q (q (q (w 0xbac094846f0492 0x14fc094410d836e 0x15bc47186e2860f 0x6dc38f85150f86) (w 0x14e42d446558e4a 0xbac32a87288d0b 0x12541838719021a 0x43609482eb0e52)) (q (w 0x116c258839b0b15 0x37c3b587288253 0x6dc38f88db13d2 0x1c94393810d0e26) (w 0x1ff411886f085d7 0x17d43118c090dd2 0x1c842548a8506e6 0x1cbc58482850e2a))) (q (q (w 0x1c940db871f0a2a 0x1c4c055871905d6 0x22c43944307821a 0x1c7c39284770f3e) (w 0x2ac38c439b836e 0xc1c25a839b0c47 0x1c4a183c10d0e26 0x1e7a055c10d0156)) (q (w 0x5841fe80ef022e 0x1c8425887c311b6 0x1c7c28a82850e2a 0x2ac38c8307036e) (w 0x2ac38c839b0e4a 0x2ac175871881df 0x2ae18380ef0956 0x1bd40868b150e25)))) (q (q (q (w 0x1fda055c0ab0e36 0xb742df40ef931e 0x6de100883c821b 0x2ac3888b430d39) (w 0xc1e1f883aa85d7 0x2a721cdcc5b1195 0x257403284b702de 0x1bd438f851905d6)) (q (w 0x20f41a4842301be 0x4a452082bf0736 0x1f141728a630aee 0x2ac38887210e2a) (w 0x18c38c84770e4e 0xe6c41e83df0e36 0xafc172812914c6 0x11dc38a87210f8a))) (q (q (w 0x2ac3888a410aee 0x1c6c03187190e4e 0x20ba15fc7250eda 0x30c39442eb8b5a) (w 0x2572061c6f5057e 0x108c06f812d00ca 0xc1c52743ab8692 0x5dc33e82670102)) (q (w 0x30fc1ef8abf096e 0xafc39486f50e36 0x30c389817d076a 0xe4232ac71b08ea) (w 0x11d432a869d01d2 0xe4638d80ab0e22 0x310c2e280bd0da9 0x2f60748125111a))))))) (q (q (q (q (q (q (w 0x301a32acaaf0e25 0xe4438a8721017a 0x1c4438d869d13e6 0xbba05ec7270156) (w 0x1c8405e84ad02ea 0x2ac388871b0d3a 0x5d432a40bd8e4e 0x2f425884b908de)) (q (w 0xafc39486f50d7e 0x2afa05ec71b0d3a 0x120c5578307028e 0x5d40b987130cfa) (w 0x1a7437a871b0d7e 0x51e15f8729187e 0x24045ae895f0da9 0x4940908c43111a))) (q (q (w 0x3a405e845b028e 0x1c4438a87210d3a 0x2f638d87270156 0x17141ff88df16b9) (w 0x308c47f41478f26 0x2ac388834d104e 0x1c742c08a8c85df 0x71c20282950ada)) (q (w 0x1c84376853305de 0x19ac2fb8391057e 0xa5605587110e4e 0x106c38e833f13f5) (w 0xe0c3168147052a 0x1c8438a845b0c5e 0x1c9c254839108b2 0x1c6c05587110e4a)))) (q (q (q (w 0xdcc28b8340852b 0x41a7888d06de 0x12a45578713052a 0x2ac38886bf08de) (w 0x188415f87290dea 0x1c8438a845b0bfa 0x1c94393871b08b2 0x23422842958722)) (q (w 0x99c04080b30162 0xfa433e82ef82fa 0x12dc37a871b07ba 0xafc3948c3f052a) (w 0xbea14ac71b017a 0xc1c17743918b5a 0x5dc33e82ef987e 0x1afc14a83910e26))) (q (q (w 0xafc39486f50e36 0xbbc37a4295817a 0x21c433e82bf0e52 0xa5614a80bd0e36) (w 0x1c4a05ec0c30179 0x1c6205ec0bd052a 0xbaa061c0bd043a 0x2f4311429585fa)) (q (w 0x5d401984b485df 0x30c34e82ef0e26 0x30e05e87190e36 0xc1e21f846d157d) (w 0x224467889504ad 0x1afc1838abf011a 0x10fc23782bf0e52 0x5fc15d89510a52))))) (q (q (q (q (w 0x158212bc0c310da 0x95c2a58563015a 0x99c3f389510a52 0x1c841f183e90cfa) (w 0xafc39486f50e2a 0x10841dc83dd08de 0xcc34e87270186 0x1c6c38980bd0e32)) (q (w 0x2f438c821d05de 0x99428c89428067 0xcc21d86ce815b 0xca05ec0330312) (w 0x87c53540c38312 0xfe414587c90c9e 0xec3e2846f0992 0xb7c01980d908d2))) (q (q (w 0x2f439480ab0e22 0x2f638980c30e4e 0x2f4061c43b0065 0x12343b48718817b) (w 0xcc055871108de 0x123412487e4843b 0x1c7c3928b910066 0x120210fc5390e3a)) (q (w 0x1c7c01984a71722 0x1c9405587190e22 0x2f434e821f0493 0x92434e421f8b26) (w 0x87c2a18593017a 0x2aea10fc0330b56 0x1c9c3ff82498e12 0x2ac388871901d2)))) (q (q (q (w 0x87c39482df00c6 0x2ac38987110e3e 0x1b2a031c0bd0d3a 0x1c4c38882df0fa2) (w 0x146405e869d0156 0x1ca205ec6f500c6 0xcc03180bd109e 0x1c945c88c1a80c7)) (q (w 0x2f638f80ab0e22 0xcc031848300ad 0xfb42488a2e80af 0x87e01980630b62) (w 0x18c2d88c270179 0x2d8458042578066 0x16e41fe83950be6 0xac4211841f157e))) (q (q (w 0x11bc243821d1552 0x494621888d04ae 0x87c01987150e42 0x26c38c80e900ae) (w 0x2ac388872900c6 0x158c29a82f0843b 0x20742a2828b157e 0x8740b780bd1306)) (q (w 0x87c01985b10d7e 0x18c04d871900ae 0x30dc03140578e52 0x26e019848f0066) (w 0x11841ca83fd036d 0x107c21187f711b6 0x63c266846f0fa6 0x26c38c80e90e4e)))))) (q (q (q (q (q (w 0x18c2d887150e42 0x15c05587110066 0x11543e980328137 0xcc04d83f30516) (w 0x2ae0728b3e8137 0x15dc2c782bb1199 0x16c435f818f0e4e 0x115c02b803300c6)) (q (w 0x15543e940578136 0x20842d880c30982 0xcc2538063061e 0x28e2019c0570d3a) (w 0x1244588405787aa 0x26e1ce886880c7 0x2dc205ec6d305a1 0x3844e240c387aa))) (q (q (w 0x9c417182b2836f 0xb743dd421d8afe 0x17bc2ea80cd11f6 0x87e01381b90be2) (w 0x4c212bcbc10661 0x35c57a4271886e 0x1194453428b85a2 0x5144ec82d0857f)) (q (w 0xf0c4bb414582fe 0x49a177c7c50b36 0xbe416842f182ea 0xc1e0ba812485f3) (w 0x25e210bc2170ee1 0x40c2c3433188ce 0x94e12988628723 0x8da1dcc48908a9)))) (q (q (q (w 0x8bc29e81c10dc2 0x754475442185ca 0x1156160891e88a3 0x183a233c19b1451) (w 0xa4c14882a5045a 0xa4c1168b62854b 0x2dea260c26b0fae 0x5922a1c383150a)) (q (w 0xa0a1ebc16907ae 0xb2414b8587841e 0x1f145a688328bef 0x188e50689468c43) (w 0x277227fc45b09fd 0x126c5c346558196 0x1a760c1821a8cfb 0x48406580c91325))) (q (q (w 0x1d42358c6470706 0xbd453d46bf9682 0x219c1a484168d97 0x151c1ad85068d9f) (w 0x1bd62388bd48de3 0x1c260098c6912f1 0x24c0a9815502a1 0x14bc2c8409388da)) (q (w 0x3b41a7842282a3 0x14be58180cc82ab 0xaca2c8c227185d 0xf0c2ce883d089a) (w 0x12dc22089468e23 0x1c564c88c2c8e27 0x1f5a38cc49914e5 0x240a38dc58511d6))))) (q (q (q (q (w 0xc3c0b7812700e2 0x1c7e1628a228e3b 0x17f45e6472182ea 0xb24586858c8e4b) (w 0x10ac57f80a28e4f 0x43c32b442b891a 0xb6408647298212 0x19ec43e8b6e821b)) (q (w 0x15545f78ada8e5f 0x1da61878c1511a2 0x293a3b5c0ff1055 0x94a3b6c19704d2) (w 0x1c3c0c086bb0b5a 0x49444681468f3f 0x9c20a3c0e91886 0x128c5d8427181b2))) (q (q (w 0x1bc06581228947 0x1344248825c8f77 0x121c2654491899e 0x12441f6825d15b6) (w 0x42432841db83b6 0x4a447785de8923 0x1bec37f889d059e 0x163c10885930e0e)) (q (w 0x133e3cf85770b16 0x1f263e285850c35 0xafc32782d30129 0x193a04ac3890302) (w 0x26456d865101ba 0x25cc05980a907ee 0x1bdc24e808b04c2 0x21f447580b502fe)))) (q (q (q (w 0x484032806f07de 0x227423786bb024e 0x1c1c37d89910b26 0x19440fc840684c3) (w 0x1aec351817f093a 0xd741e483d50e5e 0xd7624f8ac7068e 0x20e058802d0105)) (q (w 0x225c05480550dc9 0x20a054c0570116 0x592041c0570dca 0xfdc61e87e10286) (w 0x20c02a805f0162 0x1cbc13481970152 0xd1c08b86bb00ae 0x1fdc11a899e80bf))) (q (q (w 0x2eba041c4731052 0x1a8c56d865108da 0x1bdc08881690286 0x1c1c37d82d70b0a) (w 0x2eba203c18b0f3e 0x1bdc351865118d2 0x8c415d82cb10a2 0x101c3ff883d03e6)) (q (w 0x1cbc0c5830f06be 0x11bc1c186110576 0x1c1c27580830f92 0x171c41982110df6) (w 0xd1c3cf84bd0896 0x20c267835b00be 0x84402f84bd09d6 0x1c343cf85c71066))))))))) (q (q (q (q (q (q (q (q (w 0x20f41de87608107 0x227453182cf0846 0x164c38386fb0dfe 0x1804332846a8597) (w 0x1942203c3df0952 0x512267cbaf112a 0xa2c17c80850922 0x1940cb86bb099e)) (q (w 0xb2c1af840706e6 0x2c24386857708b2 0x13ac397808308ae 0x1c1c37d879f00be) (w 0xfdc059405f868e 0xb2e5288ada8107 0x23b2203c3a118a1 0x1f1416b887f01fa))) (q (q (w 0xb144218833080e 0x1c3c21f85770066 0x16c42d58adb0df2 0x1bec26484cb07e6) (w 0x1c3412e87e90e0e 0x300a203c7010312 0x1246300883d0be6 0x36410283ad0d39)) (q (w 0xff43e1859d0076 0xe5438386fb0922 0xdcc032877a8997 0xb7c2658201077a) (w 0x155437c82db05c2 0x1c343fb80fd0f8a 0x155437c887f0312 0x12243878adb0f8a)))) (q (q (q (w 0x1fa4203846f092a 0x1c040c4870d04ba 0x10dc0c489e2880f 0xb1401944cb8e2e) (w 0x23c2308c6f90aab 0x11d4109469d8942 0x1c5e37d83ee8dcb 0x19ec046817f17bd)) (q (w 0x2a1425b83dd014e 0xe5438386fb0e2e 0x2262053c06501c6 0x126456d4717858a) (w 0x287c49d8ada8e5f 0xe3c24b83ca8ef7 0x1f4e24f8ada8797 0xc6c11482f31701))) (q (q (w 0x116425a47e9862e 0x20862b987269003 0x163a413c6d907dd 0x264328482b97fe) (w 0x85411088970112 0x4fc0a082d105aa 0x23435d814b02a6 0x53c0b381648113)) (q (w 0x2bc02882550282 0x354328809917be 0x1aec4d1808901ba 0x36c1984051811a) (w 0x125426340898876 0xbd42448b86829f 0x30920b2c19b01be 0x2b820b3c34d0a2a))))) (q (q (q (q (w 0x103c18d8843040e 0x2e45ec42158586 0x16c412942d59292 0x10a2129c18f0da6) (w 0x15dc2cd87c50786 0x121c23183b08853 0xa5c4368c568763 0x60c48844639066)) (q (w 0xac454f8422890f 0x1b4e2c287fe8563 0x18ba24bc4970b41 0x32c08c85bb141a) (w 0x1e5c48487888b43 0x1e5c3ee870c905f 0xb943eec73f0eaa 0xa14360486985c2))) (q (q (w 0x37443c870890ff 0x22ec36384690512 0x1ac3684879886a 0xb941718acf0986) (w 0x202428b87d71112 0x1d3c39587550e96 0xd1c46e80df09d6 0x21e43ab87531866)) (q (w 0x1d4a368c8dd10fe 0x1b4401948799826 0x23dc48646d1891e 0xc820fcc1f90d22) (w 0x14c2190c2650b5a 0xb142c788430742 0x229e4aa85de90ff 0x2142467c10d14d9)))) (q (q (q (w 0x1e2a471c231046a 0x1bfa14ac6ff052a 0x1d1c0c382fd05d6 0x60405e832485d7) (w 0x1d1c13285ad05fa 0x126c4bf48ed8a9a 0x159445a83cd879a 0xfdc1e6449b8b4e)) (q (w 0x23be1328c04879b 0xe7c09288eb0ccd 0xac4dd836506d6 0x145c26982090d2e) (w 0x14a439885930eb2 0x274c34383cd0ac6 0x1dfc2d3846f096e 0x126c28c878111de))) (q (q (w 0x23b4129877d05fa 0x1a9c3a385ad04ca 0x2f2175c6ff05d6 0xbac37f8321139a) (w 0x163205ec7870e8e 0x24bc35a42eb8ada 0x12ac0ea871a8643 0xa1400684791322)) (q (w 0x217c3fd881686cb 0xf3623b80e91542 0x3242dd449b8196 0x16ac488877a8e37) (w 0x1dee1848183092a 0x13523fdc30912c9 0x1c2c3fd87050d0a 0x1a161848299037e)))))) (q (q (q (q (q (w 0x48442d80a70ca1 0x31c01980dd024e 0x232a053c70d02ea 0xa640df870513be) (w 0x128437f846f0612 0x8845bc47fb8e16 0x2441a181570766 0x29c3fd81d70ca2)) (q (w 0x1a8c23684b707ba 0x11bc2508b7f0dfe 0x1a6c0ba83090532 0x1e7c37c877b0e02) (w 0x296453e40a78b26 0x1bec3838b770416 0x15dc2c782970742 0x1a3a0abc7f70a76))) (q (q (w 0x75e07482df0492 0x13e2110c6e90e05 0x55c1638a7113be 0x308420e856f07fa) (w 0xb6c1108597069a 0x75c275870705c2 0x31120abc70d0aee 0x14f44ef84630896)) (q (w 0x1ffc1a6847708fa 0x1c1c27581570f8a 0x1c320abc70d0df6 0x1c1c23181d78aaa) (w 0x11dc23e870d0df6 0x9263bd86f68443 0x1f7a163c5b10ed1 0x123c07f84cb1392)))) (q (q (q (w 0x5bc4574343886a 0x26620efc12103be 0xce41b8836d00e2 0x112c0ef80c70822) (w 0x22fc38783470e1a 0x1c1c21f881d090a 0x1a6c52984a70df6 0x10d445d825d0686)) (q (w 0x44c51686f68767 0xcc437c870f0066 0x31c2d885ab0822 0x10d435d81df098e) (w 0x123c089c3f301be 0x22ec12e83b315b6 0x37c1a1869b086a 0xcc61f684c283bf))) (q (q (w 0xcc412e811315b5 0x44e1a1869b091e 0xe3c051c4850145 0x237421a81df0226) (w 0x16ac50b4113891e 0x124c0c188a283bf 0x294c203433188d2 0xcc408986ff094e)) (q (w 0x294c2c086ce8687 0x75c0ab82970e06 0x1bec38383430d36 0x11bc4a68461072a) (w 0xcc456d83f3140e 0x44c37f870d0aee 0x75e1dc82c70df2 0x31c30882150cf1))))) (q (q (q (q (w 0x9403484110066 0xdb41b985e10672 0x207438289df069a 0xfcc1fc8adb0cf6) (w 0x97437d870707ba 0x5bc16386f90662 0x75c38785ab03b6 0x53c08986ff0e1a)) (q (w 0x1c3c2d5833104ba 0x664165414f83ae 0x75e032887d0762 0x75c09280e90491) (w 0x103c36741d783be 0xa5c16d82210742 0x1c3c2bb81571066 0x904189822903ae))) (q (q (w 0x10ec34d86fb0e0e 0x44c37f870d029e 0x1b3a0ebc2d70df2 0x14b438141db8aee) (w 0x8841d081db0493 0x55c419829705b6 0x146c38785771632 0x75c18d81710cf6)) (q (w 0x10ec34d86fb0e0e 0x44c37f870d029e 0x1f120ebc4690df2 0x19ec28d870f0442) (w 0x1a6c0eb831702e2 0x1bfc386814f0876 0x294c23486f90226 0x75e38686f90aaa)))) (q (q (q (w 0xaec35d85b11199 0xb9a110c1d7031e 0xff430e841f01d2 0x1fdc12ec83d0f6e) (w 0x1bec386879f061e 0xb1e1a683490e0e 0xb1c165c86d14f9 0xa5c2bb858f0742)) (q (w 0x10ec34d879f0442 0x1c1c37d84a70e1a 0x1bfc0a7834903ae 0x1c1c16542c78226) (w 0x163c1d084a70df6 0x9fa189c79f0aee 0x11ac019866b0c7e 0xc4c3cf84a70df6))) (q (q (w 0x15dc2c783a1055a 0x1a6c3cf8221052e 0xd240eb870d0876 0x53c08986ff069a) (w 0xb1c1658460855b 0x163c1d08349055a 0x1e7c11082970aee 0x129c08986ff0e1a)) (q (w 0xab60eb87070df6 0x129c37d870718a1 0x184c32142c78f3e 0x108c074845d05ce) (w 0xa5c1d082c708c2 0xc3c253843b0d36 0x8842c782ad18aa 0x53c0eb879f0aee))))))) (q (q (q (q (q (q (w 0x53e08986ff0e1a 0x5941da8be10ac5 0x14e437b8a7d04be 0x1fdc61684230546) (w 0x31542d882c7029e 0xe8429486bb055a 0x88414b85770b1e 0x44c37f870d0f3e)) (q (w 0x75c38386fb094e 0x1f1443682c6829f 0xa5c2c783a1029e 0x75c3cf85770442) (w 0x44e08986ff0e1a 0x97415c82c10b1d 0xc3c1a6883d08b2 0xb3c53186fb0e0e))) (q (q (w 0x11dc2bb81290f8a 0x44c380870d0402 0x55c22c883c829f 0x8040a786f910ae) (w 0xb3c53186fb0e0e 0x44c38084770252 0x9fa0a7c70d0aee 0x1d820abc61b0b42)) (q (w 0xcc0ab83df14a6 0x108c2b983fd01ce 0x4a40a7885f1096 0x1c1c2bb84770ece) (w 0x44c380870d0df6 0x1be40ba86e4829f 0x44c380814f0f3e 0x29c342870282af)))) (q (q (q (w 0x45c06f80e90dee 0x49402285c4814f 0xe0c05384231886 0x1d9c25a8a0d08b2) (w 0x1c3c38686fb0e0e 0x53c3cf86f902ea 0x5960ab81130e02 0x18643d984e10c3d)) (q (w 0x32411485bb0b8a 0x2a54162821510b6 0x1c3437d87070066 0x310c090816502ae) (w 0x1be40ba812500d6 0x44c380814f0f3e 0x3244e28ace83af 0x7d41358889042a))) (q (q (w 0xd340de41f58dda 0x2a140a38382837b 0x1b540de89f508b6 0x75c0fa890104e6) (w 0x484621812500d6 0x5d438686fb0e0e 0x55c0a7879f0df2 0x44c380816508e2)) (q (w 0x29e0a7870f014e 0x17fc31687930de9 0xb64546802707c2 0xf9c04b86e716be) (w 0x5dc18b885b0452 0x22c437b4147858a 0x1c1c0bb8215028e 0x1a6c08987010df6))))) (q (q (q (q (w 0x164c3cf86f9014e 0x1420a3c70d0066 0x225a028c46d07ee 0x128c2de830b04aa) (w 0x2741f8819113aa 0x19ec0288adb16fe 0x1a6c0be86bb028e 0x12420a3cc3f014e)) (q (w 0x53e41e85150736 0x11640a78a530755 0x1bec38383e91136 0x29c34d817d01b2) (w 0x4a43e282cf14c6 0x104c44e870f0aee 0x55e38681130e02 0xafc32780df0289))) (q (q (w 0xed41a48adb0846 0x1a6c0be80d90d76 0xaa42ce4165814e 0x113c3e188410b1e) (w 0x5940a783fd08b2 0xcc37d870700a2 0x298c053869b02fa 0xb5c2bb8129059e)) (q (w 0x1c3408987010f8a 0x104c44e870f0df2 0x55c33d81130e02 0x1f14383814e814f) (w 0xb1441984590252 0x298c16780330aee 0x1bec38681130e02 0x1c9c52981da829f)))) (q (q (q (w 0x53c42e84450ae6 0x4a4053894d1086 0x1c3c44e8577059e 0x104c37d8707028e) (w 0xcc08987010e1a 0x29c3ec86fe814f 0x91c4758b3a828f 0x17fc0ba861903aa)) (q (w 0x1c1c11485bf0c0e 0x2a54162831b0df6 0x1be43808175042a 0x1fd437b414f8f3e) (w 0x2a540a786f905b2 0x1e7c37c81470d36 0x1bfc08987010e1e 0x25644534147814e))) (q (q (w 0xc6c22d84590416 0x20cc42181751632 0x26d20a7c577058a 0x54c02d80570116) (w 0x10cc58980c702da 0x44423782610302 0x161411a86f70fee 0x115c37d870705ae)) (q (w 0x894168845908b6 0x17c563405b8d76 0x11bc1b285170dee 0x181402d87c505de) (w 0x15dc4aa845b0706 0x92438384590df6 0x29c37f82970b1e 0x1c1c37d814f0df2)))))) (q (q (q (q (q (w 0x51c08987010aee 0x14c28b805e82af 0x14f437b8277158e 0x11bc1b282610892) (w 0x1c1c02d87c50b36 0x15dc4aa86ff0df6 0x25d456d40538592 0x31c15f870500a2)) (q (w 0x60428b84bf0cf6 0x12d429883e904c2 0x197402985c70972 0x1bec38385fd0bbe) (w 0x15dc4aa80a70dfe 0xb2415d81130e02 0x16e239880080a7 0x55c02d8c6100a5))) (q (q (w 0x1c040a3814f0df2 0x14e38386fb0226 0x116c2e3852b0e05 0x55e0898701028e) (w 0x16fc4c7845f1051 0x12f432e866112ee 0x5b20b2c5890a62 0x26416b83b50e5e)) (q (w 0x133c3e287c9021e 0x1c1c22b84590956 0x1bfc08987010df6 0x64615d816f014e) (w 0x19ec134816f0c41 0x6f6089870102e6 0x16140ebc8e30b35 0x11cc56385df0dee)))) (q (q (q (w 0x64425e81bd08de 0x1bfc37d870700a2 0x19ec0b78577014e 0x1c0402f82c902e6) (w 0x6442e341bd8226 0x6f428b805102ca 0x53c37c82c902ae 0x5bc38386fb028e)) (q (w 0x1c0402981730cf6 0x12643e941578226 0xfc402f83da82cb 0x1c0456d8a53013a) (w 0x29c37f81650226 0x17c0a1816a80bf 0xb5c028826902ca 0x12ac3fb87c50a72))) (q (q (w 0x5cc33d81570b1e 0x1bfc35d805302de 0x53c37c8577014e 0x1bec0898701028e) (w 0xa9c0b540538e0e 0xd7437b405f8302 0x50c10e8adb14a6 0x1440b2805f0272)) (q (w 0x29c37f81130e02 0x60435d82a304be 0x51c16089d30cf6 0x6e2028c1130e02) (w 0x264422485ef0b06 0x116c065805108f2 0x262c2c7827f08ae 0x7c4160861f04da))))) (q (q (q (q (w 0x1c1c0a786f900a6 0x29c08987010df6 0x1c0a028c1470aee 0x9fc01382d50b06) (w 0x187c136898b0b1e 0x14405385770582 0xb542c14053828e 0x139202fc27d036a)) (q (w 0x17c2b8827914a6 0x115c38184110672 0x1bfc34d843701b2 0xefc41e405f814e) (w 0x1fdc3e288c9046a 0x137437b88e108de 0x14b402f82830dce 0x15dc37d8707052e))) (q (q (w 0xce422c845b00a6 0x36422b87030822 0x10dc0898701028e 0x29c37f80510d36) (w 0x1be40c98a6a80a7 0x115c02982bb058a 0x36405386ff086e 0xf42029c0510d36)) (q (w 0x11b42328adb01fe 0xb1437c819314d6 0x364029858f0576 0x1bfc028869b086e) (w 0xcc0a38577014e 0x14e23689a080a3 0x14638580510e19 0xc5a02fc207108d)))) (q (q (q (w 0x89c0fd40a78c8a 0x14f43ff41139246 0x214402387d68273 0x51e2b68a208287) (w 0x1ca0abc3bf0c5d 0x92c028407396ca 0x5ae46d878682cb 0x302a0c8c143159d)) (q (w 0x6f61358007016e 0xa340fac3ff11bd 0x886142800d1262 0x1ea411088fb17b5) (w 0x75e17281d6844f 0x14403e80770ee5 0x14ec23e83c0846b 0x112c4c74249877a))) (q (q (w 0x1a842aa858e8497 0x1a8212ac57705ea 0x12ac53e425d8aaa 0x97418b82970742) (w 0x1ffc29d82550882 0xb5c35780050f8a 0xca12ac2f50d42 0x954350800504a2)) (q (w 0x1ada12ac2f505ae 0x14212ac2550612 0x123461341d183a2 0x31609f80c484bb) (w 0x16d212fc2df04a1 0x2fca130c0e101ca 0x14213bc2e51012 0x16440340818102)))))))) (q (q (q (q (q (q (w 0x23e202cc17d07ae 0x146402842798092 0x7be0f78050854f 0x14203cc07900a1) (w 0x6ac36f41d383a6 0x7960f280508357 0x1420e6c1cd00a1 0xbec02840c18182)) (q (w 0x7ae0f580508553 0x14641d38c4114e5 0x1b5c4c18745015a 0x1442a285ad092e) (w 0xd1c0df8aa4815b 0xab607485030a0a 0x1c6215cc59110a1 0xf0c2ce42c7893e))) (q (q (w 0xb560138c288597 0xbbe3eb82e58286 0xbee04c881300a1 0xc4e33b81750d11) (w 0xcc60b881770d51 0x11fa0e7c1cf00a1 0x26c104434386f2 0x14ec43742098a56)) (q (w 0x15dc2cd87c50a7a 0xd9619b8ac686bb 0x130a1bcc5ab1411 0x63c4bd438f902a) (w 0x195c16b846f0b62 0x146444987d10562 0x3a40b381150dbe 0x19a433781fd022e)))) (q (q (q (w 0x10ec2d884d0822b 0x129c34c835513c2 0x7f408a805083fb 0xe8c1d483890ee6) (w 0x76a08ac335071e 0x76e4a68417069a 0x2c640ed847d08c5 0x1b1c6188581052e)) (q (w 0x145c2bb84a7162a 0x192408a86eb00a2 0x196432983950656 0x45619a838f0cd2) (w 0x37c59d851b0039 0xea40d683b70542 0xd5436381150de6 0x144c4e841fd866a))) (q (q (w 0x19bc0288aab0ce2 0x21640d6835503fa 0x194c1c78669070a 0xcd408a86f30b56) (w 0xe8c08a86f30b5e 0x14208ac3350752 0x4541a241fd83d2 0xe263778334822b)) (q (w 0x740288a3506e1 0xce42848963068e 0x19d419a81ad12c2 0xcd45d082a7022a) (w 0x2c1c06f89da871f 0x10ca1cdc0c70816 0xe6c0a5816302ba 0xea419a8197015e))))) (q (q (q (q (w 0x99c1c2823d075a 0x58e436880082bb 0xc6c12386090c02 0x65e0ba89ad1862) (w 0x19240cb815d0cad 0x2bb410783350656 0x18ac40a89450a56 0x258c00e834509a6)) (q (w 0x19d432986710672 0x2e841c78051022a 0x1bac33483350712 0x1464561415d866a) (w 0x65e02881ab06aa 0xcd20aec33502ba 0x16c4c041ab832e 0x16e2bb847712aa))) (q (q (w 0x27dc32d8b430cdd 0xd3436f8aab0a32 0x62c059806506e2 0x1441328335035a) (w 0x258c00e83ad102a 0x45433a81ab0672 0x104c1a2838510b2 0xa84361434582ba)) (q (w 0xd560d680df01d2 0x19c4269862b0445 0x49403281e90a32 0x14ac02d83550dea) (w 0xb5c120820b0452 0x30c41bb8a5910ea 0x19641a286c702ea 0x258419c832b0c92)))) (q (q (q (w 0x6ac3298335035a 0x1440ae81150cea 0x2e74289867080b7 0x1b0a0d6c50f0ca6) (w 0x2e640288b43178a 0x16c28781ad0ee6 0x19d419a815d0356 0x45c0cb405b822a)) (q (w 0x57624782c6822b 0x206a0cbc3310625 0x16ac03141ab8a46 0x37606e870880c7) (w 0x13120d6c3f70ed9 0x14744bb41e98a3a 0x51617c81448417 0x13a089c22b0225))) (q (q (w 0x10fc5f2404f8256 0x8ae288839e8257 0xa2a120c5771631 0xd4c124428b8316) (w 0xb1e28a833c8493 0x1fb2189c5170d79 0xdf411c433189a6 0x96612c80508473)) (q (w 0x14212dc25b00a1 0x98c02841bb8376 0x996132805084c7 0x142133c26700a1) (w 0x1fc028424f849e 0x1f603e805080ff 0x14203bc07700a1 0x79c02841c98392)))))) (q (q (q (w 0x1460f6805083cf 0x241a0f6c51f0e21 0x128421943358a3e 0xcf613280508673) (w 0xb9a1a2c53d1021 0x15d430a8401138a 0xb1413a81790bf6 0x116441984b50582)) (q (w 0x17a44c7862d0f8a 0x1ff213ac577068a 0x13ac5758669078a 0x211c16a86e686a7) (w 0x195c2d682a886ab 0x18aa154c659058a 0x15e421b85df15e6 0x237c2ba891d0cd2))) (w 0x134c4d886490656 0x1bbc6590a2a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,548888),(5,32040223829836485148057604),(6,1491011),(7,1805979735667294212),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(22,7674638256168252850309),(23,17047003262),(25,52),(26,11953958589105315053572),(28,311992928795593608199726792726),(29,15101100185),(30,122060220784775),(39,65591236260552650184065161),(40,127555161342088),(41,923341288442593425),(43,15436669071),(44,7010514933820064710800),(45,108311694327940),(46,91813382119477),(47,270246217769164845),(49,1148541614803247264),(51,144294180267732053650733324577071138226180),(57,653661660662087072932142563332),(58,1012666085185398941849200246788),(59,9731907719),(60,10268778631),(61,5839020054),(62,9731907717),(63,10268778629),(64,10268844169),(65,7563957791725995524232),(68,123708816695429),(73,923342939589288084),(74,986394431199510660),(75,562985691240636452),(77,68727664648261),(79,837764099563708551),(80,8301967182757513920662),(81,8486515704233572622542),(83,35738289020960),(84,8486398587000874860689),(85,30238247649287),(86,9408879932265526206560),(94,140202094542912),(95,972865490711109768),(96,140754602696857),(97,14362927247),(98,14429618323),(103,7674638256168252833927),(104,1008890439170834528),(107,8117436684477937098892),(110,119861264629893),(119,1002769819828112259811612655682),(133,118209782268051),(134,14352044306644888641580),(137,572014334193311791),(138,1335449),(148,563017030140936269),(149,62267206864525123987939419),(156,572025879065509935),(158,3763527634444456501268),(161,34088551882759),(162,7121294481851969314957),(163,563017579560869933),(164,1349339381350536310497796526711815125044707332),(167,314474552821496176064613228569),(168,563000536124063789),(170,51682885427207),(171,65799361959462409428094531511872159810),(173,14499438108649850052614),(174,122609976574048),(175,571992890830938160),(176,468430991934496847),(177,563003285842657312),(178,12953460911),(179,4686017986907825692697),(181,963836297867935766),(194,972861642219094161),(200,2150187976495581556580910224474151),(203,1008889889078911009),(206,122060220342422),(208,218259904036963),(209,213861857525859),(210,5839020087),(211,1148541614803321039),(212,544992186539229222),(213,12885925995),(214,112712895045768),(219,144296838723706290810476723457673614516228),(220,1315106069726666756),(221,11611185285),(222,262474118335225248024327528467),(226,1324087980348203014),(227,1324114368627269638),(228,12282355879),(229,454899300049502253),(230,15503581351),(231,12282290311),(232,15503646887),(233,15503515783),(234,247727118711201797),(235,572024226576769071),(236,38387305941928595390128153),(237,1416267479403036674226656781192016094703239212),(238,126457663250599),(239,140202833731774),(240,441403896880578610),(241,1153061707440439407),(242,96768164659336),(243,127555161342116),(244,4021840609816753848364),(245,127554490237064),(246,166076240164900497029823776396364323602476),(247,127555161325704),(250,56630687481875),(251,1806001728584532012),(252,58337054090509376017072144),(253,554003234286264358),(254,1044931881714614408),(255,59928820097061),(256,69827377619015),(257,102266259734690),(260,4612235524109293625421),(261,32946918338680239438708780),(265,53332622827552),(266,562985691106353184),(267,1777731),(268,140203303641295),(269,8117432178129396465804),(270,571990141984759834),(271,2150183032291469042063326497144853),(272,17614360247760525642791494429786300420),(273,311992023466418580665611681858),(275,1182081070102337313217333073242178172049596420),(277,110621361619237330831917126),(279,30239925592079),(282,80274080735352),(284,314474552821518707808121888812),(285,88859885128365020432351286),(286,126457663250566),(288,572025876515356719),(290,122105418783589787157012497),(292,572025879065714767),(293,8214690364031748049416943219294274),(294,1044962121572868231),(295,1450159),(296,38388006918186353922916405),(297,123709421002838),(298,860288144343277592),(299,28412966742138079974432772),(300,11879686289),(301,1450157),(302,140203236532439),(303,38388006918186353922859061),(304,14351864157159685283844),(305,12953460881),(306,1581233),(307,1450129),(312,118208238657686),(314,20338588223933393943672070712125925496291838512192043251531780),(315,122106193817080500637327413),(316,25994524856640257776566276),(324,999917878961782916),(325,66498041373286456242569352),(330,963876433867817046),(331,69827377856572),(338,307041168638452087100130238486),(339,1908967),(340,631398387176599618456985772085),(341,4686036001857030864941),(342,8781695141198728454169),(343,314474552821518694062750154812),(344,70126220505419381507285014),(346,2535541388632694783153534759567392),(347,3837386691972967055367),(348,17614340000019892293845105676510470193),(351,120409141018772),(355,314474553374961569013124489260),(357,4095636603756207259692),(359,572025878663061551),(360,106115557081250),(362,166646381895917574),(370,18740379584585983085174805),(373,68726724984883),(374,1040450275608289415),(375,2287643992259031138325),(376,436884899660726280),(377,292763115857379348),(380,106115691421858),(381,7305734894393895223431),(383,105015642783906),(387,436884899660742664),(389,140200551743650),(390,468427692728123400),(392,4538191810746502094868),(393,563016480653418504),(400,684626316519809057),(405,80273342496835),(406,144296838723723621971026709771024144056324),(408,4464575992126815543303),(410,20937592538597162213959809439333818386),(411,896305396087570564),(412,140202162569366),(414,127556302192776),(416,1459221259950268420),(417,12913153249393488019533),(418,4686022491058282971183),(425,631404734037152595260153323621),(426,2213857015963320508422),(427,140754602696892),(428,98531291680774055686422596),(430,21104029996760417651673342573910958142),(432,77378373754329416970027168),(433,17114521793),(434,67103315912811416353030276),(435,999919526551486606),(443,7684079870735901803125352533418094850764293630955509738938390),(444,9408852908468806017232),(447,17593863929873),(449,15053020595190753755202),(451,923326993851793540),(453,3837377684776531107872),(454,932334193106534532),(456,1040450275608043655),(457,119860593524899),(466,1153045214564941969),(471,17181450402),(476,1843419),(478,69827377635407),(479,4686022491057880162372),(485,1148544363515281623),(486,4685909891718528049156),(487,7637821338010592051336),(488,118761685901462),(492,1148531717184946326),(499,563003284902903825),(503,1787965337627672585),(506,2398355985746165424149),(509,2535563673064706714421764238442528),(513,1751949738842415122),(514,10847144912743133528070),(516,77077212210542447646490694),(518,77077212210552893074104390),(519,59927746158624),(528,4685941425712012869679),(530,563017579627978772),(531,563017027993190445),(532,2576175536713659888931101622157374),(533,9445881510103208362199),(536,1818843),(540,7047219239441146486809),(546,572025877991931983),(547,32040076413527476763377691),(549,572025879132741702),(552,119988322814696793961603095),(553,628941247698974383220416757902),(554,68725651234869),(560,69827377741871),(563,1153045214564909249),(565,13503588686185123004494),(576,38085000704551694606196761),(577,17114456257),(579,140752589668557),(581,9445746394417134690464),(587,1153061708313092311),(589,38386973832958183657906197),(590,8191322743263783567505),(594,120411020517526),(601,30238717452295),(605,468430992672546863),(608,17614360195764928077464281604348329988),(609,15101255888),(618,544996034964398118),(627,2576175536713659902444099661742140),(638,140200685994045),(639,2576175538225075449395465035399212),(640,139647976980504),(645,1148545463832068262),(646,8523143429417253658646),(653,140202833838225),(658,163422896224259102404061036553),(659,108311090102342),(663,727992162744884645496250081284),(664,1639370194458083372),(665,1648386740299874350),(667,9408884418820978376866),(671,15101255863),(672,1648378493358686254),(673,67798659881706363680014104443079622673),(683,14429986999),(684,25994340362177373765050388),(685,123705327009928),(686,140203706269759),(702,468429890140667909),(704,563017030409134125),(705,37782953708079925550268453),(707,490925348289355796),(714,4685972948162437439538),(718,4095636594410358423596),(720,1182071540700742911100902374766373612128714758),(727,1148541614803255489),(730,1751936540138848260),(731,391858252256043033),(732,1769950938648330244),(733,1787965337157812228),(736,1823994134176776196),(737,3318039),(738,1842008532686258180),(739,69827377856604),(740,31435871731116694447521808),(741,3318025),(742,4685909879624235933721),(744,3252501),(746,3318037),(747,3350805),(749,441397847553171511),(750,14462814842529937571886),(751,262470492037476332793191841836),(752,3837386676580475330592),(753,3219739),(756,3318049),(758,3219749),(759,3252517),(762,3252519),(763,572025875709927444),(764,3350823),(765,1769972931565568044),(766,14352044320389790793794),(767,1783483730447679532),(768,14499618272979467206722),(769,1819512527466643500),(770,1842030525603495980),(773,8191178622027722571921),(775,37480611406061045989883941),(780,38085074311363111413989420),(781,2576175533086661015109635825705014),(783,68726724984891),(784,58337164770965571198763100),(785,2515281263461055165612601259868192),(786,3318085),(788,3252551),(789,468430992672677956),(790,14942340130748496445506),(791,14610298737421724516418),(792,1787978535861379090),(793,1801489334743490578),(794,1837518131762454546),(795,262472305868950137102397882384),(796,3318097),(797,544992186538844167),(798,15101206595),(799,67294743390343628106073905321132367893),(800,3318111),(803,53332153065494),(804,80273342496875),(806,1071984270166900942),(807,120407261872268),(809,80273342496868),(810,2150158270771006118239077379776518),(811,864771401797632064),(812,80273342496892),(813,1143994578694602878),(820,963850593599782998),(823,819735405523927094),(824,1035908187637710950),(825,684627416702812184),(826,1008886589873487968),(828,2150098844208105591415719610859524),(830,1148538314254712982),(833,88859885128367218314625030),(839,572024230267854903),(843,544994935452770340),(846,1153061706769203362),(849,1499283),(850,119860593524856),(856,17614238560737193540154000016945651734),(860,62871226962398830050476096),(863,17614319682941620644715046134954008596),(864,968379483134885942),(866,454892702778163205),(868,1787980734951243780),(869,106115154362503),(870,29139474259987),(871,778601282009826237391265603347612465114491582186443358252),(872,8523409190180356620313),(873,21104030006664844438919634463823945772),(876,56630687506451),(877,2150170653798176453410861072367660),(878,33539064520742),(880,468430989786751023),(881,495453140528414807),(882,53332153065504),(883,32989040254996),(884,60480052568151),(888,1044962121573064870),(894,1148518521837469846),(905,2515281263461018213571061480964128),(906,980486898419940576772554711095),(907,563000535318700052),(909,119988322805674200805720068),(910,106113676812308),(911,4686035980413466746912),(912,38388006895667805359087641),(913,144297005587169337887797071298041693143044),(914,262473514794756239832709087236),(915,563017027187785773),(916,968379483135443008),(918,1013428675696337044),(925,13540410107939457957927),(936,2150185501824687082370019671310342),(941,64985740238497216365363295),(943,139646433435753),(945,100063679160374),(949,972895729965277332),(951,8322490473),(953,80273342496888),(955,1002768005627685544232784904196),(962,69521204589642911155667092),(969,14647106643980540108804),(973,15436030057),(980,468430991934283783),(985,14610384306913283522592),(989,29138736037893),(993,56631157776466),(994,69827377741886),(995,13503588675189469765710),(997,247607957346947703477347958790),(998,391843406298685460),(999,53327991848977),(1002,51682885394454),(1003,34088551882774),(1004,17114521753),(1005,84122774044758),(1006,68176163897398),(1008,106115691282594),(1009,972883632652992648),(1010,495453140528439366),(1011,311992929939422362203222278210),(1012,17614096554156082120668584334258864148),(1013,170161456337575601869779096912309474443270),(1015,126452159684713),(1016,106115690905654),(1017,140200014823574),(1019,69827377872990),(1020,15101255833),(1022,56631627538470),(1023,69827377872958),(1025,572025878461554743),(1026,84122774044796),(1028,572025875844210733),(1029,30240126828564),(1030,311992929976338370547801489474),(1031,468429893160902701),(1036,10067542163),(1038,140203236532443),(1039,495453140528382039),(1040,563017029201076269),(1041,7895931627206777421888),(1042,88520954478656),(1043,14647178713120188342281),(1044,69825498669118),(1045,4612149940872228298812),(1046,130304812507261),(1047,68176164077622),(1048,10939973686),(1049,69827377725500),(1050,571992890495352870),(1051,572025878327337013),(1052,972865490711019653),(1053,9445881505702342918306),(1055,1148518521837502626),(1056,563017029805056045),(1057,563017030878896181),(1058,70126220361300344066990130),(1059,32989040255012),(1060,562985690569318417),(1061,572010484829143110),(1062,140200551833772),(1063,17114652897),(1064,34088551882790),(1065,571992890495377446),(1066,123708011634850),(1067,4685909894469454929945),(1069,562985691106377760),(1070,572024229798355023),(1072,734116428223029268),(1073,140750441808034),(1074,140750441922748),(1075,38387896237737305700835372),(1076,572025328839942191),(1077,1013416029299212421),(1078,68725852823612),(1080,53332488495121),(1081,70126220505421030774784055),(1083,68725651431484),(1084,12885762112),(1085,1148541614534877319),(1087,110016861820443816769265708),(1088,58337681351875366213795860),(1089,70126220757660545743331415),(1090,1040437078246555702),(1091,1013422079700615318),(1092,30240126844950),(1093,1148524020603781280),(1094,47832446869511),(1095,140203706269879),(1096,238708374114467845),(1098,120958896832659),(1099,7674638263316085088398),(1100,563000534983155732),(1101,572010485164728400),(1103,572010485164728352),(1104,140203706269883),(1106,720660062952030231),(1108,7305658333200229924999),(1109,118761685459092),(1110,109410601730128),(1112,17114259609),(1113,477901681171653233395792355415),(1114,1153052362061488304),(1115,4058752127208035762198),(1116,936844940499099784),(1117,1040455223477985487),(1118,9445746394417134674080),(1120,1143983032882659388),(1121,17114603713),(1122,495453140528439334),(1123,896316942033502340),(1124,314470321470415540720478142508),(1125,468430992404308006),(1127,262473513872351470606270898180),(1128,1153045214363582624),(1129,105011884302430),(1130,118760409899029),(1131,468430990793498671),(1132,3837386685926659637270),(1133,56631157776406),(1134,123709958054038),(1135,56630687973398),(1137,61026586763311),(1138,8301827554674377588872),(1139,8117414159882596286597),(1140,1008890439305035872),(1141,14647012062339038109700),(1145,869298093987987519),(1146,4685972947612547407904),(1148,25994340335139282386731012),(1149,47832917008403),(1150,34088551653395),(1153,10805051408),(1154,122609976574072),(1157,1148524020469465248),(1161,876604),(1162,79173158903817),(1163,38085074315869460290191404),(1164,120960775782541),(1165,8389484636),(1166,563003834994483255),(1168,118207634505848),(1169,69827176046639),(1170,1153035865628205165),(1171,1153061705292939440),(1172,109408386940936),(1173,66527634972742),(1174,58830852235300),(1177,68725651284027),(1178,53332421533776),(1179,140200686092464),(1180,468430992672219143),(1181,140754602909886),(1182,1801492083522560018),(1183,468430992672809039),(1184,3837377684772437008389),(1186,486445941273698372),(1187,37480611536681379444654146),(1189,8523702366),(1190,69825297129531),(1191,141295700901952),(1192,68726725271643),(1193,563017029805154349),(1194,572024229395554336),(1195,6752080345311889596503),(1196,572025876515348512),(1197,4021858637960634998792),(1201,468427692124086289),(1202,140203236507838),(1203,69825901322327),(1204,292766964148019217),(1205,118210252169382),(1206,17114579137),(1207,38387158331941711203450884),(1208,69826370822199),(1209,932341890627543180),(1210,127008023109777),(1214,140202833797270),(1216,21103644601263457654040081686669410348),(1217,1148544911525945506),(1218,468429891281559557),(1219,1153027620231151761),(1220,14647012049694654382098),(1221,68723436593188),(1222,1148541615004549240),(1223,122408425186410819356295234),(1224,119688342092277903713206338),(1226,53332622442513),(1227,15089828501747556081668),(1229,67103315556981958162718728),(1230,68726725247067),(1234,6493974569610130817159),(1235,436893149622231072),(1236,468427692862636064),(1237,47830903496711),(1238,3837386693622905561120),(1240,563007134804754509),(1241,563000536124137532),(1244,468430992874135631),(1245,3837386691975785865248),(1246,468430991464718404),(1248,463906499438460975),(1250,144296838723706290810476723457673614475268),(1251,495453140528062471),(1253,69826371084375),(1257,53332622385169),(1264,106113677393944),(1266,140200685994137),(1268,55313042283380487756718167),(1270,1153052362329686097),(1271,2150168177918503742550628370685956),(1273,563003285842878496),(1276,2576128491667288936085707345477676),(1278,131404458352765),(1279,69827377520690),(1280,436884899660742676),(1281,1013431976714764496),(1282,67074706038837),(1287,6979870728),(1293,534838459649448171793478631492),(1294,1153061708313141438),(1296,563000534513369133),(1298,562985691710398496),(1301,571992890495352854),(1302,571992890495377430),(1305,8486502191785355886726),(1309,17114603673),(1310,123153825849411),(1311,6308945987),(1312,4686035998007800373303),(1313,1747423596542001168),(1314,119305065381912),(1316,4685864843627626668057),(1317,30830043577577798159613956),(1318,562985691106394148),(1320,923334691372802184),(1324,436884902009765913),(1325,14429905062),(1327,262470492332655769768214151186),(1328,5192928265382676990855906528378902),(1329,572025879535558743),(1330,311994441502525245713119985710),(1335,79173159493713),(1336,32038674285319895036256262),(1338,262470492037476332790507159556),(1339,468427693399597124),(1340,572013781216305199),(1342,32040076413534073967444034),(1343,69824827506767),(1345,68726724976693),(1346,119687567288493311217205314),(1348,391847256133115929),(1349,140200014823577),(1350,14905446628856175190060),(1351,117661570228361),(1352,140203303690438),(1353,27204004155144888637243396),(1354,4612122903329531928601),(1355,127008492937351),(1356,17614218290707897049534109230584750124),(1361,14647106646730057334788),(1363,32038895686787773938122796),(1364,51682885427219),(1366,1153045214564843680),(1368,144296838723706290810587421937615168020501),(1369,436884902143983641),(1370,15089914069593136472110),(1371,572013783833829438),(1372,468429893093924934),(1376,12282282137),(1378,972865490711117847),(1379,122060220711095),(1382,123708011577506),(1383,32040297616812779986280454),(1385,108308875436111),(1387,14905541226988472623148),(1390,88859885128367218314625047),(1391,563009333223759925),(1393,18112131092258351762118115267283402758),(1394,2028404388097684947838993942331398),(1395,14905446628856040955950),(1396,563000534983155748),(1397,1035946124077375622),(1399,544750443514487765663128535094),(1401,65287455058441276850929701),(1404,88859885128368867582066694),(1405,7084198295981418356761),(1406,118478567708927282362368006),(1409,1324114371378864147),(1412,57180846399558),(1417,67102135280663800927486102),(1419,141302344679488),(1421,10773348928149528936452),(1422,7181353014),(1423,58829375463477),(1424,100615448461432),(1426,79172890468361),(1427,84122774044792),(1428,127558852403366),(1430,123710025072760),(1431,648584323548848153),(1436,4058752127208773836847),(1437,35735805804561),(1438,563009331411722260),(1442,648584321401364505),(1443,562985691240636436),(1445,100615448461436),(1447,38085074315869460290175015),(1449,1013429776953213048),(1453,9445602257236074447001),(1458,53332622712849),(1459,88255274473445787856699396),(1461,824253300950188182),(1462,37480611406062145702838309),(1463,468427692258238472),(1466,1035933475532513344),(1470,2150098845719558045365482201071620),(1473,122060220588185),(1474,35735805788177),(1476,9445746396615688159352),(1478,31435797993665150559920133),(1479,1035951067718557792),(1482,1035927977974374454),(1483,123153423343712),(1485,140203303690406),(1486,127558852305022),(1487,83571004743704),(1489,30225580753349873957486598),(1491,563009333156831302),(1492,122106193731489567527501856),(1494,9445777927860393476271),(1495,990895282853126277),(1497,29139205824517),(1500,32989308690452),(1503,65894058146399393546289284),(1504,423386197420032007),(1507,436884902144081945),(1508,468422194498838549),(1509,3837283092687386517525),(1512,91812912341014),(1513,8265132254600799387796),(1515,69825095983126),(1517,108097937136992260),(1518,2213857015963320467462),(1521,166646381761675270),(1523,56631157776435),(1524,468427692258304017),(1528,391843406298685448),(1530,4685941425714630418487),(1532,3837386693625053306912),(1533,1010196854899879905402200621122),(1534,106115154362521),(1540,11953958589105986699334),(1542,17614380562366242903174474958121779266),(1543,15089733919008555704326),(1545,105561237299264),(1548,11990775497364351410180),(1550,122602459422742),(1552,463922444504342535),(1553,33249297426088228964261943),(1557,3910970979345934680080),(1558,69825297080375),(1561,123709958054086),(1563,1013431976714698945),(1565,67625804152854),(1567,2089179),(1568,1148545463832207567),(1577,314468810054909132747471159362),(1579,32947139726638968994381890),(1582,257522661627167861782427672585),(1583,563003285104599072),(1584,68725986926624),(1587,21442624430087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522652 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdda1c4c0b917b5 0xe2406381b306aa 0xadc3738847036a 0x45c28a84d304d6) (w 0xdde4718b3886ab 0xd4c33782a906aa 0xd4e01984d30a2a 0x11dc33487db04e1)) (q (w 0x196c13281930c42 0x196416282a90cae 0xd4c548867084e3 0x1d6c33442a9866e) (w 0x140c29c8a630b32 0xe3e32c8577066e 0xb04138812b0bbd 0xe1c02d86490656))) (q (q (w 0x26c41a282ab071a 0x15dc42e84d30a2e 0x194c1a9865b0cb2 0x27a457586688257) (w 0xd1409583550cde 0x134c1a9865b0aee 0x194c28b86590ce2 0xaa41c7865a8257)) (q (w 0x4ae329812b054e 0x454095803b0ce9 0x263c235411580b6 0x1dcc08a80328257) (w 0x9c628b8652822b 0x15145ce83370a05 0x74414c42a98cb6 0x18ec337867105ea)))) (q (q (q (w 0xe0c31785c511d6 0x45433986490656 0x269c1b942ab81be 0x9ec0b182ab07be) (w 0x49c092830d0192 0x19cc3b986590a2e 0x196a19bc1b5022a 0x11bc23c835392da)) (q (w 0x58c31783df096e 0xcac064827b07de 0x196408a86730c92 0x163427e865a86ab) (w 0x12dc26f842508f2 0x9941ef89a90972 0xe1e3b986590a2e 0x384337886106c9))) (q (q (w 0x196a1b2c1150ce6 0xfbc4c8838d926e 0x1924195846f06ca 0xd9613281150ce6) (w 0x186c1c7c2a70551 0xaac4a280e10ce2 0x12dc22c858906d6 0xcac15d8365096a)) (q (w 0x45433986590242 0x9bc15543658a2e 0xe1c1b2827f02c6 0x1dcc32c83550242) (w 0xcdc0da81150ce6 0x15c42c484e2866f 0xd4a1aac2810506 0x3244cd83ef1322))))) (q (q (q (q (w 0x12e425b846f06aa 0x318419b86490656 0x1dcc08a86730a2e 0xaac09243538cb2) (w 0xaae06580c907de 0xcac22c83550c5e 0x145c63083370c92 0x19643b981150ce6)) (q (w 0xe321aac35307be 0xaac3b9436b88e6 0xcac31781150ce6 0x15f41b242ab8c92) (w 0xaec1b582ab024e 0xf7c1aa84b515d2 0x145c630833706a6 0x45433987730cb2))) (q (q (w 0x19ba155c65304ca 0xb4219bc80b0aae 0x20c41a9c31f0392 0xa1408882f503ca) (w 0x134c42e827486ab 0x180c2bb8acf0412 0x8b45a780430582 0x19bc3eb88890dce)) (q (w 0xcac032811d06aa 0x74134816f0c92 0x6cc0da81af02e6 0x1dcc1388659066e) (w 0x194c08a86730556 0x9dc3ff42098cae 0x17fc49b88e30cb6 0x23ac2e082bb0582)))) (q (q (q (w 0xcac07280e10dce 0x5cc00e82690c92 0xaac19b81b3036a 0x195c32982090246) (w 0x39608a86730cb2 0xbd441883530531 0x37c072866f04eb 0x9a40b782090246)) (q (w 0x195c1558173003a 0x9d2072c1150ce6 0x1fda104c2850222 0x141441985390956) (w 0x9d632c82a70552 0x3c2c784430c65 0x13040e1857b123a 0x6cc13a867109a6))) (q (q (w 0x104c324832b108e 0x22240df80c90196 0x7413482090cde 0x39408c816f02e6) (w 0x196432b86530556 0x1422007c1150ce6 0x19c415386f1177e 0xb0415f80530982)) (q (w 0x6fc00782bb0592 0x464104866f1112 0x39406380cb0192 0x5bc0b9801d04d2) (w 0x192419586570556 0x3e08a86730cb2 0xad4064845b14e9 0xcc44dd8b8d0ea2)))))) (q (q (q (q (q (w 0x58c1c7867109a6 0x9c418d8bc70452 0x5d4162814f0ca6 0x1964324832b001e) (w 0x3e08a86730ee6 0x14e21a85ab0855 0x1b9c072c53f0cdd 0x20cc22b8411018e)) (q (w 0x10d402d80530cb6 0x1964162800f0cea 0xe3c12f80e480a7 0x1964195805309d6) (w 0x119a029c00f0cea 0x195c2d880e5891e 0x3c33a843500a6 0x90435f81e8801f))) (q (q (w 0x74136851b0cb6 0x9fc141820f0742 0xb1438b8b3d170a 0x19cc32c86490656) (w 0x14e0078669022a 0xbd4107c265064d 0x19ba138c6e70cde 0x19cc16b82f51512)) (q (w 0x9d60078669022a 0xaa615d82650649 0x63c2d8827504e2 0x1fda029c0530cae) (w 0x11bc15d8297124a 0x146c1d289870cb6 0x16c432c83f904d2 0xc944168562831f)))) (q (q (q (w 0x196c23787f70a72 0x16c432c85af099a 0x196c2a089ca84e3 0x56c46182250cca) (w 0xd241a782d10e46 0xfcc1b98393069a 0xc9413883dd07da 0x7404a807104ca)) (q (w 0x194c28b8275031e 0x3c33486490656 0x16c406380c90196 0x45433980530336) (w 0xe840ed40958ee6 0x20cc12082970b02 0x145c24a865b0aee 0xcac266846f0ca6))) (q (q (w 0x25432b82c50c92 0x3c33487730cb2 0x2a0c4ad898a831f 0x212432980670a2e) (w 0xfe400e807102e2 0x32c324832b07ba 0x195c16280530192 0x4543398659012a)) (q (w 0x7600786690ee6 0x76e0b888491751 0xe8456b835d04a1 0x9c61628833052e) (w 0x18fc13885810ca5 0x15dc41982970742 0x740c785ab0cb6 0x25432b82c50306))))) (q (q (q (q (w 0x1964324832b00a6 0x19a408a8673094e 0x83a00ec469001e 0x14e2d6818104ea) (w 0x17ec07387d50e4d 0xf34173861502b6 0x1f1416785770196 0x17dc553409588ee)) (q (w 0xb3c4c580951016 0x14c32d84770f8a 0x19a400e86750cae 0x196408a8673001e) (w 0x1f5204ac32b0c92 0x63e13f867901ce 0x115c0c780c717a5 0x6d418f82bb1066))) (q (q (w 0x16c13286530366 0x6043e282d7059e 0x19a4029865b08ee 0x19641958649001e) (w 0x454339801d0cea 0x542029c657012a 0x17041c18a8d08b6 0x32425986470b8a)) (q (w 0x116c2a1405b8196 0x171430487b3048e 0x32c064815b0b76 0x5d416281630ea2) (w 0x19c204aca950452 0x194c04a8331071e 0x1dcc0a7885b042a 0x1924195805302ea)))) (q (q (q (w 0x19cc00e86750cb2 0x3e0078669022a 0xca00ec9231855 0x1d43364053801e) (w 0xd34111822b07fa 0x66447240958db2 0x292a0a8c08504ce 0x63e025834d0f76)) (q (w 0x7f60e882a703f9 0x42c029427184ce 0x42a13ac0310217 0x1f4059410b80fe) (w 0x1962043c08704b2 0x2bc04c807d0d46 0x20a057c18d0166 0x14ec3f2408384ce))) (q (q (w 0x96c1278202831b 0x33e06b80ce8557 0x3a42db84f11111 0x1fc43540d78ade) (w 0x4d4080805285cf 0xd3446c40bf817e 0x143406f829e8203 0x9c0dc432783a2)) (q (w 0x9b44c5827f0657 0xcde2f685fb0582 0x48a1a9c6d10e99 0x532022c0450092) (w 0x53615d82c5104a 0x3ee07d80f500a5 0x3021aac0f7118d 0x20e405f40c18b5a))))))) (q (q (q (q (q (q (w 0xd761338a50817f 0x342085c1d10215 0x346098813500f2 0x4fc0a0809f0ee5) (w 0x18da04fc16902da 0xaac4f64365872e 0x232402182a306e6 0x1ba42c08af90a72)) (q (w 0x82c1a685770ffa 0x29f42e389530a52 0x259c22583830bf2 0x15dc36b8285069a) (w 0x164c18785b30492 0x10e3cb87910eba 0xb7c3478427058d 0x1e5c2bb80430e66))) (q (q (w 0x308c3ff40438f2a 0x1ccc404834d058e 0xa8e01987950f2e 0xa640df81a90f19) (w 0x1e541a682f501fa 0x145415180430e92 0x74456040438f2a 0xdae021878f0547)) (q (w 0xa7a1c3c1d117f9 0x1e403f805301ee 0x6d419f84e8871b 0x1d743c68b030b82) (w 0x17fc2fa86030086 0x20243c8857703ae 0x145c3cb836b0e66 0x11aa19fc7950f1a)))) (q (q (q (w 0x19b42bb852b13f2 0x594101438f8c0a 0xb5c0a0808f063e 0x22540a681530cea) (w 0xcfc01f814301b2 0x162c14b84570576 0x1e343c886d7071e 0x61c2bb81d71012)) (q (w 0x10c3ae825f0e92 0x10e1b587330f2e 0x145c36281b51281 0x8042b784230f26) (w 0x17fc021844508fa 0x9ac404878d0f22 0x1ccc3ae857703ae 0x10e3ca879706d6))) (q (q (w 0x11f447d81430fd5 0x10c61682e30582 0x15dc3c8875d04d6 0xcc3cb836b0e66) (w 0x270415c8ae48087 0x9ac0a1831511f6 0xa9c028408f85ba 0x22c4399414d83a2)) (q (w 0x1d2401982c5011e 0x1e643cb87910eba 0x9945ad408f8086 0x1e6411286d70b5a) (w 0x202a047c08f0086 0x1772014c02b0052 0xb045dc41538bf6 0xae660e85a882cb))))) (q (q (q (q (w 0xcfe02180c10f31 0xdae3c787fd0f19 0xa7a1c7c29f03a2 0x1fcc3cc439383a2) (w 0xe3a1cbc0df0086 0xe3e06f8397037e 0x6fc0e881010f1d 0x17ec58489328203)) (q (w 0x213433282050c02 0xff41e182b90a66 0x22dc46f88db0a72 0x1fc1aa42b9869a) (w 0xa9c0a683930a16 0xe3c08082b90f1e 0x1e5c3c886d70eba 0x1e6419f8749011e))) (q (q (w 0x7445c7408f8086 0x4041c680508203 0x23e3ca808f0a1e 0x88a080cb970f29) (w 0xdc40b081ff174e 0x6bc0f2806506e6 0xa1c11041ff869a 0xa1e04b80328443)) (q (w 0x1e3c26989b103fe 0x10c3ae82a70f1a 0xcfc3a4808f0e66 0xa1a080c1010f2e) (w 0x4040f381ff835e 0x1ccc19f87490f2e 0xa9c1b54101811e 0x1e5c0ff81ee850f)))) (q (q (q (w 0x1620ffc33f0e92 0x23a442882d7027e 0x1fc040803300a6 0xa1c0df81ff00f2) (w 0x23c3998101037e 0x222406f8058811f 0x1b5c01981410616 0x1660df80430f32)) (q (w 0x16439980fd0df9 0x16602187990dae 0x1fc02788e90261 0x6cc113404f82fa) (w 0xa9c143878d0f1e 0x9ac08b87910a1e 0xcc04b8b47004e 0x40619f87490f2e))) (q (q (w 0x404185804f03d5 0x25c5a381af018e 0x20fc39980330282 0xcfc3a480430f32) (w 0x99c12780590f2e 0x23c12d86d70556 0x13e569880c8087 0x22c02cc0771349)) (q (w 0x1a8c305877304b2 0xb8409c408f82fe 0x1c06486788203 0x1fdc25d86da8273) (w 0x134c464859b0fca 0x6cc27141418aee 0x11dc61041ff8a5a 0x1d24056878e844f)))))) (q (q (q (q (q (w 0xb4c34e40ad8f32 0xbdc43242878dae 0xa1e14383568573 0x79211ec23d0865) (w 0x72414d42d3835e 0xa9c0e68b28867f 0x1c40b8899a86ab 0xd5e1ee83f90d26)) (q (w 0xdae246887b1465 0x26141b981610129 0x14541a68c5d1362 0x1cec115409589a6) (w 0xdaa0d4c1a90fca 0x10d461985a707a6 0x66c1b0422b891a 0x5c00980528337))) (q (q (w 0x5e1f680138036 0x22f4468848b0025 0x39621a80e48037 0x3a00dc4350035) (w 0x1df203cc07900fe 0x17bc32f43618086 0x19f4009436b8372 0x6ac3da438d87b2)) (q (w 0x6de17981b6871f 0x251c0f0c44303c1 0x26e42ef439784d6 0x58c16c88cf07f6) (w 0xb14512821518c2 0x25c013826b1382 0xcda1cdc515168e 0x91c304860117f2)))) (q (q (q (w 0x216c10a81630452 0xe7e0ba82c5152a 0x2a3446787770981 0xb1410a831705b2) (w 0xdac43f43a3812e 0x77c49d801286d7 0x27400941df8b56 0xe9e1188a70874b)) (q (w 0x78e16b81e31845 0xb421d4c1bf03cd 0x1a7c17b82b9067e 0x64c41c42b98b5a) (w 0xeae0c9829485ef 0x4821d6c17f0d15 0xa1400683b188a2 0x5940f48b3c8767))) (q (q (w 0xf061b5898a876f 0xedc06586190af6 0xcdc304824707ce 0x85452c83170452) (w 0x28821dbc2c502ea 0x2b7a1e2c2150956 0xf1412b43cd8a56 0x25c013826b043e)) (q (w 0xb24005421f968e 0x2e373880b02ca 0x5321e2c1d114b5 0x3dc18080790556) (w 0xa7e0e8829f0536 0x1514180c1d10a09 0x1e21ebc2a707a7 0xf86098813701ea))))) (q (q (q (q (w 0x16b424b8c410025 0x96405943e78a8a 0x142059c17f0116 0x93e153824f039a) (w 0x151415388b507cd 0x249a12cc2650b5a 0x43c45443e78576 0x74e1af81d300ee)) (q (w 0x334177810d0b9d 0x6f60de810d804e 0x16ea1afc21f0366 0x2292203c5f51606) (w 0x102e0df888901b2 0xd7e04b835f168d 0xa4a208c93911f1 0xa1a139c273016e))) (q (q (w 0x8442c542878b5a 0xbbc04b42118b1e 0x27040db8a0085df 0x14920dbc17504d6) (w 0xbbc5a3441780e2 0x52c09f800e85df 0x11b4046807700fa 0x14a007c26714a2)) (q (w 0x2740878109005a 0x3c009838d07e2 0xbbc61f826705ae 0xe6c063816f032e) (w 0x1a7c35686b5168e 0xcc006838f0fb2 0xe6e3ec86a0871b 0xe6c1c687d90d51)))) (q (q (q (w 0x9409c8416871b 0x961ef89a91336 0x75437382bd036d 0x81c546413982ea) (w 0x2b9c5e3831b108e 0x270409c80c90b82 0x1cfc259826b03aa 0x6de0ba800d0f5a)) (q (w 0x2a0c26f8963073d 0x18641db8c611316 0x8540068737172a 0x5d442d8a950452) (w 0x32425985c08737 0xe6c5a381d5151a 0x5d40db8a95042a 0x6de1c7800d0b26))) (q (q (w 0x4c16b854b0b51 0x65c08c800f0fae 0x32c61f83a302de 0x1e5c5a380c70192) (w 0xe3c0db878f0e66 0xcc1c68117001a 0x4400a8052836f 0x5cc1bf40118032)) (q (w 0x289408c87d6802b 0x37c2ae87d68033 0xd6e2a7835b0866 0x12e21bfc3ef06e1) (w 0x6dc3a4439b8e26 0x1a04481835c883b 0xd1c02a8be906bb 0xf408780130866)))))))) (q (q (q (q (q (q (q (w 0xed4009403d987e 0x19403887e706ba 0x12e44cd84b708b2 0xd72087cc610826) (w 0x8f4009872900fa 0xc2c1ec435d8d02 0x27401688970e52 0x1a04481826706ba)) (q (w 0xb600883dd07d2 0x2741ed88ad0161 0xd7413383f10a96 0x43c0b781730d02) (w 0x1d5461f803d005a 0x342c9838d036e 0xb61b1841d071e 0xf741fb89151335))) (q (q (w 0x30fc00985350ac2 0x1d5435a835b02ea 0xf63ec85450e7e 0x1f9c2fe8b651485) (w 0x58c6308229004a 0xb140ba8a9514b2 0x164c209872b0d3e 0x2d1a012c38f001a)) (q (w 0x1a840dbc097037a 0x266c16e8416837b 0x5d454a8a590192 0x43a1aec2c5168e) (w 0xf741fb835d15f6 0x164c00985350ac2 0xe3c10288a10556 0xb5c4b2410f8022)))) (q (q (q (w 0x6f461f810e86bb 0xe3c01e802506b6 0x96415384eb001a 0x80c10282ab0fb2) (w 0xb41aa85451142 0x23ac44440258022 0xb640df85ff007b 0x9c00c81e705ba)) (q (w 0xb1404b86e7035e 0x1ccc3cb80ad0d52 0x80c10280250f22 0x1f641aa88a10556) (w 0xb42758545054e 0xcc008800d0b26 0x2a52016c79b004b 0xe3c0de887906ba))) (q (q (w 0x8143ec825909d6 0x228410187630ede 0xb401283550a8a 0xcc0128b970022) (w 0xa1415c86a0804b 0x82c541402d8022 0x134c3d140ad83e2 0xd1c18487ad0812)) (q (w 0x258c1d6410f958e 0x136426f84090d5a 0x15ec541802706d6 0x85430c898b02ca) (w 0xb1418d83170452 0x5bc18482850b26 0xb45f4890283e3 0xa1458e8b8303e2))))) (q (q (q (q (w 0x15c0b683470826 0x43c0888309158e 0x186426983c0805b 0x32c10a840d0812) (w 0xb142f083170ab2 0x1e3c14387490d52 0x5b40b7810f005a 0x10bc1a38057042e)) (q (w 0x164c1848111158e 0x941428b1d1706 0xb601283c50826 0xb202bc54b03b9) (w 0xb428783d30f36 0x8aa012c033004a 0x25f400d825d02b2 0x2b1a00dc0250b56))) (q (q (w 0x175c31340258152 0x2a606d8114805b 0x1b9a00dc4a10035 0x2c206dc80b0c1e) (w 0x1c6c1d940b1874a 0x2c2087c4b303aa 0x99c058c17f14a2 0xfc400941158102)) (q (w 0x5661338a510162 0x148c28f868f1639 0x7c603c812c83bb 0x82e2cc83110b3d) (w 0xa02115c265063d 0x27a12cc27f16da 0x44042808b0616 0x97649c80f2813f)))) (q (q (q (w 0x1a42143c17f02b1 0x4561ee83e9022a 0xbea15cc9950d21 0x1f6435942fb80ee) (w 0x2c940bf80828617 0x20e048837300ca 0xc0c52682ab05a5 0x154c02840918022)) (q (w 0x2442d285a90aa2 0xce411e806100aa 0xd2c35280831242 0x16ec31783b507be) (w 0x1ec43d085131766 0x32425084b30ee2 0x9ac3d58c3f168e 0x116422d81750e7a))) (q (q (w 0x296a02ac7bd0616 0x2b1c250888f00ae 0x1efc02a87bf0942 0x6bc02e81e680ab) (w 0x262202bc26b149a 0xb7416c85ff11d6 0x2d1c5d980c900ae 0x1ef43b887b10e7a)) (q (w 0x8141e282a702ea 0x22841aa82ab0406 0xc2c02a85450942 0x1e1202ac0110f7e) (w 0x291406c80ff02fa 0xa7202bc4130d66 0x1cf40888a9505ae 0x14a02bc0570e42)))))) (q (q (q (q (q (w 0xf4425280dd018a 0x17606c80ff0722 0x18620986b3148a 0x744041c43912d5) (w 0x15c03087210e7a 0x127202ac7bd00aa 0x440bf8499004a 0x5f407f80d0804b)) (q (w 0xfb405186a480af 0x10d427584c307e6 0x372030c0550f2a 0x22ec24782890862) (w 0x1e5421a80610f56 0x14a02ac01100aa 0x121c009406180ee 0xee40c180630b56))) (q (q (w 0x4c40e83ca80c7 0x2461bc81a707e6 0x1b9c0b282c90bbd 0xd2c1a886548147) (w 0x3460b982b8818b 0x4fc44a82f902d1 0x37600881810212 0x1cf20b4c011075d)) (q (w 0x26440c08209021e 0x1ec402a87530956 0x18ba0d3c45b0ee2 0xa2a087c213021e) (w 0x6045d7808500fa 0x5140a542038022 0x60406a813f112a 0x24141b340d58022)))) (q (q (q (w 0x7e40d681590fc2 0x354029809900ee 0x5cc34882031242 0x1dc43d88181021e) (w 0x60410440778022 0x9943ca80770e7a 0x1d4c22b8265034e 0x1ef422c845b00aa)) (q (w 0x23406740778f2a 0x33e008818107ee 0x2c9203bc0770d65 0x1efa087c065035a) (w 0x1543a9807706c6 0x4fe008885480ef 0x1d4c1328acd00ed 0x1e203bc01100aa))) (q (q (w 0x1dc09b813101f2 0x104c52280d90326 0x1543a98077022e 0x21403e83ce80ab) (w 0x60404e816d1242 0x155c39e407784c6 0x248406a8052813b 0x119400941378406)) (q (w 0x2c94093414588da 0x119404c81368297 0x241403b801306ce 0x33c09b40778302) (w 0x1dc41d8409988da 0x4c2328136819f 0x22c4b98059026f 0x1a4404c80770fc2))))) (q (q (q (q (w 0x60413280cf02e6 0x29e416485ff0022 0x1efc37382c10f56 0x1ef4359879506c6) (w 0x26403b40598f62 0x74c04c813680ef 0x1acc0a580cf92ea 0x33c348413780b2)) (q (w 0x1acc3ca813702e6 0xb242ff405980b2 0xf8c4c840cf8582 0x12cc2dd84b50972) (w 0x1efc3b887b100aa 0x25cc352413786c6 0xbe43f082bf0116 0x5cc348809900ee))) (q (q (w 0x31c06580c9026e 0x9943ca86b300b2 0x16604e80110302 0x1de02a88370f79) (w 0x4c490809f12e5 0x5fc058800f00fa 0x11bc1ee8267187e 0x21c425a84b90d22)) (q (w 0x1c5c063817500aa 0x15403b87bf0f7a 0x1acc02c87950ea6 0x1de00887e080b3) (w 0xb4204cc01110c5 0x444c1409d8022 0x2c600882fe813f 0x2daa09bc0111625)))) (q (q (q (w 0x4429b414b8022 0x5b6008860a82b3 0x20ea0d3c0110939 0x4414f41ad8022) (w 0x23e008808e83f3 0x1bf20cdc0110335 0x16c407240118022 0x84e3a980590413)) (q (w 0x10d423480911181 0x84c162805900aa 0x34c03c40558f7a 0x3fc3f1876b00b3) (w 0x84e1ef89bc8123 0x4c609a80590261 0x22aa09ac43700a9 0x15609a805501b2))) (q (q (w 0x1cda09ac45502a5 0x155c399423d8aae 0xa2e59d86948513 0x11ec3e28461154d) (w 0x12ac4c48a84853f 0x34606886908557 0xe0c1f78c0f05e1 0x5d44f98475150a)) (q (w 0xb4623b816a8573 0xb4e02a87870f56 0xbc61c283ed1711 0x15461b846f02d5) (w 0x2cb421886a482d7 0x11a4178816b07e6 0xb4c3ca87ab0b62 0x2cba0b5c7bf0ea6))))))) (q (q (q (q (q (q (w 0x31c3ca8125001e 0x43c2a68123143a 0x30fc49b86a5013a 0x16b435982650302) (w 0x1d4c0b582fd0906 0x11dc15382b0821f 0x249c153815882d7 0x1efc04fc5ad013e)) (q (w 0x1543c3873d02d6 0x1b2c03e805282d7 0x1a4413481d1029a 0x5ac35986a30f9e) (w 0x5a2087c753021e 0x43c3ca814d8b62 0x16c4107410f8ea6 0x60404e831e82d7))) (q (q (w 0x99414c81c904d3 0x3a439e82f501be 0x1e1c3a986b3021e 0x2eb40cd410f80aa) (w 0x7440f3419b8b62 0x1ac45d989968393 0x227c42e845b0706 0x289214cc1750aee)) (q (w 0xb145a380e900b6 0x1543c3817513e6 0x1acc08787710f62 0x1941438b2480b7) (w 0x1efc61f83070563 0xb4e3598795021e 0x1ec43b88c610571 0x43c0ba80550f0e)))) (q (q (q (w 0x8d414342b98d66 0x38c15c80d105e3 0x1cf435182d301ce 0xa643df8c3f00b6) (w 0x1ec43b887bd13e6 0x1acc087879502ea 0x16e02a87870f56 0x1cf4068c1d11105)) (q (w 0x1e1c3de82a71482 0x1cf214cc10f00aa 0x5d402a878717e2 0xa9c180810f0d66) (w 0x1efc61f82b10a8a 0x1e5402d86b30532 0x18e234806280b7 0x16c39e871f0f7e))) (q (q (w 0x28214cc10f0f7a 0x8145d440a1860a 0x10c435280a1026e 0x265c2e08383072a) (w 0x224406480df01ce 0x1ec43b88127024a 0x16c0c182c50d66 0x1ef4087846f0532)) (q (w 0x1543c3847d08f6 0xc2424381de8143 0x2c8409b41df8b56 0x5441fc80b31172) (w 0x1efc0508065164a 0x11bc359829903be 0xbc2050c05b0306 0x23a09bc6a30862))))) (q (q (q (q (w 0x1cf2043c16d010e 0x1543c38a49026e 0x2840b8869108de 0x2ab2047c10f0d66) (w 0xac61fc81830b56 0x1a44158808f0f7d 0x43c35980a102e2 0x1632047c46f00b6)) (q (w 0x2862bb883318ae 0x77c1588b450531 0x4dc0078b2c8533 0x3242e081db0d22) (w 0x26ac09380c70196 0x60c16287b10ee2 0x23c401873d00b6 0x1e1c08786b30f7a))) (q (q (w 0x8d40a8413780aa 0x21a083c1071642 0x1a8c11a40878306 0x41c0438b2d14a2) (w 0x5c434883f904ce 0x1acc401873d026e 0x60c047810f0f7a 0x125414c408780b6)) (q (w 0x43c35980870f7e 0x12240b6408780b6 0x1cf414380b3020e 0x23c08787bd1006) (w 0x21c59283f900ca 0x2ab2047c05b0d66 0x16ac0cc8a51131a 0xfe4133808f0f7e)))) (q (q (q (w 0x16c0438065164a 0x7440a5405b8d66 0xc5c4b48ad6810f 0x2ce0618452811f) (w 0x30e02a82d10f0d 0x93c0f7809d11cd 0x115c06187ab054e 0x3640968b270f7e)) (q (w 0x16c0c3826513ca 0x27943df85770b1e 0x2062061c05b04ca 0x364061807901ea) (w 0x30e3de875300b6 0x4b407ac81900f1 0x37c02d818701b2 0xc7a061c7530186))) (q (q (w 0x99402d818711a6 0x11dc06182bb0ea6 0x1543c387bf0f7a 0x30e3a9805b0182) (w 0x1efc0618a410f79 0x2a2083c0550f0e 0x1a8c0f840a981a6 0x34e06c80fd02fa)) (q (w 0x3f602d81070e7a 0xb1451282450635 0x41e23a84710c5a 0x12da087c081050d) (w 0x317c0878691020e 0x1ec43b88c3f022a 0x1543c380fd00b6 0x15639e87bd0186)))))) (q (q (q (q (q (w 0x16c083cc3f021d 0x1540bb869101fa 0x22c402d40558186 0x132202ac05501fa) (w 0xdc596864f16a6 0x11a40ca843b0112 0x156a01bc0d90076 0x1e5401b8b2701ea)) (q (w 0xde02d80d900aa 0x6243968059017d 0x12540ef403b8876 0x166269874a80ab) (w 0x16e06c817d07c1 0x1a8c02981cf0d95 0x1c414386808113 0x1f403040bf80ca))) (q (q (w 0x30e11884f880c3 0x88a07ac4a91819 0x55a07ec47108ea 0x11642c184df0c62) (w 0x20cc14b857708b6 0x211c142800d04d6 0x4de24d813c822b 0x17cc0f981c70db9)) (q (w 0x38430685b9059a 0xa1400682a504c2 0x2b3c01e414b841a 0xb040eb80cf007b) (w 0x1b14106814b0aee 0x3413580ab0502 0xf42ff4151850a 0x12cc01ec285001a)))) (q (q (q (w 0x5b61fa827e82af 0x1f5c09d88eb0bc9 0x30b417182b308e6 0x9c142800d0afe) (w 0x9ac13f80c9108e 0x15d449a840282fb 0x60e0dc85eb0346 0x6564e9846f1335)) (q (w 0x6661a8806b06e5 0x12ac0ba87270269 0x63c0aa8c671876 0x32c064822d1496) (w 0x4f40748a890526 0x235422a413584d6 0x3cc3dd41a382ca 0x298446d40f38006))) (q (q (w 0xb2401e41c7869a 0x19e20e7c6e70156 0x76e093806b00de 0x6e20efc8f90249) (w 0xf7449440f381e6 0x123c21a84c3085a 0x18bc551837083df 0x306401a41f18e4a)) (q (w 0x88e175827e83e7 0x1ffa08dc11b03e5 0x7ce55387c50596 0x26c0bd83e506dd) (w 0x1172122c5e9046b 0x1154325858307fa 0x265c136898b1506 0x1c459d80670626))))) (q (q (q (q (w 0x986162803702e2 0x11f420d844b0c5d 0xa4e2ff829f08c2 0x23242ef88d70ffd) (w 0x9244b3844b0bee 0xdc0b2834d0a2a 0x115451081408533 0x1d453e81f10ae6)) (q (w 0x18bc1c180cb104e 0x9244b3844b0532 0xdc36c834d0a2a 0x101420c837080eb) (w 0x401480230aea 0x202c135800b0342 0x7c637380cf0bea 0x1c409381730f2d))) (q (q (w 0x7c44a8052853f 0x74c0c5814b028a 0xa7c349878912ea 0x1b9c40580ab0576) (w 0x65200fc30f04d6 0x652055c17307d2 0x1e5c3c48a6f0642 0x372052c071014a)) (q (w 0x80c00980530932 0x74c0c58145001e 0x294349878912ea 0x7e3d6801f018e) (w 0x1c43a480ab0e8d 0x1d540ec87968297 0x94a00fc73f003e 0xd5a072c5b101ca)))) (q (q (q (w 0x3941a984c3091e 0x79a00fc01f0f12 0x6c3c0418b84ce 0x6c3e041958f5e) (w 0x1e2a14fc03703b3 0xa7c3c440bd817a 0x1cc400d8740853f 0x7660ec87888563)) (q (w 0x9d200fc01f053d 0x99419e81e7049a 0x21a126c1d1054e 0x1b340d781fd04b6) (w 0x1ac03780df11f2 0xa14093812100ca 0x49413c8370835f 0x3c327801284eb))) (q (q (w 0x21c0bf80c70116 0x5d434981af0222 0x1e5c3ba80a50eaa 0xa9c0e886f1049a) (w 0x14fc3c4801f0f5a 0x9c200fc789003e 0x54093869500ca 0x7e3da801e814b)) (q (w 0x7e00f876f006d 0x1eb409b80d10e7d 0x2c5c0b4875481a3 0x3443cb873f1492) (w 0x21a0b4c7ad054e 0x2bc042808b1696 0x2b9a0bfc3f904ce 0x2b5c04783190486))))))))) (q (q (q (q (q (q (q (q (w 0x39c04385c1040a 0x2cec44880c901be 0x23e0388b8502e2 0x1d54047817f0d25) (w 0x3443cb8169027e 0x1eb415387750f6a 0xa9c156408f803e 0x5a63d680d18a8a)) (q (w 0x15140b483010e7d 0x23c3d682a70f82 0x1eec4b7401f803e 0x150423986d2811f) (w 0x15dc630895508d6 0x324257818282d3 0x1b9c42388330196 0x5fe404826b0aee))) (q (q (w 0x18c449e837d0f8d 0xc06481ce8307 0x7dc0d085750306 0x5a40bf82c1019e) (w 0x202413583370cca 0xeca0bfc57703ae 0x12cc332866702b6 0x15dc0eb880902d2)) (q (w 0x4640a881148343 0x45601b851701c2 0xdcc4c783bd08d5 0x19b408f804b0896) (w 0x9dc30281cf007a 0x1eec3eb888905c6 0x145c08ac1a1022a 0x53c40481d702fe)))) (q (q (q (w 0x15dc3d3878f0e6e 0x5fa0a8c00d006e 0x80c346417f8f3a 0x2a5c06e80150c92) (w 0x24b422b846f04f6 0x6ac48d89131296 0x45401b85170f06 0x97c404817f0a2e)) (q (w 0x342bb803703ae 0x110421440dd82a2 0x11541718c2d0a56 0x7540ab41159506) (w 0x145c2be81ce82af 0x1104235417f806e 0x135c1de85c70706 0x15d4225837306e2))) (q (q (w 0xf40c188890096 0x5fc06580c90232 0x179c0ab817b00e2 0x17ec0fb85ff0cda) (w 0x1e3428b81150c0a 0x3412f880904d6 0x3743c8857703ae 0x160a01ec01f006e)) (q (w 0x58c064804b94be 0x5944c58a8308aa 0x15dc4aa82c104da 0xb24296829681bb) (w 0x58e1018052822b 0x25d447c8145016a 0x15f433f804103a6 0x3400a8121024e))))) (q (q (q (q (w 0x1cc401b87350ec6 0x199c4c8846a816b 0x5144ba867e82ff 0xfc0248aef17d2) (w 0x5fc1f785bb024a 0x2d406380cb0192 0x3740f98225013a 0x6042bb8c6112aa)) (q (w 0x1d8c58e814f0e56 0x1cc40068735022a 0x42406a403f806e 0x25d40a2820300a6) (w 0xfc0b9867f03a6 0x1cc4399814f0e56 0x340a8803d163a 0x8f43a6403d803e))) (q (q (w 0x9343a5403f8f02 0x1f40fe40498efe 0x96c0e980530376 0x52c04386a30d02) (w 0x1f6142824d0d82 0xcf40f380310111 0x145c03e874704ca 0xfc0e882a70092)) (q (w 0xdc1428b1d029e 0x93404187428063 0xc43b2875903a2 0x94416b896a8063) (w 0x1df40e8824d0e92 0xf4018875d0f1e 0x8241a94031803e 0xfe1298746807b)))) (q (q (q (w 0xc400f825f007a 0x126104872a807b 0xfe406f8b3b0cfd 0x12424784c311ba) (w 0x15944fe819a8093 0x124398407d8b62 0xf6018800d007a 0xc401f813f06a5)) (q (w 0x1141b84049807a 0x137c1f785170ea2 0xa0c2ff81e904de 0xe8412085f704fe) (w 0xb1441985771086 0x21b44334045806e 0x1814325845d06fa 0x94416d877f0b02))) (q (q (w 0x9041d0853f0eb2 0x12416288431066 0x15dc01e8285163a 0xc601884a7003e) (w 0x2a642f4806b0469 0x1704633818f08fa 0x2f5c444808f04ee 0x75c3c880cb0192)) (q (w 0x4f440480e91512 0x9a201ec577026e 0x37c0598507039a 0x1f14047853905ae) (w 0x11dc53182650302 0x1cdc399872b054e 0x104c2c9801f007a 0x2a6201ec00d0062)))))) (q (q (q (q (q (w 0x20242bb8277048a 0x244c2d882a88093 0x319c0b780490356 0x292c0c7847d00d6) (w 0x2f5c444808f05ae 0x2a240eb80cb0192 0x129c2bb813d01d2 0x1240a6872a8093)) (q (w 0xc400f800d007a 0xbd419f8268807b 0x220a041c2650093 0x1d343a48885054e) (w 0xf40188083050a 0x15f42dd82928107 0x39c071874b1826 0x17dc3a181ab050a))) (q (q (w 0x1ae2044c03702ca 0x1c434083f904ce 0x1a8c044812300ca 0x315c22a4089827e) (w 0x16743ff40b39506 0x139c10840b5954e 0x11f405980b50592 0xa82059c57708f6)) (q (w 0x1f1404782d701be 0xd3c4cb804c811f 0x8cc1ca8383181e 0x151c3ff8013045a) (w 0x2fc28280cb0a72 0x11ec23e80b30862 0xa9c044808f08de 0x6ac3a688850e86)))) (q (q (q (w 0xa1404184a7027e 0x4e018801f007a 0x740228a590eb9 0x6ac5c285f702ca) (w 0x762bb82c5061e 0x18fc56b85810f19 0xc3c0d58251029e 0x210c16288330742)) (q (w 0x7600e8a3d0aee 0x15cc5eb8a7f0141 0x2b5c10a87270232 0x94416d80450c7e) (w 0x20cc1d0830f0356 0xf62bb8843058a 0x18f451f846f1405 0x74253803d042e))) (q (q (w 0x4c162883308ae 0xa3a009c01f0062 0x58a00ec917159e 0x74c4ba8145112a) (w 0x994485878b0d2a 0x1d5c00d87468063 0x13603880aa807b 0xc404e81cd03cd)) (q (w 0xbc0c0875f009a 0x2f413282a70036 0x1e62018c037007a 0x6c01e80310412) (w 0x4c0ca8037017a 0xb740ab4031806e 0x81c54a81ab05b2 0xb14187809714b2))))) (q (q (q (q (w 0x18434a408382ea 0x1a8c12d804d03fa 0x444017875f010e 0x2e6c3c5404d8036) (w 0x20c15881d1009a 0x13601b8195054e 0x1343be801b0f31 0xfe4145404d806e)) (q (w 0x123c46e84c301be 0x654026884f0f16 0x4c00f8031006e 0x1d0401781c88063) (w 0x1ee43bc87af026a 0x1340a68798809b 0x1ebc3ab82a704ca 0x9942d68098809b))) (q (q (w 0x56449b40878e9a 0xc04153872b04ca 0x21c153854501a2 0x4c00f804d0062) (w 0xaac364404d8062 0x18bc06580c9132e 0x1fa4043c383056a 0x5d44f986e518c2)) (q (w 0x6ac16287650f1e 0x21c0524089861e 0xbc3728c610e82 0x1e640ba808313e6) (w 0xc3c0d582c50ef2 0x10541b840878112 0x2bcc2c189ef082e 0x2ecc06380c91792)))) (q (q (q (w 0x5944c58a8308aa 0x8a428b861904da 0x1b9410a8c61076e 0x20c54a8a5913e6) (w 0xc3c0d582c502ea 0xc043994083806e 0x21c2a2808301a2 0x7c21e8089054e)) (q (w 0x13401884130026 0x1ebc24a80628107 0x6fc0c5869480c7 0x4c07488891676) (w 0x9c2043c04d0062 0x9845d1406180c2 0x224406480e700ce 0x2e140b88b3b1092))) (q (q (w 0x1a8c030869500e2 0x1de401780870e82 0x18c15384a7058a 0x7c18781ab0106) (w 0x213c0098031009a 0x4e009808300c6 0x3406d83b30e29 0x78425a401f850a)) (q (w 0x303c2dd83831322 0x26ec1c5801f0192 0xa14006842103aa 0x145413584d3056e) (w 0x2a4c2ed401f806e 0x9fc2be88fd1052 0x3413580db04b2 0xea41474031850a))))))) (q (q (q (q (q (q (w 0x6cc4078846809b 0x4643eb82e3138a 0xadc01880cb0192 0x145421084d3003e) (w 0xa14006803704d6 0x7e3cb80130f46 0x1d543c485570e7d 0x1d5407287b5003e)) (q (w 0x5f200fc03703b2 0x9ac55840318582 0x18e200814080c3 0x2c26989b10aea) (w 0x281403087bb0982 0x145421088090aee 0x171a033c03704d6 0xdd41f184af03d2))) (q (q (w 0x23ac08e80290d8a 0x17fc03083b300ce 0x202413585150842 0xdc0188577140a) (w 0x32460786348063 0x13dc255828d0242 0x252c58f87ff138e 0xe0428f85211236)) (q (w 0x15dc50285150062 0x13b40f04031806e 0x7a44a885c70fee 0xdd41a583e50c5a) (w 0x5ec01486c506e2 0x17a41d988eb023a 0x59430185ff00ce 0x202413585150842)))) (q (q (q (w 0x19e01b8577140a 0x8741d0853b088d 0xb04541845512e2 0x1e44033c06700c2) (w 0x10844048a050062 0x15dc01b851504d6 0x14ac0cc80f28107 0x13fc4c785c707c6)) (q (w 0x170c2f787ff0f8a 0x145430185ff154e 0xdc2fb8165163a 0xfbc12e8122810f) (w 0xd1430185ff0b86 0x145436682810ae2 0x2202044cb1d006e 0xd143ff857105ae))) (q (q (w 0x240c04480870a7a 0x20c13285770a2a 0x4c2fb8165002a 0x29c200ac037003e) (w 0x2419984f9068a 0x5942fb8015065e 0x2c742bb80370a2a 0x56009801f0106)) (q (w 0x17043e283510495 0x23e28a8603154e 0xf8c630809b1795 0x235c23980c48133) (w 0x26429e87ff0fee 0x29601b85150aee 0x115422c804b0159 0x12e136898b1506))))) (q (q (q (q (w 0x314317872506fd 0x217408a884108b2 0x15dc04c80c90196 0x12c04780370a2a) (w 0x32c42e8b1d014a 0x14542bb80990192 0x124006408f806e 0x20c1328015011e)) (q (w 0x1df200ac013003e 0x4c04180150512 0x82401f4015803e 0xc40334015802a) (w 0x145413584211012 0x1641a24031806e 0x15dc28a8089010e 0x5943a787430062))) (q (q (w 0x1d1a024c0370bee 0x1d0c018872b0a7e 0x12602487490e9e 0x124047853f0e91) (w 0x1d3c3a180310e56 0x7c00980150e8e 0x28c298899c802b 0x84c1ba83e3095e)) (q (w 0xa403786c50cc6 0x14544e2860503aa 0x202c106826b02ca 0x1e92018c0370dce) (w 0xc40e088e3118a 0x1de428a803901c2 0x2f400d826b0f72 0xdc373880b041a)))) (q (q (q (w 0x1e642d883288093 0x1b9c38e82bb0092 0x2f400d803d04ca 0x155c1584049806e) (w 0x2f401e804900b3 0x11642c54049806e 0x318432f80c50a62 0x23ac0fd84fb118a)) (q (w 0x13040e088e30232 0x32c01b8515138a 0x2b8a033c26b0192 0x12c1ef82130332) (w 0x262c54184550742 0xdc28a80670582 0x3022025c26b0192 0x13d431383830776))) (q (q (w 0x6cc15b80c5181e 0x211c2b4857908b6 0x12c16487271442 0x12e13580370a2a) (w 0x124104879900b2 0x2f400d87790f72 0x4c00f8015007a 0xd0c1054015806e)) (q (w 0xdc41a584f307d6 0xecc1f7802906ea 0x17fc4e286390c82 0x83415e8ae70272) (w 0x1b9c429800d11fa 0x9ac21082df1016 0x2e140ee8515050a 0x1654559400d806e)))))) (q (q (q (q (q (w 0x2d9c12384d309aa 0x17ec53885ef0c12 0x2aca00fc0370bfe 0x7a024c11305c2) (w 0x23e415e826f0176 0x345c281dd03b6 0x1bc03582f30242 0x14540248175024e)) (q (w 0x11bc4a6401f806e 0x1d6427c842f14e2 0x7c1978333042e 0xbcc06f806b0092) (w 0x14540ba8121024e 0x7e006803703ba 0x4c00f800d105d 0x12cc5be400d802a))) (q (q (w 0x5d406480cb0b9a 0x7e01b85150092 0x9d40a486250681 0x105c16d8ad7061a) (w 0x3240658a59178e 0x7c28a804902ea 0xd202cc03703ba 0x17041f783510662)) (q (w 0x2b9c033c5ff0c4a 0x32c0ee8059057a 0x145402481750192 0xda447a4059806e) (w 0x17cc0e2868309ee 0xdc28a806b02b6 0x20c20881248107 0x2964103827d0ae2)))) (q (q (q (w 0x7c02c82c3014e 0x5d406480cb03ba 0x1dd401b85150092 0x50c5be816c803f) (w 0x9ac21082df1456 0xd2024c0c90196 0x52431285c106a2 0x21a416d8ad7082e)) (q (w 0x16628a83170636 0x15fc159844d0275 0x178c2fd826d129a 0x20e18a82470c12) (w 0xd419d818d07d5 0x17041a8819906e2 0x180a043c6250c72 0xc62033c51500ce))) (q (q (w 0x1454033811310d2 0x20ba044c2bd006e 0xdc0ee85150092 0x4c00a800d003e) (w 0x17d457c400d8eea 0x17fc0f4832f0012 0x2d1c0b285f7008a 0xa5c1d081010a2a)) (q (w 0x7e01b82c51066 0x116080895900cd 0x47c041808715ad 0x40428a804502e2) (w 0x7c06480cb058a 0x572022c037029e 0x1a2439981a7001e 0x10d448c400f82de))))) (q (q (q (q (w 0x31c187800f0436 0x1604424877f02de 0x1240228205042a 0x115c2bb8515029e) (w 0x3400f82c51066 0x4c00a803703ba 0x9b410a8a70801f 0x27fc50284f9023e)) (q (w 0xcbc0048333141e 0x4042bb801f001e 0x4c28a81dd001a 0xa1a006c015006e) (w 0x6c34a8267004a 0x7e006829e801f 0x963c1801b0f71 0x4443cc806503dd))) (q (q (w 0x1df2007c01b001e 0x3c022c78b00aa 0x226415883a1073e 0x7c1628b47167a) (w 0x34012851509d6 0xdc0098015170a 0x1d6400d8778803f 0xcc420b81de8093)) (q (w 0xedc52c8215135a 0x32406581750096 0x14540248025058a 0xe741ba404b806e) (w 0x303c325845d0732 0x1c9c51081c30af2 0x46408f80611112 0x270400c83a305b2)))) (q (q (q (w 0x32c01b851504d6 0x1c40f740198192 0x6c088800f0f32 0x12c00c82b1008a) (w 0x94024801f053e 0x14542758015001a 0x962006c0370026 0x232c55b8573045a)) (q (w 0xa6428a84771096 0x1f7401b834d1256 0x59c1a6892b0532 0x14ec2d0400f806e) (w 0x11dc113881f11b6 0xd3449586d90a2a 0x1f7200ac03712ce 0x24ac007801500ea))) (q (q (w 0x3e01b8167069a 0x5d442b86e50c45 0x221c17d401988ee 0x2340588b4b00a6) (w 0xfe4057808b010a 0x1cfc34986a304ce 0xa645c280190f2e 0x24ac007816712ce)) (q (w 0x16200cc037069a 0x237a00fc0370112 0x9f434b85730236 0xb0c207831b040e) (w 0x1d406586d9003e 0xd344958515002a 0x11f41b2401f806e 0x47c46d837106e6)))))))) (q (q (q (q (q (w 0x5400f81710232 0x14544b3800f0032 0x3e01b834d1256 0x15c426985f11635) (w 0x39c0378c5d0b82 0x14543e68121024e 0x1b9a00ac0370db2 0x9ac074880b054a)) (q (w 0x1d543f8820e8033 0xc200cc94f0032 0x1b6428a8a8911ae 0x7e01b834d1256) (w 0x226413f84ab17cd 0x12b45f382808063 0x1bc1b883730056 0x1161a680370a2a))) (q (q (w 0x16d4312806b0069 0xe9a024c5eb0be2 0x1b8c27c88df008e 0x6e414085710ae6) (w 0xdc1a6892b0a2a 0x11402482c9008f 0x59400f80950062 0x24ac36c85150032)) (q (w 0x5bc0078037069a 0x8342604019802a 0x3a440586e70f76 0x5941a6892b0db2) (w 0xe9c27c401f806e 0xa0416485710dc6 0x1bc1b8802b0506 0xd3449585150002)))) (q (q (q (w 0x88a015c03702ca 0x12402382c90b0e 0x59400f80950056 0xdc36c8515069a) (w 0x540ba8018803f 0x1f0402a873e802b 0x7c00a87970902 0x5600780370a2a)) (q (w 0x235c1fe893f0669 0x35c2db88db116e 0xd3428a80e91512 0xcd200cc0370db2) (w 0x15bc1fe83c30186 0x145446d88df116e 0x7e01b86d9069a 0x39c08d815b15f9))) (q (q (w 0x540658019003e 0xdc28a834d001e 0x19b42fb8532801f 0x59411885f914e2) (w 0x2f2437184f915ba 0xccc0d2877500f6 0x24ac007837b0012 0x4c28a800d069a)) (q (w 0x3635a8009806e 0xdd4100833b0255 0x3e1f4857716de 0x15d426d83bf06b1) (w 0x1a420285bb0176 0x15f40bc83e9001e 0x17a433686ab02d2 0x180c30285f50c52))))) (q (q (q (w 0x5942bb81d7019e 0x9ac3578005001a 0x6c35b880b0dce 0x1a84126869f006e) (w 0x4e00486ad0d4e 0x4c00ac2090d51 0x2e7c00486a70d42 0x202a009c009006e)) (q (w 0x4c00cc6e7041a 0x1ab4350824d0d3e 0x1ad2009c0090d4e 0x6c35b800504be) (w 0x25aa00fc0370012 0x1a7c0e886b504aa 0x4c00486ad003e 0x9ca009c0090d4e))) (q (q (w 0x8403480cd159e 0x19b40b48179001e 0x180c30285d50bd2 0x116c0f6400f800a) (w 0x25c461684550582 0x14355800f05c6 0x75c13580130d5e 0x6c35b800d0aee)) (w 0x1a84126869f006e 0x5400486ad0d4e 0x2e7c00486a70d42 0x7c009006e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,548888),(4,10200981529),(5,309517050045161398259471777796),(6,10201563189),(7,5608269612852990877740),(8,140200014872726),(10,968380032958070808),(11,123709689569484),(12,30240126902292),(13,17114521721),(14,171519927268061390056614508668082217910278),(18,69277353599062),(20,37936842579973),(22,2662677),(23,17047003262),(25,52),(26,11953958589105315053572),(27,983093),(28,311992928795593608199726792726),(29,123707340300341),(30,864760405808562240),(31,123709420126272),(33,123155570753623),(38,8560081973899763834930),(39,3995946684849650564299684869406786),(40,127555161342088),(41,9798992004),(43,1008925078216450144),(45,14496768053),(46,127008090284185),(47,270246217769164845),(49,1416267478904535608514341419551853013706833939),(57,653661660662087072932142563332),(59,12953575596),(60,84122438541365),(62,574474001996470880394508492925),(63,10268778629),(64,10268844169),(72,972895729965277237),(73,923342939589288084),(75,562985691240636452),(77,68727664648261),(78,12953559214),(79,17114652865),(80,314474552821491685659997913148),(84,10268876934),(96,17114341529),(103,14610384314609596538926),(105,12282175541),(119,1002769819828112259811612655682),(122,17614380562366242903201500404176699458),(125,10268893316),(126,311992023466450110261653766210),(128,572025879065534511),(131,17114013841),(133,8523364136589280223366),(134,2150096366816869737125836067348498),(135,14630985873),(138,572025878931218477),(148,563017030140936269),(152,972865490711134261),(161,34088551882759),(163,563017579560869933),(169,38085074315869460088864812),(170,51682885427207),(175,571992890830938160),(176,468430991934496847),(178,68723436593172),(181,123708011692192),(194,972861642219094161),(200,2150187976495581556580910224474151),(202,1035897191648772182),(203,1008889889078911009),(206,122060220342422),(209,972885280040640565),(212,20937795367649191050651043086161362988),(214,1153061707239055532),(219,309517050118993411650565275672),(222,3894599015455906509099631833874456),(227,77380661150554969770483734),(229,454899300049502253),(230,15503581351),(232,15503646887),(235,572024226576769071),(236,69277555040342),(238,69826169716801),(241,5192928275960777912479512619638839),(242,96768164659336),(244,4021840609816753848364),(245,127554490237064),(248,170161456337597892045295651640334608613396),(250,56630687481875),(251,1806001728584532012),(252,1148544910854660149),(255,4612154448320548741165),(256,69827377619015),(266,562985691106353184),(268,140203303641295),(271,2535563673971511854176619446312984),(272,2150190459931704790379820694691844),(277,106115624304800),(279,30239925592079),(284,314474552821518707808121888812),(285,88859885128365020432351286),(288,572025876515356719),(292,572025879065714767),(293,8214690364031748049416943219294274),(294,127008022995127),(295,15503581320),(296,38388006918186353922916405),(298,860288144343277592),(299,28412966742138079974432772),(303,38388006918186353922859061),(305,12953460881),(306,1581233),(313,30239120072723),(323,14630920328),(330,963876433867817046),(331,69827377856572),(337,15503646873),(339,1908967),(343,314474552821518694062750154812),(347,3837386691972967055367),(351,120409141018772),(355,314474553374961569013124489260),(359,572025878663061551),(362,166646381895917574),(370,18740379584585983085174805),(371,123708011389061),(374,1040450275608289415),(375,4611978786491718869016),(379,972883632652877957),(393,563016480653418504),(403,1040432127760121943),(405,1315106069726666773),(406,144296838723723621971026709771024144056324),(430,140203236507711),(431,2535563674575974763983934033666072),(432,123159664861280),(443,3837386691972967079983),(449,15053020595190753755202),(451,127006546518169),(452,373811964620619780),(455,1572971),(456,1040450275608043655),(457,15503646870),(459,2515281263763249659466419337093173),(461,307041169856022777004009472032),(469,963876433398054998),(486,4612140932572455116853),(491,17114652855),(499,1153061705292841021),(509,2535563673064706714421764238442528),(515,119989651124392437494104068),(517,6161933180681136300085),(532,2576175536713659888931101622157374),(549,572025879132741702),(554,68725651234869),(640,139647976980504),(659,108311090102342),(663,727992162744884645496250081284),(671,15101255863),(683,14429986999),(704,563017030409134125),(705,37782953708079925550268453),(718,4095636594410358423596),(736,1823994134176776196),(738,1842008532686258180),(740,31435871731116694447521808),(741,3318025),(744,3252501),(751,262470492037476332793191841836),(756,3318049),(759,3252517),(762,3252519),(765,1769972931565568044),(767,1783483730447679532),(768,14499618272979467206722),(769,1819512527466643500),(770,1842030525603495980),(783,68726724984891),(789,468430992672677956),(790,14942340130748496445506),(797,544992186538844167),(806,1071984270166900942),(871,778601282009826237391265603347612465114491582186443358252),(873,21104030006664844438919634463823945772),(880,468430989786751023),(882,53332153065504),(883,32989040254996),(884,60480052568151),(915,563017027187785773),(951,8322490473),(969,14647106643980540108804),(980,468430991934283783),(993,56631157776466),(994,69827377741886),(997,247607957346947703477347958790),(1003,34088551882774),(1005,84122774044758),(1015,126452159684713),(1019,69827377872990),(1020,15101255833),(1022,56631627538470),(1026,84122774044796),(1028,572025875844210733),(1029,30240126828564),(1036,10067542163),(1039,495453140528382039),(1040,563017029201076269),(1041,7895931627206777421888),(1045,4612149940872228298812),(1049,69827377725500),(1050,571992890495352870),(1056,563017029805056045),(1057,563017030878896181),(1058,70126220361300344066990130),(1059,32989040255012),(1061,572010484829143110),(1065,571992890495377446),(1070,572024229798355023),(1078,68725852823612),(1080,53332488495121),(1081,70126220505421030774784055),(1083,68725651431484),(1090,1040437078246555702),(1092,30240126844950),(1093,1148524020603781280),(1094,47832446869511),(1100,563000534983155732),(1101,572010485164728400),(1109,118761685459092),(1113,477901681171653233395792355415),(1125,468430992404308006),(1127,262473513872351470606270898180),(1131,468430990793498671),(1133,56631157776406),(1135,56630687973398),(1137,61026586763311),(1145,869298093987987519),(1149,47832917008403),(1161,876604),(1173,66527634972742),(1180,468430992672219143),(1183,468430992672809039),(1189,8523702366),(1190,69825297129531),(1191,141295700901952),(1195,6752080345311889596503),(1196,572025876515348512),(1203,69825901322327),(1205,118210252169382),(1216,21103644601263457654040081686669410348),(1221,68723436593188),(1240,563007134804754509),(1241,563000536124137532),(1248,463906499438460975),(1264,106113677393944),(1268,55313042283380487756718167),(1276,2576128491667288936085707345477676),(1293,534838459649448171793478631492),(1302,571992890495377430),(1309,17114603673),(1312,4686035998007800373303),(1318,562985691106394148),(1329,572025879535558743),(1330,311994441502525245713119985710),(1335,79173159493713),(1336,32038674285319895036256262),(1339,468427693399597124),(1340,572013781216305199),(1346,119687567288493311217205314),(1349,140200014823577),(1350,14905446628856175190060),(1351,117661570228361),(1356,17614218290707897049534109230584750124),(1364,51682885427219),(1370,15089914069593136472110),(1371,572013783833829438),(1372,468429893093924934),(1378,972865490711117847),(1396,563000534983155748),(1412,57180846399558),(1443,562985691240636436),(1458,53332622712849),(1463,468427692258238472),(1466,1035933475532513344),(1482,1035927977974374454),(1487,83571004743704),(1504,423386197420032007),(1512,91812912341014),(1517,108097937136992260),(1518,2213857015963320467462),(1521,166646381761675270),(1523,56631157776435),(1530,4685941425714630418487),(1533,1010196854899879905402200621122),(1542,17614380562366242903174474958121779266),(1545,105561237299264),(1558,69825297080375),(1565,67625804152854),(1567,2089179),(1577,314468810054909132747471159362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522652 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x6c35b88090d69 0xdc12680090d3e 0x1a9c35686a1001e 0x7444b5400f8012) (w 0x94412f82d70d3e 0x1adc35680050d6a 0x3c00486a70036 0x17c0af400f806e)) (q (w 0x11dc54c40138586 0x5540a1831308fa 0x17fc11c8407111a 0x59437381f1036a) (w 0xdc2bb81d71016 0x2f6c0148a76803f 0x2aa46168bc10b3a 0x75c135847714c6))) (q (q (w 0x10541b6402b8aee 0xf742c184df0fee 0x157c2b386ab0a72 0x20cc42382970a52) (w 0x2435a86ad054e 0x5a018c26b001e 0x1dc03e82bf0126 0x16c401882bb064a)) (q (w 0x31c01586a913c2 0xa9c3578005003e 0x3c13286b50d5a 0xbd414d40178012) (w 0x7e350869f03a2 0x7c3508b9f002d 0x5e01b80090d5a 0x24356809f0d41)))) (q (q (q (w 0x1adc40480168057 0x1ad4356801f0056 0x145c36740178012 0x7e2bb81e913f2) (w 0x7c015c1150d55 0xa5c12082db0742 0x1abc00282511066 0x5c00486b5058a)) (q (w 0x6f2007c037001e 0x5c18786b50d5e 0x6cc35540318012 0xf5c34f80970062) (w 0x1ad400b800f0d6e 0x3ba007c0090d5a 0xdd444484f307c6 0x8c00bc0f106e2))) (q (q (w 0x1400180010052 0x1702011c0370a2a 0xadc4d8857500c6 0x1764011800b09a6) (w 0x202c0b285fb0c06 0x15dc53c826b000a 0x5a005c0370a2a 0x1400180290042)) (q (w 0x1fda001c0370a2a 0x15d427784f10496 0x9ac2bb82730172 0xa00bc0370a2a) (w 0x174c00b80cd0002 0x29e400281f70c06 0x262c17282908007 0xa00bc26b05c6))))) (q (q (q (q (w 0x2c00b85fb0bb2 0x1adc53c86af0007 0x3c00486a70036 0x1a843538015006e) (w 0x1a82005c00d0012 0x2c004869f0aae 0x211a005c0090d4e 0xb7c5168b4705ca)) (q (w 0x12ac4ac4015858a 0x217422c89810bbe 0x14fc35440178aee 0xe8400a869f002e) (w 0x15dc16288331086 0x14005800d0202 0x6c35b800f0d5e 0x2e00480370d4e))) (q (q (w 0x3435584d303fd 0x2401b800f0a2a 0xb1c369400b8016 0x259c1a6844b0492) (w 0x5aa006c0370a2a 0xbd44ab86a913c2 0x1abc002800d0d3e 0x3c28a800b0d6a)) (q (w 0x5600486a1006e 0x71c07583e717b9 0x2c00487a905fa 0x99401b800f0a2a) (w 0x37c14e40218b5a 0x8434f82f5038e 0x2c00a86b70b5a 0x1a8401b800f0a2a)))) (q (q (q (w 0x1ad401580158012 0x6c45ed40218012 0x1ea400c884701d6 0x6616480370a2a) (w 0x37c00c80110d3d 0x1adc2d682fd038e 0x1a8400a82050042 0x2400785150d6a)) (q (w 0x2f72008c00b006e 0x9c196822111f6 0x9ac3d48b47012e 0xb1401b8515000a) (w 0x40400b80a0802b 0x92422589671066 0xb1401b8515069a 0x21dc58480f4802f))) (q (q (w 0x14541a688db11be 0x3d45f34021806e 0xd3444c827f0047 0x2ba2015c0370a2a) (w 0xd3416a87cb0046 0xac05b80370a2a 0xdb2018c0050042 0x1161f1845b1366)) (q (w 0x9fa023c0090d55 0xffc31d8a4d17c6 0x3f43e188db0ae6 0xb141a68045008e) (w 0x145435a8011002e 0x1abc007800b006e 0x168a023c009000a 0x16ac35586e90a72)))))) (q (q (q (q (q (w 0x5c35b80470d52 0x1400a869f04aa 0x2c00486b50d5e 0x212a00bc011001e) (w 0x20aa023c5771042 0x1941b984ad095e 0x11c35b8c3f050e 0xb141a684a7032e)) (q (w 0x145435a8017042a 0x440058009001e 0x259c0504047806e 0x1c9a024c2c50492) (w 0xd3413580191876 0x1aac2b585808033 0x1a7c0d6846f0f86 0x12435b85ab0032))) (q (q (w 0x5c10280470d52 0x3c00586b50022 0x2600486af000a 0x90416d83a1003d) (w 0x2e15782971066 0x3e423832b0dcd 0x4616f819110a5 0x5e3d2801b0efd)) (q (w 0x210200dc45b17f5 0x1fe4004401f828e 0x1e417b8052808f 0x12e09880f90206) (w 0x14e3c082a30011 0x1e2c2a282190c99 0x14029873104be 0x1e041538009022e)))) (q (q (q (w 0x241b08789007e 0x22023c047007f 0x11c004843700ae 0x12c004403f807e) (w 0x2e08a800a808f 0x7aa025c43b00b5 0xe4c01780f700f2 0xa9c00481d103f2)) (q (w 0x15606c800880a7 0xfc004804b0085 0x10e0988008807f 0x1cc2025c2e701f6) (w 0x166004805781a6 0x16e082810b0265 0x11bc5b281850cfd 0x2a402d80ff085e))) (q (q (w 0x2402c84370722 0xbb4054805a80bf 0x17c01f405b886e 0x11bc1ae405f89d6) (w 0x19fc0bb8b65062e 0x1cfc1628c3f021e 0x1d0400484eb007e 0x18e069800880c3)) (q (w 0xb14005406180c2 0x11dc19387350e7e 0x2408b800500c2 0x17c275803f071e) (w 0xd7a005c037061e 0x17e01f8009022e 0x1b941cd88451611 0x29bc0bb887116ca))))) (q (q (q (q (w 0x30fc153810f0d26 0xe3c02f87c10ede 0xfc0048117000a 0x9ac01b830f09d6) (w 0x45c0db40618016 0x5c0e581d90012 0x9ac2758061004a 0x9fa00bc0370016)) (q (w 0x2408b827d05aa 0x11bc0ce8788804b 0xaf400882310b3e 0x20d40a181dd004a) (w 0x243eb80df0026 0x2c16f826b09d6 0x45c0028251002e 0x5c16f84eb0012))) (q (q (w 0xa9c43940118016 0xfc00b82df0022 0x11a005c00b09d6 0x240c98295086e) (w 0x4601b800b007a 0x4b40f280df17a1 0x4e004808104c6 0x243e080c10ea9)) (q (w 0x17d429740178016 0x3b4012403d8ba2 0x45c12b404784d6 0x9fc13e80270012) (w 0x116c22a406184d6 0x8b40308a8505d2 0x185c02387d71112 0x9fc4898027007a)))) (q (q (q (w 0x2408b800504fa 0x2ae201ec03f04d6 0xf1a032ca850836 0x194258801b0692) (w 0x741f4822f11c6 0x1d2c60986810b8a 0x43c07580ed0f26 0x45c0028039187e)) (q (w 0xb04164826b0012 0x1d5c01f8037007a 0x13ac00880170e9e 0x1b41ba401d8016) (w 0x304c340806587d2 0x1d5c00e8029020e 0x2c01b803f0012 0xbc026401d89d6))) (q (q (w 0xca418f85ad05ae 0x61c004404d84ca 0x61c153804c80cf 0x4401e82bb04d6) (w 0x7400b84eb0016 0x2a2c39540118012 0x2c0088757110a 0x3043a040178012)) (q (w 0x5c008800900a6 0xdbc100801a8023 0x5e41f4806d1136 0x2408b800507f6) (w 0xb3c30185e90c0a 0x11dc61688091296 0x18406784070052 0x45c0028755059e))))))) (q (q (q (q (q (q (w 0x252c1358bc10012 0x8aa00bc03f08ee 0x1840c382d70576 0x7600484770f8a) (w 0xa9c13288f310e5 0x61c23b80610576 0x4400b8009007e 0x1caa00bc4eb0016)) (q (w 0xfc0088477064e 0xf6005801709d6 0x13ac01f88b30021 0xf4004819304ca) (w 0x8fc18e8564809b 0x141c54783d50792 0x2741278549039a 0x9941538413009a))) (q (q (w 0xc9c39f403d807a 0xfc23b8017007a 0x172008c01109d6 0x2c0048747086e) (w 0x1f6c40c40178022 0x364008807f00f2 0x102c028403d8012 0x9941538009007a)) (q (w 0x10dc048403d802e 0x5c0c3803c809b 0x16c39540178012 0xe1c398403d8e8e) (w 0x2c0088017007a 0x5c01e804d0012 0x2e004800b0022 0x46005805f0e99)))) (q (q (q (w 0x1814316801b0799 0xb64546847508e2 0x72c16282ef00c2 0x45c00289c1043e) (w 0x33a00bc26b0012 0xe42b4879306ee 0xdb403680450136 0x1a041f48b6f181a)) (q (w 0x9ac00281070352 0x45c00c80170eae 0xe3c008834d0012 0x3d200dc475006e) (w 0x11401383890b06 0x187c4c5816508aa 0x45c002801b0582 0xd343d4826b0012))) (q (q (w 0x18aa00dc38f0022 0x180c2ef85c10052 0xff40e082c10252 0x2aa4030856b0ade) (w 0x6400d87c31196 0x1400b8b750f52 0x440058009022e 0x3a008c037071e)) (q (w 0x2ad4423831b040e 0x3f454283830bde 0x45c00284ad07c6 0x11d413589c10012) (w 0x134c1cb400f88e2 0xdb4438839d01ea 0x1423a800f0b92 0x3e1a68009022e))))) (q (q (q (q (w 0x17240b083e314c9 0x1f0c40f8b6507fa 0x1eb43aa89c1001e 0x141c780110fde) (w 0x9ac0058009022e 0x235c11b400f806e 0x70411786e111c6 0xa450d401184d6)) (q (w 0xa4447d85c101be 0x45c00281530c06 0x13a00bc26b0012 0x11540d1886d0742) (w 0x62400b82c10c3e 0x2421d8117000a 0x643d48055071e 0xd340088009022e))) (q (q (w 0x4bc29381a28037 0x236c06f8189002e 0x641a680110036 0x45c5ba80550f52) (w 0xdc1c780090876 0x45c00c8014802f 0xfc00580170012 0x28ec0044015871e)) (q (w 0x245628290802f 0x16ac0f1401b84d6 0x1541a681890036 0x2c00a87ef0f82) (w 0x2421d803f006e 0x3e004800f06c2 0x2c00480c10f5d 0x19c15d888a802b)))) (q (q (q (w 0x11c0fa8bdc807b 0x14543d48009022e 0xbf401e4047806e 0x4c0328694807b) (w 0x1e4c01785010052 0x11c0678039007a 0x19c49580110032 0x45c0028515069a)) (q (w 0x54187826b0012 0x253c1914011806e 0x61c023830f0576 0x443e082fd0012) (w 0x12a008c00f002a 0x4e1b0819f0876 0x3e004800f0022 0xf7c49f807306e5))) (q (q (w 0x15d42bc85df0696 0x1c05c84d31362 0x180c08688cf0b96 0x25c013826b1382) (w 0x1417782d9168e 0xdc28a8009022e 0x5dc0838686800f 0x1e2c0048007042a)) (q (w 0x2c00781950f06 0x1e0078789006e 0x1c3be80170f15 0x3c1d5800f0e8e) (w 0x18c39540078012 0x34c39b400f800e 0x236a008c00b0012 0x2408b800501fa)))))) (q (q (q (q (q (w 0x941368a70802b 0x26c411880151272 0x134c0ff86e90ffa 0xb40664015858a) (w 0x2dc0008041006a 0x94011801e8003 0x11401580010062 0x45c002834d0042)) (q (w 0xb1400a80018012 0x540698b94802b 0xdc0058009071e 0x3e003800f0022) (w 0xec0048a3b0e81 0x2400783610012 0xec1b0400f800e 0x3c031873e802b))) (q (q (w 0x304004400f800e 0x18c00780070e82 0x3c0038058801f 0x1cac40482c6800f) (w 0x3e01b8a630e9a 0x92429689670bbd 0x210c4a68b950002 0x3c52082c50022)) (q (w 0x11dc1c782cf0252 0x2c0048117000a 0x60038577006e 0x1d3c39580190019) (w 0x360048117000a 0x1f1428e83a118a5 0x45c00282971066 0x3416f82c50012)))) (q (q (q (w 0x1ce4024400f807e 0x401f800d001e 0x1c0048117000a 0x10ec0c4801a8003) (w 0xb7c55b847706c2 0x1eb439f875500aa 0x1c00580090002 0x17cc4b386008003)) (q (w 0xd3429d844b0476 0x1cdc39c8b950fee 0x1401b8477003a 0x4c0058009022e) (w 0x360048001000e 0x10a007c47717e9 0xd8421d82e7100a 0x1eb439f8187001e))) (q (q (w 0x24000800d0fde 0x601b80070016 0x3600082850021 0x3400a89e9006d) (w 0x360048001000e 0x400389570029 0x343f787ad0012 0x10a2000c0370016)) (q (w 0x1f141d084410956 0x1418b82971066 0xb143c18009022e 0x4003805905be) (w 0x2408b8002800b 0x1c4048a790f06 0xe00580010f02 0x10ec17387db0085))))) (q (w 0x1d1c001877d1046 0x15c0048001000a 0x43c480010012 0x10dc02a88aa8003) (w 0x1980010012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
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
  intro h20 h28 h36 h44 h58 h59 h64 h78 h79 h92 h100 h106 h120 h122 h188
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2522652 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1073 85),(R u57 Z2083 57),Z3522⟩,⟨Z184,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2406 u15 15),Z3903⟩,⟨Z546,Z1592,Z2639,(R Z4025 u20 20)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u37 Z1885 37),Z3129,Z4126⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1111 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3632⟩,⟨(R u79 Z346 79),(R (R Z1393 u89 89) u123 123),(R u79 Z2427 79),Z3925⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1654 u92 92),(R u37 (R u21 Z2719 21) 37),(R Z4044 u90 90)⟩,⟨Z830,(R u37 Z1913 37),(R (R Z3258 u123 123) u125 125),(R (R Z4145 u114 114) u124 124)⟩⟩,⟨⟨(R u1 Z90 1),Z1182,(R u37 Z2278 37),Z3706⟩,⟨(R u65 Z437 65),Z1507,Z2476,Z3985⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1737 u42 42),(R Z2829 u56 56),Z4064⟩,⟨Z954,(R u37 Z1971 37),Z3325,(R Z4167 u126 126)⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1224 120),(R u106 Z2356 106),Z3816⟩,⟨Z515,Z1562,(R (R Z2562 u58 58) u178 178),Z4005⟩,⟨(R u79 Z764 79),(R Z1813 u100 100),(R u120 Z2908 120),(R Z4087 u114 114)⟩,⟨Z1022,Z2020,Z3430,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u21 Z1078 21),(R u122 (R u106 Z2157 106) 122),Z3546⟩,⟨Z286,Z1353,(R u79 Z2412 79),Z3909⟩,⟨(R u79 Z551 79),(R u79 Z1598 79),(R (R Z2644 u113 113) u123 123),(R Z4029 u20 20)⟩,⟨(R u79 Z810 79),(R u101 Z1891 101),Z3178,(R Z4131 u126 126)⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1131 21),Z2214,Z3645⟩,⟨Z400,(R u21 Z1455 21),Z2437,Z3931⟩,⟨Z600,(R Z1658 u92 92),Z2753,(R Z4049 u90 90)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1936 101),(R (R Z3263 u123 123) u125 125),Z4149⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1208 u20 20) u56 56),(R u37 Z2287 37),Z3747⟩,⟨Z462,Z1518,Z2483,Z3989⟩,⟨(R u78 Z718 78),(R u36 Z1770 36),(R u120 Z2839 120),Z4070⟩,⟨Z967,(R u101 Z1985 101),Z3352,Z967⟩⟩,⟨⟨(R u36 Z148 36),(R u120 Z1228 120),(R u106 (R u78 Z2368 78) 106),Z3823⟩,⟨Z522,(R Z1577 u15 15),(R (R Z2567 u58 58) u178 178),(R Z4011 u124 124)⟩,⟨(R u79 Z773 79),(R u36 Z1825 36),(R u57 Z2923 57),Z4091⟩,⟨Z1038,(R u36 Z2029 36),Z3473,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1085 21),(R u106 (R Z2165 u105 105) 106),Z3604⟩,⟨(R u78 Z291 78),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2416,(R Z3915 u124 124)⟩,⟨(R u79 Z557 79),Z1609,Z2649,(R Z4034 u90 90)⟩,⟨(R u78 Z814 78),(R u101 Z1896 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4135⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1142 21),(R (R Z2220 u105 105) u123 123),Z3666⟩,⟨Z404,(R u21 Z1462 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3935⟩,⟨(R Z614 u92 92),(R u37 (R u1 Z1677 1) 37),(R Z2776 u56 56),Z4055⟩,⟨Z900,(R u101 Z1941 101),(R u120 Z3310 120),(R Z4156 u124 124)⟩⟩,⟨⟨(R u65 Z116 65),Z1216,(R u101 Z2304 101),Z3755⟩,⟨(R u78 Z486 78),(R u78 Z1529 78),Z2487,Z3997⟩,⟨(R u78 Z722 78),(R u36 Z1775 36),(R u120 Z2890 120),Z4074⟩,⟨Z971,(R u101 Z1995 101),Z3415,Z971⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1248 57),Z2383,Z3866⟩,⟨(R Z534 u15 15),Z1583,Z2610,Z4015⟩,⟨Z794,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u57 Z2927 57),(R Z4097 u124 124)⟩,⟨(R u21 Z1046 21),(R u120 Z2047 120),Z3495,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1106 85),Z2185,Z3610⟩,⟨(R u79 Z331 79),(R (R Z1388 u89 89) u92 92),(R u79 Z2421 79),Z3921⟩,⟨Z566,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2680 120),(R Z4040 u90 90)⟩,⟨(R u78 Z818 78),(R u37 Z1907 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4140⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1157 85),Z2256,Z3694⟩,⟨(R u1 Z415 1),(R u85 Z1487 85),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3981 u20 20)⟩,⟨Z618,Z1712,Z2806,Z4059⟩,⟨(R Z906 u20 20),(R u37 Z1960 37),Z3319,Z4160⟩⟩,⟨⟨(R u65 Z126 65),Z1220,Z2332,Z3769⟩,⟨(R u106 (R u78 Z498 78) 106),Z1554,Z2548,(R Z4001 u114 114)⟩,⟨(R u79 Z756 79),Z1791,(R u120 Z2902 120),Z4083⟩,⟨Z984,(R u101 Z2000 101),Z3424,Z984⟩⟩,⟨⟨Z175,Z1296,Z2390,Z3899⟩,⟨Z542,(R u79 Z1587 79),(R (R Z2618 u59 59) u179 179),(R Z4019 u20 20)⟩,⟨(R (R Z798 u14 14) u15 15),(R u37 Z1875 37),(R u57 Z3111 57),Z4101⟩,⟨(R u85 Z1062 85),(R u120 Z2057 120),Z3506,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 (R Z1075 u69 69) 85),(R Z2086 u42 42),Z3524⟩,⟨(R Z191 u100 100),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2408 u15 15),Z3904⟩,⟨Z547,(R u79 Z1595 79),(R (R Z2641 u113 113) u123 123),(R (R Z4026 u20 20) u114 114)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 (R Z1888 u5 5) 37),Z3166,Z4127⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1112 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3635⟩,⟨(R Z349 u69 69),Z1447,(R u79 Z2428 79),Z3926⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1655 u92 92),(R u37 (R u21 Z2720 21) 37),(R Z4045 u90 90)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),(R (R Z3259 u123 123) u125 125),(R (R Z4146 u114 114) u126 126)⟩⟩,⟨⟨(R u1 Z91 1),Z1190,(R u37 Z2281 37),Z3742⟩,⟨(R u65 Z443 65),Z1511,Z2478,Z3986⟩,⟨(R u79 (R u78 Z648 78) 79),(R u106 Z1756 106),(R Z2830 u56 56),Z4065⟩,⟨Z956,(R u37 Z1972 37),Z3326,Z956⟩⟩,⟨⟨Z139,Z1225,(R u78 Z2359 78),Z3817⟩,⟨Z516,Z1566,(R (R Z2563 u58 58) u178 178),Z4006⟩,⟨(R u79 Z765 79),(R Z1814 u100 100),(R u120 Z2909 120),(R Z4088 u114 114)⟩,⟨Z1031,(R u36 Z2022 36),Z3443,Z1031⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u21 Z1080 21),(R u106 Z2158 106),Z3547⟩,⟨(R u78 Z287 78),Z1355,Z2413,Z3911⟩,⟨Z554,(R u79 Z1599 79),(R Z2645 u123 123),(R (R Z4031 u20 20) u124 124)⟩,⟨(R u79 Z811 79),(R u101 Z1892 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4132⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1133 21),(R (R Z2217 u105 105) u123 123),Z3661⟩,⟨Z401,(R u21 Z1456 21),Z2439,(R Z3932 u114 114)⟩,⟨Z609,Z1659,Z2770,Z4050⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1937 101),(R u120 Z3298 120),(R Z4151 u124 124)⟩⟩,⟨⟨(R u1 Z104 1),Z1213,(R u37 Z2290 37),Z3749⟩,⟨Z473,(R Z1521 u14 14),Z2484,Z3990⟩,⟨(R u78 Z719 78),(R u36 Z1771 36),(R u120 Z2840 120),(R Z4071 u114 114)⟩,⟨Z968,(R u101 Z1986 101),Z3357,Z968⟩⟩,⟨⟨(R u36 Z150 36),(R u57 Z1239 57),(R u78 Z2370 78),Z3824⟩,⟨Z528,(R Z1579 u15 15),Z2594,(R Z4012 u124 124)⟩,⟨(R u79 Z774 79),(R u36 Z1831 36),(R u57 Z2924 57),Z4092⟩,⟨(R Z1039 u92 92),(R Z2035 u56 56),Z3488,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1103 85),Z2170,Z3606⟩,⟨(R u78 Z293 78),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2417 79),(R Z3916 u126 126)⟩,⟨Z558,Z1614,(R u36 Z2650 36),(R Z4035 u90 90)⟩,⟨(R u78 Z815 78),(R u101 (R Z1904 u69 69) 101),Z3211,Z4136⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1143 21),(R (R Z2222 u105 105) u123 123),Z3668⟩,⟨Z405,(R Z1470 u157 157),(R (R Z2457 u44 44) u176 176),(R Z3937 u124 124)⟩,⟨(R Z615 u92 92),(R u37 (R u1 Z1678 1) 37),(R Z2777 u56 56),Z4056⟩,⟨Z901,Z1957,(R (R Z3313 u124 124) u126 126),(R Z4157 u124 124)⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1217 120),(R u101 Z2317 101),Z3756⟩,⟨(R u106 Z489 106),(R u78 Z1540 78),(R u57 Z2490 57),Z3998⟩,⟨(R u78 Z723 78),Z1782,(R u120 Z2894 120),(R Z4076 u124 124)⟩,⟨Z972,(R u101 Z1996 101),Z3417,Z972⟩⟩,⟨⟨(R Z162 u20 20),(R u57 Z1251 57),Z2385,Z3868⟩,⟨(R Z538 u15 15),Z1584,Z2613,Z4016⟩,⟨Z795,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u57 Z2928 57),(R Z4098 u124 124)⟩,⟨(R u21 Z1050 21),(R u120 Z2051 120),Z3500,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1107 85),Z2188,Z3611⟩,⟨(R u79 Z334 79),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u79 Z2424 79),(R Z3922 u20 20)⟩,⟨Z567,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2700,(R Z4041 u90 90)⟩,⟨(R u78 Z819 78),(R u37 Z1908 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4141 u114 114)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1166 85),(R u106 Z2262 106),Z3697⟩,⟨(R u1 Z421 1),Z1500,Z2469,(R Z3982 u20 20)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1724 36),Z2823,Z4060⟩,⟨Z921,(R u37 Z1961 37),Z3321,Z4161⟩⟩,⟨⟨(R u65 Z127 65),(R u120 Z1221 120),Z2343,Z3773⟩,⟨(R u106 Z500 106),Z1557,Z2551,(R Z4002 u114 114)⟩,⟨(R u79 Z759 79),Z1808,(R u120 Z2903 120),Z4084⟩,⟨Z985,Z2009,Z3425,Z985⟩⟩,⟨⟨Z178,Z1305,Z2394,(R Z3900 u20 20)⟩,⟨(R u79 Z543 79),Z1588,(R (R Z2619 u59 59) u179 179),(R Z4020 u20 20)⟩,⟨(R (R Z801 u14 14) u15 15),(R u37 Z1878 37),(R u57 Z3112 57),Z4102⟩,⟨(R u85 Z1064 85),(R Z2059 u100 100),Z3517,(R u85 Z1064 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1076,(R u106 Z2154 106),Z3525⟩,⟨(R u78 Z284 78),Z1341,Z2409,Z3905⟩,⟨Z548,(R u79 Z1596 79),(R (R Z2642 u113 113) u123 123),(R Z4027 u20 20)⟩,⟨(R u79 Z808 79),(R u101 Z1889 101),Z3167,Z4128⟩⟩,⟨⟨(R u1 Z39 1),Z1129,Z2201,Z3639⟩,⟨Z353,(R u21 Z1449 21),Z2429,Z3927⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1656,(R u101 (R u85 Z2736 85) 101),(R (R Z4047 u90 90) u124 124)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),(R (R Z3260 u123 123) u125 125),(R Z4147 u114 114)⟩⟩,⟨⟨(R u1 Z92 1),Z1196,(R u37 Z2284 37),Z3745⟩,⟨(R (R Z455 u89 89) u105 105),Z1513,Z2481,Z3987⟩,⟨(R u78 Z705 78),(R (R Z1761 u100 100) u114 114),(R u120 Z2837 120),Z4066⟩,⟨(R Z957 u20 20),(R u37 Z1974 37),Z3327,(R Z957 u20 20)⟩⟩,⟨⟨Z141,(R u120 Z1226 120),(R u106 (R u78 Z2362 78) 106),Z3820⟩,⟨Z520,Z1571,(R (R Z2565 u58 58) u178 178),Z4007⟩,⟨(R u79 Z771 79),(R u36 Z1819 36),(R u120 Z2910 120),Z4089⟩,⟨(R Z1036 u92 92),(R u36 Z2024 36),Z3445,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1081 21),(R u122 (R u106 Z2159 106) 122),Z3598⟩,⟨(R u78 Z288 78),Z1358,Z2414,Z3912⟩,⟨(R u79 Z555 79),Z1601,(R (R Z2646 u113 113) u123 123),(R (R Z4032 u20 20) u126 126)⟩,⟨(R u79 Z812 79),(R u101 Z1894 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4133 u114 114)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1140 21),(R Z2218 u105 105),Z3663⟩,⟨Z402,(R u21 Z1458 21),Z2444,Z3933⟩,⟨(R Z612 u92 92),(R u37 (R u1 Z1666 1) 37),Z2771,Z4051⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1938 101),(R u120 Z3299 120),(R Z4152 u126 126)⟩⟩,⟨⟨(R Z113 u131 131),Z1214,(R u37 Z2291 37),Z3752⟩,⟨(R (R Z481 u14 14) u42 42),(R Z1524 u14 14),Z2485,Z3991⟩,⟨(R u78 Z720 78),(R u36 Z1773 36),(R u120 Z2841 120),Z4072⟩,⟨Z969,(R u101 Z1987 101),Z3385,Z969⟩⟩,⟨⟨(R u36 Z154 36),(R u57 Z1242 57),(R u106 (R u78 Z2373 78) 106),Z3825⟩,⟨Z532,Z1580,Z2606,(R Z4013 u126 126)⟩,⟨(R u79 Z775 79),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u57 Z2925 57),Z4093⟩,⟨(R Z1040 u92 92),(R u120 Z2045 120),Z3489,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1104 85),Z2181,Z3608⟩,⟨(R Z296 u69 69),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2418 79),Z3917⟩,⟨Z562,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u36 Z2655 36),(R Z4036 u90 90)⟩,⟨(R u78 Z816 78),Z1905,Z3226,(R Z4138 u124 124)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1144 21),(R u106 Z2250 106),Z3670⟩,⟨Z406,(R u85 Z1475 85),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3938 u126 126)⟩,⟨(R Z616 u92 92),(R u101 (R u65 Z1692 65) 101),(R u120 Z2795 120),(R Z4057 u114 114)⟩,⟨Z903,Z1958,Z3317,(R Z4158 u126 126)⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1218 120),(R (R Z2325 u105 105) u125 125),Z3757⟩,⟨(R u106 (R u78 Z492 78) 106),(R (R Z1548 u90 90) u126 126),Z2511,Z3999⟩,⟨(R u79 Z753 79),Z1784,(R u120 Z2895 120),(R Z4077 u126 126)⟩,⟨Z980,(R u101 Z1997 101),Z3418,Z980⟩⟩,⟨⟨Z172,Z1293,Z2387,Z3870⟩,⟨(R u79 Z539 79),(R u79 Z1585 79),(R (R Z2615 u59 59) u179 179),(R (R Z4017 u20 20) u90 90)⟩,⟨Z796,(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4099 u126 126)⟩,⟨(R u21 Z1057 21),Z2052,Z3501,(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1108 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3612⟩,⟨(R u79 Z335 79),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2425,(R Z3923 u90 90)⟩,⟨Z570,Z1636,(R u37 (R u21 Z2710 21) 37),(R (R Z4042 u90 90) u114 114)⟩,⟨Z820,(R u37 Z1910 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4142 u114 114)⟩⟩,⟨⟨Z87,(R u85 Z1167 85),(R (R Z2274 u100 100) u124 124),Z3701⟩,⟨(R Z429 u137 137),Z1501,Z2472,(R Z3983 u90 90)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z1725 36),Z2824,(R Z4062 u124 124)⟩,⟨(R (R Z934 u90 90) u114 114),(R u37 Z1969 37),Z3322,(R (R Z4165 u124 124) u126 126)⟩⟩,⟨⟨(R u65 Z128 65),Z1222,(R (R Z2351 u14 14) u42 42),Z3810⟩,⟨(R u106 (R u78 Z503 78) 106),Z1558,Z2554,Z4003⟩,⟨(R u79 Z761 79),Z1809,(R u120 Z2906 120),Z4085⟩,⟨Z988,Z2011,Z3427,Z988⟩⟩,⟨⟨Z179,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2399,(R Z3901 u90 90)⟩,⟨(R u79 Z544 79),(R u79 Z1589 79),(R (R Z2620 u59 59) u179 179),(R Z4021 u20 20)⟩,⟨(R u79 (R u78 Z804 78) 79),(R u37 Z1879 37),(R u57 Z3117 57),Z4124⟩,⟨(R u85 Z1065 85),(R u57 Z2076 57),Z3519,(R u85 Z1065 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1077 21),(R u106 Z2156 106),Z3545⟩,⟨Z285,Z1352,Z2411,Z3908⟩,⟨(R u79 Z550 79),Z1597,(R Z2643 u113 113),(R Z4028 u20 20)⟩,⟨(R u79 Z809 79),(R u101 Z1890 101),Z3168,(R Z4130 u124 124)⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1130 21),Z2205,Z3641⟩,⟨Z372,(R u21 Z1452 21),Z2435,Z3930⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1657 u92 92),(R u101 (R u85 Z2742 85) 101),(R (R Z4048 u90 90) u126 126)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1934 101),(R Z3261 u125 125),Z4148⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1205 u20 20) u56 56),(R u37 Z2285 37),Z3746⟩,⟨Z459,Z1515,Z2482,Z3988⟩,⟨(R u78 Z706 78),Z1765,(R u120 Z2838 120),Z4069⟩,⟨(R Z959 u20 20),(R Z1983 u167 167),Z3328,(R Z959 u20 20)⟩⟩,⟨⟨Z146,(R u120 Z1227 120),(R u106 Z2366 106),Z3821⟩,⟨Z521,(R Z1574 u15 15),(R (R Z2566 u58 58) u178 178),Z4008⟩,⟨(R u79 Z772 79),(R u36 Z1822 36),(R u120 Z2911 120),Z4090⟩,⟨(R Z1037 u92 92),Z2026,Z3470,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1083 21),(R u122 (R u106 Z2160 106) 122),Z3602⟩,⟨(R u78 Z290 78),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2415 79),Z3913⟩,⟨(R u79 Z556 79),Z1606,Z2647,(R Z4033 u20 20)⟩,⟨(R u79 Z813 79),(R u101 Z1895 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4134⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1141 21),(R (R Z2219 u105 105) u123 123),Z3665⟩,⟨Z403,(R u21 Z1461 21),Z2450,Z3934⟩,⟨Z613,(R u37 (R u1 Z1672 1) 37),Z2773,Z4052⟩,⟨Z883,(R u101 Z1940 101),Z3300,Z4153⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z1215 120),(R Z2299 u173 173),Z3753⟩,⟨(R (R Z484 u14 14) u42 42),(R Z1525 u14 14),Z2486,Z3992⟩,⟨(R u78 Z721 78),(R u36 Z1774 36),Z2849,Z4073⟩,⟨Z970,(R u101 Z1988 101),Z3412,Z970⟩⟩,⟨⟨(R u36 Z156 36),(R u57 Z1245 57),Z2382,Z3854⟩,⟨(R Z533 u15 15),(R u79 Z1582 79),Z2607,(R Z4014 u126 126)⟩,⟨Z777,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u57 Z2926 57),Z4094⟩,⟨(R Z1041 u92 92),Z2046,Z3491,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1105 85),Z2183,Z3609⟩,⟨(R (R Z322 u5 5) u15 15),Z1384,Z2420,Z3920⟩,⟨Z565,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u36 Z2661 36),(R Z4037 u90 90)⟩,⟨(R u78 Z817 78),(R u37 Z1906 37),Z3231,(R Z4139 u126 126)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1154 u151 151),(R u106 Z2253 106),Z3689⟩,⟨(R u1 Z408 1),(R u85 Z1481 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3939⟩,⟨(R Z617 u92 92),(R u101 (R u65 Z1698 65) 101),(R (R Z2804 u114 114) u126 126),Z4058⟩,⟨(R Z904 u20 20),(R u37 Z1959 37),Z3318,(R Z4159 u126 126)⟩⟩,⟨⟨(R u65 Z125 65),Z1219,Z2329,Z3765⟩,⟨(R u78 Z496 78),Z1553,Z2547,Z4000⟩,⟨(R u79 Z754 79),Z1785,(R u120 Z2896 120),Z4078⟩,⟨Z982,(R u101 Z1999 101),Z3420,Z982⟩⟩,⟨⟨Z173,Z1294,Z2388,Z3895⟩,⟨Z541,Z1586,(R (R Z2616 u59 59) u179 179),(R Z4018 u20 20)⟩,⟨Z797,(R u37 Z1873 37),(R u57 Z3106 57),(R Z4100 u126 126)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2053 120),Z3505,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1110 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3613⟩,⟨(R u79 Z343 79),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u79 Z2426 79),Z3924⟩,⟨Z576,(R Z1653 u92 92),(R u37 (R u21 Z2716 21) 37),(R Z4043 u90 90)⟩,⟨Z822,(R u37 Z1911 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z4143 u114 114)⟩⟩,⟨⟨Z88,Z1180,Z2276,Z3703⟩,⟨(R u65 Z434 65),Z1504,Z2475,(R Z3984 u90 90)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1728 36),(R Z2827 u56 56),(R Z4063 u126 126)⟩,⟨Z936,(R u37 Z1970 37),Z3323,(R Z4166 u124 124)⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1223 120),(R (R Z2354 u14 14) u42 42),Z3813⟩,⟨Z512,Z1560,Z2560,Z4004⟩,⟨(R u79 Z762 79),Z1811,(R u120 Z2907 120),Z4086⟩,⟨Z1018,(R u36 Z2016 36),Z3428,Z1018⟩⟩,⟨⟨Z181,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2404 u15 15),Z3902⟩,⟨(R u79 Z545 79),(R u79 Z1591 79),Z2630,(R Z4024 u20 20)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1882 37),(R u57 Z3118 57),(R Z4125 u114 114)⟩,⟨(R u85 Z1068 85),(R u57 Z2080 57),Z3521,(R u85 Z1068 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
