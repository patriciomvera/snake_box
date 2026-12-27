import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (lf 155655) (lf 34638307581975) (lf 9445746396616225063072) (lf 3178833)) (node (lf 7674638256168252850316) (lf 4228358177) (lf 132507057823949) (lf 131955757547606)) (node (lf 12819062927) (lf 7449731087) (lf 2023651) (lf 12819062927)) (node (lf 3288703013) (lf 6241869907) (lf 9445881521099734106334) (lf 3288703013))) (node (node (lf 13221568645) (lf 8254906427) (lf 56631493189671) (lf 3309933)) (node (lf 3556941829) (lf 6912925767) (lf 69826438291535) (lf 139654889193596)) (node (lf 10805813393) (lf 6510223437) (lf 16712130791) (lf 10805813393)) (node (lf 4228243495) (lf 139103322218715) (lf 1157564759124410608) (lf 4228243495))) (node (node (lf 13355901063) (lf 8389107765) (lf 62129454243941) (lf 123155772080156)) (node (lf 12282159239) (lf 57179973926920) (lf 1974385) (lf 12282159239)) (node (lf 99517413499013) (lf 1080987069898670284) (lf 8523833403) (lf 99517413499013)) (node (lf 3288702993) (lf 12913153249393756520526) (lf 3277077) (lf 3288702993))) (node (node (lf 918828892453707908) (lf 1135011022429913260) (lf 136905372803301) (lf 123157516910646)) (node (lf 120407060603027) (lf 14832771277) (lf 9445818464107209818288) (lf 120407060603027)) (node (lf 1035927981531652230) (lf 119311441748167) (lf 9445872513900345131228) (lf 1035927981531652230)) (node (lf 12282405043) (lf 14967038159) (lf 3309867) (lf 12282405043)))) (node (node (node (lf 1204359) (lf 34088551759894) (lf 15436906723) (lf 3342675)) (node (lf 5570207763) (lf 4161241120) (lf 132507057627309) (lf 126458870415456)) (node (lf 999887088542466190) (lf 14966972615) (lf 2056403) (lf 999887088542466190)) (node (lf 7315234853) (lf 6376087579) (lf 9445881518900173848766) (lf 7315234853))) (node (node (lf 13221798021) (lf 12819325107) (lf 468430992672604198) (lf 3260783)) (node (lf 98966046916740) (lf 56630687883271) (lf 13503584176538181550126) (lf 98966046916740)) (node (lf 1351717) (lf 7584096337) (lf 17114783927) (lf 1351717)) (node (lf 7449600047) (lf 123709890863261) (lf 1157563659344281824) (lf 7449600047))) (node (node (lf 73735) (lf 68723570810925) (lf 7584161895) (lf 138548935098396)) (node (lf 1543675913) (lf 1695949) (lf 62129722695729) (lf 1543675913)) (node (lf 56628003266567) (lf 5839151123) (lf 17114816731) (lf 56628003266567)) (node (lf 11879702673) (lf 140202833862875) (lf 3195173) (lf 11879702673))) (node (node (lf 96216999387271) (lf 4228309039) (lf 1941613) (lf 138550679928886)) (node (lf 51131384569877) (lf 15906480325) (lf 1007699) (lf 51131384569877)) (node (lf 1351817) (lf 9076798002144061571270) (lf 9335178535360133824700) (lf 1351817)) (node (lf 12282388627) (lf 53332690051153) (lf 3277117) (lf 12282388627)))) (node (node (node (lf 2483101701) (lf 1499317) (lf 486445941139456036) (lf 3293533)) (node (lf 12013723795) (lf 5167947781) (lf 139104127393965) (lf 126459138850916)) (node (lf 999903581216882830) (lf 14966972559) (lf 1728691) (lf 999903581216882830)) (node (lf 15906218149) (lf 53332555816989) (lf 141304359002337) (lf 15906218149))) (node (node (lf 4764803079) (lf 9224227824150620029082) (lf 131407143297191) (lf 3187075)) (node (lf 3691175943) (lf 127008023044231) (lf 140203907735759) (lf 3691175943)) (node (lf 1315079681447600132) (lf 101553901350691461298487312) (lf 2039929) (lf 1315079681447600132)) (node (lf 16040468655) (lf 1826911) (lf 3227907) (lf 16040468655))) (node (node (lf 9731907719) (lf 103916399665309) (lf 8121032805) (lf 117659824472116)) (node (lf 1476558856) (lf 1679437) (lf 508967238012370992) (lf 1476558856)) (node (lf 1324114369164140550) (lf 14698569875) (lf 68727731888189) (lf 1324114369164140550)) (node (lf 16174686381) (lf 15101321431) (lf 3211559) (lf 16174686381))) (node (node (lf 11745222791) (lf 69823216672815) (lf 68727060930637) (lf 1867876)) (node (lf 8117414157133615939732) (lf 8707854109071898083468) (lf 679987) (lf 8117414157133615939732)) (node (lf 385069) (lf 9076798002144061472918) (lf 69827243532351) (lf 385069)) (node (lf 33538661834789) (lf 123710025179345) (lf 3342661) (lf 33538661834789)))) (node (node (node (lf 4630683653) (lf 1531963) (lf 8707908163813707907236) (lf 3293535)) (node (lf 1946329107) (lf 13691822212) (lf 69826572574823) (lf 139653412798566)) (node (lf 270353) (lf 6510223439) (lf 16980549861) (lf 270353)) (node (lf 1433647) (lf 68725987057693) (lf 141304224751857) (lf 1433647))) (node (node (lf 11208302727) (lf 8389107771) (lf 9076843046387410583718) (lf 1179664)) (node (lf 47832446984199) (lf 5436399625) (lf 140203773452463) (lf 47832446984199)) (node (lf 15369347237) (lf 132506252353741) (lf 8523849851) (lf 15369347237)) (node (lf 16040452239) (lf 69825498701911) (lf 3326211) (lf 16040452239))) (node (node (lf 95117487743109) (lf 139100905971885) (lf 15638257893) (lf 138550545711156)) (node (lf 1270064576834273307) (lf 6241755205) (lf 132507057856721) (lf 1270064576834273307)) (node (lf 15503646887) (lf 51682885648454) (lf 68727664771132) (lf 15503646887)) (node (lf 3959857203) (lf 140202699612375) (lf 3162411) (lf 3959857203))) (node (node (lf 114908697059469) (lf 12819292335) (lf 13429734148748914294828) (lf 2064508)) (node (lf 12819112087) (lf 6375989319) (lf 2007267) (lf 12819112087)) (node (lf 1532077) (lf 16644776150) (lf 69827176415294) (lf 1532077)) (node (lf 32988905898004) (lf 8302034753247350751392) (lf 3244363) (lf 32988905898004))))) (node (node (node (node (lf 141838207991812) (lf 34088551858214) (lf 1859683) (lf 3293521)) (node (lf 7674638256168252850312) (lf 4228259873) (lf 132507057823917) (lf 138552827412566)) (node (lf 14966546575) (lf 4058707078566841466894) (lf 2023635) (lf 14966546575)) (node (lf 4094042157) (lf 8255152219) (lf 9445881521099734106302) (lf 4094042157))) (node (node (lf 13221601413) (lf 4501284810151336230938) (lf 61029808136231) (lf 3342701)) (node (lf 10182836931262867980292) (lf 5839052807) (lf 69826438291503) (lf 10182836931262867980292)) (node (lf 15100813469) (lf 7583965261) (lf 16712130775) (lf 15100813469)) (node (lf 3154436111) (lf 123709890977949) (lf 1157564759124410592) (lf 3154436111))) (node (node (lf 13356032135) (lf 4094009373) (lf 66527500755045) (lf 125354795368476)) (node (lf 14429642887) (lf 57179973910536) (lf 62129856946257) (lf 14429642887)) (node (lf 125906229502117) (lf 1080978823360118928) (lf 17114833147) (lf 125906229502117)) (node (lf 7583703085) (lf 12913288357932669026382) (lf 3277079) (lf 7583703085))) (node (node (lf 1216014781417381894) (lf 1564735) (lf 16175145189) (lf 125356540198966)) (node (lf 1286173) (lf 15906513101) (lf 9445818464106941382832) (lf 1286173)) (node (lf 1368229) (lf 122610110881991) (lf 9445872513900345131196) (lf 1368229)) (node (lf 12550840499) (lf 17114587351) (lf 3326251) (lf 12550840499)))) (node (node (node (lf 9798992004) (lf 12819292327) (lf 1876069) (lf 3178845)) (node (lf 5570224147) (lf 4161142816) (lf 139104127590605) (lf 131956428636256)) (node (lf 999903581619568790) (lf 16040714439) (lf 2056371) (lf 999903581619568790)) (node (lf 7315365933) (lf 9224371956933029675162) (lf 9408965512754617893054) (lf 7315365933))) (node (node (lf 7231862348606289805445) (lf 12819325083) (lf 495453140528185382) (lf 3285391)) (node (lf 1237015) (lf 12027736550504854511622) (lf 140203907735783) (lf 1237015)) (node (lf 55528894341157) (lf 6510223377) (lf 16577781975) (lf 55528894341157)) (node (lf 4058562945784431820814) (lf 139103322218653) (lf 3162371) (lf 4058562945784431820814))) (node (node (lf 1140924421) (lf 68723570810909) (lf 8121032807) (lf 139648446742556)) (node (lf 2214780937) (lf 1794253) (lf 62129722499121) (lf 2214780937)) (node (lf 56628540137479) (lf 1522266157846519826) (lf 17114816699) (lf 56628540137479)) (node (lf 16174686383) (lf 15101321435) (lf 3227941) (lf 16174686383))) (node (node (lf 113809185431687) (lf 8523341879) (lf 68727060930661) (lf 139650191573046)) (node (lf 86322065875085) (lf 13758931085) (lf 1007667) (lf 86322065875085)) (node (lf 1908913) (lf 8191327264458147414166) (lf 9445872510601273245884) (lf 1908913)) (node (lf 12550824083) (lf 53332622934048) (lf 3350935) (lf 12550824083)))) (node (node (node (lf 4630585349) (lf 2039991) (lf 468429893160960036) (lf 3211615)) (node (lf 12013756563) (lf 6778560517) (lf 1080994217999302828) (lf 131956831289446)) (node (lf 1318945) (lf 16040714383) (lf 9224480056518695862450) (lf 1318945)) (node (lf 15906349229) (lf 68725718605853) (lf 141304358969585) (lf 15906349229))) (node (node (lf 2617434119) (lf 1548349) (lf 9076870068535266394310) (lf 3219847)) (node (lf 5838659591) (lf 117661570228358) (lf 140203907735727) (lf 5838659591)) (node (lf 1315106069726666756) (lf 132506252353743) (lf 17249018073) (lf 1315106069726666756)) (node (lf 12819226791) (lf 53332690034775) (lf 3252619) (lf 12819226791))) (node (node (lf 9731907717) (lf 139100906021045) (lf 8121098345) (lf 123157382692916)) (node (lf 2147663880) (lf 5436448837) (lf 508966138500743216) (lf 2147663880)) (node (lf 11745419399) (lf 1761367) (lf 68726792364093) (lf 11745419399)) (node (lf 16174686353) (lf 140202833862863) (lf 3227943) (lf 16174686353))) (node (node (lf 927837190414786694) (lf 12819325111) (lf 68727060930605) (lf 1884262)) (node (lf 8117414157133615939724) (lf 5436465223) (lf 67076786634802) (lf 8117414157133615939724)) (node (lf 483373) (lf 9076798001593970114710) (lf 69826438225983) (lf 483373)) (node (lf 32988906012708) (lf 141302345490649) (lf 3293511) (lf 32988906012708)))) (node (node (node (lf 4630814725) (lf 4228358203) (lf 9003056068993060733092) (lf 3318163)) (node (lf 3556941843) (lf 1630279) (lf 62129856897103) (lf 138554572243056)) (node (lf 6509830161) (lf 7583965263) (lf 16980549813) (lf 6509830161)) (node (lf 3288719399) (lf 68725718491165) (lf 141304224751841) (lf 3288719399))) (node (node (lf 13355786375) (lf 68723570860085) (lf 9076870068535266164902) (lf 126453501706256)) (node (lf 10256777044238822162438) (lf 7047012361) (lf 1144046262788341934) (lf 10256777044238822162438)) (node (lf 12148056197) (lf 123709085556881) (lf 8389615707) (lf 12148056197)) (node (lf 8781505959783715618958) (lf 69825498701903) (lf 3350935) (lf 8781505959783715618958))) (node (node (lf 95118293082253) (lf 139100905971869) (lf 136905372803303) (lf 139650057355316)) (node (lf 10537361555) (lf 7315497029) (lf 141303419347153) (lf 10537361555)) (node (lf 15503515783) (lf 51682885648406) (lf 68726725247036) (lf 15503515783)) (node (lf 3557187603) (lf 14967070935) (lf 3195179) (lf 3557187603))) (node (node (lf 6493974569610265067656) (lf 140200551833775) (lf 13429788193594314162220) (lf 2080894)) (node (lf 14966595735) (lf 7449731143) (lf 2007251) (lf 14966595735)) (node (lf 1532079) (lf 16644833497) (lf 69826371108926) (lf 1532079)) (node (lf 9002857884217955877012) (lf 9445746397716005191840) (lf 3260747) (lf 9002857884217955877012))))) (node (node (node (node (lf 1106053) (lf 34088551858198) (lf 6913040483) (lf 3162451)) (node (lf 7674638256168252833928) (lf 4094042145) (lf 139104396091597) (lf 139652339056726)) (node (lf 14966841499) (lf 14027448519) (lf 2023603) (lf 14966841499)) (node (lf 7315267629) (lf 6376087635) (lf 9445881521099733975230) (lf 7315267629))) (node (node (lf 11074183301) (lf 12819341499) (lf 495453140528414790) (lf 3211631)) (node (lf 99516339626131) (lf 6912794631) (lf 13503521126143398363182) (lf 99516339626131)) (node (lf 15100813457) (lf 62128917192781) (lf 17114783975) (lf 15100813457)) (node (lf 7449468967) (lf 139103053766813) (lf 1157564759124345056) (lf 7449468967))) (node (node (lf 7305658333200028598407) (lf 8389107757) (lf 7047274597) (lf 126454307012636)) (node (lf 14429905047) (lf 745549) (lf 62129856946225) (lf 14429905047)) (node (lf 1368103) (lf 1728595) (lf 16980599003) (lf 1368103)) (node (lf 7583703057) (lf 12913288357382577635406) (lf 3195163) (lf 7583703057))) (node (node (lf 1216014783430647814) (lf 4228341815) (lf 16712016101) (lf 126456051843126)) (node (lf 33537319477275) (lf 14027432077) (lf 9445818463007429755056) (lf 33537319477275)) (node (lf 1450151) (lf 119311441649815) (lf 9445872513900345000124) (lf 1450151)) (node (lf 12148170899) (lf 17114587343) (lf 3178801) (lf 12148170899)))) (node (node (node (lf 1089541) (lf 12819292311) (lf 59930162274341) (lf 3244381)) (node (lf 3025491222364862709779) (lf 4026925088) (lf 139104127590573) (lf 138553498501216)) (node (lf 999903581619568782) (lf 13893165199) (lf 1859795) (lf 999903581619568782)) (node (lf 12685025453) (lf 1810525) (lf 141304359002361) (lf 12685025453))) (node (node (lf 1543577607) (lf 12550824091) (lf 128108608413863) (lf 3342703)) (node (lf 3691175955) (lf 127008023109831) (lf 132507192058063) (lf 3691175955)) (node (lf 55528357404677) (lf 7583965201) (lf 16577781943) (lf 55528357404677)) (node (lf 11879702695) (lf 139103053652125) (lf 3187075) (lf 11879702695))) (node (node (lf 73733) (lf 68723570745373) (lf 66528037642341) (lf 100067638165556)) (node (lf 2214764553) (lf 1794255) (lf 508967238281003088) (lf 2214764553)) (node (lf 1324087980348203014) (lf 14698602707) (lf 16846119099) (lf 1324087980348203014)) (node (lf 132503030849681) (lf 123710025162959) (lf 3309861) (lf 132503030849681))) (node (node (lf 11745239183) (lf 8523341871) (lf 62129722662989) (lf 1753174)) (node (lf 6936696433977169445004) (lf 15906611405) (lf 811091) (lf 6936696433977169445004)) (node (lf 1908873) (lf 9076798002144061571222) (lf 2089087) (lf 1908873)) (node (lf 837769598330101906) (lf 53332622835744) (lf 3227973) (lf 837769598330101906)))) (node (node (node (lf 1409392645) (lf 2039989) (lf 9003074085041039229124) (lf 3244383)) (node (lf 7748434236364146507923) (lf 1459221259950268420) (lf 1135039063399170220) (lf 136354877866086)) (node (lf 270365) (lf 8781650092566125265038) (lf 16980582645) (lf 270365)) (node (lf 15906218125) (lf 68725987057741) (lf 141304358969569) (lf 15906218125))) (node (node (lf 4764917767) (lf 4094124085) (lf 9076870068535266394278) (lf 85771570872336)) (node (lf 5838921751) (lf 126457663250566) (lf 132507191861423) (lf 5838921751)) (node (lf 12148121765) (lf 123709085573265) (lf 9445854497302812360920) (lf 12148121765)) (node (lf 16040452263) (lf 69825498701915) (lf 3260675) (lf 16040452263))) (node (node (lf 1155085) (lf 139100906021021) (lf 132506789404901) (lf 126455917625396)) (node (lf 2147647496) (lf 6241787981) (lf 141303419363565) (lf 2147647496)) (node (lf 15503581351) (lf 52232641470535) (lf 68727664902236) (lf 15503581351)) (node (lf 1466419) (lf 15101321423) (lf 3309863) (lf 1466419))) (node (node (lf 2951623176328392572936) (lf 140200551866551) (lf 68726792429645) (lf 1966192)) (node (lf 8117414157133615890572) (lf 6376005711) (lf 2023669) (lf 8117414157133615890572)) (node (lf 163831125229612) (lf 136904298930391) (lf 69827176546398) (lf 163831125229612)) (node (lf 32988906012692) (lf 141302345441489) (lf 3162443) (lf 32988906012692)))) (node (node (node (lf 9463472261) (lf 4094124083) (lf 9003074085041038983332) (lf 3342687)) (node (lf 1946329093) (lf 5839118407) (lf 69826572574799) (lf 139654083887216)) (node (lf 794657) (lf 62128917192783) (lf 16443547829) (lf 794657)) (node (lf 4228259887) (lf 12839366271999406604316) (lf 141304224686305) (lf 4228259887))) (node (node (lf 13355835527) (lf 4094074925) (lf 9076870067985174806694) (lf 1277980)) (node (lf 12282159251) (lf 57179973926980) (lf 1080995317645164718) (lf 12282159251)) (node (lf 15369412773) (lf 132505178579089) (lf 8389615675) (lf 15369412773)) (node (lf 1450033) (lf 69825364451415) (lf 3244303) (lf 1450033))) (node (node (lf 112710479126669) (lf 139100905906333) (lf 16175145191) (lf 1490998)) (node (lf 12550643867) (lf 7315628109) (lf 9445818464107210014928) (lf 12550643867)) (node (lf 127005875364007) (lf 47834259308566) (lf 141304224522429) (lf 127005875364007)) (node (lf 3959873587) (lf 17114587355) (lf 3244331) (lf 3959873587))) (node (node (lf 7674566190327676371080) (lf 17114325175) (lf 13429788191944442740780) (lf 123159664394326)) (node (lf 10403111055) (lf 5302181903) (lf 2007219) (lf 10403111055)) (node (lf 12483674284) (lf 1794139) (lf 141304358985967) (lf 12483674284)) (node (lf 1499191) (lf 9445746397716005126304) (lf 3293515) (lf 1499191))))) (node (node (node (node (lf 1204357) (lf 30239925518358) (lf 15504023779) (lf 3277139)) (node (lf 1543675923) (lf 4161241136) (lf 139104396091565) (lf 125359358771296)) (node (lf 14966841487) (lf 16040730831) (lf 2056419) (lf 14966841487)) (node (lf 4094009381) (lf 8255168603) (lf 9445881521099197104318) (lf 4094009381))) (node (node (lf 13221666949) (lf 12685107355) (lf 495453140528414758) (lf 3244399)) (node (lf 99516339626117) (lf 56630687948871) (lf 13503584177088541343790) (lf 99516339626117)) (node (lf 123705863938193) (lf 53331750395921) (lf 17114783959) (lf 123705863938193)) (node (lf 4228243471) (lf 139103322218701) (lf 1157564758855909600) (lf 4228243471))) (node (node (lf 1122313) (lf 8389107741) (lf 66528037642343) (lf 131951865233436)) (node (lf 2214780949) (lf 181425459019852) (lf 62129856913457) (lf 2214780949)) (node (lf 56628540203047) (lf 6107619411) (lf 16980598971) (lf 56628540203047)) (node (lf 11216124826914795126800) (lf 123710025195735) (lf 3178789) (lf 11216124826914795126800))) (node (node (lf 9731956871) (lf 8523341883) (lf 16712081641) (lf 131953610063926)) (node (lf 51129505521685) (lf 14832738501) (lf 1007715) (lf 51129505521685)) (node (lf 1368201) (lf 118211661586583) (lf 9445872513899808129212) (lf 1368201)) (node (lf 12550856883) (lf 1843297) (lf 3211569) (lf 12550856883)))) (node (node (node (lf 1409359877) (lf 9076653868811560468630) (lf 486445941139456068) (lf 3277149)) (node (lf 10403094675) (lf 6778626117) (lf 130307497500845) (lf 139653010145376)) (node (lf 999903581619536014) (lf 16040845519) (lf 1859763) (lf 999903581619536014)) (node (lf 15906250925) (lf 68725987057755) (lf 141304359002353) (lf 15906250925))) (node (node (lf 2617319431) (lf 16845856923) (lf 127008828350631) (lf 3252619)) (node (lf 5838659603) (lf 118211393151111) (lf 132507192058031) (lf 5838659603)) (node (lf 55528894275589) (lf 62128917192721) (lf 16577650871) (lf 55528894275589)) (node (lf 12819243183) (lf 1008927827197264028) (lf 3195139) (lf 12819243183))) (node (node (lf 139273) (lf 95509714816837451367415836) (lf 7584161893) (lf 1474612)) (node (lf 2147663892) (lf 14631420108) (lf 508967238281003056) (lf 2147663892)) (node (lf 1324114368627269638) (lf 14430134419) (lf 2072701) (lf 1324114368627269638)) (node (lf 11879686289) (lf 140202833862871) (lf 3326245) (lf 11879686289))) (node (node (lf 13892722831) (lf 69823216705591) (lf 62129722662957) (lf 1835104)) (node (lf 8117288054694580748428) (lf 15906480269) (lf 811059) (lf 8117288054694580748428)) (node (lf 1044931881714614408) (lf 9076770979996205891734) (lf 69827243663423) (lf 1044931881714614408)) (node (lf 1482805) (lf 53332488618016) (lf 3293509) (lf 1482805)))) (node (node (node (lf 2483200005) (lf 16644489396) (lf 9003074085041039229092) (lf 3277151)) (node (lf 1220629) (lf 125907840311429) (lf 1957999) (lf 138553901154406)) (node (lf 6509830173) (lf 1712209) (lf 16712114405) (lf 6509830173)) (node (lf 8707709976289488437388) (lf 53332555702301) (lf 141304358904033) (lf 8707709976289488437388))) (node (node (lf 4765048839) (lf 4094124061) (lf 8781695141208057757862) (lf 98965710602256)) (node (lf 47832446984211) (lf 5436399685) (lf 140203773452495) (lf 47832446984211)) (node (lf 11611185285) (lf 132505178595473) (lf 2056315) (lf 11611185285)) (node (lf 16040583343) (lf 53332690001999) (lf 3293443) (lf 16040583343))) (node (node (lf 86321394720901) (lf 103915996946589) (lf 136904835916005) (lf 131953475846196)) (node (lf 1270064574820999186) (lf 7315529805) (lf 132507191877809) (lf 1270064574820999186)) (node (lf 12282290311) (lf 52232641372183) (lf 68727664902204) (lf 12282290311)) (node (lf 3691421747) (lf 17114603743) (lf 3326247) (lf 3691421747))) (node (node (lf 2951695242168969035784) (lf 17114325179) (lf 68726792233005) (lf 2031736)) (node (lf 10805797015) (lf 7449747535) (lf 2056437) (lf 10805797015)) (node (lf 1433773) (lf 15034163414) (lf 69827176546366) (lf 1433773)) (node (lf 29140413874196) (lf 9445746397716005191888) (lf 3195211) (lf 29140413874196)))) (node (node (node (lf 10000343173) (lf 8254890043) (lf 1892455) (lf 3178861)) (node (lf 3557007381) (lf 6912860231) (lf 69826572574767) (lf 139654620758136)) (node (lf 6509830161) (lf 53331750412305) (lf 17114800375) (lf 6509830161)) (node (lf 7449485359) (lf 12839492372788972978204) (lf 141303956250849) (lf 7449485359))) (node (node (lf 11208417415) (lf 4094074909) (lf 1908841) (lf 117658213859356)) (node (lf 14429642899) (lf 57179302821896) (lf 1144046262788145326) (lf 14429642899)) (node (lf 15369281669) (lf 132506252353681) (lf 8523833435) (lf 15369281669)) (node (lf 7583703087) (lf 69825364418639) (lf 3326223) (lf 7583703087))) (node (node (lf 95118293049477) (lf 851282596235411612) (lf 16712016103) (lf 117659958689846)) (node (lf 14698127515) (lf 14027432133) (lf 9445818464107210014896) (lf 14698127515)) (node (lf 127005338427527) (lf 51682885550102) (lf 139104127525053) (lf 127005338427527)) (node (lf 3691405331) (lf 140202699579599) (lf 3260715) (lf 3691405331))) (node (node (lf 7674638247921714299016) (lf 17114325167) (lf 139104396091621) (lf 126458199326806)) (node (lf 14966546583) (lf 7449862223) (lf 2056439) (lf 14966546583)) (node (lf 1417261) (lf 6376104027) (lf 141304358953199) (lf 1417261)) (node (lf 34638307680295) (lf 9445746397715736690848) (lf 3342667) (lf 34638307680295))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15e2351c2a106b1 0x13a42bc46a58a72 0x15ac27b85668d4f 0x149c1ef83688acf) (w 0x106427c841c8ad7 0x10762e381328833 0x1aa600185ab0b5a 0x1416282850f0869)) (q (w 0x15da355c0b5019d 0x14242c046ad8932 0x13c06946af8a06 0x1ace27582048d63) (w 0x1ad61ea83cb059d 0x81235bc4f106b5 0x150c2b046b983ae 0x1af6293836c8d77))) (q (q (w 0xdae1b5850306e1 0xdc611f809f03e9 0x1aee28a858d0d75 0x19d433c847f0ce1) (w 0x1b0620284248d7f 0x1592361c6330bed 0x145429a46c58a86 0x1b2613f817c8d8f)) (q (w 0x1342365c58d0a69 0x13b41ac46cd888e 0x1b4629c85748d9f 0xd64369c4e90ae9) (w 0x1b5e29c85768dab 0x15e236cc5430ac5 0x1b7629c86db84d6 0x1b1236fc15b0089)))) (q (q (q (w 0x18cc2e246e18b22 0x1b8e0eb81f68b8b 0x68e0d381a30405 0x69e1c684690ad1) (w 0x193a372c5150ced 0x186c2fe46e78a36 0x1ba60ba82c70bc2 0xbf617e83010da9)) (q (w 0xc061c682330ac9 0x178e0ba85bb0bc5 0x1bae12d851b0ac9 0x1592376c4990af5) (w 0x12142b346ef89f6 0x252379c3ad0de3 0x5f237ac1e901b6 0x14fc2bc427584ea))) (q (q (w 0x1be62a2838a8def 0x1baa2f0c5e102e9 0x13f42b046fb8756 0xd44070838a8dfb) (w 0xe64125855881c3 0x1bfe29c85588497 0x80a380c26b0515 0x90437f470384d6)) (q (w 0x15362a685128e0b 0x1562383c32907d9 0x1b0c31247098482 0x1c36252870b858e) (w 0x13ac36d470f84da 0x1c4e0eb82028e23 0x16c238ac5430b01 0x1c5e00185dd0c5e))))) (q (q (q (q (w 0x105420d81910929 0x94c12c817c8323 0x1c660eb81f284a7 0xe2a38dc3b906b1) (w 0x105a38ec0df074a 0x9ac389471f8916 0x1c8e27782028e43 0x95612a825d02f9)) (q (w 0x1c96248802705e1 0x144a2dcc5bb0b71 0x5e42d281ed0a92 0xd3414c8007092a) (w 0x16ee10a82cf0322 0x144a393c4690aa9 0x14e42aa472983ce 0x1cb60a287208e57))) (q (q (w 0x1c4a397c5450a25 0x4741f5473184c6 0x1cd612081f48e67 0xca41f7473783ae) (w 0xb3a39dc11d0e73 0x138c26f83050912 0x1cfe05a82088e7b 0x1d06271818f09b9)) (q (w 0x14d23a1c3630b01 0x16242c1836309ee 0x1d1e08e82888e8b 0x85432787498482) (w 0x1d363a282630e97 0x19443a7c2410511 0x16241318215023a 0x10c3a682b30612)))) (q (q (q (w 0x1d3c39f864c8e9b 0x82c10a811d0c9b 0xacc184858904c6 0x1d341a98043028a) (w 0x1d3609080828e7f 0x148421684310e7d 0x1d460ac865c8e7f 0x1d4e2c483090565)) (q (w 0xa323aac54b02f9 0x2d41af47578482 0xee408e87068eb3 0x1d7626285568eb7) (w 0x193a3afc1d7040d 0x56410a865d0e42 0x1cfc33d8761828a 0x1d8e05580d28e7f))) (q (q (w 0xa3b2c31707dd 0x10522d8c5b30b62 0x37408545b38a2e 0x1da61a6854c8ecf) (w 0x15523b5c5e30c59 0x5540be476d85b6 0x1c5e38b81748edf 0x5d23b8c4eb03e9)) (q (w 0x139c20745dd8bba 0x17e62fc82c68ee7 0x1dd612b825102f9 0x1a6e2c685930d35) (w 0x1a6c35085990d39 0x150c3a185348d37 0x123c20b47438a2a 0x152c0b182cf02fa)))))) (q (q (q (q (q (w 0xd8c0d985810a92 0x6ce28b85350e8a 0x105c20d82e90b75 0x2120b1c51702c6) (w 0xe3439d45bb8242 0x1de608e83ee8eef 0x1c02049c09303d9 0x374118477b838a)) (q (w 0x1df624684168463 0xa3bfc4eb0af1 0xd722d5c5ad0b56 0x2ac1af45ad816a) (w 0x15241ee858a8f03 0x1e1606f82ce8f07 0x3523c3c5430b05 0x1c0c33d4789809a))) (q (q (w 0x193c3a1878b83ae 0x5141f3865d06ee 0x8540ac85350862 0x1e3628a842d0a42) (w 0x19ec0a287210cb9 0x564327878d0b1a 0x13c4103478d842a 0x1e4605a878f86ba)) (q (w 0x3523c9c27d0b15 0x1e443a847958142 0x1e2a3a8c1450536 0xf9c0b1478b8b26) (w 0x58e0a2865d0f16 0x14dc1f187310b15 0x19b433d82410aae 0x58c338846b0ec2)))) (q (q (q (w 0x56432e878b0cea 0x1cfc3a8866d055a 0x51429086790c9e 0x1e342178431085a) (w 0x7141464163842a 0x7d427585588e63 0x75c04f87348e7f 0x1d4613b858a8e6b)) (q (w 0x8be117822d0a25 0x1d8623982490aad 0x1b0e16386c30c25 0x89c130478b878a) (w 0x9862a58750844f 0x19f22a5c7450ea5 0x18da3a2c6610f22 0xff4041838d0e12))) (q (q (w 0x18de32681130232 0x193631b87130ca1 0x98c32686370cbd 0xc24182830d0b12) (w 0x19e414d87450566 0x10c0a285370a86 0xc241eb85808613 0x58c0b2821502ce)) (q (w 0x19f231bc4310a42 0xec431b86610eb2 0x59414d83090b02 0x10c40b18167042a) (w 0x9042ab41678a42 0x1a34343846b0613 0x1cf41ba868b0ca6 0x15243aa81b30a6a))))) (q (q (q (q (w 0xf8c2c084f70a6e 0x5540b382ad0e86 0x10b42908165042a 0x5960b18431085e) (w 0x14840b2820b0a95 0x19ec218842d0086 0x42c186878482cb 0x105a0b3c6b5021e)) (q (w 0x45435541b385d2 0x10b60b1866e8417 0x10be12381150519 0x59433d85950859) (w 0x10b6156837682cb 0xd742a5c4ed0849 0x193603680828c6f 0x10e2328c4990ae9))) (q (q (w 0x1a1e2908457080e 0xda2346c05b01e9 0x161235ac34d078e 0xc2c25f470987ae) (w 0x128425186e88e87 0x1d4627684288e8b 0x10923a9c4070869 0xea4200478d89ce)) (q (w 0xf1c1d183fa8f2f 0x1e6e23585568f33 0xd723cec29b0879 0xa841af47518ea2) (w 0x1e8623f85628f3f 0x1e8e33a84990ce5 0xd723d2c2a10d01 0xec21c47a78542)))) (q (q (q (w 0x1ea628385828077 0xa030c2ef00c1 0xf3c1b545b98b72 0x1eb6150842a8f57) (w 0x9d23d7c06d021d 0x1014213427584f6 0x1ec624c84ce84f7 0x10a23d9c32d09a5)) (q (w 0x1ede15087b5880a 0x1d523dcc4070865 0x1eee2c485850966 0x149425582610d92) (w 0x5f413b85848f7b 0x13fc2c447bf8eaa 0x8b404945878b0e 0x8b628c871e8127))) (q (q (w 0x1eda2c4c5190ef9 0x48c0b3471f888a 0xbf61df82fc82cf 0xa2dbc5b70005) (w 0x16d400145af8b5e 0x16d62ec81748007 0x5d22ecc5db02e9 0x17d416341758bbe)) (q (w 0x177e2fb82c68bb7 0xb1a2fac5fb058d 0x17fc16345f78bfa 0x17ee303834a858f) (w 0xd2a2fec6090695 0x18c42da434b8c0a 0x176e31885da8b6b 0x17221a5c6310695))))))) (q (q (q (q (q (q (w 0x18cc2d745c98c66 0x176631985d88b5f 0x172a2efc6330bbd 0x18bc2e945cb8c5e) (w 0x17b631785ec8ba7 0xa2ffc62b0c51 0x18ac0ba40038c56 0x17d631585f482eb)) (q (w 0x17ca2f7c61b0bdd 0x186c30145f38c36 0x181630d86108c07 0x16da303c61b0c31) (w 0x186c2fb45b78c36 0x16fe2f585be8bef 0x175a2e7c5eb0b9d 0x76438b45d78bd6))) (q (q (w 0x14b421c45eb83b6 0x7d2308c1590c13 0x11ac3d9461983ae 0xa8c2d8461b838a) (w 0x18a61ad835f0692 0x19c2315c1c50515 0x113433a462f88a2 0xca416146318ce2)) (q (w 0x1df62a185848c67 0x1bda3d9c0ad0b61 0xc9416346f7876a 0x11b4163431d863a) (w 0x15be2b784f28f6f 0x134a3e0c46d0999 0x8c20d3c3ef034e 0xd3438e423183c6)))) (q (q (q (w 0x2521edc54507b6 0x36c0f2834f017e 0xc2e14095814a 0x77c10240bb8176) (w 0x1df22e1c0ad03cb 0x13c4102471d8a4e 0x93c0ba85e88f87 0xe00185c0849f)) (q (w 0x16da176c2ed0ac9 0x126421245c18132 0x15c04245e9880a 0x1f1e27582028f8b) (w 0x1f26033805b00f5 0x1e6a3d9c0b10f65 0x19e433887cb8a72 0x1f3e0ee84f28f9b))) (q (q (w 0x162a3e8c53d0ab1 0x30c00547d38a4e 0x67c2bb47d5817e 0xa6c16047d7833a) (w 0x66c3e387d68fb3 0x176c30047c7833a 0x11ee0c2847a8fb7 0x1df23eec58f0e29)) (q (w 0x66c10447df84fa 0x60c2ad47e1833a 0x1f4611c87d08fc7 0x10a2001c0030145) (w 0x66c13d40a3806a 0x101420847e5833e 0xbe417f84248fcf 0x28e01980a28fd3))))) (q (q (q (q (w 0x138a3f5c4ef0409 0x101420747ed8956 0x7ec28585648fdf 0x1fce2f186228fe3) (w 0x15042bc447b88f6 0xb7420747f584ce 0x1fc628d87f08fef 0x15d23fcc4050145)) (q (w 0x1fee1dd83ed05ee 0x155a3fec2670511 0x6143f147738ee6 0x1ffe28d86788fc7) (w 0x83a400c2630af1 0xec41b54803818a 0xeec2bc48058536 0x20262a08576900f))) (q (q (w 0x964405c4870db1 0xcdc04042598a36 0x188423c480d80de 0x18b425246218bee) (w 0x1ff611c87fc901f 0xa22408c26d0515 0x162a409c23904ca 0x151c2b448158a0e)) (q (w 0x1c463888204902f 0x15d240cc293057d 0xa6c1b5481b892e 0x1c540db87be903b) (w 0x158a12cc2590e3a 0x207e0be8253090e 0x20862c085070865 0x17da411c27f0f75)))) (q (q (q (w 0x17e2412c3bb076a 0xf12413c3bb076a 0xf8c33d43c586fe 0x20ae2c686d89053) (w 0xdca416c32b07d9 0x10e2417c0ab0536 0x1c42418c3730a1a 0x6dc25e471184d6)) (q (w 0x20d638e87151067 0x2a415c2ed1055 0x1b40404837869e 0x160a41dc1cd1073) (w 0x1ea41ec4b304fe 0x164c29a483f80ce 0xc1c25f48418a3e 0x211602480d29087))) (q (q (w 0x103a423c7e50515 0xaaa424c28f08ea 0xaf2425c2bd0092 0x1fa41f6484d85f2) (w 0x212e42582c2909f 0x80a428c04702dd 0x81a429c269028e 0x16dc3d988558296)) (q (w 0x109242bc5e10bba 0x213c42cc2f705e6 0x216e31284a6909f 0x76041801d0101) (w 0xda20e0c1c10519 0x624098485d87b2 0x5960b284348263 0x217e28f856d0866)))))) (q (q (q (q (q (w 0x20b2430c30b0569 0x14a43c3482d8236 0x219623f856090c7 0xea433c46b0ee5) (w 0x120420c40398072 0x219e12088668077 0x105a434c48d0ad1 0x10d2435c4830286)) (q (w 0x105a436c43302c6 0x101c2d9486f880e 0x101c43645b388ae 0x16e2438c52108ae) (w 0x18a4439c0af0166 0xc0a43ac5f9058e 0x127414e82fd85fa 0x21de28f877c8607))) (q (q (w 0x3ee07d80ff01dd 0xe3c07fc3b307d5 0x21ee1ca873890f3 0x1f8e12287e30519) (w 0x21f628b84070a25 0x27c43fc115019d 0x220e08e80ce9103 0x161a3aec75d0aed)) (q (w 0x6e408748858966 0x222619f83fc910f 0x222e29284ab0b01 0x161a3e7c21f0f9d) (w 0x7d2446c4b107a6 0xf5c2c3488f847e 0x12c41f285869123 0x225629882169127)))) (q (q (q (w 0x20f21b8c1d706e1 0x13c06a483d8a86 0x21de2c68876912f 0xa2244cc5210a69) (w 0x9040f9489b84d6 0x227e24b8424913b 0x2286290845b0a69 0xffa451c4571131)) (q (w 0x1041b648a5824a 0x9ac35648a786d2 0x57c18784be9153 0x14d20afc4390866) (w 0x22ae29183750b3e 0xdbc1b584fb02be 0x10e401f83750f56 0x105a0afc5230562))) (q (q (w 0x48c1fd436f88fe 0x22a629c88a88f57 0x1612456c3b107ed 0x147c457c5811066) (w 0x1bbe28486ee9163 0x2192459c37b114d 0x142445348658a32 0x8fc30c48b589fe)) (q (w 0x22e608a8288916f 0x125245dc1af09c1 0x101c20d48bd832a 0x23061e386f8917f) (w 0xa1a3d0c5190f41 0x15241c548c384d6 0x17407948c58792 0xea409183f8918f))))) (q (q (q (q (w 0x232e13582049193 0x233e05a88cd83ae 0x1342452c3d71149 0x1252468c1c5065a) (w 0xd3445348d38326 0xcf402e808491ab 0x149c2c7883c91af 0x9662c78258907b)) (q (w 0xdb246cc2b506d1 0x14bc10748db869a 0x11fc2c7856091bb 0x129a46fc5190a86) (w 0x14a43c948e1834a 0x238e0ea81f48f27 0x2396294827d041d 0x8c2473c6b7040d))) (q (q (w 0xac441b423184ee 0x20de295836b06da 0x1b7e15880670dbd 0x23a61d4805d01dd) (w 0x137a475c1b1097d 0x159c12a84af0396 0x23be292843291db 0x10d421b852b0565)) (q (w 0xb741bf82c691e3 0x1ca6296872891e7 0x23d625585250875 0x109421481a50299) (w 0x23e6203861091ef 0x32e16080cb07d9 0x205e0be8255102d 0x23061d0834d1181)))) (q (q (q (w 0x9cc129886902f9 0x1644384486984f2 0x112c229869291f7 0x218e13a886291fb) (w 0x23fe05a86b70409 0x15840c9822502f9 0x17ac0fa49018aca 0x149c1a6885c8bd7)) (q (w 0x92e29c824a90bb 0x1cc156831106e5 0x4dc0e7816e80e7 0x116447c413780a6) (w 0x6e418984bc8623 0x81c01b835c8627 0xe3437f48f98172 0x1d4e0ae87529207))) (q (q (w 0x1e1a369c6d306b5 0x15a2482c4ab0a4a 0xa341c684690466 0xcbc08f83ef09a6) (w 0x14436f432f838a 0x241e16d82bc8dbf 0x15d2484c2e90531 0xaca485c5390772)) (q (w 0x1332486c4350616 0x2434308490f892e 0x217a488c039121b 0x65424949138956) (w 0xeac2b2491585de 0x1cce1dc8732922f 0xa323a9c52d0ea5 0x116c4894919823a)))))))) (q (q (q (q (q (q (q (w 0xa601482989227 0x2412177c2ef1179 0x110c3da48bd8b1e 0x9ee221827a8f6b) (w 0x21b23fcc4430ff1 0x148443e486d8a42 0x1b7e06186de90fb 0x17a2474c12711d1)) (q (w 0x113c30d44418882 0x186e22187e68bd3 0x20d23f3c5431055 0x14ac039482b8a4e) (w 0x146e28d881e80e7 0x23b2181c3bf0605 0x140421d481f88ba 0x16343f34437886e))) (q (q (w 0xc0e18d83028877 0x170212cc52704b1 0x245407a45c1813a 0x4bc0fb47e78ace) (w 0x23b62c88714906b 0x1baa444c5971111 0xa2482c545074a 0x2bc1ae491b85ce)) (q (w 0xfea48ec2a10692 0x14a43ef491f86f2 0x86c10e82028fbf 0x67439184269243) (w 0xa842124723833e 0x342492c4051247 0x6c44214927816a 0x177c30983c29087)))) (q (q (q (w 0xa3c236840e9253 0xd341b9492b89da 0x77c103492d8a4e 0x15f4289492f816e) (w 0x12e42c545138afe 0x15fe2c687148afb 0x24c629383cf06e5 0x24ce19c83a907f9)) (q (w 0x24d60cd81a509a1 0x7021c2c3850bf5 0x2fc41b41c18232 0x15d2003c00707a2) (w 0x4222fdc53f077a 0x1acc2bb4109824a 0xef41df86e8926f 0x24ee22882bc9273))) (q (q (w 0x24f619d8335059d 0xfaa49fc5910fbd 0x1b1a4a0c3ed05aa 0x103a363c5230b32) (w 0x53a4a1c6e9051e 0x183a4a2c5b70baa 0x116421a460f8bea 0x5324a3c40702b2)) (q (w 0x15fa0a6c5dd0ba6 0xefc2bd457f8a3e 0x252e19484d09293 0x253628f85210d31) (w 0x109a4a7c5b9058d 0x1bf24a8c20709de 0x27c31e46fd8a16 0x6540c980f492a7))))) (q (q (q (q (w 0x176c305839c92ab 0x7d400b86a892af 0xa741ac495983e6 0x5ec12f495b877e) (w 0x4ac0f9495d82ee 0x56c158843892bf 0xecc2fc415b8a56 0x67c2524961876e)) (q (w 0x75c05a8204894b 0xa6014841692c7 0x14b44a34965882a 0x25a622a843492cf) (w 0x160a4b5c4730dd1 0xa6c21b496d8a4a 0x83c14d878092df 0x25c6296843d0f03))) (q (q (w 0x2a4b9c0270531 0x2d4388408f811e 0x1f0c2d647118772 0x257a4bac0b50f87) (w 0x139c491495f847a 0x18da4bbc4990d5a 0x47414549798542 0x25f605587a692f7)) (q (w 0x25fe0c3818b0821 0x260613180ab041d 0x1d4615480b90ea1 0x260e294827d0e11) (w 0x7ca4c2c0430569 0x14e42ab49878252 0x1124065835e9313 0x1752065c3290542)))) (q (q (q (w 0x1d124c5c8f70b6e 0x4a40fc498d871e 0x1a8c2768922931f 0x11bc23686e89323) (w 0xf601e82b488db 0x258a237c0b50f3d 0x26c42b499384c6 0x265e11981f4932b)) (q (w 0x4c62098131081d 0x15d2207c1d903e5 0x16da4ccc3bb0942 0xef41ac499b8ff2) (w 0x2ea4cec2a1068e 0x1f6c198499f83b6 0xb0c16c83ee8fb7 0x1fdc1f749a18642))) (q (q (w 0x179a3fbc321051e 0x71c02680490b5e 0x269613388089347 0x15524d3c1a50bc5) (w 0xc724d4c53b06fe 0x26ae1f583ed071e 0x26b629e823b0aad 0xa1a4d7c10100f5)) (q (w 0x61426649b18386 0xb7426649b389a2 0x21160598844936b 0x2d4018802f0f1d) (w 0x26e62ec85d0936f 0x11c42aa82d50999 0x213617a884c9377 0x17824dcc9b9029d)))))) (q (q (q (q (q (w 0x1ab24dec26d04ce 0x1504356478d8f1a 0x27060a28208937f 0x1d424e1c4e7084d) (w 0x6a421347518296 0xbd426849c58342 0x46431549c785fe 0x24fe1eb893e9393)) (q (w 0xd724e5c5910ef9 0x273643985b90552 0x1b421c1c38309e5 0x9f445e42fb85f6) (w 0x14f629e8556939f 0x16e24e8c26b0aed 0x7e24e9c2c70546 0x3524eac23d0256))) (q (q (w 0x8e429e49d7823a 0x11603380448a7b 0x27662a0821b0af1 0x103a4edc529041d) (w 0x884279440f8476 0x23605b808c8443 0x149420384ab12d1 0x149425c88ec92d3)) (q (w 0x277e22a841493bb 0xa2205bc0b703c9 0x277a073c0e901ce 0x7fc27940e9880e) (w 0x7fe13485e083cb 0x105a279c1d711f1 0x23e623181390906 0xaa4efc27f1109)))) (q (q (q (w 0x9042ad49e180ae 0x279627581f293c7 0x178245fc459117d 0x18d24f3c235047a) (w 0xa8c1ae46358232 0x101420949e98172 0x27b609183fc93d7 0x15a402d805d0925)) (q (w 0x9fc2be449381ea 0x125c2c3457d8a4a 0x27c611e86e893df 0x22fa4f9c2390511) (w 0x1ea45fc51d027a 0x3d407e82550392 0x5f24fac05701de 0x5f24fbc1cb03a2))) (q (q (w 0x3d4078805b01ba 0x9cc0be49f984aa 0x101447b427384f2 0xc2c2c048f78ba2) (w 0x234624b88d093f7 0x27f613481bf0515 0x2dc4ffc1a1029d 0x6041464a01925e)) (q (w 0xb5616a82bc9407 0x251a502c49f0aed 0x251e29683110e86 0xa1a503c18903e5) (w 0x1d844de8577098a 0x282629c82410aae 0x282e2bb84a5050d 0x1674506c33307f9))))) (q (q (q (q (w 0x9cc3b3817c941f 0x28463eb82868ecf 0x221a509c49f099d 0x184421a874304f2) (w 0x7d40c38132910f 0x2ac4724a1583ee 0x2866189810c942f 0x245a362c58d0d89)) (q (w 0x5fc37449178b36 0x162609c85889437 0x8c2257c4af0869 0x283a118c17d0eaa) (w 0x1443e44a1d87aa 0x287e2ce88648f93 0x105a118c7750461 0x127c4a24a219212))) (q (q (w 0x2422511c577009a 0x242620d8417004e 0x25aa3e4c1cf0f91 0xea4167496b88e2) (w 0x24d44a243a98746 0x134c17b84ce944b 0x13c08c80d2944f 0x147c2ca85349453)) (q (w 0x64614c81909457 0x1c22516c1b704a9 0x1eaa384c51f0a86 0x208c3df4a2f8756) (w 0x12dc29288ec9047 0x5f43b784ae9463 0x28d628385471467 0xc22508c26d1421)))) (q (q (q (w 0x284a51bc2410ee2 0x125c21b4a13837e 0x28ee15084409473 0x162a334c8cf0cd1) (w 0x185251ec10f0626 0x7bc10b46158b62 0x29060c78494947f 0x11e24bcc49912f1)) (q (w 0x46439847f38fe6 0x9e613c820e8e63 0x1eaa4a3c159128e 0xa9c4a747ab87ae) (w 0x52c38b494f8552 0x28e614d8a389487 0x18aa522c53f0ca1 0x2ac102411f823e))) (q (q (w 0x7240be4a4783ae 0x251e29689469493 0x1e1a0ffc26503fd 0x292e29284b904fe) (w 0x1002517c379145d 0x12bc0be4a4d86f2 0x9cc107850f03ce 0x440fc4a4f8a5a)) (q (w 0x294e467866094a3 0x134a52ac32b0581 0xc040fa4285850a 0x1600282988603) (w 0x150c2c1830f0ef9 0xdbe28c836e89a7 0x5f43b784b90869 0xe942b24a578a4a))))))) (q (q (q (q (q (q (w 0x296e243817c94b3 0xaca0e6c1cd0c99 0x12cc43142b38182 0x137212ec25504ba) (w 0xe942b444dd896a 0x51451c464d8a8a 0x1b2613b86c890c7 0x21ba51cc3ab0dc1)) (q (w 0x12f43c3486f88aa 0xc7e18f83ec8f0f 0x158252ec5b713cd 0x1e1a52fc48b075a) (w 0x89412f44d389a6 0x5760ae827884bf 0x1d4a13cc1bf13cd 0x14b40ae47538972))) (q (q (w 0x10ee28a843a82bb 0x228a3c3c3d91259 0x113c49548a38a2e 0x245e28a89169257) (w 0x962496c51914bd 0x61423d425987c6 0x1ec622387b088f7 0x232418c52b1061)) (q (w 0x163c12e408d83be 0x21a628c886884bb 0x2802391c1470e45 0x9bc4044a018002) (w 0x2496222892494bf 0x1f22046c3490119 0x4844fa47c98242 0x1df44ee890093eb)))) (q (q (q (w 0x146e13b851a93bb 0x15942b3854714b5 0xa6420c4a5b84aa 0x225e08c889694c3) (w 0x221e0ac852d110d 0x298e27f850b041d 0x1d9a532c18b099d 0x22f23b3c2730f5e)) (q (w 0x163c2a18a4b0a36 0xbb617686d88a37 0x217a36cc76b0951 0x1ebe2038457096e) (w 0x1b2a450c5991141 0x1dc2365c5150a3e 0x98c2bd47718502 0x10dc2878497041e))) (q (q (w 0xd6c14d80ab0872 0x1c6e1dc852d0e36 0xa340de876509c9 0x141c27c85648ecb) (w 0x29a6229866694cf 0x1c3a535c0ab1199 0x1c3e35385750ff6 0x17aa536c1db03ed)) (q (w 0x29be4ea81f9025e 0xfe2538c0b306b5 0x273c33d4a73866a 0x9e414549cf8cea) (w 0x29d64de82798512 0x29de53a804d0b6d 0x1f253cc26d1409 0x3f606f80fd127a))))) (q (q (q (q (w 0x29ee1ea806f021d 0x29f61d083a7059d 0x5ba53fc2130ced 0x6bc0be4a8191d6) (w 0x2a160df8a6e9507 0x2432543ca7f0cb9 0x1e52486c1590a5a 0x9b44f84a89809a)) (q (w 0xd1c35381f50ff6 0x1fd44a084f109d2 0xfaa4f8c3b90e36 0x23941d881d50602) (w 0x27c433d85430fbe 0x19bc08e80cf0156 0x260414443018c9e 0x21423efc11510fe))) (q (q (w 0x214614680d5037a 0x26f2180c1590601 0x4744f849818386 0x564260866f139e) (w 0x21464c788509517 0x1f7e11f88e30fbd 0x1c6c27483470e1d 0x196c08e83b91282)) (q (w 0x13042c78a8b0ca6 0x18e2387c159083e 0x5bc31881cf065e 0x7dc52b81290b12) (w 0x23940ea850f03ce 0x150c2b68159139e 0x33c06a80ab008e 0x169c327866f023a)))) (q (q (q (w 0x2a1c18085310e1e 0x10dc282878083cf 0x1a9c2ba8263092e 0x14b41dc871b09d2) (w 0x33c50b867a8603 0x1b9c337811d13e2 0x79e0ac81e709fa 0x159450e8545059d)) (q (w 0x18f41d581230de6 0x1a9e1d5863c865f 0x18440db832f0e85 0x15945338a63086a) (w 0xcbe35381590a5a 0x1c3e33d8a770ce9 0x1844094830b1501 0x754287850503ee))) (q (q (w 0x167438741f782b2 0x2144119823d065e 0x35405580af0166 0x14b40ac87df019e) (w 0x1844020890c8e1f 0x1a9c1a9832f14ce 0xb3c1e5891e865f 0x244428389008e37)) (q (w 0x98c14381bd02de 0x564296820f02ba 0x10dc26b88428f03 0xec414d816f07fa) (w 0x34435b835d008e 0x2ac3c044d789e2 0x7e40ea812909ae 0xd4c197823303ea)))))) (q (q (q (q (q (w 0x14b40ac87df0d4e 0x104416d8938865f 0x7c43bf8a050826 0x1eda0f8c4eb09de) (w 0x127c50989490bf6 0x20d443985b10bba 0x2bc4ea823503e2 0x2a1414341f18166)) (q (w 0x3ca0f8c0b303e2 0x4dc3e480f5011e 0x18f4107827300b6 0x23e29681590fbe) (w 0x7dc01c80530015 0x18e4047850f03d2 0x5643ef86a70a5a 0xe4486408f8a5a))) (q (q (w 0xe6296850f03ee 0x190c2bb84c703e1 0x34412a864b0c8e 0x4a40de816f008e) (w 0x7d40fc828709d6 0x251c04782630466 0x5643ef820f02ba 0xe61a980390a5a)) (q (w 0x3cc0b780dd1491 0x4dc4fa8057004a 0x56431e86390016 0x9605e80c10d4e) (w 0x6c426882550c8d 0x6f421b82bb092e 0xd740b7829b0572 0x7d40fc84f10252)))) (q (q (q (w 0x34402380250466 0x5643ef80390156 0x464197859d0a5a 0x193c49f870f0226) (w 0x121438d402583ce 0x48c53e859d103e 0x1d0c159815c8073 0x1f7c31e893f0072)) (q (w 0x1b9c21a86110616 0x79c01284f909fa 0x14b4543853106a6 0xa3c4b0402582b2) (w 0xd5c02685b1057a 0x33c06a80af0166 0x19d408e83290e0e 0x3ca047c66f0ce2))) (q (q (w 0x5b412a805b135e 0x83c0ae827302d6 0x1f209bc1590a5a 0x37c49e83f90206) (w 0x2a4029805701e6 0x7a40fa82330926 0x40e09181d50a16 0x3f602b812301f9)) (q (w 0x8cc12a81990bd5 0x12402b80fd01e6 0x3440058047009a 0x4dc05580c1017a) (w 0x225c09186390206 0x19c41bc863d13aa 0x40e353845908ba 0x6aa0b5c9e714dd))))) (q (q (q (q (w 0x18c0b581bf093e 0x16c42ea85bd02a2 0xa0453740638b6e 0x76c4cb415184da) (w 0x14c41a9810282db 0x2a1c29681590fbe 0x18e0b680628207 0x5b611b82430bc1)) (q (w 0x6c614489810519 0x3ca081c1030c9d 0x15c07e815100c6 0x2c023804d0092) (w 0x30405e80cf01a2 0x48c09b83030156 0x1a9c31e86390cf6 0x19d43ef8897127e))) (q (q (w 0x40c27e86e70ce2 0x564296841f011e 0x9421f845908ba 0xd1c49585f8804b) (w 0x2772031c35b0c52 0x150c292859107ae 0x6c40b889e6811f 0x4de2db810394ea)) (q (w 0x9654380251129 0x3661c485c501b1 0x7d2022c0510089 0x288c493415183b2) (w 0x25d41518209016e 0x25d20b8c0b50d66 0x2d449b849712de 0x11740d8c0b51382)))) (q (q (q (w 0x233c13581710cae 0xa0430c4171883e 0x2d40eb8205019e 0x194c353808e83cf) (w 0x1b9c05a888310fe 0x940b881e70cb6 0xd6c07280d8804b 0x53c1a4808d0ba2)) (q (w 0x124026821b128a 0x249c06786190342 0x2d40eb8963040e 0x36643186d2811b) (w 0x7e2072c1fd042d 0xd7a0b8c23d1406 0x79e05c8207006e 0xc444868041110d))) (q (q (w 0x13320f8c459080e 0x206c4b841f788a6 0x2004283850b0a6e 0x125c36a42178a6e) (w 0x9ce18889670536 0xb9437e80fb02b9 0x1f9c12a8a4d05c6 0xf2c10b82cf125a)) (q (w 0xd4c51783b107aa 0xe207dc1590246 0x48c1a980fb143a 0x1974337863d0d4e) (w 0xe6012809f012e 0x117407dc1590601 0xe432e875b0cea 0x2cc06381368073))))))))) (q (q (q (q (q (q (q (q (w 0x274a10bc09b0142 0xa8e16182c1051e 0x34a09bc049026d 0x26c0508137042e) (w 0x4dc06682a2826f 0xfe40f883170ce2 0x15b41a983b1077a 0x18f4091809b0142)) (q (w 0x19d41818453013e 0x9cc0318670826f 0xd4c1bc8303026e 0x19d433b82170142) (w 0x1974012809f0d4e 0x18e01c856d0b4e 0xe4031859d0cdd 0x117407d865c80c7))) (q (q (w 0x18c2b683e70b4e 0x36c00540398072 0x18e07880f500ae 0x193a07dc2d3057d) (w 0x197201cc0e50072 0x233c01c80e58426 0x4de52c82ce8073 0x1eaa01cc0390c9d)) (q (w 0x19bc1bc85910d4e 0xe41a9867b0c7a 0xb3a0f8c025013e 0x97437940e181c2) (w 0x1b413f81ba842f 0x72625c81550392 0x251212ec12113f2 0x234431c42738342)))) (q (q (q (w 0xe341d8825d0f26 0x150c08e873b0e0e 0x18f404b867b08a6 0x474069425d813e) (w 0x6844a280b5136e 0x2d40eb8963040e 0x19dc33a825d0cba 0x26c0508039083e)) (q (w 0x19720f8c1f1004a 0x98c1d888ff139e 0x150c2c788bd1116 0xe40f884c10cf6) (w 0x12dc1f2857e83e3 0x95421d813684bb 0x150c28a8a4b04ba 0xe433d863d0b1a))) (q (q (w 0x960f88025013e 0x8403e40398c9e 0xd1c1ad41378046 0x4844fc41f1877a) (w 0xace1cb86e884bb 0x203a15dc06700f9 0x146443742db8bc6 0xcbe28387a08623)) (q (w 0x27ba1f2c3c91115 0x2d44ba863704c6 0x10ee1e98a308827 0x104c249c3b106bd) (w 0x7bc01c4413816a 0x135e1cb83ee898f 0x101442744fd8642 0x194427486a28a5b))))) (q (q (q (q (w 0x18a608b87068b7b 0xa3414481c303fd 0x135e19284d68c87 0x1762307c60f073d) (w 0xe441f54647847a 0x27f40b643918766 0x26e2325c5f70c86 0x1ae4103826904ca)) (q (w 0x177c0d2885a8ca7 0x190a32bc9250e3e 0x8cc3b2465b82da 0xa52351c7a1071a) (w 0x4e16082bd0026 0x192a02ac05501e9 0xa8420942bd89ae 0x28404d85b889af))) (q (q (w 0x13b41aa84248d67 0x11fc35188de86ab 0xb7c20a46a38a86 0x27c3ef441585c6) (w 0x76c05986a88d6f 0x7d4067817103f2 0x352354c23f013e 0x27c35486d394a2)) (q (w 0x21cc2f846a9847e 0x1bf62e0816c8dab 0x79649b857103c9 0xd7a2b8c04d1031) (w 0x196a387c0b30552 0x1c6e08a887f0b82 0x1c7e150891d1315 0x18da354c1150d51)))) (q (q (q (w 0x10aa3a1c0b30552 0x18da100c6370402 0x2d44ba879f0ae6 0xa4402682be8ecb) (w 0xf0c49486130b5e 0x18dc1af834705fe 0xa8405a87510b5a 0x9ac0d84291923a)) (q (w 0x17043c485b68eff 0x1e2617485688f03 0x1e862a1852511f5 0x15fc3d3849706a9) (w 0x15e22bfc35f0762 0x12f2137c54104de 0xdcc0da84310616 0x16142c3850914c6))) (q (q (w 0xdd451544bd8a52 0x1ee625687b88f6f 0xdca3e4c4fb06d1 0xf5453947df856a) (w 0x216417a86ce87ab 0x1f9e2c8882a8d9f 0x19b2400c4450fdd 0xb341a184d90d8e)) (q (w 0xe8428a85610596 0xa8416044d98a8a 0x13c35f8673088a 0xd0c26088a10c72) (w 0xc5c2a782cb059a 0x14542b084d90a2a 0x4941fb85450cee 0xa8a26cc3a107f6)))))) (q (q (q (q (q (w 0x26404e82c1053a 0x13c338862f01aa 0x18f431c8343143e 0x1514165837d059a) (w 0xdaa04ec3170742 0x18bc46080f70fb2 0x287c31c866d009e 0x151416582cd0686)) (q (w 0x49426c809d062e 0xfdc1fd81130246 0x229c15a409d8742 0x34c41782c081ef) (w 0x48c1ed891e8547 0x267a26cc3a10a62 0x7d4016804d03ae 0x272363c0cf01aa))) (q (q (w 0x1b1a04ec53106f2 0x5744c247d9813e 0x15940f0825311ba 0xdcc3ec86e70c9e) (w 0x9ac32e852f018a 0xd4c131871d0cf6 0x1b9c2b2415d8512 0x4540ae8233047e)) (q (w 0x136404e834d0c7a 0x2761d08545059a 0x18e2021c043041d 0x143421e415d809e) (w 0x83e29388ec83c3 0x1f2226cc305059d 0x12742bd471d89ea 0xab447747c98776)))) (q (q (q (w 0x11ac4ac47d9896e 0x3c067480f88e6 0xaa43c8400f81a6 0x4b420842a98296) (w 0x1f8c3e885dc825b 0x149c1e789ca8f23 0x15a42a185a69033 0x840b7481b8ace)) (q (w 0x10ca415c13f0836 0x20be290840708ae 0x10a241ac45d1469 0x1fe4069802f0062) (w 0x1f863f0828a8ff3 0x34c0ee802f0e2d 0x1f841028209001e 0xf2c04e402f8b86))) (q (q (w 0x178c311847c813b 0xc9619287c088fb 0x106a3e0c3b90b79 0xf64167484388ae) (w 0x11fc188485187be 0x216619d88c88623 0x216e1a3837f06b1 0x4a16ac2d905a9)) (q (w 0x255a265c46b0996 0x1b0c1e0486385ba 0x83e1e7820e8d87 0x226a43fc26b126d) (w 0x12843614887822e 0x1e1e15a8786912b 0x22f60a582a50855 0x161c28484b10fbd))))) (q (q (q (q (w 0x7d23efc5270b0a 0x2392275c4eb0aa2 0x18141ce4551818a 0x1d7446148c988e2) (w 0x29c23aec53904d6 0xe742db8347077a 0x1814050809f0136 0x234605886b89187)) (q (w 0x12fa3b3c0c50ecd 0x6d621c8433036a 0x185a21cc37b06d5 0x16c07645ff8bfe) (w 0x92409589e491bb 0x1264491412b8ec2 0xf1e1e388a691bf 0x229e4e3849d0da1))) (q (q (w 0x178c4b5824d0aad 0x141c1738788849b 0x26c2d742e789f2 0x2dc4b1800289f3) (w 0x10144e288468b5f 0x211e2ca87aa8f13 0x1c7e02680490e3d 0xc84471c39507dd)) (q (w 0x1ee615687b891cb 0x1c62476c3b706bd 0xc3c1b548ef8482 0xcc06948fb8616) (w 0x61414640338092 0x2c4069418b8316 0x101c30448ff8092 0x3bc11380f48c13)))) (q (q (q (w 0x24361698294844f 0x2446199859f07ed 0x210e28b84071085 0x247e0c1818103f1) (w 0x101c4a68165105d 0x1fb62cb87ec82cb 0x1d8a417c3b907d5 0x1f5441b4763808e)) (q (w 0x79621081e48fab 0x21b241bc90307f9 0x1ee23d4c51f0f52 0x235415a47b98a56) (w 0x1242d8486d90ba 0x17444ff48d5809a 0x162a481c207040a 0x1abc2b549239432))) (q (q (w 0xc1618383050ad7 0x12c03a801501a9 0x1d624c878c802b 0x532051c0a310a9) (w 0xf3c3f3478d806e 0x1f7629387dc8fcf 0x1ee242ac4b107be 0x4843b347b988aa)) (q (w 0x1f1602987c48ecf 0x56e203845902b5 0x226a493c0c3021d 0x24ae1198929823a) (w 0x24a4496c1830515 0x24e608e826b005e 0x20208dc11b0d61 0x152445746b180ce))))))) (q (q (q (q (q (q (w 0x243e487858a915f 0x1c524a3c183005d 0x150c2c28901036e 0x25360db84be9203) (w 0x10143f287f90e2d 0x101c22c85888e2f 0x8c17582988fcb 0x5bc26a8a408047)) (q (w 0x28427c42eb886a 0xbce17986ce89f3 0x636112818d1505 0x4605080110dc5) (w 0xd442a642258f2a 0x1536123863c86a3 0x1cba367c51d10d5 0x29c015472f869a))) (q (q (w 0x37c1e581088057 0x294053800a90d7 0x1bc19a807e92cf 0xbfc1bf870c80ff) (w 0x15e42bb819f098a 0x14e418482dd050e 0x1ba22bcc2410dfe 0xa242ad819d05ae)) (q (w 0x1c363f187d1051a 0x11fc074891b0621 0x282c16e870a81d3 0xdfc29c86ff0aae) (w 0x1a9417f85390ab2 0x115c0b2447f8dae 0x1ed447086c082cb 0x222609388888e17)))) (q (q (q (w 0x82400780370b5d 0x16be05a89750d56 0x162a470c0c70511 0x227e29b84e7113e) (w 0x1b0a201c4030f39 0x1daa3cec9c70646 0x155a3b5c4a50f8e 0x246e1228287030a)) (q (w 0xb5439582d7120d 0x228628a88a0920f 0x29ea0b2c41f02c9 0x163c405496f824a) (w 0xf1e1a683c69017 0x200a182c3df0609 0x13fc41a48038a5e 0x237e22488de906b))) (q (q (w 0x25da2b5c3df0ad5 0xa7447649718892 0x23b604d8a6c853b 0x1f82031c12100c5) (w 0x132426547e184d2 0x132e22187f88993 0x1c5a15ec1170579 0x255411347178886)) (q (w 0x15241f247f985de 0xf2c4f643e58b2e 0x9140e049558746 0x1d540d6843492ef) (w 0x28820d6c5250a0e 0x101c28e88bf027a 0x9341ce872a9303 0x182c163853912d6))))) (q (q (q (q (w 0xdfc2ac424d8bb6 0x60420845db8a76 0x1c040e1802e8823 0x96c07a498584d6) (w 0x86c102498b8756 0x1184455421d843a 0x10043cc893c88c3 0x1992200c1270756)) (q (w 0x6dc25d452f8a5e 0x30c157810f062a 0x259c02b898a8977 0x1e6609380950016) (w 0x13fc16488b511b1 0xbe417d42c98a12 0xbdc17a86d085f7 0x6840d4842a85ef))) (q (q (w 0xb0448682be91b3 0x263e18283fe921b 0x1dea07bc0f70e39 0x8842e1477b8232) (w 0x16d42d581dd0112 0x5c0c481310b8e 0x22620289eb0fde 0x4c606f83a30715)) (q (w 0x5ce0b98265005d 0x8862a480df1245 0x16ae2c984ab0f51 0x171e2a483dd0b09) (w 0x105c0118139044d 0x101c28b87f90b66 0x71c3e482bc844f 0x17042f280d50096)))) (q (q (q (w 0x1f1c0b685b50b6e 0x2c405687010dee 0x24a449c82370486 0x2972121c26b023a) (w 0x2c44a242bd844a 0xac40f083728f53 0x125c3d4800d0016 0x9bc4d281450762)) (q (w 0x192412780951242 0x14ac0c1826b0b86 0x90c32c80ab0d2e 0x1a0c49c80b1057a) (w 0x1f1c13585c31252 0x786388811d0e02 0x129418e82d507dd 0x177c2f9862d0556))) (q (q (w 0x53c2e885d50bae 0x87c49089a5100e 0x60c37b8711049e 0x1f1c49c80b1057a) (w 0x24a413585c30e02 0xaae20f8243023a 0x1ba44b583950aa9 0x1b5c11c88070ed6)) (q (w 0x107c15585558a72 0x60c13586f70f8e 0xaae494811d0e02 0x9ac37b87c70aa9) (w 0x11431d45558306 0x129416781c5055e 0x2c2ef862d05a2 0x53c00685d10bae)))))) (q (q (q (q (q (w 0x26944038145128a 0x93c1ed821f1242 0x191404a855503c2 0x1bdc388867f0caa) (w 0x2c415e80ab0306 0x170c38087c71272 0x90c08e892904d6 0xc74471400d8556)) (q (w 0x26ac1db83b3058e 0x7864d3862c808b 0x177c46a80fb0581 0x3ee25386250c4e) (w 0x1e5a10fc2b50d69 0x145c23042ab8246 0x3de27d80f6857b 0xfb218ec8450b71))) (q (q (w 0x12961db84618632 0x129e0be87550e51 0xdce1b984310b15 0x65a2aac5430b51) (w 0x1c341f745d58046 0x189646a89608baf 0x1cec19483950582 0x66c0cf842a8c4f)) (q (w 0x16d2215c8d90516 0x654030463b84d2 0x11c4142855680c3 0xb3445741958646) (w 0xf6186803c850b 0x1db2186c3d31419 0x2b442b464585b2 0x101c22a86ce8c93)))) (q (q (q (w 0x1dc119805488ab 0x13c06a80970e62 0x188202ac1c50232 0xa1203bc6e9037e) (w 0x186432f465587b2 0x4c61e581308cb3 0x128c0a387230355 0x1eca0d1c2710346)) (q (w 0x68452141ab844a 0x1a0e0eb86b9040e 0xc7e1638961063d 0x1ba234bc9530c9d) (w 0x6240fc470d935a 0x18f2391c2491312 0x250430743998732 0x1d561ca898c8e53))) (q (q (w 0x1f9441a80e910c9 0xd461a882ce8ed7 0x1db60fa809b12b1 0xb3a1a0c3070681) (w 0x26c18e4297852e 0x1e5e067831d8142 0xd023e4c8250205 0xab42b542e585ca)) (q (w 0x9142f14341896e 0x201e10986608ad7 0x244c255850712d9 0xe941d682ce904b) (w 0x12b41568436874b 0x10de4b3863c875b 0x12b628a859b1131 0x1f5210ac2150c9d))))) (q (q (q (q (w 0x5c2db483587c6 0x7d44af81ff0172 0x1c4c103892f03e6 0x1d8438640b983ae) (w 0x1efc09c89088e1b 0x1cb43434227844e 0x1cbc11488768e5b 0x21f2114c51507b2)) (q (w 0x20c2422c54703d6 0x233439080ab028a 0x9ac13486d890ef 0x22664bf89428db3) (w 0x24020d9c1b31085 0x9fc08648af8b1a 0x1dd446e48e380da 0x29406d88e30462))) (q (q (w 0x3b402d8230814b 0x36c08840ed91c6 0x3bc02b834291bb 0x14fc36140ef8f0a) (w 0x115c20381b28687 0x9ac412867a8367 0x1c52489c0e504c6 0xa1efc4b707be)) (q (w 0xe27881df13d2 0x77e0cd81a51295 0x8540f780250cd9 0x10ec53e808e8e2b) (w 0x101c01485b2811f 0x1dbc343402988ae 0x1be40148363091a 0x144438a85150596)))) (q (q (q (w 0x7f410a81ef0126 0xd8c088402981ca 0x12fc4a681b50372 0xa4167848b0d76) (w 0x148404981ed0122 0x39410a81ef03fa 0x21c422b84070e2a 0x21f429b89d08053)) (q (w 0x1aec33d81b506c2 0xa439782cf0916 0x21c424b80e50a42 0x1c5422b84070a2a) (w 0x24639d86748053 0x1daa014c029071a 0x1902049c5150b32 0xd8c1b8800b11ba))) (q (q (w 0x6d40dc882b06ca 0x5f447888eb129a 0x1f940ad8a570ede 0x101c28a80e50a42) (w 0xdd4049802908ae 0x1902014c2150e2a 0x21c41c583a506e2 0x8bc0da84bf06c6)) (q (w 0x394290834d0452 0x101c1ba8515042a 0xa42a3817b08ae 0x2112049c7150126) (w 0x6cc09f800b069e 0xa40ad8093059e 0x19ea014c7150a2a 0xdd421680e50e5a)))))))) (q (q (q (q (q (q (q (w 0xa43d782150e2a 0x174411a86468053 0x2334058814f0512 0x474135872103be) (w 0x113c0728215083e 0xdd433780290ce2 0x392014c6750e2a 0xb3a049c2150e42)) (q (w 0x207c088c48507b6 0x3941b8863d074a 0x5141d68599042a 0x1c54014845b0126) (w 0x23342e187a88053 0x1a5c447863c8127 0x3940eb81ef074a 0xa433d858d07be))) (q (q (w 0x53e10a87150a42 0x16340a788291201 0x148438a80290cf6 0x77c04940298a2a) (w 0x1b2c33d826b0e42 0x19d4227841f08be 0x39454480291142 0x12b2049c11d042a)) (q (w 0x24c014866f08be 0x3941b882148127 0x15ec1d887d4829f 0x6d447581631056) (w 0x9433685150a42 0x8540f784071142 0x1b2c33d80e504d6 0x12b43378871092e)))) (q (q (q (w 0x24c338802908ae 0xab4187887682c7 0x19bc33d887102c6 0x19c422b84ad0d96) (w 0x9407280930cda 0x96014821503de 0xa651981eb06a1 0x295a049c0250cf1)) (q (w 0x1694247851303d6 0x58e20384d50322 0x58c0bdc987082d 0x8540eb800b069e) (w 0x115c0ad851701ca 0xa5a0b1c025080e 0x169421887af10ba 0x105c01084d505d6))) (q (q (w 0x58c09f88430366 0x145c01285211146 0x18e20b1c457080e 0x156c0e2838d00c6) (w 0x11a433a88d3051a 0x6d44898288836b 0x24240d984170a66 0x90408e8025027e)) (q (w 0x115c2038517042a 0x23e42408028836b 0x18e2014c4070f72 0x6f40e281690b76) (w 0xbbc14681b305c6 0x148401486750322 0x101c28b811d004a 0x5ec0ad800b08ae))))) (q (q (q (q (w 0x56c31e8163036a 0x9041f380e503ae 0x101c28b8093042a 0xa60a7887108ae) (w 0x11ac3cd8537121d 0x16ac33a8329089e 0x98c135867b1052 0x39410a82410a42)) (q (w 0xa4338874b08be 0x44c1fd40298126 0x9ac37f874f071a 0x3942cf83d10482) (w 0x19d2049c375042a 0x19e404982410f9a 0x211a049c215004a 0x19ec2ca83410752))) (q (q (w 0x24e31e83750126 0x19ba0adc14511e9 0x1c00540938126 0x115c1ba840702be) (w 0x105c2348556800f 0x8541208007027e 0x1edc33d8539080e 0x24c337851708ae)) (q (w 0x53c01280290cf2 0x90444d40078cda 0x240a049c11d0053 0x34c067804909f2) (w 0x33a09fc0b503ae 0x107c09f414f8136 0x4fe10a80e5000e 0x233c10a415f823a)))) (q (q (q (w 0xea4113416381ca 0x14842ca863d07ae 0x145c012821503de 0x19bc3d78457080e) (w 0x233c33d81650972 0x3940af8671022a 0x4fc08984c1042a 0xc5c2664165800e)) (q (w 0x165424b83a907fa 0x19ec1eb885f096e 0x39408a88cf0c7a 0x4fc0898215000e) (w 0x19bc0b2844f08d6 0xcec1fe416582be 0x160425b82cf0752 0x19ec1eb81310b2a))) (q (q (w 0x464467863d0c72 0x8540728521022a 0x141c09f8113000e 0x57c33781650a1a) (w 0x26e4103413f88be 0x9409f867882bf 0x9245038556804b 0x1c0b1867a827f)) (q (w 0x164c4c9882482c7 0x1c0b180e5042a 0x3da003c0250cea 0xf3c27b871d13f6) (w 0x14542cd8534804b 0x58e08a863481ef 0x1ad20b2c2650c75 0x96432741698a46)))))) (q (q (q (q (q (w 0x147c1e4828482f7 0x1f5c2684191800e 0x138429b87268367 0x21cc3cb41b58b02) (w 0xd540f289508373 0x2d424c86510eca 0xefc138824c83bf 0x1b4436b8a5f1376)) (q (w 0x24420f2c5390bf6 0x22ec2c141eb879a 0xf8c41142278966 0x8be120873e8453) (w 0x92616683d910d9 0x6e2126c38f07d5 0xb1c18e89d7009a 0x4340c6807a8373))) (q (q (w 0xa162c9889284b3 0x25bc08588590f09 0x6ce24f81b28217 0x8ec0ec87cb0ed9) (w 0x1d92165c5390ec2 0x1ec2171c2a10896 0x27c0b842eb8312 0x6044f242ef822a)) (q (w 0x8f40c5828d0612 0x17441d8254861f 0x28744aa82cf0de6 0x1a9c092833f0b3a) (w 0x232437f431d81c6 0x14e412083091412 0x1d74108865c8683 0x30c43543518cf2)))) (q (q (q (w 0x3c4079843700f2 0xd0432783510466 0xcd4167837d01be 0xf9c2d083fd0676) (w 0xf442988679024a 0x1e633a856d0c7a 0x174079818d0101 0xf2c0838105059e)) (q (w 0x3c609283d507f2 0x19b401c89710ce5 0x3c419d82cf07b6 0x19d4131812507aa) (w 0x3c607186a70cf6 0x2554082c59b06f1 0x14415d410787b6 0x193c4c589670577))) (q (q (w 0x2a21a0c05d024a 0x1f40d7825d003e 0x1f606d81010102 0xb3c15781b70629) (w 0x3ac02e800b04ba 0x40406d807d00ae 0x1974523810880fb 0x16c167876700de)) (q (w 0x63441c40a980ba 0x1f405480f304aa 0x1a9c131812506f2 0x7bc1f983f501c6) (w 0x1b7c25d407d8b36 0xb3c03783790f32 0xfcc03e864f0682 0x4942c8859b07ea))))) (q (q (q (q (w 0x19c061810f00fb 0xf6c49e879907fa 0x38c353812507a2 0x1c1bc40a9863a) (w 0x19d41d885bd0ce6 0x4141fe40eb8cda 0x1a9c092893d01d6 0x28e433d831d01c6)) (q (w 0x193c05486e704b6 0x4061fa81068153 0x2a632780a9120a 0x19ea031c96700c5) (w 0xff41eb80eb81d6 0x38c3538125020a 0xf444934105863a 0x4160338125020a))) (q (q (w 0xff41eb83d101d5 0x494082810700fa 0x3ae18e80e30d4e 0xd1401c87a70ce5) (w 0x21ac37c866d0156 0xfc449e80df07b6 0x38c353806701d6 0x962075c0a903de)) (q (w 0x3bc12a801f00da 0x19dc005891700ae 0x1e142a2809d01c2 0xfd419a83f1127a) (w 0x38c35381250676 0xff200fc0eb063a 0x49407186a70202 0x231c16740e1803e)))) (q (q (q (w 0x434036806f04aa 0x5f439282ce8203 0x15c036806f04ba 0x2334062865c80db) (w 0x1b408780ab06f2 0x40406e80db0016 0x3ac18e80e100fa 0xff42cd85910cf6)) (q (w 0x7c09280e30d4e 0x16f4339401f8152 0xf4433d866d0072 0x7bc00f83b107ae) (w 0x7e18e86750152 0xe412d82bb00c5 0x19b402e85bd0ce6 0xf4433d893d059e))) (q (q (w 0x19d41d883d70796 0x1a9c00f83d5063a 0x19ca036c12501c6 0x253432e843d05c6) (w 0x4344348041007e 0x1934033891510d6 0x193c12d806301e6 0x19ec2a283d5063a)) (q (w 0xfec2cd86770b22 0x13ec28183db0cda 0x24f406f86f90a1a 0x38c353801f07f2) (w 0x42a01fc06d024a 0xe4078867312fa 0x19b41a2803f03de 0x164406f83db0df2))))))) (q (q (q (q (q (q (w 0x1b41fc83fb127a 0x494353831d003e 0x2354161401f81c6 0x1c342ee86450646) (w 0x25ac1a485390ec2 0x114c18189d9068e 0x844135865c8073 0x1a9424f80390c9e)) (q (w 0xfe12b864e8073 0x193a031c1410c9d 0x7bc0f64067826a 0x1f60fd864e80db) (w 0x193a053c0a70c9d 0x4ec32740a98a3a 0x386108864e81bb 0x193a075c1e30c9d))) (q (q (w 0x4f432740f184a2 0x4060a1864e81e7 0x193a082c25b0c9d 0x1dd432741078dd6) (w 0x4d6129864e8213 0x193a04ac0950c9d 0x1fc4327413b8ffe 0x50637d864e827b)) (q (w 0x193a0a1c1ef12b9 0x8c4327418d917e 0x78e28d864e835f 0x193a0f6c1ef04bd) (w 0x2604327402b8056 0x846367864e83f7 0x1fe2118c9670c9d 0x262c32741ef83de)))) (q (q (q (w 0x94e21b864e84a3 0x193a12bc4550c9d 0x3b432740a5814a 0x1f1c0b688b881db) (w 0x5b608a826b0e02 0x19dc12cc0070ce5 0x139416f841884b7 0x15542c3425d8902)) (q (w 0x6ba12fc5250b16 0x1f2157c1090d1a 0x15aa078c0eb01e2 0x238c08442bb8472) (w 0xe8c44440ed81da 0x15c423c42df8792 0x26a430f83038b6e 0x241c3a285b50bc2))) (q (q (w 0x814211814b03ba 0x170c36b84a30412 0xc0a102c44b0d4a 0x8e415d85e10c46) (w 0x241c36185db1352 0x22444b83308607 0x26a423c82930586 0x16dc46a83c1058a)) (q (w 0x1774300861f0c2e 0x7742da81750bc2 0x2c418184230e06 0x1284171844b040a) (w 0x14e448d86d70946 0x22e20bac6a50b86 0x5d2102c63d0a9a 0x2252181c26b07ce))))) (q (q (q (q (w 0x1bfc36b86a50726 0xc541cd86fe862b 0x176c4314247848e 0x5d218ac6ff1312) (w 0x128412383150482 0xf9c36b86a50932 0x24ca0bac26b06a6 0x3641af42478246)) (q (w 0x111c0ef40d991ce 0xc76229867483bf 0x2d40d8857301b1 0x15cc3f5889881b3) (w 0xd6a0d8c21d077a 0x1f3423581b10072 0x127406c84590ce2 0xe605a854f093e))) (q (q (w 0x19cc01c890b03c9 0x130418e853903be 0x11743bf40398cda 0x19d417180d98ce6) (w 0x19ea01cc66d0072 0x6c6131826b0f42 0x10420efc15d01a5 0xf642c041e5830a)) (q (w 0x188210ec5270a92 0x155c4cc8395071e 0x19bc48d85390ab2 0xcee13585390606) (w 0x14f412287550cdd 0x14e42ab830313a2 0xb5c3bc43418e56 0x19bc1da87450eaa)))) (q (q (q (w 0x274412282390682 0x102c181833b0dba 0x2a16bc5390982 0xcfc0e986df0f8a) (w 0x1f1c14581190c72 0x246c33984c105b6 0x25433781230a72 0xc5411c85790072)) (q (w 0x1b5c17f820501c6 0x8e613586a5001a 0x374029813713c1 0x2c129806f066a) (w 0x18e403c86df0752 0x25411c86751392 0x19bc10280e30246 0xe42a7800d0af2))) (q (q (w 0x7ea03cc67304d6 0x19cc135862f0af2 0x28ca09bc079087e 0xc7405380f104ae) (w 0x1e409b845901e6 0x101c10280390a56 0x9ac2bc80a90ce6 0xb5a03cc0790c5e)) (q (w 0x19bc36b87a30e92 0x107c135803902ea 0x1e8c36b40f180f2 0x11d41a04137883e) (w 0xed412282410e8a 0x1b5c352828913e6 0x3c43378671023a 0x1e409b84c102ea)))))) (q (q (q (q (q (w 0x17e203cc03904d6 0x28406385b11282 0x4de1e7898e81e3 0x71c03283270029) (w 0x19628a86c4802b 0x10720bac7fb0dd1 0x7144a5423982ca 0x6940d48712848b)) (q (w 0x10602080428353 0x10e24181010831 0x4d2080c5011029 0xd62129c55d09ba) (w 0xedc24d82a70a96 0xb6e2cb888c85af 0x18e01f806300f9 0xc3c04d88571371))) (q (q (w 0x1f840b981d70ebe 0x6143fe817482e7 0x28441468395071e 0x90437f8309023a) (w 0x147c45741758a72 0x7cc0c484ce8607 0x1520c4c23d0386 0xd340984055865a)) (q (w 0xb444b241318a92 0x7de19481f6862b 0x5b218ec31b0999 0xad20b6c1150f02) (w 0x148c1ba8169078e 0x6cc49a89c282d3 0x24b414443278932 0xfdc16484d8866b)))) (q (q (q (w 0x270a164c50906d2 0x5a20cdc7d70336 0x1b5a0b4c007059a 0x28b42b3433b8946) (w 0xeac2c8820f1032 0x8a412a880a8683 0x1bc21a4c527107a 0x254c30c4351874e)) (q (w 0xd6604e82ce86ab 0x98c13587090cf5 0x5b21afc2a112ea 0x9ac08a88ff0b86) (w 0x1b6c49e88ac86c3 0x159433d85370a8a 0x229433d43638dc2 0x82c47f809902da))) (q (q (w 0xe84353893d022a 0x2d4514863906c6 0x1b9c10a83790cda 0x45400f863c8133) (w 0x1dec4c2816d8c72 0x19ec2ce8675016a 0x26604c866d0b22 0x45410480330e35)) (q (w 0x9ac05a8701037e 0x19ec33a863d022a 0x19d2019c59d0b22 0x11c092893d039a) (w 0x34c0ef809d0e36 0x2d409a88ff0fc2 0x736082863d022a 0xcc0e682150ced))))) (q (q (q (q (w 0x1e02019c099020a 0x1a04321871b015a 0x1a142c883d7110a 0x23fc144826304d6) (w 0x18fc09a81150332 0x26408282330066 0x19b42cd835e8067 0x26e204cc67704b6)) (q (w 0x21c329419991a2 0x1a0a000c1d70002 0x258c04d867304ca 0x1c6409784c7016a) (w 0x21e0eb895f0c32 0xf5c37084f50b01 0xd62097c5430b22 0x1e8c2ce8a1d0de6))) (q (q (w 0x249424b812f0cf6 0x1a9c09184c70ce6 0x21c119823f0c7a 0xcc04c86710cda) (w 0x10ec53e86e08067 0x2663bf867a810f 0x6c41438233010e 0x2242043c51908b2)) (q (w 0x80433d84970b22 0x1daa097c26304d6 0x114c33986750b3a 0xb3a0d8c5190896) (w 0x8c010809d00fe 0x3cc0c681fb045a 0x19d40e28639098e 0x146420384590ed6)))) (q (q (q (w 0x164404c407f837a 0x1fe22c808700fe 0x19cc150812f12e9 0x1fe01981b100fe) (w 0x1592043c0b512f1 0x2662a184d30286 0xbf2097c5270451 0x50e17b84a1077e)) (q (w 0x1af20c6c38d0369 0xdd41e7820d0d5e 0x23ec41941b18b2a 0x1c1ba81b1041a) (w 0x6d613585788363 0x19ea0e6c36713b5 0xa5c01d41fb910e 0x84c32f403b859e))) (q (q (w 0x8361bb86ca8417 0x8a62a185910ac1 0x19ec33a87a31295 0xa6c0a2878e845b) (w 0xbde05a8433086a 0x25d4104829b02b5 0x2d417b810104c6 0x20220adc5250956)) (q (w 0x6742f5421b8436 0xa34016828905de 0x27c11f80d5019e 0xb0416a8624805b) (w 0x1c1c39d845306ae 0xbbe0578329023a 0xf0207ac23101e9 0x16741a842c5858a)))))))))) (q (q (q (q (q (w 0xbb62a182ec85ef 0x1b1a17ec5db0499 0x6421a8c23f022a 0x149c32a41918b2a) (w 0xc362cb830c86b3 0x9221afc0bd0de9 0x145418142498a4e 0xd8e00388b08607)) (q (w 0x92074c51901d1 0x67c0cd40258a4e 0x67e003825e8337 0x88212fc4430e15) (w 0x14941b9422187ba 0xd9e29c8a1086cb 0xaba076c12101d9 0x157c12942af8242))) (q (q (w 0x50e153814284a7 0x1da153c4710991 0x13fc1644077830a 0xb2620284ca830b) (w 0xa220a7c0ad029d 0x106a1b9c28b128e 0x156a1bbc0a901e6 0xc7a1c9c39508ee)) (q (w 0x179c3c881c7072a 0x26c27c85b10b72 0x90417e8a6f0142 0xc7e3a4819d023a) (w 0xfbc17a85db0bad 0xd1c4e6862c85eb 0x2474150865704be 0x165c19f88a48737)))) (q (q (q (w 0xde433d866f0c72 0xe601c86788743 0xe960e8813902dd 0x1640e780530109) (w 0x8fc369802c80b3 0xe9e08a802d813e 0x142c27b80a700c5 0x9fc25c819e80c7)) (q (w 0xfa40d986e884ff 0x6ce29c83950776 0x85a1dec4a10d81 0xdd40f542178b1e) (w 0xf261e8866c83d7 0xc721e5c5f11219 0x10843af431d8936 0xf3627680b50b5a))) (q (q (w 0x4ca1eac4c70ce5 0x103c0fa8133802e 0x17242ec823b03b2 0xf7e11e89b087bb) (w 0xc6018803501a1 0x1d201ac34f06bd 0x1f6a068c6ed100a 0x1d7423f42d385a6)) (q (w 0x6437143f184d6 0x8ec0a840198036 0xd7417c835a82a3 0xd6e028883e8477) (w 0x1c3a19dc26d0675 0xb84113435d8772 0x12141768561026a 0x10e2113c6e70a86))))) (q (q (q (q (w 0x55425742b5856a 0xcbc1b7415588ba 0x94e23180f304a6 0xbb623180f30831) (w 0x15c416082f30735 0x112c150871f1092 0x78412f42f3880a 0x6b20f0c7b50d82)) (q (w 0x6b625587ed0e82 0xb3a10fc3c7043d 0xb9403d425f87a6 0xc4c36681bd0106) (w 0x16dc13c407b892e 0xc2c02082b484f3 0xdb43c9836b0a22 0x150c29483e304fa))) (q (q (w 0x16a4062853106f6 0x183a020c65d0a62 0xa841d982b585aa 0xb5c383873b005a) (w 0x4742a7866d0cea 0x10433782e58ce6 0x38429885a911fa 0x31425e40418cba)) (q (w 0x104185c3e304fa 0x23f417240418cba 0x32c48e862685cb 0x19e433686730542) (w 0x32e47e82e50cea 0x197407080410cde 0x2b452e87308083 0x1ea056c1df0c72)))) (w 0x1ee2c58a3d0ec6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3763383518156265005075),(1,26296165952681512649531396),(2,13691822215),(3,2040039),(6,572014334126596151),(7,2147663877),(8,30240126607365),(9,11953958589105986699334),(10,3390080793744088858916265813238012479551881221),(12,37936842579973),(14,7674638256168252850309),(15,139103321694353),(17,1613965),(18,77380661398322226696749271),(20,572025875844210720),(21,59243416400315122732539956),(22,3557031965),(23,279253416419786774),(24,4764893191),(25,1139536065151549495),(26,968374535735902355),(28,1135024762365354039),(29,72846340952475784269037701),(30,15436669071),(31,103915459944500),(32,9408920467961310814262),(33,8892375604548789968948),(34,15053106176229332672544),(42,990879889488748561),(44,936843840987472005),(48,130302598029444),(49,1130498624762978356),(50,1148557009912299708),(51,11611185204),(54,837769598262722613),(57,571993285661066193087746924678),(58,4685981958661636407358),(59,32946918338680239438643249),(60,69827377963063),(61,1563332546366049067582500535821303259451308514476502417440),(62,9002857882567748780084),(63,9335065928869056536631),(67,4685981958661636546615),(68,2109625644955752462617124408565766),(70,459414994439020564),(71,1148557009576845537),(72,16106922076),(73,572025878662799413),(74,118208037281844),(76,348491518001465400756475900810715597078581),(78,1153060607929049209),(81,3837386691972967055367),(82,77077212075463598836686900),(83,86321663090740),(84,16443547700),(86,356560885497974196624349511684),(91,47832917008403),(92,3726634149045950914598),(93,3173083187703512612868),(101,8855473100950745129013),(104,534855082268683806469490794558),(108,1085437336030470199),(110,11074052148),(112,1499188),(114,2039862),(115,51131451678741),(116,1139543212379906269),(117,12550823988),(118,77077212061951150754242612),(119,4868323061667661521313334088073349),(120,1967626491485306554722645574828038),(121,15369281588),(122,66497856775238580838645812),(123,9335174032859749687512),(125,2555860942180439221039074365521938),(126,68007870329103000978653317),(127,436899747497435168),(128,1148548762098712766),(129,1819524076029780000),(130,139100905775156),(131,9445872513898733871156),(132,103915527053364),(133,557140121031258947366996328593),(136,9335137999113787392157),(141,6509740049),(143,62128917037073),(149,563012082606710829),(150,3984965149814423920645),(151,1153061708514386092),(152,1148541614736203933),(153,1315106069726666773),(154,139100905914420),(155,77380661308242536896782496),(157,16442687540),(158,77380587498732847335899188),(159,563017027187785773),(160,9445872513899069415476),(161,572025879065714767),(166,2140065532221906542598),(167,30240126795795),(168,68723436593172),(170,1108018014988288175),(173,77077913376038259933241399),(174,1179657),(175,252557299467969041583594192902),(177,10470162465),(178,213859239911468),(179,8301953676907440742550),(180,136904298946775),(181,14905424104259827433478),(182,139103320678416),(184,29140078297108),(185,309501634506863768973258833924),(186,69827377766453),(189,1148557009375387700),(194,5192918373956085552022920720220375),(196,4169459613795531243565),(197,7315234848),(198,42540468488705584999568908849211900029),(200,1148554810285105371),(202,4612235519711314026529),(204,252558508504491642501588156455),(205,572014334193311791),(207,77077876509571710413684926),(209,4685941425712012869679),(211,42041906573270440252408935167459459104),(212,61026586763311),(213,1787959292192882711),(214,633902378396466153429483135184),(215,1148513574035103796),(216,77078208559968937301237943),(217,21104030014091880470053096371689832492),(218,572025878998343733),(220,29319771931444078841339936),(224,4026900497),(228,140203236122769),(230,631414407583770546413858341030),(240,20937795382504471522075606384950853676),(241,1148557009375518772),(242,468429893160804397),(243,423386197420032007),(245,9187564039927376830671),(246,860291444220592181),(247,623994324093756107127457480757),(248,69825095983126),(251,544997684701659233),(253,1143967635693035549),(255,222105577119788),(256,33249297426088228964261943),(258,10470006846),(261,136903559659574),(262,9408979025202364809430),(263,1148557009174143191),(264,8892375604550803234868),(266,2039860),(267,9408979020802506023069),(269,69826370838587),(270,1153061708313092311),(271,74357424422003927817052366),(272,631423777828923343596953010333),(274,30240126795781),(275,77380661434359820882386996),(276,9408979022453854183644),(278,9372026979805838450736),(279,68725651185684),(280,86321663098932),(284,3689632571757957521412),(285,47834259382294),(289,69825498374173),(290,508967238012510225),(291,9445818456959444689053),(292,1148544363515281623),(293,572025878662783005),(294,563003286044237856),(295,37478951172067865758367772),(296,76472859846120726573711412),(297,633901773564567415396318699572),(298,139100905914525),(299,1085494519158644788),(300,2039910),(301,983142),(302,77380144830940816575168676),(303,1148541615004664012),(304,1148553160883421371),(311,69825297080375),(313,3763419539254957621252),(314,140200551833772),(316,34154442039086787814539268),(317,544996034964398118),(319,9408920468511067455663),(322,1148554810352066750),(328,4649047937567345532983),(331,1031444175261311109),(334,53332153065494),(337,609133602644441471966393925640),(339,11954053171846933168177),(340,56630687752199),(341,9445746394416664912029),(343,77077138351537698848776244),(345,240188478467435059386320781341),(346,37480537749705084606398492),(349,224858516987950),(350,1121528813736173783),(354,12913153249393488019533),(355,224306412503116),(356,544992186538917895),(357,4686036006802014248966),(361,33853465129440271045009424),(362,57180846399558),(363,4169432591650964299855),(365,1148550411231813822),(367,9408924968811823866001),(369,572023680042459191),(371,1139535514053419196),(373,38387859393793699971702821),(374,1085497267937902644),(375,544997683829071895),(377,311998673296395312063893397558),(378,4612122919824219668512),(379,1139543211977056444),(381,69827377619015),(382,563003285842657312),(384,70126220757660545743331415),(385,1148557009912316124),(386,9445881502405955821775),(388,68727664902197),(389,1153061708447277239),(390,9408924968811891384480),(391,68723033874464),(392,1139543212379906212),(393,131957436235919),(394,9003074085041039229005),(398,508966138500931663),(399,2535578529554214733636978056986630),(402,4169459613798752854093),(403,4685981958661636489263),(410,4161118240),(413,69827377815599),(416,9408979018055069393053),(417,38387933104204405648506956),(420,77380661434358721370841245),(421,1751949738842415122),(424,47282557001748),(426,85765933948981),(428,9445881515601102069975),(429,792721505079361671),(430,572013784035155975),(431,945856537599049875),(432,8523276317),(433,77380661420850671200747726),(434,5172633488774476053746941877870742),(435,69827377463343),(437,999917878962077846),(439,9335137996365948010660),(440,3691421725),(441,34088551710742),(443,1044961022799544372),(449,441403896880578610),(450,1801492083522560018),(456,436899197472735261),(457,563003284903133229),(460,85770296369245),(464,9150670545726334566416),(466,8892375604547246407816),(467,434205),(468,123709890871453),(470,8892375605649576943782),(478,4685941425715100115014),(482,12913288357382778961998),(484,15101321302),(485,15053011593488519725060),(486,463925193283657781),(490,139095066730549),(493,139102919516317),(494,14499703846868267417644),(495,62126568153133),(498,1148550411634614491),(504,572025878998384695),(512,77380587521266242058166417),(513,9076870067981147463751),(519,68723436593188),(521,77380660763244850986926135),(522,9003056068993060839629),(524,1062977070777794724),(533,468430990793367584),(535,8389001245),(541,1148557008704381135),(544,572019281996062790),(560,53332622827552),(566,34156176249234388490338350),(567,56631157776439),(573,37480832969660160073408558),(574,37480722248663321169739820),(585,122601385541654),(594,53332153065504),(595,631423173033954123608812273836),(611,139103723774005),(619,9445881440825787473975),(629,563017579627978772),(633,391858251249393671),(636,216057591799814),(638,53331481591837),(642,1071984270166614182),(662,3837386693625053306912),(663,1112515566226948150),(670,8389492795),(678,10470006845),(680,1148536114761842854),(691,1153060608667254972),(695,4685972948162437439538),(700,572025878998401077),(702,1148555359436914863),(703,631425893780581545193144631318),(707,1153061708313116862),(708,1139538264443338925),(726,47834259308599),(727,391847256132943900),(728,218254266122244),(730,213858904293420),(731,222652312633348),(732,224851335888900),(735,3350799),(736,222653050953734),(737,4161200147),(738,3219739),(739,1153061708849963198),(741,3252517),(743,3350821),(745,3252519),(746,8707750515283405938852),(747,37782510945688110338900000),(748,216057927548972),(749,68725852823612),(750,217707194990636),(751,216060075294796),(752,222105241501740),(753,224854020571180),(756,68727060865041),(757,18135842856281024290144260),(758,3252549),(759,3318085),(761,3318087),(762,220458121805900),(763,222657145061452),(764,217709342736460),(765,69826371084375),(766,1837518131762454546),(767,3006815),(769,3318097),(770,3318109),(771,3318111),(772,8560329707622524969126),(775,4575211414528572620828),(776,1044962122311188663),(778,192965498683396),(780,32989040254996),(781,544994935452770340),(788,62128917299229),(789,62126567981073),(791,15301812329),(792,131956697145449),(793,508963939007627272),(795,4058752127208035762198),(801,1819516375891632160),(804,255033179546539802133392449540),(805,34155475169369097972744221),(811,311994743623349231121865490508),(812,7896026165962896482324),(813,14905478148554867605533),(820,9297978738109106020405),(833,255033179546553311831286497284),(845,1157562001888608368),(849,633902378470253129724186075168),(850,69827377741886),(851,139103322218524),(852,54981420294173),(853,47832447057940),(854,572024230469492798),(856,7674638256168252833927),(857,224853684822022),(859,1107986124787589149),(860,34088551882774),(861,1148557009912430812),(862,9408839395470833500310),(863,130300450308196),(864,495453140528439366),(868,17114325164),(872,69827377872990),(874,178676478173188),(875,69827377872958),(876,33551454981412405790564396),(877,69827176415287),(879,127008022601863),(880,9408979022453115945148),(881,30240126828564),(882,16980549752),(883,16980549684),(884,3320765255823988736044),(886,572019281996005438),(887,1153060607593439420),(891,69825498669118),(894,274744867983368198),(895,69827377725500),(896,69822679744544),(898,69827377725493),(899,62128917299232),(904,69825498636343),(907,2454426608217461897916756739112964),(908,32989040255012),(909,4169211883928577818630),(911,3837386691975114571785),(912,69822679785510),(913,572025875709927444),(916,307038449662306733038468595740),(919,76473634987712128990503090),(920,7583793169),(921,69825498677335),(922,68723168157725),(923,68723168157716),(924,62128917282848),(925,7584096348),(926,633898146676441616215547707565),(929,495453140528324615),(930,38387490413869084560539692),(931,6510067772),(932,68725986803765),(934,7674638254518985408648),(935,68723637919776),(936,468430991934283783),(937,9408884439714383716527),(939,68723033899040),(940,51682885550135),(941,69826572460119),(943,30240126844950),(944,563017031214342189),(947,8191322743263783526545),(948,74357940935341591244529842),(950,3689619059859966492678),(952,553977392339886100),(953,4612172464368527114300),(955,14831984737),(957,69826572115985),(958,9445881522749001416894),(960,1823975443217399814),(961,1148553160883396798),(963,77077507489113046001041542),(964,468430992873742368),(965,4649007398023202455628),(966,2619698896935045136423),(970,29139205685253),(973,563017031214735420),(974,279805884492008676086373818416),(975,56631157776406),(977,131956831412335),(978,1080981565830127687),(979,56630687973398),(981,9445881507354093748381),(982,495453140528324646),(985,218256749289476),(988,1085494519158989007),(989,77380661402831873436532908),(990,9445881516150925017260),(991,9445881518899099713708),(992,572019281996030039),(993,391851654649405462),(995,69822679752751),(996,38387564173826530413551648),(999,441397847553171511),(1000,8389361723),(1001,9408965508355497582782),(1002,1040453574210543748),(1004,9408884439714182652111),(1006,9408979020804720935127),(1007,5192928280801130306443336580513926),(1008,30239724142614),(1009,68725651120160),(1011,77078356133924276428005582),(1012,468430992672809039),(1015,486445941273698372),(1017,33853944789819433645621292),(1018,8523595835),(1019,3837377684776531107872),(1021,572024229395554336),(1022,69827377455136),(1024,59380540940356),(1025,968378385771675814),(1027,136904230830134),(1030,8892262985418631422092),(1031,309519165997409635185704714246),(1032,69822209974304),(1033,68723436609568),(1035,76473561164703735578198173),(1036,1148557008301646014),(1037,626472622282310627746025013436),(1038,999917878961684551),(1040,633902378211985201893505482950),(1043,1783495277937418316),(1044,14967038078),(1046,6510329873),(1047,572010485164728352),(1048,70126220933327874010955926),(1050,1148544913069760644),(1051,633893310382759229058416877628),(1056,9408961008055680303320),(1061,98531291680774055686422596),(1062,57180980633668),(1063,3837386691975785865248),(1064,140202699579596),(1065,56628540227631),(1066,1148557009375387855),(1067,255033179546539802133392408580),(1068,8302034751047588880529),(1069,51133398310982),(1072,131407076188294),(1073,4021822604766240948252),(1074,9445872513900143747292),(1075,4612194982366663966773),(1079,9003096605238333579428),(1082,3468393257657849970692),(1084,563003285842878496),(1085,563012082338471968),(1087,69826370789398),(1088,3557007382),(1089,6509740052),(1093,9445881521099398504670),(1099,163857),(1102,68723033915428),(1103,631423777164660360175984369734),(1107,4686036006805034360880),(1108,572025879736934455),(1109,9187577559523157352663),(1113,74962477623119650682978439),(1114,1130525566757953671),(1115,30240126771220),(1118,495453140528062471),(1120,1139534415481462938),(1121,1002769818758124531896023425045),(1122,9408852908469007302810),(1125,69822679760918),(1127,69824827285557),(1128,34088551882759),(1130,26642366473),(1131,72845344589573134576918664),(1132,468430990793498671),(1133,9076798003793396162710),(1135,572019281996038231),(1136,34088887181333),(1138,68725986926624),(1140,8301958157414907936913),(1142,3557064723),(1143,68723168157732),(1145,1837528577726980174),(1146,9408924972660920205478),(1147,118478567708927282362368006),(1149,1076479072627450006),(1150,131956831363177),(1151,3691249671),(1152,77380661434359821083853020),(1155,572025879132741702),(1156,9003056068993060470933),(1158,11953958589105315053572),(1160,75264524615086170844102863),(1164,6510051376),(1166,6912925715),(1167,29140346839060),(1172,69825498415159),(1173,103912372445239),(1176,9408852905719624155286),(1178,508963937866604583),(1179,572017629976780822),(1181,544991085618315332),(1182,123709689569425),(1183,140204712927415),(1184,53332622811168),(1186,3763342978061292322820),(1188,572017631654699070),(1189,508967238012510256),(1191,31133160660864922755940356),(1193,10469416981),(1195,3542193746400837730332),(1197,69824827506767),(1199,55528894382125),(1200,1783478785128718412),(1201,47832917008437),(1204,1148550411634647206),(1209,13691822229),(1210,47833453936695),(1211,8388976657),(1213,6510067760),(1217,1153061709118447799),(1224,495453140528382039),(1226,2089231806845364757556692634476548),(1228,572024229798355023),(1229,122408203811973330150506500),(1230,69825901322327),(1232,468427692728123400),(1233,33851730937318613750775817),(1234,8523726907),(1236,68726725271643),(1238,68726724976693),(1241,508967238012370989),(1242,4169459613798215843917),(1243,47832446869511),(1244,3763397025106856566790),(1245,4612235519711716900941),(1246,222109872152620),(1247,572019281995743291),(1249,554003234286264358),(1251,508963938873499696),(1252,7583809553),(1256,69827176546359),(1259,6509723656),(1263,1153061708514443439),(1265,68726725247029),(1267,222105442885678),(1275,16174760113),(1278,62126098341920),(1280,1324114371378864147),(1284,1819524076835577909),(1287,76473450434700800018735264),(1290,10773348928149528936452),(1293,6382978816356022435886),(1298,279805884713302022934367354884),(1299,508966138500735024),(1300,180241),(1307,68726724927508),(1309,572019281996062807),(1310,5172633493308612027649046307143830),(1311,16644489269),(1314,572019281996005467),(1317,1153061709319823535),(1319,72846340961463739788607638),(1321,8264961069979492081717),(1322,468427692258238472),(1325,77380587606848379209236637),(1326,2250741493062791380996),(1328,8707908163812231250052),(1329,1130507972356915350),(1330,4169459613796068098093),(1332,1080963974248079414),(1333,83021651173429),(1335,3726512548007116963846),(1340,69827176570927),(1342,139103322218702),(1343,1499256),(1348,3557031941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cda0efc5c304f1 0x1af433c80ab02e6 0x98c03d85090a86 0x20a4056812103be) (w 0x89442983290c7a 0x19d41b8811d11fe 0x14c41bd856d0ce6 0x104065852703ae)) (q (w 0xbe4360407b8cde 0x26cc16e847d0dd2 0x9a42c58497099a 0xdfc1d8826304ca) (w 0xc7416a878a815b 0x15a41b584690536 0xcd401782330156 0xd4c29380ad0e8e))) (q (q (w 0xec41c683290ada 0x150c08e870706fe 0x1f8438d82b4815b 0xbbc3a882a105ae) (w 0x19e409d80ad0cda 0x2b608e870706fe 0xa9c2a985ef0c85 0x1e2c4e382f9063a)) (q (w 0x153c1ca85a909ae 0x474383837f015a 0x15b433986750e76 0x14c41bd804111fa) (w 0x21841b4404180f6 0x16142c38509116a 0x104337407b8a4e 0x2b617a83ea8083)))) (q (q (q (w 0x32e2c784630d45 0x21541248227059d 0x19220b9c58f0a4e 0x13543e9427982e2) (w 0x10c283812f0d92 0x118c1f1837705da 0xad61c083828087 0x183c13280e702d5)) (q (w 0x257c15a86e90bee 0x11ec3f740e783ae 0xa2414582b7046a 0x1df424b82630d82) (w 0xfbc1f583b10fba 0x213c3fb80a301ce 0x13040658671080a 0x214c2c7854f0a4e))) (q (q (w 0x2b2051c44b03ae 0x7fa056c3990a9a 0xaec146828903ca 0x3fa073c2c70bee) (w 0x10143fb865710b6 0x15b406584a50ce2 0x32e22582a10982 0x28c31e82170cb9)) (q (w 0x21540b982cf005a 0x28e124811d0ce6 0xec4055881d14a9 0x3fe416811b009e) (w 0x179c2ef852d07b9 0xc3c17e819d038e 0x47412087490eae 0xcf4358800a8237))))) (q (q (q (q (w 0x8c40682cf0076 0x74c23180f30086 0xadc04480d48077 0xfbc3f181e10572) (w 0x213c073838f0fa2 0xec33884050f12 0x197447f80950242 0x3fc31c811b01c2)) (q (w 0x28c33c88e5015a 0x104260856d0492 0x112c08e853106f6 0xfa4009403b8ce6) (w 0xaec2f689910bae 0x195c16385f901f6 0x19e421588e510f2 0xa8448e80cb094a))) (q (q (w 0x112c08e803b0cda 0x104260856d0ce6 0x8e44cd86828027 0xc3c144826503fe) (w 0x19ba01dc8ef0482 0xc1c1fe40138026 0x16443f3820f0756 0x740304041879e)) (q (w 0x58c0de85630102 0xa2414381350226 0x98c18981b7060e 0x206410786e70282) (w 0x762c885430fce 0x20c02e806b059d 0x24c2030c93d0d62 0x28f40878509007a)))) (q (q (q (w 0x5f201ec527079e 0x1ac4041805b00d2 0xb341ac821f07ea 0x186293805100c2) (w 0x2c076805301f9 0x1a604a83cf0186 0x8c409180c30079 0x1a6034803c80d7)) (q (w 0xe8c02cc93d00b1 0x48c03580688103 0x3d4040800a80d3 0x182040c05b00d7) (w 0x1b2413b8081039e 0x186091809500d2 0x184034803f0d91 0x226062803c807f))) (q (q (w 0x1cc431c8263024a 0x9f404440a38cea 0x22605182890226 0x155c2678423113d) (w 0x52c1318283101e 0xec063875f0d72 0x26c050801f0cf2 0x75c1b886190c7a)) (q (w 0x1cc431c80890cba 0x23f429383cf0cea 0x18ac31c403b8ce6 0x1041318113024e) (w 0x8fc33c863d1032 0xee33a803b0482 0x454020c8ff0e35 0xf403480ab0c7a)))))) (q (q (q (q (q (w 0xec33a826304d2 0x812034c639024a 0x38432e8069007e 0x1cc400e86390cf2) (w 0x76009803b0cea 0x133c3c081bf0cb5 0x19742e188bd022a 0x98c24b86a708d2)) (q (w 0x83c370856301c2 0x4ec2c885431032 0x28a201fc6750cf2 0x98c034803d0156) (w 0x27240308638807b 0x38432e8123007a 0x74119803f0a9a 0x19d447e80130076))) (q (q (w 0x24fc32e401d8ce6 0x88449e403b80fe 0x1aa41c6863d07f2 0x49444f879b0ab2) (w 0x24fc33c83d704fa 0xde432e86390a52 0x15b429882910e62 0x19b415088fd07ce)) (q (w 0x19e201ec6750ce6 0x19b401e82410076 0x384148865c8077 0xec33983e70ada) (w 0x23f400e866d0026 0xee24282ce803b 0x21542438a7d0acd 0x8ac460403d8b2e)))) (q (q (q (w 0xf425982cf02fa 0x2064107885505ee 0xb6c2e382ce807b 0x1bc167403f8b2e) (w 0x12c40c6830c80c3 0x91c09882cf0666 0x149c1e785970246 0xe8c19982ce80d3)) (q (w 0x48c12387ab07fe 0x298a044c3d70b2e 0x3144c187df02ae 0x19741e7859704fa) (w 0x2402051c013003a 0x9541aa40c394fa 0xf40bd84b30466 0x225c0e3403d841e))) (q (q (w 0x59447f85e50b82 0x454217826903fe 0x744034863d040a 0xf433c812f02fe) (w 0x742cb84c10146 0x254c108403d8026 0x2243df88970a0e 0xe841eb898313be)) (q (w 0x19e4179867108c6 0x104c32e8529127e 0xf433682a106f2 0x15b429886730896) (w 0x742cb84c107ce 0x120c53040138026 0x640088632803b 0xf60d580ce8023))))) (q (q (q (q (w 0x186413281c31329 0x27f40eb87471232 0x2b2034c11d044a 0xb3a044c63d022e) (w 0x1c40dd40a38922 0x2c25981cb02a6 0x19c06e81af0d92 0x2b608b839080e3)) (q (w 0x32e4e382650db1 0x9d425385110399 0x1d4c20385190b12 0x3760ac84590c12) (w 0x39e0ac85050aa1 0x1f64076c339059d 0xf3c4458507035a 0x289207ac3e50b2e))) (q (q (w 0xb3a08dc0110652 0x21542c78227043a 0x16c0e780848277 0x149441040858242) (w 0x95c0aa81ae8283 0x15f20a5c525080e 0x54e29281550a0e 0x55e1e785910185)) (q (w 0x1644373843b0185 0xd92061c3cf0a4a 0x80c10382630156 0x7542858511028a) (w 0xa64010807d02de 0xba424a818f0326 0x2a420b841b1212 0x4c203845901e6)))) (q (q (q (w 0x11a418a847c828b 0x6244a584cd037e 0x5f40cf8219092e 0x114c414827f0d92) (w 0x162432e81d70652 0x101c22c80dd0a32 0x19bc009856d0816 0x100a06ec6790cea)) (q (w 0xc9416a87f7092e 0x235420688ec82c7 0xbfc30682c1099a 0x183c1cf884d05f2) (w 0x1adc383837f02c6 0x14940ac811d0e76 0xca431886710026 0x9120b1c66f0cea))) (q (q (w 0x71408f882d0196 0x7fc0a785b68197 0x257c08e88ff03be 0x58c32e81d70022) (w 0x18c433886750cde 0x16dc321401181ba 0x5fc000811d11fe 0x15b4414827f0f7e)) (q (w 0x19d40098525083e 0x19744778737002e 0x14c42a785a90616 0x633780110482) (w 0x2b427e84a50c95 0x131c0094011822e 0x4ca056c0010cda 0x14f4207815108d6))))))) (q (q (q (q (q (q (w 0xc3c0df85cf0bc6 0x90408e8919008a 0x433680ad0cf2 0x16c2000c6750cde) (w 0x1c1a022c5d31402 0x39a056c8e512c2 0x4c000845d0956 0x124a06ec531147e)) (q (w 0x98c18f81010166 0x1d5c1208289061e 0x19c414d811d0cf2 0x25a447a8435098e) (w 0x1304337852502b2 0x4c000845d0956 0x9ca073c0dd0cda 0x28404d875f03ce))) (q (q (w 0x23405a89630762 0x39c32e81d702b6 0x117420f80dd0cda 0x24fc000c0130002) (w 0x7a402c800a81bb 0x200c36f87670262 0x18e431e812704fa 0xf3c12087310d6e)) (q (w 0x56433a80010a4a 0x16606e86790026 0x8ec4dd846b00ed 0x1344117815109d6) (w 0x25c1a28497099a 0xdf44628783062e 0xea416783f901de 0x14c07e810d00de)))) (q (q (q (w 0x2ac06080bd0016 0xde422988590216 0x1cc431c81270a62 0x149435b863d0482) (w 0x19b413e800107ae 0x56406e867900b2 0x1efa02cc0130cea 0xd041ed8a4b0146)) (q (w 0xdc4336863d0792 0x107c2c8843b07aa 0x197400080130a4a 0x13cc4dc407780b2) (w 0x1e6c05c89ad09d2 0x28e120846b0256 0xbc406d82970015 0xb3c0f788e900ba))) (q (q (w 0x101c22c87d90752 0x16d202ec6df0262 0xe74513860b037e 0x26b44f1853b12ae) (w 0x11ac095879b051e 0x24f402e867110ce 0x25c31c81230262 0xf9c12087370e62)) (q (w 0x114c31e86790cea 0x1cd433a80010026 0x1dc33c80590cba 0x2274051823880bb) (w 0x13cc274813f03ae 0x26c3af81a1128a 0x258c04680b50142 0x1dc33c805d0cda))))) (q (q (q (q (w 0x107c02c865d03ae 0x1cf202cc6750026 0x9843de814113ee 0x1174255852507ae) (w 0x16402ec59707ca 0x384000c0130002 0x12a42ff83c480b3 0x6fc23484cd05fe)) (q (w 0x9fc09a81a71036 0x1cec383838d0762 0x15b4298832908a6 0xd4c33a8013083e) (w 0x1b9c2a1866f023a 0x9c15740778002 0x18e402980570056 0x1cec06587d5071a))) (q (q (w 0x107c298837b08a6 0x19c0bf866f0026 0x20a413f8001035e 0x197403b86790112) (w 0x19d4009856d00b2 0x70c0af40278cde 0xc4db87e104ca 0x3c06985af034e)) (q (w 0x41405a811d019e 0xca422980110c7a 0x1b9c336866f0cea 0x38432e8543083e) (w 0xe01380130002 0x3c47f80450159 0x19b433a80b5023a 0x9c009841f0cde)))) (q (q (q (w 0x16432e80030cf2 0x6bc08480808007 0x1c6a008c125012a 0x70c14985dd0f66) (w 0x10bc3b9826911fe 0x18f42a68205022a 0x14f436f81c90022 0x114c2f4863908d6)) (q (w 0x19e40a286710cea 0xf3c06180590cba 0x4600980010006 0x400986e7011d) (w 0xd6c03540278006 0x6bc08481cf00b6 0x72409283d7014a 0x45413480408057))) (q (q (w 0x18e4015863d040a 0x400980b51452 0x4433680030cea 0x16432e80270cf2) (w 0x136c02980848007 0x3fc44581970c72 0x1c4031805f0212 0x54c31789f702fa)) (q (w 0x52c1308095106a 0x224298837b1052 0x117407a866f0ada 0xc255813b0cf2) (w 0x4600985250002 0x4c00081e30005 0x21e41d88874804f 0x3c0ad84a511ca)))))) (q (q (q (q (q (w 0x9c33c811d016a 0x1974008866d08ba 0x4c000800301c2 0x4c001805d0cde) (w 0x164409b87e68003 0x146424582288007 0x46459800a801f 0x55a009c0eb0ed1)) (q (w 0x9e293820f11f6 0x75c42982791105 0x14c451f402b823a 0x11602789a28083) (w 0x89430c82350055 0x1ecc3af402b823a 0x70c4d282b2809f 0x19cc3d1863d0336))) (q (q (w 0x1c1c33d83bb045a 0x19ea02bc32907de 0x12416540598002 0x1d8427f81b30546) (w 0x37c33c838b0a72 0xe34194834d07b6 0x1ce4383837f0762 0x7dc16e87c880b7)) (q (w 0x1c1c39c87a300bb 0x12408d875e80bf 0x33c069865d0136 0xab41b580ab018a) (w 0x16c167805f083e 0x14c41bd87070762 0x16e33a805907ce 0x14ac15688db059d)))) (q (q (q (w 0xec41bf805706d6 0x2ac00087390e0e 0x16c33a8953019e 0x15e1f3853106f6) (w 0xb4438387c900b1 0x20a02bc67500ae 0x74c3a6405b80c2 0x11c0ae806f066e)) (q (w 0xf6c16889a1059e 0x17e07186790c1e 0x18600081750cf5 0x16e09088d700b5) (w 0x1ecc1a7835f0cb9 0x34c3ca800b012e 0x11c028805301aa 0x18e441381d300b6))) (q (q (w 0xfbc18b832b0642 0x18433c805f07b6 0x15c33d83bb076a 0x25c01a405f8002) (w 0x14c32e80d50016 0x16c36d804700a2 0x19e430783db0a7e 0x433d80e302ea)) (q (w 0xfb418b83eb1282 0x20b418c863903a6 0xd602b805f07da 0xd4c31e895306a1) (w 0xcdc1674035806a 0x1460e988d700b6 0x15e13881a90af5 0x15ea01ac11d0069))))) (q (q (q (q (w 0x205a02dc5750ee2 0x1624527405f8b12 0x101c0ba8679018a 0x186000867b02b2) (w 0x1afc074851900bd 0x6d420386750cf2 0x101c0aa80010cf6 0x17e339852b0cea)) (q (w 0xc44094823f0e31 0x17c31e824b0cf2 0x19d433980610cba 0x18bc229844b08a2) (w 0x401a843f0cf6 0x215408886ba806b 0x11c090805080bf 0x183c1dd8460808f))) (q (q (w 0xe7c302810280a3 0x137c40086be80c3 0xb741ed82cf096a 0x1bdc02882d105b2) (w 0x96c33d811d04d6 0x84c0e5865d00be 0x13042cc846714b6 0x1b94071854f071a)) (q (w 0x20a418140518cee 0xed4522405f8cf6 0x153c19489b500c2 0x1e8c33a825b01c6) (w 0x144003838d00be 0x199a02fc677023a 0x112433a40618426 0x146028805f04b6)))) (q (q (q (w 0xea02fc7c90c51 0x215435d830307b2 0x18f411f81fb0077 0x18e1c682130cba) (w 0x214404c849103d9 0x1aec18180650b1a 0x19628a8523000e 0x19d408b839700bd)) (q (w 0x18c032867b0c7a 0x14633b8051071a 0x9940e180171329 0xa3442987190e6e) (w 0x5e0eb82410e92 0x47412d82130cba 0x39202fc6770cea 0x17c33c40639152))) (q (q (w 0x574160405f80a2 0xa7c24484e5067a 0x171c37482cf0632 0x98c1348265050a) (w 0x19c2032c17f0b26 0x1942728445082a 0xb3c27b85070912 0x98c14285c70b0a)) (q (w 0x20a409781d10e9e 0x119c29182130cba 0x164c08e838f072a 0x19dc02f825b0cf6) (w 0x17c04980e480bf 0x175420c405f8cee 0x1960e884830272 0x146028805f0cf1)))))))) (q (q (q (q (q (q (q (w 0x145423388ab0cdd 0x19e3bd867480bf 0x19c33d83cf0605 0x100410986390cba) (w 0x17c33783750b36 0x3b2033c051071a 0xce4155406b82d2 0x7ac2cf8169059e)) (q (w 0xd8a037c66f06ea 0xf3c1fb8305030a 0x19ec038c5950322 0x19d4337837500c6) (w 0x19e4037800704b6 0x146028838d00ce 0x18e1358a6b01a1 0x1c03840678892))) (q (q (w 0x22dc32e406f86ea 0x1c631e89530426 0x1bc1fb891100d5 0x1ae1ba8595079e) (w 0x14633b805100e1 0x48c1238a0f059d 0xa52037c59d07a2 0xa7c1e0401b8036)) (q (w 0x1de1e8876680e3 0x19bc040c0510121 0x1992041c67706ea 0x113c34840858426) (w 0x19c34740898892 0x84c07b86610d12 0x19e291800708ca 0x19ec003808900c5)))) (q (q (q (w 0x84c03382590cba 0x19e33b80830102 0xc40c80f9004d 0x145433a80670cde) (w 0x2040418677000e 0x19ec454865c8007 0x19e400382130ce6 0x9e33a86770006)) (q (w 0x254c1d48123026d 0x1ec0d8865d0e6e 0x19bc03583cf0b2a 0xc33c8027000e) (w 0xe04080830cee 0x19ea012c0251081 0x51c39040279252 0x18e2033c5b713ce))) (q (q (w 0x47444b80d5008e 0x11c04d8066808f 0x23fc31e8a8907b6 0x19cc013823f023a) (w 0x19ec10980070cba 0x19ec3828678804f 0x11c02f8027008f 0x9e001867700a2)) (q (w 0x5fc03282330ed9 0x23fc09781d70816 0x4742c982130cba 0x2fc3c3404788ce) (w 0xebc397806d0012 0x74424384e505c2 0x2154097834902f2 0x148c28a803b0426))))) (q (q (q (q (w 0x102423383e70b26 0x7fc3a44009800e 0x2a2439b809b0b6e 0xee08e88ff0cf2) (w 0x197401d817f025d 0x164c02380090426 0x2633b8003004e 0x164c00383750049)) (q (w 0x9c00484670cde 0x33a001c6770006 0xb0416380490d66 0xa8408e8879053a) (w 0x235435989d68013 0x21e41db8961058e 0x13e439b4025823a 0x9042ed83c30c26))) (q (q (w 0xe540dc40278552 0x47429c882f1332 0x9f4123803e8077 0x155a01fc5970a52) (w 0x11e29c86ff10c6 0x1062028c159149d 0x4e42418161000a 0x72002c463074a)) (q (w 0xf5c01f401d84ba 0x17e2248086807f 0x19622482a10afd 0x27c11f80030cb1) (w 0x27c355865c80cf 0x18f453f8067022a 0x1f04032867a80cf 0x19b433c80070ce6)))) (q (q (q (w 0x392032c0030cee 0x19b43378065016a 0x19633a80030cee 0x644181800f04bd) (w 0x197404380330cf6 0xeac33a82130892 0x19e403380070ce6 0xc33b866d00ca)) (q (w 0x82c08e8016801f 0xc00780070cfe 0x90432140178cee 0x1c43d85f7010a) (w 0xecc08e800f0cee 0x92019c017076e 0x21ec00480af0166 0x47400784490652))) (q (q (w 0x47438380170066 0x258c24d82008013 0x112415088a9004e 0x201c0038689002f) (w 0x24001867d001e 0x1d6440340278cee 0x1c34480270542 0x24001867d0cee)) (q (w 0x941c985dc8013 0x204c050809b0b62 0x75c35588ff10a6 0x184012c11d0482) (w 0x19dc0038693001e 0x182013c0030d02 0x1a4c3d280270eb2 0xc3408677000e)))))) (q (q (q (q (q (w 0x19b2004c0090d16 0x5c23740278006 0x394003867307ce 0x9c00780090cee) (w 0x233c01340098cea 0x2194283836e801f 0x19e4106867a802f 0x3c00484670006)) (q (w 0x943ac40038cee 0x9634c868f0542 0x1eea019c1ff12c5 0x1d641d883b71436) (w 0x171c16782d1129e 0x26c1318269050a 0x1d3c40988790142 0x19ec08e88830a3e))) (q (q (w 0x2400186730cde 0x1c013800f016a 0x93401d40038cee 0xc32e400f8772) (w 0x98c1eb87ba8007 0x16dc019817f0f86 0x23fc06780a10136 0xb3a019c2a1016a)) (q (w 0x74c16f84e30962 0x18e41eb8247067e 0x19ec28f80330232 0x19cc44088cf0c7a) (w 0x19dc003800908ce 0x197401380b50006 0x1992001c6770426 0x19dc0138007119e)))) (q (q (q (w 0xa400786608067 0xc2cc859f0cd2 0xcc33b80270012 0x3c08e8a52801f) (w 0x9c00480030b3e 0x94335400f8cee 0x1304003800f0d36 0x19dc001859f0b26)) (q (w 0x19dc10980270012 0x260d284288007 0x3e2ee89b9009d 0x6040ce826511fe) (w 0x89414687190512 0x1c043e38198804b 0x9e08e826b0e42 0x1a7447f89fd001d))) (q (q (w 0x9411e8235004e 0x7d2007c11d044a 0xe1c3ce402591c2 0x29e43e38057126a) (w 0xf7c01282351372 0x232c467872111a2 0x1a2c347845304d6 0x3e00181d7001e)) (q (w 0x279c03489290d39 0x28404d88ff0b6e 0x75c0158853023a 0xa60c18a64804f) (w 0xb8c33e837b00c5 0x14c4013868b0d1e 0x3e001800f0896 0xeec2f982d91095))))) (q (q (q (q (w 0x1d6c38381030f92 0x9e08e83290e76 0x19d2019c0350d01 0xc040194027804e) (w 0x114c47e8a6902b2 0xc0078027087e 0x124160400f8cf6 0x1743834027854a)) (q (w 0x47400184990e76 0x19bc007867b0cea 0xa007c0030002 0x14ac29740338002) (w 0x7c02a86388077 0x19e431e86a70246 0x18e2016c00f005a 0x5b200fc63d003e))) (q (q (w 0x3c01686790232 0xbec47986d0809f 0x17bc15384c50bc6 0x1d5c3fe83670dfe) (w 0x1d841208a090612 0x19ec02780558a72 0xdf449e883680af 0x229c02383c90c72)) (q (w 0x4642bc85a10506 0xf9c2988241022a 0x3c027854f08a6 0x19ec02b81130006) (w 0xc8c1a186ec809f 0xc9c1368a790636 0x1342f5405788a6 0x7e202ec0d50092)))) (q (q (q (w 0x186001891f05d6 0x274403a853f00e1 0x109a031c49904d6 0x1ab2032c4250f1a) (w 0x13bc27381f50502 0x1784303806300ca 0x18e22989a500b6 0xc1f380570932)) (q (w 0x19600f867880af 0x15e02b809f0232 0xcb4030809f00c9 0x114c02b89b30052) (w 0xa02bc4990006 0x2432031c49900c6 0x3342db82a50882 0x17bc03180a10136))) (q (q (w 0xc4d284530bc2 0x15c00740638932 0x182016c02d009e 0xb433d40298052) (w 0x1d8419d8062805b 0xf9c33d80550a72 0xb6027800f005a 0xb2014c4990051)) (q (w 0xf5433c402d8066 0x1a82027c02d0067 0x15e1a9807f05c6 0x7d453c821b0299) (w 0x1eb43a184ef09ce 0x19ec24c88df0052 0x114c007804f00ae 0xb0a014c003005a))))))) (q (q (q (q (q (q (w 0xe742fd88d50986 0x17bc30285dd0036 0x9042298a0906ce 0x11c423584730006) (w 0x11ac0ed86a90cf6 0x28dc11781f503f2 0xa40a883e70482 0xf2a00dc02d001e)) (q (w 0x1d0c31b86b30192 0x13c15084991476 0xc229802d0cf6 0x1bfa014c01b0142) (w 0x282402a81951186 0x14e400184530482 0xa400783e70cf6 0x2432007c02d0036))) (q (q (w 0x4007401b8daa 0x32400d400f8006 0x3e00786748037 0x1d1437488d90dad) (w 0x50c4ce89070e46 0xc0a882a10896 0xb602080028053 0xc33780350cd9)) (q (w 0x1061ed806e806b 0x7a027c0590005 0x2740374055912e 0x1adc02a89530b3a) (w 0x5641d6800314fa 0xec33c800f08ba 0xb401a867303fa 0x6d4016c0330cda)))) (q (q (q (w 0xcc0ba86608067 0xc5c49d403b805a 0x1fcc272840d0536 0x5fc0e8889d0c22) (w 0x200c02881d50a1e 0x98c23482dd018a 0x9b413383090dfe 0x5642d182410af2)) (q (w 0x5d4344867d08ba 0x3c26085310076 0xb429c856d0a9e 0xcc32e403b8006) (w 0x2c02988d68067 0x7a4158816700e6 0x43c0bb81d10a22 0x48c52788031062))) (q (q (w 0x18f422e8159018a 0xe9c13186730792 0xc415f400b8af2 0x103446a845114de) (w 0x7e42ee87f303b6 0xb741b3872303ea 0x90437f85390612 0x2c33640318006)) (q (w 0xec016800f0066 0xce0ba866e8017 0x13c40f8895b008d 0x26f4187813f018e) (w 0xe9c13380311186 0x90437f82dd0af2 0xcc1f385390612 0xb4007800b0982))))) (q (q (q (q (w 0xb1402d400b809e 0xafc14f84230662 0xf446a80190586 0x177442b86030c0e) (w 0x61c11a89e70056 0x1b8c30c87210b86 0x112c0eb81a304d6 0x25ea00cc003112e)) (q (w 0x71c202827b0ade 0x5342e585e7142a 0xae00185dd0bb2 0xb60cd826d12f5) (w 0x8d40ed808b0055 0x6444b805d0176 0x1340248171019e 0x112c016811d01aa))) (q (q (w 0x7c33740198006 0x6444b802b8cf2 0x2c1d3800f0982 0xa94164890c8033) (w 0x17742f785b711aa 0xce1f38034805b 0x232c4688a5d0049 0x2840eb81a304d6)) (q (w 0xa9448640258136 0x11438b85ef0b6e 0xa341368267137a 0x35a01dc44b0512) (w 0x1fd42a082230712 0x179c2e285d903b2 0xcc201ec287038e 0xafc486828f077a)))) (q (q (q (w 0x180c2db82a5004e 0x66c01e40278bde 0x33401389bd050e 0xc225803b0232) (w 0x11604d809f0142 0xb6225802d0bc1 0x112c016819b1021 0x18541e040478006)) (q (w 0x14fc4e187e90292 0x128c2bd857709ce 0x334140802713ce 0x11411a80470232) (w 0x26c05080030896 0x8d402340338066 0x7040328034808b 0x6404f8033047a))) (q (q (w 0x6600784c10016 0xb2018c1510061 0x26f2016c33b0ffa 0x464066803d004e) (w 0x90419d844b005a 0xc404d809f0142 0x18e2013c00302ea 0xd44a9865d00ee)) (q (w 0x9c0bf89770cda 0x64018844b004a 0x3c260800b0006 0x12840784019809e) (w 0xee41ae89910f3e 0xc4ce891d0896 0x1ccc2528728804b 0x225c01583b9023a)))))) (q (q (q (q (q (w 0x9e1d3899d0052 0xa600180450075 0x186c278801b0f4d 0x62c146818103e6) (w 0x28448e8029047a 0xa600182a10896 0xafc16083bf05a5 0x46406380cd0f3e)) (q (w 0x267401380250052 0xc150844b0982 0x10142e68a14804b 0x13438f85b709de) (w 0x1aac06780d50166 0x474001891d0896 0x18f401f865c804f 0x19bc1d382910cf6))) (q (q (w 0x94001844b004e 0xd1c3f480fa804f 0x16b43cf863711b2 0x112c05a8963079a) (w 0xa6001891d0542 0xd1c17f800901f5 0x1e7c3d3863709da 0xc48e82a10896)) (q (w 0x6c27c88f68013 0x28401480090166 0xa842608025004e 0x3c00c80030896) (w 0xd5c03a40038016 0xc00940098dda 0x344df824e8017 0xc13582431252)))) (q (q (q (w 0x4e00180e0801f 0x5a00cc0030429 0xc079859d08c6 0x6e454800c802f) (w 0x96000892b0cf5 0x9403e82e712e5 0x1afc1b782ed0a1e 0x102c33d80790cf2)) (q (w 0x3cc26080010152 0x9632e800308c6 0x197400087110cf5 0xb3c1f08010804f) (w 0x4f427f848b014e 0x414083881b0dde 0xc054809507b6 0x44121863c8023))) (q (q (w 0x1e433c83e70b4e 0xc07980010cf6 0x197433686750eee 0x6433b8027004a) (w 0x96001807c8023 0x412013c0030151 0xc12740298006 0xb600182508057)) (q (w 0xdda018c00304ad 0xc07940338006 0xee0018042806b 0x19ba001c00304a5) (w 0xccc00140118022 0x19e42ce801714fa 0x2c16740038022 0x554437817d0902))))) (q (q (q (q (w 0x101c01887b90a56 0xc03c86768017 0x1200bc011057a 0x74400e825d0042) (w 0xd4097803b13be 0x1a7c2cb83cf08c6 0xaf420f801700b2 0x2c34a40058022)) (q (w 0x19ea005c035004e 0x14005800100f2 0xe00882bd0006 0x1633c8361003d) (w 0x19ec01c807f0cd9 0x600180110002 0x4001c0190ced 0x8c28780328003))) (q (q (w 0xd4013802d004a 0x433a400b8052 0x1dec00240018cba 0x600080111152) (w 0x242403c800b0cf1 0x18f420384590246 0x9c00083610ce6 0x6433b80350022)) (q (w 0x2e02c86768003 0x4c32e80190002 0x71c02580d48003 0x2c43d985e50dfa) (w 0x8dc01785dd0b6a 0x1c0414487c70306 0x542fa401184d6 0xe142f285bf0b72)))) (q (q (q (w 0x5608e834b0bfa 0x1f3c202862f0019 0x150413787fb002a 0x1bdc05881830056) (w 0xdcc14485c30f8e 0x9ac03c897b0022 0x47433886770cba 0x36009866f0002)) (q (w 0xcd44fe801b001d 0x1974318826b023a 0x400684c10cee 0x1c4400c80130cde) (w 0x3e009865c801b 0x4338400d801a 0x36006866e802b 0x102008c1150021))) (q (q (w 0x4433c863d0756 0x19b40078079001a 0x362001c0030cea 0x24dc10489750846) (w 0xc32e80b504d6 0x32001c6750026 0x1974001877b000a 0x26a42358670800b)) (q (w 0xfc415d861d0782 0x1a9436b849f093a 0x341f3826b1152 0x197400080050006) (w 0x9ac00440058026 0x1264226800510fe 0x2600780150006 0x14001849d1291))))))))) (q (q (w 0x2514236812c801b 0x127c27781dd1372 0x21fc4658209006e 0x2405a897503e2) (w 0xc226800d016e 0x3c1358005002a 0x1451d80028013 0x260048676801b)) (q (w 0x1c001805f0d21 0x19ca007c001000a 0x36003800f001a 0x343318a3b0cc9) (w 0x2400380050006 0x6400580130002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h28 h32 h36 h42 h44 h58 h59 h64 h79 h92 h100 h106 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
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
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u84 := (R (R (R Z4023 u20 20) u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1358,Z2487,Z3689⟩,⟨Z403,(R u32 Z1609 32),Z2791,Z4129⟩,⟨(R u79 Z764 79),(R u37 Z1974 37),(R u121 Z2936 121),(R u79 Z764 79)⟩,⟨(R u21 Z1077 21),(R u37 Z2281 37),Z3258,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1462 21),Z2610,Z3816⟩,⟨(R u12 Z473 12),(R u36 Z1773 36),Z2823,Z4167⟩,⟨(R u79 Z805 79),(R u36 Z2022 36),(R u121 Z3027 121),(R u79 Z805 79)⟩,⟨(R u21 Z1140 21),Z2358,(R Z3312 u96 96),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1513 32),Z2648,Z3952⟩,⟨(R u79 Z555 79),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2859,(R u79 Z555 79)⟩,⟨Z926,(R Z2058 u100 100),(R u57 Z3118 57),Z926⟩,⟨(R u32 Z1196 32),(R Z2404 u15 15),Z3417,(R u32 Z1196 32)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1548 u96 96),Z2684,Z4056⟩,⟨Z651,(R u101 Z1933 101),Z2909,Z651⟩,⟨(R Z988 u81 81),Z2198,Z3205,(R Z988 u81 81)⟩,⟨(R u121 Z1265 121),(R u79 Z2426 79),Z3524,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3706⟩,⟨(R u1 Z415 1),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2795,Z4134⟩,⟨(R u79 Z772 79),(R u101 Z1995 101),(R u121 Z2940 121),(R u79 Z772 79)⟩,⟨(R u21 Z1083 21),(R u37 Z2291 37),Z3262,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1484 85),(R (R Z2618 u59 59) u179 179),Z3822⟩,⟨(R (R Z509 u76 76) u106 106),Z1785,(R Z2832 u53 53),(R (R Z509 u76 76) u106 106)⟩,⟨Z883,(R u36 Z2028 36),(R u121 Z3038 121),Z883⟩,⟨(R u21 Z1144 21),Z2370,(R Z3316 u96 96),(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1518,(R u36 Z2653 36),Z3959⟩,⟨(R u12 Z567 12),(R u101 Z1889 101),Z2872,(R u12 Z567 12)⟩,⟨Z955,(R u57 Z2080 57),(R u121 Z3143 121),Z955⟩,⟨(R u84 Z1214 84),Z2411,Z3489,(R u84 Z1214 84)⟩⟩,⟨⟨Z332,(R u32 Z1558 32),Z2753,Z4063⟩,⟨Z690,(R u101 Z1937 101),(R u57 Z2924 57),Z690⟩,⟨(R u92 (R u84 Z1029 84) 92),Z2217,Z3209,(R u92 (R u84 Z1029 84) 92)⟩,⟨(R u121 Z1277 121),Z2437,Z3602,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 (R u84 Z1422 84) 92),(R (R Z2563 u58 58) u178 178),Z3747⟩,⟨(R u65 Z446 65),(R u36 Z1725 36),Z2799,Z4141⟩,⟨(R u79 Z776 79),(R u101 Z1999 101),(R u121 Z2944 121),(R u79 Z776 79)⟩,⟨(R u85 Z1109 85),Z2333,Z3293,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1496,Z2639,Z3866⟩,⟨(R u12 Z520 12),Z1811,Z2840,(R u12 Z520 12)⟩,⟨(R (R Z904 u17 17) u20 20),Z2035,Z3052,(R (R Z904 u17 17) u20 20)⟩,⟨(R u85 Z1159 85),Z2382,Z3321,(R u85 Z1159 85)⟩⟩,⟨⟨(R u84 Z173 84),Z1532,(R u36 Z2661 36),Z4040⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1905,(R (R Z2884 u64 64) u184 184),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R (R Z960 u17 17) u20 20),(R u121 Z2109 121),Z3168,(R (R Z960 u17 17) u20 20)⟩,⟨(R u84 Z1221 84),(R u79 Z2415 79),Z3500,(R u84 Z1221 84)⟩⟩,⟨⟨(R u79 Z343 79),Z1571,Z2767,(R (R Z4116 u42 42) u106 106)⟩,⟨Z720,Z1957,(R u57 Z2928 57),Z720⟩,⟨(R u21 Z1044 21),Z2221,Z3227,(R u21 Z1044 21)⟩,⟨Z1293,Z2466,Z3641,Z1293⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1447,Z2590,Z3755⟩,⟨(R u12 Z460 12),(R (R (R Z1760 u97 97) u100 100) u106 106),Z2811,Z4153⟩,⟨(R u32 (R u12 Z794 12) 32),(R u36 Z2016 36),(R u121 Z2977 121),(R u32 (R u12 Z794 12) 32)⟩,⟨Z1129,Z2345,Z3301,Z1129⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1504 32),Z2644,(R (R Z3907 u42 42) u106 106)⟩,⟨Z532,(R u36 Z1825 36),Z2850,Z532⟩,⟨(R u84 Z922 84),Z2051,(R u57 Z3106 57),(R u84 Z922 84)⟩,⟨(R u85 Z1171 85),Z2388,Z3327,(R u85 Z1171 85)⟩⟩,⟨⟨Z285,Z1544,(R u84 Z2677 84),Z4048⟩,⟨(R (R Z642 u5 5) u15 15),(R u37 Z1910 37),Z2897,(R (R Z642 u5 5) u15 15)⟩,⟨(R u84 Z971 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u84 Z971 84)⟩,⟨(R u57 Z1242 57),Z2420,Z3517,(R u57 Z1242 57)⟩⟩,⟨⟨Z383,(R u79 Z1596 79),(R Z2776 u53 53),(R (R Z4122 u42 42) u106 106)⟩,⟨(R u79 Z756 79),(R u37 Z1969 37),(R u121 Z2932 121),(R u79 Z756 79)⟩,⟨(R u85 Z1062 85),(R (R (R Z2273 u76 76) u100 100) u106 106),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1062 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2483,Z3665,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2488,Z3694⟩,⟨Z404,(R u32 Z1614 32),Z2792,Z4131⟩,⟨(R u79 Z765 79),(R Z1983 u167 167),(R u121 Z2937 121),(R u79 Z765 79)⟩,⟨(R u21 Z1078 21),(R u37 Z2284 37),Z3259,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1470 u157 157),Z2613,Z3817⟩,⟨(R Z484 u42 42),(R u36 Z1774 36),Z2824,(R Z484 u42 42)⟩,⟨(R u79 Z807 79),(R u36 Z2023 36),(R u121 Z3028 121),(R u79 Z807 79)⟩,⟨(R u21 Z1141 21),Z2359,(R Z3313 u96 96),(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1514 32),Z2649,Z3953⟩,⟨(R u79 Z556 79),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2862,(R u79 Z556 79)⟩,⟨Z927,(R Z2060 u100 100),(R u121 Z3132 121),Z927⟩,⟨(R u32 Z1197 32),(R Z2406 u15 15),Z3427,(R u32 Z1197 32)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1553,(R u84 Z2686 84),Z4057⟩,⟨Z671,(R u101 Z1934 101),Z2910,Z671⟩,⟨(R u92 (R u84 Z1017 84) 92),Z2201,Z3206,(R u92 (R u84 Z1017 84) 92)⟩,⟨(R u121 Z1268 121),(R u79 Z2427 79),Z3525,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u92 Z1372 92),Z2541,Z3742⟩,⟨(R u1 Z421 1),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2796,Z4137⟩,⟨(R u79 Z773 79),(R u101 Z1996 101),(R u121 Z2941 121),(R u79 Z773 79)⟩,⟨(R u21 Z1085 21),Z2325,Z3263,(R u21 Z1085 21)⟩⟩,⟨⟨Z87,(R u85 Z1487 85),(R (R Z2619 u59 59) u179 179),Z3823⟩,⟨Z512,(R Z1791 u33 33),Z2837,Z512⟩,⟨Z901,(R u36 Z2029 36),(R u121 Z3039 121),Z901⟩,⟨(R Z1154 u151 151),Z2371,Z3317,(R Z1154 u151 151)⟩⟩,⟨⟨(R u12 Z152 12),Z1519,(R u36 Z2655 36),Z3960⟩,⟨(R u12 Z570 12),(R u101 Z1891 101),Z2875,(R u12 Z570 12)⟩,⟨Z956,(R (R Z2086 u33 33) u42 42),(R u121 Z3144 121),Z956⟩,⟨(R u84 Z1215 84),(R u79 Z2412 79),Z3491,(R u84 Z1215 84)⟩⟩,⟨⟨Z333,(R u32 Z1560 32),Z2764,Z4064⟩,⟨Z702,(R u101 Z1938 101),(R u57 Z2925 57),Z702⟩,⟨(R u92 (R u84 Z1033 84) 92),Z2218,Z3210,(R u92 (R u84 Z1033 84) 92)⟩,⟨(R u121 Z1280 121),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3613,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u92 (R u84 Z1429 84) 92),(R (R Z2565 u58 58) u178 178),Z3752⟩,⟨(R u65 Z449 65),(R u36 Z1728 36),(R Z2802 u117 117),Z4150⟩,⟨Z777,(R u101 Z2000 101),(R u121 Z2945 121),Z777⟩,⟨(R u85 Z1111 85),Z2339,Z3295,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1500,Z2641,Z3868⟩,⟨(R u12 Z521 12),(R (R Z1813 u97 97) u100 100),Z2841,(R u12 Z521 12)⟩,⟨(R (R Z906 u17 17) u20 20),Z2045,(R u92 Z3097 92),(R (R Z906 u17 17) u20 20)⟩,⟨(R u85 Z1166 85),Z2383,Z3322,(R u85 Z1166 85)⟩⟩,⟨⟨(R u84 Z179 84),Z1533,(R u36 Z2664 36),Z4041⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u37 Z1906 37),(R (R Z2885 u64 64) u184 184),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u84 Z968 84),Z2170,Z3178,(R u84 Z968 84)⟩,⟨(R u84 Z1227 84),Z2416,Z3501,(R u84 Z1227 84)⟩⟩,⟨⟨(R Z349 u69 69),(R u79 Z1591 79),Z2768,(R (R Z4117 u42 42) u106 106)⟩,⟨Z721,(R u37 Z1959 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z721⟩,⟨(R u21 Z1046 21),Z2222,Z3231,(R u21 Z1046 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2467,Z3649,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1449 21),Z2591,Z3756⟩,⟨(R u12 Z462 12),Z1765,Z2812,Z4163⟩,⟨(R u12 Z795 12),(R u36 Z2017 36),(R u121 Z2979 121),(R u12 Z795 12)⟩,⟨(R u21 Z1130 21),Z2349,Z3302,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1507,Z2645,Z3911⟩,⟨(R Z538 u15 15),(R u36 Z1828 36),(R Z2854 u117 117),(R Z538 u15 15)⟩,⟨(R u84 Z923 84),Z2052,(R u57 Z3111 57),(R u84 Z923 84)⟩,⟨Z1180,Z2390,Z3328,Z1180⟩⟩,⟨⟨Z287,Z1545,Z2678,Z4049⟩,⟨(R u79 Z645 79),(R u37 Z1911 37),Z2899,(R u79 Z645 79)⟩,⟨(R u84 Z972 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u84 Z972 84)⟩,⟨(R u57 Z1245 57),(R u79 Z2421 79),Z3519,(R u57 Z1245 57)⟩⟩,⟨⟨Z400,Z1597,(R Z2777 u53 53),(R (R Z4123 u42 42) u106 106)⟩,⟨(R u79 Z757 79),(R u37 Z1970 37),(R u121 Z2933 121),(R u79 Z757 79)⟩,⟨(R u85 Z1066 85),(R (R (R Z2275 u76 76) u100 100) u106 106),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1066 85)⟩,⟨Z1339,Z2484,Z3666,Z1339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2490 57),Z3697⟩,⟨Z405,(R u32 Z1620 32),Z2793,Z4132⟩,⟨(R u79 Z766 79),(R u101 Z1985 101),(R u121 Z2938 121),(R u79 Z766 79)⟩,⟨(R u21 Z1080 21),(R u37 Z2287 37),Z3260,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1475 85),(R (R Z2615 u59 59) u179 179),Z3820⟩,⟨Z491,(R u36 Z1775 36),(R Z2829 u53 53),Z491⟩,⟨(R u79 Z812 79),Z2025,(R u121 Z3036 121),(R u79 Z812 79)⟩,⟨(R u21 Z1142 21),Z2365,(R Z3314 u96 96),(R u21 Z1142 21)⟩⟩,⟨⟨Z139,(R u32 Z1515 32),(R u36 Z2650 36),Z3954⟩,⟨(R u79 Z557 79),(R u37 Z1875 37),Z2863,(R u79 Z557 79)⟩,⟨Z936,Z2064,(R u121 Z3137 121),Z936⟩,⟨(R u32 Z1202 32),(R Z2408 u15 15),Z3443,(R u32 Z1202 32)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u32 Z1554 32),(R u84 Z2688 84),Z4058⟩,⟨Z674,(R u101 Z1935 101),Z2911,Z674⟩,⟨(R u92 (R u84 Z1020 84) 92),Z2205,Z3207,(R u92 (R u84 Z1020 84) 92)⟩,⟨(R u121 Z1271 121),(R u79 Z2428 79),Z3545,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨Z35,(R u92 Z1373 92),Z2560,Z3745⟩,⟨(R Z429 u137 137),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2797,Z4139⟩,⟨(R u79 Z774 79),(R u101 Z1997 101),(R u121 Z2942 121),(R u79 Z774 79)⟩,⟨(R u85 Z1104 85),Z2329,Z3291,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1490 85),Z2630,Z3825⟩,⟨(R u12 Z515 12),Z1808,Z2838,(R u12 Z515 12)⟩,⟨Z902,(R u36 Z2030 36),(R u121 Z3040 121),Z902⟩,⟨(R u85 Z1156 85),Z2375,Z3318,(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1520,Z2658,Z4034⟩,⟨(R u12 Z576 12),(R u101 Z1895 101),(R (R Z2880 u64 64) u184 184),(R u12 Z576 12)⟩,⟨(R (R Z957 u17 17) u20 20),(R u121 Z2102 121),(R u121 Z3150 121),(R (R Z957 u17 17) u20 20)⟩,⟨Z1218,Z2413,Z3495,Z1218⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1562 32),Z2765,(R (R Z4114 u42 42) u106 106)⟩,⟨Z718,(R u101 Z1939 101),(R u57 Z2926 57),Z718⟩,⟨(R u92 (R u84 Z1035 84) 92),Z2219,Z3211,(R u92 (R u84 Z1035 84) 92)⟩,⟨(R Z1282 u81 81),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3635,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u92 (R u84 Z1435 84) 92),Z2588,Z3753⟩,⟨Z455,(R (R Z1737 u33 33) u42 42),(R Z2803 u117 117),Z4151⟩,⟨(R u32 (R u12 Z789 12) 32),Z2009,(R u121 Z2973 121),(R u32 (R u12 Z789 12) 32)⟩,⟨(R u85 Z1112 85),Z2343,Z3296,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1501 32),Z2642,Z3896⟩,⟨(R u12 Z522 12),(R (R Z1814 u97 97) u100 100),Z2842,(R u12 Z522 12)⟩,⟨(R u84 Z920 84),Z2046,Z3099,(R u84 Z920 84)⟩,⟨(R u85 Z1168 85),Z2385,Z3323,(R u85 Z1168 85)⟩⟩,⟨⟨Z247,Z1536,Z2674,Z4043⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u37 Z1907 37),Z2887,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R u84 Z969 84),Z2181,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u84 Z969 84)⟩,⟨Z1235,(R u79 Z2417 79),Z3505,Z1235⟩⟩,⟨⟨(R Z375 u136 136),Z1592,Z2770,(R (R Z4120 u42 42) u106 106)⟩,⟨Z723,(R u37 Z1960 37),(R u121 Z2930 121),Z723⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2255,(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2478,Z3661,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1452 21),Z2593,Z3757⟩,⟨(R u12 Z470 12),(R u36 Z1770 36),Z2814,Z4164⟩,⟨(R u32 (R u12 Z796 12) 32),Z2019,(R u121 Z2981 121),(R u32 (R u12 Z796 12) 32)⟩,⟨(R u21 Z1131 21),(R Z2351 u42 42),Z3304,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1511 32),Z2646,(R (R Z3950 u42 42) u106 106)⟩,⟨(R u79 Z550 79),(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z2855 u117 117),(R u79 Z550 79)⟩,⟨(R u84 Z924 84),Z2053,(R u57 Z3112 57),(R u84 Z924 84)⟩,⟨Z1182,Z2394,Z3385,Z1182⟩⟩,⟨⟨Z288,Z1546,(R u84 Z2680 84),(R (R Z4054 u42 42) u106 106)⟩,⟨(R u79 Z647 79),(R u37 Z1913 37),Z2906,(R u79 Z647 79)⟩,⟨Z980,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3200,Z980⟩,⟨(R u57 Z1248 57),(R u79 Z2424 79),Z3521,(R u57 Z1248 57)⟩⟩,⟨⟨Z401,(R u79 Z1598 79),(R Z2778 u53 53),Z4124⟩,⟨(R u79 Z761 79),(R u37 Z1971 37),(R u121 Z2934 121),(R u79 Z761 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2276,Z3239,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1341,Z2485,Z3668,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2516 121),Z3703⟩,⟨(R u1 Z408 1),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2794,Z4133⟩,⟨(R u79 Z770 79),(R u101 Z1987 101),(R u121 Z2939 121),(R u79 Z770 79)⟩,⟨(R u21 Z1081 21),(R u37 Z2290 37),Z3261,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1481 85),(R (R Z2616 u59 59) u179 179),Z3821⟩,⟨Z502,Z1782,(R Z2830 u53 53),Z502⟩,⟨Z818,Z2026,(R u121 Z3037 121),Z818⟩,⟨(R u21 Z1143 21),Z2369,(R Z3315 u96 96),(R u21 Z1143 21)⟩⟩,⟨⟨Z141,(R u32 Z1516 32),Z2652,Z3957⟩,⟨(R u12 Z566 12),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2866,(R u12 Z566 12)⟩,⟨Z954,(R u57 Z2076 57),(R u121 Z3138 121),Z954⟩,⟨(R Z1205 u20 20),Z2409,Z3488,(R Z1205 u20 20)⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1557 32),(R u84 Z2691 84),Z4061⟩,⟨Z684,(R u101 Z1936 101),(R u57 Z2923 57),Z684⟩,⟨(R u92 (R u84 Z1023 84) 92),Z2211,Z3208,(R u92 (R u84 Z1023 84) 92)⟩,⟨(R u121 Z1274 121),Z2435,Z3546,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1393,(R (R Z2562 u58 58) u178 178),Z3746⟩,⟨(R u65 Z437 65),(R u36 Z1724 36),Z2798,Z4140⟩,⟨(R u79 Z775 79),(R u101 Z1998 101),(R u121 Z2943 121),(R u79 Z775 79)⟩,⟨(R u85 Z1106 85),Z2332,Z3292,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1493 85),Z2636,Z3854⟩,⟨(R u12 Z516 12),Z1809,Z2839,(R u12 Z516 12)⟩,⟨Z903,Z2031,(R u121 Z3041 121),Z903⟩,⟨(R u85 Z1157 85),(R Z2377 u106 106),Z3319,(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1525,(R u36 Z2659 36),(R (R Z4039 u42 42) u106 106)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2881 u64 64) u184 184),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R (R Z959 u17 17) u20 20),(R u121 Z2106 121),Z3158,(R (R Z959 u17 17) u20 20)⟩,⟨(R u84 Z1220 84),Z2414,Z3496,(R u84 Z1220 84)⟩⟩,⟨⟨(R u79 Z335 79),Z1566,Z2766,(R (R Z4115 u42 42) u106 106)⟩,⟨Z719,(R u101 Z1941 101),(R u57 Z2927 57),Z719⟩,⟨(R u84 Z1038 84),Z2220,Z3226,(R u84 Z1038 84)⟩,⟨Z1288,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3639,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u92 (R Z1443 u76 76) 92) u96 96),Z2589,Z3754⟩,⟨Z459,Z1757,Z2806,Z4152⟩,⟨(R u32 Z793 32),Z2011,(R u121 Z2974 121),(R u32 Z793 32)⟩,⟨Z1128,Z2344,Z3298,Z1128⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1503 32),Z2643,Z3901⟩,⟨Z528,(R u36 Z1819 36),Z2849,Z528⟩,⟨(R u84 Z921 84),Z2047,Z3105,(R u84 Z921 84)⟩,⟨(R u85 Z1170 85),Z2387,Z3325,(R u85 Z1170 85)⟩⟩,⟨⟨Z284,Z1543,Z2675,Z4046⟩,⟨(R (R Z640 u5 5) u15 15),(R u37 Z1908 37),Z2895,(R (R Z640 u5 5) u15 15)⟩,⟨(R u84 Z970 84),Z2188,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u84 Z970 84)⟩,⟨(R u57 Z1239 57),(R u79 Z2418 79),Z3506,(R u57 Z1239 57)⟩⟩,⟨⟨(R Z379 u136 136),(R u79 Z1595 79),Z2773,(R (R Z4121 u42 42) u106 106)⟩,⟨(R u79 Z751 79),(R u37 Z1961 37),(R u121 Z2931 121),(R u79 Z751 79)⟩,⟨(R u85 Z1060 85),(R (R (R Z2271 u76 76) u100 100) u106 106),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1060 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2482,Z3663,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1456 21),Z2594,Z3810⟩,⟨(R u12 Z471 12),(R u36 Z1771 36),Z2815,Z4166⟩,⟨(R u32 Z797 32),Z2020,(R u121 Z3026 121),(R u32 Z797 32)⟩,⟨(R u21 Z1133 21),(R Z2354 u42 42),Z3307,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1512 32),Z2647,Z3951⟩,⟨(R u79 Z551 79),(R (R (R u36 Z1842 36) u44 44) u164 164),(R Z2856 u117 117),(R u79 Z551 79)⟩,⟨(R u84 Z925 84),Z2057,(R u57 Z3117 57),(R u84 Z925 84)⟩,⟨(R u32 Z1191 32),Z2399,Z3390,(R u32 Z1191 32)⟩⟩,⟨⟨Z290,(R Z1547 u96 96),(R u84 Z2682 84),Z4055⟩,⟨(R u79 Z648 79),(R u101 Z1932 101),Z2907,(R u79 Z648 79)⟩,⟨Z981,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3204,Z981⟩,⟨(R u57 Z1251 57),Z2425,Z3522,(R u57 Z1251 57)⟩⟩,⟨⟨Z402,(R u79 Z1599 79),Z2790,Z4126⟩,⟨(R u79 Z763 79),(R u37 Z1972 37),(R u121 Z2935 121),(R u79 Z763 79)⟩,⟨Z1076,(R u37 Z2278 37),Z3242,Z1076⟩,⟨Z1352,Z2486,Z3670,Z1352⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
