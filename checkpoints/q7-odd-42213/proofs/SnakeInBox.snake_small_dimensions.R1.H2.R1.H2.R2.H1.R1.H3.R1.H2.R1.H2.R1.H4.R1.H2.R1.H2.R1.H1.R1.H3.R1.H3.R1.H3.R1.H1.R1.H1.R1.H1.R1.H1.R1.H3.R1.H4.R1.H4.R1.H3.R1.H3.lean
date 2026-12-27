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
private def s2715732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469859356) (lf 57349) (lf 57349)) (lf 15637749897) (lf 15906480325) (lf 132507057627309)) (node (node (lf 112711552966797) (lf 131953610063926) (lf 112711552966797) (lf 112711552966797)) (lf 132503030849705) (lf 6241689621) (lf 2023635)) (node (lf 5838921751) (lf 16845873339) (lf 69825364451415) (lf 69826371108926)) (node (lf 270365) (lf 565253) (lf 1892455) (lf 3342663))) (node (node (node (lf 2483101701) (lf 14362632278) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 4058707078566841466894) (lf 110621361578709332567638062)) (node (node (lf 114908697043081) (lf 16107724912) (lf 114908697043081) (lf 114908697043081)) (lf 12550840499) (lf 118211661586583) (lf 16712130791)) (node (lf 2147663892) (lf 103916399665309) (lf 17114587355) (lf 17249018081)) (node (lf 811043) (lf 98531217821735768159698950) (lf 8781695141208057757862) (lf 3211615))) (node (node (node (lf 1105927) (lf 12215189558) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 53331750412305) (lf 62129856946257)) (node (node (lf 10403094675) (lf 15772418144) (lf 10403094675) (lf 10403094675)) (lf 12148056213) (lf 6376087635) (lf 2056315)) (node (lf 33537319477269) (lf 11732696719070832541742) (lf 123710025179345) (lf 3293463)) (node (lf 125905424130181) (lf 647245) (lf 136904835916005) (lf 3342703))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 132506252353681) (lf 9445818464106941382832)) (node (node (lf 3556941829) (lf 16108052592) (lf 3556941829) (lf 3556941829)) (lf 16711606441) (lf 6241755165) (lf 17248919741)) (node (lf 10805797007) (lf 4161142816) (lf 106993846205060452603936802) (lf 3244331)) (node (lf 127004935774343) (lf 1925327) (lf 1007723) (lf 126453501706256)))) (node (node (node (node (lf 1106053) (lf 139648446742556) (lf 1106053) (lf 1106053)) (lf 876591) (lf 15906480269) (lf 15906480301)) (node (node (lf 113809185431687) (lf 14362894422) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833297) (lf 6174572564) (lf 2056371)) (node (lf 12282159251) (lf 12550824091) (lf 12913288357382577635406) (lf 9445881521099734106302)) (node (lf 270353) (lf 6778560517) (lf 495453140528414790) (lf 3260747))) (node (node (node (lf 4630814725) (lf 15435874339) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 14027448463) (lf 140203907735759)) (node (node (lf 7674638247921714299016) (lf 17047249022) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550824083) (lf 9076798002144061571222) (lf 17114783959)) (node (lf 1269787) (lf 12685058221) (lf 17114587343) (lf 3162371)) (node (lf 1859747) (lf 127008023044231) (lf 1908841) (lf 3318163))) (node (node (node (lf 2617434119) (lf 15033761888) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 53331750395921) (lf 508967238281003088)) (node (node (lf 12013756563) (lf 126459138850916) (lf 12013756563) (lf 12013756563)) (lf 34088551858214) (lf 14967087323) (lf 2089211)) (node (lf 3394471143134332141588) (lf 12819292335) (lf 141302345474265) (lf 3326235)) (node (lf 8412526040113757855906) (lf 647235) (lf 136904835915945) (lf 3277179))) (node (node (node (lf 139273) (lf 15772057652) (lf 139273) (lf 139273)) (lf 12819226767) (lf 1728595) (lf 1007667)) (node (node (lf 3557007381) (lf 17047576702) (lf 3557007381) (lf 3557007381)) (lf 16644489384) (lf 14832853149) (lf 1153058959936815292)) (node (lf 12819062927) (lf 581699) (lf 55531981545509) (lf 3178801)) (node (lf 127005875298439) (lf 1679437) (lf 2056427) (lf 139647641436176)))) (node (node (node (node (lf 1204359) (lf 12080930868) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 6376005711) (lf 62129856897103)) (node (node (lf 13892706439) (lf 15302418532) (lf 13892706439) (lf 13892706439)) (lf 1466419) (lf 51682885648406) (lf 9224480056518695862450)) (node (lf 14429642887) (lf 4094124085) (lf 123710025162959) (lf 9408965512754617893054)) (node (lf 10805813393) (lf 1630279) (lf 131407277777095) (lf 3293521))) (node (node (node (lf 13221568645) (lf 1925283) (lf 13221568645) (lf 13221568645)) (lf 4094009357) (lf 16040845519) (lf 140203773452463)) (node (node (lf 1204243) (lf 14362173526) (lf 1204243) (lf 1204243)) (lf 33538661720085) (lf 136904298930391) (lf 16577650871)) (node (lf 12550643867) (lf 1564735) (lf 53332690051105) (lf 3252619)) (node (lf 55528894275589) (lf 4765294601) (lf 66528037642343) (lf 3342691))) (node (node (node (lf 11208302727) (lf 1925288) (lf 11208302727) (lf 11208302727)) (lf 3154436111) (lf 62128917192721) (lf 508966138500743216)) (node (node (lf 1946329107) (lf 136354743648356) (lf 1946329107) (lf 1946329107)) (lf 12282388647) (lf 9224371956933029675162) (lf 17114816699)) (node (lf 121508719730829) (lf 1144019321196298414) (lf 9445746397716005191888) (lf 3326245)) (node (lf 56628540137479) (lf 876635) (lf 136905372803241) (lf 10939924496))) (node (node (node (lf 1155085) (lf 12214362166) (lf 1155085) (lf 1155085)) (lf 1450033) (lf 6107619411) (lf 67076786634802)) (node (lf 85771907383428) (lf 8254890043) (lf 14832738461) (lf 1153055660864929980)) (node (lf 855771900466610318) (lf 1630403) (lf 468429893160960036) (lf 3309875)) (node (lf 11342766245) (lf 6241755205) (lf 62129722466349) (lf 98966515908636)))) (node (node (node (node (lf 1597587) (lf 1597475) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 5302181903) (lf 69826438291535)) (node (node (lf 26939175837705) (lf 1925187) (lf 26939175837705) (lf 26939175837705)) (lf 3959873587) (lf 119311441748167) (lf 2007269)) (node (lf 2214780949) (lf 4094074909) (lf 15101321423) (lf 141304358969585)) (node (lf 1335331) (lf 5839052807) (lf 127008828350631) (lf 3277149))) (node (node (node (lf 11074183301) (lf 16644333688) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 1712209) (lf 8855513644349823500462)) (node (node (lf 3422740499) (lf 139652339056726) (lf 3422740499) (lf 3422740499)) (lf 32988905898004) (lf 1794139) (lf 16712130777)) (node (lf 14698373275) (lf 8523341879) (lf 53332622835744) (lf 3326211)) (node (lf 95119098552453) (lf 57179973926980) (lf 7584161893) (lf 3309933))) (node (node (node (lf 11208417415) (lf 100067638165556) (lf 11208417415) (lf 11208417415)) (lf 4058562945784431820814) (lf 132505178595473) (lf 9445818464107210014928)) (node (node (lf 3556941843) (lf 131956831289446) (lf 3556941843) (lf 3556941843)) (lf 12282290327) (lf 6241869853) (lf 16846266557)) (node (lf 8117414157133615939724) (lf 4094042145) (lf 9445746397715736690848) (lf 3309863)) (node (lf 100617059377319) (lf 1794253) (lf 1925227) (lf 13087408144))) (node (node (node (lf 112709673787525) (lf 125356540198966) (lf 112709673787525) (lf 112709673787525)) (lf 7583703085) (lf 14698569875) (lf 2007251)) (node (lf 3691175955) (lf 3959840795) (lf 69825498701915) (lf 69826438225983)) (node (lf 999903581619536014) (lf 630853) (lf 8707908163813707907236) (lf 3211591)) (node (lf 15637749927) (lf 14832771277) (lf 132507057823949) (lf 117658213859356))))) (node (node (node (node (node (lf 155653) (lf 15771861020) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 13758931085) (lf 15906676941)) (node (node (lf 918828891648401540) (lf 136351656640566) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030849681) (lf 6174687300) (lf 2023603)) (node (lf 47832446984211) (lf 12819325107) (lf 69825364418639) (lf 140204578824383)) (node (lf 6509830173) (lf 6778560517) (lf 61029808365607) (lf 3162443))) (node (node (node (lf 4630585349) (lf 15033172003) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 14027448519) (lf 140203907735783)) (node (node (lf 114910844559501) (lf 16643981379) (lf 114910844559501) (lf 114910844559501)) (lf 12148170899) (lf 122609976533143) (lf 16712130775)) (node (lf 1476558856) (lf 12685107381) (lf 140202699579599) (lf 17248952545)) (node (lf 1351843) (lf 127008023109831) (lf 9076843046387410583718) (lf 3244383))) (node (node (node (lf 1543577607) (lf 1376323) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 6510223437) (lf 62129856946225)) (node (node (lf 14161191059) (lf 131956428636256) (lf 14161191059) (lf 14161191059)) (lf 9002857884217955877012) (lf 8255168603) (lf 8523833435)) (node (lf 51131384602653) (lf 12819325111) (lf 141302345490649) (lf 3195163)) (node (lf 125906229502117) (lf 630851) (lf 128108608659625) (lf 3252619))) (node (node (node (lf 73735) (lf 125356405981236) (lf 73735) (lf 73735)) (lf 12819226791) (lf 1080987069898670284) (lf 9445818463007429755056)) (node (node (lf 172037) (lf 16643981419) (lf 172037) (lf 172037)) (lf 16711590057) (lf 12839366271999406604316) (lf 17248788669)) (node (lf 12819112091) (lf 4026925088) (lf 15504023779) (lf 3260715)) (node (lf 100617059360903) (lf 1794243) (lf 1941739) (lf 15771762704)))) (node (node (node (node (lf 1204357) (lf 1376291) (lf 1204357) (lf 1204357)) (lf 876603) (lf 8707854109071898083468) (lf 8855504637150434525356)) (node (node (lf 11745239183) (lf 15033172035) (lf 11745239183) (lf 11745239183)) (lf 132503030800529) (lf 1761367) (lf 1859795)) (node (lf 14429642899) (lf 16845856923) (lf 123710025195735) (lf 9445881521099733975230)) (node (lf 6509830161) (lf 125907840311429) (lf 495453140528414758) (lf 3293515))) (node (node (node (lf 9463472261) (lf 15436374118) (lf 9463472261) (lf 9463472261)) (lf 4094009381) (lf 14966972615) (lf 140203907735727)) (node (node (lf 7674638256168252850316) (lf 123159664394326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 6863008549520194945170) (lf 9076770979996205891734) (lf 17114783927)) (node (lf 1270064576834273307) (lf 12685058205) (lf 9371954918371161194702) (lf 3187075)) (node (lf 1351717) (lf 963883583311200390) (lf 62129454243941) (lf 3342687))) (node (node (node (lf 4764917767) (lf 15302197348) (lf 4764917767) (lf 4764917767)) (lf 4228259887) (lf 7584096337) (lf 508967238281003056)) (node (node (lf 14161240211) (lf 15301697636) (lf 14161240211) (lf 14161240211)) (lf 34088551858198) (lf 14832853147) (lf 2056411)) (node (lf 88521223397525) (lf 140200551833775) (lf 123709890961569) (lf 3178789)) (node (lf 8412490009117514285188) (lf 745551) (lf 136905372803301) (lf 3342715))) (node (node (node (lf 92918464454791) (lf 131953475846196) (lf 92918464454791) (lf 92918464454791)) (lf 16040583343) (lf 712787) (lf 811091)) (node (node (lf 3556941829) (lf 136355548954736) (lf 3556941829) (lf 3556941829)) (lf 16644473000) (lf 15101305037) (lf 1153058959936684220)) (node (lf 12819030159) (lf 680003) (lf 59930162274341) (lf 3211569)) (node (lf 6715398561535624495238) (lf 5436448837) (lf 1941613) (lf 10469269532)))) (node (node (node (node (lf 1335431) (lf 12214255651) (lf 1335431) (lf 1335431)) (lf 1532077) (lf 7449747535) (lf 62129856897071)) (node (node (lf 13892968591) (lf 15435874371) (lf 13892968591) (lf 13892968591)) (lf 3691421747) (lf 47834259308566) (lf 2040053)) (node (lf 14429905047) (lf 4094124061) (lf 140202833862871) (lf 17249067257)) (node (lf 15100813469) (lf 5839118407) (lf 131407277777063) (lf 3178845))) (node (node (node (lf 10000375941) (lf 16107044899) (lf 10000375941) (lf 10000375941)) (lf 7315365933) (lf 14966972559) (lf 131407143362735)) (node (node (lf 1543675923) (lf 15772336214) (lf 1543675923) (lf 1543675923)) (lf 32988906012708) (lf 15034163414) (lf 9372063017957162926262)) (node (lf 14698127515) (lf 4228341815) (lf 53332689952801) (lf 3260675)) (node (lf 10773132750418740527108) (lf 5436399625) (lf 7584161895) (lf 3178861))) (node (node (node (lf 13355786375) (lf 16107503728) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 101553901350691461298487312) (lf 141303419363565)) (node (node (lf 3556941843) (lf 139653278580836) (lf 3556941843) (lf 3556941843)) (lf 12282388631) (lf 1810525) (lf 16846119099)) (node (lf 6936696433977169445004) (lf 4228358193) (lf 8302034753247350751392) (lf 3162407)) (node (lf 10846928735012479320070) (lf 12175328519692063703106) (lf 1080992019110461608) (lf 11275468816))) (node (node (node (lf 9887797121270329483268) (lf 13087719478) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719377) (lf 5839151123) (lf 2023669)) (node (lf 98966516703378) (lf 4228341811) (lf 1008927827197264028) (lf 2089087)) (node (lf 999887088542466190) (lf 1728707) (lf 486445941139210276) (lf 3277117)) (node (lf 11879653543) (lf 7315497029) (lf 13429734148749316948012) (lf 100066027552796)))) (node (node (node (node (lf 873787397950718084) (lf 1335363) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 7449862223) (lf 69826438291503)) (node (node (lf 44533509398537) (lf 1597547) (lf 44533509398537) (lf 44533509398537)) (lf 3691405331) (lf 122610110881991) (lf 2007221)) (node (lf 1543675913) (lf 4094009373) (lf 17114603743) (lf 141304358969569)) (node (lf 303139) (lf 6912794631) (lf 131407143297191) (lf 3293533))) (node (node (node (lf 13221666949) (lf 17046683683) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 6510223439) (lf 9372026984762365821102)) (node (node (lf 5570224147) (lf 125359358771296) (lf 5570224147) (lf 5570224147)) (lf 12148170917) (lf 6376104027) (lf 17249018089)) (node (lf 1286173) (lf 8523341871) (lf 53332488618016) (lf 3350935)) (node (lf 125905692598437) (lf 57179302821896) (lf 8121032805) (lf 3342701))) (node (node (node (lf 13355901063) (lf 12080144436) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 132506252353741) (lf 9445818464107210014896)) (node (node (lf 1946329093) (lf 136354877866086) (lf 1946329093) (lf 1946329093)) (lf 9076653868811560468630) (lf 6510321741) (lf 16846135485)) (node (lf 8117414155484147122316) (lf 34088887386144) (lf 9445746396616225063072) (lf 3326247)) (node (lf 127005338443943) (lf 1925325) (lf 893035) (lf 117657408552976))) (node (node (node (lf 95118293082253) (lf 126456051843126) (lf 95118293082253) (lf 95118293082253)) (lf 7583703057) (lf 981902380672499858) (lf 2007219)) (node (lf 5838659603) (lf 12819341499) (lf 53332690001999) (lf 69827176546398)) (node (lf 999903581216882830) (lf 6778626117) (lf 9003056068993060733092) (lf 3227975)) (node (lf 11879653541) (lf 15906513101) (lf 132507057823917) (lf 123155772080156))))) (node (node (node (node (node (lf 155655) (lf 131951865233436) (lf 155655) (lf 155655)) (lf 385069) (lf 15906611405) (lf 15906676909)) (node (node (lf 918828892453707908) (lf 139650191573046) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390276241) (lf 6174687252) (lf 2056419)) (node (lf 47832446984199) (lf 12819325083) (lf 12913153249393756520526) (lf 140203773386943)) (node (lf 2214830097) (lf 6778626117) (lf 56631493189671) (lf 3195211))) (node (node (node (lf 2483200005) (lf 15033720928) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 14966989007) (lf 132507192058063)) (node (node (lf 6493974569610265067656) (lf 16644595832) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550856883) (lf 9076798002144061571270) (lf 16712130743)) (node (lf 2147663880) (lf 12685107357) (lf 14967038159) (lf 141303956250849)) (node (lf 1368227) (lf 118211393151111) (lf 9076870068535266164902) (lf 3277151))) (node (node (node (lf 2617319431) (lf 1597608) (lf 2617319431) (lf 2617319431)) (lf 8707709976289488437388) (lf 7583965261) (lf 62129856716849)) (node (node (lf 10403111059) (lf 136354475212896) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 6376087579) (lf 8523833403)) (node (lf 2213753419977885646860) (lf 140200551866551) (lf 123710025179297) (lf 3244315)) (node (lf 125906229436549) (lf 745549) (lf 136905372803303) (lf 3187075))) (node (node (node (lf 1140924421) (lf 126455917625396) (lf 1140924421) (lf 1140924421)) (lf 11745419407) (lf 1008921229322190992) (lf 1007715)) (node (node (lf 434197) (lf 16644923512) (lf 434197) (lf 434197)) (lf 12215287976) (lf 15101305051) (lf 15906611389)) (node (lf 14966595739) (lf 1597507) (lf 8634112179769926238370) (lf 3309867)) (node (lf 127005875364007) (lf 1925339) (lf 1958123) (lf 131951059927056)))) (node (node (node (node (lf 1335429) (lf 1376419) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 1695823) (lf 1957999)) (node (node (lf 13892722831) (lf 15033983072) (lf 13892722831) (lf 13892722831)) (lf 1080961229026328744) (lf 52232641372183) (lf 1859763)) (node (lf 118209782145171) (lf 9224227824150620029082) (lf 140202833862875) (lf 9445881521099197104318)) (node (lf 794657) (lf 112163408068740) (lf 468430992672604198) (lf 3342667))) (node (node (node (lf 10000343173) (lf 1925155) (lf 10000343173) (lf 10000343173)) (lf 3020201997) (lf 16040714439) (lf 132507191861423)) (node (node (lf 7674638256168252850312) (lf 125358687682646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482805) (lf 9076798002144061472918) (lf 16577781975)) (node (lf 1270064576834265106) (lf 12684992669) (lf 1843297) (lf 3195139)) (node (lf 29140078338053) (lf 1035941177349128326) (lf 66527500755045) (lf 3162467))) (node (node (node (lf 4765048839) (lf 15436415078) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 6510223377) (lf 508967238280806448)) (node (node (lf 7748434236364146507923) (lf 15772450916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 30239925518358) (lf 14967070931) (lf 2056379)) (node (lf 121508719763613) (lf 17114325175) (lf 141302345474257) (lf 3227941)) (node (lf 1368103) (lf 876623) (lf 132506789388457) (lf 85771570872336))) (node (node (node (lf 92918464454789) (lf 136351522422836) (lf 92918464454789) (lf 92918464454789)) (lf 16040452239) (lf 745555) (lf 811059)) (node (node (lf 99516339626131) (lf 139654083887216) (lf 99516339626131) (lf 99516339626131)) (lf 4228358203) (lf 123709890863261) (lf 1153058959399813308)) (node (lf 14966841495) (lf 811075) (lf 486445941139456068) (lf 3309873)) (node (lf 8486285992611741450374) (lf 6241787981) (lf 62129722662989) (lf 10940022812)))) (node (node (node (node (lf 1597575) (lf 12215148598) (lf 1597575) (lf 1597575)) (lf 1925293) (lf 6375989319) (lf 69826572574799)) (node (node (lf 927837190414786694) (lf 15436636262) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959857203) (lf 51682885550102) (lf 16712114405)) (node (lf 118209782145159) (lf 33539064504349) (lf 15101321431) (lf 17249067249)) (node (lf 15100813457) (lf 6912860231) (lf 128108608413863) (lf 3195229))) (node (node (node (lf 11074117765) (lf 16107462768) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 16040714383) (lf 140203773255855)) (node (node (lf 5570207763) (lf 131955757547606) (lf 5570207763) (lf 5570207763)) (lf 32988906012692) (lf 16644776150) (lf 2039929)) (node (lf 120407060603027) (lf 8523341883) (lf 53332622934096) (lf 3293443)) (node (lf 10773348923200854310916) (lf 5436383241) (lf 8121032807) (lf 3244397))) (node (node (node (lf 11208351879) (lf 16644374648) (lf 11208351879) (lf 11208351879)) (lf 4228243471) (lf 132506252353743) (lf 132507192107217)) (node (node (lf 172051) (lf 15435915366) (lf 172051) (lf 172051)) (lf 12819292327) (lf 6510321755) (lf 17249034477)) (node (lf 8117288054694580748428) (lf 4228358177) (lf 9445746397716005191840) (lf 3211559)) (node (lf 10847144907794593103878) (lf 1695949) (lf 1117024664621465768) (lf 98965710602256))) (node (node (node (lf 86321394720901) (lf 117659958689846) (lf 86321394720901) (lf 86321394720901)) (lf 7583703087) (lf 14698602707) (lf 2056437)) (node (lf 98966046916740) (lf 4228341787) (lf 1826911) (lf 69827243663455)) (node (lf 999903581619568790) (lf 1859779) (lf 9003074085041039229124) (lf 3277119)) (node (lf 128104984289447) (lf 7315628109) (lf 13429720636300764741676) (lf 10469531676)))) (node (node (node (node (lf 1089541) (lf 1597603) (lf 1089541) (lf 1089541)) (lf 1532067) (lf 6375989263) (lf 69826438094895)) (node (node (lf 2951695242168969035784) (lf 1925315) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 92484965266054652776169490) (lf 122610110881943) (lf 16443547829)) (node (lf 2214780937) (lf 33538661785629) (lf 140202699612375) (lf 141304358904033)) (node (lf 319523) (lf 56630687948871) (lf 9076870068535266394310) (lf 3342685))) (node (node (node (lf 13221798021) (lf 17046986878) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 7583965263) (lf 9372022478413690945710)) (node (node (lf 3025491222364862709779) (lf 126458870415456) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12148170901) (lf 6241869907) (lf 17249018073)) (node (lf 33537319477275) (lf 69823216705591) (lf 123710025212121) (lf 3244301)) (node (lf 99517145063557) (lf 57179973926920) (lf 8121098345) (lf 3211631))) (node (node (node (lf 13356032135) (lf 13087703092) (lf 13356032135) (lf 13356032135)) (lf 12819243183) (lf 123709085556881) (lf 8892402629997261095088)) (node (node (lf 3557007381) (lf 139653412798566) (lf 3557007381) (lf 3557007381)) (lf 12282405033) (lf 6510321693) (lf 17248985325)) (node (lf 8117414157133615890572) (lf 4161241136) (lf 1859683) (lf 3162411)) (node (lf 100616656707719) (lf 1695939) (lf 909419) (lf 123154966773776))) (node (node (node (lf 112710479126669) (lf 12214689846) (lf 112710479126669) (lf 112710479126669)) (lf 11216124826914795126800) (lf 6241804357) (lf 2056439)) (node (lf 3691175943) (lf 12685107379) (lf 69825498701911) (lf 69827176546366)) (node (lf 1318945) (lf 5167947781) (lf 9003074083391570215076) (lf 3260743)) (node (lf 11342749833) (lf 14027432077) (lf 16175177933) (lf 125354795368476))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136349911810076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 14832738445) (lf 130307497500845)) (node (node (lf 9731956871) (lf 14362001475) (lf 9731956871) (lf 9731956871)) (lf 132503030833321) (lf 5503483924) (lf 2056403)) (node (lf 10256777044238822162438) (lf 16845889723) (lf 12913288357932669026382) (lf 9445881521099734106334)) (node (lf 6509830173) (lf 5167947781) (lf 61029808136231) (lf 3244363))) (node (node (node (lf 4630683653) (lf 15302156388) (lf 4630683653) (lf 4630683653)) (lf 4094042157) (lf 16040730831) (lf 132507192058031)) (node (node (lf 7674566190327676371080) (lf 17046683715) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12282388627) (lf 8191327264458147414166) (lf 17114783975)) (node (lf 2147647496) (lf 103915996946589) (lf 17114587351) (lf 1157564758855909600)) (node (lf 1466531) (lf 127007486173319) (lf 9076870067985174806694) (lf 3293535))) (node (node (node (lf 4764803079) (lf 14362673238) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 62128917192781) (lf 62129722499121)) (node (node (lf 12013723795) (lf 139653010145376) (lf 12013723795) (lf 12013723795)) (lf 34638307581975) (lf 4501428942933745877018) (lf 13946306040904549089338)) (node (lf 3394345040695296950284) (lf 17114325179) (lf 123709890961617) (lf 3277083)) (node (lf 6641602578041397330052) (lf 876621) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 73733) (lf 12080472116) (lf 73733) (lf 73733)) (lf 16040452263) (lf 1080978823360118928) (lf 1007699)) (node (node (lf 1946329093) (lf 17046683755) (lf 1946329093) (lf 1946329093)) (lf 16644489396) (lf 123709890977949) (lf 1153058959936815324)) (node (lf 12819112087) (lf 565315) (lf 1876069) (lf 3326251)) (node (lf 127005338427527) (lf 1053962173398220994) (lf 1925347) (lf 136349106503696)))) (node (node (node (node (lf 1597573) (lf 12080021539) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 5436465223) (lf 69826572574823)) (node (node (lf 11745222791) (lf 15301640259) (lf 11745222791) (lf 11745222791)) (lf 1080961229026328720) (lf 51682885648454) (lf 1728691)) (node (lf 12282159239) (lf 1548349) (lf 15101321435) (lf 9445881518900173848766)) (node (lf 6509830161) (lf 125357547602052) (lf 495453140528185382) (lf 3178833))) (node (node (node (lf 11074084997) (lf 1335403) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 13893165199) (lf 140203773452495)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 29140480991253) (lf 9076798001593970114710) (lf 16577781943)) (node (lf 10537361555) (lf 851282596235411612) (lf 53332690051153) (lf 3227907)) (node (lf 55528894341157) (lf 5436399685) (lf 7047274597) (lf 3309923))) (node (node (node (lf 10134560903) (lf 1376363) (lf 10134560903) (lf 10134560903)) (lf 4228243495) (lf 7583965201) (lf 508967238012370992)) (node (node (lf 1220629) (lf 131956697071716) (lf 1220629) (lf 1220629)) (lf 34088551759894) (lf 14698569883) (lf 17114816731)) (node (lf 121506572181645) (lf 17114325167) (lf 141302345441489) (lf 3309861)) (node (lf 56628540203047) (lf 745539) (lf 136904835899561) (lf 9663963152))) (node (node (node (lf 92368171745412) (lf 139650057355316) (lf 92368171745412) (lf 92368171745412)) (lf 8781505959783715618958) (lf 679955) (lf 679987)) (node (node (lf 99516339626117) (lf 139654620758136) (lf 99516339626117) (lf 99516339626117)) (lf 4094124083) (lf 15101304989) (lf 1126034063100707004)) (node (lf 14966841487) (lf 1614019) (lf 486445941139456036) (lf 3277107)) (node (lf 8486322024707295297670) (lf 7315529805) (lf 62129722662957) (lf 11275567132)))) (node (node (node (node (lf 1335443) (lf 548899) (lf 1335443) (lf 1335443)) (lf 1433763) (lf 7449731143) (lf 69826572574767)) (node (node (lf 1187857) (lf 876611) (lf 1187857) (lf 1187857)) (lf 3557187603) (lf 122610110882003) (lf 16712114357)) (node (lf 963870385950048390) (lf 4094074925) (lf 140202833862863) (lf 17249067233)) (node (lf 123705863938193) (lf 6912925767) (lf 131407143526599) (lf 3244381))) (node (node (node (lf 13221601413) (lf 16643981347) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 8781650092566125265038) (lf 9372026984762366017710)) (node (node (lf 1812127763) (lf 136353804124246) (lf 1812127763) (lf 1812127763)) (lf 29140413874196) (lf 16644833497) (lf 17249018103)) (node (lf 120409073885339) (lf 4228309039) (lf 53332622934048) (lf 3318163)) (node (lf 99517413531813) (lf 7046995977) (lf 66528037642341) (lf 3260781))) (node (node (node (lf 13355835527) (lf 17047027838) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 123709085573265) (lf 132507057660081)) (node (node (lf 1946329107) (lf 15772467302) (lf 1946329107) (lf 1946329107)) (lf 12819292311) (lf 53332555816989) (lf 16846266589)) (node (lf 8117414157133615939732) (lf 4228259873) (lf 9445746397716005126304) (lf 3227943)) (node (lf 10847144912192639614982) (lf 1679555) (lf 1117024664621449384) (lf 100065222246416))) (node (node (node (lf 95117487743109) (lf 123157516910646) (lf 95117487743109) (lf 95117487743109)) (lf 3288702993) (lf 14430134419) (lf 2007267)) (node (lf 1237015) (lf 8254906427) (lf 53332690034775) (lf 69827243663423)) (node (lf 999903581619568782) (lf 1613893) (lf 9003074085041039229092) (lf 3350935)) (node (lf 11342766217) (lf 14027432133) (lf 16175177957) (lf 13087506460)))) (node (node (node (node (lf 1409359877) (lf 14362001443) (lf 1409359877) (lf 1409359877)) (lf 1925307) (lf 7449731087) (lf 110620845065368920025317422)) (node (node (lf 114910844559503) (lf 16107044931) (lf 114910844559503) (lf 114910844559503)) (lf 12282405043) (lf 119311441649815) (lf 17114800375)) (node (lf 2214764553) (lf 11658617006051033448476) (lf 14967070935) (lf 17249018097)) (node (lf 417827) (lf 56630687883271) (lf 9076870068535266394278) (lf 3162463))) (node (node (node (lf 7231862348606289805445) (lf 12080971828) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218149) (lf 62128917192783) (lf 1974385)) (node (node (lf 10134659219) (lf 15033262176) (lf 10134659219) (lf 10134659219)) (lf 12685058213) (lf 8255152219) (lf 9445854497302812360920)) (node (lf 51131384569883) (lf 69823216672815) (lf 141302345490653) (lf 3277079)) (node (lf 125906229469349) (lf 57179973910536) (lf 132506789404901) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 117659824472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702671) (lf 132505178579089) (lf 9445818464107209818288)) (node (node (lf 237589) (lf 16107044971) (lf 237589) (lf 237589)) (lf 16711606453) (lf 53332555702301) (lf 17248919773)) (node (lf 10805797015) (lf 4161241120) (lf 6913040483) (lf 3195179)) (node (lf 127005875314855) (lf 1794255) (lf 876643) (lf 125353990062096))) (node (node (node (lf 112710479093893) (lf 15772074038) (lf 112710479093893) (lf 112710479093893)) (lf 97318524493969) (lf 5570600981) (lf 2023651)) (node (lf 5838659591) (lf 12685107355) (lf 69825498701903) (lf 69827176415294)) (node (lf 2214830097) (lf 827461) (lf 9003074085041038983332) (lf 3293511)) (node (lf 15637815465) (lf 14832738501) (lf 16175177901) (lf 126454307012636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x123a363c5e10d8d 0x11ac24848f1872e 0x23d633386fe91e7 0x14640bc805b086d) (w 0x1bb247bc25d04c2 0xad2376c6f10cea 0x23e614986f181ca 0x23ee35485230949)) (q (w 0x15fa47ec0e50241 0x6d22bcc5790cee 0x1c394872b0e96 0x1a0c346859e8aff) (w 0x2406080812091ff 0x1c1a481c60f0df9 0x492482c6810d0e 0x19a4165490780d2))) (q (q (w 0x146428783e69213 0x243633784909217 0x1b9a487c2930595 0x11ac24249118d92) (w 0x245635484a89227 0x129c25486ad0759 0x129c34084ac922f 0xc6406e82b4894f)) (q (w 0x98c16a81ee895b 0x1a4c389891083df 0x2446436886f0d03 0x246643585f710c5) (w 0x162248dc67d0dcd 0x1f1c3c2491d8abe 0x1e643df87b6923f 0x248636486ea8f6f)))) (q (q (q (w 0x1afa491c46b091d 0x1c4c35f49258d26 0x24a63358570924f 0x12a2495c5f70ae9) (w 0x199c37d492d8a2a 0x121a498c48f125f 0x1b24374493388d6 0x6fc4668220926b)) (q (w 0x1bfa49bc1a3036e 0x78402f49398672 0x24f638b89209277 0x1d0a49fc5ad1175) (w 0xa4c15b47438f8e 0x95412882c89283 0x9562fb86ec84a3 0x1e2a39bc7370e81))) (q (q (w 0x8341e987650f52 0x106420f89308e83 0x134c18786ea8833 0x83439d8766883f) (w 0x24c647a848e8ecf 0x250e195869b0dd5 0x6a4a2c60f0e01 0x1baa452c839114a)) (q (w 0x17f437649478cf2 0x16924a5c4f11293 0x8824a6c1df0d5e 0x1a3c2554345868a) (w 0x254636186fe929f 0xf9a4a9c6cb09a1 0x19bc243495589d2 0x1d963b2820c92af))))) (q (q (q (q (w 0x5ca4acc4ef1285 0x10b431e495b8266 0x257e33d86e692bb 0x4d623c813509a1) (w 0x211a4b0c0750149 0xd824b1c87503be 0xce416449658672 0x25a6369869092cf)) (q (w 0x14e24b5c66f0569 0x25be27e896d8896 0x24e24b8c2d105c9 0x25d64b389738cd2) (w 0xa4c164497789fa 0x25ee364870692f3 0x1d844bec7c30e5d 0xca4110497f800e))) (q (q (w 0x25f43c349818646 0xaca4bec3d3000e 0x13f424749838526 0x261e1bf8482930b) (w 0x13424c4c3770905 0x15da4c5c13309d2 0xce44bc498d8c06 0xaa43668690931f)) (q (w 0x6ec00d82211323 0x180c2ba85770716 0x265633682c89327 0x265e192832d0441) (w 0x102a4aac4f112a9 0x88400d86090076 0x4cc09880c107ce 0x25544cb815d02b2)))) (q (q (q (w 0x6c36581349333 0x266403e807507ce 0xe4122499992aa 0x1b3406082210036) (w 0x27c377815d02b2 0x266423183fb07fa 0x6941328095132e 0xc141a8409592aa)) (q (w 0x1ce204fc17902e6 0xa8c06647398e76 0x2666335856c8e77 0xa94348499b8906) (w 0x267e1bb8574933b 0x263a15dc2bb12e1 0x1b2c3484971839a 0x137407484849343))) (q (q (w 0xf9c30482209347 0x1bb437586cb0d9a 0x1afa4d2c955132e 0xe444c249a78966) (w 0x26ae29387069353 0xeaa4d6c18d0a6d 0x112c29d49af86e2 0xf9a4d9c18d1363)) (q (w 0x198432d84230c02 0x8e432c49b586e2 0x126c38349b78cc2 0x126c33a86be9373) (w 0xd7a4ddc70f0e12 0x10ac1d549bd831a 0x8824dfc70f0757 0x40424a49c18da2)))))) (q (q (q (q (q (w 0x27160c6896c9387 0xa4c16649c789fa 0x272e1bf84889393 0x2736138818d12c9) (w 0x14ea4e7c0df0fe1 0x3944e549d18872 0x1cc4397800693a7 0x1cc618788f88e5f)) (q (w 0x12124eac6950ae9 0x5d24ebc2b70cde 0x11d44b449d98262 0x276e1bf886292d3) (w 0x10e44eec5eb0cb9 0x278607b812093bf 0x276a4f1c37f10f1 0x20fa4f2c3770af6))) (q (q (w 0x212a4f3c85903be 0x27a64f181df06fe 0x12224f5c03d071d 0x76c11049ed819e) (w 0x27c6072894093df 0x214a4bfc97f0419 0x27d60c689f39362 0xad24fbc44d0a75)) (q (w 0x112c1dc49f98cd2 0x1d863b0820c93f7 0x22124fec9cb119d 0x15b24ffc85703be) (w 0x1e1c1e94a018cca 0xc9c19082208f0f 0xc9e07284888643 0x280e1bf85b90771)))) (q (q (q (w 0x23b2502c71311a5 0x26c4503c7130e3e 0x26e435f4a09831a 0x26724dcc6930d92) (w 0x7cc11081eb0d9a 0x69433089b704b6 0x21bc17188569417 0xdfc24480e5141b)) (q (w 0x282650489b911a6 0x215a507c6890585 0x202434989a503b6 0x13740d2837111d2) (w 0x148409984d09423 0x112c5014a138d9e 0x1a844dc8a10942b 0x28461d1859b0b2a))) (q (q (w 0x285e07282e310dd 0x281450383911429 0x16543508a091422 0x11dc4c84a058b36) (w 0x7040dd801b0442 0x282626e84889323 0x1a44184815b1012 0xe3423a803b006e)) (q (w 0xddc50b822107ce 0x1b7c36a86050c06 0x26442bb857b0dc2 0x1c4c474885703b6) (w 0x1740d286a106e2 0x1a541d185990b2a 0xddc5044991940a 0x21bc2bd880901ca))))) (q (q (q (q (w 0x76c17181f1134a 0x215c34a88e9034a 0xdc450289911372 0x16642cd85950d42) (w 0x8ec0e349918746 0xe341ff86ed057e 0xaea502c9d5007a 0x180c50242bb83e2)) (q (w 0x28462dc8650940b 0x1f4c429827b08a2 0x99412d802f0152 0xfec11081cb1096) (w 0x17ac30485fd0812 0x285e36685e9034a 0x134c1fc865913e5 0xafc11d81c89433))) (q (q (w 0x285c50c86ed0393 0x1b2c2f483e7140a 0xdc40c682bb0d22 0x126434981f1034a) (w 0x166c2ca86a10d7e 0x281634983a30b32 0x214a50bc18d0a71 0xb6448b84f512da)) (q (w 0xe8c0f8818d00ba 0x1bc0544a1986e2 0x286e01e83f70806 0x29426e81910fdd) (w 0x72c01780351362 0x9ec3e98a1b13aa 0x96c429884112ca 0x28640f5820f04ca)))) (q (q (q (w 0x1a442f486cb07ce 0x1740d286a106e2 0x26441d185990b2a 0x63415d86bd0d26) (w 0x2866502871f03e2 0x214c50dc4d31365 0x27540e486ef143b 0x1a1c23b801b007a)) (q (w 0x1740d283711432 0x7c434985990b2a 0x212a0e4ca050e3e 0xf9c3018853142a) (w 0x178c36a869108ea 0xdc40f882bb0392 0xe8c2cc86a10722 0x726502871f0d26))) (q (q (w 0x14ea15dc0e5056d 0x17dc4f44a05831a 0x7cc26e865b0912 0x21fc38f89a50fe6) (w 0xdc4072898f1102 0x76c34981cd034a 0x166c1d1899103be 0x276c24449e98b2a)) (q (w 0x196c26e80df0bee 0x1c7c4d281f30fe2 0xdc44f4886910d6 0xe8c2cd8595034a) (w 0x27a617181db0d26 0x1fcc50cc4dd1361 0x64404a809e943f 0x273e07289ce812b))))))) (q (q (q (q (q (q (w 0x882064c0c90555 0x181426886910612 0x15dc1f386df0daa 0x285443c49939326) (w 0x288419c82ce9443 0x15dc2f189929443 0xdc448b80f71442 0x25407949938722)) (q (w 0x18fc379852d007e 0xdc402e81a50036 0x13743f8403f90d2 0xfdc05781911362) (w 0x69400d8079007e 0xfe1b8805d031a 0x1f5404ac27b12c9 0x263c43483e7007e))) (q (q (w 0xfe1b8818d039a 0xf9c4c68a0310f1 0x128401f887f0896 0xdc44c9847708ea) (w 0x1740e681a50722 0x77c1d185990b2a 0x13d44e2403f83b6 0x7dc17186bd007e)) (q (w 0x1a840e4869303e6 0x1fc201fc99113d2 0x273c4c789e51412 0x263c43440f3943e) (w 0x63407989a510fe 0x76c4f4803f05c6 0x7340d2837103be 0x26441d185990b2a)))) (q (q (q (w 0x259a01fc1c90d26 0x52c16180f38522 0x5720a5c17902f6 0x3bc3e9819100ea) (w 0x42c4b2801b04f6 0x263c41f832b0296 0x25543498371031a 0x28643f7414b86e2)) (q (w 0x4c41864993831a 0xf9c304822113cb 0x255434384750dde 0x2556428899706e2) (w 0x255448b84f5142d 0xb5416c82d10d7a 0x6941b881e5134a 0x264c22583a300ba))) (q (q (w 0x52a4aac8510d26 0x9941318a1709ea 0x21444aa81eb1082 0x1740e681a51326) (w 0x7244c8844b0746 0x1a43e9414b807e 0x15da4aac1270393 0x8dc37649a58c0a)) (q (w 0x17450583f9136a 0xf9c11088530c12 0x1a442f486cb0d9a 0x6941b886bd05a2) (w 0x1c7c42942d18d26 0xdc4168891693d3 0x166c2ca805d0d42 0xb460f283a30b32))))) (q (q (q (q (w 0x126448bc9e90d7d 0x245a505c69313d3 0x127c1684a1f8d26 0x1a845058a1f0936) (w 0x3cc42042d18b2a 0x17f41f386cb0d22 0xdc435e88530cb6 0xe8c2cd81cd0d42)) (q (w 0x7ac12d821b0d26 0x52c168805d034a 0x16542cc8991007e 0xb4633486fe81e7) (w 0x165435080f3122d 0x27a401f814b0d26 0x1a84349803f0296 0x136c241403f8b2a))) (q (q (w 0x1cac394800681e7 0x166626e84848297 0x124a394c4dd0a6d 0x394489472b8202) (w 0x264607b8494922f 0x27024f4c46b0e55 0x67c15d49c18bd2 0x77c42b4a0b8336)) (q (w 0x240438989fe943f 0x14e24ffc0e5031a 0x26144ff4a21876a 0xf9a4ffc39108d6) (w 0x263c4b14a238266 0x1c4c0e689ff1172 0x21bc4bb89e692c7 0x215a4f3c1cd10be)))) (q (q (q (w 0x258c4f382e31352 0x26a6235803f0e26 0x279c4d482e3108d 0x258e01f871312c6) (w 0x1fca4d4c6c90e11 0x258c4d349e789ba 0x14b4350803f0d26 0x904197403f8b2a)) (q (w 0x27fe033812692c7 0x214a512c9c710ad 0x191429c4a27938a 0x28ae08082cc9453) (w 0xb32516c2df1081 0x1c42517c4930cde 0x3840934a31869a 0x28d602e89ae9467))) (q (q (w 0x2aa51bc27b06c5 0xa240554a3980f6 0x211c27e88569477 0x28fe170883e947b) (w 0x118a50cc1871431 0x290605680a507fa 0x268a521c71f0cc1 0x3040b94a4588d6)) (q (w 0xc2c1848690948f 0xdc425183aa8617 0xf4c48f87a08757 0x26fa284c5090947) (w 0x146c383491f9376 0x26ee2cd86a10d92 0x26ec43b89c31155 0xe44364870709ea)))))) (q (q (q (q (q (w 0x26e4350859b007e 0x26e62cd85950d42 0x1a844dc82d5123d 0x166c2ca805d06e2) (w 0x26e63508924923f 0x26e425889e91171 0x247c46388850722 0x247c50f8595007e)) (q (w 0x5d42178a22923f 0x242e1b8890b02f2 0x231a4dcc5150aa5 0x26ee48f803f0e42) (w 0x24024dfc4010aed 0x287e06f89c38302 0x26ea511c2e31091 0x196a48fc91f0e26))) (q (q (w 0x12ca4ddc66107f6 0x19ac2c44a498746 0x37c3f94a4b8926 0x293e04580ac949b) (w 0x168a528c60f0df5 0x294e35085c10ac6 0x12aa52ac6310441 0x295e358810d08ee)) (q (w 0x18ea52cc51b0e15 0x8f40ae4a5b885a 0x186430d874094bb 0x29862b1859e94bf) (w 0x120a531c6650b11 0x276c2434a65875e 0x14542ac4a6788d6 0x1154288855894d3)))) (q (q (q (w 0x142c273855494d7 0x29be1cb849494db 0x1ba2538c13102ad 0xe5c2494a738bee) (w 0x29de02985a294eb 0xefa53cc0310af5 0x10240424a7b889e 0x1ce639c800694fb)) (q (w 0x15f253fc513094d 0x22c0bc42398472 0x2a0e04380ac9503 0x162a1a2c34b0689) (w 0x144c48a4a858abe 0x2a26307864a950f 0xa32545c44f0ca1 0x158c2ce4a8d846a))) (q (q (w 0x1c2c31589c0951f 0x1a142be4a918e1e 0x1c2a54ac6e71527 0x2a5e4e08221068e) (w 0x1c36386867d0e1d 0x68c01a823d0395 0xaae0d382aa8397 0x18e231ec5e50c79)) (q (w 0x179431b46398bca 0xeb61b883ac8c6f 0x11ea2b2c3750ac9 0xdbc1c6447b86e6) (w 0xe3e1b7838e871b 0x7b20f5c1a503d5 0x179431d41ed834a 0x182e2f1860a8c77))))) (q (q (q (q (w 0x7ba0e3c1a3038d 0x17944ae41ef834a 0x25761b789ea8e1f 0x296a064c3090191) (w 0x176c2fa43098bca 0x17ce2ed85f28beb 0x74a0ebc19d03ad 0x6740ea41d3833a)) (q (w 0xa760cf829c83ab 0x6ca1d0c3690741 0x177431041b38336 0x187e2ee861e8c43) (w 0x6d22b0c5df0ac1 0x1a644c641b58336 0x269634c89a493d7 0x26d252dc6991529))) (q (q (w 0x64c48549b5842a 0x106628184189217 0x23da52fc5dd14bd 0x66c2bf425f84be) (w 0x15fe39a80068337 0x1a396c72d000d 0x1d7410640078e66 0x1cd63af820c8e67)) (q (w 0xa72106c7630419 0x1dc414e475d8ede 0x1d7e3c183d2853b 0xf4a3b1c78507a5) (w 0x1e2c1e9476f8f12 0xf4e3c683d28ee3 0x15823c1c7b10ac1 0x1eb42b047858f5e)))) (q (q (q (w 0x1e263e486c68ac3 0x1d4a363c7cb0d8d 0x1f143cf47538f8a 0x1cce3e287328f17) (w 0x15823afc7c50ebd 0x1f1c3ca45618f8a 0x1cb63e3872c8f1b 0x1d8a39ac7c70e69)) (q (w 0x1f0c3a647638f8e 0x1d5e3e187568e9b 0x1df23bdc7c30ef5 0x1efc003477d8f7e) (w 0x8363df820c800f 0x1dfa3b7c7bf0edd 0x1ea43c8477f8f52 0x1e563d4879a8f23))) (q (q (w 0x15fa3cdc7a90f4d 0x1ea43b8457f8f52 0x1d463bb87508ee3 0x1d6a3a4c7770e91) (w 0x227400d475b8eee 0xf761ee801a8eef 0x6a1b9c3730035 0x206400d436f86de)) (q (w 0x1e9e44d801a8f3f 0x6a1b2c3650035 0xdd400d437186e2 0xf5e1eb801a86eb) (w 0x6a1f1c3e30035 0x224400d47a9908a 0x1ebe454801a8f5b 0x6a3d8c8a10035)))))))) (q (q (q (q (q (q (q (w 0x21cc00d47bf9112 0x1f1644a801a8f87 0x6a3e3c88d0035 0x1f6400d47c990ba) (w 0x6e3fb801a8f97 0xf9a00cc01907cd 0x3c1f347d9903a 0x5600a83e6801f)) (q (w 0x1dda1f3c8310fb1 0x6a42b247779062 0x3260d380c88acb 0x1e9a3cfc1990f3d) (w 0x206c1b247a7905e 0xdd60d4837486cb 0x1e123c1c1a10f05 0x6842b047858342))) (q (q (w 0x1ea640687a88ac3 0x1eba3d6c8270f59 0x20d43d847af907a 0x1efe41087be8f63) (w 0x1f123e1c8150f85 0x20943e347c59056 0x1f2640887c88f8f 0x6a3e5c7d10f95)) (q (w 0x19b415b401b8fda 0xa5c14a897e8fa3 0x5400c88a48fb3 0x168a3fbc8e5001e) (w 0x20760ef88198d5e 0x198c3668287065d 0x1a642fb86ed0dce 0x90437548458b9a)))) (q (q (q (w 0xa4c15a485d8c16 0x222618c836290e7 0x196a446c39710c9 0x1cba448c5c70c46) (w 0x124424a84730732 0x21ac3078864912b 0x22761bf88d29137 0x234a450c27b06c1)) (q (w 0x16ec43c48a98b76 0x217642e86e691ef 0x2a2a54ac5bb10c5 0x77c2cf4a8b8b7a) (w 0x158c54dc6231533 0x1bf254ec6ab0b9a 0x1b042d38a9f8c1a 0xa441654aa18d0a))) (q (q (w 0x2a9621c80ae9547 0x9a612e82690149 0x25f2553c1cb02b9 0x1222554c46f08da) (w 0x112c1df4aab81be 0x2abe26e8aaa955b 0xad2558c0df024d 0x1b243854ab392ae)) (q (w 0x2ade07c872e956b 0x254255cc4f102b1 0x111c1e9495189f2 0x1bdc338443f887e) (w 0x2af634384aa9577 0x192a55fc2a113c9 0x262a560c5db0bba 0x262e365851f08ea))))) (q (q (q (q (w 0xa8c23b810b0199 0x1212561c0ed025e 0x1c39f4ac581be 0x2a8c161473f820e) (w 0x1dc43dc85f49547 0x2b2614d82ca958f 0x13542414acb81f2 0x2b3e27c8536959b)) (q (w 0x149c55a4ad189aa 0x1aa455a4ad38d52 0x2b5e28e87f695ab 0x1baa56cc66f0595) (w 0x8343b94adb8d9a 0x21c0bc431f863e 0x135e26b8ace8ee7 0x1baa567c4f50dfd))) (q (q (w 0x3442bf4add880a 0x2b7e307858881a3 0xb22570c075015d 0x3dc2544ae38cd2) (w 0x3c00a87ae95cb 0x134c2424ae791d2 0x2bae2f5864895d3 0x14ea3b9c1110ee5)) (q (w 0x1e40574aed888e 0x176c2ee864880f3 0x2ade07e8ab695df 0x1c42578c2990ce1) (w 0x4444524af38d52 0x93437e4af58216 0xd9c2414af78496 0xa7c1744af986d6)))) (q (q (q (w 0x1ecc2f94afb8586 0x8a457ec5db0ebe 0x9245718af695ff 0x1d7c3c74ae38496) (w 0x2c0611485f28f1f 0x2ad2581c71512f5 0x177c2b74b05869a 0x2c2638a8ad4960f)) (q (w 0x6942f282671301 0x92c12482ce9617 0x2c3e025858c961b 0x2c4612682491509) (w 0x121424483851551 0x106c2c44b1395f2 0x1245874b15882a 0x2c5e293870a961f))) (q (q (w 0x2c66364834d0d52 0x15b258dc6230cc1 0x10ec3c34b1d8abe 0xfc41fa8572963f) (w 0x1e1c06a872e9643 0xb0c34486ea9647 0x2bfe1fa8afe964b 0x176c58087670f75)) (q (w 0x17842ee86fa9603 0xcd436286fe964f 0x2cae1fa856c9653 0x2c3a592c69b1649) (w 0xc3c1af4b2d8abe 0x1b9a598c331165f 0x104c37d4b338bd6 0x2c1a59ac4ff0a72)))))) (q (q (q (q (q (w 0x149c4424b078bb6 0x2ce601e836e966f 0x121259dc44d077d 0x1eb259ec0d50176) (w 0x2cfe0078019002a 0x2bea5a0c3eb0905 0x68c59c4aa7954e 0x2d0e08982da9673)) (q (w 0x15ca5a2c4f5094d 0xfbc4cd4b478356 0xe445a24b4987d6 0x2d2e27f86fe968b) (w 0x2d362ed85df0ad9 0x25ea5a7c6c50df9 0x17fc49a4b518c52 0x2d5634d832916a7))) (q (q (w 0x2d5e04684590155 0x116431283a3086d 0x24825acc525011a 0x2d7634d8b5b8e2a) (w 0x9125afc7c10c3d 0x167a5b0c07b0bfe 0x2d525b1c62703ca 0x543df4b658e2a)) (q (w 0x2d9e4598019001e 0xd025b4c1911501 0xd1438543418eea 0x1dd6364871516aa) (w 0x1fda5b5c46d0905 0x1bba5b6c4f109d2 0x25cc1654b6f8d9a 0x2dc61c183ba92e7)))) (q (q (q (w 0x168c2ce82670441 0x1bac2ff86850d9a 0x252c3fb4b738dda 0x2dde36686e896eb) (w 0x2a5a5bcc4110a6d 0x2d5456a897b04d6 0x2dee31385a496ab 0x8844c085ff0dd1)) (q (w 0x2dfe00a8b3896fb 0x1dc25c0c34f1521 0x1e1a5c1c4ff09f2 0x2b325c2c4ff09f2) (w 0xcac5924acd88da 0x23a400c8ae6970f 0x1c7c195894a95cf 0x2e2e38989349713))) (q (q (w 0x1bac2f584d31335 0x14e25c6c6c91716 0x1a2c2d14b8f889a 0xa841614b91895e) (w 0x69c4d083e69727 0x25ca5cac37506e2 0x179c2b24b978672 0x2e6613586388acb)) (q (w 0x2e2a5cdcad512f6 0x11dc1b94b9d95ba 0x2e8603e815c973f 0xa0c5d1c08b0155) (w 0x18ac1a78708974b 0x2ea604380a4974f 0x2eae34f87190d7d 0x2cea5d6c7810741))))) (q (q (q (q (w 0x105429c4b3b80d2 0xb7443c4baf8772 0x10ec5d74bb19096 0x2ece1d98124975f) (w 0x6ca588cb1106c1 0x1c425dac0250e9a 0x18c1d04bb78a4e 0x10541dc4bb98772)) (q (w 0x2ef658a85389777 0xefa5dfc3950771 0x2de429d4bb99772 0x2f06030820296f3) (w 0xb220f7c1ef0405 0xb325e1c337039e 0x15fc55b8bc583a2 0x16225e3c7650ec2))) (q (q (w 0x2ef45e4c413081e 0x2f2e1c883b8977b 0x18825e6c3b5024d 0x1ac54146218f7a) (w 0x2b401580aa9507 0x2f4628e84a4979f 0x2a6a5e9c22f0365 0x38c2444a9b8b8e)) (q (w 0x247c2cf4bd58712 0x247e34f86f30b3a 0x2f5e2c8842d0759 0x2e3a1d5c05b0755) (w 0xac0424bd98316 0x1ca2015c0ab015a 0x1aac4d44085830e 0x2f7639186e697b7)))) (q (q (q (w 0x1c1a5efc5f70dcd 0xdfc1dd4bd797ae 0x1460288a7697c3 0x15b253bc00f0f51) (w 0x166c0f64be38bd6 0x16225f2c05d04ce 0x29da5f3c611072a 0x21325f4c019002a)) (q (w 0x16f44294beb8b6a 0x167401f859e97db 0x2fc62b1857697df 0x2fce2e0856313a9) (w 0x2aaa5fac0ed0f51 0x158c5f74aab86fe 0x1bea5fbc6a10b82 0x8bc57e4bf98c2a))) (q (q (w 0x3ec07f873897f7 0x22563c383d3112a 0x18541c984190841 0x10863a687868833) (w 0x2ad25fec3d509e5 0xdfc2b84bff8d3e 0x300e0348a7a9803 0x121a602c25b03d9)) (q (w 0x26642434c0786fe 0x157c2d5856e9813 0x2fd60778bf49817 0x130625d84c10909) (w 0x30360ce819f0591 0x303e1b583690e55 0xdac608c0e5090d 0x158c3484c1386ce))))))) (q (q (q (q (q (q (w 0x6040904c158d2a 0x216c1718842982f 0x60c5584c199826 0x306e0c1853a9563) (w 0x19c260ec18d0241 0x13f40424c1f8526 0x308e315870c9843 0xd9c1b485bd13f5)) (q (w 0x1c8c230855693f7 0x309e4fd889e984b 0x1c1a614c1c50585 0x2bc2615c6a70c46) (w 0xdb41b58af185e2 0x30be14984ac985b 0x12aa618c4d315f1 0x8fc0e34c338d5a))) (q (q (w 0x30d628d870c847f 0x30de31485290e19 0x6d261cc183028d 0x37c2434c3b8e9a) (w 0x30f63fa836706d6 0x30fe26985fd0dcd 0x2b8c6168227063d 0x2e9a616c36106be)) (q (w 0xd3c52c4c418d92 0x310e390869f0d92 0x37c622c069024d 0x12a421584aa988f) (w 0x2b3e56784a89893 0x2ffa496c4b11259 0x1a8435f4bff8e26 0x313619c835e9897)))) (q (q (q (w 0x313e35085c50d7d 0x12a2628c5c11895 0x129a629c4a500b6 0x18ea62ac111074a) (w 0x168c2ce81e70862 0x12c439286be83cf 0x19e40f38c578d46 0x12c453f84ab094e)) (q (w 0x1a8c1d485a300b2 0x31662fb857683cf 0x155262dc38d0af5 0xafc2bb4c5d8326) (w 0x1c1c5cc870a98bf 0x12ba631c69f18c3 0x1a1c4a34c65874a 0x319e25b8c52928f))) (q (q (w 0x2b25efc69917bd 0x205c616425f84be 0x25ca40bc339112e 0x1e2c40b81190a0a) (w 0x2be424384e30f26 0xd9c1b583c91826 0x229c19c83cf0786 0x19f43438c528787)) (q (w 0xf3e18c88728793 0xf0a3c5c18106bd 0x303c34d832b127a 0x216c09d852d10e2) (w 0xf0e61e8c311826 0x197a4b9c5f716ed 0x158c2bd4b7784ba 0x30c62858952985b))))) (q (q (q (q (w 0xd72539c69914e5 0xce41654c3d8672 0x404635c29318d3 0x9ec227864e98db) (w 0x31c623a8c5298df 0x31ce22f807d015d 0x29ca63ac32b04a9 0x229a63bc6c90656)) (q (w 0x205c269832b16ba 0x6345578af90fea 0xf0c445887106ce 0x196a3facc1310b6) (w 0x310240bc663084e 0x310635488718e2a 0x309a5aac71516a9 0x228c1e1888b0fea))) (q (q (w 0x18b432d43c39832 0x30660c3835e8feb 0x12a2613c3ad0949 0x12a263cc4750a3e) (w 0x8fc2ba4c7b88ea 0x19e4345823f8af6 0x31fe18c835e98fb 0x320637785eb0ca1)) (q (w 0x24aa641c33106b9 0x1c8c12a492b8d32 0x321e35882da990b 0x1b242fb87150dcd) (w 0x1aac5184c898d32 0x15b42698b329917 0x323614882b49667 0x1c1a647c4d30ddd)))) (q (q (q (w 0x145c5a84c918a26 0xdb41b48ade96a3 0x8f611e81c695bf 0xb6a649c5b50b11) (w 0xb0a64ac6ab069a 0x1a3c64a4c978656 0x2afe1a38abe9933 0x129c25483a9173d)) (q (w 0x21c49d4b9f8d5a 0x2cc4bf493b8752 0xb245e182cd0666 0x326e130863a92ff) (w 0x265c31382810cb5 0x11ac2494c9d8dda 0x3286353859c993f 0x167c2d086ad135d))) (q (q (w 0xfd425d83d29947 0x2676357899c994b 0x329e31186a70b49 0x32a619e833f0e81) (w 0x8ec0e3c03d038d 0x1b9c342857713aa 0x32ae38f85f704aa 0x16242c6825303a5)) (q (w 0x32be2b1881c995b 0x2dba5f3c5b317cd 0x1ce25b7c221132e 0x2c5a658c0d901d6) (w 0x2c5e364834f0e26 0x30c2523c0bf148d 0x2362618c4e508ea 0x2f6a659c5b50b7a)))))) (q (q (q (q (q (w 0x24341654bdb868a 0xbec110490d8202 0x32d637586e70482 0x2f423ecc7d90569) (w 0x80a5e8c6a908ea 0x32de03681b9050a 0x32ba303c6070af9 0x30ec3b04caf8b86)) (q (w 0x9b421a86389973 0xb3402684929977 0x11ac53a4cbd820a 0x1fae26e87ea997f) (w 0x202a530c1e514c1 0x323c2414cc185ba 0x1242662c46b1987 0x144c55a492f925e))) (q (q (w 0x303441d83310d52 0x331e0cf819d12ce 0x33260cf819d0599 0x67438b89671075) (w 0x332e6608813033e 0x331c1668101103d 0x204c665819f033a 0x70c4d24cc79982)) (q (w 0x330419c88129997 0x33366608813181a 0x20ec606833115a5 0x3304409881f199a) (w 0x67466088131456 0x1a9c4d4419f833e 0xc3c3774a2b8c46 0x19441b184d30bd6)))) (q (q (q (w 0x9ec228818f0a76 0x24ee035893a88a3 0x165e3488597095d 0x1e7c24280ef0fd5) (w 0xaf42cb846908ee 0x331c411869b019e 0x6f423b879e857b 0x32da2cbc2c30b2e)) (q (w 0x1e7c11085910b36 0x1a3c15182a1095e 0x24ec4c082bd0b2e 0x18342c588290c62) (w 0x207c35485270e22 0x202c22887cf0202 0x332407b8c0d0662 0x67438a86c91066))) (q (q (w 0x204c0d0882d0332 0x331c411869b1982 0x333441d4199833e 0x20da0ccc199033b) (w 0x1c5438988330b7a 0x6660cf8199033a 0x29420cec4010719 0x12dc254419f89ea)) (q (w 0xa8e0ed8b7a8343 0x26ba15ec0f7095d 0x166e2cf8597885a 0x203a3cfc623123d) (w 0x26220ccc1991416 0x90c30547cf89a6 0x136c57647eb8812 0x203e27786ea9017))))) (q (q (q (q (w 0x156a409c27f149d 0x1b0c338481f884a 0x20a627e89ac9047 0x2792416c6af14c1) (w 0x6341b14833854a 0x1e7e2e2879e906f 0x198a01ec03d0719 0x25b241dc5fd08b6)) (q (w 0xdb43c2498989ea 0x1e0e1b687828f0b 0x2e2a1b6c36d0ac1 0x1c5451545618d26) (w 0x28ae2d68a849417 0x2fba530c5ad1659 0x1a9c54d4aed8d42 0x24b6351892c9537))) (q (q (w 0x30524b9c69912e5 0x1aa458b4b2d8d42 0x2dee38a8c76962f 0x329249dc1111275) (w 0x171c1514b8b8bb6 0x2e763648b9c8547 0x1dd2563c5db158d 0x1aa45cd47758d56)) (q (w 0x2fbe34a8caa9737 0x2df2550c67d1541 0x140c20c4b7d8d36 0x30362e38c9c8833) (w 0x16925c6c7131719 0x2e722d0c5a10cfe 0xfb45a445a58e26 0x2e762e58bee9693)))) (q (q (q (w 0x2d5220cc43d0831 0x1a4c5c64b558d52 0x135426d83d2971b 0x66406d80d097df) (w 0x36e2778c7481a3 0x5725bfc01916fd 0x305637687eb8fd6 0x25ea63ac1b1056d)) (q (w 0x2ba43734c778e2e 0x72c0c9815c993b 0x1b2c2748942994b 0x330620086ec9957) (w 0x1552663c3ff0079 0x1aac5824cc9896a 0x1f6430b86fa960b 0xae415a81af0cd2))) (q (q (w 0xbbc1644ccd8332 0x26542c54ccf85da 0x16224cac24d0496 0x4040914cd1872e) (w 0x2cfe4668b3e99a7 0x335636486ab0d21 0x335e2ff83290dd9 0x123c07d839d12f9)) (q (w 0x141a4bec19911e6 0x15b266cc7630f42 0x19ac66dc37b0bda 0x1aa423a84ae99bb) (w 0x40c14d82cc99bf 0x16f42dd88ce99c3 0x339631885a099c7 0x1c42673c44d0fc9))))))))) (q (q (q (q (q (q (q (q (w 0x179452a4ce98c62 0x17ca52ac6a70b4e 0x19ac2b8856d045e 0x207e40f855499d7) (w 0x1bba676c71312f5 0x144c2574cef89de 0x13b42ab4cf18d52 0x94c3274cf388b6)) (q (w 0x199c5fc4cf58492 0x193c1148ac697f3 0x17bc3a04cf78c92 0x6642b8856f07e6) (w 0x1b0c28086fa99f3 0x33f60ca817299f7 0x121a67fc9090df9 0x2ba42a94d01870e))) (q (q (w 0x140428187409a07 0x16ec1dc4d058332 0x342614a86f09a0f 0x342e22e8457001d) (w 0x1b9a686c7171609 0x14da687c85d0c0a 0x2492688c53907da 0x297a492c6a30e3e)) (q (w 0x6640a54a5f8332 0x1e0cc80068297 0x2aa2396c1990e59 0x66439c4aa98332) (w 0x1cbe0cc872e8e73 0x1d922bfc1990afd 0x6643b347658332 0x1d860cc87608ecf)))) (q (q (q (w 0x1cd2399c1990e65 0x66410647358332 0x2c4e0cc8b12841b 0x1d0239fc1990e7d) (w 0x66418f47418332 0x2c8e0cc8b22863f 0x2ada580c1991601 0x6645e34ab78332)) (q (w 0x22560cc8894978f 0x32a24bfc19912fd 0x6643ec4ca98332 0x32c60cc8cb08fb3) (w 0x15b20ccc1991971 0x186446c4cb986f6 0x1d640ea4d138c2a 0x16b443d4d158afe))) (q (q (w 0x15fc3b24d1790f2 0x77c2e1859e9a33 0x1d5c0e94d1b8ac6 0x1a7c6764d1d8ec2) (w 0x193a690c8851a3f 0x1a8446e4d238896 0x543e34d258d3e 0x349e4608019001e)) (q (w 0xee2694c73907a5 0x12a2695c43b0726 0x34b623b86b1021a 0x5960ad816502b9) (w 0x13ca660c3ff1981 0x34be37486ed0d96 0x1b9a4afc68912bd 0x9040ae4d318ce6))))) (q (q (q (q (w 0x6944f74d338486 0x129a69ac5a113df 0x192269bcb9f075a 0x34e630a86fb0822) (w 0x16ec24382b10ae5 0xe4c2474d3b86fe 0x32c43c14d3d8a06 0xcba69fc3970732)) (q (w 0x1f626a0c20f0432 0xae407f8021044a 0xaca6a1c121024e 0xea42d14d45835e) (w 0x1e1a6a3c6ad03c2 0x1c426a4c4fb09ee 0xde46944d4b868a 0x353e08082ca9a9b))) (q (q (w 0x77c2d34d518526 0x355601e85769aa7 0x179c2f183db0aea 0x35663578d1a9aaf) (w 0x356e2f184d30dd9 0x167a54cc6af1531 0x1742ce4d5d8b7e 0x94c0ea4d5f8b3e)) (q (w 0x17a434d86e89ac3 0x11ac4c34d638bc6 0x17a434986e89acb 0x3940914d678bc6) (w 0x35ae2f28c349ad3 0x22ca6b6c3970771 0x16740e686ad12ee 0x25de2f385e50b42)))) (q (q (q (w 0x264616d83911321 0x15da6b7c6af0b4e 0x1a4c3734d718356 0x15d26b9c5e30bd2) (w 0x21420e3c577038e 0x15c04f4d7583fe 0x13d45184d7780b6 0x2e5a6bcc5e50bd2)) (q (w 0x34a26bdc4fd0202 0xe445014d7d8822 0x233449b85769aff 0x179c2f1821f0436) (w 0x179c2f28a98926f 0x360616882c89533 0x21426c1c1f30b3d 0x2b643954d8583e6))) (q (q (w 0x35dc6514ad98202 0x23a419c836102fa 0x36142cf85a10d4e 0x179c1f0821b0bca) (w 0x21440ff82c504e2 0x361625889ae9aef 0x361e43f81ff1531 0x24c26bbc8511aee)) (q (w 0x21fc35388e90672 0x22cc6ba8a990b3e 0x179c2f2805d0752 0xe446bb84f510a2) (w 0x1d5411587349263 0x199436181d519f2 0x24e402486150c2e 0x2e5c61e8b290e02)))))) (q (q (q (q (q (w 0x22642ec83391b02 0x35dc27a858104e2 0x23842e188cd0b52 0x23a267cc8510b8e) (w 0x360c6bb8cf90a4e 0x1ab442885e70bca 0xf8449889af1b0e 0x1abc6a9493190a2)) (q (w 0x23a26a9c5e70bca 0x8542d08a5519f2 0x179c10f88310bca 0x20c64288d5310fe) (w 0x7d4650897511d1 0x354c43f8831039a 0x13d442885e70bca 0x1ba20fac9311aee))) (q (q (w 0xd7418786ef0a7e 0x14fe13885e30bd2 0x3474418c3171a89 0x2ca429f88cd049e) (w 0x21a42bb858d161e 0x19bc33582dd03f6 0x178c2ec848f092a 0x16d416284f50bce)) (q (w 0x14ac0fa88d7072e 0xf941f088b30d66 0x1bcc33981f50d6a 0x238414587e287cb) (w 0x1c04460860f031e 0x21fc19c83610a7e 0x9c427a83e50d62 0xf9633981f511ae)))) (q (q (q (w 0x8cc5e48bc30e81 0x19a433286c307de 0x240c544864f169e 0x22642ec85b10c1e) (w 0xce40fa88d704e2 0xa2c0c487e28a57 0xd84295c52b11c2 0x14fe1388339187a)) (q (w 0x183c481866519a1 0x1f8c14588e10b62 0xd82359c1f511ae 0x22cc35982710312) (w 0x24c629f887f0d62 0x183c2d883971495 0x1f6267cc1f511ae 0x1ddc15c801d045e))) (q (q (w 0xb74043812f10d2 0x3fc08c817902ea 0x16c45448cf901ee 0x1f8c401828b11c2) (w 0x17640be81890302 0x7d446b82711132 0x9c41b183310676 0x230426988289a8b)) (q (w 0xc644018cef0dde 0x20a618785e30bd2 0x351441482dd10d1 0x21fc35888b31262) (w 0xf961f286730a7e 0x48406781fb0585 0x14fe18783550202 0x230428d87170e19))))) (q (q (q (q (w 0xd8c19885e5031a 0x1aac43f82710a7e 0x23a435488b30d06 0x200a498c67307ca) (w 0x6340c088c119de 0x24c41b0835d061e 0x19cc13885e30bd2 0x19c426187889263)) (q (w 0x74439784730922 0x1d842af8899059a 0x25fa3c4c5d9041a 0x6c43c48105058e) (w 0xacc15a8333035e 0x9c444c85d906ba 0x7d446b82931786 0x9c06c872e858f))) (q (q (w 0x134c65e89130906 0xc443b086ef08d6 0x17a4163830f062e 0x2f0c44c85e30bb2) (w 0xb1e0fa88d70526 0xddc159830f1989 0x23342bb85750356 0x24c44348293058e)) (q (w 0x1aa435588b310fe 0x17a433983e511d2 0x1bba163c5e70bc6 0x39455943e58f9e) (w 0x1f3e34c8d568f13 0x23843c98be70ebd 0x1764296872309c6 0x184c69149319132)))) (q (q (q (w 0x22642ec874115fa 0x25fe0fa88d704e2 0x25fc1ca8bc91a0d 0x157c2d689311182) (w 0x1bb41fa81f511ae 0x121c244846d09a6 0x178c2b8856d0562 0x7d446b855f0b5a)) (q (w 0xc4418b8319061e 0x24c63e788cd06fe 0x25fe19c8bb711d1 0x17942f485130e21) (w 0x331604383ac976f 0x62434787e3095e 0x44c28a82db02f2 0x2edc4748c3d10fe))) (q (q (w 0xcc40be818d1182 0xf84498835d06c6 0x35160fa82c704e2 0x19ec07289e105b5) (w 0x21fc19883551052 0x17bc68e48298672 0x183c54480ff150a 0x1f8c14588e119f2)) (q (w 0xcec41483630312 0x9c42ec83350672 0x20a60fa88d70b5a 0x23a467cc51b0e21) (w 0x17942f483311052 0xa3c04b86b29053 0x1bb438b872311d2 0xc3c18c880309de))))))) (q (q (q (q (q (q (w 0x86c10a882906ba 0xd8210ac2710bc6 0x24c441b428f831a 0x351445982151182) (w 0xb1c13887cf119a 0x146c41b88c0842b 0x17942f4871104e2 0x1ace1388c83058e)) (q (w 0x30f4414c2dd10fd 0x21a413886b311d2 0x1a7449b46b3842a 0x1a6c4344931919a) (w 0x14fc1cb8ad8926f 0x6ca29fc1f511ae 0x2ed40904c3d804a 0xb2c19983550ec2))) (q (q (w 0x2ed62ec822b0202 0x13d428d85391181 0xce41aa88e90e22 0x320e2f285e90662) (w 0x21fc29f82911a9d 0x22cc359893705ba 0x18826a2c21510d2 0x8cc32087351792)) (q (w 0x15bc19983391906 0x2f0c6688bb51a8a 0xb7443f853f0522 0x176445986b3126e) (w 0x24c42d6855f058e 0x7d446b821510d2 0x17a4198897e8a7f 0x8cc2b746218bca)))) (q (q (q (w 0x31dc460456f8456 0x23a42f28527031a 0x14ac138862106c2 0xd74138862106c2) (w 0xb1c41482710c42 0x85629f821510d2 0x188419c86a911d1 0x17a43548c90858f)) (q (w 0x63447e452b8bca 0x22cc310c1010a7f 0x21a429e85271182 0xb8417186bf10fe) (w 0x1a4c67687130dce 0x1a7c2f185e50bd2 0x2392359c21511ca 0x21fa414c21505c2))) (q (q (w 0x11ac1cb88290e56 0x85447284b11166 0x23020fac1f511ae 0xb8443f4829939a) (w 0x239435988e91052 0x1d9a0fac1f5042a 0x35ca414c311062e 0x1adc459891309a6)) (q (w 0xd82498c0e50d46 0x1c84460497f84e2 0x24c435f897f031a 0xce434982e310d2) (w 0x23a40fa82e110fe 0x7d610a88e50d66 0xb6a10ac7390f01 0x24c619886b381ee))))) (q (q (q (q (w 0x1d820fac1f510a1 0xcc461a497f8e9a 0x35d40fa49cd8bca 0x2ed6355870683eb) (w 0x7d261ac05d0759 0x1d020fac85103e6 0xb8442846138c26 0x14f44d688c09907)) (q (w 0x1a7c67686bf09ea 0x178c37384d30bca 0x359a29ec6930bd2 0x320c43f8339165e) (w 0x200a29ec53d11d2 0x6340c088c109de 0x17a434986e70a7a 0xdfc499453d8bc6))) (q (q (w 0x23826a2c0e51923 0x1c4c474871f12de 0x14f439088c1031a 0x320e641887e92df) (w 0x12126a7c2e310a1 0x14dc27a84a908d2 0x3dc18786ef09a6 0x39414988fd056a)) (q (w 0x178c2f48d4f10d2 0x1af435b818d0d26 0x22cc29e87211182 0xae229ecc8312de) (w 0x17b43a046b78356 0xc3c1ae496f8bde 0x21fc47c88689907 0x359c18782e105c6)))) (q (q (q (w 0x14f6428853d0d76 0x301a6a7c0570759 0xcc46a84d5781ca 0x35ce0338ab69acf) (w 0x1d826bac0d3178d 0x8ac3b04d77956e 0x46c55b8941056a 0xa4c44c85d900ce)) (q (w 0x361e07c81209b07 0x2f4e2b88bd30ad9 0x3626072837f1565 0x6ca6c5c37f077d) (w 0xa5c39f4d8d8e9e 0x1e3e3c784529b1f 0x1f8a6c8c50307a5 0x6340c488c108c2))) (q (q (w 0xe0c01285709b27 0x49c53080b30e5e 0x14f44728899024a 0x35424343838abe) (w 0x22642ec8aa906fe 0xe0c03380630e5e 0x365644c85d9170a 0x110c1bd8b2b0a75)) (q (w 0x32b455b812086f7 0x19c03183b31646 0x1dc43c387590706 0xdec6ca853915a2) (w 0x22642ec855f177a 0x17343e74383831a 0x1cb43b543b3919a 0x1f3e13e806700c6)))))) (q (q (q (q (q (w 0xe445718227077a 0x25c1b0835f1596 0x10e4232833912ee 0x171c54c865d10fe) (w 0x17941d9838311ae 0x22642f183e107b6 0x63438a88e903ea 0x25e47087231182)) (q (w 0x238404b85bb0765 0x362a04bc53d11ca 0x10e423087e300d2 0x13d4698897a8767) (w 0x14ec29c88e909a6 0x23341d988c10706 0x173421c8d9311ae 0x196c32f85a90b8e))) (q (q (w 0x17a44708851012e 0x25e0fa85e30bca 0x123a1c1c335169d 0x33ba1d9c40f17f2) (w 0x178c2f4869b0656 0xf8659e873e87b7 0x1d02232c3191005 0x185432748e18982)) (q (w 0xf6c43449778822 0x4044794b3d9006 0x1aac459887f1a63 0xd3467c4d8b8d52) (w 0x17a4479810110fe 0x244a67ccd8b0bca 0x1ce26c5c8f30232 0xaca6c9c0fb01fe)))) (q (q (q (w 0x233414883b90ad6 0x354c2e18d6f0722 0x183c46b8a9903be 0x179c2f286510c9e) (w 0x354a2b5c851012e 0x179e24788d70722 0x25c361847114a2 0x6b415c447190a2)) (q (w 0x17643a0889501c2 0x15ac1d984451132 0xd5440183db10d2 0xcc446080970302) (w 0x21fc23883350676 0x346c46641ad8672 0x1d0446b85ed0d5e 0x193c119860f0c2a))) (q (q (w 0x22642ec85e50ca2 0x2cf22b5c851012e 0x1d026b7c3170636 0x15ac1d98d6f088a) (w 0x176423881ad06c6 0xcec46080971132 0x6b619c887f066a 0x16a42d88a9911ad)) (q (w 0xce443f81ad0767 0x214404b853d11ca 0x273638b89cc835b 0x6b646081ad11d2) (w 0x23d443f860f0bcd 0x214404b890d0e02 0x33e667c88e89533 0x6b646081ad1532))))) (q (q (q (q (w 0x346c1c88a031199 0x193c30788d71aa6 0x1b403a80af0872 0x1f8c09780870eee) (w 0x6240ba81791006 0x7d42f2817d0302 0x14540898851012e 0x1dde3588bb711d2)) (q (w 0x235c2fa8d7f1aa5 0x193c2b5860f078a 0x1eec42880970ca2 0x11922b5c5d90ece) (w 0xb7433d886919de 0x44c2f185e905b6 0xb1c43f83310d62 0xfbc2fa4465861e))) (q (q (w 0x235c3078a891456 0x15ac23281cd03be 0xd8c6b787670f76 0x214404b85d90eee) (w 0x2edc47483350676 0xcc4163887f0d62 0x23921f7c53d11ca 0x214404b853d0766)) (q (w 0xb1c43f83ef0767 0x280c3208d3a87df 0x23a41c888f50e02 0x1a6468684af119a) (w 0x44c28a88690cf2 0xc3c40183db19de 0x1ac41b0835d0302 0x239404b85e30bd2)))) (q (q (q (w 0x185c3b044658a7a 0xb2c63a8701156e 0xa4c46680e511d2 0x19cc34c8c770622) (w 0xf6c677851510d2 0x6041878d6f1006 0x17942f4836106ba 0x25c44c85e30bb2)) (q (w 0x22cc1f7846510fe 0x162a0d6c8c1035a 0x24bc33280ff1a3a 0x1d02232c60f14a2) (w 0x2334247841919ba 0x1abc6a98d1b0722 0xcd4238846511ae 0x25c44c85d90bca))) (q (q (w 0x21fc1d982c510a2 0x10664e688e90672 0x2ca447a84650bcd 0x21fc1d980970bb2) (w 0x106467c8851121a 0x106604b827904ea 0x8c0218ccd1875 0x1e2409081270572)) (q (w 0x25c44c85d901ca 0xcd43b082dd10d2 0xb1c4e6887f11d2 0x21442ec835706a6) (w 0x119604b827504f2 0x1d0468d8cb91199 0x183c30a864311ae 0x1c0459486650d86)))))))) (q (q (q (q (q (q (q (w 0x22642ec85e50dfe 0x25c13a827910a2 0x1c5c29543b38766 0x242402481d488e3) (w 0x1ab41d9887f1b02 0x183c39a88d70eaa 0x176437f87011652 0x119404b827504f2)) (q (w 0x1064459847111d2 0xd720d6c8c1035a 0x27140d643b384f2 0x8a432441ad812e) (w 0x24ca232c64f0833 0x24dc377452b86ee 0x9e41b1830f062e 0x23322f3c5e30bd2))) (q (q (w 0x354c68d8391142a 0x190e04b88510bca 0x1dde07280df1679 0x3ec07f80230e71) (w 0x138c0c08121024e 0x14043b783d30f32 0x6b444c85d90a06 0x1c5c6b5490987e2)) (q (w 0x23043bb890911d2 0xc4c13a8d049213 0x6041af83611ade 0x140c3b7879909c6) (w 0x6b404b88990bb2 0x2ed2486c3311182 0x24be2f285e90e2e 0x244c1f8890d1211)))) (q (q (q (w 0x23a428087771266 0x6b427a88c1125e 0x24361fa86489213 0x327c66983b11265) (w 0x21fc08088c10eee 0xd5c1f749099212 0x19441ac8788925f 0x24de1f683f507e2)) (q (w 0x2d3c13c82750ec9 0x1d7c30a8977139b 0x24dc27187930f2a 0x130404b88990bb2) (w 0xf6c4348777035a 0x24de46081811006 0x18542b583eb0e81 0x35bc1ac83110c2e))) (q (q (w 0x19bc33382b50dfa 0x21a449b84850912 0x17640c0880307b6 0x6b426080971132) (w 0x11c4474892f0eee 0xa43ec456b9182 0x9e44348ab30572 0xfbc19d82dd06a6)) (q (w 0x214404b88990bb2 0xfbe3bb847111d2 0x280c20884450ee1 0x1a6425788cd0722) (w 0x200c3b28cef0cf2 0xb7443483190622 0xd841878d6f04ea 0x17642f483ef06be))))) (q (q (q (q (w 0x214404b88990bc6 0x1ac40d684c109ea 0x484093804301ee 0x2424459856b0eee) (w 0x2c4c0cd43ef9182 0x1240148d6f0c2a 0xb2c15d82b50dfa 0x19bc33388690592)) (q (w 0x200c242848907b6 0xce40c08acb126e 0x1ddc04b88990bb2 0x2424459847111d2) (w 0xb261f7887f1182 0x15340a38071015d 0x358c377880309a6 0x178c2f4869b07b6))) (q (q (w 0xc446c1414783ea 0x5d4094814710d2 0xc3c57187e3032a 0xd441af83611142) (w 0x25c10f821b0672 0x18407b81ad09ea 0x23a43bb8121024e 0x11c41f782c910fe)) (q (w 0x4a646089091166 0x13f447486ab1af1 0x7d616e8850828f 0xc3c13a8d090ec9) (w 0x356c2f3864f1706 0x1764269852f09b6 0x1c9c0c681ad1132 0x25c31f853d0de6)))) (q (q (q (w 0xa4554421b8a5a 0x121424489d7088e 0x13fc307821b0a76 0x190c46b88990bb2) (w 0x6b40a388b30d62 0x39409081270086 0x25c0c681f510d2 0x86e26d853a83eb)) (q (w 0x22cc47486b11461 0x17942f4814703ea 0x1cba0a3c1ad09ea 0x49406a80e3008e) (w 0x352408089010e56 0x6b444c85d908d6 0x1a6c50d86ee835b 0xd7c18785e30bd2))) (q (q (w 0x63404b887f058e 0xc446c1812683eb 0x7d443480e511fa 0xb1c1af836104ea) (w 0x51c43f81ad1166 0x51e04b818d1016 0x6b6324841b0a11 0x28ba094c1470251)) (q (w 0x51e0808047008a 0x4a20fac4d31361 0x25c29e88e50b7a 0x4a617a812a812f) (w 0x194210fc7350ea9 0x10445dd42c787da 0x87e10f81d48593 0xbd619d83350ec9)))))) (q (q (q (q (q (w 0x298c48143db9706 0x111e362890287df 0x163a238c41707a5 0x19942c5453d839a) (w 0x15ae3078a510a9b 0x176612782570b15 0x19422f1c3810911 0xdfc49445e58466)) (q (w 0x12b433789a28bcf 0x19ac15885708bd3 0x1cba321c9871396 0x6ac4a0477781d6) (w 0x106c208864e8fc7 0x21460c488a09007 0xd72434c51b1a19 0x2ad20a0c3610282))) (q (q (w 0xe7c249487f8e2e 0x2daa1cfcd930e72 0x9940f648998976 0x32541a6817900aa) (w 0xcac40740558326 0xbe426341ed8e46 0x1fcc64a880885f3 0x82c3ae8670898f)) (q (w 0x13bc5c3420b8bc2 0x12fc338475d8e46 0x15628d8054901f 0x33244a5851917d1) (w 0x64c391832b1956 0x1e6427148b3812e 0x1e7427147998ede 0x124c2478d930982)))) (q (q (q (w 0x121424383f106ce 0x1a9c4bd48c188d6 0xf2c27148cd8c46 0x82e2ef820a8797) (w 0x14dc20784d50f0d 0x11ac29c848f1a22 0x23965a4853a91af 0x235c27d8d4917de)) (q (w 0x364c39780070416 0x1e0c6846b01fe 0x1a6c19584ef154d 0x82e42486b50326) (w 0x37c3f780cf0ace 0xe1424148e99922 0x13dc39c8bef07a6 0x23cc249804709f6))) (q (q (w 0x23a40c68007024a 0x38c06a8843109e 0x1e156846b1922 0x1ce44c38bef0415) (w 0x1cac20a8c0f0ace 0x33c08088f308d6 0x37c3f780d501c6 0xe64003884f1922)) (q (w 0x1e23580070e56 0x82e33482f90539 0x1d7a179c2f30539 0x138c4608793082a) (w 0x121424383f10982 0x364c5f742f988d6 0x121429884fb0242 0x1b0437d48c188d6))))) (q (q (q (q (w 0x1c8c06d48e98dde 0x36e46988c711da 0x1bf2484c64911bd 0x36c40449298672) (w 0x138c3c1880e925f 0x15fc3ce829d072e 0x3ec08083f11b26 0xab4235838101fe)) (q (w 0x121c0038b291086 0x23cc235848f090a 0xc8461487a8926f 0x7a40f2812f17ea) (w 0x325428d805502ea 0x64c49b8857069a 0x212c34e880d0fde 0x210414f80f7000e))) (q (q (w 0x25c42488f30202 0xec4093818d0302 0x24de2358487091e 0x1174099812f14ed) (w 0x1543e9817503d2 0x340c034834d192a 0x140c25a83bd10ae 0x364c1e9840d0822)) (q (w 0x213c421848b0d6a 0x11ac242848707e2 0x3dc0c984c109ea 0x210414f8937091a) (w 0x121c1c080970202 0xec4091405588d6 0x8c09349778926 0x12144608531142b)))) (q (q (q (w 0x215a460c46b090e 0x8c4348d931b22 0x1543f78181024e 0x40442088c11092) (w 0x210c49b84c112ee 0x121424383f1109e 0x25dc243405588d6 0x21a442b493788d6)) (q (w 0x82c33886c312ef 0xde41c9878307a6 0x213c1568481072e 0x123c421857f1082) (w 0xbcc338420b88d6 0x146c25f88570dfe 0x10e41f6855307a6 0xe4c1df84b50f06))) (q (q (w 0x82c24184d3072e 0x11ac24586b5091e 0x210c2bf884f055a 0x82e3f788490326) (w 0x12d421c84ef0aa5 0x64c24586b5077a 0x123427a87ef1092 0x2d0429d420b8416)) (q (w 0x13ec6a482f397de 0x364c397820b11ae 0x40407f81190236 0x1c427884308d6) (w 0x15406f80d501c6 0xf4c28089768417 0x210c42083990e72 0xba246bc415109e))))))) (q (q (q (q (q (q (w 0xde435a88d7058a 0x2124235849311e6 0x25de13d865091af 0x15406a80e311ad) (w 0xe6439c48d78416 0x1054427884307a6 0x10da517c4bb0926 0x1834047801508ae)) (q (w 0x20c32487a90442 0x214c099812f0262 0x64c459815702ba 0xcac57d81c50386) (w 0x28bc1f483ed07ea 0x212446b848309a6 0x1a74406848b0d6a 0x38c06780071096))) (q (q (w 0x15406f87ef01aa 0x124c1c888f309ea 0x1e04b846b0416 0xf4a047c3eb0a75) (w 0x494023873905e6 0x210c003818d09ee 0x15406a80e3109e 0x23cc2358493082a)) (q (w 0x7143d440078416 0x2184434886e80ab 0x50c15c420b90b2 0xbce00c87c88287) (w 0xa72459c39307a5 0x54179429d8afe 0x364c45942f3801e 0x6bc15c48b386d2)))) (q (q (q (w 0x12fc23848d7862e 0x15fc17a86ff0e02 0x28be1aa82d088e3 0x1e35a800705d5) (w 0x28c62358d57107d 0x2f7a53bc18d024d 0x218c43587170d92 0x34a254cc86110de)) (q (w 0x11c2553c3810726 0x7a42d144718e72 0x2c942f58b46967b 0x13846944b418dda) (w 0x25625a3c0e709b2 0x1b2443b87f30e2e 0x1e3e3c783be970f 0x36c19587231681))) (q (q (w 0x36e463880911da 0x1e625dac37907a5 0x1bfc38086c3082e 0x2a9c69f8822976f) (w 0x364235837f06f2 0x2fa630b87009777 0x234a614c08700bd 0x30ee43c88bb10d2)) (q (w 0x138c3c983930ebd 0x1e143384cb987e2 0x33e635582da999b 0x1ff2681c3f50be9) (w 0xf2a682c8bb09de 0xbc436343cb8782 0x2ed42414d0d897e 0xbde17b8670976b))))) (q (q (q (q (w 0x181435583451569 0x2f7c37388351102 0x34ee04b86990d92 0x34fe38b87151185) (w 0x1adc52d4d3b9a76 0x32143918a5b861e 0xc3c35b4d538bee 0x17dc52d82549ab7)) (q (w 0x22fc277880094b7 0xde41cc8aa69ac7 0x35ae5828876954f 0xb1a6b7c1931991) (w 0x231a163c79907ea 0xd411e4d6b9ad6 0x200c25d82c6847b 0x2f608180bc858f))) (q (q (w 0x35e659084bb09c5 0x1a9c2b186231ab9 0x2184391886a9abb 0x1bd43078ccc9b07) (w 0x13ac5a882f28deb 0x1c5c54c886b09ca 0xbce04b886110de 0x220254cc6850ae9)) (q (w 0x2d1a666c8770e46 0x357446f4d9181ae 0x1a9c3188c769b2b 0x36662df85749b2f) (w 0x21aa564c1031591 0x218c43788651aba 0x239c6ca88d49b37 0x7c1df4d959196)))) (q (q (q (w 0x36662b18d989b3b 0x219448c886b0d32 0x25c1104d9f90c6 0x265e04b89968443) (w 0x242a190c0970641 0x25c1a2490b812e 0x260604b8980868b 0x3a54bc097152d)) (q (w 0x25c00a400f812e 0x6604b8018802b 0x2d523bac0970ee9 0x25c5b94b55812e) (w 0x2df604b8b7c96e7 0x2f6a65ac0971969 0x25c6064bdb812e 0x2dbe04b8b6e981b))) (q (q (w 0x2dfa685c0971a15 0x25c6a54b7f812e 0x34d604b8d349a97 0x20aa04bc09713dd) (w 0x209c41e88351aba 0x3c3e449ef834a 0x368e20a8cd89b43 0x121a6d2c3370ec9)) (q (w 0x34cc3054da79b22 0x3c00c87c29b53 0x1fcc3ae88809b57 0x6400a87c49b5b) (w 0x171c6534daf801e 0x36c60728484994f 0xa4c65e4db390de 0x36826dbccb11b6b)))))) (q (q (q (q (q (w 0x15da6d0c019002a 0x36e62e681bb0bf6 0x17340dd85fb0af1 0x3c00c87a89b77) (w 0x36fe553872a9b7b 0x308a5d3cba7152d 0x2bc26e0c981069e 0xd3c11045838b06)) (q (w 0x31dc32a8c149b87 0x1bac37686730d32 0x216260ac5570d92 0x11ac6db4dc581ca) (w 0x1ce402384929b6f 0x63406a8d93024a 0x13ec1e98dc788d6 0x120c0138af909ee))) (q (q (w 0xfac5024af988d6 0x244c235848315f2 0x372616e800695f3 0x1d92616c5c31859) (w 0x21826e5c311062e 0x6243e64dcd81ca 0x373e2fb85788f9b 0x2a9c2414dd18b9a)) (q (w 0xa443384dd388d6 0xe5c161857f0f0a 0x1fec0df832b0732 0x1ffa3c2c69b1176) (w 0x1ff40df8397185a 0x130c3c2871712b2 0x11ac39586c90d36 0xf0c5c3872b1ba6)))) (q (q (q (w 0x37c01380cf15f2 0x120c1bb848501aa 0x29d40ea478588d6 0xb342bf83370eb2) (w 0xb0c1488cbd0596 0x202408081bf0656 0xf0c34d888511a6 0x9c06f80d50f0a)) (q (w 0x35942428483019e 0x1e166e4800708d6 0x32f608283990925 0x1c326e9c55f0ae1) (w 0x394435470d869e 0x13bc38b8d6e9bab 0x273c27a86b50916 0x3944314dd79b9a))) (q (q (w 0x36cc57c8dd69bb3 0x1e162358785090a 0x1bbc03d807d0c15 0xd3c6744af982ba) (w 0x13a46934ce98d4e 0x265c2ff894b0dda 0x230c3fd83450c52 0x36ce1a58d3f104a)) (q (w 0x38c09281471645 0x371e0718dc6828f 0x1e1427d83c317de 0x376e1e188c09baf) (w 0x370638a8dc116b9 0x375e6e48dd71bb5 0x1d403e80150f85 0x1fc6d54ddb8fae))))) (q (q (q (q (w 0x368c4f44ddd8f86 0x104420d8aea9b47 0x370466c86e71102 0x21dc40a84e10e2e) (w 0xf0c25d84f5170e 0x1e14269869b0d92 0x35465e872e95d7 0xfc43d1848701c6)) (q (w 0x27a420a87990a0e 0x1e8e3c284bb08d6 0x2bac3d184e11b45 0x375c1e187850976) (w 0x1a740df8c2c8f47 0x1e8e6e487a295d7 0x14c426d81471181 0x27a420a81010976))) (q (q (w 0x368e0c989ce828f 0x51c430817d1202 0xb1a6ebc78510b6 0x62413d890101be) (w 0x375c6644ddf828e 0x122c0a388610e2e 0x1e1426984f50d6a 0x2926ebc7a310b6)) (q (w 0x265c60a4de18116 0x12ec66c4de38e2e 0x2fbc6e388c09bcb 0x216c3c28de789f6) (w 0x37943c24de98f46 0xe44657888c9bcb 0x375c6f4820a9bd7 0xa1c11047a38f46)))) (q (q (q (w 0x9e40da4dd78502 0x2b2409480bc9bd3 0xadc24380290e5e 0x11ac6da82931b6e) (w 0x39446041298e92 0x24da3a4c7a31826 0xd6416348c18202 0x22ec09382b91a76)) (q (w 0xbe41c480230052 0x11ac24384d309ea 0x350a69dc88b1182 0x60418c888904ea) (w 0x222c27a8d6b1a7e 0x1d246e688c11a76 0x1d263d182ad0f0a 0x55c03d81310441))) (q (q (w 0x121a69dc99702ba 0x141c1f887ab1962 0x1e5a69fc4bb19b2 0x34fc1e5879d0252) (w 0x4a62358db50976 0x1d4c39981d704b1 0x16241ac8355062e 0x107420d8793052a)) (q (w 0xadc3e882b9082a 0x43cc84e3024e 0xbe41f880230052 0x11ac0728c13090e) (w 0x14b43d187850976 0x9cc44441d78e92 0x51411687d900e6 0x1cbc39e8745025a)))))))))) (q (w 0x60468482b90052 0x124c07f80fb0632 0x304c2438cd9082a 0x1d2429684bb08d6) (w 0x75c27087a301d2 0x1d78f0a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,92367097757783),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(21,515044718053547161499015979150),(30,13691822245),(31,1121523314164293729),(40,9076843046387410083975),(42,8449424029661579591814),(60,62871706577752443080212613),(66,6510329885),(71,436899746557763616),(74,572019278774272017),(75,1040433780048076967),(79,76774980719648480066453646),(94,26297162090371741957390355),(100,100067639189659),(104,1823994134915096582),(109,42207451444462911457906510266251116572),(121,53331817504836),(148,20937491106743615037795006996715839516),(154,9224371956933029240979),(160,34088081924117),(161,3431333108283651366932),(163,32040113316031070512627767),(165,1751936540138848260),(178,8228238752157111845004),(204,32040223829836485148057604),(205,30225580658762184805892100),(206,15906414724),(207,1004372544080191591),(208,74962477623119650682978454),(214,171521090464356159440531071550533581504578),(217,1315079681447600132),(218,1315106069726666756),(227,604186074354943536044875022504),(228,11275468809),(229,125355601207437),(233,1324087980348203014),(234,1324114368627269638),(235,631387505663451305596750061622),(243,75264192600716641195188359),(245,819750800968704134),(246,9224471047670106333341),(247,574473698510493251341944684678),(250,121503618965536),(261,810717208602132532),(262,1806001728584532012),(266,1472713363241877508),(269,53331683287072),(271,32040297616812779986280454),(272,102266259734690),(284,73752924623199418436657316),(286,98967322140813),(287,604184865318429929681886445700),(296,30239925592079),(298,1153054011127726268),(303,4564057206446336809721012212007047),(308,7047444454062500708488),(327,6510067760),(334,163425616602537183589726994436),(337,9076883578782177681577),(341,837769598330101906),(349,3557179428),(350,9076798001593970114583),(355,2292174759936580771259925106393116),(356,57180980633668),(360,69825297104947),(377,74355579301681362094522420),(378,1819524075560099884),(379,441397847687389234),(380,262472306053444592836966252548),(388,1144046262788087982),(389,9076897086833086128283),(399,32038784983802034472189980),(400,851279847053607069),(403,6174572597),(416,14757962747159199006766),(418,1148522920622260386),(434,80273342496835),(438,213861857525859),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(445,3837377684776531107872),(449,8523726907),(454,13691822212),(455,15302434948),(463,123616465476733269268643844),(464,12027736550504854511622),(469,14966907031),(470,126457663250566),(473,62126568210477),(481,1491011),(484,1130525566757953671),(485,1567305453124837404),(487,30240126771220),(489,15053020595190753755202),(491,923326993851793540),(493,314468810091802611547632033836),(494,932334193106534532),(496,27808466988384412825075716),(497,986377388634980484),(498,9224471044919448272978),(499,119860593524899),(503,38387564232378275183771710),(524,4169459613797343174701),(527,1153058959935643709),(528,10810269458237556883522),(543,123314603042287727034376258),(547,572019281995743291),(552,9224470977293241294865),(562,508967238012370989),(568,172881056573557672137484684199246769995780),(573,119861130453138),(593,12950091770787864870978),(595,999917878962077846),(598,3557179421),(608,6376087572),(611,53803323994527483543601180),(619,572010485097168925),(644,311992929939422362203222278210),(661,13221158932),(670,752161617890566214),(671,6509994006),(678,554003234286264358),(688,140204444582076),(690,15436906723),(693,4685981958661636603942),(695,468429893160902701),(700,1062977070777794724),(703,1823994134176776196),(705,33551491892913852274630695),(715,131406002446470),(716,53331817111572),(717,609136625549358436973200851078),(720,1071984270166769830),(722,1148554810553376956),(748,468430992672546863),(753,6174179333),(754,4169432579004164341805),(755,57181383319588),(756,6509994013),(761,1639371844329504812),(762,1639370194458083372),(771,73752924623204367514050724),(773,1080994217999302828),(777,18777597050402363529304283675741339692),(783,13503521126143398363182),(784,53332152868917),(795,1144046262788341934),(796,1080995317645164718),(797,1144046262788145326),(798,1144045712428351662),(801,3837377681476049936437),(832,140204444582108),(857,9076653868811560468503),(859,90713736257556),(867,1837537925454839866),(886,140753327849660),(888,4026966066),(890,1000293939306824141793743487026),(902,1153061708313116847),(903,1144045712428294318),(916,53332622442525),(917,47834259308599),(918,1769950938648330244),(919,1787965337157812228),(920,12684025909),(921,1751958533056086060),(922,1769972931565568044),(923,3318039),(924,1842008532686258180),(925,7748447747163028619411),(927,25994340335139282386731012),(928,262470492037476332793191841836),(929,3219739),(932,631417124530566859843152109655),(934,3252517),(936,3350821),(937,3186983),(939,3252519),(941,3350823),(942,8892344052960971694228),(943,14352044320389790793794),(944,1783483730447679532),(945,14499618272979467206722),(946,1819512527466643500),(947,1842030525603495980),(951,14794766178158820032578),(952,14942340130748496445506),(953,8191322747111268819079),(954,9408924967160140701858),(955,14647012061239258005510),(957,3252551),(958,3285319),(959,3318087),(961,224307217989731),(962,38085627907365398196748375),(963,14610298737421724516418),(964,4563894325),(965,4161241117),(966,3219805),(967,152464114761132892237933292391890264653832),(968,3318097),(970,3318109),(972,262472305979671133941301526556),(973,3318111),(975,1148554810352263394),(977,631387505663451305596750061620),(979,80273342496875),(980,92368775725188),(982,1026900988382969956),(983,1143994578694602878),(984,1080944183911415920),(987,2990429),(991,963850593599782998),(993,819735405523927094),(994,1035908187637710950),(995,1008886589873487968),(996,810728206269186100),(997,657604719426961424),(998,85771570913308),(999,277318517883936931955645480969),(1004,2150098844208105591415719610859524),(1009,90713400713236),(1013,594282856124500891624589729940),(1018,77380144848956864486310063),(1019,1117012568181407864),(1025,508963938873499696),(1029,62128917159968),(1031,441403896880578610),(1033,7674633757517434462344),(1035,9445818463007429746864),(1036,8560329705973257527462),(1038,8560329705973257527465),(1039,9445746396616225054880),(1041,572011034853392434),(1044,1842030525804879918),(1046,8781695141208258961583),(1048,55528894382125),(1049,9224227824150620070045),(1051,6510051376),(1053,9445818460807936712880),(1058,633898146344346174194414067868),(1064,7583809553),(1070,77380476926383387733360844),(1076,17114603703),(1080,140204243296431),(1081,32989040254996),(1087,1148553160011006142),(1094,1035926876180766772),(1096,77380661380311127124476073),(1098,262471701406067351385574752260),(1100,6376087620),(1101,8855473082259450224692),(1102,139653278580805),(1104,62126567981073),(1106,1116972980930379896),(1108,1144039658134380649),(1113,32039855025575894637010948),(1120,5838921748),(1126,1153061708514517214),(1131,55528894341140),(1136,2150170650171398972044576559562772),(1138,3837377684226439749664),(1140,73753182850590451203686494),(1144,56631157776466),(1145,6308945942),(1146,69825297276990),(1147,1026920778719633462),(1148,4026982453),(1149,9408812373322977894598),(1150,3557031958),(1151,1071984270166614182),(1152,47832447057940),(1153,572024230469492798),(1154,1153061708313116883),(1155,2147663889),(1156,8854932610720404930640),(1157,8301953676907440742550),(1158,4169459613798215843917),(1159,34088551882774),(1160,8707854093673433071668),(1161,6174728212),(1162,9408839395470833500310),(1163,6174728245),(1164,1067452075250319412),(1165,1153057310669373660),(1166,495453140528439366),(1167,9408961004756541432034),(1168,1153061708715753660),(1169,6308945990),(1170,1121528813937426647),(1171,9408961009155393257688),(1172,69827176546359),(1173,1085495068914892996),(1174,1121520016703504534),(1175,76773467834398767863037980),(1176,9076622340864583655447),(1177,5839028244),(1178,1153061708715884732),(1179,5838651412),(1180,69827176415287),(1181,1040449722765156487),(1182,1148552060499361980),(1183,8412724170455587283040),(1184,30240126828564),(1185,1153058958325751965),(1186,572019281996005438),(1187,140752254034108),(1188,1153054010523623612),(1189,1153054009516851357),(1190,8781695141206178586793),(1191,9076770979995400429718),(1192,69825498669118),(1193,999920078253867162),(1194,92368640671764),(1195,4563820564),(1196,1153058958661296285),(1197,8191340745016902598798),(1198,15302434981),(1199,140753327849651),(1200,53198639728292136364343429),(1201,1067457028019355804),(1202,69822679744544),(1203,69822679760934),(1204,74357940935341591244529842),(1205,45633759518740),(1206,62128917299232),(1207,2292182188181463838263381710028846),(1208,91817744195637),(1209,1153054011127464123),(1210,69825297047590),(1211,508966138500743185),(1212,34088551882790),(1213,1153061708850118878),(1214,17614360265099242864724736733840719876),(1215,1319612968828518444),(1216,103915996954786),(1217,32989040255012),(1218,572010484829143110),(1219,6778749010),(1220,122603130593312),(1221,14698602653),(1222,9003056068993060806820),(1223,69822679785510),(1224,609126650398519927660924878935),(1225,92369446641761),(1226,3837386668333064380454),(1227,103915527094429),(1228,486445941139333188),(1229,486445941139406916),(1230,75566866777478066511241399),(1231,9003074085041039228997),(1232,9076897086833690296498),(1233,53331817308189),(1234,1044961022799356068),(1235,77380440041904638860722390),(1236,1153061708850118846),(1237,9445881521099734106327),(1238,6510329948),(1239,117661570228358),(1240,62128917282848),(1241,7584096348),(1242,633898146676441616215547707565),(1243,9445818464106941382829),(1244,8302025743849005645984),(1245,9445818464106941358256),(1246,6510067772),(1247,73753035317191154129739940),(1248,1148555905367113890),(1249,47832447033364),(1250,7584096350),(1251,69826572460119),(1252,30240126844950),(1253,6778748948),(1254,122106193763039507017875505),(1255,12080873493),(1256,114905475416096),(1257,6778748981),(1258,9187541525778134745284),(1259,50581091942420),(1260,8191210155471317213334),(1261,125356405727284),(1262,8892402627796626964589),(1263,8892402627794478932049),(1264,10133700628),(1265,125356539945014),(1266,9224227824150620029085),(1267,819740900598718518),(1268,5839044663),(1269,1044961022799618212),(1270,9999974468),(1271,734156016010969188),(1272,3691421732),(1273,1080956276055965728),(1274,131952670416988),(1275,53332488224785),(1276,67623992074260),(1277,66528037576771),(1278,1080989262411431956),(1279,2147647493),(1280,554002134774620228),(1281,62129185620038),(1282,6510313552),(1283,141303955308656),(1284,53330877587476),(1285,140203907670206),(1286,139654687866932),(1287,9261364506677514371220),(1288,508966138299416624),(1289,1148538865957093533),(1290,37935298805765),(1291,6510329936),(1292,7584096285),(1293,14831984737),(1294,131956227768417),(1295,5838921757),(1296,436900845532217353),(1297,136904231526496),(1298,1144006671912935511),(1299,131952670416990),(1300,4169464113549619372064),(1301,544996034964398118),(1302,136901345738806),(1303,572008833816616993),(1304,98967321616471),(1305,29139205685253),(1306,117661570228391),(1307,62126433763345),(1308,62870636653085369849487502),(1309,72845455256526777146785932),(1310,1144031964371361887),(1311,136901480054836),(1312,594278926303732231058777817224),(1313,9187564047075007660208),(1314,53332152852509),(1315,999887088206897294),(1316,1040454673789214919),(1317,4058752127208035762198),(1318,100066027552789),(1319,7674638264415596716168),(1320,572024230469492830),(1321,1121523316177813670),(1322,631419243840446821342454792354),(1323,972895730301067411),(1324,9445881521099733999806),(1325,77380144817425069285744660),(1326,66497856833789775383339156),(1327,314470321470415540720478142508),(1328,544992186538844167),(1329,554003234286264390),(1330,50583038468167),(1331,1026919676925870100),(1332,9445746394417134698656),(1333,77380144799408473029337248),(1334,77379554476576516559077533),(1335,56631157776406),(1336,8117414171977224265876),(1337,1153058959735431356),(1338,56630687973398),(1339,6509723656),(1340,73753035317191151377784965),(1341,508963937061052424),(1342,1067447680156934276),(1343,9408852906269715513494),(1344,8191210148874247389329),(1345,7674638261117061832839),(1346,495453140528439334),(1347,9408852906269715611798),(1348,4685981960860727042096),(1349,544997684566949905),(1350,1080961229026295973),(1351,9076870068535266418886),(1352,633902378211998707192077582498),(1353,9261364533069014925476),(1354,1026919679208005684),(1355,77380661402821424854696098),(1356,9261364533069216522436),(1357,9408924972110828724393),(1358,9408924972111030050985),(1359,131400163344446),(1360,9261305965378909757502),(1361,604171565363247488111751913494),(1362,6493974569610130817105),(1363,32039855025573145724076050),(1364,32039596730626465721270276),(1365,6778748957),(1366,508963939007627272),(1367,6510116893),(1368,6509797384),(1369,37387422310420),(1370,1153061708849987774),(1371,1787965339640979460),(1372,7564011834922329391244),(1373,4685972948162437439538),(1374,9261373529272213880982),(1375,9408965480865357799581),(1376,62129588469808),(1377,118209647976595),(1378,6174687261),(1379,32946918338680239438708780),(1380,47832917008403),(1381,4161200147),(1382,6510305348),(1383,609131789255712075314554159166),(1384,69825498669088),(1385,140754602877118),(1386,1153061707239317694),(1387,77078171589914098054824056),(1388,47833453936695),(1389,1153055659790926011),(1390,9445858999802458120380),(1391,572019282063188035),(1392,62870636594536924620849285),(1393,69822679752751),(1394,9076798002144061571095),(1395,1144034165945630846),(1396,14831730708),(1397,1040457421158785193),(1398,9187550532977523703905),(1399,62129588469840),(1400,441397847553171511),(1401,9408965508355497582782),(1402,1117010915222388856),(1403,69827176046639),(1404,41543324370502047781942136711228326033),(1405,74962403673991226116571284),(1406,33853944744784538091667500),(1407,33853944758301934177763377),(1408,33853944681723146380099628),(1409,1148553161084879070),(1410,140754602934455),(1411,58830852235300),(1412,1148550411030552766),(1413,131404324577447),(1414,30239858483222),(1415,468430992672219143),(1416,3837386693622704234528),(1417,32040260876464610472935428),(1418,468430992672809039),(1419,140204444410031),(1420,140754602877111),(1421,77380661380308928101482672),(1422,486445941273698372),(1423,119687567288490562035482690),(1424,468429892825489444),(1425,262470492037476332790708486148),(1426,9445723861023552995476),(1427,8523702366),(1428,8523595835),(1429,3837377684776262672452),(1430,9224493560170953719986),(1431,12684083232),(1432,12819341344),(1433,633900866980320152935193092164),(1434,572024229395554336),(1435,1004420926618452022),(1436,108312969494662),(1437,57181114761233),(1438,74357498236005667501957255),(1439,1026940575633997924),(1440,633891797970984509971146514500),(1441,9076766462650871070886),(1442,972895727079120967),(1443,262471398731795987425350795270),(1444,57181383303245),(1445,572024229395554366),(1446,58830852235332),(1447,69826370846779),(1448,9445881518900375199951),(1449,9445881517800863269037),(1450,9408924967162288185506),(1451,8892262985418631422092),(1452,1085494518219399313),(1453,1148552061573103804),(1454,1148550410896113845),(1455,15053047628335000698926),(1456,72844717400281775747604625),(1457,74357830281905344559374511),(1458,140203907260589),(1459,981902380337037398),(1460,8191210148874046062737),(1461,6174761028),(1462,1117014217448464504),(1463,73753182850582757642616989),(1464,468429891281420293),(1465,42540285942067391756073175186058739874),(1466,633900262407243349266269446264),(1467,77380144857966262831538351),(1468,53332488609824),(1469,1148550411500036253),(1470,77380476912842898882805922),(1471,981897982156251301),(1472,633902378211998707191070949538),(1473,122408425186410819356295234),(1474,119688342092277903713206338),(1475,9408659232236297961500),(1476,1121528812125200541),(1477,15053034108739421585474),(1478,9408960977260159737924),(1479,53332622442513),(1480,609136625549340423124380074134),(1481,9002857887516692086932),(1482,4990076940713688697035309785858180),(1483,69825297047574),(1484,1080995317645164735),(1485,77380661375804228358561998),(1486,9187564042126399799464),(1487,69823657410009289765077124),(1488,66498484090639526938181777),(1489,7674638264415596716172),(1490,8892267488468502978700),(1491,633902378359595188227398795426),(1492,6493974569610130817159),(1493,9408961008055680303320),(1494,15053002578593220976646),(1495,468427692862636064),(1496,125356473090102),(1497,44534985916438),(1498,123314344724816451489873986),(1499,21103644606216427290403542375573471260),(1500,98531291680774055686422596),(1501,21103644583926554374315151878623764486),(1502,3837386691975785865248),(1503,468430991464718404),(1504,8560081976655523119113),(1505,56628540227631),(1506,463901001544548359),(1507,17614360195764928077450771906454241284),(1508,468430992672694351),(1509,109408386940996),(1510,44534851698708),(1511,7674638256168252850309),(1512,1148538315999994054),(1513,88255422209552704338296836),(1514,6778748933),(1515,633902378359595183829352505478),(1516,6510329873),(1517,9445881514498435940514),(1518,9224471047670844891356),(1519,1153058959735431388),(1520,57181383213064),(1521,1067410293070250052),(1522,131404995559591),(1523,62129319985231),(1524,572019281391763503),(1525,126455112474729),(1526,131952670613609),(1527,15053020599040051101762),(1528,9003074085041173471396),(1529,1121526065091354820),(1530,815243902068105350),(1531,1121527164602982497),(1532,572019281391935567),(1533,33853944744784538091667493),(1534,1008927827197288604),(1535,140204444467390),(1536,57181383442468),(1537,62129386848273),(1538,1035925232349929606),(1539,6778667028),(1540,486445941139210260),(1541,508966138433806372),(1542,633898146602650137418580377757),(1543,5839020087),(1544,5503483957),(1545,548917),(1546,5192928275965131871057595853938836),(1547,1946337300),(1548,53330475188253),(1549,53332488618013),(1550,6509740052),(1551,549493036112338997),(1552,69825498636317),(1553,9445881516150320775343),(1554,8892344075504718184593),(1555,609136020754362200886062203014),(1556,7305658333200229924999),(1557,9445881521099398504670),(1558,9003051565391419875492),(1559,3691421725),(1560,123709756727450),(1561,8523368657784919343254),(1562,126457663250599),(1563,1153061708514320574),(1564,3579082697410034696204),(1565,1026889990984695862),(1566,1315079681447600149),(1567,9445858999802726555741),(1568,140203907539119),(1569,140204444491951),(1570,2147647505),(1571,2147721233),(1572,9076770979996205965462),(1573,9445854496202495418584),(1574,69823015346208),(1575,9445854496203099398360),(1576,9445854496202428293336),(1577,9076798002144061571207),(1578,999917878962151559),(1579,9187577559523157352663),(1580,9003096603039176081572),(1581,73753035317191154062360708),(1582,9445746397716005191837),(1583,73753182904656193364926645),(1584,633902378359595187678180262094),(1585,633902378359608698477062373582),(1586,74357129229057803783684231),(1587,74962477623119650682978439),(1588,69822679760918),(1589,69822679785494),(1590,69824827285557),(1591,62129789796369),(1592,9076798003793396162695),(1593,72845344589573134576918664),(1594,454892702778163205),(1595,1148553160883445982),(1596,1108005919353659542),(1597,9076798003793396162710),(1598,70126147096801536703266948),(1599,34088417493021),(1600,619043772235100761120754499632),(1601,12684083248),(1602,1085493419378966716),(1603,7932955736241568268438),(1604,140203907653852),(1605,1148555359906676919),(1606,98410317651988),(1607,1126034063100444765),(1608,6778707988),(1609,544996034964373574),(1610,1148518522240155798),(1611,9002826357370357260436),(1612,1148533915738488982),(1613,1144046262788145329),(1614,9445858999802390003732),(1615,5839044630),(1616,9408911461862038323398),(1617,71939646596776409689276550),(1618,564568668108900889777277214868),(1619,9408924972108949561510),(1620,2576128490155799620174094440783916),(1621,140752186679453),(1622,88859885128367218314625030),(1623,1040457421293019305),(1624,1842008535035191302),(1625,131956831363177),(1626,77380476926372390133678242),(1627,8560068465856640852101),(1628,2150173130585465969776790174449692),(1629,131957436235919),(1630,47834259185671),(1631,6912925718),(1632,140751247286460),(1633,9224471044918843424836),(1634,1035941177348726927),(1635,14832672933),(1636,77380403053828803833544864),(1637,1044961022799421613),(1638,1157525167309324342),(1639,33539064520742),(1640,495453140528414807),(1641,47832446959624),(1642,9408938480159858024626),(1643,1153054010523426989),(1645,508963939276308557),(1646,508963939276185677),(1647,9408839397120100843670),(1648,47832447107091),(1649,131956697145449),(1650,9408884439712303276198),(1651,1080943082923106385),(1652,1148555359436914863),(1653,110016382124033657992216644),(1654,1148554810687865054),(1655,9224471044921327321245),(1656,9408852905719624155286),(1657,77380144799411770892746909),(1658,508963937866604583),(1659,2292184663457042605729569818902594),(1660,9408695262138332397718),(1661,69826371084375),(1662,8302034716959037333646),(1663,572017629976780822),(1664,45085144285189),(1665,1639370194458222636),(1666,1026942217787015196),(1667,544991085618315332),(1668,4027015221),(1669,1013429776952729733),(1670,1837537925454864445),(1671,77380476926383387196358829),(1672,53332622811168),(1673,1080990362929848399),(1674,30830043577577798159613956),(1675,8486529194685113376822),(1676,262463237744553761983627837444),(1677,9076870067985376010409),(1678,32038674285319895036256262),(1679,140204444598494),(1680,9187550527476676411446),(1681,508967238012510256),(1682,136905774579814),(1683,1008926177124515936),(1684,262470492037476332790507159556),(1685,468427693399597124),(1686,999917878961954963),(1687,77380255529416908495880348),(1688,6308945975),(1689,8744747577974843482260),(1690,71939646596761015184359593),(1691,549710667369995814319500083332),(1692,4686022496006420889679),(1693,66497340275413366634348689),(1694,69824827506767),(1696,103915929854108),(1698,6778708021),(1699,8560329705974398263431),(1700,119687567288493311217205314),(1701,631424986976139917556459077794),(1702,262470492037444807593115566084),(1703,126457663250575),(1704,47832917008437),(1705,72846230253998042341875732),(1706,73753182904656193365049541),(1707,6778667061),(1708,1071983720276615337),(1709,103914922221588),(1710,1148550411634647206),(1711,9076870068535266394247),(1712,1324119320187691014),(1713,121503216304156),(1714,6778749015),(1715,105009199374389),(1716,3556950024),(1717,9445741894110068604982),(1718,468430991934488644),(1719,77380403053828803833544861),(1720,9003074085041039228965),(1721,1787965339640979465),(1722,144296838723706290810587421937615167987716),(1723,262463237744594295481530769412),(1724,861637703140609352374933553180),(1725,69825498636343),(1726,2150170653798360943369593620054020),(1727,109408991092816),(1728,572008833883758630),(1729,1157524067797696564),(1730,9187491977934352736390),(1731,30238717411347),(1732,6778486837),(1733,51683221233697),(1734,1819482839713095684),(1735,212945636025596127444004290564),(1736,32039965665502439871258630),(1737,1842020080779714564),(1738,6124886547604452458596),(1739,1148544913673797807),(1740,9003096605238333579460),(1741,54407786769205916978675764),(1742,468418346275217413),(1743,7231934386406568001588),(1744,981897982156111924),(1745,123707139039253),(1746,14905446627756328017964),(1747,262471398879424004654052384774),(1748,594282856124500900420682752148),(1749,8043708269823003770934),(1750,557128030481673615725178568732),(1751,1035947774888738918),(1752,6174687285),(1753,631421661618267547455279857692),(1754,391858251249393671),(1756,9003096601389706879145),(1757,1085493417432424617),(1758,981897982156013702),(1759,262470492369544749367532380178),(1760,9408924967162623729826),(1761,1148522920823586978),(1762,100067638165525),(1763,1842025579747491861),(1764,824258245732139095),(1765,1819512527668027438),(1766,123157382692885),(1767,1085495068914647204),(1768,1085493417432391844),(1769,468430992873914404),(1770,131953475846165),(1771,1085469776657326242),(1772,125356405981205),(1773,539804123523457941504101105680),(1774,539804123523457941504101761078),(1775,2292174759936543868761279897722897),(1776,6494042131851214160008),(1777,5172571589052354718950011425759380),(1778,20937795367649190792369609404802760770),(1779,3911146645023324037186),(1780,10773407500783141036036),(1781,69217755492009345446109236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1220ec8691081 0xf0c3a4852d0252 0x4a63d181d7058a 0x1d2c33885690369) (w 0x2f439c814b0d8e 0xa418a813f063a 0x3a44a082b5090e 0x36d414983c30252)) (q (w 0x11ac3d181d7058a 0x882094c7850976 0x32b209fc3490686 0x372443741d78abe) (w 0x32bc46e4315910a 0x4a46e48884863b 0xd6416388ec8687 0x234c09382b91aa6))) (q (q (w 0xbe41c480230052 0x229c6f388c709a6 0x121c1bb81290f0a 0x1ca17cc46b01ca) (w 0x5141ad822d0132 0x1d1416d812d0662 0x1cbc35781df0e7a 0xae42c4802311ba)) (q (w 0xa443368295024e 0xbe425681810632 0x124c07b80ff01f6 0xfc46f284150836) (w 0xd0c43780e5090e 0x1e1425d846b1bce 0x4a444288a710ae 0x1ebc020872c80e7)))) (q (q (q (w 0x229c283812f0f42 0x65c0ae815700ea 0xcac06d8ddf0fd2 0x37c072880910de) (w 0x33c24080e301aa 0x27a446384151182 0x1e1425d84d3028e 0x1ce0398129114e)) (q (w 0x121a04ccd8b0a6d 0x11ac6e38d93142a 0x14e42078bee81b7 0x123c1b4818d01b6) (w 0x1cc235809911e6 0x4a621687068133 0x26046eb862b0cbd 0x1b9c37483f90646))) (q (q (w 0x51634d86c90bfa 0x3c00c80150035 0x37042908529028f 0x8b63f68715028a) (w 0x1baa17cc23b0dd9 0x21ea1a1c69b1302 0x26040118d9712fa 0x1bac28d8487024e)) (q (w 0x138426c80df0302 0x1b245c3869b0e2e 0x123c025836909a6 0x2b145c3435b88d6) (w 0x205443b846b06b6 0x1cc10588f31b92 0xd6e0398d310132 0x369a283c2a70f91))))) (q (q (q (q (w 0x13642358393154e 0x22f465788ba8727 0xe441cb837f0d8f 0x34c443b8487091e) (w 0xab4039846b1b9a 0x26604c884906b6 0xd6a39ec6090ddd 0x35bc3f9474581ca)) (q (w 0x146c38b86b50916 0x123c0258c130726 0x3ec235848509a6 0x2643a2886911e6) (w 0x1cc698807306b6 0xd6e6cb8de28133 0x24f42d181db132d 0x13bc34c85c30ac6))) (q (q (w 0xa1c32d47458d4e 0xd6a3a4c5c70c46 0x546de435b89de 0x1e4e00a8daa8f0b) (w 0x66e01483170335 0x2fba3d1c4dd1011 0x36e0c6853701b6 0x2640398d310629)) (q (w 0xe5c18e889c862b 0xc5407284870722 0x11ac6988885091e 0x1ce04c885700e6) (w 0x26619b827506c1 0xc564cb8a710441 0x2b2418ec24f03a9 0x103c1e947d199c2)))) (q (q (q (w 0x14e45688d111b26 0xda427e811901c6 0x25f618682209113 0x35c6c887391769) (w 0x161c6b040d781ce 0x39e19c8cff059e 0x120c1c98279058d 0x1cd43e083870c3e)) (q (w 0x1d543ad87630e5a 0x94c14c804d03aa 0x33fc16582cf0b0e 0x35321c9c46b0926) (w 0x11146ce4a158702 0x1f041c3861f090e 0x1d543ad87630e5a 0x105c2c3825303aa))) (q (q (w 0x40c3808d810d86 0x123c02583391272 0xe1e03988f308d6 0x134396875501cd) (w 0x27a456582cf01c6 0x21dc19c81011182 0x1cc27e888b1b92 0x354071873881cf)) (q (w 0x115c00a8ddc8eb7 0x4bc1df80690fae 0x5741f483ed0266 0xf4c241855302ae) (w 0x2a9c0c984ef0656 0x11ac52680d50eb6 0xda4281850109ea 0x122c25a839900e6)))))) (q (q (q (q (q (w 0x11ac24989370d6a 0x27a611283628f83 0x1f060738dc90f81 0xb1a538ca15090d) (w 0x2d040d98ccd044a 0x1bd2562c3c31af2 0x36b416186490522 0xfb45628879037e)) (q (w 0x285434d848307ea 0x15fc3ce83d30e96 0x1d6c277832b0296 0xf0c52680e301be) (w 0xf0c07d80ff14e2 0x140427e800708d6 0x1f0407380730a06 0x1f061b38a1481cf))) (q (q (w 0xe4a073cdc901cd 0x303c281850109fa 0x40403983391592 0xee2073c0e70727) (w 0x3fc50a4ac587da 0x140c280893701f6 0x11ac067848706ce 0x1bf2073c0e700e6)) (q (w 0x10c1dd4ac98c2e 0x376a1ccc3990926 0x154c666851914f6 0x10e4099812f0ab6) (w 0xcac1df815702ba 0x21dc3f9811b0326 0x1ad424584b51b92 0x120c2698487019e)))) (q (q (q (w 0x120c0598b4708d6 0x23cc06d804b090e 0x11ac69e848f06d2 0x1e0c41140db80e6) (w 0xdfc5538d93053a 0xe5c06d80fb0702 0x123c02583691652 0x1cc07388f308d6)) (q (w 0x39c2478369070e 0x6cc6bc40db88d6 0xb1c657827910c6 0xee46c18391111a) (w 0x52c3ce84390e96 0x38c3ad85530aaa 0x1fc40c984b501aa 0x1ad4245839901ae))) (q (q (w 0x13d442c883f10b6 0x13f443085030a02 0x120c269848701b6 0x346a06bc46b00e6) (w 0x39e3578caf0612 0xf4c6f58d930925 0x11ac1c0837913b6 0x140428180d710b6)) (q (w 0x36c039883f10b2 0x18346ac889a81af 0x18342ae85a68733 0x22543618cfb0ce2) (w 0x22341f686af03be 0x123c1c8885b077e 0x1d6c14e879d0796 0x222407180df0236))))) (q (q (q (q (w 0x216c24384830166 0x2ca406d8859107e 0x23cc235848f0096 0x276a14ec07301ae) (w 0x35c247829d1bd6 0x36c41f846b10b2 0x35c1c9838681af 0x304206bc0db10b6)) (q (w 0xa7606b80db88d6 0x155a1c3c22f0565 0x1e0e391839388aa 0x1e7609f89d90441) (w 0x28ca411c6170c95 0x364c01180290286 0xf4c24080d7126e 0x1cc281850107e2))) (q (q (w 0x13f41f8879906ce 0xd9c03985030a02 0x35c6d88143853a 0x1a6454c488988d6) (w 0x22365ef85cd0bee 0xcec6c98b5f19f5 0xfc41b38bb71972 0x22ca49bc3970702)) (q (w 0x22ce1c083f109b2 0xd5c15c822f0ca1 0x3ec093847106aa 0xec44598bb7126e) (w 0x1cc1c083af1a7a 0x12c1f8848106ce 0x2224479846b091e 0x11c614e852d01ae)))) (q (q (q (w 0x2252459ca5f0e01 0xe441cb86c709aa 0xdfc235848f1a7a 0x11c41f883670702) (w 0x1b1e0398889053a 0x11c443b84d5154d 0x1b1c47980fb091e 0x2224235829d06ce)) (q (w 0x1e00380d7122e 0xad414ec22b0369 0x34c40034471856e 0x2eec49141438286) (w 0x50c24184851112 0xf0c2358db50526 0x1c06b8073058a 0x77c2c588d4800f))) (q (q (w 0x1ce2ef85dd039a 0x32bc465837f0ad9 0x17742ed8cd111aa 0x35e003884f0bbe) (w 0x23541bf8aeb1195 0x213c2ef85dd19a2 0x50e2438377000e 0x6ac0df8b071195)) (q (w 0xb0c19588008d8f 0x50c34d80cf01be 0x11ac2f086710522 0x213c43386c70bbe) (w 0x1acc2494143800e 0x35c46a83910d5e 0x1cc14885dd19a2 0x1784338829310fa))))))) (q (q (q (q (q (q (w 0x213c0a185df08d6 0x239c37e8331000e 0x21f42ee88bf10d2 0x177c23586710526) (w 0x35e00385e10286 0x239c09080f71929 0xa4406b84fd0a62 0x213c43e8db100e6)) (q (w 0x1784338829301ca 0x1c0a185df08d6 0x3dc64a88e681af 0x1cc06b88f30df6) (w 0x19c4148829310fa 0x177c2ee85e108d6 0x1e0a18007109e 0x172406bc59b0b45))) (q (q (w 0x14c6184859e8287 0x20222cdc0df100d 0x37c3fd46b381be 0x22261f887988d8f) (w 0x269244ac7131241 0xb7443649178376 0x1f9a490c00705c2 0x189c2cf492380d2)) (q (w 0x276627387f6926f 0x15642aa8cf308aa 0x115c22e87f694f7 0x8844e08abe954f) (w 0x1cac5d9853a957f 0x27da583c101031a 0x11842ad49f7831e 0x14645ba4b418e46)))) (q (q (q (w 0x14643fb4b478d96 0x1c8c5a38cc896bf 0x64c195869b03da 0x2dd628c8782968f) (w 0x197a5d9c3fb0aad 0x1b941408bb58c5a 0x166c2424bb79302 0x303e29087f69777)) (q (w 0x482608c4fd11e5 0x301a656c32b0b36 0x1c8c5ef4cb9819e 0x298e3078a629993) (w 0x33362fb85cd0aed 0x5e2668c6050441 0xffc1c64cd984ba 0x201c2cd8c1699c3))) (q (q (w 0x18c448f4cfb8656 0xc8455f4d1b8b92 0x15ec0ce85769a7b 0x350e3978d489a7f) (w 0x6726a6c0df1265 0x6762bd85770076 0x354235839f17dd 0xe7424a439f81c6)) (q (w 0xe44395439d89f6 0x1f0c07687f2892b 0x139c27680189ac3 0x35e60808cbe9adf) (w 0x26bc0ed863b0b39 0x120a6c1c6a10286 0x35ec42c4b339666 0x134c5a388069b17))))) (q (q (q (q (w 0x122c1bf8d651a9a 0x2d1a6c8c2e3000e 0x36a46774b4789de 0x20a6c9c2c30d12) (w 0xd40db87f708ae 0x55c0ae8d930266 0xfa42a98933019e 0x353440387990326)) (q (w 0x140c1e184b506fe 0x134c67d869b0a02 0x122c47984f51b22 0x220c08088d1118a) (w 0x359400382e31242 0xd600382e311a2 0x192a041c1330fed 0x201a0dbc6510826))) (q (q (w 0x1b2438b8959143e 0x231401a841391de 0xb8c00389211106 0x38c65e8b22806b) (w 0x13ec235837f1266 0xf0c47984d509b6 0x24844418101006a 0x261c00382e311a2)) (q (w 0x1c171846b11a2 0x1a40c48124806b 0x120c65e8a1499f7 0x11ac0c6853709f6) (w 0xcac5514d4d81aa 0x1c08080cf0b36 0x24ca6c8c1bf0d3a 0x23bc281879907e2)))) (q (q (q (w 0x5f40c085550e2e 0x12ec27a84d3118a 0x364e24584b51202 0x1c0808d9111e6) (w 0x36746c889129b3b 0x364419c84129b23 0x2a8a209c007118a 0x1a7460e8101019e)) (q (w 0x3532551c101037e 0x35360c6853709ee 0x6340808cad1545 0x1c42551c0070826) (w 0x1fdc2948cad8c6a 0x284e341868f1426 0x284c16180cf1201 0x1bbc3028603157e))) (q (q (w 0x134c26e88070656 0x1b240df869d1072 0x284c6a68c1c9427 0x40460888ef031a) (w 0x104c5518331000e 0xf0c1718883006a 0x360a01ac0071242 0x217434286cb002a)) (q (w 0x1f54230841388ae 0x5f40c4855706b6 0x172439086931022 0x155c1ad841290bb) (w 0x1a43ea8197184a 0x21942e4885d024a 0x1e641f483ed1ada 0xf0c27a84bb0592)))))) (q (q (q (q (q (w 0x2164080848b1022 0x218439086931242 0x273c06784d310da 0x1204003803501be) (w 0xd449088591a62 0x218c6b2803514ce 0x1c6c35f435b806a 0x47c1df44138d3e)) (q (w 0x294c123853090bb 0x29d443281d50ac6 0x1d6437982cf039a 0x18c3ea857f184a) (w 0x1ae442e812500d2 0x40423581930aaa 0x273c43687210b9e 0x1d6600380e301aa))) (q (q (w 0x33b442ec26b132d 0x21bc34f893d17fe 0xb243cc83ed0eb2 0x218440884f50976) (w 0x21b41ad84d30d2a 0x273c49083c310b2 0x1204003803501be 0x248442c810111e6)) (q (w 0x287c3cc4a13806a 0x12ec281893306f2 0x33b41358cb494cf 0x21bc34f86c917fe) (w 0x1a5440884f514ce 0x21b4430872109a6 0x40450988f3000e 0x24841e1885906b6)))) (q (q (q (w 0x1b2452c4a13806a 0xce4437869f14cf 0x21643908a130662 0xd443688611242) (w 0x7041c64a13800e 0x1a144ea857707ee 0x2a8e34a85cf0dce 0x155c21c8dbf0eb1)) (q (w 0x273c06a84ef0326 0x14041ad83c308d6 0x216408088f309ea 0x21b443087211242) (w 0x244a1adc007006a 0x378a1adc35b1426 0x2ad463b84ef04d6 0x33c4e781930a36))) (q (q (w 0x21bc38d869f1022 0xd6c242800710da 0x284c01a886108d6 0x1d662778c5c86b7) (w 0x2184198871b14cd 0xd6c19c886f0d3e 0x1c436892110b2 0xe741cf435b806a)) (q (w 0x1afc2e488650242 0x6341e186930e26 0xd6c608886f0d3e 0x21b449088590202) (w 0x249a1cec007006a 0x261c43185cf0d2a 0x3044437869f08d6 0x14b4259839d0202))))) (q (q (q (q (w 0x248442c848b06b6 0xd6003803510da 0x2eda1adcb81152d 0x1a9c63b439d88aa) (w 0x13b44ec439f8c5e 0x24862948c0e89db 0x1b341108097126d 0x13ac6d049d98d0a)) (q (w 0xabc2b84a1389ca 0x208a157c671090e 0x18c091482384ea 0x2afe30685a094cf) (w 0x2e060bc8cbb0e21 0x2aca5dbc2ad05cd 0x2fba607cd290052 0xb3262eccb11a56))) (q (q (w 0x18543a04d29839a 0x15a62b484869a57 0x1f9c51bc189146d 0x1fdc22d845d11d6) (w 0x156c2aa881f0a1e 0xd2416d4d4d896a 0x35b60ef80e71acb 0x156a6c1c1931a99)) (q (w 0x14643fb84ed08b6 0xd2276ca7b0a1e 0x1a840a14a7b9a8a 0x2afe1c88abe8287) (w 0xd20c7c18f1141 0x2b1424148a198d6 0x12346588a1507a6 0x140c23588a1020a)))) (q (q (q (w 0x123601a80d90a02 0x228624388890909 0x1404281846b091a 0x285462e8482891b) (w 0x36427b84fb08d6 0x317601a846b197a 0x29d46a487570fa1 0x32f44998379142a)) (q (w 0x4140818a708fa3 0xe4465788da8207 0x1234441849314ea 0x1c5c47788a308d6) (w 0x1c53d88d1118a 0xa5c2708c0e820b 0xc642568bbb0572 0x41407288a30276))) (q (q (w 0x1404281803508d6 0x1c462871711de 0xad40cd82ba820b 0x11ac538419b81ca) (w 0x1abc6b6448d81f6 0x228c24681048927 0x1404281803501ca 0x1c462871711de)) (q (w 0xae46f48362820b 0xf4c18c81810ea2 0x121c24283f11112 0x140453d81050002) (w 0x1c8c47788eb0a06 0x228c23588c50e2e 0x41601a800701ca 0x4140c688fd0069)))))))) (q (q (q (q (q (q (q (w 0x123607f848c942b 0x41427d84f7142a 0xd407280071146 0x28561a9864e820b) (w 0x394235819b090d 0x3ec4518a7b006a 0x236a607c00701fe 0xa44334849314a2)) (q (w 0x3dc0808883181e 0x23ac53d88d111e6 0x231438b88ef0e46 0x123a607c007020a) (w 0x121c23581270762 0x32f623580e5031a 0x41601a8105181e 0x26a2607c3331b49))) (q (q (w 0x35263538631069e 0x35b627789971279 0x1a6466486851999 0x3676187815c9b23) (w 0x1fd26d2c6051269 0xc9619289971bae 0xc944b98dd7102d 0x1d62192c5cd0bee)) (q (w 0x122c27a8817896a 0x64c25a84ec92e7 0x2eee2698bba89db 0x36226d3c4b50ab5) (w 0x24dc1104da98632 0x4fc16d868d054a 0xc3c6c14dab8d5e 0x143c3fb86030dda)))) (q (q (q (w 0x41424588170a32 0x23142778a7b11a2 0x116c5bf4817800e 0x211444686cb08aa) (w 0x1f9a422ccc91b22 0x35366a68a37032a 0x23aa6c1c0210571 0xab424588451a9a)) (q (w 0x201c462831911a2 0x394082846b15d2 0x1c40b803514f6 0x13f458288ee902f) (w 0x220c40b8cbd09ea 0x205e01a8105000e 0x201c69889731189 0x40460e8973985e))) (q (q (w 0x3940828007102e 0x205e1708105806a 0xd440b8c6d10ed 0x4143908713118e) (w 0x1c4c170888495d3 0x35360828ae909fa 0x13f46a688a718b9 0x3176082871315d2)) (q (w 0x353427d84f70fa1 0x1c4c57484fd114e 0x40c62e846b020a 0x229c27b84fb18ba) (w 0x2ba427e846b1a9a 0x3072081c1050e26 0x11341de44f78202 0x34c4170888089f7))))) (q (q (q (q (w 0x25b4082871f0206 0x40e5748103031a 0x1f460d583771859 0xd2574c4450f31) (w 0xb8443d4c5d81ca 0x278c2698d529a9b 0x36b6243848506ee 0x11ac170888110ee)) (q (w 0x31b401a8c5d020a 0x17dc64e4db1806a 0x1afc6a2867d10f2 0xb8444085d10966) (w 0x1a4c01a846b0916 0x14b40828c5d0206 0x36c427e8d311b62 0x15ec18c86b69b63))) (q (q (w 0x121c24283771112 0x172453d88790ac6 0x11ac40b83c310f6 0x317428085030d26) (w 0x29c235bc035020a 0x32fc07d80ff1826 0x11ac28185010d6e 0x1baa07dcc5d006a)) (q (w 0x86448586cb065e 0xc24135805b002a 0x294c2cf8143074e 0x15ec302860303e2) (w 0x12141bb84d317e6 0x1a84235848b090e 0x1ade2b186930b92 0x21dc43d8a7b10f2)))) (q (q (q (w 0x11ac07d88f1102e 0x40c0828035055a 0x36c431f8c5d0de6 0xd207dcdb1138e) (w 0x2cca07dc0fb18da 0x2202157c2af0d82 0x35341708885119a 0x13942758792902f)) (q (w 0x18bc6cb8cb5119b 0x348443d86c9156a 0x1a4c442881510ee 0x157c1574a719a4a) (w 0x2aca157c46b06fe 0x1fcc2bc831906ee 0x2a5c6b686050376 0x221440a869f1886))) (q (q (w 0x35ac61d85cf05c2 0x1a4c23584f5180e 0x41408180fb01ca 0x146c43b4a7b806a) (w 0x205e40b82e1110a 0x221443b851b14e1 0x29ec4788a7185c2 0x3ec081810508d6)) (q (w 0xb842e4887a94f7 0x122c69284b30d7e 0x1afa599c52d0d26 0xabc34f88790b9e) (w 0x2ccc25982e1110a 0xd42458a7b0a5a 0x3ec08181050d26 0x2cce4cb86ea94f7)))))) (q (q (q (q (q (w 0x15ea20fc41f0569 0x1bac0d586850a56 0x234c18785cf13e2 0x1a4c2778d4511f2) (w 0x231c617880901ca 0x359c55a4c3b8c42 0x34c427a8c3b0d3e 0x41401a80fb14f6)) (q (w 0x333441a40fb8206 0x359c38541038346 0x1b2434f88f309ea 0x107e20f891294f7) (w 0x317621584230aad 0x1b2438484311569 0x26bc1338a529a43 0x35c44f84d258c76))) (q (q (w 0x66611581989a9b 0x29ea20fc293083d 0x369454b4a7b8202 0x359e55a834f1302) (w 0x232a0e5c1cb141d 0x1b2c3754a0f980e 0x1fc44e785989ad7 0x369631286589ae3)) (q (w 0x267a6d8c4c90fed 0x1a6411f499f8bd6 0x23442dc88ea847f 0x316634c8c589b6b) (w 0x36de46185b71175 0x20b26dec6310b3d 0x14c42d14dbf84c2 0x371e34c88d09b83)))) (q (q (q (w 0x37264f8829d11f1 0x296a6edc8f910c5 0x1f444a04ddd89a6 0x17fc3a447d19266) (w 0x88404b8dbc8e93 0x17f43314dbd8d4e 0x37962dd80069bbf 0x293a6f3c5ff0441)) (q (w 0x20cc1104a4f8506 0x1b940728c9c9067 0x18ac5ed4de988d6 0x37a66f486e69bd7) (w 0x37ae4cb832d1bd5 0x1c2a6f6c62d0cb1 0x2f6c1a286291b62 0x24d437585ff0bfa))) (q (q (w 0x1aac38a86c91072 0x37be0c087fa9b63 0x37c636584e90ddd 0x269a55fc1cd157d) (w 0xd1c6e146a58d4a 0x37ce277893c9b87 0x1a143668b630441 0x151c6d28a129beb)) (q (w 0x330401e4da58dca 0x29cc34289d50aee 0x172c2fb871f0d26 0x13bc4e78c9c9bef) (w 0x17dc235848b0d4a 0x1b6c38f86930b96 0x5e2352cb9d1bee 0x16bc15746db827e))))) (q (q (q (q (w 0x1a9417242af8d26 0x2fc2352ca311096 0x1a9442a4a318b7e 0x2f6c31889968d4b) (w 0x18e44d44bf1865a 0x1076617841c993b 0x3342695c6171a55 0x4fc4194cd18d9a)) (q (w 0x1b9a419c6ef0c0a 0x265a6fcc60309e2 0x14d426986eb1a92 0x1fbc34986c9101a) (w 0x21326fdc44b148a 0x37ee2358dfb11e2 0x212c31782af1099 0x158427486050f0a))) (q (q (w 0x2a5c4cb8cb50b4a 0x13d46768bff04d6 0x1a7c52287ef1bf6 0x203442988570d92) (w 0xe3463e42af8d26 0x17040d3800d165a 0x1bac66886ec98fb 0x348464e4cd1932e)) (q (w 0x33b617d832e993b 0x1a4c621cc431ad9 0x10743f74dfb901a 0x215c15788491bf6) (w 0x349402d890a855f 0x1bb220ec63314a6 0x37ee4cb82210c12 0x20b26b2c1e51ac9)))) (q (q (q (w 0x265c09f81e5083a 0x37e43758c7d1a1e 0x10762e084ef0d26 0xb6c319810f1a49) (w 0x1a840f28349105a 0xe3411f4c7d8b82 0x16740f489ae847f 0x8fa687c63b0b3e)) (q (w 0x343c1ef847b0016 0x180c6a0832f133a 0x158c37386eb0c0a 0x181417c89a49a1f) (w 0x34964e3884885f3 0xb9463e86890839 0x13bc648884b19a2 0x349440686f30916))) (q (q (w 0x107634982af10a6 0x882489c4d31225 0xbe434486cd18fa 0x170435086931a1e) (w 0x351442589130ac6 0x10743f78c2f1082 0xabc40686f30916 0x244e648884a883b)) (q (w 0x140c280848d197d 0x11ac20e884d11e2 0x3941578843109e 0x107613a8dca855f) (w 0x1c8442487131449 0x3342157c853055e 0xabc41f448d89de 0x18c441642af8d4a))))))) (q (q (q (q (q (q (w 0x24843178c8a8a03 0x1b2427484f10fee 0x184630886128a07 0x3592309c2af10a9) (w 0x133c23d46a58d5e 0x267418680cb8196 0x1a4c2d2430d854a 0x169628e8cde899f)) (q (w 0x2d42512c69518a1 0x16e466e4b518e2e 0x20ee391883a98a3 0x33320f6c69b03d9) (w 0x6a40814c7d8d32 0x2d8e3578b628207 0x2aa2666c6991bf1 0x149c5aa4aa986d6))) (q (q (w 0x2c061148b0096ab 0x352a544c5b11511 0x1ab45c84cdd8d56 0x2f614d80bc9723) (w 0x37aa0a2c7150289 0x1a64668429b8e2a 0x123634c848c99a3 0x25ba444c3671111)) (q (w 0x1774308496f8bb6 0x26560e789948c23 0x305266fc4ef1bc5 0xcf45a74c1589de) (w 0xe76391839c9a1f 0xb1a419c6991065 0x1a6408142c79582 0x2f623980bc8207)))) (q (q (q (w 0x20ca60ac7171829 0x365c65a4833932e 0x137429d4ab5956a 0x2df61a38b7c9a4b) (w 0x359a6a5c51b1acd 0x13dc4244d6589ea 0x115c3c24d67945a 0x32ac37685570c06)) (q (w 0x1fba6f1c32b09de 0x1f4c0ca8de3143e 0x23cc67d884b09ea 0x1c842358101180e) (w 0x287e1578a2d1ace 0x21ba6b3c20f1065 0x18844634c3b9876 0x231a6f5c71310de))) (q (q (w 0x37ac27b886114f6 0x1bb43668de694f7 0x8826f3c9970dd6 0x20cc34286cd122e) (w 0x37e60df8c7c9bd7 0x3ec2d785b9102d 0x2d444668c88902f 0x22042d98a70919b)) (q (w 0x14b440b8879119a 0x3ec2d486bf0966 0x221443e869f0e26 0x3ea40bc6930916) (w 0xb8440b48cd941e 0x21846a288ba902f 0xc3c682893c941f 0x234c4318ddb185e))))) (q (q (q (q (w 0x1a4c20f4a0f941e 0x35b44e187f0883f 0x16cc43285631a36 0x3ec20f881105e6) (w 0x1c8461d86c90d3e 0x1a4c27b8a0f14f6 0x2002179c8171922 0x20bc4338c2f1886)) (q (w 0x29ec3908c3b05e6 0xbce50f8693102e 0x198a20fc1891889 0x379c27bcaa30502) (w 0x2204269871f0bee 0x30844e389ad0fe6 0x205e40a869309fa 0x9ac409854102f1))) (q (q (w 0x294c2cf805100b6 0x1a840ed808b0286 0x21ea028c1950ac6 0x36b444085b30d6e) (w 0x21e440b88770e42 0x1bcc23582e110b2 0x21f22a0cc9101f6 0x23322a0c54105c2)) (q (w 0x205e23585a90b9e 0x312c6d28c0d1089 0x233639088110d26 0x37da1dbc3b7090d) (w 0x218c48c886b119a 0x233431f86b6919b 0x21843908d7910ca 0x31b46488d8b10c6)))) (q (q (q (w 0x1bcc40b8541058a 0x287c1718a1f05e6 0x19f434482da85e7 0x1ade2878b5e8a83) (w 0x5e40ba80930105 0x150467786030d6e 0x64c6f581d90692 0xc3c18c880709de)) (q (w 0x140c6f540839072 0x23445228501100e 0x20e450588eb0b72 0x36c2049c34d0b52) (w 0x23ac2fb87151bd2 0x236c2d785b311a2 0x21b447786c90126 0x24e46288e3020a))) (q (q (w 0x231404984fd1979 0x24e179861310da 0x43c0418c8d05b5 0x10b448b89af027e) (w 0x77c6578d590ac6 0x16a441c848b0d5e 0xbcc46888e3020a 0x13b45dd88448107)) (q (w 0x236c2d988eb0e46 0x24c64888d10106 0x414436846b0916 0x20e17988e30c26) (w 0x25cc47787171189 0x24e1798c6d0c42 0x21b404980831105 0x301c468408385e6)))))) (q (q (q (q (q (w 0xbcc23580830d32 0xddc54c86ee8107 0xb74041409389a6 0x43e179888310aa) (w 0x201a276c2f310a9 0x2152281c181168e 0xab447185b9006a 0x205e119864a8d6f)) (q (w 0x233609f8a810f39 0x43a4b9c08b02ed 0x23bc27e89c39a62 0x2402507c2f3118a) (w 0x43c041848b0a06 0xbcc4758a0f05e6 0x270c6c984888a07 0x16cc46d8aeb06ee))) (q (q (w 0x1adc4688855020a 0x20c45188e30a06 0x283c29682f3021e 0x35245be8a0a821f) (w 0x2342281c7150d92 0x236c33f85af1bf2 0x1b242818921174e 0x20e40a28b650e2a)) (q (w 0x23ac42a88e3020a 0x1ade1798083021e 0x2e4a480cadd1269 0x26940ce8dbd0646) (w 0x234446d81bf0ac6 0x4142d485b90b66 0x20e447186b709da 0x43c041869b05e6)))) (q (q (q (w 0x43e1508dbc8107 0x215a179c0df0fdd 0xb7c42081011822 0x13b642a82af1092) (w 0x212a35bc0df0fd9 0x250c269846b130e 0x14da49ac7130d92 0x250c26989351aca)) (q (w 0x20c0c680df0fde 0x1a7c309869b0d92 0x13b640684ed0e26 0xb6c2d383ab19b9) (w 0xc3411081e50c62 0x184e1a286ab0ac6 0x20e469e89210e19 0x14a41a78cac8e1b))) (q (q (w 0x13b627688548a53 0x158c2e0862f123d 0x13b62768848923f 0x13bc1958ca51649) (w 0x33c17987211243 0x24d615784ed0106 0x1f4c27a81951bc5 0x1c840808cfb11e6)) (q (w 0x13b40418a2d05e6 0x33ba157c935055e 0x1a6c3f5815d0396 0x2484391832b09de) (w 0x13b666c809e8397 0x2152490c4570fed 0x3946c542af855e 0x270e38f8c4e926b))))) (q (q (q (q (w 0x16e42d78dd510ca 0xabc0418867006a 0x12cc0728a0f8d26 0x287e041848b1bb2) (w 0x249e349869f124d 0x249c072893510dd 0x287c2e784b305c2 0x20c6e682af0916)) (q (w 0x1ae424a82a2926b 0x16bc6ea88651bce 0x11ac6ec8a0f0b72 0x371440889cf09de) (w 0xabc433803505c2 0x39434989350e42 0x246427b46b98106 0x12342b384ef1baa))) (q (q (w 0x13de39089cf1022 0x33ec51280510fa9 0x123427b85b310ca 0xb846e281010d72) (w 0x219c40880350b52 0x1c84157848b01ca 0xd604189cf126a 0xd2028c0df0ffd)) (q (w 0x1c3201ac2af05c6 0x1c540a28b6d0c52 0xcac4778b5d16ca 0xb742cd88831af6) (w 0x231415788390106 0x9e413a8766891b 0x1ae6072808289ef 0xd435c848d10d9)))) (q (q (q (w 0x20c072886c891b 0xa9430946b9806a 0x23bc08782c28c27 0x220c2cd8d7b0656) (w 0x245c35c81bf05ba 0x234446d86990ac6 0x123447585b90b66 0x20e404180cf118a)) (q (w 0x238c15781050b52 0x17f46064105806a 0x1f9c1fe8920821f 0x4cc25a8cfb0aa6) (w 0x13d40c9815702ba 0xcac277810111e6 0x122c16e859b1106 0xd41578083019e))) (q (q (w 0x121201ac6b9020a 0x16a423589330126 0xf92041c035000e 0x332c2ba82bf1bea) (w 0x1a6c35785631462 0x203442588530bee 0x11ac2de85bb17d6 0xba417580070b52)) (q (w 0x212a049c0350d6a 0xd544fc41058b76 0x360455f870082af 0x330a157c4fd130a) (w 0x8821f2c5f70d32 0x37c45bf448d8c26 0x123430289a50aea 0x1b242b18699132e))))))))) (q (q (q (q (q (q (q (q (w 0x143c2aa448d8a02 0xce4157461389ca 0x1ae619c8840855f 0x1c5450587490689) (w 0x1d2645480068e1b 0x14846eb89b51b79 0x188c61583471942 0x23ce36487151416)) (q (w 0x1a9c47981a50b3d 0x1c2d487490c46 0x2242490c093006a 0xd1c6eb82210bfe) (w 0x1d2438a8a0b10e2 0x6a433f8093006a 0xe4464f48919242 0x77c6d5881d01ee))) (q (q (w 0x2a6a40ec0070b52 0x2372386c70d0352 0xd2490c8d30b5a 0x16d446449359bca) (w 0x22444fcc935136b 0x22f2507c035000e 0xcc4380493f927e 0x1684346860d05b6)) (q (w 0x12441c880f70b46 0x261627e86af130a 0x11ac0ef8de51176 0x218250fc0070b52) (w 0x21e2516c859055e 0x11ac6f288bb055e 0x24c50f80070b52 0x2d02507c035141e)))) (q (q (q (w 0x12143ef84d3032a 0x122c07284b5083e 0x218c50786b508d6 0x1c4fc8035126a) (w 0xddc06d4935806a 0x158c34c85f70aea 0x36e01a80070b52 0x36c437881d1459)) (q (w 0x18fc081846b11e6 0x24d40498563122e 0x36e01a80070b52 0x40c2fb84ef1819) (w 0xe3240ec7230c7e 0x1c8c40e884509d6 0x28c42ba81c101b6 0xd400385a90ac6))) (q (q (w 0x24d42fb86990126 0x9c44e8866281b7 0x6ac6e8481d86c6 0x121c18783770572) (w 0x1a64049846b0106 0x16d443240838bee 0x24d40728082908b 0xd400380db108a)) (q (w 0x36e38688a88107 0x2f6c21884cd1b5d 0x1c544158775028a 0x133459f470d96ca) (w 0x1dd40a28bdb0862 0x2d9438685ad104e 0x15944908cd50e2a 0x36e34d829f01b6))))) (q (q (q (q (w 0x134c26e89430459 0x2c1a0a2c7150d92 0x24fc68b814508d6 0x1c06d88911242) (w 0x36e0418093006a 0x24a0a2c5bb1175 0x345a116c08305ba 0x283c49f822d1af6)) (q (w 0x36e01a800701b6 0xcac49988710d65 0xddc33f83e51302 0x6fc63e86851ba2) (w 0x36c081808308d6 0x1b1a386c0930c7e 0x1c344998a4d1af6 0xddc16e83e50656))) (q (q (w 0x6fc63e8dd10d0a 0x20c049846b01b6 0x260456d822081b7 0x16ec4da43e58d36) (w 0x34d424a88f68e1b 0x12562d482190c4e 0x12541f288c11029 0x335c1168093000e)) (q (w 0xd4235848509a6 0x1dd606d87230106 0x14b400385bb1a09 0x1ada438c0df006a) (w 0x224606781a30eba 0x21c466b849507c9 0x1c049872308d6 0x1dd44488035045a)))) (q (q (q (w 0x1c386808301b6 0x16ec413422d806a 0x640078374892b 0x1a14539839d002a) (w 0x364463e84e509d6 0x1c8c11681bf0206 0x24c31f808301b6 0x1a1433b86ea8107)) (q (w 0x1a341528dbc81b7 0xd46718006845b 0x9ac07347758106 0x131c16d848d10e3) (w 0x10b40ef86af058a 0x21ba246ccaf1ab2 0xa4415282b71b7a 0x6ac30184dd091a))) (q (q (w 0x30b42ba84850346 0x327c1bb80f7130a 0x20c235848b1266 0x158c48b81df0d32) (w 0xe4401a80070b52 0x32cc3ba8093195e 0x123601a8083000e 0x1c24685bd1185)) (q (w 0x350a246c0350106 0x38c405886710b6 0x2cc0c680ff01ca 0x32bc1c88c9f091e) (w 0x37543ba809308d6 0x39443240ff8106 0x37546e685b101fe 0x20c01a8007091a)))))) (q (q (q (q (q (w 0x21ac2d8886481ff 0x123e2de8880891b 0x2162263c0071282 0x30b40d584c71182) (w 0x3752263c93306ee 0x1c26388918b7a 0x20c07f86990126 0x1a07fc775006a)) (q (w 0x20c07f84c79966 0x16f443540ff806a 0x24f443882da9183 0xae415b830f0522) (w 0xddc2698c2d0356 0x20c2358933090a 0x77c3578d590d32 0x32bc1c88c9f01ee))) (q (q (w 0x1c44887750126 0x230401a80ff0106 0x32cc0418035000e 0x3fe01a80070106) (w 0x24c00387d1091d 0x1dd434c80ff0106 0x20c6ea40ff806a 0xd400385bd01fe)) (q (w 0xd404180071182 0x1f4607b8c6a81ff 0x20c00380ff1965 0x14ac57540ff806a) (w 0x14ae049877501fe 0x20146de82191a79 0x220415784dd11da 0x16f423588351186)))) (q (q (q (w 0xb74041846b0906 0x1c2d48563122e 0x24c5758377006a 0xd4263877501fe) (w 0xb7424742af8106 0x24bc1488c68898f 0xe4419587450586 0x40406f872b100a)) (q (w 0x1a642b3846b106a 0x131c067852d037e 0x24c041877501fe 0x1c2de8035000e) (w 0x32cc29582af006a 0xd601a8083000e 0x1d92041c297056d 0x154a07fc2f517d2))) (q (q (w 0x79411042af88ae 0xd7c20e8360898f 0x2b22295c2f5083b 0x2340bc472b8676) (w 0x89432847458a32 0x8341a04775845e 0xd0612e8220841b 0x28ca448c181100d)) (q (w 0x24c41af48f380ce 0xbd2490c181182e 0x3234490492f84f2 0x23fc4c849218632) (w 0x1bec198860d0b42 0x13f44c2866711ea 0x6a465a49318d5e 0x21c46ac49338d0a))))) (q (q (q (q (w 0x1a142988aa090e3 0x24d60c68b2e8a63 0x24fe189831b0ec9 0x24be1af892f06c5) (w 0x1a9c38b851b1569 0x8146e549858d92 0x15fc102c52b125e 0x13143a1812a8a57)) (q (w 0xc3c1ac8c808257 0x1d0e14a82b4898b 0x1d54248813d0255 0x34540ea8473017a) (w 0x93c031806705da 0xb34669812110e6 0xb141e182931aa2 0x27a415c40bd8202))) (q (q (w 0xb14172412b862e 0x11ce18b8872827b 0x241a248cde70fe5 0x16f4324490781ee) (w 0x26460ca8c24925f 0x21624dac1971849 0x352466849d1947e 0xa6e14d894a93d3)) (q (w 0x34ea4fcc18d0249 0x135c58f4a0f8322 0x1f4a26bcd110a72 0xa944b14a1f84f6) (w 0x150416d86eb0dce 0x20141e78880854b 0x258e34c8a30879f 0x29ca516c6291a3d)))) (q (q (q (w 0x1e7c4154a318d0a 0x1434615479f8352 0x375c3fa8220948b 0x17dc34286cd122e) (w 0x1a1462f47f58b9a 0x17dc5ef8255173a 0x16cc4264a718b96 0x145c1cf4a7b90a6)) (q (w 0xf9666b83e4873f 0xae10782830055 0x137e22184df0a75 0x1ba2540c2830441) (w 0x9d449f4a998d0e 0x23c2550c36106be 0x303a478ca510cce 0x2a8e1b1835f04f2))) (q (q (w 0x239a55ac2ad05d5 0x22c0154abf964e 0x1bec12b861e8057 0x176c2ee89088c3f) (w 0x2b2649f8aa29213 0x29cc269830f1039 0x1c6038815c903b 0x322256dc0f71a51)) (q (w 0x207636485f7103a 0x2b761fd83f70ae9 0x3744904b0788c6 0x2c7e6c181269243) (w 0x31fa593c0d1127d 0x19c5b84b418302 0x305c0688ac8968f 0x2b7c44f4b5d8302))))))) (q (q (q (q (q (q (w 0x2d7e0c487e495bf 0x292a5b2cbb110c5 0x40456c8a6f0df2 0xc5c1c38a889497) (w 0x28d42cf438784f2 0x15bc18f4a358b3a 0x3444ff857e8adf 0x1ae635c885681a3)) (q (w 0xcf6362833d0dfd 0x213a4ffc5bd11bd 0x2b524ffc9ff153a 0x170c38b8917068a) (w 0x29be289882f0ac6 0x242254ec2dd109d 0x213a484c8df0896 0x2dc643e8ad985c2))) (q (q (w 0x22fa209c4b10825 0x3654577844b14de 0x232c4ff884f03be 0x239c46a8b7111c6) (w 0x2d324ffc87d1162 0x2bbe4ff8a6f86fe 0x27fc5b885bb11c5 0x2dc654e886693ff)) (q (w 0x121a4ffc9ff15dd 0x19c1d8872d08de 0x74c3aa80e5024e 0x225c1048a9d10ce) (w 0x16241cd858b10fa 0x238c2ef85dd0b6a 0x6344ff887d15b2 0x5400787a68413)))) (q (q (q (w 0x31ec33c8cb509d6 0x1ac44178d2d150e 0x1d562898ad50d92 0x32d2543cb7110f9) (w 0x2a1c4908d630e2e 0x19e43478cf90696 0xe440e68cf10d0e 0x238c2da85890b16)) (q (w 0x177c2ee882f0962 0x2a1e45f887d0d62 0x2b54216834b0ea9 0x144c3588c770e2e) (w 0x21f445f8a8714fe 0xb5c38b8ad48697 0x82445f85130696 0x27fc47388b110fa))) (q (q (w 0xb5e56c88e28413 0x129a1a5c625151d 0x19e425247558226 0x29fe1d684ae93ff) (w 0x49c1c080430e7d 0x138c1aa84890242 0x19c425682b508de 0x225c2ef83c70522)) (q (w 0x1bf428287a10f1a 0xf341e885dd0bc2 0x2a7443380e5157e 0x14b443e82090de6) (w 0x1cc2da88d4878f 0xf1c16d807383be 0x44c37e8331109e 0x82435885dd0bc2))))) (q (q (q (q (w 0x21f416b887d1162 0xf3623484ae878f 0xf462ef85dd1925 0x1cc643868f0341) (w 0x1bf419886b50d62 0x44c27a85dd0bc2 0xf1c42786f3157e 0x1ce43e82091162)) (q (w 0xb5a0d0c96b0909 0xaba039c87d00e6 0x1740f542098a32 0x2e6a0f5c59f0b3a) (w 0x16bc58e42af8e2e 0x311c3fc42d786fe 0x9bc0098220878f 0x129c3568c35075a))) (q (q (w 0x1f6a2efc3df18f6 0x19542ef83c7878e 0x58c0b084670cae 0xf641ef813902be) (w 0x6540be8193006a 0x1bac12085510aaa 0x4e636584e50dce 0xd409c8c31078d)) (q (w 0x15540ca817d0326 0x12a41e3413989ca 0x19cc33c84d102be 0x64c0ca80350272) (w 0x13942aa817d0d96 0x58662983ac8273 0x10c03382931b1d 0x58e0908127056a)))) (q (q (q (w 0xf1e4ed8c0910c5 0xd2416d81d905d5 0x177e135835088cf 0x19560d381a90d21) (w 0x217a32bc05d05b5 0xd44104671806a 0x225e1bf8b1c8f1b 0x212a4b5c035108d)) (q (w 0x17ac4cc4a879556 0x1e2418786ed090e 0x169c0d284c69333 0xd45b344c78ac6) (w 0x2a763548c76951f 0x2b6621180150759 0x4e248dc6731235 0x19cc4ff41398a16))) (q (q (w 0x2af633e8abc93ff 0x13fc577c6150e01 0x18bc1d18ca096e3 0x49400f812096fb) (w 0x44c0f98c8696ff 0x144c43f4b93827e 0x10c589487f8d52 0x2e765ea8121024e)) (q (w 0x1bb437786c90e4d 0x15ec0188202974f 0x19c5564bb18382 0x33dc2f883f3178e) (w 0xfce27c844b0c92 0x1a842b185c10b39 0x1a1c3608ace8be3 0x171c4ec4acf8cfa)))))) (q (q (q (q (q (w 0x10c0118aa893b3 0x4840938489090a 0x114023858c9777 0xd825edca61024a) (w 0x11468c4b0d961a 0xb3c5bf81250532 0x2c365658b0d0596 0x3026341868f0949)) (q (w 0x30861b883730949 0xcc419c887f0f5d 0x30ee01a8874985b 0x17d63b387bb0be9) (w 0x15ea3ddc4fd11e1 0x6a42d148f18b82 0x14746d04c43834a 0x15ec4134c478a46))) (q (q (w 0x317e2e487a898a7 0x31de34f87131939 0x20324b1c5f712c5 0x348c1de82711782) (w 0x2f060d281a30896 0x6a40d2801301ad 0x2b161f88ac481af 0x2a72251c4a30a09)) (q (w 0x170c4134a9d8a26 0x320619c8cfe98ff 0x31325dfcbc9177d 0x180c2be4bc9830e) (w 0x324623a83e6991b 0x324e364871514e5 0x68c34c85f70af9 0x180c3f54c9f8352)))) (q (q (q (w 0x1fae2788b5b0dde 0x1dda5adc3ad0b49 0xe6c2c7477781b2 0x11bc2424ca183a2) (w 0x1f2a06cc0d9194b 0x19e44964ba19742 0x32f627a84a4995b 0x2632661c4230759)) (q (w 0x15824c6c1a90346 0x63410b8c771662 0xf543058b318c7e 0x173c2e486390c6e) (w 0x203431f82170422 0x19242f58b308c17 0x2cc62c085b90896 0x2d3c3b38b8b0a75))) (q (q (w 0x634417881b128a 0x348c32482790c1e 0x16cc225860f0672 0x2f9c3328a509717) (w 0x348c13a8b8b09fe 0x15f25c5c5b30c1e 0x6a40d185eb0d32 0x1b2457987be99a7)) (q (w 0x183437c883d006a 0x13d40098017001a 0x206c2844cd78662 0x280c63f4cd9905e) (w 0x103420a86391782 0x1b24354871119b2 0x13d410b863f107a 0xcc40c6896d0976))))) (q (q (q (q (w 0x16f432483f5101a 0xd43df89b30896 0x18e60098017001a 0x18e4417881b07b5) (w 0x348c324827907ea 0x6344b6844b19ae 0x3445285bd1366 0x49a1edc013002e)) (q (w 0x358431cc1211ae6 0x1a6c16182dd019e 0x1e1c6e5893f1022 0x4c00681a70ee2) (w 0xc3c417881b0346 0x334c50187ac9783 0x1054164864906ee 0x4c00680170836))) (q (q (w 0x136c5e04c7f8896 0xa3c13a880d18fe 0xd7c4b689b30976 0x2e525e0c18d0b7a) (w 0x5c2d383a31922 0x6a40d28013001a 0x31fe17087a8972b 0x3400b8b8b0f86)) (q (w 0x29d43e24b8b8026 0x11a4305810101ae 0x347c58286550f86 0x20f434f86c90e26) (w 0x3400b848b09fa 0x35e27a86930026 0x68c3058b3118a5 0xf541c6860d0352)))) (q (q (q (w 0x20f43898d1f1736 0x1efc27a86930c7e 0x1f145e0883901ae 0x2e2c009800d002e) (w 0x345e088390f8a 0x167a27ec013002e 0x4c006801718be 0x317a305c1a9034a)) (q (w 0x29d6009800d002e 0x1b2449384990ca9 0x182c53a8c430612 0x35c3df86a309fa) (w 0x4c00680170c7e 0x2f0441c8693042e 0x35e0c6844b0a72 0x1f0a27ec2e30f51))) (q (q (w 0x69c00b83391686 0xcc40d28013001a 0x20f42938bfe8c17 0x20ac35083310c16) (w 0x1ea253ac0d707b6 0x5c4158a750286 0x6a40d28013001a 0x20f20a1c0d707b6)) (q (w 0xf6c3dd8a7598ee 0x160431f80d70662 0x29d23ddc2170286 0x1eec3df86a30c16) (w 0xf6c0098017001a 0x160431f80d70662 0x1a06bc2170286 0x325c40841438b7a)))))))) (q (q (q (q (q (q (w 0x69c06780e50d6e 0x1a6c40843db8346 0x6a1edc0e507b6 0xa4c28a8759095a) (w 0x12c440682e10f86 0x209439080350f7e 0x3400987c901ae 0x3400b84fd002e)) (q (w 0x30b43e144fd8026 0x35c412835f05ba 0x5c00680350f7e 0x6c0c0880d0026) (w 0x1ade00680170026 0x30b407c857f1541 0x49c3e1804300ce 0x206c090880d05ba))) (q (q (w 0x3401a87bf105e 0x20940c08013002e 0x69c16180cf01ae 0x4c00d869b0346) (w 0x1ada3ddc00d002e 0x325235bc7bb061e 0x1eee0d281a70226 0x195253ac2dd0f51)) (q (w 0x2222550c4750d96 0x1f142068903097e 0x67430185c307ce 0x121c2428c07104e) (w 0x68c377865508d2 0x3406b882f0352 0x2ba25fc0170026 0x8040ff807d08ba)))) (q (q (q (w 0x20ac3068531172a 0x69436089030dfa 0x65c41e863f042e 0x2a8425f80d7104a) (w 0x37cc41e84ef0276 0x228225fc0d7104a 0x192433384c30822 0x17ac3078903128a)) (q (w 0x19f435686ef0f8a 0x30b442887cb097e 0x20bc40d87c305d2 0x20f41ed84ef0276) (w 0x13f406b88251be6 0x29d4009800d002e 0x69c34d832b0586 0x5c00686b70346))) (q (q (w 0x16f445244bf8026 0x4c00b800d09fa 0x12fe3c684bf0a63 0x1f0a35bcc5d135d) (w 0x3400b88730f76 0x9ec3e547bb8026 0xcc40be819706c2 0xc643f6887f182a)) (q (w 0x39407a87bb061e 0x1efc28984bf0f92 0x4c00b800d006a 0x243a3ddc0d7104a) (w 0x36743c4488981fa 0x29d61bb838d0806 0x1e24601830f1741 0x3429884bf0f92))))) (q (q (q (q (w 0x2282550c013002e 0x199c2618b05962a 0x1f1448189450cca 0xb6c175887101ca) (w 0x1ac449081130c16 0x20bc40d81a5034e 0x1eec31f883d0a62 0x35c27e84bf0f92)) (q (w 0x5c00680350f7e 0x32341f344fd8026 0x64c07a874514ea 0x1fb43e584ef1316) (w 0x31ac5a0885101ee 0x13f43e183510672 0x85c0d481a30d32 0x1efc06b8825043a))) (q (q (w 0x1f243dd883d006a 0x4c00b800d097e 0x3d41bf8aa089fb 0x262c0c9874507ce) (w 0x3dc3f687cb09de 0xce46358b4110a2 0x87410b87c306a2 0xd43df80d7104a)) (q (w 0x12fc3e487bb107a 0x85e0098017001a 0x314447a82c90f31 0xdfc603848908da) (w 0x1ac4490860b01ca 0x69427e87ad042e 0x14c406b882f1036 0x1eec41e80350f7e)))) (q (q (q (w 0x5c00684bf0f92 0x1ac43e140d78026 0x3400b8c2d0c16 0x44c46642178026) (w 0x1a8c25884a486a3 0x7342d387c4897f 0x33fc167860d0c1e 0x12bc07b81130f86)) (q (w 0x35c1b9837106ea 0x2c5408c88a089fb 0x33fc33286670986 0x1f143078903128a) (w 0x13f435886ad0f86 0x145425f88a50b7a 0xdc41b287a70302 0x12fe06b852d06e6))) (q (q (w 0x51c66f895901e9 0x1c5c3648d970302 0x12fc3d78513055e 0xf5c1ee83e30c7e) (w 0x349a25fc17d01ae 0xf8c25f84fd831a 0x12fe06b83d707ba 0x1aa43e183390f5d)) (q (w 0x1a944cb45318d62 0x13f23ddc95f0dda 0x1f0c08984af0a2a 0xdc41f187af0672) (w 0x35c1b983d707ba 0x12ba27ec4bf0a62 0x21fc69345318a4e 0x12fc19884fd031a)))))) (q (q (q (q (w 0x35c1eb83dd07c6 0x13f6198887e897f 0x13f41af830f1829 0x49403487cb032e) (w 0x48406780df028e 0xf8c2898cf101ee 0xdcc1eb83dd06e2 0x32f20a3c4bf01ae)) (q (w 0x13f635a896d096e 0x1a4c3898a1b0dd5 0xdcc1b884fd0fee 0x349c36486a9097e) (w 0xf8c1eb83dd028e 0x12fc1af830f01ae 0xdc44c484ae89fb 0x12fc3f6c0d706e6))) (q (q (w 0xf740a38d270d52 0x44c06b83e307ae 0x192c2d887c49037 0x88c13c823314aa) (w 0x3542bf87651546 0x307409281cd008a 0x1e9c1ba82cd16fe 0x183406b837106ca)) (q (w 0x1c4445282910542 0x1b2434d8bff0d22 0xccc29384af01ee 0xdcc1b88375066e) (w 0x51c69386a9097e 0x35c1f183d707ba 0x1f0a0a3c4fd0662 0x23f20a3c1471036)))) (q (q (q (w 0x3dc0a387c9097e 0x1aa41b983710a62 0xb8c3e4414781ae 0x13d425780f711fa) (w 0x12fc06b837306e2 0x167227ec7a90d46 0x251430687c50b92 0x35c1b883750e02)) (q (w 0x1f0c19c87a909fa 0x51c3d786a318fe 0x1c045148d2689fb 0xfca298c4f50a2a) (w 0x1054282874106f6 0x130c3b285890f36 0x240c5a786690cca 0x1f142d8860f128a))) (q (q (w 0x3dc29884af0d5a 0x2b2c13c8275161a 0xd943d3833906c2 0xf5c1ee837107c6) (w 0x12fc24580d706e6 0x13f445281470f5e 0x14543f68d26828f 0xdc41f18113095e)) (w 0x35c1b983d707ba 0x51c3e186b1097e 0x28f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8121024599),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(21,72845455396146612939227281),(26,87),(30,13691822245),(31,1121523314164293729),(40,126454307012629),(42,8449424029661579591814),(56,8117414157133615890445),(57,7181353014),(60,62871706577752443080212613),(65,29139474219027),(66,6510329885),(71,436899746557763616),(73,1376343),(74,572019278774272017),(75,1040433780048076967),(76,62126098341920),(79,76774980719648480066453646),(94,459414994439020564),(100,100067639189659),(101,14363025563),(104,14942159954874275610630),(107,1335409),(108,6174449683),(109,140752723869884),(115,76775645023141753464930473),(121,53331817504836),(125,92915846938711),(127,122106193763037307189280812),(129,125905424113776),(130,125355600846953),(135,633898146418133148839246577821),(148,77380661420849020725223623),(149,29140078297108),(154,9224371956933029240979),(156,1153045214363582679),(158,12080971831),(159,105015642783906),(160,34088081924117),(161,8121098327),(162,1026943868463816800),(163,968354193227153521),(165,1751936540138848260),(171,553977392339886100),(176,609136020754362200886062203079),(177,3173137251242355195924),(178,8228238752157111845004),(199,62128917037073),(204,32040223843353881234153476),(205,30225691438314617105956870),(206,9003056068993060470933),(207,1004372544080191591),(208,50581561843732),(214,171521090464356159440531071550533581504578),(217,1315079681447600132),(218,1315106069726666756),(219,508966138500735024),(227,604186074354943536044875022504),(228,11275468809),(229,68917073568110934525976724),(233,1324087980348203014),(234,1324114368627269638),(235,88859885128368867582066694),(243,75264192600716641195188359),(245,609138438975003871658447847592),(246,1126032413094748317),(247,574473698510493251341944684678),(250,121503618965536),(258,14905541230839514701856),(260,8302025743848468381841),(261,810717208602132532),(262,38085074311363111413989420),(266,1472713363241877508),(267,1013428124598132799),(269,53331683287072),(271,32040297616812779986280454),(272,102266259734690),(278,631419546256301607894142754978),(284,73752924623199418436657316),(286,98967322140813),(287,70126147164359929160335492),(296,30239925592079),(298,1153054011127726268),(303,4564057206446336809721012212007047),(308,7047444454062500708488),(327,6510067760),(333,77380661380294081472905373),(334,1315106070867517444),(337,9076883578782177681577),(338,42540285942061043345777501416795111574),(341,837769598330101906),(343,77077876473539614725562574),(349,3557179428),(350,9076798001593970114583),(355,279805884492008677734298812444),(356,57180980633668),(360,69825297104947),(363,7248601189),(377,11275567125),(378,1819524075560099884),(379,441397847687389234),(380,9445777926762090168493),(388,1144046262788087982),(389,9076897086833086128283),(390,5071206585475893846501901630660791),(394,66497340320450462621081748),(398,1324114369768120326),(399,32038784983802034472189980),(400,851279847053607069),(402,77380144817417920649117853),(403,6174572597),(414,69825297080375),(416,860289795288826018),(417,9445858986604560236706),(418,1148522920622260386),(421,74357830281905344760897734),(424,549710363957796167558135783569),(429,77380661402831873436385442),(434,80273342496835),(438,213861857525859),(439,887298196832829572),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(449,8523726907),(451,38387859393793700307288109),(454,13691822212),(455,15302434948),(457,77380144799411771899764896),(460,594280436612474541299710418996),(462,596755109167299845010939519138),(463,140203236532431),(464,12027736550504854511622),(469,14966907031),(470,126457663250566),(473,62126568210477),(475,57729863548937),(481,1491011),(483,8412526004925089873940),(484,1130525566757953671),(485,1567305453124837404),(486,9076798001593164415059),(487,8855256896282189799444),(488,66527634972742),(489,15053020595190753755202),(491,923326993851793540),(493,1335317),(494,932334193106534532),(496,27808466988384412825075716),(497,986377388634980484),(498,9445818454207913902242),(499,119860593524899),(503,38387564232378275183771710),(521,9408961008055076266199),(524,4169459613797343174701),(526,14905478176593488027680),(527,163857),(528,10810269458237556883522),(543,123314603042287727034376258),(547,572019281995743291),(552,9224470977293241294865),(562,508967238012370989),(563,74962477438448973733290134),(568,10773348928149528936452),(569,30240126902292),(573,119861130453138),(582,8855473082259047522356),(583,1080963974248079414),(584,5192901046119896913029287645724700),(585,628946084029577244384978870422),(586,125355265302633),(593,262472306053458114634320543810),(595,999917878962077846),(598,3557179421),(608,6376087572),(610,619043772234762986199288619041),(611,609138438938101360918879723692),(615,140204444328124),(619,980486898419940586668159139869),(623,53331481591837),(630,76774980719650129333895310),(635,1842034377115516977),(637,468427692258238472),(640,9408884439714383716527),(641,1148550411634253986),(643,6752319077325906935860),(644,311992929939422362203222278210),(660,1148555360443424943),(661,2576145826151610068497204550615044),(670,752161617890566214),(671,6509994006),(672,1130507972356915350),(678,554003234286264358),(688,140204444582076),(690,15436906723),(692,454917993693224980),(693,4685981958661636603942),(695,2150192940044241205894887984447516),(700,1062977070777794724),(703,1823994134176776196),(705,33551491892913852274630695),(715,131406002446470),(716,53331817111572),(717,136349911810069),(720,1071984270166769830),(722,1148538315932745878),(748,468430992672546863),(751,1144045709810942134),(753,6174179333),(754,4169432579004164341805),(755,57181383319588),(756,6509994013),(760,1121527164602982598),(761,1639371844329504812),(762,32947139744644019507281964),(771,73752924623204367514050724),(773,1108003716772913215),(776,279808000370424893023302664236),(777,1153045214363582624),(783,906210496653181138927253831743),(784,53332152868917),(795,1144046262788341934),(796,1787965339641053204),(797,1144046262788145326),(798,1144045712428351662),(801,3837377681476049936437),(810,1126035163149123747),(811,74356280566225577106915463),(824,14362771508),(832,140204444582108),(850,1040432131183337622),(857,139648446742549),(859,77379554481079015601078406),(860,139650191917119),(867,123155772080149),(877,67102135271651103980306574),(886,140753327849660),(888,4026966066),(890,1000293939306824141793743487026),(902,126459139006569),(903,1144045712428294318),(916,53332622442525),(917,69827176570927),(918,1769950938648330244),(919,1787965337157812228),(920,12684025909),(921,1751958533056086060),(922,1769972931565568044),(923,3318039),(924,1842008532686258180),(925,7748447747163028619411),(926,9224471036123892121773),(927,25994340335139282386731012),(928,262470492037476332793191841836),(929,32989308690452),(930,8301967182756507205777),(932,1144039658134380631),(934,3252517),(936,3350821),(937,3186983),(938,999917878962077879),(939,3252519),(940,1153045214564909213),(941,224854557237254),(942,8892344052960971694228),(943,14352044320389790793794),(944,1783483730447679532),(945,14499618272979467206722),(946,1819512527466643500),(947,1842030525603495980),(951,14794766178158820032578),(952,14942340130748496445506),(953,8191322747111268819079),(954,508963937866588197),(955,1787965339506745350),(957,3252551),(958,3285319),(959,3318087),(961,8892344075504718569632),(962,119860593524904),(963,14610298737421724516418),(964,4563894325),(965,4161241117),(966,1753251),(967,152464114761132892237933292391890264653832),(968,3318097),(969,981897982156128310),(970,3318109),(972,262472305979671133941301526556),(973,3318111),(974,549700692219197857197966205078),(975,1148554810351706214),(977,1144000075715584093),(979,80273342496875),(980,92368775725188),(982,1026900988382969956),(983,1143994578694602878),(984,1080944183911415920),(987,2990429),(989,633896635260858618457680486550),(991,963850593599782998),(992,3911115110478472429574),(993,819735405523927094),(994,1035908187637710950),(995,1008886589873487968),(996,810728206269186100),(997,657604719426961424),(998,85771570913308),(999,277318517883936931955645480969),(1000,83021651173429),(1004,2150098844208105591415719610859524),(1009,90713400713236),(1013,631424986902204303780676346004),(1018,77380513806354687546695842),(1019,1117012568181407864),(1025,508963938873499696),(1029,62128917159968),(1031,441403896880578610),(1033,7674633757517434462344),(1035,4169459613796068098093),(1036,8560329705973257527462),(1038,77380661380308927966355488),(1039,9445746396616225054880),(1041,572019282331631663),(1044,1842030525804879918),(1046,8781695141208258961583),(1048,55528894382125),(1049,75566313325592617407496349),(1051,6510051376),(1053,1085495068646285488),(1058,1035926878462746676),(1064,7583809553),(1070,1076465326986903709),(1076,17114603703),(1081,32989040254996),(1087,140202833797310),(1092,34088551882759),(1094,9445818459158333653161),(1096,136349911810081),(1098,1148554810553499836),(1099,59380608065637),(1100,6376087620),(1101,8855473082259450224692),(1102,139653278580805),(1104,262472305868954640701353852948),(1106,1116972980930379896),(1108,1144039658134380649),(1113,2576121063724932449364843182899244),(1120,1080962874736451636),(1126,549700692145365843807141281937),(1131,55528894341140),(1136,2150170650171398972044576559562772),(1138,3837377684226439749664),(1140,73753182850590451203686494),(1144,75264635322576059558822052),(1145,3557031941),(1146,69825297276990),(1147,1026920778719633462),(1148,4026982453),(1149,9408812373322977894598),(1150,3557031958),(1151,1071984270166614182),(1152,9445881521099599618236),(1153,572024230469492798),(1154,1153061708313116883),(1155,10133700625),(1156,131948576833633),(1157,8301953676907440742550),(1158,4169459613798215843917),(1159,34088551882774),(1160,8707854093673433071668),(1161,125355600568340),(1162,9408839395470833500310),(1163,1044961022799356073),(1164,1067452075250319412),(1165,140754066178268),(1166,495453140528439366),(1167,1148554809681158351),(1168,1107986124787589149),(1169,136349106503689),(1170,1121528813937426647),(1171,140204444549336),(1172,69827176546359),(1173,1085495068914892996),(1174,1121520016703504534),(1175,544997684701659216),(1176,70126220757660545743331415),(1177,9445831968857704095918),(1178,12684369982),(1179,74357830281905344559308966),(1180,69827176415287),(1181,1040449722765156487),(1182,1148552060499361980),(1183,1819512527667970077),(1184,30240126828564),(1185,1153058958325751965),(1186,572019281996005438),(1187,140752254034108),(1188,1153054010523623612),(1189,1153054009516851357),(1190,8781695141206178586793),(1191,9076770979995400429718),(1192,69825498669118),(1193,999920078253867162),(1194,92368640671764),(1195,4563820564),(1196,1153058958661296285),(1197,8191340745016902598798),(1198,15302434981),(1199,140753327849651),(1200,53198639728292136364343429),(1201,132506655170724),(1202,69822679744544),(1203,69822679760934),(1204,74357940935341591244529842),(1205,1753256),(1206,62128917299232),(1207,279807395833728110513388732462),(1208,91817744195637),(1209,8191210148874247422097),(1210,69825297047590),(1211,508966138500743185),(1212,34088551882790),(1213,1153061708850118878),(1214,619027450555899340452879679642),(1215,1319612968828518444),(1216,103915996954786),(1217,32989040255012),(1218,9408938482909644030114),(1219,6778749010),(1221,14698602653),(1222,1099005867796832419),(1223,69822679785510),(1224,1085491220154384529),(1225,92369446641761),(1226,468430989786751023),(1227,103915527094429),(1228,77379369491158590531477524),(1229,486445941139406916),(1230,75566866777478066511241399),(1231,9003056068993060020293),(1232,9076897086833690296498),(1233,53331817308189),(1234,1044961022799356068),(1235,77380440041904638860722390),(1236,1153061708850118846),(1237,9445881521099734106327),(1238,6510329948),(1239,117661570228358),(1240,62128917282848),(1241,7584096348),(1242,8892344075504718160017),(1243,9445818464106941382829),(1244,8302025743849005645984),(1245,9445818464106941358256),(1246,6510067772),(1247,73753035317191154129739940),(1248,1148555905367113890),(1249,1121530463808970968),(1250,7584096350),(1251,69826572460119),(1252,30240126844950),(1253,6778748948),(1254,122106193763039507017875505),(1255,12080873493),(1256,136901277696052),(1257,6778748981),(1258,9187541525778134745284),(1259,50581091942420),(1260,75869172064396761145614498),(1261,125356405727284),(1262,8892402627796626964589),(1263,8892402627794478932049),(1264,10133700628),(1265,125356539945014),(1266,9224227824150620029085),(1267,819740900598718518),(1268,77380661335271281821761693),(1269,1044961022799618212),(1270,9999974468),(1271,734156016010969188),(1272,3691421732),(1273,1080956276055965728),(1274,131952670416988),(1275,6510313489),(1276,6509740040),(1277,66528037576771),(1278,1080989262411431956),(1279,1103503968993730758),(1280,554002134774620228),(1281,62129185620038),(1282,6510313552),(1283,141303955308656),(1284,53330877587476),(1285,140203907670206),(1286,139654687866932),(1287,8117351107838344331409),(1288,508966138299416624),(1289,1013431426019131444),(1290,4169459613797343289405),(1291,6510329936),(1292,7584096285),(1293,14831984737),(1294,131956227768417),(1295,92368641335345),(1296,436900845532217353),(1297,136904231526496),(1298,1153058409308528856),(1299,131952670416990),(1301,544996034964398118),(1302,1148554810352189647),(1303,572008833816616993),(1304,1153054011127783612),(1305,29139205685253),(1306,74357719601440902302318798),(1307,7583793169),(1308,62870636653085369849487502),(1309,72845455256526777146785932),(1310,1144031964371361887),(1311,136901480054836),(1312,594278926303732231058777817224),(1313,9187564047075007660208),(1314,77380661420846272550281435),(1315,999887088206897294),(1316,1040454673789214919),(1317,4685941425714160517175),(1318,100066027552789),(1319,8892267488468502978696),(1320,572024230469492830),(1321,1121523316177813670),(1323,972895730301067411),(1324,9445881521099733999806),(1325,77380144817425069285744660),(1326,66497856833789775383339156),(1327,314470321470415540720478142508),(1328,544992186538844167),(1329,4686026999605779816518),(1330,50583038468167),(1331,1476558855),(1332,9445746394417134698656),(1333,77380144799408473029337248),(1334,77379554476576516559077533),(1335,7181500517),(1336,77380440032895790137180328),(1337,1153058959735431356),(1339,6509723656),(1340,73753035317191151377784965),(1341,131956831748201),(1342,1067447680156934276),(1343,609136020754357694537386868870),(1344,8892168410377017901201),(1345,7674638261117061832839),(1346,495453140528439334),(1347,125355600609309),(1348,4686017992406793510960),(1349,544997684566949905),(1350,1080961229026295973),(1351,119861130412236),(1352,633902378211998707192077582498),(1353,9261364533069014925476),(1354,1026919679208005684),(1355,77380661402821424854696098),(1356,1153055660864856252),(1357,9408924972110828724393),(1358,140203706294487),(1359,131400163344446),(1361,14905478176593353826336),(1362,6493974569610130817105),(1363,9150598490336890331256),(1364,3911083585281550499844),(1365,6778748957),(1366,508963939007627272),(1367,6510116893),(1368,6509797384),(1369,37387422310420),(1370,16644374581),(1371,1787965339640979460),(1372,7564011834922329391244),(1373,4685972948162437439538),(1374,1130522268155822230),(1375,17046528094),(1376,62129588469808),(1377,118209647976595),(1378,57180846399558),(1379,32946918338680239438708780),(1380,122105677222650005162295325),(1381,4161200147),(1382,6510305348),(1383,9261238420729274294334),(1384,69825498669088),(1385,140754602877118),(1386,1153061707239317694),(1387,77078171589914098054824056),(1388,1035947775090065607),(1389,91819354808370),(1390,9003056068993060839629),(1391,1080933736537448515),(1392,62870636594536924620849285),(1393,69822679752751),(1394,9076798002144061571095),(1395,1144034165945630846),(1396,2292174757518618429041630098505756),(1397,1040457421158785193),(1398,9187550532977523703905),(1399,572019281391902782),(1400,441397847553171511),(1401,9408965508355497582782),(1402,1117010915222388856),(1403,69827176046639),(1404,41543324370502047781942136711228326033),(1405,74962403673991226116571284),(1406,33853944744784538091667500),(1407,33853944758301934177763377),(1408,4132561606655657517102),(1409,1148553161084879070),(1410,144297005627753966856365528737456354197524),(1411,604187283280763150677002821838),(1412,1148550411030552766),(1413,131404324577447),(1414,32038969469258819210313750),(1415,468430992672219143),(1416,3837386693622704234528),(1417,32040260876464610472935428),(1418,468430992672809039),(1419,140204444410031),(1420,140754602877111),(1421,77380661380308928101482672),(1422,486445941273698372),(1423,270245116848013317),(1424,468429892825489444),(1425,262470492037476332790708486148),(1426,9445723861023552995476),(1427,32038969464750270773895174),(1428,8523595835),(1429,3837377684776262672452),(1430,9224493560170953719986),(1431,12684083232),(1433,77380476926372388992729245),(1434,572024229395554336),(1435,1004420926618452022),(1436,108312969494662),(1437,57181114761233),(1438,74357498236005667501957255),(1439,1026940575633997924),(1440,4161183773),(1441,9076766462650871070886),(1442,972895727079120967),(1443,57181383213061),(1444,57181383303245),(1445,572024229395554366),(1446,58830852235332),(1447,69826370846779),(1448,1148553161084772559),(1449,9445881517800863269037),(1450,1148550410560512162),(1451,8892262985418631422092),(1452,1085494518219399313),(1453,77077507489113046001041542),(1454,279806487847933670800211755014),(1455,131951059927073),(1456,72844717400281775747604625),(1457,8892375605650314944687),(1458,125351036895284),(1459,981902380337037398),(1460,8191210148874046062737),(1461,6174761028),(1462,1117014217448464504),(1463,73753182850582757642616989),(1464,572019281593229374),(1465,42540285942067391756073175186058739874),(1466,1085491220020060320),(1467,77380144857966262831538351),(1468,53332488609824),(1469,1148550411500036253),(1470,9408884439714182652111),(1472,5172633493308612027649046307143830),(1473,122408425186410819356295234),(1474,119688342092277903713206338),(1475,9408659232236297961500),(1476,1121528812125200541),(1478,9408960977260159737924),(1479,53332622442513),(1480,70126220933327874010955926),(1481,64986515114355347831464098),(1483,69825297047574),(1484,1080995317645164735),(1485,77380661375804228358561998),(1486,3911164657771558993940),(1487,69823657410009289765077124),(1489,7674638264415596716172),(1490,8892267488468502978700),(1491,74962403908208647068156092),(1492,6493974569610130817159),(1493,9408961008055680303320),(1494,15053002578593220976646),(1495,468427692862636064),(1496,604184865318429918686031954053),(1497,77379997225459182223335584),(1498,77380144848943670346776751),(1499,16644489269),(1500,98531291680774055686422596),(1501,3911124117678197047316),(1502,3837386691975785865248),(1503,468430992672677956),(1505,56628540227631),(1506,463901001544548359),(1507,17614360195764928077450771906454241284),(1508,572010483016982557),(1509,109408386940996),(1510,44534851698708),(1511,7674638256168252850309),(1512,1148538315999994054),(1513,88255422209552704338296836),(1514,6778748933),(1515,633902378359595183829352505478),(1516,6510329873),(1517,36573843430036157654892551),(1518,9224471047670844891356),(1519,1153058959735431388),(1520,57181383213064),(1521,1067410293070250052),(1522,131404995559591),(1523,62129319985231),(1524,572019281391763503),(1525,126455112474729),(1526,131952670613609),(1527,15053020599040051101762),(1528,77380661335249289106178205),(1529,1121526065091354820),(1530,815243902068105350),(1531,1121527164602982497),(1532,572019281391935567),(1533,33853944744784538091667493),(1534,1008927827197288604),(1535,140204444467390),(1536,57181383442468),(1537,62129386848273),(1538,1035925232349929606),(1539,6778667028),(1540,999917878962077875),(1541,508966138433806372),(1542,633898146602650137418580377757),(1543,1819512527802261548),(1544,69825498636310),(1545,548917),(1547,1946337300),(1548,53330475188253),(1549,53332488618013),(1550,6509740052),(1551,549493036112338997),(1552,609133602681357510002217107588),(1553,9445881516150320775343),(1554,8892344075504718184593),(1555,609136020754362200886062203014),(1556,7305658333200229924999),(1557,9445881521099398504670),(1558,68010010110873807918456887),(1559,3691421725),(1560,123709756727450),(1561,8523368657784919343254),(1562,126457663250599),(1563,1153061708514320574),(1564,3579082697410034696204),(1565,14362787894),(1566,1315079681447600149),(1567,9445858999802726555741),(1568,140203907539119),(1569,1108013067185733795),(1570,2147647505),(1571,9408843898519966613556),(1572,9076770979996205965462),(1573,9445854496202495418584),(1574,69823015346208),(1575,9445854496203099398360),(1576,62129185644621),(1578,999917878962151559),(1579,9187577559523157352663),(1580,1085495068914892964),(1581,73753035317191154062360708),(1584,633902378359595187678180262094),(1585,633902378359608698477062373582),(1586,74357129229057803783684231),(1587,74962477623119650682978439),(1588,69822679760918),(1589,69822679785494),(1590,69824827285557),(1591,62129789796369),(1592,9076798003793396162695),(1593,72845344589573134576918664),(1594,454892702778163205),(1595,9408961005855918506158),(1596,1108005919353659542),(1597,9076798003793396162710),(1598,1085493419445657764),(1600,69826370789398),(1601,12684083248),(1602,1085493419378966716),(1603,7932955736241568268438),(1604,140203907653852),(1605,1148555359906676919),(1606,9003042556543501893796),(1607,1126034063100444765),(1609,140203907653820),(1610,1148518522240155798),(1612,1148533915738488982),(1613,1144046262788145329),(1614,77380661402831324217589934),(1615,132506520682659),(1616,495453140528062471),(1617,71939646596776409689276550),(1618,6174179347),(1619,9408924972108949561510),(1620,2576128490155799620174094440783916),(1621,140752186679453),(1622,1121531012490911894),(1623,1040457421293019305),(1624,1842008535035191302),(1625,131956831363177),(1626,77380476926372390133678242),(1627,8560068465856640852101),(1628,10000048210),(1629,131957436235919),(1631,6912925718),(1632,140751247286460),(1633,126457864577158),(1634,1035941177348726927),(1635,14832672933),(1636,1126032413363544284),(1637,1044961022799421613),(1638,1153058958929928349),(1639,33539064520742),(1640,9445764411011915595933),(1642,9408938480159858024626),(1645,508963939276308557),(1648,14832672900),(1649,131956697145449),(1650,9408884439712303276198),(1651,1080943082923106385),(1652,1148555359436914863),(1653,110016382124033657992216644),(1654,860291444757594268),(1655,9224471044921327321245),(1657,77380144799411770892746909),(1658,508963937866604583),(1659,2292184663457042605729569818902594),(1660,9408695262138332397718),(1661,180241),(1662,8302034716959037333646),(1663,572017629976780822),(1664,45085144285189),(1665,1639370194458222636),(1666,1026942217787015196),(1667,544991085618315332),(1668,4027015221),(1669,1013429776952729733),(1670,1837537925454864445),(1671,69826370822199),(1672,53332622811168),(1673,1080990362929848399),(1674,30830043577577798159613956),(1678,32038674285319895036256262),(1679,140204444598494),(1680,1153061708849864894),(1681,508967238012510256),(1682,53331682918429),(1683,1008926177124515936),(1685,2576145827664243249198766473297964),(1687,77380255529416908495880348),(1689,8744747577974843482260),(1691,549710667369995814319500083332),(1692,4686022496006420889679),(1694,9408654724793481052317),(1695,9003056068993060470916),(1696,103915929854108),(1699,8560329705974398263431),(1701,633902378212012221841599275170),(1702,73753182904656193363828789),(1703,126457663250575),(1705,72846230253998042341875732),(1706,73753182904656193365049541),(1707,6778667061),(1708,1071983720276615337),(1709,103914922221588),(1710,1148550411634647206),(1711,9076870068535266394247),(1715,75566313325592617340387485),(1716,3556950024),(1717,1153055659791179964),(1719,1013431426018943123),(1720,810733701343887412),(1722,144296838723706290810587421937615167987716),(1723,262463237744594295481530769412),(1725,69825498636343),(1726,2150170653798360943369593620054020),(1727,109408991092816),(1730,9187491977934352736390),(1731,30238717411347),(1732,6778486837),(1733,6715425560588702113844),(1734,1819482839713095684),(1739,1148544913673797807),(1740,9003096605238333579460),(1741,54407786769205916978675764),(1743,7231934386406568001588),(1744,981897982156111924),(1745,123707139039253),(1747,77380403053827703919214752),(1748,6778429469),(1749,596757225156310956348273868950),(1751,1035947774888738918),(1753,631421661618267547455279857692),(1754,1117024664285020265),(1755,8855464099249048592480),(1756,9003096601389706879145),(1757,1085493417432424617),(1758,631419546256495266526410383522),(1759,8560329707621518287023),(1760,628947897750361596845895303334),(1761,140200551743650),(1762,100067638165525),(1763,136355884499044),(1764,1315106070464995332),(1765,1819512527668027438),(1766,123157382692885),(1767,1085495068914647204),(1769,468430992873914404),(1770,131953475846165),(1771,1085469776657326242),(1774,77380144817411868233998356),(1775,9445818460806795862192),(1776,6494042131851214160008),(1779,77380255551932705595998365),(1782,77380144848956864553672879),(1783,123155772080161),(1785,1148552060499099805),(1786,621520257551542803341033963682),(1787,136905372770492),(1789,77379369946068889254510749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdee06a80e30afd 0x168c2ce82670c75 0xfce25b84a684cf 0x34cc2be823b14b9) (w 0xf740a38a8e897f 0x13f606b83e307ae 0x175a11ac2350471 0x8e62d3859d03be)) (q (w 0x14c625680e912ad 0x17662af85d91621 0x1fb622b845d15cd 0x2b222f3c5e70905) (w 0xd2a40dc0f901a2 0x10a4052434b8746 0x10c42534429815e 0x124092482f885a))) (q (q (w 0x26cc476487180c6 0x28a621184ae9313 0x2956119822906c5 0x297603180fd0249) (w 0x54a53ac5631031 0x2ba2062c0bf018a 0xddc6ee4aa1887a 0x1542588c487090a)) (q (w 0x23c2598c4550e4a 0xae2478c6950ac6 0x371a5bfc227044a 0x1c7458d4b8b8d26) (w 0x10941fc8da09637 0x173c41f4b958992 0x117422b8da09743 0x305617088589783)))) (q (q (q (w 0xe34030800903dd 0x15e42b183ff1562 0x8dc41f85cf122e 0x1ad4488813b19da) (w 0x32720f7c5610de6 0xffc5f985790b96 0x2ffc690851d1b42 0x1c4c34f8d4103de)) (q (w 0x1bcc35a89110ce2 0x347a0f7c13b0ac2 0x13a46d085230c6a 0x7bc3f88ccd132e) (w 0x204435a89110ac2 0x19c438986c90de6 0x347c1358a9683df 0x180c3028c4717fe))) (q (q (w 0x19c4389869f1022 0x2ac61358220952f 0x314e5ff8d1f05f6 0x172c17281fb0cc5) (w 0x33b44e88c9d058a 0x13c45ca87130d3e 0x314c62383ff17e6 0x20442b081ef0476)) (q (w 0x1bcc35a89110ce2 0x311c2788d41152e 0x15840f7823b18a6 0x204435a8a971222) (w 0x104a0f7c6710de6 0x1a4c0f788611742 0x59c2ac41ef8ce2 0x17441578427105e))))) (q (q (q (q (w 0x104c51f82e50b92 0x1a4c2588513153a 0x2e32209c6710e26 0x2c5c3384911932e) (w 0x244455787f093a3 0x218c408886b0b72 0x104c43081ef13b6 0x311c5168da08827)) (q (w 0x1fc2488c4f109d2 0x134c20989111556 0x1a4c40889d1196a 0x7bc43187130d92) (w 0x1c4c3388ad30ce2 0xe444a782da83df 0x104e2c58589039a 0x21bc41f82e11b15))) (q (q (w 0xce460a491183de 0x348a4a7c1ef10de 0x136c5c185b3139a 0x219c42d860f0e02) (w 0x26c40f7886f129e 0x26ec22c8da0929f 0x117c5d249cd8cc2 0x18b46d089d180fa)) (q (w 0x23404f4a2d8322 0x2734516863d0a4a 0xefa51fc28b0322 0x2a5e43189db0b5e) (w 0x2c5e40889971bee 0x13c46d08325152d 0x22344ed4a979022 0xfdc6d04b8d86ee)))) (q (q (q (w 0x2464192888d0cc6 0x2e3459d85af10c6 0x113458b8281152e 0x262c51f87d500d2) (w 0x17440f785811022 0x253c435871f05c2 0xc96488885f031a 0xc92446ca2d1399)) (q (w 0x18f2483c18d120e 0x1d44e6888d16ae 0x241c3ea828b0322 0xc9408581110f92) (w 0x1c7c2e885811316 0x217c0c6894f10d6 0x2aba192c1ef1222 0x14b41ea84f3171a))) (q (q (w 0x117c6ef488d8fe2 0x241c4468da0920f 0x2aac48c488d8516 0x196c6a0863c9233) (w 0x241c44683df1a5e 0x18f62c0852d0516 0x18f4446c41f0fa9 0x1fc44e784dd1232)) (q (w 0x21ac38f85d1064a 0x7bc349818d129e 0x21ac50c87f0864b 0x9e413a831e8c7b) (w 0x2466147835f199e 0x345403380e3024d 0xa3c565887104ea 0x634433885b1232)))))) (q (q (q (q (q (w 0xce431e813b10d6 0x21bc19282e110b2 0x42c610463d83de 0x368248ccb9f0222) (w 0x253e1458b59120e 0x38c07e8d15199d 0x49413b8273063e 0xa3c1af8acb083e)) (q (w 0x262c4a787d500d2 0x2194433885b0276 0x2aac1bb8d9e84e7 0x9cc3f884dd155e) (w 0x1c7c17088590672 0x17240c6863d0c7e 0x7bc437832510ca 0xb920f7c91110be))) (q (q (w 0x33ac60342738226 0x7be0f7883e84ef 0xc9622a845b1b41 0x45608a810d0f91) (w 0x29a231ec22706bd 0x33ec3ea8bc1032a 0x273c603491181ee 0x1454496875908d2)) (q (w 0x4e448884b10e42 0x7bc43087210962 0x2e8435f49118ce2 0x19c435184b10d26) (w 0x2184390891110c6 0x14542aa41ef83de 0x19841208ab09223 0xeea496c2fb0cc6)))) (q (q (q (w 0x894605494f8736 0x1ada4e6c5ef1512 0x158c2f8859f00ba 0x54a35bc6a10b82) (w 0x1ab41a54a198262 0x28b62fc8d988697 0x28fe5e88c710759 0x2a5e08986b1095d)) (q (w 0x2aae03380630e5d 0x14ec296818d10c1 0x482558c4d30872 0x273c3ea80f702fe) (w 0x13bc22b84a70fe2 0x2e5455888610a8e 0x1fc20bfc6710846 0x284c27488611836))) (q (q (w 0x134c21c817f1b42 0x12dc63d417f87f2 0x19c6003885e8a8f 0x23ea558c3790911) (w 0x109c21188fb920a 0xfbe30783ee920b 0x219c4e781811775 0x2c3c5e24b178fe2)) (q (w 0x1bbc32986ea971b 0x147c2928da08ca7 0x24a454b8858972b 0x1d5242cc66708d2) (w 0x1354284475589ea 0xe442c44ba18a72 0x2f16234866b094a 0xaba605c04d1a39))))) (q (q (q (q (w 0x1aa458142af8a26 0x22ca314c6290a46 0xde40794b039652 0xd2e2df834a81e7) (w 0xee230fc61f0dfd 0x13fc21d86fb082e 0xd460c88350982b 0x306e27f843b0a69)) (q (w 0x1f2409780c702e1 0x22c5278bcf00d6 0x2b860368ae0949f 0xaa45708a830f91) (w 0x293e4088a4f0442 0x2a0e2b185c31a8d 0x30ca610cc151551 0x6346264c338752))) (q (q (w 0x30ce0888c32988f 0x15ca32ec5cd0cb9 0x89c1b04c538456 0x135e5c284d698bb) (w 0x318262fc0870155 0x89c5864c618d9e 0x32d4135897a98f7 0x154a63fc6c90e16)) (q (w 0x4446324c91832e 0xff4203855298cb 0x101e135863a87fb 0x245a64bc5b918dd) (w 0xe3248bc5630b86 0xd0264ec0370806 0x250211bc2fb046e 0xbee51980e10042)))) (q (q (q (w 0x23fc2d083ab05b5 0xd0635785c703be 0x1a3c1c8853d1685 0xeae08984a9094e) (w 0x23fe243866f056d 0xb6a39dc2d90e75 0x7944168cbd84d6 0x165c40c4cd38d5e)) (q (w 0x165e23b80110ac6 0x158c18682bf1a7d 0x11dc343800b0d3a 0xb542cb859e857f) (w 0xafe2b186af057e 0xb6c216810d135d 0xc1c00888190b3e 0x158c14f82bf0d22))) (q (q (w 0x67216ac69d0d5e 0xc2c16a873b0582 0x1a742b186af057e 0x9040ce82c2857f) (w 0x88416ac1c30aee 0x1a7414f856303ca 0x101a186c2bf002e 0xb0438185770bf6)) (q (w 0x334c16d86910442 0x1a7414f80bf0186 0x206421682bf002e 0x1abc2b1830d0b3e) (w 0x15dc12082c28583 0x334a120c69d0386 0xb0412082210212 0xa7c2b18017057e))))))) (q (q (q (q (q (q (w 0x194c6708574857f 0x18ec4c085f71bea 0x167c02d83a719a6 0xa7c35781e91032) (w 0xb062b18ccb0d3a 0xafc16080930f7d 0x258c41a409385ba 0x2062160c1a301ae)) (q (w 0x7944168633135e 0x7140ce82c31302 0xa7c2b180930012 0xc8c11040938d3a) (w 0x7140ce82410586 0x20b40d281e906e2 0x158c357859f0b3a 0x90615f869d053e))) (q (q (w 0xd14065898112f9 0x24c66a86c90c62 0x1a7414f85631996 0x158c16a40938482) (w 0x24a120c69d053e 0x13f43d840938582 0x1abc1d48b3c85ab 0x2ce419182c2861b)) (q (w 0xc8e34e836f0076 0x88419180550af5 0x32bc62181e50482 0x1a7414f86af0b46) (w 0x158c049830d057e 0x11d436c869080ab 0x6741c582c3001e 0xdc40e2857b0aee)))) (q (q (q (w 0xafc34e829f0d5e 0x1541d18563061a 0x263462d40558126 0x158c02a800d0346) (w 0x35c41a40558d3a 0x16fc2e188528127 0x11d44d0424180aa 0x3c1c58c8c857f)) (q (w 0x1e1a191c69d038a 0x215c55586ff1132 0xeec1dc843d1086 0x4fa1d3c0b106ee) (w 0x1b041d3857d0386 0x33541f486030662 0x11dc00c8c870d22 0xafc1918147021a))) (q (q (w 0x1a7414f85630d5e 0x16fc04985c30b52 0xea402a85950722 0xb1424580730746) (w 0x1c42341478482 0x170c2e088548483 0x1542e185a90482 0xca41614147828e)) (q (w 0x32f21d3c69d0386 0x1abc11084c703ca 0x1542df8093053e 0x70c30344c7828e) (w 0x3bc16a41c38d3a 0x44c4b540ed81da 0x70a2cac0550b86 0x131c00c83291982))))) (q (q (q (q (w 0x12dc36685430a22 0x11dc52b8691095e 0x51c2ca896b057e 0x1a7402a85c10b86) (w 0x70e3578563053e 0x7a42d3840705b5 0x25ac15f832305aa 0x16fc2e181470b2a)) (q (w 0x158c14f869d00aa 0x1bba194c1c30d5e 0x4fa263c6e90a92 0xb6c4c084c70c0a) (w 0x24c14f85930c66 0x129c35784af0d0e 0x16544b583290a22 0x170c0a3869d0b7e))) (q (q (w 0x115c054454980aa 0x107c3e94593811a 0x33c019802d0b26 0x71430282c3051a) (w 0x7a44c082d5098e 0x1a1c2a485a703ca 0x24c28884af094e 0x170c0a3859512d6)) (q (w 0xa7c34e80550b7e 0xca40e186af0ac6 0x71407682c28067 0x26041a182d509e6) (w 0x20bc2d381e503d2 0xcc39384b7157a 0xafc049832907aa 0x170c0a3859512d6)))) (q (q (q (w 0x1a7402a85bf0b82 0x70c3578563053e 0x169c38282da8067 0x148c19182d503d2) (w 0x51c2ca896b057e 0x1a7402a85bf0b86 0x70c3578563053e 0x3c41d341e98066)) (q (w 0x1c5c4ac83450646 0x129c25b887f073e 0x70c01986c903d2 0x51c2ca896b057e) (w 0x16fc2e085c30126 0x1abc14f869d00aa 0x2fb442a40338ac6 0x3c6338886c80ab))) (q (q (w 0x28920a3c035116d 0x100c5f941c38e26 0xdfc4cd41e98812 0xb6c14f82ea8653) (w 0x366466389628687 0x30fc24243a78bee 0x195415f846907ce 0x35c41a81a9034e)) (q (w 0x3400980350f7e 0x134c4cc41a9802e 0x209c24a837f0912 0x6a434d86991022) (w 0x1efc354862907b6 0x5c36480350e2a 0x35c41a8013001a 0x16ec2da89ee8353)))))) (q (q (q (q (q (w 0x4641af440381ae 0xb2c18e82cc8813 0xdec2378c06863b 0x19c3a5874f0296) (w 0x83c50744c780c6 0x1f54277851506a2 0x49c63780cf139e 0x16f435a80f11022)) (q (w 0xe4456283d28a93 0x8e416484bb0eb6 0x157437d8483090e 0x131c5e986650cd6) (w 0x20fc6ac89db10c6 0x216c433806700c6 0x31fa11cc0f10d62 0x164e27786990e2e))) (q (q (w 0x165640184450945 0x219c3808d230c9e 0x16f4361848b10b6 0x18346ac883e8b2f) (w 0xb1a2cbc8630b2e 0xebc24384830282 0x25141f78d230c9e 0x216c2cb88651136)) (q (w 0x5062de86670c7e 0x22c37782ff0441 0x5e40ba8a130446 0x6540898745158e) (w 0x17ac222843d0a2a 0x192c32787d510c2 0xcc437b8c6f1a46 0x1b0442d88110282)))) (q (q (q (w 0x16f443186990d86 0x10f42fa86488283 0x243424142ff8782 0xbfc3a08379088a) (w 0x9e413a883f0732 0x199c36286c30282 0x218c31f885b10ce 0xbfe09881768283)) (q (w 0x24a06bc0d70205 0x327c04941038f3e 0x165e34989c28733 0x1d12303c6771265) (w 0x13bc4da4653832a 0x19c638a8b528cab 0x2d0a36cc5231209 0x13c46fd46f78d62))) (q (q (w 0x35e06b87f48e07 0x2f82382c69514e1 0x176c2fa473b8b76 0x17d633e89d88bb7) (w 0x24b23a2c6ad1231 0x148c47d479f846e 0x1efe0c888cc8f63 0x179a3f5c6c90fd5)) (q (w 0x1a6c6a545e786fe 0x20e06980828feb 0x66a416cc4316e5 0x1ac4209419b86ce) (w 0x104e2d68bda86cf 0x291241ac0e51331 0x2a42466c71d0d9e 0xd1247dc6ab068a))))) (q (q (q (q (w 0x96c2cf49058352 0x243635386851382 0x256a48cc5b50ffd 0x24b64d7801500ae) (w 0x22b2499c00f05a9 0x3f43ad495b806a 0x86a4bec127024a 0x2c8c60e421b8886)) (q (w 0x25f40338063156e 0x13540c6878707a6 0x1d6c6c3498d89b6 0x25f403380630e72) (w 0x204300840a9333 0x440868a7e8103 0xcac0ae49a18d62 0x13d45cf49af89de))) (q (q (w 0xbbc17682ca936b 0x270e2e58c5685df 0x21ea4ecc45d1b5d 0x262c45749ef8d62) (w 0x115c4ec4a45806a 0xddc301840a93b3 0x1e644c384831192 0x1c0447a86c31a26)) (q (w 0xfa446a88930dfe 0x29144ec89b894af 0xd4457819709de 0xd428a88ae9373) (w 0x21c01d87c4948b 0x5e4507840b0182 0x44c107860902ea 0xcc419c887b06a2)))) (q (q (q (w 0x22bc09d882b14ae 0x1922060c07d006a 0x9e41c1840b8bb6 0x200c689837f04ea) (w 0x2192304c2c9087a 0x295e06780e5135e 0x1824538c4c10945 0xabc46e8a450182)) (q (w 0x235444988d91966 0xfa41ea84ef0a5a 0x236c0cb807d14ae 0xd445789b90962) (w 0x182628a86548183 0x30601a88af0182 0x18da4dccaab0ec1 0xe940bc843704d6))) (q (q (w 0x1d44d746378222 0x65c56182d501da 0x3dc11b817894ff 0x1840168d6902ba) (w 0xb603a8bcf014e 0x42c55ec12f19f9 0x29fc432802d0f8a 0x155c38b808d0c6e)) (q (w 0x3046d785110caa 0x65c277882b13b2 0x22bc4c58035115e 0xd4457402d806a) (w 0x13bc0c989108183 0x304415c4b10e42 0xf541e48c269223 0x1d624ecc6870cfa)))))))) (q (q (q (q (q (q (q (w 0xce443d4a7f948a 0x108c253811310a2 0x64c4c585531b5e 0x30401687e109de) (w 0x1c5c46e872311b2 0x142c6d7455394fe 0x154e06085530a22 0x6240348a57024d)) (q (w 0x154c522819307fa 0x28da1fec02d0fc2 0x116c37688d9061e 0xb43f084ef07f6) (w 0xc7a1fec3fd0a9e 0xcec1b1812701ca 0xd842a7ca55066a 0x2a7413d88dd1516))) (q (q (w 0x36bc3c1842711b2 0x4ec46a818907fa 0x1a448888db09de 0x262c01687e10182) (w 0x153c54543fd8182 0x237413d88510312 0x2354391871711b2 0xff42ab454f80d2)) (q (w 0x244446d854f09de 0xb609d802d0fc2 0xb21fec30f1295 0xb606081930a2a) (w 0x4bc0a9823702ed 0x1b642ac454f948e 0x2aa4555894e8aa7 0x11b42378bbf0f0e)))) (q (q (q (w 0x5860b089fe8fc3 0x252488c5d118ad 0xbdc56540958312 0x1ccc0a58299016a) (w 0x941178bd30e96 0x2d62af8dd3163a 0xa6609984e709a1 0xbde238831712fd)) (q (w 0x139e36785210e15 0x1214236846f0f81 0x16b458e494f8912 0x301c1fa8aa8948b) (w 0x1e6252ac37f0912 0x2eb252bc3ed08da 0xa245404a7f8eb6 0x270e34a89c29503))) (q (q (w 0xf4a0b0c67902c1 0x1aec5eb4a8b9332 0x32c0648690958f 0x28ee03d8a3a8197) (w 0x19ec1538bb10f91 0x170c541849304c2 0x77c2b18d5901ce 0x65405640e78226)) (q (w 0x10e4225806110c2 0x280c39d8c9b04da 0x21b41c883a30612 0x2712249c86b03de) (w 0x7bc43084b70eaa 0x33c50789ce963b 0x301c35284d3167b 0x2a5c42c868f0906))))) (q (q (q (q (w 0x18342498b1d0a2a 0x300c3ea81131022 0x21bc435803510be 0x124e0f7886d1182) (w 0x1abc2d3868b152d 0x190459e83c690b3 0x10e403082391026 0xe8c501873b1426)) (q (w 0x14540ca88590722 0x1f5443181df1022 0x230443589db1806 0x2f2a11cc1ef10da) (w 0x8e44308b1d0896 0x39c43189db0926 0xd442f886b1182 0x39e0f7886d10de))) (q (q (w 0x341c21c89dd0ad9 0x20440898dab050e 0x1abc0ef859f0aba 0x7bc4368a950722) (w 0x159c2e3894d13b6 0x145425b84aa8473 0xe442d18b910d16 0xf1e0f7886d0e76)) (q (w 0x1bf4603837b05e9 0x2f4a249c6650cd6 0x131c2498a9513b6 0x88c1e3806700c6) (w 0x8e430681131b56 0x216c43388110ace 0x21b42e381df0d5e 0x1a64348423983de)))) (q (q (q (w 0x43415382db060e 0x6ec3e4822108ee 0x24dc4b188110382 0x8e443185631506) (w 0x1abc0ef80e70b8e 0x20fc437803510be 0xd1411686f681cf 0x8e60ef80e71022)) (q (w 0xd8412b82ed0419 0x9ec0c48c97146e 0x8e41118cb70faa 0x77c07386f310ce) (w 0x8c41064239858a 0x2741b0825705da 0x9ec0c48c97146e 0x1c42106c44f00d2))) (q (q (w 0xf1e1a685270a82 0xf1c3478591095d 0x77c3578527192a 0x218c435823901ce) (w 0x19ac5e942398226 0x49c6038067098e 0x24ec2838c94878f 0x8343ea8239022a)) (q (w 0x39c379886710d6 0x83643182c503be 0x276c2b689df0771 0x15744318905050e) (w 0x1c4211cc1ef10da 0x1a141c882390682 0x2a6c3118ca70b8e 0x77c07386af041a)))))) (q (q (q (q (q (w 0x1f241538cf8841b 0x8b45c94115822a 0x70465b806d0406 0x2a0c2e18811022a) (w 0x35643068c6f0faa 0x1bcc10685671b36 0xd342c081df01ce 0x357454a411581ce)) (q (w 0x8360f7886d1182 0x77c106811501e1 0x2672073c1ef01ce 0x20fa08ac2211382) (w 0x104c68e40e781ce 0x3274122420d950a 0x273c5588b16845b 0x134c50984ef081a))) (q (q (w 0xd066dc88628473 0x7bc43680e71089 0x149c1a68b088827 0x7bc20980f110de) (w 0x29841a0879c8927 0x2cc39f89cf1b46 0x216c4088cfb083e 0x1c0738865058a)) (q (w 0x3c428a811310da 0x36821a0c1ef0826 0x1f54329819500f2 0x7dc3e4801d0682) (w 0xc9417581dd03e6 0x11dc23a8c8708ce 0x1ac433c868f0d16 0x7bc20980f10226)))) (q (q (q (w 0x1f544e7841e80f3 0x7761ea86531216 0x5e40ca8da31119 0x12bc0ee83ad00ae) (w 0x44c35880e700f2 0x7bc20980f10a2a 0x276c6dd883e80f3 0x77603483bb06ee)) (q (w 0x2f4a0f9c5fb0cb9 0x157c5a3873b098e 0x216c0f9886313b6 0x20fc0f9c1ef10da) (w 0x7743ea84610512 0x219425783910e1e 0x218437981ef01e2 0x17ac2698bdc83bb))) (q (q (w 0x36e44318897130e 0x19e4234868b107e 0xd2409f81dd0d0e 0x2044430851500f2) (w 0x44c35880e710ca 0x124c0f7841301e2 0x12a427a8b0280f3 0x14b442d84b70436)) (q (w 0x7760f7818d15a2 0xe4438781f305d5 0x2c0c377875502fe 0x77410d8acf0cf2) (w 0x9c418785ff096e 0x4fc14789bd0446 0x216c40883310692 0x104c07881130d62))))) (q (q (q (q (w 0x634568852d0de6 0x7bc073886500f2 0x7cc110417f8926 0xe44661842d03b2) (w 0x17461a82eb13ca 0x2c0c6438d710eaa 0x86c567868f08d2 0xc3c11384b703ba)) (q (w 0x204414789bd04e2 0x3c408986b110b6 0x634568852d0826 0x7bc073886500f2) (w 0x31f20ecc17f0926 0x1a2c64382eb03e2 0x36e452741dd8d1e 0x10e43f8868d0322))) (q (q (w 0x1ca41a182db0faa 0x13d461a8bd90a72 0x77425484ab1892 0x12dc44b88630d32) (w 0x39c43282711602 0x3c408986b10c7e 0x63429681ef0826 0xcec19a817f00f2)) (q (w 0x1bba0f9c49303b2 0x150426982eb8cf6 0x30d429b85fd05b6 0x12ac62484f5172a) (w 0x44c35880e70952 0x4ec2af856e85b7 0x11a40ee8d7110c6 0x219443384b705b6)))) (q (q (q (w 0x104c078811301ce 0x1e40c6852d03de 0x76419d833502fe 0x7cc1b1830f0926) (w 0x63410d8079031a 0x359c3df407980f2 0x114450187d510c6 0x129c34386790722)) (q (w 0x137427a87f10952 0x26cc25b896d09a6 0x2044296818d0896 0x3c408986b110d6) (w 0x21b40738079091a 0xec429e417f83de 0xcc42a48487190e 0x5044198903139e))) (q (q (w 0x226c11c881110c6 0x1a3c23384690d0e 0x3c443081130d62 0x82c03c848d10d6) (w 0x39c43282c502fe 0x33120a0c1ef10da 0xfbc19881790ca6 0x8320ecc1950722)) (q (w 0x5044e6855f0bb2 0x76454b838310ce 0x44c44d8c6f0faa 0x82c43588610a2a) (w 0x3c443282c502fe 0x21b40738079091a 0x2b8407a414183de 0x1fc43df8a0f050a))))))) (q (q (q (q (q (q (w 0x119c5e081410302 0x2a5c347847708ea 0x31bc3ea819503b2 0x82c28a82391136) (w 0x204441f817f10c2 0x1ac44358865058a 0x1e424680f10226 0xb9c0f7886d01ce)) (q (w 0xe441e6407983de 0x29f2073ca03180e 0x6041e340f18486 0x5fe03383be8283) (w 0x6ca0ecc0fd14cd 0xf7c63041dd898e 0x7ce4dc812683df 0x2284105c75b0f55))) (q (q (w 0x121a106cb150a0a 0x10bc6a742399552 0xb6e06f88048487 0x2d9a173c5170725) (w 0x2d9a192c4e509d6 0x2f1a1a0c50d0a2e 0x1b3c385434981f2 0xc3c03843938d4e)) (q (w 0x49c0678a37013a 0x1c613d818900d2 0x2762878519167d 0xec6292851f167d) (w 0x97a050c0a1086d 0x28c21b425f88ae 0x28e469863504de 0x256a050c0530141)))) (q (q (q (w 0xec603e826f8762 0x4d4154815113c9 0x2cfc11087ad0da6 0x209c046808b010e) (w 0xec403a807d00f6 0x22ec60880a2826b 0x16c02c88ad04be 0x2cfc3d68111009e)) (q (w 0x4cc097822101ee 0x4d40bb82ff02f2 0x1f403d8191104e 0x22b2027c3b100ea) (w 0x17c45d81111af6 0x284056842308ae 0x8842ef826304ba 0x370c469813f10f2))) (q (q (w 0x4444ad4059904e 0x16410c809f00bf 0x1664138dc3027e 0x2cfc099805f02e5) (w 0xec403e819100b2 0x256a02cc07b009e 0x1eb409781730216 0xec403a819100b2)) (q (w 0x3340a784d080b3 0x1eb423c83070606 0x21c0b48b3f0442 0x1640b5808d0116) (w 0x1f403a83b1009e 0x254a027c82700f6 0x2340978b3f09d2 0x27c202cc0c302de))))) (q (q (q (q (w 0x265c55c405f8356 0x13c0c8882700b2 0x54a02cc08b025e 0x209c0458059132e) (w 0x166097804f0322 0x2ac1fc8425167d 0x54c0aa82370992 0x9bc0b9409f904e)) (q (w 0x272050c4f10322 0x18453b88bb08ba 0x56411b80a50156 0x5cc04f80cf0142) (w 0x13c0c8882700b2 0x115c6b74059825e 0x2744fc88ba813b 0x55405280ab00c2))) (q (q (w 0x5ac0b680bf0a9e 0x644413805901ee 0xc8202cc12f009e 0x26b403c84f512e6) (w 0x134c0c888270c42 0x23428c8176813b 0x22b404e88bb1ade 0x2fc085887902aa)) (q (w 0x4bc02781910212 0x22c4cb409d80b2 0x644413809d02e2 0x32a204ec059025e) (w 0x2cfa04fc8f517f2 0x5c4264808d09e2 0x274062815902ea 0x13c0c8812f00b2)))) (q (q (q (w 0x1662918ad6809f 0x7ba04eca6314a1 0x2f5458940a18a3a 0x2fe28782988147) (w 0x186c0e7899504b1 0x2ada061c33f04a2 0x3f46be40c585f6 0x11bc236802307d6)) (q (w 0x1ca4090853b024e 0x137406f8599155e 0x2de45ce40cd8306 0x5d421981708267) (w 0x4fe07289d6826b 0x1fe20a7c0351171 0xd44554151806a 0x5560088d8482a7))) (q (q (w 0x20ba0b4c2e31081 0x32415f879302be 0x2abc3f9815b02ba 0x2bb41c6803b006e) (w 0x30ec37086df10ee 0x15dc1bb84010e42 0x158c34a86a111e2 0xee1718a250b82)) (q (w 0x1b543488291056d 0x31143eb415b80f2 0x275464e80a902bf 0x13f4583847702b6) (w 0x30ec43b8d47031a 0x220451286950e42 0x7040d582e31b8a 0x9b421681fb03fa)))))) (q (q (q (q (q (w 0x167c0e18a530612 0x1a842e0803b03e2 0x2104512871f0ac6 0x56e15582be8077) (w 0x245c2fa83a717bd 0x23c41bb8aae82d7 0x168c66881f10fe6 0x205435083a30c66)) (q (w 0x30ec2e0856315da 0x254c24d8a5282db 0x11d417e80c9012e 0x1b9c3018793057e) (w 0x158c34a86a10dd6 0x1f5a0b7c9170076 0x1bb4054830f146e 0x7a44f5860303fa))) (q (q (w 0x18ec64d879304da 0x2c1c0b786c90d96 0x158c576852d02da 0x1704172816b1102) (w 0x7d434a88151876 0x1a54172816b1102 0xec35e818d102a 0xe9c382416d82d2)) (q (w 0x21dc2588c3a82df 0x5ba01dc03b02da 0xc44684416d8d2a 0x148435e839282df) (w 0x14b42594175869a 0x125c35e870a82ef 0x140408a89c1068a 0x17042b186950d42)))) (q (q (q (w 0x3c0ba863a8387 0x17042b18aed086a 0x7a6213846282eb 0x2bb40f481750151) (w 0x2a629685c10ac6 0x287c0bac44b0c99 0xbc54680a98152 0x2fcc47885eb047a)) (q (w 0xcc11f8aed0c1a 0xbe2b185c105c2 0x26942f5828d0151 0x2ce401880370aee) (w 0x12bc11f8477005e 0xb641ea882f0862 0x1a842d1826703ca 0xb84576860d0d2a))) (q (q (w 0x17042b1830d0066 0x262c26582a4805f 0x31e435e849b02f6 0x8fc00782bf05a6) (w 0x83c13681c70c06 0xe8c5f28309080e 0x2bb434a86a1005e 0xcc17085c10ac6)) (q (w 0x181411d8560805f 0xbc49381c3134a 0x17042b182e112d6 0xb84429402f8582) (w 0x25aa017c03b005e 0xb840b6403785c2 0xbe01d802f0e3e 0x4e2054c4b11091))))) (q (q (q (q (w 0x3a09cc7210962 0x1c8442441c38716 0xbe01780a9144a 0x2a601a87211155) (w 0xec170802f12d5 0xee0ed8ce4805f 0x21e20f8cb830409 0x7d6225802f1afe)) (q (w 0xdfc24484db03e1 0x6342258539031a 0x1b2401d8b3283f7 0x134c0fd88850e26) (w 0x172403c8dc50912 0x1fcc349887d0786 0xbc43c837f155e 0x24c43b81f505c6))) (q (q (w 0x3ea01dc2e11102 0xec25888750b72 0x2204017887910fa 0x278c24340fb85c2) (w 0x1c8462541f59b8a 0x3ec01d81fd8d26 0xe8c3d8403b8b92 0x11742ad40fb8c5e)) (q (w 0x8f627786ec8477 0x2102128cc330f85 0xb7c03c42598076 0x97e1bf883484bb) (w 0x212c3f784ef0b72 0xec01780790e42 0x212a131c25905be 0x1e418c80791b12)))) (q (q (q (w 0xec017826305be 0x98e01d885304b2 0x25aa137c03b10a5 0x1494257428d8076) (w 0x18bc38342998746 0x1bac27487850a46 0x1c4c3648bf1099e 0x215a152c6930d42)) (q (w 0x210c42582a503f6 0x9bc01d8093005e 0x1cc12c82df00f2 0x1e4072828d0916) (w 0x264a12cc25905be 0x96612c826f0076 0x2122137c7131631 0xee01d826304b2))) (q (q (w 0x96643b82e11091 0x2c2e28c57022d 0x1a4c62b80370012 0x7d201bc03b0b8a) (w 0xbc0b481f588d6 0x1f0a146c87504c7 0x315c33b81e70216 0xec2e28037051a)) (q (w 0x4243d441e784b2 0x19dc40c805b05c2 0xb6401d85c5006e 0xdc62b896a806f) (w 0x79c01d85c505c2 0x244c423403784b2 0xb7c03c802f01ca 0x32b462b410985c2))))))))) (q (q (q (q (q (q (q (q (w 0x96401b810903cf 0x21d2084c03b0b8a 0x171401b81e703ea 0x42401782590076) (w 0x1fca01bc10902d2 0x21e41bf898b155e 0x98c43a802f006e 0xa2c20f87d68213)) (q (w 0x5a4483815e82d3 0x14943c9415f831a 0x2784257415f82be 0x18941d18aed0d16) (w 0x3714084815f031a 0x98c43a884105c6 0x171401b871f0d42 0x2abc248415f8076))) (q (q (w 0x198c4dd83f90c4e 0x57c3c985fd02d2 0x21041718dc50212 0x21e4349871f06fe) (w 0xec2e2802f102a 0x57e1708109806e 0x134c26e8de70fdd 0x5a607289cb101a)) (q (w 0x1a342d0849f0d49 0x5a45b1862703ca 0x57c62780371096 0x42416f80790d26) (w 0xbe017803b0b8a 0xbe017815f12d5 0xde31283a30b41 0xbe01d871f005d)))) (q (q (q (w 0x5b201dc00b02b5 0x12c40fe41098e3e 0x215c2e4814f02b7 0x17242b18d4c82bf) (w 0x193a0b4c857005e 0x18340b488d30b72 0x1a4c0af88c70896 0x1bbc1878d8882d3)) (q (w 0x1a1424484d303cf 0x2fdc57688d3113a 0x1a4c07285c902d2 0x5a642b815f118e) (w 0x18345fb8a1111a5 0x112c0b485eb02ea 0x15b20afc15f118e 0x234c44e855d0b72))) (q (q (w 0x215c2e48bf715da 0x101c5b4863a82d3 0x14e407b840d09ea 0xb141e18c1d131a) (w 0x1374404818d11ce 0x9ec3f481758c7e 0x3940b4844b02be 0x22720b4c9b3005e)) (q (w 0x12220fac37717e6 0x5d622580e502ea 0x2bb4469868503cd 0x1224269817517ee) (w 0x1a4c0b485eb03ea 0xbc42b85c901ca 0x57e0af827b0fd2 0x53c0af815b118d))))) (q (q (q (q (w 0x2b9a0adc8570b92 0x1a43f4898b16b2 0xc64404894b024e 0x281c47c80e5061e) (w 0x56c476814f031a 0x12c42cb415f805e 0x56c476815f118e 0x1e20adca0d029e)) (q (w 0x149c3a2415f85c6 0x5d618b8d2a82d3 0x2ffa0f3c97114a5 0x1a4c28e82bf0606) (w 0x1b341548b2c83eb 0x98e005838c83fb 0x1ff213dc63b03d5 0x1164521428d895a))) (q (q (w 0xaa64df88f0854b 0x2f4428e8c71158d 0xb7e3898c7e85a7 0x24ca183c12f02f5) (w 0x27d44244309802a 0xe4e62887988717 0x19242f586bb0dd9 0x26321d8c32b0b52)) (q (w 0x112c3f783b10c2a 0x2124427885309ba 0xb1417183c309a6 0x1e4171838b005e) (w 0x1e1419584ce8763 0x2abc07d82d30fde 0x21241bf87130d92 0x1a8442583b102b6)))) (q (q (q (w 0x25ac2e0807905c6 0xc2207dc07905c6 0x65c11d42d38032 0xc2622e8c908477) (w 0xbc16283c3078d 0x1704425837f0b52 0xbcc1d8c07905c6 0x64c03c82e3079b)) (q (w 0x33c0e5441381f6 0x104c2e080fb0762 0xb8c1e6807905c6 0x342c53443b180f2) (w 0x14543a286bb14da 0x6040c487ef0fa6 0x3ec04983b102fa 0xb8c4b5807905c6))) (q (q (w 0xb8c4b540fb80f2 0x2bbc3c343b180f2 0x26d429c43cd970a 0xb141e18ab7003a) (w 0x4945658aaa8827 0x10960c682c50786 0xf3421280f70825 0x63426d84d50896)) (q (w 0x212442788530d72 0xb1404983c30716 0x1c841d8802f05c6 0x56c03c86971896) (w 0x128a07dc0fb124e 0x165c07d42e38d86 0x17042b182a881f7 0xec42588a228553)))))) (q (q (q (q (q (w 0x4921c5c0fb00f2 0xaf62ce868b057a 0xec6317852312f5 0xf3629d89b119cd) (w 0x104e4cc821b07a5 0xb141e1898d1361 0x214c19c8b71031a 0x10961c5802f109e)) (q (w 0xcac65584cf0f09 0x1a8442387130762 0x10940ad442f80f2 0x3ec259848b085e) (w 0x10960af838b0a5a 0xaf2217c18d0715 0x18945ac85250392 0x32ac25987851492))) (q (q (w 0x1e4350871f1712 0x17141c5852d01f6 0x3ee0af8425085e 0x1fbc26e8109150d) (w 0x6344f9838b01f6 0x3ec3f7838b09ba 0x132416940fb82be 0x1c4c34984cf0dd6)) (q (w 0xec11f41098d92 0x60c26e81328077 0xe2e2778834857b 0x22d42dc8c2f02a2) (w 0x109601a88ad06fe 0xa8c5b3850f1259 0x30346f38b750bfa 0x30bc0a884ef0326)))) (q (q (q (w 0x25ac63580f7084a 0x1a840bb80a91156 0x3ec01a88210d26 0xc944c24177805e) (w 0x56c25982a3873e 0xd4410869302ee 0x31fc301834082ef 0x1c8441086930d02)) (q (w 0xbf40aa82aa884b 0x33243758b2d04ce 0x10c454786cb099a 0xbc16285450d6e) (w 0x1c842e085630d26 0xd40bb84b3084a 0x55635080fb055a 0x357c02b840702f5))) (q (q (w 0x32c1338d8500b6 0xb1454786cb1992 0x17042b18693005e 0xd40bb84b3084a) (w 0x55435080fb055a 0x55639886ea80af 0xbf607d8693005e 0x18cc2cf81db05c9)) (q (w 0x15c17e86cd0442 0xbe4410802f058a 0x12cc2e085630e42 0x3ec156803502ee) (w 0xc3c55940578d42 0x180c5f986ed06ee 0x1c8407d80e500ae 0x2fca02bc1770966))))) (q (q (q (q (w 0xbe62e085631aaa 0xbf607d805f005d 0x2cb415583030269 0x2c004847b022e) (w 0x32c17e88f1071a 0x152c19282f90dae 0x12cc02b84e509d6 0x1a4c01782c50d42)) (q (w 0x158c07d82ad006a 0x25c529405782ee 0xbe411f849b0c0a 0x15c34983d912a6) (w 0x32434785c10ac6 0x3ec15682ab0016 0x5ea065c02f058a 0x101c133826d0936))) (q (q (w 0xb4c30186810c76 0x32415580c70196 0x3ec15682c50d42 0x17042b18057005e) (w 0x1b0449440c997ee 0x56c1338499165a 0xafc16986030d02 0x183401786a10192)) (q (w 0x17042b1869317ee 0x20044a740c980ae 0x13a427882d28197 0x30bc07e80ca822f) (w 0x14dc27f818d11fa 0x245c6de815b031a 0xb042e08563005e 0x32408b89cf09a6)))) (q (q (q (w 0xba064c0fb055a 0x32407d82ad027a 0x1c7c0b5816c8193 0x1fea065c2c10d26) (w 0x126c61782d5060e 0x99c1368bb1093e 0x8846518c9b080e 0x245c5418dbd012e)) (q (w 0x158c349802f0d42 0x32c06482c10b82 0x25e07d80570962 0x9ea01dc03b05a5) (w 0x71c1ff820f0d02 0x25c01d860317e6 0xab401782c50d42 0x158c02b869301f6))) (q (q (w 0xb4a01dc0cb0b82 0x7ac301863b03ea 0xbc16286a1038e 0x158c34980fb055a) (w 0x25e10c82130b82 0x134408b8c2f0ff5 0x99c31d849b17ee 0x1a8423a81f50616)) (q (w 0x12c434980fb005e 0x1b3410c85c10ac6 0x32602b80cb0076 0x7041b7847703f9) (w 0xb4c30182a917e6 0xec04b8a830192 0x32c16080570d26 0xbc0f3815a8077))))))) (q (q (q (q (q (q (w 0x3ec02b84b11492 0x43a01dc03b123e 0xf9c2fa409789e2 0x1b2c2ff85fd1492) (w 0xc3c37586ed105a 0xa4c4e582b509a6 0x12c434986a101ca 0xb9438f85c500ae)) (q (w 0x3ec156802f058a 0x2d6420f87de8193 0x1ff44c58097167e 0xb940648827185e) (w 0xbc15682c50e3e 0x3ec072803b00ae 0x1cbc5558a32812f 0x2adc18e40c981fa))) (q (q (w 0x32e16283c30eae 0x1d84087c61d0e01 0x242209acb850f0e 0x2adc09a88df0b72) (w 0xf0c4e588f309b6 0xc444a888fd058a 0x39419c82b5062e 0x4d209ec293031a)) (q (w 0x63416283c30192 0x2ac2064c0f90672 0x4f446580c909b6 0x23f44a88311062e) (w 0xa4c0c68339056a 0xec04b80c981ca 0x14aa09ec02f01f6 0xf0c47e80f901fa)))) (q (q (q (w 0xb1c244416b858a 0xb141e185b906fe 0x31aa0b6cc2f01ca 0x5de16283c3156e) (w 0x1d8430b816d0e01 0x5ac19c831106b2 0x39415b81b1035e 0x5dc6c4816b8526)) (q (w 0x230c15b81b102db 0x25c09e88bb117e 0xbc07d829301ca 0x25e01d80570962) (w 0x3ea09ec52718fd 0x272a0bbc02f11f2 0x5dc18786eb09a6 0x56c38986c90d26))) (q (q (w 0x5de07d80e5012e 0x2cfc2748c2f0ff9 0x5dc09e8731099e 0xec349802f01f6) (w 0x1c4c1d885810206 0x1a8402b809702b6 0x312c2e482e48077 0x3ec156802f058a)) (q (w 0x294a02bc03b0d26 0xa4c1d1882f15b6 0x25e01d80fb005e 0xb54131805f0551) (w 0xfc3498c9b1762 0x249c5fb809704ce 0x2a0c2b185c10d42 0xab401782c505ca))))) (q (q (q (q (w 0x40e01d859701f6 0xb4c59680c718f1 0x40c5f986030daa 0xfc5d882d508ee) (w 0x2a0c04b82671936 0x158c2cb86930d42 0xb942e0892717ee 0xab401782c5144a)) (q (w 0x370201fc03b01f6 0x16040e6821f048e 0xc4407e898f018f 0x63423986f111fa) (w 0x249c0ad803f1162 0xa4c35085630b82 0xec2cb8035005e 0x31d201fc0fb01ca))) (q (q (w 0x32407d41038526 0xfc01d8597005e 0x1c4c02b403f82b6 0x17c201fc03f0193) (w 0xaa469383a3012e 0x1fec054898b00be 0xfc01780fb185e 0x17e34980570e42)) (q (w 0x17c45d810302d9 0x15c39088bf1186 0x165c01780c902b6 0xfc07d80e50076) (w 0xee28f8d26805f 0xb4a01fc0d30241 0x8ec2aa881f0a1a 0x27fc094816080af)))) (q (q (q (w 0x22b202fc5130cea 0x1c8435f40978a2a 0x6043e640a98d26 0xc7c0e88b5c8193) (w 0xb3c13a827905de 0x1ae41b0835f18d6 0x210c0c681131082 0x1c8442480f7109e)) (q (w 0xbc426871f10a6 0x13ea07dc71310ae 0x1e2081c7d30392 0x17ac376412996aa) (w 0x122444b830f09a6 0x4f607285af1b12 0x7ba0adca6b0f09 0x586017869f0a1a))) (q (q (w 0x37220b6caf70c9d 0x33da0bbc57f0e9e 0x112c60d853509f2 0x11a4572890e82f7) (w 0x13740478bba838f 0x213c3f782f3155e 0x79e4c58784811f 0x19b433585690575)) (q (w 0x1bd467b41eb81ca 0x112c2de84f501ce 0x3dc5c184f909fe 0x1ac455580b90176) (w 0x49c0338ab71082 0x484421884f170a 0x1e1205cc6f3147a 0x2d5c057845f0a8e)))))) (q (q (q (q (q (w 0x1ec05c88530512 0x64442086b106a2 0x19c0e480f7156e 0x2034093812100c2) (w 0x28f435a84f50a5a 0x213c4218b850de6 0x2fac1a581048173 0x2b45e7806e8393)) (q (w 0x2940298cc280df 0x14e121807b1472 0x7be1218cc300dd 0x110c5548b23180d) (w 0x2b341dc80630876 0x7d61bf8b470e76 0x14bc3b187bd0c3d 0xc8c3d441fd8876))) (q (q (w 0x2e9a11fc98b1586 0xbc516857d1ab6 0x98e30186990ac6 0x98c1bb8baf0471) (w 0x394093806700c6 0x158c3c2823f00f2 0x137442587ef1316 0x210c1d183a903ea)) (q (w 0x134c0c6852d109e 0xbc42a8391158a 0x8fe01788550482 0x3bc5d2832115f5) (w 0x1d1434e8075038a 0x7d425b88471096 0x213c4218079000e 0x26cc429852d101a)))) (q (q (q (w 0x14dc27a853b0872 0x40c0c8818d047e 0x9061c8802f10aa 0x904131c0e51775) (w 0x14ec221843b109e 0x10ec047818d047e 0x23e0c6823f0a76 0xf4c284875b0171)) (q (w 0x63442788430436 0xddc11a8052847f 0x2c541648dc30aba 0x3dc11f885702f2) (w 0x203409084c10172 0x40c0c880070486 0x23c426818d0436 0x13d40fa884b0d32))) (q (q (w 0x2e6421884f0722 0x1fac3d483a50f09 0x2e1457d8857038a 0x1e43978ac30656) (w 0x33c07180e501aa 0x40c0c886b50172 0x86c00388471316 0x7d44258699031a)) (q (w 0x2e6421884f0722 0xd441bb855d0469 0x7bc42083bb0b1a 0x10452e806310e2) (w 0x7d442586990172 0x203442788430322 0x40c047884d031a 0x13d400388470722))))) (q (q (q (q (w 0x2abc5e6853a8173 0x2e43f784dd05e6 0x63439480b9831a 0xcc421582fe81ab) (w 0x2a0403e828f0f0a 0x262c05680a704e2 0x18406a87ef0322 0x40c0478243101a)) (q (w 0x214c00388470722 0x2e429c843912da 0x1204093408f831a 0x2e429b808f0776) (w 0x2152047c18d0722 0x1c2205cc84d005e 0xd6a06ac62b16ee 0x147451f41038a4e))) (q (q (w 0x14943c241ef87be 0x2a4a11ac4c903eb 0xd34273423f8cea 0x5b630b816c8483) (w 0x99e1cb85b51495 0x4aa136c22f1511 0xaaa13dc18101ba 0xb0c03c4289855a)) (q (w 0x3d615680f48553 0x1e2077c0ef00f1 0x1a6c03c42ab8d2e 0xb0634e80788577) (w 0x1e20dec1bd00f1 0xa7c03c42c385ba 0xb76156832e853f 0x1e2150c2a100f1)))) (q (q (q (w 0x71403c41bf837e 0xb9615682e4838b 0x1e2177c32b00f1 0x260403c42f99286) (w 0xbfe561807885fb 0x1e2181cafb00f1 0x2c2c03c4307964a 0xc864ac80788617)) (q (w 0x1e2191cbf500f1 0x32ac03c432b96f6 0x7b60f68078865f 0x1e21adc75d00f1) (w 0xab46e6436f970e 0xe9615689ce872f 0x1e21eccaeb00f1 0xab46ea43df9a7a))) (q (q (w 0xe761ce807887ff 0x1e20e5c1cb00f1 0x140c03c44258fea 0xf961f280788857) (w 0x1e2139c2ad04e5 0xcc03c40ed81da 0x1e64d780788067 0x2594571893f0f15)) (q (w 0x31d2156c1810672 0x23fa1c4c38912ae 0x15e2011c0230042 0xfde2fc866307ee) (w 0x10be37485eb112d 0x2512218c1cf12cd 0x73c3b2443389ea 0xe1c26185050f36)))))))) (q (q (q (q (q (q (w 0x2f9c4948d0f128a 0xa4c45888b712f2 0x55221ac3390c1e 0x1fe427789030d82) (w 0x22ac19c8693185e 0x25e42c283ee82ab 0x10d619c85b3086a 0x22ac21a872102a9)) (q (w 0x19c1be8aac82ab 0x2b2c6878bc70e82 0x13e427f82930b66 0x348c13c860f0e02) (w 0xce430785b30862 0x1b24388437d8526 0xa8434844318d4e 0x64c67944358da2))) (q (q (w 0x1b3c28e870688a3 0x144c2a944678d52 0x12ac2a184ae88d7 0x11ee349889488f3) (w 0xc3c18c823d0ff1 0x45c2948996847b 0x123636486e70dd2 0x8dc32d44918bd6)) (q (w 0x95c4bc42379352 0x2aa46ab425384a6 0x16e02d865684af 0xbf21a2c3450e11) (w 0xca249c6e31bda 0x11c39c4033956a 0x7d628f81f4892f 0xa7a16fc69f05bd)))) (q (q (q (w 0x13437b8d1d070e 0x19a419886b90672 0x1c0404e81cd049e 0x16c42b58b2914a2) (w 0x27630786f3109e 0xd9c25889c51091 0x2944332809d10aa 0x1c0435c81130662)) (q (w 0x27642386f30c1e 0xc443a1424f806a 0x192c119835c853f 0x29ec127436784f2) (w 0x1c12127c5810c7e 0x27440fa43878e3e 0x203419689970f7e 0x1ba0fac035108e))) (q (q (w 0x78c5ec87d30322 0x88c5b7825b04ca 0x17dc34c880d14be 0x1fbc6888ad11652) (w 0x63429c8439010a 0xcc442181130686 0x25ac37986b90d62 0x1be1278853070e)) (q (w 0x19a418786f105dd 0xa3a0f1c6fb11d2 0x297c037825b8c7a 0x2b4468887ef03c6) (w 0x1a64421818d010a 0x93c4298b290bee 0x330c602865e80df 0x44c64384af00ba))))) (q (q (q (q (w 0xcc435c860d0a2a 0x1a1c36086ff0df6 0x1c8c5ee895f1236 0x1a642fb806f1092) (w 0x214c379858112d6 0x322442b405d849e 0x31fa037ca2700ba 0x1a6438b86a90a26)) (q (w 0x1c20f1c80d12d6 0x39420f4071889e 0x78e0f18848849f 0x17602e885700de) (w 0x1be3678475017d 0xbc019802f05d1 0x2fe19d8be88067 0x34543e080e3090d))) (q (q (w 0x2b2c36180490c2a 0x25d45cb870111ea 0x213c05f86b91272 0x12642088571086) (w 0x17602e80331099 0x99603a80ef02b9 0x4de23a813712a5 0x23fa1a1c44b125d)) (q (w 0x15d42bb83770356 0x33a4419449981ca 0x127e12787d28937 0xab60c080d10559) (w 0x26ca259c7791771 0x210c427876717de 0x132c13c8d228997 0x132e426860f0b66)))) (q (q (q (w 0x8a439a44cd89fe 0x11143d0864f0c92 0x210c42784a30a0a 0x134630785b30916) (w 0xb0425f83510d71 0x6542ae82f301ca 0x113c1d787d30b12 0x16cc37984f5101a)) (q (w 0x2dac1bb84c1019e 0x17426186fd0976 0xebe019884d0c1e 0x12fe32482290bb5) (w 0x13441e283af0c9e 0x1334424860f0b66 0xcc426856700ba 0x10f425f8802899b))) (q (q (w 0x1742b384cd0782 0xcc426860f0b66 0xcd4223884c897f 0x1ac425b83aa888f) (w 0x2d3c42083310757 0x348a266c84d1a1e 0x134630785b304ea 0x5b60b68cf50a99)) (q (w 0x5b2273c4d11099 0xebc251416d8c1e 0x213c0b68411088a 0x21342d9848b1086) (w 0x111c25f84e71092 0x320a1d7c05d0066 0x1a642fb86ef0492 0xcec37e86c10a9a)))))) (q (q (q (w 0x213430d83af10a6 0xacc17744478066 0xd7460c82250fde 0x1bbc079830f0e82) (w 0x1bf433486c10cce 0x1ae2159c843109e 0x133415983310756 0x213442a85b50de6)) (q (w 0x110c1dc42b38a5a 0x31741af43ab86f2 0x12dc04784a4897f 0x1a1c33e852d10aa) (w 0x213442a85b509ea 0x133449a86ee899b 0x13e427a82b30df2 0x3a40d042b389fe))) (q (q (w 0x111c159805c899b 0x21341c388550b6a 0x214c2fb86990066 0x19bc58842b3875e) (w 0x127a1c3c0e9095a 0x1c8c1c387ef0caa 0x15444ec8ad8888f 0x255224fc687094a)) (w 0x1fbc17981811322 0x2124642844705de 0x214c02e84f50566 0x2b3875e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,8121024599),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,29138400387077),(21,72845455396146612939227281),(22,126458937974886),(23,2040039),(25,15504023720),(26,87),(27,8892375605649576943782),(29,8265145765950108827744),(30,13691822245),(31,29139205799955),(36,9371765736943194521694),(39,1026907036569444452),(40,126454307012629),(41,69520577224711166858862737),(42,136355549347945),(43,5192928280498714375092290679185553),(44,9408956492909435781240),(45,9076694405056833142919),(46,125908846706782),(47,633902378212016725990982746327),(55,1148541614736203933),(56,990879889488748561),(57,7181353014),(60,8301755495431273545780),(64,72845898136035275568423069),(65,3557064723),(66,6510329885),(71,896308692944486497),(73,1966243),(74,69826572115985),(75,1026944425064693846),(76,62126098341920),(78,50779570405773086974263382),(79,21103786607842453527155179008228253740),(80,77380661402831324217827543),(81,3911164657771558895622),(84,1121531562716569816),(90,144297005627761386033050434917945397387270),(92,11275272294),(94,459414994439020564),(95,69826572435503),(96,15436791910),(97,4685941425712012869679),(98,14647012062340917231639),(99,345767763420896643920314199892274473918470),(100,10470162465),(101,14647174191927301029892),(102,477434891244855325),(104,14942159954874275610630),(106,633902378359595188228338614447),(107,9445863501752281194665),(108,6174449683),(109,140752723869884),(115,609133602644171260937963700244),(118,1080950232232017972),(119,86321663090740),(120,130302598029444),(121,6510231629),(122,81923415244853),(125,1157562007861657751),(127,122106193763037307189280812),(129,77380661402831872966623394),(130,125355600846953),(132,9408961005855448875196),(135,572008835024666671),(138,5172618633494152180603390147264674),(139,131956228079773),(148,1148550410560356404),(149,29140078297108),(153,3911164660521277587476),(154,65799361919845607571264806948335730732),(155,8191345281056015605917),(156,136904298946775),(158,1152978136234229813),(159,6174449700),(160,31435797858564309906595860),(161,8121098327),(162,1026943868463816800),(163,16644751480),(165,1751936540138848260),(167,17047404670),(168,14362574876),(169,15034138720),(170,529876724378343606335429861429),(171,553977392339886100),(173,5192893613643884288457756852420768),(175,16711491636),(176,9445881520549575532763),(177,3173137251242355195924),(178,8228238752157111845004),(180,9408879927867479441540),(181,8032148673972105543246179513851957),(182,4685981958661636489263),(183,483381),(186,21103786620225480697436294949458362421),(187,30225580708310576799989764),(189,2576145827361938052366357232189506),(191,57179973910533),(199,62128917037073),(204,32040223843353881234153476),(205,3689659592256612614150),(206,9003056068993060470933),(207,1004372544080191591),(208,50581561843732),(212,17114095737),(214,171521090464356159440531071550533581504578),(217,1315079681447600132),(218,1315106069726666756),(219,508966138500735024),(222,92919806599220),(223,125905424130100),(225,1031444175261311109),(226,125905155432500),(227,609133602681357466565870018613),(228,8892299031258617290857),(229,68917073509559741122248756),(233,1324087980348203014),(234,1324114368627269638),(235,88859885128368867582066694),(236,3691151367),(238,30527812149698488684322820),(241,1148543813826183264),(243,968387183273902237),(244,1080995317242536140),(245,6778806325),(246,1126032413094551604),(247,9408947489558740271319),(248,2576145826152753955805151369797664),(249,262463237744553761984567476242),(250,596744227432795107416444420241),(253,314470926044055363618095931412),(254,172883715394664809134959159140970698211394),(258,14905541230839514701856),(260,8302025743848468381841),(261,192968720031750),(262,1182081070102560496487346411435265650738823174),(266,1472713363241877508),(267,1013428124598132799),(269,6510190624),(271,32040297616812779986280454),(272,102266259734690),(278,8707750515283405938852),(282,1004424227368566952),(283,5192928282312693481400386387943586),(284,32039412254174128237494276),(285,77379554481080115515334801),(286,77379960331966627763953717),(287,1130533264211607716),(288,1153061708849963191),(289,15436669071),(295,434193),(296,571993588077150684661041627190),(297,61026586763311),(298,1153054011127726268),(299,32040260813413118392713220),(300,136904230830134),(301,53330475065376),(302,16711606324),(303,1153042457866051637),(305,3911124117678197219360),(306,66497856775238581174181940),(307,572023680042459191),(308,7047444454062500708488),(310,38387859393793699971702821),(311,140204444410039),(313,118208775512117),(315,110016382124033657522389012),(317,3557138461),(324,837769598262722613),(326,1026906483658760242),(327,6510067760),(332,9076838533990616522902),(333,77380661380294081472905373),(334,1315106070867517444),(335,3959857172),(336,12550823988),(337,77078024051995803492040790),(338,75264524673638462685315217),(340,9002857882567748780084),(341,16712114228),(342,38387305779775916644384774),(343,9408920467961378693326),(345,1031445275376681087),(349,2007092),(350,477437092348272660),(351,9076897086833690337458),(352,16443547700),(353,12282306612),(355,279805884492008677734298812444),(356,57180980633668),(360,69825297104947),(361,131956026753228),(362,131951194325124),(363,7248601189),(365,131951865233429),(366,851282595698409525),(367,9408961008054405136546),(369,2576170584953502769928000296812610),(370,12215189557),(371,77380661380305079072579744),(373,1126029663980191923),(375,12684861492),(377,11275567125),(378,1819524075560099884),(379,2150183024433192951147304811921412),(380,1153058958325555252),(381,30240126795781),(382,103915527094324),(383,118208037281844),(385,74962403673984079022424116),(387,9445723861022412013620),(388,68010268698602297154052241),(389,131404324462644),(390,8560329705974398378119),(394,66497340320450462621081748),(398,10847144912743133528070),(399,32038784983802034472189980),(400,1153058958661099572),(401,756691059061342260),(402,1013431426556215382),(403,6174572597),(404,59380608049244),(405,1148550411499839540),(407,140752186482740),(414,69825297080375),(416,9408852910117939150934),(417,544997684701659233),(418,633902378359595186575514108066),(420,17614360195764928077450771906454282244),(421,1085494519158989007),(424,67103315912816914985099409),(429,8892344043614653022260),(434,80273342496835),(435,508967238012223533),(438,213861857525859),(439,9408659185504235192348),(440,896305396087570564),(441,950348591616016516),(442,124804368744580),(445,222655533981702),(446,314470926044064370817350688821),(449,8523726907),(451,1153054011126358045),(452,55528894136325),(453,77379554197291759359787061),(454,13691822212),(455,15302434948),(457,18777495625972829368648547076319756316),(459,123151745196053),(460,15369535651),(462,596755109167299845010134155316),(463,140203236532431),(464,12027736550504854511622),(466,10469416981),(467,1099010815733571805),(469,57181114835014),(470,126457663250566),(472,9445881518899704029391),(473,62126568210477),(475,57729863548937),(481,1491011),(483,31435797858564309906620436),(484,1130525566757953671),(485,1567305453124837404),(486,1080943081916432416),(487,8855256896282189799444),(488,66527634972742),(489,15053020595190753755202),(491,923326993851793540),(492,1040457421158686772),(493,1335317),(494,932334193106534532),(495,9408623198495906701364),(496,27808466988384412825075716),(497,986377388634980484),(498,9445818454207444041780),(499,119860593524899),(503,4685981958661636407358),(505,9150593988936689303702),(507,77380144830940816575168676),(510,1153054009516597309),(511,131948911960085),(513,89618654371945),(515,1144046262788145343),(516,34088887181333),(517,2292184663457042560691373179519020),(521,32040113293504824629190688),(524,4169459613797343174701),(526,14905478176593488027680),(527,163857),(528,10810269458237556883522),(530,77380661402825276567863348),(532,7637744768020833730696),(533,1148550411634098228),(535,77380476926354792108580965),(536,1148548762367148222),(537,1004372543476129854),(538,77078097897519442973646900),(543,123314603042287727034376258),(552,9445818456959444689053),(562,508967238012370989),(563,1153061708313092311),(565,77380661308242536896782496),(568,10773348928149528936452),(569,30240126902292),(572,77682560721752317327098006),(573,140204444451004),(582,633902378212012227889651269789),(583,1080963974248079414),(584,633902378212012227884685172845),(585,4888645092304447207052646332776500),(586,125355265302633),(587,15089756444153048276996),(588,9003074085041039228981),(589,5172633488774734339694668291522717),(591,42540387359063845367267926364443574487),(593,262472306053458114634320543810),(595,999917878962077846),(598,3557179421),(601,118478567704415437069074500),(607,4161118240),(608,6376087572),(610,619043772234762986199288619041),(611,161085232005129),(613,569503197641680695690602692654),(614,50581561843741),(615,140204444328124),(616,572019281996029999),(619,980486898419940576772554489885),(623,53331481591837),(630,76774980719650129333895310),(635,1842034377115516977),(638,80273342496881),(640,9408884439714383716527),(644,311992929939422362203222278210),(664,4563836957),(671,6509994006),(672,1130507972356915350),(678,554003234286264358),(690,15436906723),(700,1062977070777794724),(703,1823994134176776196),(705,33551491892913852274630695),(713,77078097829964899612377245),(714,18777495633400469678147806670021476400),(716,53331817111572),(717,136349911810069),(722,1148538315932745878),(749,4021840609816753848364),(753,6174179333),(754,4169432579004164341805),(755,57181383393316),(756,6509994013),(761,1639371844329504812),(771,1153046313942114478),(772,1085491219684106385),(773,1108003716772913215),(776,279808000370424893023302664236),(777,1153045214363582624),(788,140203907539151),(795,42207857213995476752897974104795234439),(796,1787965339641053204),(801,3837377681476049936437),(809,1013423728363749521),(810,1085491220153868433),(824,1148552061572841645),(832,140204444582108),(857,139648446742549),(867,123155772080149),(876,9445881502405955821775),(877,67102135271651103980306574),(886,140753327849660),(888,4026966066),(891,968378385771675814),(897,9445656305929161031837),(902,126459139006569),(916,53332622442525),(917,69827176570927),(918,1769950938648330244),(919,1787965337157812228),(920,12684025909),(921,1751958533056086060),(922,1769972931565568044),(923,3318039),(924,1842008532686258180),(925,66527232049160),(926,9224471036123892121773),(927,25994340335139282386731012),(928,262470492037476332793191841836),(932,1144039658134380631),(934,3252517),(936,3350821),(937,3186983),(939,3252519),(940,1153045214564909213),(941,224854557237254),(943,14352044320389790793794),(944,1783483730447679532),(945,14499618272979467206722),(946,1819512527466643500),(951,14794766178158820032578),(952,14942340130748496445506),(953,8191322747111268819079),(954,508963937866588197),(955,1787965339506745350),(957,3252551),(958,3285319),(959,3318087),(961,8892344075504718569632),(962,119860593524904),(963,14610298737421724516418),(964,4563894325),(965,4161241117),(966,1753251),(967,152464114761132892237933292391890264653832),(968,3318097),(969,981897982156128310),(970,3318109),(972,262472305979671133941301526556),(973,3318111),(974,549700692219197857197966205078),(975,77380144830929270763659426),(977,1144000075715584093),(979,80273342496875),(980,92368775725188),(982,1026900988382969956),(983,1143994578694602878),(987,2990429),(989,633896635260858618457680486550),(991,67102135271651103778979985),(993,819735405523927094),(994,1035908187637710950),(995,1008886589873487968),(997,657604719426961424),(999,277318517883936931955645480969),(1000,83021651173429),(1004,2150098844208105591415719610859524),(1008,2150192940648704214791291052507140),(1009,90713400713236),(1013,77078023934881868591374484),(1014,9371959419221404950654),(1019,1117012568181407864),(1025,508963938873499696),(1029,62128917159968),(1031,441403896880578610),(1035,4169459613796068098093),(1037,2292174748450272631196984434417670),(1038,77380661380308927966355488),(1039,9445746396616225054880),(1041,572019282331631663),(1044,1842030525804879918),(1045,136904298913949),(1047,1076479072627450006),(1048,55528894382125),(1050,9445723814838695133237),(1051,6510051376),(1053,1085495068646285488),(1064,7583809553),(1070,1076465326986903709),(1076,17114603703),(1081,32989040254996),(1087,140202833797310),(1092,34088551882759),(1096,136349911810081),(1099,59380608065637),(1100,6376087620),(1102,139653278580805),(1104,262472305868954640701353852948),(1106,1116972980930379896),(1108,1144039658134380649),(1113,2576121063724932449364843182899244),(1126,1148550411634614491),(1131,55528894341140),(1136,2150170650171398972044576559562772),(1138,3837377684226439749664),(1145,3557031941),(1146,69825297276990),(1147,1026920778719633462),(1148,4026982453),(1149,77380661380303427321823394),(1150,3557031958),(1152,9445881521099599618236),(1153,572024230469492798),(1154,1148522920622260345),(1155,9445818460806594298001),(1156,131948576833633),(1158,631425288912419899384035377314),(1159,34088551882774),(1160,9187577559522687508649),(1162,9408839395470833500310),(1164,1035913684323213340),(1166,495453140528439366),(1168,1107986124787589149),(1169,136349106503689),(1170,1121528813937426647),(1171,140204444549336),(1172,69827176546359),(1173,1085495068914892996),(1175,544997684701659216),(1176,70126220757660545743331415),(1178,12684369982),(1179,74357830281905344559308966),(1180,69827176415287),(1182,1148552060499361980),(1183,1819512527667970077),(1184,30240126828564),(1186,572019281996005438),(1187,140752254034108),(1188,1153054010523623612),(1189,1153054009516851357),(1191,477432143270805510),(1192,69825498669118),(1197,15302574180),(1198,15302434981),(1200,53198639728292136364343429),(1202,69822679744544),(1203,69822679760934),(1204,74357940935341591244529842),(1205,1753256),(1206,62128917299232),(1207,279807395833728110513388732462),(1210,69825297047590),(1211,508966138500743185),(1212,34088551882790),(1213,1153061708850118878),(1214,1842008535169499144),(1215,1319612968828518444),(1217,32989040255012),(1219,6778749010),(1220,1144046255203950684),(1221,14698602653),(1223,69822679785510),(1224,1085491220154384529),(1227,103915527094429),(1228,224854557515808),(1229,486445941139406916),(1231,9003056068993060020293),(1232,69521425950599287018021011),(1233,53331817308189),(1235,77380440041904638860722390),(1237,9445881521099734106327),(1240,62128917282848),(1241,7584096348),(1243,9445818464106941382829),(1246,6510067772),(1249,1121528813736173783),(1250,7584096350),(1251,69826572460119),(1252,30240126844950),(1253,6778748948),(1257,6778748981),(1259,50581091942420),(1265,125356539945014),(1267,819740900598718518),(1268,77380661335271281821761693),(1269,1044961022799618212),(1270,9999974468),(1271,1112515566226948150),(1272,3691421732),(1274,131952670416988),(1275,6510313489),(1277,66528037576771),(1278,1080989262411431956),(1280,554002134774620228),(1282,6510313552),(1284,53330877587476),(1285,140203907670206),(1287,8117351107838344331409),(1290,4169459613797343289405),(1291,6510329936),(1292,6936818032816577216652),(1293,14831984737),(1294,131956227768417),(1296,436900845532217353),(1300,74357129229057803918368918),(1301,544996034964398118),(1303,572008833816616993),(1304,1153054011127783612),(1306,74357719601440902302318798),(1307,7583793169),(1309,72845455256526777952116878),(1312,594278926303732231058777817224),(1313,9187564047075007660208),(1314,544994935452770372),(1315,999887088206897294),(1318,100066027552789),(1322,32947139749148716095815684),(1323,262472305979639610393311592476),(1324,9445881521099733999806),(1325,77380144817425069285744660),(1326,3691249671),(1327,314470321470415540720478142508),(1328,544992186538844167),(1330,50583038468167),(1333,77380144799408473029337248),(1335,7181500517),(1336,262472306053440095837630251028),(1337,1153058959735431356),(1338,8560329707622524969126),(1340,73753035317191151377784965),(1341,131956831748201),(1343,30830781591473530024927238),(1346,495453140528439334),(1348,4686017992406793510960),(1349,32039854985043497655394336),(1351,119861130412236),(1352,633902378211998707192077582498),(1355,999917328870719671),(1356,1153055660864856252),(1358,140203706294487),(1359,131400163344446),(1360,279806488954909476201370763292),(1361,14905478176593353826336),(1362,6493974569610130817105),(1363,9150598490336890331256),(1364,3911083585281550499844),(1365,218257487446025),(1366,508963939007627272),(1369,37387422310420),(1371,1787965339640979460),(1373,4685972948162437439538),(1374,68010268414839232853581966),(1375,17046528094),(1376,62129588469808),(1378,57180846399558),(1380,122105677222650005162295325),(1381,4161200147),(1382,6510305348),(1384,69825498669088),(1385,140754602877118),(1386,1153061707239317694),(1390,9003056068993060839629),(1391,1080933736537448515),(1393,69822679752751),(1396,2292174757518618429041630098505756),(1400,441397847553171511),(1401,9408965508355497582782),(1402,1117010915222388856),(1403,69827176046639),(1404,41543324370502047781942136711228326033),(1406,33853944744784538091667500),(1407,33853944758301934177763377),(1410,144297005627753966856365528737456354197524),(1414,32038969469258819210313750),(1415,468430992672219143),(1420,140754602877111),(1421,77077913376038260135559344),(1423,270245116848013317),(1424,468429892825489444),(1425,262470492037476332790708486148),(1427,32038969464750270773895174),(1428,8523595835),(1429,3837377684776262672452),(1431,12684083232),(1432,75264524615086170844102863),(1434,572024229395554336),(1435,1004420926618452022),(1436,108312969494662),(1437,57181114761233),(1440,4161183773),(1442,972895727079120967),(1444,57181383303245),(1445,572024229395554366),(1446,58830852235332),(1447,69826370846779),(1448,1148553161084772559),(1453,77077507489113046001041542),(1454,279806487847933670800211755014),(1455,131951059927073),(1456,72844717400281775747604625),(1458,125351036895284),(1459,981902380337037398),(1461,6174761028),(1462,1117014217448464504),(1463,73753182850582757642616989),(1464,572019281593229374),(1466,1085491220020060320),(1468,53332488609824),(1470,9408884439714182652111),(1471,29140346839060),(1472,5172633493308612027649046307143830),(1473,122408425186410819356295234),(1474,119688342092277903713206338),(1477,16442654820),(1478,3837386691972967055367),(1479,53332622442513),(1484,1080995317645164735),(1485,77380661375804228358561998),(1488,20937491109218890395170024601080578080),(1489,7674638264415596716172),(1491,74962403908208647068156092),(1492,6493974569610130817159),(1493,9408961008055680303320),(1495,468427692862636064),(1497,77379997225459182223335584),(1498,77380144848943670346776751),(1499,16644489269),(1500,98531291680774055686422596),(1501,3911124117678197047316),(1502,3837386691975785865248),(1503,468430992672677956),(1505,56628540227631),(1506,609133602681357481412095959123),(1507,17614360195764928077450771906454241284),(1508,572010483016982557),(1511,7674638256168252850309),(1513,88255422209552704338296836),(1516,6510329873),(1519,1153058959735431388),(1521,1067410293070250052),(1523,62129319985231),(1525,126455112474729),(1527,15053020599040051101762),(1533,33853944744784538091667493),(1534,1008927827197288604),(1535,140204444467390),(1536,57181383442468),(1537,62129386848273),(1539,6778667028),(1540,999917878962077875),(1541,32039153918684608174850087),(1543,1819512527802261548),(1545,548917),(1546,4686022491057880162372),(1547,1946337300),(1548,53330475188253),(1549,69825498677327),(1550,6509740052),(1551,549493036112338997),(1552,21103969149531908964992448138494132228),(1553,9445881516150320775343),(1554,8892344075504718184593),(1556,7305658333200229924999),(1557,9445881521099398504670),(1558,68010010110873807918456887),(1559,3691421725),(1560,123709756727450),(1563,1153061708514320574),(1564,3579082697410034696204),(1565,14362787894),(1566,1315079681447600149),(1568,140203907539119),(1570,2147647505),(1571,69825498415159),(1574,69823015346208),(1577,3984965149812410785837),(1578,999917878962151559),(1580,1085495068914892964),(1583,7674638256168252833927),(1585,633902378359608698477062373582),(1586,9076798001593970188423),(1587,74962477623119650682978439),(1588,69822679760918),(1590,69824827285557),(1591,62129789796369),(1593,72845344589573134576918664),(1595,9408961005855918506158),(1596,1108005919353659542),(1597,262463237892195274617109348374),(1599,77380661402833522704220322),(1600,69826370789398),(1602,1085493419378966716),(1604,140203907653852),(1605,1148555359906676919),(1607,1126034063100444765),(1609,140203907653820),(1612,1148533915738488982),(1614,1613965),(1616,495453140528062471),(1618,6174179347),(1624,1842008535035191302),(1625,131956831363177),(1626,77380476926372390133678242),(1628,10000048210),(1629,131957436235919),(1631,6912925718),(1638,1153058958929928349),(1639,33539064520742),(1640,9445764411011915595933),(1641,70126220964835477874401430),(1645,508963939276308557),(1649,131956697145449),(1652,1148555359436914863),(1653,110016382124033657992216644),(1655,9224471044921327321245),(1658,508963937866604583),(1660,9408695262138332397718),(1661,180241),(1663,572017629976780822),(1664,45085144285189),(1665,1639370194458222636),(1666,1026942217787015196),(1667,544991085618315332),(1670,1837537925454864445),(1671,69826370822199),(1674,30830043577577798159613956),(1678,32038674285319895036256262),(1680,1153061708849864894),(1681,508967238012510256),(1682,53331682918429),(1683,1008926177124515936),(1691,549710667369995814319500083332),(1692,4686022496006420889679),(1705,72846230253998042341875732),(1708,1071983720276615337),(1716,3556950024),(1717,1153055659791179964),(1722,144296838723706290810587421937615167987716),(1723,262463237744594295481530769412),(1725,69825498636343),(1732,6778486837),(1734,1819482839713095684),(1739,1148544913673797807),(1747,77380403053827703919214752),(1748,6778429469),(1749,596757225156310956348273868950),(1751,1035947774888738918),(1753,631421661618267547455279857692),(1754,1117024664285020265),(1755,8855464099249048592480),(1759,8560329707621518287023),(1760,628947897750361596845895303334),(1761,140200551743650),(1764,1315106070464995332),(1765,1819512527668027438),(1767,1085495068914647204),(1769,468430992873914404),(1771,1085469776657326242),(1776,6494042131851214160008),(1779,77380255551932705595998365),(1783,123155772080161),(1785,1148552060499099805),(1787,136905372770492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92657b82490a99 0xebe20884191005 0x12a20fac19103e9 0x142207dc6a301f6) (w 0x27d2208c4d509b6 0x104415988571912 0x122c02e8843109e 0x15744cf44118566)) (q (w 0x17545f382c90c92 0x322416f885314f6 0x213427a880d0d32 0x106c15988570066) (w 0x78c208843b00ba 0xce4b582b310ae 0x4840938043129d 0x103442782f30302))) (q (q (w 0x134c27584e50f0a 0x253a02ec7ef0066 0x213c06783230082 0x11dc08684ae83c7) (w 0x13bc02e410d8d62 0xde4210405d8066 0xace01481b508da 0x39409f84850912)) (q (w 0x214c50d8032827f 0x174424832b0647 0x17dc06a82fc8657 0x112c429871514e6) (w 0x1fbc0c3853b0872 0xcc269880d0656 0x1aa4364805d1092 0x682195c035108e)))) (q (q (q (w 0x2872208c0e90632 0x13a427887850c52 0x134c19584110fde 0x211c02e88490066) (w 0xe0c265432b806a 0xbc426860f09a2 0x13a42788785081a 0x215c02e88490066)) (q (w 0x8a409f44118656 0x2134307892f1a46 0x134c2b38843109e 0xcac42b844b0066) (w 0x212442a863f00aa 0x3ac10a413f80ba 0x2ab45dc846f008e 0xde407983ab0912))) (q (q (w 0x181454c42158896 0x1e7454b8727132e 0x25e4420811303ca 0x183437c85a7039a) (w 0xe8c356821502f6 0x15409f85810ac6 0x14ec27a817d0822 0x203431f844b0a6a)) (q (w 0x212426985671086 0x1a6401a884700ba 0x1e14206832b10ae 0x15601984e909e2) (w 0x13d401a83f3108d 0x212401984d30a6a 0x214c0e4808f00ba 0x13a4278878500aa))))) (q (q (q (q (w 0x21540198035108e 0x253a09fc05d1092 0x44c09f417b8eee 0x2e140bd88891082) (w 0x1e142068843109e 0xd442384e909e2 0x212401984d30a6a 0x4fe195885700ba)) (q (w 0x161c54b89791081 0x3cc1d584690722 0x14d427a86f9027e 0x212442a81c909a6) (w 0x2134195885700ba 0x1e1402a88530696 0x211c01984e909e2 0x14cc13140f3806a))) (q (q (w 0x4fe221840d109e 0x1494046808f086d 0x3cc21c844d0fa6 0x15442981c90c1a) (w 0x13c43c28035108e 0x212442a803309d2 0x29942c440f380ba 0x4fc37d86650cce)) (q (w 0xe6c072894e827f 0x13c43c2840d109e 0x5ea0f2c4d309d2 0xef42c78b85008a) (w 0x4fc29a81e50756 0x213c42a81c901e6 0x17442484d31086 0x214c1a5884d081a)))) (q (q (q (w 0x13a4278878500aa 0x215c01a88470066 0x9cc0fa40f38656 0xb94072841f0fa6) (w 0x15442980f31bee 0xaca02ac035108e 0x8ac4d184891836 0x1fbc07489d70342)) (q (w 0x159c421884f00aa 0x174424803309a6 0xd8202ac32b10ae 0x61c17a893f15ee) (w 0x4b461c40e9909e 0x199c07482070462 0x1dbc3a3877108de 0x1664236848906f2))) (q (q (w 0xcc2698c1b109e 0xcac42b805d1092 0x60c0a440e99086 0x3062079c207025a) (w 0x1d1c07480f305ea 0x11b41bc876f0ee2 0x213c2cc848908de 0xcc2698c1b1086)) (q (w 0xcac42b805d1092 0x2faa074c7ef05e6 0xaa4604808f0746 0x8d462a87a9038a) (w 0xd442384b705fe 0x1540f182ef0d32 0x17442488551836 0x1e14269832b10ae)))))) (q (q (q (q (q (w 0xcc07484e909e2 0x17419188488067 0x2f2417787ee811f 0x37dc12e830f1082) (w 0x215c02a8033011e 0xce02e88490656 0x15624483eb1775 0x2f1202ec9ed0551)) (q (w 0x23e3078667033e 0x295a074c18d04b5 0x122424380e70796 0x283c07f80cf0f2a) (w 0x44c1a8820f0446 0x213c59480490a2a 0x1bcc09d8843101a 0x14b41bf8c030fa6))) (q (q (w 0xcc42585b909de 0x121a024c84d0d5a 0x3ce24484c10726 0xcc06780e50395) (w 0x6cc0128c0681ff 0x15b42b9866b03d6 0x212404e8048825b 0x122c5b58acd0976)) (q (w 0xcc42585b906fe 0x2fc14784a2827f 0x17b44b7833b04ea 0x208c4bf812c817f) (w 0x1cea05fc5b9017e 0x1574263859d0722 0x12ca096c56d025a 0x17b4320817b8ec6)))) (q (q (q (w 0x183442686ad025a 0x1b141c183351206 0x122c421884f017e 0x2fe019884b0b72) (w 0x1944096c44b1541 0x16e42f782790652 0xd5c5d78848830f 0x1c04327809d0092)) (q (w 0x2fc30a843d0592 0x122c09d813f030e 0x18fc35a85d706fe 0x210c019884b0b72) (w 0x286c4244049909e 0xbbc15d8cef0dde 0x2ebc1ac864e813b 0xee452a8ab3082e))) (q (q (w 0x2fe07285b90896 0x2a7443f885d0dd9 0x2fa09dc4ef0e2e 0x16e422583b9008e) (w 0x4fe0758388817f 0x4ec4248aad017e 0x213c2f586c9013a 0x212c2dc837f101a)) (q (w 0x12602488570066 0xdfc02481eb0ad9 0x276019884b0b72 0x27417782bb0605) (w 0x19ac0d58c07019e 0x1ad4024856d0ae6 0xcc42585b906fe 0x1a1c35e80fa8093))))) (q (q (q (q (w 0x134c27a86ed0dde 0x15b42f589b30a72 0xdfc225818d05de 0x212c426855f0b72) (w 0x2154019802f0556 0x12c4054409d8092 0x1a8c04e8849017f 0xcc31f802f0ba6)) (q (w 0x2fa04ec04910aa 0x18fc01785d30d46 0x2fe02488550066 0x213c42b80e503f5) (w 0x3ee019884b1086 0x212407d826f05c9 0x12442a809d017e 0x40c4cb86708093))) (q (q (w 0x40a04ec6a91882 0x1c54354880d065a 0x79a05fc04910a6 0x1c5431480bf1296) (w 0x52a05fc04910a6 0xeac3a583bf008e 0x11bc57e81b31692 0x261c1198025804a)) (q (w 0x2b344cd8c1b0bce 0x1d4461e857281f7 0x4ee26d8bef15fa 0x1b043328be30ddd) (w 0x67e1198c52830f 0x1d7c09d87b304ed 0x134c26d8187182a 0xaec0cf830f159a)))) (q (q (q (w 0x4ec07d84888277 0x2bf43328c1481f7 0x15b209dc5730ae2 0x199c3358c1515fa) (w 0x136c09d82b1090e 0x2b340cf80fb0c86 0x19940fe8bb881f7 0x1d8c44b856d0ef2)) (q (w 0x261a09dc4db15fa 0x266c60d8489004a 0x61c60a4025959a 0x2b3401284d30276) (w 0x7f40bd40258576 0x199426d813b982a 0x2b3444b856d0652 0x96117802482f7))) (q (q (w 0x179c59086650275 0x5ec01285711ba6 0x2b3407d878905de 0x122c421884f020a) (w 0x124019884b06fe 0x3002012c0bf10ae 0xcc42585af0abe 0x9442a802f109a)) (q (w 0x134c344805c817f 0x225c2f586ed0dd2 0x214c38f837f05de 0x212c2d786930092) (w 0x2154017884d0066 0x212a07dc1ab004a 0x214c38f8033027a 0x2fc07d802f109a))))))) (q (q (q (q (q (q (w 0xcc425804906fe 0x1e22012c02510aa 0x212c1bf83f50c86 0x32c460340bf8066) (w 0x11c5dc866b0f02 0xee41df88970ada 0x122c42180bf1692 0xf04019884b06fe)) (q (w 0x12bc16c82e8817f 0x1e1431385110b4e 0x36c19783e50d0e 0x13bc19082ef0722) (w 0x21545a48d070e46 0xdfc406802f0d5a 0x12442980331096 0x36e1f480251092))) (q (q (w 0x179c07dc1ab06b5 0xdfc52283f503c6 0x12442980331096 0x4ee1e080251092) (w 0x12c43c2819314d5 0x4ec42a87250272 0x214c05f80db109a 0xfa401288490092)) (q (w 0x4142d780b8817f 0x2fc05cc0331096 0x64c228815a817f 0x12442987250a2a) (w 0x9442484b10272 0x38c1bd8d8c81b7 0x33ec20f8a61020b 0x474236878e8277)))) (q (q (q (w 0x298408283c7090e 0x4162af8bbf1ba6 0x121c09180210fc1 0x1f4c0cb810501fe) (w 0x124421884f0276 0x157c05f80251092 0x291405c8dd3045e 0x212c06d885506fe)) (q (w 0x1f8424340db8066 0x213c06d80e5027e 0x157c05f837f1086 0x36e05c80331096) (w 0x401083a10e75 0x1d8c3a8877917a6 0x19ac600846d07a6 0xefc207873a81ff))) (q (q (w 0x41401081dc820b 0x30042b6822f01fe 0x122c421884f0cd6 0x2fc019884b06fe) (w 0x36c426802f10aa 0x3ec42940bf8172 0x33c01288490092 0xcc42580bf180e)) (q (w 0x1c8c17786ec81b7 0x134c06d85730bd6 0x212c1bf80bf0906 0x212402488530066) (w 0xe2a05fc0b9004a 0x212c1bf80bf0e46 0x212402488530066 0x964b580b9004a))))) (q (q (q (q (w 0x1a4c5cd8bfd05bd 0x1a8c01787130142 0x28606f81408093 0xdfc05c80bf8a62) (w 0x1fbc019884b1086 0x10341694025804a 0x134c27584e5129e 0x2e627589488067)) (q (w 0x190c5a68b2b04ad 0x36e1bf81eb0362 0x3ee3fb802f1b5d 0x3fe34989110049) (w 0x1bb209dca6f1195 0xab20a0c4eb1766 0xce40c08a5d1596 0x24e427a875882b7))) (q (q (w 0x13bc6f98187029e 0xf0c1bf80a102a2 0x12d416285bb0576 0x6c60af895b028e) (w 0x33c54786cb15f1 0x185427a80f30612 0x8240c386fd1272 0x1f6c0a8819509de)) (q (w 0xf0c25a80950142 0xce42dd82bb0a5a 0x22d44588147058a 0x53c01a895b06fe) (w 0x6c439087170e46 0x34607c80d081e7 0x308c45a8aa316ba 0xce445c87170a36)))) (q (q (q (w 0x91c52e835f0662 0x20843fc82fd0302 0xb141e180351162 0x3ce07982ef061e) (w 0x1c84060837f0279 0x3cc4ad8147005e 0x27c45df80da827b 0x157c5c6837f1b12)) (q (w 0x3cc2dd80db8526 0x1cea0d8c13d12b6 0x87a026c045009a 0x5ac0a741b39112) (w 0x1c8c38b80cb116a 0x39409f883503b2 0x22c4149852d06fe 0x16ec18c87f909de))) (q (q (w 0x4f44ad81b11b12 0x94065c03501e6 0x40e354810281e7 0x94036806b1149) (w 0x29613880a5027b 0x240a09fc2c30049 0x920b5c60f0a9a 0x173401241b18376)) (q (w 0x7260ef80248377 0xefc1dc801f092d 0x72e2508cf8803f 0x52e07c80fd0295) (w 0x27246b480450639 0x37243a587530296 0x23e20a5c293008b 0x17dc0af81dd847a)))))) (q (q (q (q (q (w 0x32e38f80250196 0x21d40efc2e10049 0x2adc26b40cb8196 0x49c09084df00ce) (w 0x7960af802483c7 0x1a4c375867d134d 0x942e880cb0e3e 0x23f407e80a283cf)) (q (w 0x13c42748b67081a 0x22c407283190ff2 0x941708875031a 0x79c26980cb1156) (w 0x28e012815f061e 0xc3c0518df71159 0x21d447c815e8147 0x28e051802505c2))) (q (q (w 0x112c16e84910c91 0x1a4c4108a591156 0x83c45a88af0b66 0x1b24384860d0432) (w 0x2ffc084802f18ee 0x1c4c34f8d210146 0x3cc30281dc8197 0x20841a688751b86)) (q (w 0x22aa084c0cb0e26 0x32d426981091366 0x1a4c41080cb069e 0x1c4c36480a3116a) (w 0xdf2065c02502be 0xbc45788871162 0x32c45c80a3116a 0xb8443a410983ca)))) (q (q (q (w 0x426012810903bb 0x94084815503b9 0x28c45a80cb1172 0x28e0f2802f115e) (w 0x207c309823b05a5 0x12d40a987db02a2 0x28c0c681890302 0x113c4bb40cb82fa)) (q (w 0x32e31f80ca8213 0x17dc45685bb04bd 0x28c45b80cb116a 0x16ec1bf817a8197) (w 0x1c5445588ad1172 0x22c445a87230bee 0x17ac05188b7110e 0x19ac65c8af882ab))) (q (q (w 0xdfc298856d0ff2 0x112c574417b915a 0xd64262846d036e 0x3945598489090e) (w 0x17ac44388b10a62 0x5542de86d50dba 0x77605188b70196 0x1d0436184c10dfd)) (q (w 0xd541888317036e 0x920dbc82306b2 0x183406081e79ab2 0x21cc43a864b1512) (w 0x7d605188b70b7a 0xd5c13c88e105a1 0x19a414a8d3903ea 0x22e441181b7056a))))) (q (q (q (q (w 0x22dc2de88871162 0x22aa0dbc3790146 0x5ec0db8717031a 0x18fc2de81090fb6) (w 0x1b5405188b702aa 0x17ac06586dd0dc2 0x32e07281dd02fa 0x2dd45b3845b1b4d)) (q (w 0x28c3918bdf0d96 0xe1c31682fc82ab 0x11541b182710cbe 0x208427783250ff2) (w 0x55418787230bee 0xac26682fc82f7 0x1fe422a81850fb6 0x134c27784eb064a))) (q (q (w 0xc3c410817b02aa 0x211c0d0839c8057 0x134c187882101be 0xac0a687f9064a) (w 0x375c41d8b668057 0x1b3442380d70b9a 0x20840158bdf0d96 0x2a7c32f402b8e46)) (q (w 0xc9406b8024829b 0x1c8c0158c8514e6 0x35e2e380248057 0x920aac1bd0049) (w 0x784012417b8b9e 0x6de0df8024830b 0x2d3a0dec1db0049 0x149401d41db85da)))) (q (q (q (w 0x1b2435489aa8077 0x78601588ac83bb 0x7d62de85bb116a 0xd7c13d824b0fb1) (w 0x49c09083630086 0x2d9a0fdc0dd0632 0x236a0fec4c9080a 0x37ba103c5b30b7a)) (q (w 0xd43ed4209831a 0x8660c687dc842b 0x2a5a114c3c50a09 0x1c8c05c422f8a2a) (w 0x8c636489008173 0x6344b685eb0359 0xf0c15d82ef174e 0x112c296863f10fa))) (q (q (w 0x6b644185bd000e 0x106c13a837f0815 0x14241888803175e 0x14e4095816303e2) (w 0x394003844b031a 0x19c61042338b7a 0x121c556866700c6 0xf0c11942358b7a)) (q (w 0x8ee26a84db10fa 0xddc4f183d90049 0x1e1c43d877b1772 0xf0c1a186150c1e) (w 0x16f4003844b10fa 0x175212dc4d509b6 0x15d40df81c504a2 0x1a141bb89e3047e)))))))) (q (q (q (q (q (q (q (w 0x6fe15d86ef0d0e 0x18fc0df85eb04b5 0x220c2de800710ea 0x2ebc59141bf89a6) (w 0x8d40318067023e 0x6b417f81bf155a 0x136c26a823b05de 0x12dc4d984d313ce)) (q (w 0x21d4296887d0786 0x47e44185bd000e 0x6b627884e90f25 0xb520dfc5cd1255) (w 0x6ec59c837518b2 0x920e2c38f05aa 0x174401242358406 0x6a11fc9250477))) (q (q (w 0x17ac0a642518caa 0x1f2c2b684610516 0x301c20f86670cd6 0x1c8c10b83db06fe) (w 0x6a43d7849505aa 0x6a60e283990f5a 0x2ef410bca5505ad 0x80c2e387c50abe)) (q (w 0x10c03080670516 0x107c09081270f96 0x12540d281a305aa 0x1e9c0d487c7031a) (w 0x7141cc87ad004a 0x136c4e541a387b6 0x23f41888ab7026a 0x23cc305887312a2)))) (q (q (q (w 0xa4c15b81af031a 0x1b9c27882dc826b 0x18a41f385fd099e 0xf6c09a883d0d92) (w 0xafc0af87c30f8e 0x1a4c35182e11222 0xb540d188390e3e 0x8441b283750f4e)) (q (w 0xe643d6821d034e 0x4d63c68025038a 0xb542fb87e30af9 0x1eba0afc1c506ea) (w 0x3dc29f41a38252 0x57c06d87ac834b 0x1ac435687c30f8a 0xdc40d284ab0ce6))) (q (q (w 0xf5c1f18a8f06e6 0x12dc072813507ba 0x1eb20afc6b50a5a 0xb542dd8025037e) (w 0x57c0d2c1c506ea 0xd7c158848682bf 0x1ee4607857319d6 0x86c5d7877115fa)) (q (w 0xa4c418837f159a 0xc640c08162834f 0x296c12f87ac8353 0x3940d4801b09de) (w 0x1c8c01a81c506ca 0x6940af87c705aa 0x21cc5e18dca82bf 0x297429f80f90afe))))) (q (q (q (q (w 0x696149818d11e6 0xb8448887c30f8e 0x3ec1b287a7004a 0x57c3fb869305aa) (w 0xf741eb83e3151e 0x7940afc0e5026a 0x5e00b8134835f 0x58209ac5130681)) (q (w 0x149462a41618e36 0x80e3558240837f 0x86201dc5150075 0x1c7417342118312) (w 0x87635383b08433 0xb7a0f7c6a903dd 0xbc63142418d26 0x97634c83a684b7))) (q (q (w 0x2d82131c4771341 0x1aac1a2426f865a 0x9de38b842484e7 0x29fa13dc5bb0651) (w 0x65c02b429586d2 0x17e354805e80af 0x8da124c24d0491 0x24c24642378e2a)) (q (w 0xaae3728492849b 0x18da082c5bb0209 0x38c01140918122 0x38e33e849e8047) (w 0x9204fc36b013d 0xa1c0124285850a 0x6e60dc8024850f 0x92158c5c30049)))) (q (q (q (w 0xa04012428b8516 0x9fe13f80248503 0x920ffc1ff0049 0x1ac012406d80da) (w 0x806100802480d7 0x920fcc1f90049 0x7dc01241c18382 0x7de2d7842e804b)) (q (w 0xfa159c0df0579 0x2bfc244403f81f2 0x2d62d680b5148a 0x11fc23e83851775) (w 0x1f142af8af1016a 0x2d2c27a84af0d5a 0x3dc07e86c51652 0x3a45718b0d063e))) (q (q (w 0xce44b2835f15a2 0xdcc1b884fd031a 0xf5c1ee83e3151e 0x3340af87ad002e) (w 0x6bc45287a706ca 0x2a3c0af82d50346 0x5c1eb83dd07c6 0x7b4156801a816b)) (q (w 0x3dc07e84af0cfa 0xce4565837306e2 0xb5409487af0a2a 0x1f1c3d3836502be) (w 0xf741f18a8f016a 0xd7a00dc01707ae 0x1f2a074c36118f6 0x3a40c4818104a2)))))) (q (q (q (q (q (w 0x1ebc19c85150036 0x1e9c05a87c70252 0x2a3c0af82d506ca 0x5c1eb83dd07c6) (w 0x6c09f87c28037 0x6ec2ba401b82be 0x7141ba801b0bee 0x6e0af82bb05aa)) (q (w 0x2d616081b70af5 0x13e3fe804f0fbd 0x57e0e480d70469 0x2ba0d1c395042d) (w 0x1de03b828500da 0x37418c8b1f03f5 0x10c20e2c181035f 0x15fa0f6c34f0c62))) (q (q (w 0x6820fdc37b194a 0xbc46a421781ca 0x13fc5f7425191c6 0x882156c53b0a72) (w 0xa6a15ec2870502 0x9fc5d1429b8e2a 0xb4618b83b28587 0x180c4f581b116dd)) (q (w 0x12c09142d98d32 0xfe4376404b808e 0x25145a283ee85bb 0x5160a2800685bf) (w 0x9e01480271281 0xa60e482b114e9 0xb72170c06b1751 0x349c2fe8659046e)))) (q (q (q (w 0x209461586230a3a 0x87610e86c90d4e 0x1b9c17e83f901a9 0xaec36485fd0462) (w 0x87606b821c81ab 0x14742338db315a9 0x18fc412829b1a4e 0xb5a118c7fb0c52)) (q (w 0x21cc3bb87b50be6 0x349c1f4894b061e 0xa4c5c688311316 0x222c3fd823110ee) (w 0x22f42af86290c7e 0x22ec6d48153043a 0x1fec3158996843b 0x324c1c381bb046e))) (q (q (w 0x1aa4412821d0bee 0x4c00b421d82a6 0xeb41f9400d801a 0x374c5df8bfa8027) (w 0x24da00bc55f05ae 0x6a118c0d7037a 0x3e00780150032 0x20d200ac4eb09ca)) (q (w 0x66a00cc87913c6 0x19ac07284871596 0x12bc1c88589123a 0xa4c487888901ee) (w 0x20ec01e419b8032 0x1a1415e857518b2 0x3412a8bdf0602 0xf60dd86990bee))))) (q (q (q (q (w 0xa042ae8be30cb5 0x8c606b86270462 0x198a12aca3118b1 0xaf60dd85fb050e) (w 0x188c58d89b71219 0x116c300865e85bb 0x1ec142824485cb 0x6c42bb42e78362)) (q (w 0x2202174c6990c0a 0x47e35a8877023e 0x8ca176c57f0839 0x16c00942f38982) (w 0x322c253868f085a 0x1aac293834d0952 0x1ad425b86c90027 0xbca02dc11f0226))) (q (q (w 0x221c4b6880b01ca 0xd4179c18d116a 0x32cc02d81531212 0x11c202dc11f027e) (w 0x1c43a42f58cda 0xc0e27b83d28603 0xefa184c2270bc9 0x121c010846d025a)) (q (w 0x3ac01389410912 0x2cba010c2c50786 0x17ac2ed8ba70666 0x106c1d7837f0c92) (w 0x12ec2698509175e 0x86c4b680990a76 0x1c16283c30d6a 0xa146e140eb8896)))) (q (q (q (w 0x183463787dc863b 0x14ec25d82328647 0xb141e1844b12da 0x3e439742338436) (w 0x23f45e1812b0ec2 0xffc0b78a5d05f6 0xb141e1823311b2 0x32cc484818d0526)) (q (w 0xf0c56582ec8467 0x8cc02d42ed858a 0x36c01082f68467 0x12b45e188f902de) (w 0x22fc45e88c3072e 0x16c65982930466 0x1bcc15d80ea8467 0x32cc02d89090466))) (q (q (w 0x2e040298dc285ef 0x149c3548093094e 0xa440aa82a8864b 0x44416580ed0036) (w 0xc92194c2ff01ee 0xc761948b81063a 0x107a17bc18d05ed 0xf343f28b3b0902)) (q (w 0x7a4053432b831a 0x6c03087eb00ea 0x3dc088812501da 0x1b243888b811976) (w 0xbfc17786a90576 0x129a092c1910a4e 0x370c194828500a6 0xcac0c881250662))))))) (q (q (q (q (q (q (w 0x63440282ef0a4e 0xbdc45a82bb019a 0x1ad425b83c30126 0x16c16289090466) (w 0x305a0f4ccb3000e 0xf0c3fd86c71036 0xc8a17bc8bf058a 0x230c6598711024a)) (q (w 0x49636485270d52 0x1f7413881910649 0xcc442883610652 0x1b2415d82ef024a) (w 0xf2400d41259186 0x26409282f68647 0x1c45588c314ba 0x1b405341259966))) (q (q (w 0x6c21c80a780ea 0x183465d81110c9e 0xcc41ab87111702 0xc74293817d0d52) (w 0x24c36482bb05de 0xbfc293817d0d52 0x22ac09282090422 0x8cc0f488c3000e)) (q (w 0x1ad4659805b096e 0x496566801680b7 0x6b4644887913c6 0x6b631f887b0fe6) (w 0x7a638a81bb1039 0x3a092c37f0249 0x2c640d64209986e 0x3c1f486290e2a)))) (q (q (q (w 0x6b6609862903de 0xa6c1a682030411 0x1c540d68c3b02a2 0xff447c41ad801a) (w 0x4ec0d387fd0407 0x304c38a863f03d2 0x7bc007818d0bd2 0x7a445641a78c52)) (q (w 0x69c457818d01b6 0x12dc02d85e9035a 0x3a0d3c0070d6a 0x1aa431481ef01aa) (w 0x256a0d6c00d0e2a 0x6340f4821b024a 0x69c0d688af110e 0x1ad425b805b0c7e))) (q (q (w 0x4ac1a44125800e 0x13d454841a79786 0x246415e879f010a 0x18a40078ccd07f2) (w 0x1b2438a8c891926 0x1bcc201870d0b52 0x22ba0f4c1ef0d52 0x12dc01a81e90b6a)) (q (w 0x49602d81250d6a 0x8720f4c4bd101d 0x6b42da81ef8e2a 0x16d400388ab096e) (w 0x1ad402d8125117a 0x164c666813480b7 0x64092c6c90e2e 0xcc45a087f309de))))) (q (q (q (q (w 0x1aa401a871710fe 0x13bc2138556835b 0x144c38b82af153a 0x32cc43481ac8413) (w 0x49210ec05b0126 0x31fa119c0350126 0xcc4306819b0cf2 0x1c5c43f8a9d09de)) (q (w 0x1aa428980930466 0x6620cdccb3058a 0x21cc0b780db0042 0xe9440088051282) (w 0x30bc1498bc30336 0xb43ff41999966 0x87461781990337 0x13bc02b419980b6))) (q (q (w 0x7140a840578e2e 0x22c4127821500ae 0xd435a8199096a 0x3c202bcc1300b6) (w 0x9c437480ab179e 0xd7417e817d0192 0x32ec135842706be 0x2a7415d83210662)) (q (w 0x1c5c36482af10fe 0x297406840ab8126 0x3c660b80d19592 0x17ac0c080550c91) (w 0x1ba4269836f149a 0x4fc190840d0c1a 0xabc54e82bb127a 0x66629687170d92)))) (q (q (q (w 0xb5c06f82771a09 0x1ba465085eb0066 0x2a7415d893d0c1a 0x24c29687170d92) (w 0xc3c0cc82158d52 0x22020ccccb30156 0xc3c0cc813f042a 0x4ea055ccb30156)) (q (w 0x1aa404980ab04ee 0x18c01940ab9966 0x1440c08c7f024e 0xb43ff87170576) (w 0x144c35480ab11aa 0x26406840518126 0x5440c080df182e 0x1b2409f83210602))) (q (q (w 0x22d445888870e2e 0x16c01a8cb300a2 0x224169405180ae 0x15e62f80ad00fa) (w 0x15c22e845705a5 0x1d841bd86388113 0xd4c52e8ac1181e 0xb141e1833706aa)) (q (w 0x2ae09f8c3a8127 0x6b2068c3b5090d 0x2d4400a4199801a 0x8762fe800e842b) (w 0x23e40cc42339316 0xf20ccc05b10d2 0x14438e870d042a 0x6660cc86a900b6)))))) (q (q (q (q (q (w 0x6640158d8912b5 0x66602d803500a2 0x18a42ff80150dd9 0xc1461842158e3a) (w 0x854315800f0442 0x21fc54e86290172 0x1440068199061e 0x23ec61d421580b6)) (q (w 0x2e42ff80f3026a 0xc3c10a823d0056 0xd4028871d0332 0x4a205cc00d00b6) (w 0x2e40288129801a 0x856046800e8333 0x2ac11ec02b01e5 0x16c01a80b90332))) (q (q (w 0x5463f405180a2 0xf0c062812080b7 0x9e46ba40ab858a 0x26f441b88730666) (w 0x63417d80990526 0x31630282e68173 0x15dc1bb868d00b9 0xc8202ec2c10af2)) (q (w 0xfec23141998d92 0x1ec0578429048a 0x1224236812c848b 0x39e073812d980e) (w 0x343448a8469183d 0x4cc07b80fd0e72 0x1bcc0c68c1d007e 0x740b4403f81ca)))) (q (q (q (w 0x23e4293803e8267 0x159c671813b03d6 0x1ad425b81330296 0xfe0288581001a) (w 0x301c0498527038d 0x1a9c0b7803f1186 0x3944a088f90456 0x4cc0a5856719c6)) (q (w 0x160400686b5096e 0xfe1e1811f00a2 0x22aa099c48f0601 0x39405e88b105e6) (w 0x1442c0803f0266 0x45434781ca807f 0x158c34c82e9120a 0x7241588a750a02))) (q (q (w 0x91205ec051001a 0x1efc0c88115850a 0x301c27a87df051a 0x184006896d083e) (w 0x63409080f7024e 0x6ac07282b5061e 0x1cfc14b808308de 0x8c60982c50916)) (q (w 0x63409381210086 0x95a0e3c0bd01ca 0x233c10d837f175e 0x4840118043038e) (w 0x122c039818d024e 0x2f467180e5058a 0x1e5c5558104838f 0x11bc23684e30f32))))) (q (q (q (q (w 0xdfc6038cdb0912 0x71c46188bb03d6 0x2f467189211826 0x1cc02881c90d4e) (w 0xfc07282c50916 0xb241bf88ac817b 0x13d428487f90936 0x134c26a84dd09b6)) (q (w 0x1b244d9896d0b7a 0xd444388b1116a 0x71e00686f3031a 0x71c45581431185) (w 0xfe028803f017a 0x2f61a38703001d 0xbec1ac8ac10041 0x6b40a588f9185e))) (q (q (w 0x16042de85670786 0x201401989e8838f 0x23e400083190e2e 0x71c46f88810296) (w 0x3941e185810ace 0x3dc1bf80e68067 0x24c010890f0296 0x23e41158c2f02de)) (q (w 0x16040d680e51282 0x4ec28983c30d4e 0x2012073c03319c6 0x30bc1bf87170716) (w 0x338c0738881119e 0xfc028800d0066 0x1a9c00681248067 0x30bc0a8803500a2)))) (q (q (q (w 0x3cc019803f0266 0x21a401f80330266 0x9746444033807e 0x188c38a81dc807f) (w 0x496028803301cf 0x11640fe86071469 0x1f6c14586610cb6 0xdfc2dd823117b2)) (q (w 0x25ec01f84f5115a 0xd445587151416 0x14406b86230d4e 0x3a01fc1250066) (w 0xb745be812588b6 0x1c742898c2b0d0a 0xa1c1724133919a 0x1a143838273026a))) (q (q (w 0x188c35381c90b3e 0x8f209ac71d01ae 0x21d40068133006a 0xfc0998035026a) (w 0x34028803301ae 0xcc09f811e8067 0x354233800e807f 0x188c06ac6290e2a)) (q (w 0x1a9c006803f0267 0x3aa01fc03300a2 0x4ec46780eb831a 0x1b408a83de826b) (w 0x6440b481ed02aa 0x2ebc209411585de 0x4d41bf818d159a 0x4ec16283c30de6))))))))) (q (q (q (q (q (q (q (q (w 0xaec15885a9026b 0x1fec29381148277 0xdfc60180a10fba 0x4ec050c8c31176) (w 0xac42d482c50786 0x10d40f68220822b 0x27ac169851d08ea 0x158c0db82e916fa)) (q (w 0x4ee15d86a7001a 0x28467182bb0269 0xb141e1813b19c6 0xfc35a84b7022a) (w 0xfe00680510066 0xd82050c98b05a5 0x1dc44be8c0f0136 0xb141e1844107a6))) (q (q (w 0xa14057409b831a 0x26a057c19100f6 0x1a9c099409b8892 0x14401f8033001a) (w 0x22d42de80ea807f 0x30ec01a82bb1162 0xfc01986f3027e 0x10aa01fc03f02a6)) (q (w 0x14401f8033001a 0x144c38b805a807f 0xaec1cf805a81d7 0x16e28986a70e2e) (w 0x61403581111851 0x3402d41158752 0x16e01f803300a2 0x14400682bb0545)))) (q (q (q (w 0x16c01f80350066 0xfe12282208067 0x192c32482711549 0x1c5c23582ae80a3) (w 0x4e089801280b7 0x25a2099cc6705a9 0x1c5c0cc41358542 0x2a7441780ea8277)) (q (w 0x18ac17e41698d52 0x3563548c9301aa 0x15fc1bd80f91839 0x2eda0c2c2c50786) (w 0x1a43e741998d6a 0x1ac03682d4835b 0x26440d8b5c838f 0x7f6206800e8397))) (q (q (w 0x2022118cab71391 0x86c0f842738bd2 0x9ce4b6890904e6 0xa3647687a31361) (w 0x1354284840d0141 0x229c4d8896d1016 0x2424019848b11da 0x95c0da80828143)) (q (w 0x8c03183091556 0x49c0b18b850ea2 0x112c072880b055a 0x122c4b684ff13f6) (w 0xd0c1fa81f08537 0xa6e484829a8547 0xa7404142ad8142 0x2e1412b874d1556))))) (q (q (q (q (w 0xa76031802309fe 0x10ec11cc3b50471 0x18c14e82af8a72 0xaf609381630046) (w 0xab444f83ff0436 0x286484848b0142 0x9ce01989fb04e5 0x86c394829d02c5)) (q (w 0xa34139889f100a 0x242405080e5024e 0xba2050c0330916 0x90c5b782b10ac6) (w 0x290434c86030116 0x1fa4138889d0322 0x1a42538803175e 0x49c07b850900c2))) (q (q (w 0xcc24580e511fa 0x12dc05083e907aa 0x27ec484852d0d6a 0x26c425d84d309ea) (w 0x25b40f8800d12da 0x242405083e913f6 0x23b41ff82bc84e7 0x122c4848273113e)) (q (w 0x28605083e90066 0xa32139c1f112d9 0xa3601980a10536 0x201406684dd07c1) (w 0x18c484828d113e 0x394090812700ce 0x11c2050c0a10916 0x2b2059c72f0166)))) (q (q (q (w 0x262c0074215842a 0x1424510428d881a 0x2eec55484d5090e 0xa2c0c88c73051a) (w 0xcc24588e70fd2 0x18410d80e51826 0xa36031806900ce 0xf440398a6f0295)) (q (w 0x129c0b18391053a 0x86c609848b09ea 0x49c03388fd01ee 0x2afc157429b81ca) (w 0x18c146829b8536 0x39410d812700ce 0x31cc10a428d8066 0x12dc14642158322))) (q (q (w 0x286050852d0d6a 0x239c3d18b79129d 0x19c031821b0536 0x1ad407284b7024e) (w 0x286050852d0066 0x31cc10a8459001d 0x24a403942158516 0x1c02146c5e10bba)) (q (w 0x282129c33f04a6 0x55c38040a1831a 0x11bc1db41578df6 0x49c02180230e7e) (w 0x2840c68c130242 0x3722011c0e50916 0x3f40c2874f0b76 0x3940c68c1d05f6)))))) (q (q (q (q (q (w 0xd42011c0230142 0x18144c582d30a4a 0x1ba2050c00d0c06 0x1eea0c2c687065a) (w 0x149436d429b801a 0x44c22c808d1476 0x326214ec00d0322 0x4c08984a90392)) (q (w 0x1ac40ef84b70a4e 0x23ba009c52d0d92 0x902009c01303be 0x4c4418885166e) (w 0x9ca009c00d09a6 0x77c4518273831a 0x4c245807309b6 0xc5c45942ad858a))) (q (q (w 0xabe0c6829f06be 0xab615681df11d5 0xa7c1af81750e01 0x9d407c81f282eb) (w 0x23743088d230242 0xc3c18b847b11ce 0x63414982b5053e 0xfa15ec0e5005e)) (q (w 0x71c05280390116 0xb8409781310036 0x1f4138815d02b2 0x103420d87f71a46) (w 0x262c0c889c50a12 0xad4187818f0fce 0x394149852d0916 0xf0c00982bd11c6)))) (q (q (q (w 0x134c26a84db055a 0x7469b403f801a 0x1d8409080f7156e 0xcdc138827905c2) (w 0x644691800d0666 0x107c3fb87e700fa 0x14244c5840d0836 0x12dc01f8a1709ea)) (q (w 0x3940c682bd11c6 0x135429684d30916 0x112c15683c309b6 0x149c12040138026) (w 0xf0c139403f801a 0xab426d80131212 0x2964cc8bee8027 0x634157827389fe))) (q (q (w 0xce426d84d501ca 0xbc46c803f11da 0x4c46f888111d6 0x4e15683c309a6) (w 0x136c26a87710839 0x13fc0ba4279831a 0x39426d84d504f2 0x1c020bac339031a)) (q (w 0x1a0213cc33909fe 0x1d02119c6290466 0xc3c18b894b03fa 0x8560c8821483fb) (w 0x49c3eb82ad80c2 0x3940c6898b083e 0x1b2c14681fc855f 0x1bc414f830f0dd6))))) (q (q (q (q (w 0x1c7c6f3824701ca 0x7f215ec00d0d26 0x91c18783111ad6 0x31340fec00d1bce) (w 0x3c31682a485ab 0x122c15e42a5920e 0x7f415a42bd8526 0xaf447381fd81ca)) (q (w 0xf0c11982af0526 0xabe349871f03be 0x7ce18b818d03e5 0x7cc05284ff021d) (w 0x39414f82930de2 0x63419c88fd01f2 0x49c15687e681f3 0x6ec6e7410f883e))) (q (q (w 0xae446883770356 0x7ce0728d891566 0x43e072898b021d 0x135426d8013055e) (w 0x1864380401389a6 0x1a2417542ad89fe 0x4e0c68012855f 0x2214473829303f9)) (q (w 0x1a4c0ef83c30466 0x43e0c6810e83fb 0x262c67482d90fed 0x158c5be86c90a4e) (w 0x16a426988ef001a 0x23ac00982071b6a 0x15046664233821e 0x262c44187f70226)))) (q (q (q (w 0x2fbc4148c4d057b 0x23ac45188e316e2 0xb7629686f30e4e 0x101c16e83390579) (w 0x6f42d1859f0746 0x8cc379872719a2 0x158c2d4852d09a6 0x4c10386ad1b6a)) (q (w 0x8ce006810f11d6 0x1645be813705a5 0x334416c82210e4e 0x166006856305d2) (w 0x164123818d0465 0x14b42698db5040e 0x43c47580130b52 0x16bc6fb88ca80b3))) (q (q (w 0xb546268251061e 0x3a09bc71f0d26 0x196c342862d15ba 0x17dc5ef898b0cc6) (w 0x4dc43d85af10f2 0x379c140802f03fa 0x77c1e1871f0d26 0xa9209bc00d0b52)) (q (w 0xa0409b82111316 0x16a4296871f1bce 0x23b209bc00d0d26 0x16cc46e41fd807e) (w 0x7f601781fd007e 0x236452f82790149 0xbc26d84d511be 0x16cc46a8174814b))))))) (q (q (q (q (q (q (w 0xc5c18880a5005e 0xf0c26981fd189a 0x22042d9887a814b 0x4dc0ef802f014a) (w 0x135426d801300b2 0x1f9a009c18d09a6 0x77c4404059971e 0x4c26e8806814b)) (q (w 0xfc07c87a2826f 0x3e626984dd1002 0x1a04120851d0439 0x279a0bac00d0c52) (w 0x4c0ef83c301f2 0x8b42bc4013826e 0x3e614385fb0362 0x158c2df85f70931))) (q (q (w 0x7b629381ec826f 0x4920fec02d1179 0x38c12d41258272 0x58428985510db2) (w 0x93c3ee40e38e36 0x3c3168a4308b2 0x77c43b898b0406 0x1c7c6f3823b0502)) (q (w 0x3fe07f800d0d26 0xb7a0b0c1e909c5 0x16cc0f4c3390fa2 0x77c43b88c30407) (w 0xbc0fe84d301fe 0x31619680c4843b 0x4bc0b883310865 0x9fc0458a41038e)))) (q (q (q (w 0xec292860316de 0x1f74062849d0322 0xee00688c3049e 0x3412783510fb9) (w 0x108c614801a82e3 0x9a452080ad00ea 0x5cc0bc812f038e 0x5ce045827f0322)) (q (w 0x71c00d81c10469 0x9fc0b9810b0222 0x291c07a422d82f6 0x3c0ac808d00ea) (w 0x2dbc11086030262 0x6441168997062a 0x21dc4c781cd1316 0x1f74062803b02e2))) (q (q (w 0x1a4c45d821d049e 0xbc0fe84d301fe 0x16ac0f4403b801a 0x21dc19c894482e3) (w 0xbc0fe84f503be 0x91210ec0ff1186 0x4bc0e3801b0072 0x644507815905c2)) (q (w 0x1ec142832d041e 0x258400d4039801a 0x5cc0858111038e 0x17ac5b7827f0116) (w 0x21dc4c782d7039a 0x8740c8803906a2 0x1a4c01d824f0fba 0x134c07f802f03fa))))) (q (q (q (q (w 0xfc4634039801a 0xe600984d30072 0xe201dc603001d 0x117400740399056) (w 0xbc071403f88ae 0x21cc12c407b8962 0x38e1d287fb0632 0x1ec2a88b310249)) (q (w 0x1ee258871b0a26 0x1ffc3f981710ff9 0xc64439801881ff 0xe9426983cf01fe) (w 0x6412f88d28033 0x8fc0ef85a902f6 0x1a8c01787210152 0x134c071807b0962))) (q (q (w 0x3a00cc0390026 0x14540c984510f06 0x18243f340398e46 0x29e411a407b849e) (w 0x370400d8dbf0382 0x1a641588563061a 0x71a071c1c90d62 0xa140578053021a)) (q (w 0x6a029c00d06a2 0x29e0538af5157a 0x2460cb808d0122 0x4c407a80770441) (w 0x265c5078159025e 0x244007807d0586 0x340cb898b154e 0x93c3f385150123)))) (q (q (q (w 0x2314269807b0de6 0x29a07ac0190026 0x882053c1930a2a 0x4bc09881c7015e) (w 0x265c007807d02b2 0x2a9c053808b011a 0x344c58193022a 0x22e12787e680fb)) (q (w 0x1ec07a807d80fa 0x6400988c509a6 0x1ae035801a814f 0x86438e8451001d) (w 0x365c05e40f58326 0x82443f8717073e 0x340c9806f0a26 0x144c03780f5017b))) (q (q (w 0x231405388ef09a6 0x7ca037c0130032 0x6403788070632 0x1fdc0fc89ea814f) (w 0x1a3c34584750dee 0x98c00d8a970382 0x5e432980870486 0x23140ca835f0662)) (q (w 0x3d643988830226 0x158c1538cd31b81 0x3d40e480e30562 0x44c35886f311a2) (w 0x201c18c88731106 0xc6451b87e71b52 0x145440380dd1122 0x23ac00988c500de)))))) (q (q (q (q (q (w 0x2e2a053c019014e 0xc6438b8c7f1b12 0x29c477800d0d52 0x4c46284d30a2a) (w 0x4e00c806f100e 0x16200cc27f1bc1 0x238c0f140598316 0x29e1c0817e80df)) (q (w 0x26c2071c3950a09 0x4c4d940f58026 0x43646288eb01ff 0x522092cc2f100d) (w 0x4c245873f016e 0x49c02180671146 0x37418c818d182e 0x2de4628807024a))) (q (q (w 0x43405b810f1189 0x4361d1803a816f 0x1ac414e8c79001d 0x4960068220821f) (w 0xbf2097c00d132d 0x341ef4131801a 0x5660068daa8293 0x33420b8c00d04ed)) (q (w 0x343df4173801a 0x5fe006835082f3 0x40a0c5c00d1b85 0x3411b4103801a) (w 0x78e00682aa8383 0x272024c00d0091 0x34075409d801a 0x5a6006816881d7)))) (q (q (q (w 0x682006c00d01a9 0x201c18c80dd0026 0x68628a817e81ab 0x145403e80910115) (w 0x1bcc05b80d509de 0x1f405e88ee80fb 0x2da03ec0d5016e 0x1ee03e80d500f6)) (q (w 0x640978a190249 0xa140dc824480fb 0x1d400c807d025e 0x12bc0c281788117) (w 0xa6c08b83a30a4a 0xf4a048c6ad0142 0x63419c899912a2 0x110c21d80a50143))) (q (q (w 0x29644f88df140a 0x2de03d80131366 0xa4c565816f178d 0xce44c78473039e) (w 0x22fc44581df10ee 0x12c401788bd01ca 0x4c05b80e50bc6 0x262446340b780f6)) (q (w 0x1ec2588013016e 0x2e64206894e816f 0x1c4c52e8ad303ba 0x220205ec8df005e) (w 0x63438980bd1632 0x4c0c680bd81ea 0x35607280b700f6 0x62c02486050499))))) (q (q (q (q (w 0x1a4c3518ad30a4e 0x272c45d40f58e26 0x354258839701ea 0x2de05b807b0026) (w 0x1ec07f80a511d9 0x39405e40a58026 0x29403d8013031a 0x16cc2dc88c8814b)) (q (w 0x22f410188c6817b 0x5ec0ef80a910ee 0x21ea06ac6a3005e 0x1ffc0ef831910e6) (w 0xbc45e802d01ca 0x3d61cb89ca805b 0x2f601780bd03d1 0x14540ca803f0ab1))) (q (q (w 0x4e4390824f0fd2 0xc9a05ec0bd118e 0xb405e80ff93c6 0x29400981df01aa) (w 0x27f2016c07b016e 0x230c05480e502f6 0x109c05740a98d46 0x62c3ee80491736)) (q (w 0x93c2938ad303ba 0x5a2024c713005e 0x12402d887f02ce 0x2a401689270402) (w 0x1ec01780130d26 0x234a016c0a5016e 0x3d445d404993a6 0x29639880f880b7)))) (q (q (q (w 0x85a02fc05f1755 0x2322054cdf7061e 0x110c05040b793a6 0xce405b82ad140a) (w 0x2de4e988ca8143 0xbc05b80a101fd 0x12405481df0786 0x12c402d40498152)) (q (w 0x4c02480a9047e 0xeb2024c02d00f6 0xe3407b85a50012 0xfdc2bc812109e6) (w 0x18a408182870362 0x18ac09780e50bee 0x5d46fb85f70382 0x14b438c86a3005e))) (q (q (w 0x2d6a004c23b031a 0xafc14480110216 0x17fc33183f909e6 0x40c04e8213050e) (w 0x1a4c0ba81df0c52 0x8ec29687190d46 0x124004802f0aca 0x40a004c07b005a)) (q (w 0x1c640ef8877014a 0x17a008c9c30b96 0x16c38c802f0962 0x4c00480110476) (w 0x2603d802d0092 0x1643f34011828e 0xb6036801a8027 0x4c024c13d0429)))))))) (q (q (q (q (q (w 0x1660e481588027 0x28a02dc0770249 0x24008805f806a 0x46036806a8013) (w 0x1ae5ef868518b1 0x1f7c45d8d051849 0x1d8410f823080db 0x297403bc2c50786)) (q (w 0x92c19c833311ce 0xd8c4c1835f044a 0x2b8c0d9407b85f6 0xce44c7828d12ca) (w 0x1da04ec18d18da 0x23b44738a5d0132 0x1ec18b8311013a 0xad204cc18d05f6))) (q (q (w 0x130c2ca409d8812 0x1cac571825319ea 0xb4404e8311043e 0x31a4636898f1112) (w 0x231c45f85bd0672 0xf0c14980991186 0x23b204cc009058a 0x15fc6e580b9188e)) (q (w 0x63407080d314ba 0xa4c48481a51786 0x242da82c50786 0x2861138816813b) (w 0x99c45584b703d1 0x1ad404e88c3118e 0x26600480990b6a 0x1ffc3fe81e70fe5)))) (q (q (q (w 0x18c02583bc813b 0x1dfc1f88bb88097 0x25b410281f109fe 0x27ec22589b3138e) (w 0x22d2051c18d0012 0x2a601a80a58046 0x28e00489090146 0x123c0e489310149)) (q (w 0x28c2d485bd1966 0x22e2051c0090132 0x2401a80a58046 0x25b2051c0a3016f) (w 0x2430789b30546 0x242456f80a9031a 0x28c05b80090b6a 0x22ec00c81728147))) (q (q (w 0x7ec603807509a6 0x64405880bb0036 0x184033873f022a 0x12c09381210fba) (w 0x16f4072888b083e 0x72435789210ff6 0x240a988771186 0x49c23680d08153)) (q (w 0x10f4222877101ca 0x230c44588bf0152 0x231c45f8205006a 0x2446186b50e4e) (w 0x242054c0a30132 0x97a048c1130d32 0x24445d80f509a6 0x24843fd85bd02a6))))) (q (q (q (q (w 0x2446181c90d5e 0x22f439380a90422 0x28c04c88770d6a 0xed450a40918012) (w 0x394093848702c6 0x44c25b808f05be 0x1ad401a81530d62 0x230c44585bd0c1e)) (q (w 0xb1c0ab40a98012 0xb7c072848506ae 0x1ac408984b7011e 0x2444586b502a6) (w 0x2a40c088c30c1e 0x21dc46385bd0122 0x26400480a31186 0x22047c0090066))) (q (q (w 0x1ab44f740918066 0xc243ba82b88133 0x10f422282388147 0xc4418b80928153) (w 0x297417d807b05da 0x58203dc0090b7a 0x1d2c3a7836d0f2a 0x121c60383f1036a)) (q (w 0xa5c041846f01b2 0x16f4053804b0e7e 0x2a2025c0e50012 0x4ac025806300ce) (w 0x6bc0728121024e 0x23c296807b80f6 0x33d421e82568127 0x1144bc81eb19b6)))) (q (q (q (w 0x7641aa831700ee 0x16f414988f90042 0x240b780e50302 0x6ac26282b8808b) (w 0xac424c857b0daa 0xddc4f186990ac6 0xb1c47a407781ca 0x121c244835506b2)) (q (w 0x2a607281810f12 0x6ac15c8a2f056d 0xac421e857b14e2 0x278c03b86990ac6) (w 0x155c054837706f2 0x13bc4c58515007e 0x221443d87f30fae 0x5f400485bd0a5a))) (w 0x11407281890302 0xef 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,8121024599),(4,983093),(6,1148550411500314676),(7,14631420108),(8,9799082121),(9,614091105309667959309006020702),(10,15101305038),(11,277330004671719354165602320450),(12,788217905451991176),(13,9798992004),(15,123616502338688522714783762),(16,34156065582261501983686661),(17,118205620953141),(18,1368201),(19,37936842579973),(20,127008962560183),(21,1085493419378917462),(22,80274080735366),(23,2040039),(25,2089081),(26,87),(27,8892375605649576943782),(28,8892344074405072789661),(29,130307497607374),(30,1153054011127767260),(31,123709689569425),(34,34156065573260350177320993),(36,74962293128621577064292472),(37,153824579452534714981093897939229622894615),(38,66527231795207),(39,1026901535856230416),(40,396184641297983610593089519720),(41,4868347824397788202086746754883729),(42,3911124119327598706708),(43,4868318109604165922084120947654791),(44,8892375605647429173398),(45,7674683299862114607237),(46,71335183677941002307076148),(47,2040022),(53,9445818460808205271204),(54,596756015898346326013780394000),(55,5030352054746946305785731714621460),(56,990879889488748561),(57,7181353014),(59,345764273690223638753188613564315227037729),(60,8301755495431273545780),(61,5152011845816700571596286564147232),(62,51989713908679156658438280),(64,72845898136035275568423069),(65,3557064723),(66,6510329885),(68,4868335443787030466444542472159367),(69,594278924606546201287509213317),(71,16107962421),(72,2089013),(73,5152326284702446843485899438071840),(74,69826572115985),(75,1026944425064693846),(76,135804115271734),(77,32040113293506473158344721),(78,8781352796709420711964),(79,2576145826152643252826559937437740),(80,508967238012215341),(81,4169432579003627446292),(82,9371513509524464648245),(83,6979977221),(84,314470925970245853382202269729),(85,1787959292192882708),(87,936843840786145416),(89,8052839599858236519689328462446596),(90,1044961022799544372),(95,468429891147677725),(96,15436791910),(97,4685941425712012869679),(98,125905692500113),(99,345767763420896643920314199892274473918470),(100,10470162465),(101,8744747600509864943649),(102,477434891244855325),(107,16175145191),(109,468430992873807925),(113,105784809677957034024812615),(115,140203907670231),(116,3911007015290383106070),(117,9408947497255724310734),(118,1080950232232017972),(119,86321663090740),(120,279806487847933670800413138964),(121,125359426814007),(125,981897982155620454),(130,544991085551190024),(132,62129655578641),(134,8744797148360962924743),(135,596752388862831269111754047633),(138,127008022601863),(139,131956228079773),(143,1080987068086034486),(146,12483674284),(148,140203907538996),(149,29140078297108),(150,279806489139322861647302983700),(152,12685000756),(153,5030646720748756990374269919838340),(154,74357940935341591244529716),(155,1099010815733571637),(157,140202833322036),(158,1116972981668618360),(159,1499188),(160,9445746397714998329504),(161,8121098327),(162,1026943868463743063),(163,16644751480),(164,1148513574035103796),(165,3763586187287060717572),(166,633898146602546530435076145214),(167,17047404670),(168,14362574876),(169,15034138720),(170,11074052148),(171,4685968442361840410644),(173,572015431221960733),(175,8892371075659052908680),(177,3173137251242355195924),(178,8228238752157111845004),(181,4685981958661636341798),(182,4685981958661636489263),(184,1148553160279466036),(187,30225580708310576799989764),(191,8191322743263783526545),(195,73752592410629168750698564),(197,17114325164),(199,62128917037073),(204,12214804533),(205,126458937524252),(206,9003056068993060470933),(207,468429891147636781),(208,8302003207706040836241),(209,32040334703969453666779140),(210,32040334685952308727422996),(211,144296838723706290810587421929917177298948),(212,387345855394586644),(214,33852358140129020014116873),(215,477417847942021149),(219,15369281588),(221,16175145189),(222,15503581351),(223,118761685901447),(225,1031444175261311109),(226,58278545891357),(227,131951194415241),(228,15503646887),(229,34156065411124714734329862),(233,1324087980348203014),(234,1324114368627269638),(235,88859885128368867582066694),(236,3691151367),(237,69826370838587),(239,2039991),(240,1085491219616530518),(241,72846340916441489759248436),(242,2039860),(245,6778806325),(246,140203236450479),(247,9408924968254350032949),(250,1013427572023566422),(251,9445858999799168950373),(254,126454374121568),(255,1908913),(256,1908873),(259,136354877808745),(261,192968720031750),(262,1182081070102560496487346411435265650738823174),(264,15033565217),(266,1085487367500996744),(269,6510190624),(271,32040297616812779986280454),(276,12913153249393488019533),(279,1013428127752831159),(282,1044931881714614408),(286,1085491219616415799),(292,572014334193311791),(295,434193),(298,9445818460808205009060),(302,132506655170781),(303,1153042457866051637),(306,66497856775238581174181940),(310,38387859393793699971702821),(311,8892123372181184028817),(313,314468810091802620893480804384),(317,66527702065244),(323,16174686381),(325,16174686353),(326,8523702358),(327,6510067760),(330,3763523143490420776966),(332,9076838533990616522902),(335,3959857172),(336,12550823988),(340,9002857882567748780084),(343,129757137567923),(344,15638257893),(345,58280895062045),(349,2007092),(352,16443547700),(356,57180980633668),(361,131956026753228),(365,131951865233429),(367,534855082268683806469490794558),(369,2576170584953502769928000296812610),(372,127558718603437),(375,12684861492),(378,10773348953438497701892),(380,1153058958325555252),(381,30240126795781),(383,118208037281844),(385,279806488733480985624857493553),(387,9445723861022412013620),(389,131404324462644),(399,32038784983802034472189980),(401,9261265442881156563076),(404,4949502219496564053181272611545140),(414,69825297080375),(435,508967238012223533),(445,222655533981702),(449,8523726907),(454,13691822212),(463,140203236532431),(481,1491011),(503,4685981958661636407358),(527,163857),(532,7637744768020833730696),(543,123314603042287727034376258),(562,508967238012370989),(568,10773348928149528936452),(572,77682560721752317327098006),(583,1080963974248079414),(588,9003074085041039228981),(593,262472306053458114634320543810),(607,4161118240),(630,76774980719650129333895310),(705,33551491892913852274630695),(717,136349911810069),(749,4021840609816753848364),(761,1639371844329504812),(772,1085491219684106385),(810,1085491220153868433),(857,139648446742549),(891,968378385771675814),(917,69827176570927),(918,1769950938648330244),(919,1787965337157812228),(921,1751958533056086060),(922,1769972931565568044),(923,3318039),(925,66527232049160),(926,9224471036123892121773),(927,25994340335139282386731012),(928,262470492037476332793191841836),(932,1144039658134380631),(934,3252517),(939,3252519),(941,224854557237254),(944,1783483730447679532),(946,1819512527466643500),(953,8191322747111268819079),(958,3285319),(964,4563894325),(965,4161241117),(968,3318097),(972,262472305979671133941301526556),(973,3318111),(987,2990429),(1004,2150098844208105591415719610859524),(1014,9371959419221404950654),(1019,1117012568181407864),(1041,572019282331631663),(1064,7583809553),(1076,17114603703),(1081,32989040254996),(1087,140202833797310),(1096,136349911810081),(1100,6376087620),(1102,139653278580805),(1104,262472305868954640701353852948),(1108,1144039658134380649),(1131,55528894341140),(1138,3837377684226439749664),(1146,69825297276990),(1147,1026920778719633462),(1148,4026982453),(1153,572024230469492798),(1155,9445818460806594298001),(1168,1107986124787589149),(1169,136349106503689),(1172,69827176546359),(1178,12684369982),(1180,69827176415287),(1184,30240126828564),(1186,572019281996005438),(1187,140752254034108),(1191,477432143270805510),(1192,69825498669118),(1197,15302574180),(1198,15302434981),(1202,69822679744544),(1203,69822679760934),(1210,69825297047590),(1214,1842008535169499144),(1219,6778749010),(1221,14698602653),(1223,69822679785510),(1224,1085491220154384529),(1229,486445941139406916),(1241,7584096348),(1265,125356539945014),(1267,819740900598718518),(1275,6510313489),(1280,554002134774620228),(1284,53330877587476),(1300,74357129229057803918368918),(1301,544996034964398118),(1318,100066027552789),(1326,3691249671),(1328,544992186538844167),(1336,262472306053440095837630251028),(1346,495453140528439334),(1349,32039854985043497655394336),(1358,140203706294487),(1365,218257487446025),(1371,1787965339640979460),(1373,4685972948162437439538),(1378,57180846399558),(1381,4161200147),(1382,6510305348),(1384,69825498669088),(1391,1080933736537448515),(1393,69822679752751),(1401,9408965508355497582782),(1410,144297005627753966856365528737456354197524),(1414,32038969469258819210313750),(1415,468430992672219143),(1427,32038969464750270773895174),(1434,572024229395554336),(1437,57181114761233),(1444,57181383303245),(1455,131951059927073),(1458,125351036895284),(1461,6174761028),(1462,1117014217448464504),(1471,29140346839060),(1473,122408425186410819356295234),(1474,119688342092277903713206338),(1488,20937491109218890395170024601080578080),(1491,74962403908208647068156092),(1498,77380144848943670346776751),(1500,98531291680774055686422596),(1503,468430992672677956),(1505,56628540227631),(1507,17614360195764928077450771906454241284),(1508,572010483016982557),(1523,62129319985231),(1527,15053020599040051101762),(1537,62129386848273),(1539,6778667028),(1541,32039153918684608174850087),(1545,548917),(1547,1946337300),(1558,68010010110873807918456887),(1565,14362787894),(1570,2147647505),(1580,1085495068914892964),(1586,9076798001593970188423),(1588,69822679760918),(1591,62129789796369),(1600,69826370789398),(1607,1126034063100444765),(1614,1613965),(1618,6174179347),(1625,131956831363177),(1631,6912925718),(1639,33539064520742),(1649,131956697145449),(1655,9224471044921327321245),(1661,180241),(1663,572017629976780822),(1664,45085144285189),(1665,1639370194458222636),(1666,1026942217787015196),(1667,544991085618315332),(1671,69826370822199),(1674,30830043577577798159613956),(1678,32038674285319895036256262),(1682,53331682918429),(1705,72846230253998042341875732),(1716,3556950024),(1723,262463237744594295481530769412),(1725,69825498636343),(1755,8855464099249048592480),(1760,628947897750361596845895303334),(1765,1819512527668027438)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xac432485eb0931 0x1ff430686990ac6 0x43424c40b1813a 0x1a642b182b10052) (w 0x5fc01f80ae8053 0x14544c580290fbe 0x16f41bf80b1015f 0x8ba058c19b0012)) (q (w 0x121c1dc84690722 0x12c6b480610162 0x242de852d0146 0x11407281890302) (w 0x18340ab404b80ee 0x71a04ec809013a 0x2bc01487df009e 0x3940c4809d1316))) (q (q (w 0x4b2014c1810336 0x1114538802906fe 0x11403b804b087a 0x24c0c0852d01ca) (w 0x1262014cc13011e 0x256c34c85630562 0x1ec05480cb06fe 0x3940d487f909de)) (q (w 0xa445c8887115e 0x242de808f0a5a 0x1cc49488e68053 0xa4022c5e10bba) (w 0xa5c54280b28053 0x1d5c0558aab03a6 0x19c0ed87610e9a 0x49c090816300c6)))) (q (q (q (w 0x12e30780090b7a 0x10f422282e31289 0x16f40b6833b0e56 0x58c050804a809f) (w 0x16f4296804f01ca 0x1f62025c60f0012 0x1ce093806300ce 0x245bf826d0571)) (q (w 0x2b7c025808e80ef 0x12e01480090b7a 0x24a41f786c301c5 0x162a03dc60f0672) (w 0x240a049c5891816 0x19b433282b506aa 0x1d943cd807b0126 0x183c2de838302ae))) (q (q (w 0x394004852d009e 0x284072807680f7 0x183c00485bd00f6 0x242de8adf011e) (w 0x69a025c04b0052 0x1fb402988850526 0x6bc18888091316 0x58c3f48067032a)) (q (w 0x160462281270242 0x39445c8515114e 0x5dc1aa8aca80ef 0x8406d887303b2) (w 0x262c3f68053110a 0x242c085bd0a2a 0x20240be80e5114e 0x1dc0c487e90302))))) (q (q (q (q (w 0xa4047804b1172 0x22010c091008a 0x31a010c0210286 0x21cc0ec83170622) (w 0xac42b1829312ce 0xa40d088808053 0x20143568029818a 0x1f9444f88df038a)) (q (w 0x2401988ed083e 0x138c3db85f28097 0x11b4244856d07ea 0x235c603837f03d6) (w 0x2364296804b119e 0x227c46f808f038a 0xa4671404b8042 0x39420f804b0fca))) (q (q (w 0x227c04781c5100a 0x23b446c86ad11be 0xa600480210066 0xa4025c0351169) (w 0x29c447a40298042 0x121c244839507da 0x2aac01383bb077e 0xc445658761178e)) (q (w 0x2f0c4398339062e 0x23b42da852d0526 0x39444f88df0066 0x840048029011e) (w 0x14c4c5803e80ef 0x1dc44081970a2a 0x1604072841f0fca 0x23c45a81c5100a)))) (q (q (q (w 0x8444f88df0052 0x7c3d54021806a 0x22642518505088a 0x10f4181401f8592) (w 0x22014c6490c96 0x8c45740538332 0x1f6a03bc009117a 0x1ee00487dd0046)) (q (w 0x23e0cd80dd0351 0x237201cc98b0071 0x29446340918066 0x2212049c0090066) (w 0x1824404409d8066 0x107c0e280a18fd2 0x2411e803301ca 0x57c14380588147))) (q (q (w 0x3dc39f80830356 0x484030806300ce 0x20e06b82c5024e 0x13c422f895d0101) (w 0x16408780c504de 0x1fec14580d70226 0x39420f81a900f6 0x12dc60980770046)) (q (w 0x2402980210d6a 0x3940c6808280b3 0x16445588870182 0x23a02cc0530042) (w 0x19543ef407b9126 0x1c8c12f87fd012e 0x1c8c01e841f0103 0xdc00a892101ca)))))) (q (q (q (q (q (w 0x26401080d70392 0x14c02c807b058a 0x1fe4277825e8107 0xac4908723115a) (w 0x1ec0e480830d5e 0xae029802100b2 0x224c03b81c50335 0x16634c813680a7)) (q (w 0x16445640779176 0x242dd80770046 0x166010802b00a6 0xf6391825d0079) (w 0xc640be818900d9 0x52c47c82fb012e 0x142c007406d8a5a 0x1f7c1458655120e))) (q (q (w 0xdc490824f0ffa 0xf403688f70392 0x16a40fa87230d5a 0x1640048c130b76) (w 0xde015802100a6 0xcc0a78023118d 0xf445440238012 0x2404880230066)) (q (w 0x8c14680368047 0x8e01a80210056 0x952015c033118d 0x8a40ab40378376) (w 0xeec1ca858708a6 0x2ac5558027077e 0x1d845e387910f36 0x8ac1888dcb034a)))) (q (q (q (w 0x21cc4c783c31596 0xa4c06183391282 0x107c14685b5058a 0x2aec14740278012) (w 0x11c413e855f1456 0x1cd468e874d0ed6 0xa3a01ec0090ec2 0xf2029c2490676)) (q (w 0x1cfc18882970176 0x9c20f828d00e6 0x19c031812b0242 0x16d4029818d024e) (w 0x2c3a01ecc130012 0x41c0008a6105ea 0x242da8aab0246 0x68c0eb40018e9a))) (q (q (w 0xc002829708e2 0x1cdc3a687570002 0x8c2da87650ec2 0x1b0c58240018012) (w 0x1c0437e86650cce 0xf42da861b0676 0xa340e280210c7e 0xa3400080090046)) (q (w 0xa7c010863f004e 0x9410a40018046 0x21dc3fd86f71316 0x14544c840038fba) (w 0x354c04040058192 0x1e24242837709a6 0xa4420f80210006 0x8c2da82b50cde))))) (q (q (q (q (w 0x78445540038012 0x2dfc1ae83310006 0x714000831711ae 0x8c01e8027051a) (w 0x39460980210c7e 0xe29680928003 0x22e2012c1ef118d 0x28c04e88690142)) (q (w 0x107c2da8003004a 0x8c0108009038a 0xcc47340038002 0x2400080030043) (w 0x9601988a68007 0x401280e50005 0x16d400340018012 0x601180010012))) (q (q (w 0x49a001c1fd0ffd 0x234a003c1210086 0xcc47640098066 0x96019814e8047) (w 0x52013c0331011 0x106c538403d811a 0x14e00081348087 0x3dc16f4059824a)) (q (w 0x18e30783391902 0x128a036c001027d 0x792039c4450972 0x1ab414c40778002) (w 0x1c8c0dd806a80f7 0x172035c001036e 0x17600082c1191e 0x17dc62c8685126a)))) (q (q (q (w 0x40dd81b70672 0xbbc342805c8103 0x6ec0db85f718b2 0x9c046c0010107) (w 0xcc04088e7019a 0x23e04689e68103 0x13fc0468a4d00a9 0x27404785370a76)) (q (w 0x6341e1808110fa 0x3c29281328103 0xc1c33e860301de 0xbbc17c8ba7128e) (w 0x416082ff1316 0x194307827c811f 0x1cbc3b6897d03aa 0x2e145c18bef0eae))) (q (q (w 0xcf46878ccf166a 0x89c26d831f05e2 0x1db413e40918002 0x26c3ad837b087e) (w 0x14dc29d84ff00aa 0x2b8c11380fd0122 0x3a41af8acb019a 0xce4146896515a2)) (q (w 0x134c0474055831a 0x26cc296808f8e4e 0x239c47680cd004e 0xcc0db80551172) (w 0x14b408f40918002 0xf0c01a80810122 0x22e045801a8103 0x204000808311d5))))))) (q (q (q (q (q (q (w 0x1be0c1806e8107 0x401a800d116d 0x166c475806f11de 0xf0c4418083100e) (w 0x1bcc047400d8102 0x1be6bd88b70a5a 0x524007863515e5 0x4364898b0316)) (q (w 0x23bc30286030a4e 0xb04269806f174e 0xbbc01a88b70a5a 0x18fc44189b30002) (w 0x404081b7001a 0x1bc692880680df 0x34040844b031a 0x4154400d80ee))) (q (q (w 0x20600082ba80df 0xa82041c0010581 0x4177408f8002 0x24e00082f88123) (w 0xbfa04bc0010261 0x4094409b8002 0x28e000831e8143 0x2d92052c0010615)) (q (w 0x40a440a98002 0x2be00081708157 0x3b203cc00100f1 0x407740b18002) (w 0x2de00082648167 0x2d205cc00103c5 0x40db40b58002 0x2f600081548177)))) (q (q (q (w 0x4ea062c0010651 0xc3c02e40018002 0x31643fd86850f16 0x17dc05d81bb011a) (w 0x3401988c70672 0x231202ec00d1186 0x3402e808d80ee 0x1b0c25d86fe80bb)) (q (w 0x161c5628798818f 0x199c10640cb8c32 0x32c37e87010cca 0x2e2065c28d018e) (w 0x1ac01b801508aa 0xde0dd80bb0e46 0x674037406b80ba 0x2e6041867f0d06))) (q (q (w 0x1bc64e868d0169 0x24405d808300f2 0x33bc632803a80f3 0x2c40ce86850d16) (w 0x2444c580b900f2 0x64c28a80bb0106 0xb4a01dc05d00d6 0x155c4a3867d1452)) (q (w 0x24427780930282 0x22420f87e48173 0x8040ff80cf0162 0x33634180b180de) (w 0x24e449480cf0085 0x33bc15786c100de 0xf0c04183e90c06 0x10e04884ef001a))))) (q (q (q (q (w 0x28c23f858303b5 0x46c1af84bf0776 0x32c1c8894f0232 0x30c634847903a2) (w 0x122c148868f12ce 0x2c42da815b0672 0x33402182d3081a 0x2444c580c50172)) (q (w 0xce4245800d0106 0x1740c985150176 0xf0c0ad88050076 0x23aa02ec06b11be) (w 0x1ac02e80b180ee 0xc6c57181ac80bb 0x6043c58361024e 0xac401d880505b6))) (q (q (w 0x17446c8acb0786 0x2c201dc33900d6 0x12c035803b0046 0xdc440402380d6) (w 0x8e011800d10ee 0x4540e3819d0115 0x26c0c885630562 0x18c3ee87fb117a)) (q (w 0x16f425b885102b6 0x18fc1e180830d6a 0x8c05d800d117e 0x54c006808d0672) (w 0x340c2414037801a 0x11141bc87b30c92 0xe540e787410e66 0xfbc0b586670d86)))) (q (q (q (w 0x343c19c83671206 0xf0c2b3828d0c1e 0x1d6c680403b8046 0x14143d087ab0e5a) (w 0x1b0c2c484150946 0x251407e86650cce 0x183c67f86fd1596 0x32cc245803a8097)) (q (w 0xa02ec0230c7e 0x341e1800382b6 0x82a02ec05d11aa 0x162c28288a103a2) (w 0x262c02187f7081a 0x238c05d848b100e 0x199c33289450c1e 0x81c19c89030d86))) (q (q (w 0xf0c006802311b6 0x10e02e803700ee 0x1384251839507dd 0x122c02180df090a) (w 0x1b0c333894511c6 0x236c10383391206 0x34011807700ba 0x21c27640438786)) (q (w 0x71c00d808900bb 0x262c04d80b7018a 0x65428a84ef0122 0x494047806e80c7) (w 0x3c039897480d7 0xe441d181cd0772 0x183430a859d0b3e 0x35da039c6ad0916)))))) (q (q (q (q (q (w 0x1cc1b38c811a1e 0x16f402283391046 0x17ac245800d0786 0x10041c6801d06ee) (w 0x1bcc04180bb0aee 0x158c15880b50046 0x16407d401d8086 0x16742cf83a3037a)) (q (w 0x1aa02cc6ad0b02 0x8d2035c0a5037a 0x1640358dc104c2 0x674356801d05d2) (w 0x15dc200838d0062 0x18fc37980830176 0x158c15880b50046 0x17c0a3401d8086))) (q (q (w 0x64c0ce80788087 0x3040a885630562 0x20c458803b02b6 0x2ec00e80370786) (w 0x51c01a80230b7a 0x231200ec077003a 0x6040e540378056 0x84359802703b2)) (q (w 0xcc43b98c2c8043 0x1c43f48063016e 0x145431f809109de 0x8401dc1930136) (w 0xcc45c83c30106 0x7400680370046 0x7405788ee8043 0x8445b88ef0d52)))) (q (q (q (w 0xd400e800d006e 0x17402b401d80ee 0xfc05b801b0222 0x71c4c5809109de) (w 0x860ca85150136 0xed401484650bb5 0x329424384e109b2 0x49c033873f08de)) (q (w 0x29340c08c17000e 0x1f5c02780210fe6 0x159c307838318de 0x18fc247887d0786) (w 0x122c04e80330046 0x3443b80771106 0x14c02d4007803a 0xe8c1dc81c30872))) (q (q (w 0x144306859d0722 0x1f5c01881950032 0xddc64e8109071a 0x15dc05a85eb0802) (w 0x21ec04c85630562 0x123c05d8083000e 0x1dc44180230c7e 0x30ec00e800d10ee)) (q (w 0x532003c06d003a 0x94021400d8d82 0x9f403281268033 0x3f455b8769164e) (w 0xc4c58687610e66 0xd7c571828d044e 0x85200ec33912ca 0x2ee2011c2110022))))) (q (q (q (q (w 0x1e643d28b490efa 0x24e4494841b0a0a 0xce426980c7030e 0x2392012c08106fe) (w 0xb410a402989b6 0x5c43d898b022a 0x23dc59d821b0fae 0xacc3f9809b13c6)) (q (w 0x15456888791102 0x1c14683c3031a 0x343c2c38294802f 0x1cec0938105199e) (w 0x297457181ad0146 0x2b2c4b2835f097e 0xdfc146815b0672 0x26c4c58023005b))) (q (q (w 0x21dc461815b0ff6 0xa341e180171176 0x15408f4017800e 0x23d2011c63f0786) (w 0x944c38489003e 0x56c1bf87fb0122 0x36dc19c8acb0096 0x18fc01188bb10ee)) (q (w 0x1c1e1828d002e 0x8e02487e6802f 0x9cc04d898b0025 0x4e475818d11c6) (w 0x26c4c589f70045 0x220c1e188eb0026 0x24c05b83228027 0x1d400d40238122)))) (q (q (q (w 0x8c5b681bf0852 0x4f40c8853909ea 0xd840c782710fce 0x18fc22587270136) (w 0x1bcc19c84b70026 0x4e462818d1106 0x2b8c3a083851411 0x2f24189831b06c2)) (q (w 0x201c2cd808509fe 0xce40c689510026 0x220c47188d1118a 0x1b400383c3002e) (w 0x22ac44380548027 0x1b443a40178026 0x4e00980170047 0x5e1c285ed1335))) (q (q (w 0x35ec009c0770025 0x122c0368c3a8063 0x256a018c0130062 0x514009403f800e) (w 0x22f2021c0070062 0x10c462802f197e 0x4e00980310202 0x21dc02181df1189)) (q (w 0x1ff2009c0310026 0x1c2968d050072 0x760c0801c805f 0x22b4009888f005e) (w 0x1c0548007119e 0xbc245803e805f 0xc62778038805f 0x1c8c040800d0dd1)))))))) (q (q (q (q (q (w 0x11545da400d8026 0x25c39180150dca 0x3200ac0970506 0x1184145827b0bd6) (w 0x1406484d3002a 0xbc0098031005a 0x1616283c30672 0xc41bf80bf0fe5)) (q (w 0x14009806d0786 0x1b447b400d805e 0x160038005001a 0x8c002823d0025) (w 0x2d7c0164005800a 0x220400e88050042 0x227c45a80130de6 0x160368005005e))) (q (q (w 0x6544c8803d0159 0x18449184610516 0x37c093851500ee 0x1dc01888071122) (w 0x22da006c013000a 0x36002800d00ee 0xd400680050161 0x3600380f2800b)) (q (w 0x1ff442880210fbd 0x232c43c833902b6 0x1431f80130de6 0xa00ac0070786) (w 0x4c29680450096 0xe00283390de6 0x120c5b5801f013d 0x67c0128489002e)))) (q (q (q (w 0x14b402285b7061e 0xdfc00286f30026 0x47468a82ce802f 0x29c68383bf008e) (w 0x24a200ec37f1596 0x7432286471402 0x5c1af835d04ea 0xc2c0815b06fe)) (q (w 0x1141e183391596 0x1437980150b6e 0x300c01087d68007 0xc4f180bf0fe6) (w 0x4c37980150b6e 0x1c1e180050c7e 0x561bf80be8007 0x37c4b2827501e1))) (q (q (w 0x1f9c01088071122 0x1431f86f3012a 0x220c00988e30786 0xe03b806d0006) (w 0x21d4001800d0025 0xe01a806d0006 0x2342002c48b028d 0x2600180070012)) (q (w 0x6340148acd1515 0xc401d88ec801b 0x2efc013800d0056 0x239c040889d002a) (w 0x16b400c8033110a 0xc004855f0786 0x86c5d0400d800e 0xc225818d1366))))) (q (q (q (q (w 0x5e2af8be70027 0x1c5c135809703ed 0x5c01b887f153a 0xf0c45b80a111d6) (w 0x1b2404088e30012 0xd4001800d11de 0xa5439d400980da 0x1fa4034841f020a)) (q (w 0x26c00d8041022a 0x22a444e8015004e 0x234c45c800911ba 0x12da006c0070006) (w 0x5940ae84a90326 0x1ec00784f100fe 0x2cc4c580910d5a 0x87c111807c802f))) (q (q (w 0x1340c880750022 0xb343f483370666 0x5c07b8cfb0596 0x2cc03782910d1e) (w 0x22a400a80270122 0x204006800b017a 0x239c45c800911ba 0xf0c003800311a6)) (q (w 0x1d22005c003110a 0xcc00580070006 0x2407388da8017 0xc00588b711de) (w 0x3c08b873c801b 0x7b44c5840d0156 0x20436480910026 0x236c47788e30786)))) (q (q (w 0x2c00688eb116e 0xda006c0030012 0x2c477800d0002 0xe7c07540018006) (w 0x166c1bf8a09006e 0x236c35388d10102 0x201c45b88ef0012 0x1c001800b0002)) (w 0x1dc036800b000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h20 h28 h32 h36 h42 h44 h58 h59 h64 h79 h92 h100 h106 h126 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3955,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 Z1035 92),(R u101 Z1937 101),Z2795⟩,⟨⟨Z293,Z4061,Z293,Z293⟩,Z1215,(R u42 Z2135 42),(R u121 Z2937 121)⟩,⟨(R u12 Z522 12),(R u85 Z1482 85),Z2394,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u32 (R u12 Z789 12) 32),(R u42 (R u36 Z1727 36) 42),Z2594,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3998,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1983 u167 167),Z2830⟩,⟨⟨Z392,Z4096,Z392,Z392⟩,(R u121 Z1268 121),Z2211,(R u121 Z3027 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1532,(R u79 Z2424 79),(R u126 Z3302 126)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1791,Z2643,Z3752⟩⟩,⟨⟨⟨Z88,(R Z4018 u20 20),Z88,Z88⟩,(R u85 Z1111 85),Z2020,Z2862⟩,⟨⟨(R u65 Z437 65),Z4136,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1328 92),(R u37 Z2287 37),Z3105⟩,⟨Z683,(R Z1579 u15 15),Z2466,Z3428⟩,⟨Z925,(R u37 Z1873 37),Z2675,Z3825⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,(R u85 Z1159 85),Z2057,Z2910⟩,⟨⟨(R u12 Z473 12),Z4155,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u92 Z1429 92),(R u42 Z2347 42),(R u126 Z3199 126)⟩,⟨(R u79 Z752 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2511,Z3521⟩,⟨Z972,(R u101 Z1896 101),(R u37 (R u21 Z2720 21) 37),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3960,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1052 21),(R u101 Z1941 101),(R u126 Z2799 126)⟩,⟨⟨Z333,Z4084,Z333,Z333⟩,Z1224,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u121 Z2941 121)⟩,⟨(R u79 Z550 79),(R u85 Z1490 85),(R Z2408 u15 15),Z3259⟩,⟨(R u32 (R u12 Z794 12) 32),(R u42 Z1732 42),(R (R Z2615 u59 59) u179 179),Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4003,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),(R u101 Z1988 101),Z2840⟩,⟨⟨Z402,Z4102,Z402,Z402⟩,(R u121 Z1280 121),Z2219,(R u121 Z3037 121)⟩,⟨Z618,(R u126 Z1544 126),(R u79 Z2428 79),Z3317⟩,⟨(R u85 (R u65 Z875 65) 85),Z1811,Z2647,Z3756⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4025 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1130 21),Z2026,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u65 Z449 65),Z4141,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2304 101),(R u126 (R u121 Z3132 121) 126)⟩,⟨(R Z694 u142 142),(R u79 Z1596 79),Z2473,Z3449⟩,⟨Z931,(R u37 Z1878 37),Z2682,Z3870⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4045,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u85 Z1169 85),Z2064,(R u57 Z2925 57)⟩,⟨⟨(R u42 Z478 42),Z4161,(R u42 Z478 42),(R u42 Z478 42)⟩,(R (R u92 (R Z1445 u76 76) 92) u96 96),(R u126 Z2365 126),(R u126 Z3206 126)⟩,⟨(R u79 Z764 79),(R u37 (R u1 Z1672 1) 37),Z2551,Z3545⟩,⟨Z982,Z1905,(R u101 (R u85 Z2746 85) 101),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1061 85),(R u37 Z1960 37),Z2812⟩,⟨⟨(R u79 Z344 79),Z4088,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1235,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2945 121)⟩,⟨(R u79 Z556 79),(R u32 Z1501 32),Z2413,Z3263⟩,⟨(R u79 Z805 79),Z1765,Z2626,Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4008,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1084 21),(R u101 Z1998 101),Z2850⟩,⟨⟨Z406,Z4127,Z406,Z406⟩,Z1305,Z2255,(R u121 Z3041 121)⟩,⟨(R u79 Z647 79),Z1553,Z2439,Z3322⟩,⟨Z903,(R u36 Z1822 36),Z2652,Z3774⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4029 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1141 21),Z2031,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u12 Z460 12),Z4145,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u92 Z1369 92),Z2325,(R u121 Z3144 121)⟩,⟨Z717,(R Z1601 u96 96),Z2482,Z3496⟩,⟨Z956,(R u37 Z1885 37),Z2691,Z3899⟩⟩,⟨⟨⟨Z247,Z4051,Z247,Z247⟩,Z1182,(R u57 Z2076 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z507 u76 76) u106 106),(R u21 Z1456 21),(R u126 Z2375 126),(R u126 Z3210 126)⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2565 u58 58) u178 178),Z3560⟩,⟨(R u92 Z1017 92),(R u37 Z1910 37),Z2769,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3990,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),(R u37 Z1971 37),Z2823⟩,⟨⟨Z365,Z4092,Z365,Z365⟩,(R u57 Z1248 57),Z2198,(R u126 (R u121 Z2977 121) 126)⟩,⟨(R u12 Z566 12),(R u32 Z1512 32),(R u79 Z2417 79),Z3295⟩,⟨Z830,(R u36 Z1774 36),Z2636,Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4012,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),Z2011,Z2855⟩,⟨⟨(R u1 Z420 1),Z4132,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2276,(R u92 Z3088 92)⟩,⟨(R u79 Z660 79),(R u32 Z1560 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3327⟩,⟨Z921,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u36 Z2659 36),Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1154 u151 151),Z2047,Z2906⟩,⟨⟨(R u42 Z469 42),Z4150,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u92 Z1375 92),(R u42 Z2336 42),(R u126 Z3193 126)⟩,⟨Z721,(R u32 Z1620 32),Z2486,Z3505⟩,⟨Z967,(R u101 Z1891 101),Z2700,Z3905⟩⟩,⟨⟨⟨Z286,Z4057,Z286,Z286⟩,(R u32 Z1197 32),(R u121 Z2109 121),(R u121 Z2933 121)⟩,⟨(R u12 Z515 12),(R u21 Z1464 21),Z2385,Z3231⟩,⟨(R u79 Z775 79),(R u42 (R u36 Z1723 36) 42),Z2590,Z3644⟩,⟨(R u92 Z1024 92),(R u101 Z1933 101),Z2791,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3956,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1038,(R u101 Z1938 101),(R u126 Z2796 126)⟩,⟨⟨(R Z296 u69 69),Z4062,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1218,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨Z528,(R u85 Z1484 85),Z2399,Z3252⟩,⟨(R u12 Z790 12),(R u36 Z1728 36),Z2607,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3999,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u101 Z1985 101),Z2837⟩,⟨⟨Z395,Z4097,Z395,Z395⟩,(R u121 Z1271 121),Z2214,(R u121 Z3028 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u126 Z1533 126),Z2425,(R u126 Z3304 126)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1808,Z2644,Z3753⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4020 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),(R u36 Z2022 36),Z2863⟩,⟨⟨(R u65 Z441 65),Z4137,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1339,(R u37 Z2290 37),(R u57 Z3117 57)⟩,⟨Z687,(R u79 Z1591 79),Z2467,Z3443⟩,⟨Z927,(R u37 Z1874 37),Z2677,Z3854⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4042,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u85 Z1166 85),(R Z2058 u100 100),Z2911⟩,⟨⟨(R u42 (R u12 Z474 12) 42),Z4156,(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,(R u92 Z1435 92),(R Z2353 u62 62),(R u126 Z3200 126)⟩,⟨(R u79 Z753 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u121 Z2516 121),Z3522⟩,⟨Z979,(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3981 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1057 21),Z1957,Z2802⟩,⟨⟨(R u79 Z334 79),Z4085,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1227,Z2170,(R u121 Z2942 121)⟩,⟨(R u79 Z551 79),(R u85 Z1493 85),Z2409,Z3260⟩,⟨(R u12 Z795 12),Z1757,(R (R Z2616 u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4004,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1081 21),(R u101 Z1995 101),Z2841⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,Z1282,Z2220,(R u121 Z3038 121)⟩,⟨(R (R Z642 u5 5) u15 15),(R u126 Z1545 126),Z2429,Z3318⟩,⟨Z883,(R Z1813 u100 100),Z2648,Z3757⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4026 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1131 21),(R u36 Z2028 36),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u65 Z450 65),Z4142,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2311 101),(R u126 (R u121 Z3137 121) 126)⟩,⟨Z698,Z1597,Z2474,Z3488⟩,⟨Z932,(R u37 Z1879 37),Z2684,Z3872⟩⟩,⟨⟨⟨Z173,Z4046,Z173,Z173⟩,(R u85 Z1170 85),(R u57 (R u42 Z2067 42) 57),(R u57 Z2926 57)⟩,⟨⟨(R u42 Z479 42),Z4162,(R u42 Z479 42),(R u42 Z479 42)⟩,(R (R u92 (R Z1446 u76 76) 92) u96 96),(R u126 Z2369 126),(R u126 Z3207 126)⟩,⟨(R u79 Z767 79),(R u37 (R u1 Z1677 1) 37),Z2560,Z3546⟩,⟨Z983,(R u37 Z1906 37),Z2753,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3985,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1062 85),(R u37 Z1961 37),Z2813⟩,⟨⟨(R u79 Z346 79),Z4089,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 Z1239 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u126 (R u121 Z2973 121) 126)⟩,⟨(R u79 Z557 79),(R u32 Z1503 32),Z2414,(R u126 Z3291 126)⟩,⟨(R u79 Z807 79),(R u36 Z1770 36),Z2627,Z3742⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4009,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1085 21),(R u101 Z1999 101),Z2851⟩,⟨⟨(R u1 Z408 1),Z4128,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3050⟩,⟨(R u79 Z648 79),(R u32 Z1554 32),Z2444,Z3323⟩,⟨(R Z904 u20 20),(R u36 Z1825 36),(R u36 Z2653 36),Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4030 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),Z2035,Z2887⟩,⟨⟨(R u12 Z462 12),Z4147,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u92 Z1370 92),Z2329,(R u121 Z3150 121)⟩,⟨Z718,(R u32 Z1608 32),Z2483,Z3498⟩,⟨(R Z957 u20 20),(R u37 (R Z1888 u5 5) 37),(R Z2696 u100 100),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4052,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1190 32),(R u57 Z2080 57),(R u121 Z2930 121)⟩,⟨(R (R Z508 u76 76) u106 106),(R u21 Z1458 21),(R Z2377 u106 106),Z3211⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2567 u58 58) u178 178),Z3602⟩,⟨(R u92 Z1020 92),(R u37 Z1911 37),(R Z2777 u62 62),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3991,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),(R u37 Z1972 37),Z2824⟩,⟨⟨Z372,Z4093,Z372,Z372⟩,(R u57 Z1251 57),Z2201,(R u126 (R u121 Z2979 121) 126)⟩,⟨(R u12 Z567 12),(R u32 Z1514 32),(R u79 Z2418 79),Z3296⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1775 36),Z2639,Z3747⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4015,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),(R u36 Z2016 36),Z2856⟩,⟨⟨(R u1 Z421 1),Z4133,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 Z1316 92),(R u37 Z2278 37),(R u92 Z3096 92)⟩,⟨Z671,(R u32 Z1562 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3328⟩,⟨Z922,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u36 Z2661 36),Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1156 85),Z2051,Z2907⟩,⟨⟨(R u12 Z470 12),Z4151,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1393,(R u42 Z2340 42),(R u126 Z3194 126)⟩,⟨Z722,(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2487,Z3506⟩,⟨Z969,(R u101 Z1892 101),(R u37 (R u21 Z2710 21) 37),Z3908⟩⟩,⟨⟨⟨Z287,Z4058,Z287,Z287⟩,(R u32 Z1202 32),(R Z2112 u106 106),(R u121 Z2934 121)⟩,⟨(R u12 Z516 12),(R u85 Z1475 85),Z2387,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z776 79),(R u36 Z1724 36),Z2591,Z3645⟩,⟨(R u92 Z1026 92),(R u101 Z1934 101),Z2792,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3957,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1044 21),(R u101 Z1939 101),(R u126 Z2797 126)⟩,⟨⟨(R Z298 u69 69),Z4064,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1220,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨Z532,(R u85 Z1487 85),(R Z2404 u15 15),Z3257⟩,⟨(R u32 Z791 32),(R u42 Z1729 42),Z2610,Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4000,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),(R u101 Z1986 101),Z2838⟩,⟨⟨Z400,Z4098,Z400,Z400⟩,(R u121 Z1274 121),Z2217,(R u121 Z3029 121)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u126 Z1536 126),(R u79 Z2426 79),Z3307⟩,⟨(R u85 (R u65 Z868 65) 85),Z1809,Z2645,Z3754⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4021 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1128,(R u36 Z2023 36),Z2869⟩,⟨⟨(R u65 Z443 65),Z4138,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,(R u37 Z2291 37),(R u57 Z3118 57)⟩,⟨(R Z692 u142 142),Z1592,Z2468,Z3445⟩,⟨Z929,(R u37 Z1875 37),Z2678,Z3866⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4043,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1167 85),(R Z2059 u100 100),(R u57 Z2923 57)⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z4157,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,(R (R u92 (R Z1441 u76 76) 92) u96 96),(R u126 Z2358 126),(R u126 Z3204 126)⟩,⟨(R u79 Z754 79),Z1659,Z2537,Z3524⟩,⟨Z980,(R u101 Z1901 101),(R u101 (R u85 Z2742 85) 101),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3982 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1958,Z2806⟩,⟨⟨(R u79 Z335 79),Z4086,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1230 u96 96),Z2188,(R u121 Z2943 121)⟩,⟨Z554,Z1496,Z2411,Z3261⟩,⟨(R u32 (R u12 Z796 12) 32),(R (R Z1760 u100 100) u106 106),(R (R Z2618 u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1082 21),(R u101 Z1996 101),Z2842⟩,⟨⟨Z404,Z4125,Z404,Z404⟩,Z1288,Z2221,(R u121 Z3039 121)⟩,⟨(R (R Z644 u5 5) u15 15),(R u126 Z1546 126),Z2435,Z3319⟩,⟨Z900,(R Z1814 u100 100),Z2649,Z3765⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4027 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),(R u36 Z2029 36),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z455,Z4143,Z455,Z455⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2313 101),(R u126 (R u121 Z3138 121) 126)⟩,⟨Z713,(R u79 Z1598 79),Z2475,Z3491⟩,⟨Z936,(R u37 Z1880 37),Z2686,Z3896⟩⟩,⟨⟨⟨Z179,Z4047,Z179,Z179⟩,(R u85 Z1171 85),(R u57 (R u42 Z2070 42) 57),(R u57 Z2927 57)⟩,⟨⟨Z491,Z4164,Z491,Z491⟩,(R u21 Z1449 21),Z2370,(R u126 Z3208 126)⟩,⟨(R u79 Z769 79),(R u37 (R u1 Z1678 1) 37),(R (R Z2562 u58 58) u178 178),Z3550⟩,⟨Z985,(R u37 Z1907 37),Z2765,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3986,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1064 85),(R u37 Z1969 37),Z2814⟩,⟨⟨(R Z349 u69 69),Z4090,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2974 121)⟩,⟨Z558,Z1506,(R u79 Z2415 79),(R u126 Z3292 126)⟩,⟨(R u79 Z812 79),(R u36 Z1771 36),Z2630,Z3743⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4010,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),(R u101 Z2000 101),Z2852⟩,⟨⟨(R u1 Z415 1),Z4129,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3052⟩,⟨Z651,(R u32 Z1557 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3325⟩,⟨(R Z906 u20 20),(R u36 Z1831 36),(R u36 Z2655 36),Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4031 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1143 21),Z2045,Z2888⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z4148,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,(R u92 Z1372 92),(R u42 Z2330 42),(R u126 Z3186 126)⟩,⟨Z719,(R u32 Z1609 32),Z2484,Z3500⟩,⟨(R Z959 u20 20),(R u101 Z1889 101),(R Z2698 u100 100),Z3901⟩⟩,⟨⟨⟨Z284,Z4055,Z284,Z284⟩,(R u32 Z1191 32),(R u121 Z2102 121),(R u121 Z2931 121)⟩,⟨(R (R Z509 u76 76) u106 106),(R u21 Z1461 21),Z2382,Z3225⟩,⟨(R u79 Z773 79),(R u101 (R u65 Z1704 65) 101),Z2588,Z3610⟩,⟨Z1022,(R u37 Z1913 37),(R Z2778 u62 62),Z3947⟩⟩⟩,⟨⟨⟨⟨Z35,Z3992,Z35,Z35⟩,(R u85 Z1069 85),(R u37 Z1973 37),Z2826⟩,⟨⟨(R Z379 u136 136),Z4094,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1256,Z2203,(R u121 Z2981 121)⟩,⟨(R u12 Z570 12),Z1517,Z2420,Z3298⟩,⟨(R u21 (R u1 Z842 1) 21),Z1782,Z2641,Z3749⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4016,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R u36 Z2017 36),Z2858⟩,⟨⟨(R Z429 u137 137),Z4134,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u92 Z1317 92),(R u37 Z2281 37),(R u92 Z3097 92)⟩,⟨Z674,Z1566,Z2462,Z3375⟩,⟨Z923,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u36 Z2664 36),Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4037,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1157 85),Z2052,Z2908⟩,⟨⟨(R u12 Z471 12),Z4153,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u92 Z1422 92),(R u42 Z2342 42),(R u126 Z3195 126)⟩,⟨Z723,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2488,Z3517⟩,⟨Z970,(R u101 Z1894 101),(R u37 (R u21 Z2716 21) 37),Z3909⟩⟩,⟨⟨⟨Z288,Z4059,Z288,Z288⟩,(R Z1205 u20 20),(R u42 Z2122 42),(R u121 Z2935 121)⟩,⟨(R u12 Z520 12),(R u85 Z1478 85),Z2388,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z777,(R u36 Z1725 36),Z2592,Z3647⟩,⟨(R u92 Z1029 92),(R u101 Z1935 101),(R u126 Z2793 126),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3958,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u101 Z1940 101),Z2798⟩,⟨⟨(R u79 Z331 79),Z4083,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1221,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨(R Z538 u15 15),(R u85 Z1488 85),(R Z2406 u15 15),Z3258⟩,⟨(R u32 Z793 32),(R u42 Z1730 42),Z2613,Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4002,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1078 21),(R u101 Z1987 101),Z2839⟩,⟨⟨Z401,Z4101,Z401,Z401⟩,(R u121 Z1277 121),Z2218,(R u121 Z3036 121)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1543,(R u79 Z2427 79),(R Z3315 u96 96)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1810,Z2646,Z3755⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4024 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,Z2025,Z2875⟩,⟨⟨(R u65 Z446 65),Z4140,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1358,(R Z2299 u173 173),(R Z3129 u62 62)⟩,⟨(R Z693 u142 142),(R u79 Z1595 79),Z2472,Z3446⟩,⟨Z930,(R u37 Z1876 37),Z2680,Z3868⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4044,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u85 Z1168 85),(R Z2060 u100 100),(R u57 Z2924 57)⟩,⟨⟨(R u42 Z477 42),Z4160,(R u42 Z477 42),(R u42 Z477 42)⟩,(R (R u92 (R Z1443 u76 76) 92) u96 96),Z2359,(R u126 Z3205 126)⟩,⟨(R u79 Z756 79),(R u37 (R u1 Z1666 1) 37),Z2541,Z3525⟩,⟨Z981,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2745 85) 101),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3983,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),(R u37 Z1959 37),Z2811⟩,⟨⟨(R u79 Z343 79),Z4087,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1232 u96 96),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨(R u79 Z555 79),Z1500,(R u79 Z2412 79),Z3262⟩,⟨(R u32 Z797 32),(R (R Z1762 u100 100) u106 106),(R (R Z2619 u59 59) u179 179),Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4007,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),(R u101 Z1997 101),Z2849⟩,⟨⟨Z405,Z4126,Z405,Z405⟩,Z1296,Z2222,(R u121 Z3040 121)⟩,⟨(R u79 Z645 79),(R Z1547 u96 96),Z2437,Z3321⟩,⟨Z901,(R u36 Z1819 36),(R u36 Z2650 36),Z3773⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4028 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1140 21),(R u36 Z2030 36),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z459,Z4144,Z459,Z459⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2320 101),(R u121 Z3143 121)⟩,⟨Z715,(R u79 Z1599 79),Z2478,Z3495⟩,⟨Z954,(R u37 Z1882 37),Z2688,Z3898⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4049,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1180,(R u57 (R u42 Z2074 42) 57),(R u57 Z2928 57)⟩,⟨⟨Z502,Z4166,Z502,Z502⟩,(R u21 Z1452 21),(R u126 Z2371 126),(R u126 Z3209 126)⟩,⟨(R u79 Z770 79),(R u101 (R u65 Z1692 65) 101),(R (R Z2563 u58 58) u178 178),Z3559⟩,⟨Z988,(R u37 Z1908 37),Z2766,(R Z3943 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3989,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1065 85),(R u37 Z1970 37),Z2815⟩,⟨⟨Z353,Z4091,Z353,Z353⟩,(R u57 Z1245 57),Z2197,(R u121 Z2976 121)⟩,⟨(R Z562 u76 76),(R u32 Z1511 32),Z2416,(R u126 Z3293 126)⟩,⟨Z818,(R u36 Z1773 36),Z2632,Z3745⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4011,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),Z2009,Z2854⟩,⟨⟨(R u1 Z417 1),Z4130,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2275 u76 76) u100 100) u106 106),(R u92 Z3085 92)⟩,⟨Z654,(R u32 Z1558 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3326⟩,⟨Z920,(R u36 Z1834 36),Z2658,Z3814⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4033 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),Z2046,Z2901⟩,⟨⟨(R u42 Z466 42),Z4149,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u92 Z1373 92),Z2333,(R u126 Z3192 126)⟩,⟨Z720,(R u32 Z1614 32),Z2485,Z3501⟩,⟨(R Z960 u20 20),(R u101 Z1890 101),(R Z2699 u100 100),Z3902⟩⟩,⟨⟨⟨Z285,Z4056,Z285,Z285⟩,(R u32 Z1196 32),(R u121 Z2106 121),(R u121 Z2932 121)⟩,⟨Z512,(R u21 Z1462 21),Z2383,Z3226⟩,⟨(R u79 Z774 79),Z1712,Z2589,Z3613⟩,⟨(R u92 Z1023 92),(R u101 Z1932 101),(R u126 Z2790 126),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3997,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1073 85),(R u37 Z1974 37),Z2829⟩,⟨⟨Z389,Z4095,Z389,Z389⟩,(R u121 Z1265 121),Z2205,(R u121 Z3026 121)⟩,⟨(R u12 Z576 12),(R Z1525 u62 62),(R u79 Z2421 79),(R u126 Z3301 126)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1785,Z2642,Z3750⟩⟩,⟨⟨⟨Z87,(R Z4017 u20 20),Z87,Z87⟩,(R u85 Z1109 85),Z2019,Z2859⟩,⟨⟨(R u65 Z434 65),Z4135,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1325 92),(R u37 Z2284 37),Z3099⟩,⟨Z681,Z1571,Z2464,Z3427⟩,⟨Z924,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2674,Z3823⟩⟩,⟨⟨⟨Z139,Z4040,Z139,Z139⟩,(R u85 Z1158 85),Z2053,Z2909⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z4154,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,(R u92 Z1424 92),Z2344,(R u126 Z3198 126)⟩,⟨(R u79 Z751 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u57 Z2490 57),Z3519⟩,⟨Z971,(R u101 Z1895 101),(R u37 (R u21 Z2719 21) 37),Z3910⟩⟩,⟨⟨⟨Z291,Z4060,Z291,Z291⟩,Z1214,(R u42 Z2126 42),(R u121 Z2936 121)⟩,⟨(R u12 Z521 12),(R u85 Z1481 85),Z2390,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z788 12),(R u42 (R u36 Z1726 36) 42),Z2593,Z3649⟩,⟨(R u92 Z1033 92),(R u101 Z1936 101),(R u126 Z2794 126),Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
