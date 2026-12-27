import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2727957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 57349) (lf 57349)) (lf 29140078370853) (lf 35738356244535) (lf 17114587355)) (node (node (lf 92919001325701) (lf 139648178307096) (lf 92919001325701) (lf 92919001325701)) (lf 368675) (lf 15369543813) (lf 1007723)) (node (node (lf 30238247673875) (lf 138550679928886) (lf 30238247673875) (lf 30238247673875)) (lf 97318524493969) (lf 6375989319) (lf 17114783959)) (node (lf 990879889489084556) (lf 106115288703129) (lf 1108007568553853078) (lf 3195139))) (node (node (node (lf 1089541) (lf 3342691) (lf 1089541) (lf 1089541)) (lf 810742502202318980) (lf 12953575599) (lf 123710025113761)) (node (node (lf 112710479093893) (lf 11274616867) (lf 112710479093893) (lf 112710479093893)) (lf 1417261) (lf 127007486173319) (lf 139104127590605)) (node (node (lf 118207768879239) (lf 15301640259) (lf 118207768879239) (lf 118207768879239)) (lf 3691421747) (lf 8781650092566125265038) (lf 17114816699)) (node (lf 14966841499) (lf 16845873339) (lf 1810525) (lf 3326223))) (node (node (node (lf 4764803079) (lf 3277179) (lf 4764803079) (lf 4764803079)) (lf 100616656707719) (lf 35738289143840) (lf 7315693605)) (node (node (lf 2951695233922430500872) (lf 105564391079976) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 15906218125) (lf 745551) (lf 140203773452463)) (node (node (lf 17593863929864) (lf 138552827412566) (lf 17593863929864) (lf 17593863929864)) (lf 103916265447589) (lf 14027432081) (lf 1153060609606910172)) (node (lf 53328528777233) (lf 35738221912093) (lf 15101305037) (lf 3309861))) (node (node (node (lf 1122313) (lf 139647641436176) (lf 1122313) (lf 1122313)) (lf 97318121824421) (lf 9445602264933327044768) (lf 135805189808295)) (node (node (lf 12013723795) (lf 123157382692916) (lf 12013723795) (lf 12013723795)) (lf 12819226791) (lf 6241755205) (lf 811091)) (node (node (lf 12550627475) (lf 139653412798566) (lf 12550627475) (lf 12550627475)) (lf 101717107859607) (lf 1802450) (lf 9445881521099197104318)) (node (lf 15100813457) (lf 106115557138605) (lf 69825498701903) (lf 3277117)))) (node (node (node (node (lf 286727) (lf 3293521) (lf 286727) (lf 286727)) (lf 55528894275589) (lf 69823350956079) (lf 17114587343)) (node (node (lf 10268844169) (lf 100066027552796) (lf 10268844169) (lf 10268844169)) (lf 483375) (lf 1630279) (lf 2056427)) (node (node (lf 47832447000599) (lf 117660629778496) (lf 47832447000599) (lf 47832447000599)) (lf 11879702673) (lf 7449731087) (lf 16577650871)) (node (lf 10805797015) (lf 864792845495992472) (lf 6241869907) (lf 3293443))) (node (node (node (lf 1409392645) (lf 3244397) (lf 1409392645) (lf 1409392645)) (lf 1026919682631049348) (lf 140200551866551) (lf 1013431976714698912)) (node (node (lf 918828892453707908) (lf 548899) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094009381) (lf 13356277897) (lf 1957999)) (node (node (lf 118209782145171) (lf 876611) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 1513254010252525584) (lf 68727731888189)) (node (lf 14966841487) (lf 16845856923) (lf 68725987057741) (lf 3293461))) (node (node (node (lf 4765048839) (lf 92368640737296) (lf 4765048839) (lf 4765048839)) (lf 127005875364007) (lf 106115691421857) (lf 129757741858980)) (node (node (lf 97316510998665) (lf 123156577386536) (lf 97316510998665) (lf 97316510998665)) (lf 4228259887) (lf 1679555) (lf 16040960209)) (node (node (lf 101165808427158) (lf 15033262176) (lf 101165808427158) (lf 101165808427158)) (lf 103366241173668) (lf 15101206673) (lf 1153060608667254972)) (node (lf 53330676293657) (lf 68723570810925) (lf 123709890863261) (lf 3309863))) (node (node (node (lf 13745036271621) (lf 98966247473176) (lf 13745036271621) (lf 13745036271621)) (lf 97318121824393) (lf 581699) (lf 1108012517094375590)) (node (node (lf 945853788618670227) (lf 15772057652) (lf 945853788618670227) (lf 945853788618670227)) (lf 16040452239) (lf 15906513101) (lf 2056439)) (node (node (lf 1286173) (lf 17047576702) (lf 1286173) (lf 1286173)) (lf 9076653869361651925158) (lf 1761367) (lf 141304359002337)) (node (lf 123705863938201) (lf 139101174472877) (lf 12913288357932669026382) (lf 3244351)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342675) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692598437) (lf 11732696719620923932718) (lf 53332690051105)) (node (node (lf 9887797121270329483268) (lf 117658213859356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994736881380318609442) (lf 14430101703) (lf 13429720636300764741676)) (node (node (lf 10256777027746147745798) (lf 12885778496) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 106114751766673) (lf 16040730831) (lf 8389615675)) (node (lf 12819112087) (lf 1531963) (lf 14967087323) (lf 3211529))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 17114325175) (lf 1153045214430625952)) (node (node (lf 13892722831) (lf 15301640227) (lf 13892722831) (lf 13892722831)) (lf 12685025453) (lf 114362498449544) (lf 13503584176538449985582)) (node (node (lf 118209782145159) (lf 16913031292) (lf 118209782145159) (lf 118209782145159)) (lf 12550856883) (lf 15101206735) (lf 68727664771132)) (node (lf 999903581619568782) (lf 35738222026781) (lf 12839366271999406604316) (lf 3227927))) (node (node (node (lf 13355786375) (lf 9664225296) (lf 13355786375) (lf 13355786375)) (lf 1035927981531652230) (lf 106115557171377) (lf 1892455)) (node (node (lf 7674566190327676371080) (lf 15771959336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449468967) (lf 1794255) (lf 140753462198448)) (node (node (lf 1269787) (lf 126459138850916) (lf 1269787) (lf 1269787)) (lf 34638307581975) (lf 12470404365078690807826) (lf 69827176546398)) (node (lf 10805813401) (lf 95509714830349899919622172) (lf 16980353181) (lf 3260715))) (node (node (node (lf 84122371432583) (lf 13087473688) (lf 84122371432583) (lf 84122371432583)) (lf 101716168319113) (lf 1630403) (lf 6913040425)) (node (node (lf 15944596496389) (lf 12214362166) (lf 15944596496389) (lf 15944596496389)) (lf 35737416622097) (lf 15906611405) (lf 2056419)) (node (lf 2213753419977885646860) (lf 9076653868811560468630) (lf 51682885648406) (lf 141304358772929)) (node (lf 123705863905425) (lf 139100905971869) (lf 123710025162959) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3342685) (lf 1204359) (lf 1204359)) (lf 99517413499013) (lf 140200686117051) (lf 53332622835744)) (node (node (lf 95118293082253) (lf 10469859356) (lf 95118293082253) (lf 95118293082253)) (lf 1532079) (lf 14430036103) (lf 15906676909)) (node (node (lf 10268893319) (lf 14362001475) (lf 10268893319) (lf 10268893319)) (lf 12953460905) (lf 13893165199) (lf 17114833147)) (node (lf 10403111055) (lf 4501284810151336230938) (lf 16846151899) (lf 3244301))) (node (node (node (lf 882795696314450053) (lf 3252619) (lf 882795696314450053) (lf 882795696314450053)) (lf 88859811120685952352403462) (lf 35738356260913) (lf 15504023779)) (node (node (lf 1187857) (lf 16912449571) (lf 1187857) (lf 1187857)) (lf 11611185293) (lf 647245) (lf 17114718415)) (node (node (lf 18143619768329) (lf 125358687682646) (lf 18143619768329) (lf 18143619768329)) (lf 32988906012708) (lf 1712333) (lf 141304224653533)) (node (lf 18143888220177) (lf 68723570860061) (lf 123709890977949) (lf 3326241))) (node (node (node (lf 11208417415) (lf 125353990062096) (lf 11208417415) (lf 11208417415)) (lf 2751782949) (lf 7121298999747529801888) (lf 56631493189671)) (node (node (lf 1543675923) (lf 105565196386356) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 1053962173398220994) (lf 140753327751344)) (node (node (lf 10537361555) (lf 139653278580836) (lf 10537361555) (lf 10537361555)) (lf 34088551759894) (lf 14698602707) (lf 140204578824415)) (node (lf 10805780625) (lf 139101174472891) (lf 53332690034775) (lf 3211569))) (node (node (node (lf 10268778631) (lf 126454038577176) (lf 10268778631) (lf 10268778631)) (lf 828755251310133384) (lf 1679557) (lf 1925227)) (node (node (lf 10182728842672787832836) (lf 125356540198966) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11215908654132681343016) (lf 1695823) (lf 1859763)) (node (lf 121506572230797) (lf 106115288719529) (lf 1108007568553951430) (lf 17248821441)) (node (lf 319523) (lf 9298023808194401697948) (lf 15101321423) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (lf 29139809902597) (lf 69823350956091) (lf 140202699579599)) (node (node (lf 10268778629) (lf 10469269532) (lf 10268778629) (lf 10268778629)) (lf 483373) (lf 15369609413) (lf 1941739)) (node (node (lf 47830433718291) (lf 139650191573046) (lf 47830433718291) (lf 47830433718291)) (lf 11879702697) (lf 7449731143) (lf 17114783927)) (node (lf 990895282853224602) (lf 101716973658265) (lf 9076798001593970114710) (lf 3227907))) (node (node (node (lf 872488965) (lf 3228009) (lf 872488965) (lf 872488965)) (lf 1026919682631073957) (lf 140200686117039) (lf 123709890896033)) (node (node (lf 112711552966797) (lf 12080021539) (lf 112711552966797) (lf 112711552966797)) (lf 3288703013) (lf 127008023044231) (lf 139104127590573)) (node (node (lf 118209782161559) (lf 15302418532) (lf 118209782161559) (lf 118209782161559)) (lf 3959857203) (lf 1712209) (lf 16846119099)) (node (lf 12819030159) (lf 12819325083) (lf 68725987057755) (lf 3178773))) (node (node (node (lf 2617368583) (lf 83572547584016) (lf 2617368583) (lf 2617368583)) (lf 127005875314855) (lf 35738289045536) (lf 486444291670442020)) (node (node (lf 2951695242168969052172) (lf 11274838056) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 8707709976289488437388) (lf 745539) (lf 140203773255855)) (node (node (lf 101715631349897) (lf 139652339056726) (lf 101715631349897) (lf 101715631349897)) (lf 846777897163571364) (lf 1843409) (lf 1153060609606910140)) (node (lf 53330676293661) (lf 68723839311917) (lf 16980386013) (lf 3211559))) (node (node (node (lf 13745036271623) (lf 85772107743256) (lf 13745036271623) (lf 13745036271623)) (lf 101716168335525) (lf 9445602263833815416992) (lf 1108016365720846534)) (node (node (lf 14161207443) (lf 125356405981236) (lf 14161207443) (lf 14161207443)) (lf 11745419407) (lf 7315628109) (lf 811059)) (node (node (lf 14698111123) (lf 16912449643) (lf 14698111123) (lf 14698111123)) (lf 135802102669463) (lf 1720516) (lf 9445881518900173848766)) (node (lf 15101075617) (lf 106115557138589) (lf 69825364451415) (lf 3309885)))) (node (node (node (node (lf 548871) (lf 3162451) (lf 548871) (lf 548871)) (lf 88255274378863047984037892) (lf 69823216705591) (lf 9371954918371161194702)) (node (node (lf 11342585993) (lf 105563585773596) (lf 11342585993) (lf 11342585993)) (lf 876591) (lf 56630687948871) (lf 1941613)) (node (node (lf 47832446984211) (lf 123158187999296) (lf 47832446984211) (lf 47832446984211)) (lf 106114751766697) (lf 4058707078566841466894) (lf 2056315)) (node (lf 12819112091) (lf 833265998702641304) (lf 8255152219) (lf 3326211))) (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 17114325179) (lf 1153045214564941984)) (node (node (lf 1216014783430647814) (lf 1597475) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 7315234853) (lf 14027382921) (lf 69826438291535)) (node (node (lf 12282159239) (lf 1925187) (lf 12282159239) (lf 12282159239)) (lf 12282405043) (lf 15101206735) (lf 68726792364093)) (node (lf 855771900466610318) (lf 9224227824150620029082) (lf 53332555702301) (lf 3326229))) (node (node (node (lf 9597689991) (lf 98965710602256) (lf 9597689991) (lf 9597689991)) (lf 127005875298439) (lf 106115691389105) (lf 125909249589412)) (node (node (lf 114908697043081) (lf 125355600674856) (lf 114908697043081) (lf 114908697043081)) (lf 7449485359) (lf 1794253) (lf 16040960177)) (node (node (lf 101165338640520) (lf 15772418144) (lf 101165338640520) (lf 101165338640520)) (lf 103366442524836) (lf 1728595) (lf 2089087)) (node (lf 53330676293649) (lf 68723570810909) (lf 139103322218653) (lf 3162411))) (node (node (node (lf 22541666164741) (lf 100065759117336) (lf 22541666164741) (lf 22541666164741)) (lf 101716168335497) (lf 680003) (lf 1108016365720617126)) (node (node (lf 15944596496403) (lf 138550545711156) (lf 15944596496403) (lf 15944596496403)) (lf 8781505959783715618958) (lf 14832738501) (lf 2023651)) (node (node (lf 33537319477269) (lf 139654889193596) (lf 33537319477269) (lf 33537319477269)) (lf 9076653869361651925142) (lf 52232641470487) (lf 141304359002305)) (node (lf 106113677893777) (lf 139101174472861) (lf 123710025195735) (lf 3277119)))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 1106053) (lf 1106053)) (lf 99517145063557) (lf 11732696719070832541742) (lf 53332689952801)) (node (node (lf 9887797121271134789636) (lf 123155772080156) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1433773) (lf 15503843527) (lf 13429788191944845393964)) (node (node (lf 10268893331) (lf 15772155968) (lf 10268893331) (lf 10268893331)) (lf 12953460909) (lf 14027448463) (lf 8523833435)) (node (lf 14966595735) (lf 4228358203) (lf 14832853203) (lf 3227913))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 56628540203047) (lf 17114325167) (lf 1859683)) (node (node (lf 13892706439) (lf 15435874339) (lf 13892706439) (lf 13892706439)) (lf 11879686285) (lf 13289160840) (lf 17114718439)) (node (node (lf 1253401) (lf 17046683715) (lf 1253401) (lf 1253401)) (lf 12282388627) (lf 123709085573265) (lf 68726725247036)) (node (lf 999903581619536014) (lf 68723839311931) (lf 12839492372788972978204) (lf 3277079))) (node (node (node (lf 10134610055) (lf 13087408144) (lf 10134610055) (lf 10134610055)) (lf 1384489) (lf 106115557105825) (lf 7449927751)) (node (node (lf 7674638256168252850316) (lf 138549740404776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228243471) (lf 1925327) (lf 130857723101360)) (node (node (lf 1270046982634954770) (lf 15301697636) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 34088551858214) (lf 1761491) (lf 69827176546366)) (node (lf 10805813393) (lf 95509714816837451367415836) (lf 139103053652125) (lf 3309867))) (node (node (node (lf 92918464454791) (lf 117657945423896) (lf 92918464454791) (lf 92918464454791)) (lf 6789194545579406164104) (lf 1728707) (lf 843817)) (node (node (lf 29139004497941) (lf 13087719478) (lf 29139004497941) (lf 29139004497941)) (lf 35737416605737) (lf 14832738445) (lf 2056403)) (node (lf 3394345040695296950284) (lf 106115288719541) (lf 47834259308566) (lf 17249050849)) (node (lf 123708011454617) (lf 139100905906333) (lf 140202833862871) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3211615) (lf 1597575) (lf 1597575)) (lf 125906229502117) (lf 106115691372719) (lf 53332488618016)) (node (node (lf 112710479126669) (lf 15771861020) (lf 112710479126669) (lf 112710479126669)) (lf 1925295) (lf 15503777927) (lf 16980484301)) (node (node (lf 12282175639) (lf 14362894422) (lf 12282175639) (lf 12282175639)) (lf 11879653521) (lf 16040845519) (lf 16980599003)) (node (lf 12819062935) (lf 12819341499) (lf 14967070875) (lf 3260685))) (node (node (node (lf 1105927) (lf 3162491) (lf 1105927) (lf 1105927)) (lf 100617059377319) (lf 35738356260897) (lf 1053968771944571074)) (node (node (lf 44531361882121) (lf 17046683683) (lf 44531361882121) (lf 44531361882121)) (lf 15906218149) (lf 630851) (lf 17114718383)) (node (node (lf 17593863946260) (lf 126458199326806) (lf 17593863946260) (lf 17593863946260)) (lf 32988906012692) (lf 14027432081) (lf 141304224653501)) (node (lf 35736342732825) (lf 35738221977645) (lf 16980353243) (lf 3178789))) (node (node (node (lf 13355901063) (lf 126453501706256) (lf 13355901063) (lf 13355901063)) (lf 26940786647049) (lf 9445602264933595545776) (lf 61029808136231)) (node (node (lf 5570207763) (lf 12080144436) (lf 5570207763) (lf 5570207763)) (lf 12819243183) (lf 1679437) (lf 1007715)) (node (node (lf 12550643867) (lf 15435915366) (lf 12550643867) (lf 12550643867)) (lf 101717107957927) (lf 14430134419) (lf 9445881521099734106334)) (node (lf 12953329817) (lf 103916399665309) (lf 69825498701915) (lf 3260721))) (node (node (node (lf 11342520455) (lf 10201423896) (lf 11342520455) (lf 11342520455)) (lf 828759099802173576) (lf 15369609413) (lf 893035)) (node (node (lf 10182836929063844724740) (lf 126456051843126) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 11215841098488869093392) (lf 5436465223) (lf 1728691)) (node (lf 121508719730843) (lf 106115288719513) (lf 999917328870719638) (lf 1157564759124213952)) (node (lf 417827) (lf 9298023808194401632412) (lf 17114603743) (lf 3195211))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (lf 55528894308389) (lf 35738356211759) (lf 14967038159)) (node (node (lf 11342520453) (lf 92369446043676) (lf 11342520453) (lf 11342520453)) (lf 876589) (lf 13758931077) (lf 1958123)) (node (node (lf 30238247673863) (lf 12885450816) (lf 30238247673863) (lf 30238247673863)) (lf 106114751783057) (lf 5302181903) (lf 16577781975)) (node (lf 990895282651873420) (lf 106115288604825) (lf 1794139) (lf 3252619))) (node (node (node (lf 1409359877) (lf 3178861) (lf 1409359877) (lf 1409359877)) (lf 1026915284316102788) (lf 17114341567) (lf 141302345474209)) (node (node (lf 918828891648401540) (lf 12214255651) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094042157) (lf 8486466157489704943750) (lf 139104127393965)) (node (node (lf 12282159251) (lf 15435874371) (lf 12282159251) (lf 12282159251)) (lf 3557187603) (lf 53331750412305) (lf 9372081034554964132026)) (node (lf 14966513807) (lf 16845889723) (lf 53332555816989) (lf 3227925))) (node (node (node (lf 2617434119) (lf 85771570872336) (lf 2617434119) (lf 2617434119)) (lf 127004935774343) (lf 35738154827808) (lf 130307497435301)) (node (node (lf 88520417992845) (lf 13087604776) (lf 88520417992845) (lf 88520417992845)) (lf 1433647) (lf 12175328519692063703106) (lf 9372022478413690945710)) (node (node (lf 828750302635278472) (lf 125359358771296) (lf 828750302635278472) (lf 828750302635278472)) (lf 103366442524850) (lf 15101206673) (lf 1153060609606779068)) (node (lf 35736342700049) (lf 68723839311901) (lf 15101304989) (lf 3227943))) (node (node (node (lf 22541129293831) (lf 10200834072) (lf 22541129293831) (lf 22541129293831)) (lf 92919941079177) (lf 1597507) (lf 1108016365720846502)) (node (node (lf 12013756563) (lf 126455917625396) (lf 12013756563) (lf 12013756563)) (lf 16040452263) (lf 14027432133) (lf 679987)) (node (node (lf 14698373275) (lf 16913358972) (lf 14698373275) (lf 14698373275)) (lf 105015642742935) (lf 14765670596) (lf 9408965512754617893054)) (node (lf 88521223381137) (lf 139101174472885) (lf 69825364418639) (lf 3162431)))) (node (node (node (node (lf 286739) (lf 3227987) (lf 286739) (lf 286739)) (lf 99517413531813) (lf 69823216672815) (lf 1843297)) (node (node (lf 11342651529) (lf 10469531676) (lf 11342651529) (lf 11342651529)) (lf 483363) (lf 56630687883271) (lf 68726792429645)) (node (node (lf 47832446984199) (lf 125357211287616) (lf 47832446984199) (lf 47832446984199)) (lf 97318390276241) (lf 14027448519) (lf 8523849851)) (node (lf 14966595739) (lf 864792845495894168) (lf 6376087635) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3342701) (lf 9463472261) (lf 9463472261)) (lf 30239724216359) (lf 12819292335) (lf 9445746397716005126304)) (node (node (lf 9731956871) (lf 14362001443) (lf 9731956871) (lf 9731956871)) (lf 7315365933) (lf 13960265924) (lf 69826438291503)) (node (node (lf 14429642887) (lf 1597547) (lf 14429642887) (lf 14429642887)) (lf 12550840499) (lf 1712335) (lf 68727664902236)) (node (lf 999887088542466190) (lf 1548349) (lf 68725987057693) (lf 3162391))) (node (node (node (lf 10134560903) (lf 100065222246416) (lf 10134560903) (lf 10134560903)) (lf 819750800968704134) (lf 141300197744825) (lf 1062975421309026468)) (node (node (lf 114910844559501) (lf 126455112319016) (lf 114910844559501) (lf 114910844559501)) (lf 4228243495) (lf 1925325) (lf 17248936145)) (node (node (lf 828750302635278472) (lf 138553498501216) (lf 828750302635278472) (lf 828750302635278472)) (lf 1499191) (lf 6107619411) (lf 69827243532351)) (node (lf 10625756950164750401552) (lf 68723570745373) (lf 16980353229) (lf 3195179))) (node (node (node (lf 22541666230281) (lf 105563317338136) (lf 22541666230281) (lf 22541666230281)) (lf 101716705222821) (lf 811075) (lf 9076870067985174806694)) (node (node (lf 29138736029715) (lf 139650057355316) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 15906480325) (lf 2023635)) (node (lf 51129505521685) (lf 9076626847213796245654) (lf 52232641372183) (lf 17249067233)) (node (lf 123705863938193) (lf 103915996946589) (lf 140202833862875) (lf 3309887)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (lf 125906229469349) (lf 106115691405495) (lf 53332622934096)) (node (node (lf 86321394720901) (lf 125354795368476) (lf 86321394720901) (lf 86321394720901)) (lf 1532077) (lf 13893165191) (lf 16980484325)) (node (node (lf 100615582834835) (lf 138551351017536) (lf 100615582834835) (lf 100615582834835)) (lf 11879686289) (lf 14966972615) (lf 8523833403)) (node (lf 12819112079) (lf 4094124083) (lf 16846135515) (lf 3293449))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (lf 56628540137479) (lf 9371810785588751548590) (lf 6913040483)) (node (node (lf 13892968591) (lf 876579) (lf 13892968591) (lf 13892968591)) (lf 15906250925) (lf 13960265864) (lf 16040911055)) (node (node (lf 18143619768341) (lf 17047249022) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 14027448465) (lf 141304224768221)) (node (lf 999903581216882830) (lf 33539064504349) (lf 15101305051) (lf 3244315))) (node (node (node (lf 11208351879) (lf 117657408552976) (lf 11208351879) (lf 11208351879)) (lf 26940786663461) (lf 141300197728433) (lf 7449927719)) (node (node (lf 7674638256168252850312) (lf 139649252048936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449600047) (lf 1794243) (lf 1153052362329948336)) (node (node (lf 1270064574820999186) (lf 15772450916) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 34088551858198) (lf 1794259) (lf 69827176415294)) (node (lf 12953329821) (lf 106115557187765) (lf 9298167940976811278492) (lf 3326251))) (node (node (node (lf 9731907719) (lf 123155503644696) (lf 9731907719) (lf 9731907719)) (lf 828759099802173604) (lf 1859779) (lf 827433)) (node (node (lf 29138736029701) (lf 117659958689846) (lf 29138736029701) (lf 29138736029701)) (lf 35737416605713) (lf 15906480269) (lf 2056371)) (node (lf 3394471143134332141580) (lf 101717107974313) (lf 51682885550102) (lf 17249050817)) (node (lf 8265006124671490523280) (lf 7084401006900703232156) (lf 15101321431) (lf 3293511)))) (node (node (node (node (lf 1597587) (lf 3293535) (lf 1597587) (lf 1597587)) (lf 125905692565637) (lf 12953575607) (lf 123710025212113)) (node (node (lf 112711552868493) (lf 138548935098396) (lf 112711552868493) (lf 112711552868493)) (lf 1925307) (lf 127008023109831) (lf 16980484269)) (node (node (lf 14429659287) (lf 15033172035) (lf 14429659287) (lf 14429659287)) (lf 12953460881) (lf 14966972559) (lf 16980598971)) (node (lf 14966546583) (lf 12685107379) (lf 14698569883) (lf 3293453))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (lf 96218610196615) (lf 35738356162593) (lf 1876069)) (node (node (lf 44533509398541) (lf 98967321215016) (lf 44533509398541) (lf 44533509398541)) (lf 12684992653) (lf 745549) (lf 16040714415)) (node (node (lf 13745371906056) (lf 14362173526) (lf 13745371906056) (lf 13745371906056)) (lf 29140413874196) (lf 15101206733) (lf 141304224522429)) (node (lf 53328528777241) (lf 35738221977629) (lf 14832853149) (lf 3195173))) (node (node (node (lf 13356032135) (lf 15771762704) (lf 13356032135) (lf 13356032135)) (lf 3288670217) (lf 9445602264933595545760) (lf 495452590436827174)) (node (node (lf 5570224147) (lf 13087703092) (lf 5570224147) (lf 5570224147)) (lf 11879702671) (lf 6241787981) (lf 1007699)) (node (node (lf 14698127515) (lf 15772467302) (lf 14698127515) (lf 14698127515)) (lf 105015777091751) (lf 14698569875) (lf 9445881521099734106302)) (node (lf 15100813465) (lf 139100906021045) (lf 53332690001999) (lf 3178813))) (node (node (node (lf 84122371432581) (lf 15771828248) (lf 84122371432581) (lf 84122371432581)) (lf 828759099802157192) (lf 1876165) (lf 909419)) (node (node (lf 10182836931262867980292) (lf 12214689846) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11215908654132681342992) (lf 6376005711) (lf 1126035161941164210)) (node (lf 121508719730829) (lf 101717107875993) (lf 1108007568553951382) (lf 3162371)) (node (lf 811043) (lf 9298023808193998979228) (lf 140202699612375) (lf 3244363))))) (node (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (lf 55528894341157) (lf 69823350956087) (lf 17114587351)) (node (node (lf 92919001391241) (lf 98966515908636) (lf 92919001391241) (lf 92919001391241)) (lf 385059) (lf 15369543813) (lf 1925347)) (node (node (lf 47830433718279) (lf 13087801408) (lf 47830433718279) (lf 47830433718279)) (lf 12953460911) (lf 7449862223) (lf 16577781943)) (node (lf 990895282853224588) (lf 864792845495992488) (lf 6376104027) (lf 3260675))) (node (node (node (lf 2483101701) (lf 3195245) (lf 2483101701) (lf 2483101701)) (lf 1026919682362613892) (lf 12819325111) (lf 1153045214564942032)) (node (node (lf 918828892453732493) (lf 12885426211) (lf 918828892453732493) (lf 918828892453732493)) (lf 7315267629) (lf 14027382981) (lf 9298226494919463764140)) (node (node (lf 14429642899) (lf 15436636262) (lf 14429642899) (lf 14429642899)) (lf 3959873587) (lf 53331750395921) (lf 2072701)) (node (lf 14966841495) (lf 12550824091) (lf 68725718605853) (lf 3277077))) (node (node (node (lf 4764917767) (lf 9663963152) (lf 4764917767) (lf 4764917767)) (lf 100617059360903) (lf 106115691421873) (lf 129757741859012)) (node (node (lf 97317584773263) (lf 117659019165736) (lf 97317584773263) (lf 97317584773263)) (lf 3288719399) (lf 1695949) (lf 17248936173)) (node (node (lf 87971199107208) (lf 126458870415456) (lf 87971199107208) (lf 87971199107208)) (lf 101167217918116) (lf 1712273) (lf 1139548160517701820)) (node (lf 53328528744465) (lf 33538661785629) (lf 139103322218701) (lf 3260711))) (node (node (node (lf 22541666164743) (lf 92369177608216) (lf 22541666164743) (lf 22541666164743)) (lf 101716705222823) (lf 565315) (lf 1071983720075411622)) (node (node (lf 14161240211) (lf 12080472116) (lf 14161240211) (lf 14161240211)) (lf 16040583343) (lf 14832771277) (lf 67076786634802)) (node (node (lf 981886983818403986) (lf 17046683755) (lf 981886983818403986) (lf 981886983818403986)) (lf 7010591510958326464662) (lf 1802436) (lf 17249067261)) (node (lf 106113677893785) (lf 106115557073053) (lf 12913153249393756520526) (lf 3211583)))) (node (node (node (node (lf 548883) (lf 3277139) (lf 548883) (lf 548883)) (lf 95119098552453) (lf 11732417495893935570990) (lf 53332690051153)) (node (node (lf 24740957921293) (lf 13087506460) (lf 24740957921293) (lf 24740957921293)) (lf 876603) (lf 12027736546106338197510) (lf 68726792429613)) (node (node (lf 10256632912558071889926) (lf 126456722931776) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 11879686313) (lf 14966989007) (lf 8389615707)) (node (lf 10805764239) (lf 864792845361676440) (lf 4501428942933745877018) (lf 3178761))) (node (node (node (lf 11074084997) (lf 3211631) (lf 11074084997) (lf 11074084997)) (lf 30239321546759) (lf 140200551833775) (lf 1153045214564843680)) (node (node (lf 11745239183) (lf 15033172003) (lf 11745239183) (lf 11745239183)) (lf 11879686309) (lf 114362498449544) (lf 13503516619794991923246)) (node (node (lf 14429905047) (lf 16912449603) (lf 14429905047) (lf 14429905047)) (lf 12148170899) (lf 14027448465) (lf 68727664902204)) (node (lf 999903581619568790) (lf 35738222026805) (lf 68725718491165) (lf 3211543))) (node (node (node (lf 11208302727) (lf 105562780467216) (lf 11208302727) (lf 11208302727)) (lf 1035923583082487942) (lf 106115691323553) (lf 129757741613220)) (node (node (lf 6493974569610265067656) (lf 11275165736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3154436111) (lf 1695939) (lf 140753462198480)) (node (node (lf 101165808427144) (lf 139653010145376) (lf 101165808427144) (lf 101165808427144)) (lf 34638307680279) (lf 5839151123) (lf 69826438225983)) (node (lf 10625756967207516209168) (lf 95507501207548606221221916) (lf 14832738461) (lf 3244331))) (node (node (node (lf 9740061023700435124228) (lf 10201096216) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 97318121808009) (lf 1614019) (lf 843877)) (node (node (lf 29139004465171) (lf 105565330604086) (lf 29139004465171) (lf 29139004465171)) (lf 35737416622121) (lf 13758931085) (lf 2023603)) (node (lf 51131384569877) (lf 9076653869361651826838) (lf 51682885648454) (lf 17249067201)) (node (lf 123708011454621) (lf 139100905971885) (lf 15101321435) (lf 3326271)))) (node (node (node (node (lf 1597573) (lf 3293533) (lf 1597573) (lf 1597573)) (lf 125905424130181) (lf 12953575611) (lf 53332622934048)) (node (node (lf 112709673787525) (lf 126454307012636) (lf 112709673787525) (lf 112709673787525)) (lf 1925293) (lf 15503909063) (lf 15906676941)) (node (node (lf 118207768879251) (lf 139650862661696) (lf 118207768879251) (lf 118207768879251)) (lf 106114751733905) (lf 16040714439) (lf 114248139091603012690067514)) (node (lf 14966841505) (lf 8254890043) (lf 14832853147) (lf 3178765))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (lf 88859811084653856798556166) (lf 1581121) (lf 106993846205060452603936802)) (node (node (lf 927837190414786694) (lf 1925155) (lf 927837190414786694) (lf 927837190414786694)) (lf 12684992677) (lf 13960249480) (lf 16040911023)) (node (node (lf 13745439023113) (lf 123159664394326) (lf 13745439023113) (lf 13745439023113)) (lf 1482805) (lf 15101206733) (lf 139105067180221)) (node (lf 1318945) (lf 68723570860085) (lf 139103322218715) (lf 3293467))) (node (node (node (lf 13355835527) (lf 123154966773776) (lf 13355835527) (lf 13355835527)) (lf 22542605918217) (lf 141300197728417) (lf 6912794663)) (node (node (lf 7674638256168252833928) (lf 100067638165556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4058562945784431820814) (lf 1925339) (lf 140753461969072)) (node (node (lf 1270064576834265106) (lf 138553766936676) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 30239925518358) (lf 1728659) (lf 69826371108926)) (node (lf 15100813469) (lf 106115557187741) (lf 1826911) (lf 3178801))) (node (node (node (lf 92919001325703) (lf 125354526933016) (lf 92919001325703) (lf 92919001325703)) (lf 792726454291169416) (lf 1613893) (lf 197918938923048)) (node (node (lf 29139004465157) (lf 123157516910646) (lf 29139004465157) (lf 29139004465157)) (lf 35737416572945) (lf 8707854109071898083468) (lf 1859795)) (node (lf 103914386186381) (lf 101717107974297) (lf 122609976533143) (lf 141304224555201)) (node (lf 303139) (lf 9298023808194401697964) (lf 140202833862863) (lf 3342663)))) (node (node (node (node (lf 106662426886276) (lf 3318163) (lf 106662426886276) (lf 106662426886276)) (lf 125906229436549) (lf 140200686117047) (lf 141302345490653)) (node (node (lf 95118293049477) (lf 139648446742556) (lf 95118293049477) (lf 95118293049477)) (lf 128655344124076) (lf 118211393151111) (lf 15906480301)) (node (node (lf 100615582834823) (lf 15033983072) (lf 100615582834823) (lf 100615582834823)) (lf 1466419) (lf 16040714383) (lf 17114816731)) (node (lf 14966546575) (lf 12685107355) (lf 9224371956933029675162) (lf 3326221))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (lf 127005338443943) (lf 35738289143856) (lf 7315693637)) (node (node (lf 2951623176328392572936) (lf 100066832859176) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 15906349229) (lf 647235) (lf 140203773452495)) (node (node (lf 17593863946248) (lf 15772336214) (lf 17593863946248) (lf 17593863946248)) (lf 32988905898004) (lf 123709085556881) (lf 139104127525053)) (node (lf 35736342732817) (lf 68723839311925) (lf 139103053766813) (lf 3227941))) (node (node (node (lf 7305658333200028598407) (lf 138548129792016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 216195324652584968) (lf 9445602264933595480224) (lf 131407143526567)) (node (node (lf 10403111059) (lf 117659824472116) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 7315529805) (lf 1007667)) (node (node (lf 120407060603027) (lf 138553901154406) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091735) (lf 14765670596) (lf 9445881521099733975230)) (node (lf 12953329809) (lf 139100906021021) (lf 69825498701911) (lf 3244349))) (node (node (node (lf 9731907717) (lf 138548666662936) (lf 9731907717) (lf 9731907717)) (lf 385069) (lf 1613957) (lf 876643)) (node (node (lf 1237015) (lf 15772074038) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 7449747535) (lf 17114783975)) (node (lf 846764701413228684) (lf 106115288703145) (lf 1108003719927611542) (lf 3187075)) (node (lf 1351717) (lf 1564735) (lf 14967070935) (lf 3260747))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ba38bc6810e2d 0xdba4b6c48b0bba 0xd2a1b3c3670dde 0xdaa1b7c21907da) (w 0x84c1a5496f8656 0x25ce386875492e3 0x25d615b82b902fd 0x106620c8423053d)) (q (w 0x14824bbc6dd0ea9 0xb7c2fc81b300b6 0x13bc052497985b6 0x25f61c0834492f7) (w 0x25fe38086030af1 0xa44206822d06a5 0x1e143dd87cf0416 0x443be87830efe))) (q (q (w 0x260e17480b69303 0x261637786f90cc9 0x261e2fc85ef09b1 0x15824c4c6e50ae1) (w 0xc841aa498b8de6 0x263e38c8740931b 0x4744c8c7010af9 0xd2413883449327)) (q (w 0x44c08c801e932b 0x15ec3768580932f 0x16062f884910af7 0xcea4ccc47f0ac5) (w 0x26761de899b81e6 0x267e199833102cd 0x238a3e3c8330f8d 0x24524d0c8eb0d2a)))) (q (q (q (w 0x5324d1c94d03c6 0xe0446049a583ba 0x108414f49a78706 0x76c0a649a9882e) (w 0x1d124d6c3851357 0x1fea4d7c7190ed6 0x150c31349b1907e 0x26d638c87449367)) (q (w 0xa7a4dbc3e5135d 0x181c4c849b98866 0x26b448549bb8aa6 0x26b60a681dd1192) (w 0xdaa4dec4250ebd 0x191a4dfc7030862 0x23ba4e0c47d0d2a 0x22fa4e1c8c106fa))) (q (q (w 0x270e4e1837b070a 0x21ac433837910d9 0x125c33449c59386 0x245c4df88ee938f) (w 0x272e24b857e9393 0x15bc4e6c6dd0ea1 0x219c1bf886c939f 0x11e42af49a7934e)) (q (w 0x274e38c874293a3 0x83410a8955053d 0x275e24c857a93ab 0xa7a4ecc4070ea9) (w 0x1da44da49db847a 0x277e337894493bb 0x5344d581d11115 0x1ebe3d7810e93c3))))) (q (q (q (q (w 0xd124f1c1d10355 0xc2c14f49e58dde 0xb4c167835293cf 0x27a623c8566859f) (w 0x18c24f5c31908c5 0xc8419e49ed8a86 0xc8c3a8841293df 0x1a543a449f18dbe)) (q (w 0x1f4c40f880093e7 0xa7a4fac291098a 0xfa44fbc6850d76 0xcbc1a249f987b2) (w 0x141428489ce93f7 0x142618c845a8a0b 0xd2a4e7c499003d 0x1aec36849fd841a))) (q (q (w 0x28061ff836a93ff 0x280e0ed842508c1 0x5c42d083ad0e89 0x1e343ea4a0582e6) (w 0x154c2b047d58522 0x2826381836a940f 0xd9a505c9770add 0x283e20e8a0d8482)) (q (w 0xa7a508c3f10e89 0x181c4c94a138e3a 0x231c1c188de9327 0x285e0e88146942b) (w 0x15823d8c8390f61 0xdf446b4a198ba2 0xddc45f4a1b917a 0x12d250dca1b0706)))) (q (q (q (w 0xa7a50ec4b309ca 0x12642bf4a1f855e 0x288e2e785669443 0x177c30c4a2588f2) (w 0x28a6199801e944f 0x28ae12187070cd5 0xa7a516c23b06cd 0x1bec2b244298852)) (q (w 0x273e23889ce945f 0x28c649b81f31211 0x7a60f481e71215 0xdb2519c7130ea9) (w 0x1b4251ac6ed0df6 0x1c0c1b64a378d2a 0x1f4e3e982909473 0x28ee0ee85fb0c5d))) (q (q (w 0x1b5a51ec24504f5 0x13b43674a3f8ef2 0x126c514836c9483 0x167a514c2430e0e) (w 0x11820afc55d02be 0xc3c36c4a438632 0x25dc2b84a458d3a 0x47448d8996948f)) (q (w 0x2926384836c932f 0x292e08f8115003d 0x240a526c31904f5 0x1cc2525c9351496) (w 0x1cc2527c5ad0796 0x165437e4a518b5a 0x2956044814694a7 0x295e2918061096d)))))) (q (q (q (q (q (w 0x158a52cc5a10e61 0x154c2be4a5b890e 0x297e386873094bb 0x182a530c40706a5) (w 0x6ac28a860b8b36 0x20f43e54a638366 0x3e414887a314cb 0x29a623e864a94cf)) (q (w 0x2441488a650f2d 0x299629c84b68f2f 0xf2c19c4a6b88f2 0x29be372833a94db) (w 0x1abc26289b1105d 0x1d6a538c4091363 0x20e43c14a738e32 0xa7a53ac0110f9e))) (q (q (w 0x267a53bc3dd07de 0xdac0d981b503a6 0x29ee37a876494f3 0x15ba53ec3210671) (w 0x16fc2cf4a7f8bbe 0x1a843234a8182ba 0x2a0e20384428d43 0xa7a542c32106a5)) (q (w 0x61c1efc3df07e6 0x6b41d18434950f 0x1e343c54a898366 0x1e3619780e88f17) (w 0xd1421382b7053d 0x2a2e195896f068e 0xa7a546c3310df9 0x101c5424a8f8662)))) (q (q (q (w 0x2a4e38d86fc9523 0x136254ac41508b9 0x1b5c368850d0d3e 0xad43674a9788e2) (w 0x1b3c3538a998dae 0x2a76390829e9537 0x118c23083e71351 0x3fc09f4a9f83aa)) (q (w 0x2a8e291861a9543 0x1e0e3c287830021 0x1e1617082d908b5 0x1b4436b84e90d4d) (w 0x2a9e0ad81ae954b 0x4fa554c3ad0e61 0x1f5441b4aab80da 0x2abe07f813a955b))) (q (q (w 0x2ac61248a8f06d5 0x1bf2559c32b0685 0xa7c5588331074a 0x8fc14f4ab58492) (w 0x2ae61ff8752956f 0x1cb253aca750521 0x1f3c1484abb8d16 0x1ff63fe84c48f9f)) (q (w 0xa7a55ec3d5053d 0x167a55fc3ed07b6 0x1c7c3008ac182ba 0x2b1615b83449587) (w 0x61a563c6df13b1 0x1a8c3244ac9812a 0x7240de888a9597 0x2b3e36f8754959b))))) (q (q (q (q (w 0x1df63bf877d0021 0x15d23bfc1bd0c2d 0x1a2454e4ad181fe 0x1c7c3008764953b) (w 0x2b562eb861695a7 0x1d7256bc105027d 0x100c5564ad98e32 0x1d443aa82d50d5e)) (q (w 0x2b6e1908356955b 0x12da56ec5a10ac1 0x1b941ab4adf88f2 0x121c3254ae18ae6) (w 0x2b96372857295c7 0x502573c4310ec9 0x5640c14ae981ea 0x2bb604c80d295d7))) (q (q (w 0xcec577c6df0e61 0x2bce18f836a95e3 0x235257ac4870acd 0x1bf257bc8c70bbe) (w 0x3a257cc5570666 0x155c1998afb82b2 0x2bfe215876495fb 0x2c0647782431181)) (q (w 0x512581c07d01a1 0x21c06a4b0581fe 0x2c260ae8182960f 0x1bf2585c1d10291) (w 0x2c0a1d4c3a9074e 0xe7c1fb4b03812a 0x2bfe3908afe961b 0x53a05bc2e3016d)))) (q (q (q (w 0xbdc2224b0f811a 0x2c4e36e856e9623 0x46c2188a7b137d 0x2af61f08abc94f7) (w 0x2c1a58ac2b707f5 0xa541fe4b078636 0x1b442b43f987f2 0x2c5e23b856687fb)) (q (w 0x158a58cc083096d 0x6ec2224b1b8aa6 0x13a43684b1d878a 0xc4420c4b1f8dae) (w 0x6c2590c45d08c6 0x2bc06a4b23816a 0x2c9e04c8186964b 0x15e22f8c5f10af1))) (q (q (w 0x15fa594c5590bd6 0x2cae38481290ab6 0xa7a596c5530afd 0xdb2597c3d707ce) (w 0x27d2598c05b00ba 0x1992599c6ab0d5a 0xb841274b358c72 0x2cde37d8a3506d6)) (q (w 0x53259cc59702cd 0xc1c2304b3b809e 0x118c20d8b2e967b 0x2cbc54a4b3f88c2) (w 0x2cfc1898307053e 0x2cfe29b8630952b 0x23a44c34b418b8e 0xc4c4d4498791ba))))))) (q (q (q (q (q (q (w 0x18ba5a1c45d08c6 0x47c1274b458bea 0x2d1e1b4836b05b2 0x19b25a4c083029d) (w 0x2d363548b4b8912 0x2c525a7c5a10acd 0x2c561a383450736 0x117423183111351)) (q (w 0x2d4e05782ea96a3 0x105420d8313053d 0xda25aac45d08c6 0x105414f4b578492) (w 0x2d6e0ad83aa96b3 0xda25aec5c30e91 0xd2a5afc703083e 0x1aa43314b61805e))) (q (q (w 0x2d960ad818296c7 0x1d0a59dc0591675 0xb6c50f4b678d2a 0x2da60288668943f) (w 0xd141a5832d143d 0xc43254b6b88c6 0x2dbe37c834696db 0x425b8c5430dad)) (q (w 0xb9c36a478b8f16 0x19a25b9c30708c2 0x2dde31c8b758e0a 0x6ca5bcc24b06d9) (w 0x2b406a4b7b815e 0x10a6217842896fb 0xda25bfc21f068d 0x10bc3ae8b8185ca)))) (q (q (q (w 0xdb25c1c7030e32 0x2e16195896f05c2 0x25ba5c3c70716ad 0x2b141a34b898e0e) (w 0x2e2e2f98990958b 0x53a5c6c6ed0ac1 0xb8c0d94b8f8c4a 0x61a5c8c42d06ce)) (q (w 0x2e145454b938066 0x107c381896e9517 0xcac5c18a76972b 0x2e5e54e875c9707) (w 0x158c5ccc47d0449 0x150c25a4b9b868e 0x78c4d48460973b 0x2e862e18560973f))) (q (q (w 0x2e8e34b847b0c8d 0x2e961f483d9053d 0x2b625d3c48916c5 0x1d7216fcba505be) (w 0x10741b34ba98dea 0x2eb638687529757 0x22225d7c49b1739 0x2a725d8c901078a)) (q (w 0x2ece3b1875f0d76 0x2ed64af83c5112d 0x2ede195811b137d 0x1acc57f89b91765) (w 0xc4c23149b98dfe 0x10ac3af4bb987c2 0x1d0a5ddca9d053e 0xd145b586f50d06))))) (q (q (q (q (w 0x1d8a5b5c3e508ba 0x8923b0c7610dd2 0x260a3b1c0330572 0xd44bd451f8a3e) (w 0x2de02a80b692f7 0x1b12392c6890e49 0x11c425246c58d0a 0x18ee23a863a894b)) (q (w 0x2e52353c6830d4d 0xddc5db498386e6 0x1a4e33d8692972b 0x8e2348c67b0d21) (w 0x7e411b423983f2 0x15462358550846f 0x1ac2247c469091d 0x19f435746b18cfa))) (q (q (w 0x18de33f86368d5f 0x283a105c1f70415 0x1ec51e4a0f8256 0x2c0e0f28b02947b) (w 0x2a5a558c7071561 0x77c5a84297852e 0x2cde3768b36952f 0x1412514c4711451)) (q (w 0x115416f45058bca 0x115633e8b3285bf 0x2ad216ec2dd12f1 0xc844f849798e0e) (w 0x26060fb898093e3 0x423c4c7890021 0x1e1c00847818f02 0x1e1e3e582908023)))) (q (q (q (w 0xa423e5c7cd0521 0x1fe426242918fa2 0x1f463fd84c48f9b 0x13123fcc7ff0989) (w 0x200c26247fb9002 0x1ffe4068550898b 0x1542400c80f0aa1 0x202c2a848039022)) (q (w 0x18de41086368aa3 0x1c5a405c8410e2d 0x20f43f247179076 0x1eb641e87ac8fcb) (w 0x1f323c3c83d0f0d 0x20f42a847cd907a 0x1c5e41e87168aa3 0x209a3dec83f0f79))) (q (q (w 0x20fc3c0480d907e 0x1f2e41f87ca8f03 0x1e4a3e8c83f0fa1 0x20e43d247939072) (w 0x1efe41c87be8f4b 0x1fca3e2c8390f89 0x20e441147f39072 0x1ffe41c87fe901f)) (q (w 0x1f6a3cdc8330f35 0x20cc00847db9066 0xa4641982908023 0x1e523fcc8330ff1) (w 0x207c3ce4795903e 0x1ea640f87a88f3b 0x1fd23dbc81f0f6d 0x207c40447f5903e)))))) (q (q (q (q (q (w 0x204640f88169013 0x1e2240bc81f1039 0x207c3fd4789903e 0x1fbe3f887ee8ff7) (w 0x1eaa3d0c7f10f41 0x1fc43cf47ab8fe2 0x1ee63f887b88f3f 0x7a267c4cf003d)) (q (w 0x11bc00f447388e6 0x1fc6455801e88df 0x7a40ec92d003d 0x11c400f446588ca) (w 0x11d623a801e88e3 0x7a264c4c9003d 0x231400f44d589aa 0x2086491801e903f))) (q (q (w 0x7a411c907003d 0x24d400f48279262 0x20e648d801e9067 0x7a41dc8f3003d) (w 0x21c400f483d924e 0x210648f801e907f 0x7a438c8dd003d 0x223c00f485390a6)) (q (w 0x7600e84d8803f 0x136200bc01709b1 0xde4507401b8036 0x18de0fe863689b3) (w 0xb7a447cab106cd 0x1e45d742df888e 0x155c23f8472888f 0x22ae2e185610ace)))) (q (q (q (w 0x23161de83bf1139 0x2376192832314e9 0x23ce19f833b0406 0x150c483c47d096d) (w 0x2b1401782249237 0x120425b491f868e 0x45423749238a86 0x1c1c3344927823e)) (q (w 0x6a498c243125b 0x1d1249ac5ed0bee 0xabc1144a0f857e 0x29d61228a3d04f2) (w 0x1c8456283fb0689 0xcbc1a34ab18dea 0x10a45044ab5842a 0x2d4635986d09667))) (q (q (w 0x47c49384710965 0x84c1a34bb7822a 0x221a5dfc32b177b 0x11ca5e0c3bf078a) (w 0x189a5e1ca350482 0x11ba5e2c5f70a62 0x2f1e2b385610aae 0x207a5e4c6b31309)) (q (w 0x19925e5c11f022a 0x2f3e3598bcd8486 0x2e9416f842308c1 0xc141888b5885bf) (w 0x11825acc46308ba 0x17443a24bd18836 0xb7e16f845c97a7 0x19b45eac6a90ea5))))) (q (q (q (q (w 0x61a5ebc6f10e16 0xad45094bd98ec6 0x1d7a509c7490e8a 0xcb41a24bdb8e32) (w 0xc44182829e97bb 0x2f7e08087828623 0x2d6a519c5db1465 0x15645404be1865a)) (q (w 0x3a2540c71b0bfe 0x2f962ad8be3824e 0x21625f3c159065e 0xca41aa4be983be) (w 0x185a5f6c10117d7 0x181c5ed4bef8bb6 0x1c045ed4bf18e02 0x1074212890297e7))) (q (q (w 0x2fde1b98ab297eb 0x1d125fcc6e506a9 0xa443f04bfb8e3a 0x443d343d387a6) (w 0x1e9e2d28bee8023 0x2fbe42781d31115 0x27424bfc49112fd 0x3ac3c44bfd8b9a)) (q (w 0x6c00e882297ff 0x1b7c1a94c01802e 0x301611783569807 0x25a400b801b1065) (w 0x25403f80d6980f 0x302e3b58bda9813 0x117a5bec07516f9 0xdcc22c4c0d884a)))) (q (q (q (w 0x2b404c80ce981f 0x304e1b9836a9823 0x2f7a607c41d181d 0x4c44194bdf820a) (w 0x305e09689d6982b 0x19ec340872f12c5 0xf3e3ee83ce9833 0xe4c20882910fd5)) (q (w 0x3076340872c9837 0x1b9a510c12d1441 0x18142bd4c1f864e 0x308e38887309843) (w 0xb2c3a943b98772 0xb2c3ab4c258592 0x1dac4e94c278592 0xd24195838c9853))) (q (q (w 0x300c6124c2b8696 0x3032601c2c9058e 0x1e1c3eb4c0d8ede 0x14a43e68804985b) (w 0x1c1424b8578900b 0x1a4e1538692985f 0x30c619583730689 0x29725a9c42d16a5)) (q (w 0x1d9c5394c338e12 0x30de2188bda986b 0x30e6384812f14b9 0x107c22d83e11765) (w 0x209a61dc76f06e6 0xd6261ec1310252 0x307261fc2c9058e 0xa943994c1d8cf6)))))))) (q (q (q (q (q (q (q (w 0x310e1d98c229883 0x3f2622c1df1819 0x75460640118022 0x2dd624b8b74988f) (w 0x2aca624c6b30dad 0x14a2625c37307ca 0x116a626c4c1097a 0x1dd44774c4f883e)) (q (w 0x3ac2d94c519202 0x1ff43fc8783102a 0x24bc3ba890498a7 0x315e34e89a898ab) (w 0x31661a486f50e89 0x19ec34987d51059 0x1a0433e87508d27 0x317638a875498b7))) (q (q (w 0x1dd448b4c5f8806 0x1dbc4b54c618ece 0x1d82631cc61122a 0x151c3694c658d66) (w 0x31a624b866298cf 0x154c2b24c6b8d66 0x186427f875098db 0x100c2204c6f8bc2)) (q (w 0x304e1958c1298e3 0x2b5a639c03708dd 0x6c4104ad780ce 0x310263ac017003a) (w 0x1acc3b24c41854e 0x31e62a989ca98ef 0x19aa63dc25706ad 0x30aa63ec7010d66)))) (q (q (q (w 0xffc3aa4bd997b2 0x30064898c0098ff 0x1d52640c3150da9 0x1c543a94c838bc2) (w 0x158c27585d4990b 0x322635c8a72990f 0x322e1f7869d13a5 0x158a640c6a91901)) (q (w 0x14d40694c8d88de 0x1aa455c4c8f8162 0x21142e8885e9573 0x324e09688209923) (w 0x11c264ac7671369 0xc4c22f4c97803a 0x1dbc21281d51766 0x1fec41586909933))) (q (q (w 0x327641b86ae9937 0x151c6048b7d1041 0x328634586d8993f 0x2b562a98ad50af1) (w 0x2b52651c1d3193d 0x125c3828a070b42 0x2b5633a867312a2 0x1b62652c4190eb9)) (q (w 0x327a62bc45f18ae 0x243442c8be7063a 0x6f40e481c7112a 0x2b5633a8ad5036e) (w 0x31c264fc6b30cc9 0xbcc3e94c718766 0x10242214ca785de 0x1adc12486649953))))) (q (q (q (q (w 0x322e3b38c8a9957 0x107c61d83131765 0x20e261dc76f0e06 0x24fc00e80170036) (w 0xdcc20e845a995b 0x32c633a8938995f 0x1fac2094ad595aa 0x32d637887649967)) (q (w 0x26641978ac51735 0x1264098857e9737 0x11e42574cb78e12 0x32ee62f89f49973) (w 0x2eca563cac706a9 0x2e5a65ec76f0832 0x1dbc18983070832 0x32fe1f18c30972f))) (q (q (w 0x1482660c8350d5d 0x77c22f4cc38a5a 0x77c62b4cc5863a 0x315e3ba831d0a8e) (w 0x1acc5cb86b3163d 0x154c6174cc78ede 0x33263548750985f 0x342665c4970969)) (q (w 0x2c429a85d503a6 0x1c743a14ccd89a2 0x334635b866a999f 0xa7c53b869d0e85) (w 0x335600d8c7299a7 0x335e3ad86f10cc5 0x33662d683c50e61 0x336e2f085db0ff9)))) (q (q (q (w 0x337635a84930cd5 0x301e4b4801d180d 0x1d5a66fc5a1140d 0x181c4994ce18d52) (w 0x33962d0861699c7 0x185a673c5270c35 0xc1c14f4ce98b5a 0x33b622d8ceb8626)) (q (w 0x33be2c186f70cd1 0x325e2488499192d 0x33c61a4876302fd 0x2662679c30901a5) (w 0x18142bc4cf58aa6 0x101c5634cf78922 0x198c172824c958f 0x1a1c31d4cf98cd2))) (q (q (w 0x12d401884ac8c77 0x16562ca872499f7 0x1d4267ec55b08e5 0x10ac3ae4cff8e1a) (w 0xc541848a9d053e 0x340e35c8a9a9a03 0x341634d85cd131d 0x341e18480af01a5)) (q (w 0x342635d84330eb9 0xd125abc42d16ad 0x340436b4d0b957e 0x33b65ee8cec9a03) (w 0x9da616cc2d05f5 0x8cc1a94d0d80c2 0x8d41ab4d0f880a 0x1f4c3e7878917be)))))) (q (q (q (q (q (w 0x2b404a88229a23 0x2332689c0d501ae 0x1acc3694d158cde 0x346617a84449a2f) (w 0x1cca68dc23b06d1 0x90c63e4d1d8d16 0x17f42bc4c7d892e 0x348609388209a3f)) (q (w 0x1cba635c70118d5 0xb40544d23877e 0x18ba016c0d301aa 0x1292692c5f90a56) (w 0x14542524d278a32 0x34ae03c881e9a53 0x207a696c70315b1 0x1d02697c1130232))) (q (q (w 0x175c2b74d318ee6 0x34d62e185669a67 0xb7a69bc6950e81 0x2f4216fc41f0e06) (w 0x2d541ec8ba519d6 0x2de63838b7896ab 0x2e5a69cc6fb0ac5 0x29625cbc6ff0d66)) (q (w 0x1a2c3274d3b875a 0x2da60278b689a7b 0x207a69fc6970db1 0x48c2be4d41822e) (w 0x116c3658c289a87 0x1b2e56c86bb174a 0x2b62614c24706cd 0x1dd45aa4d458ed6)))) (q (q (q (w 0x351e038881e96ab 0x11726a4c07908e5 0x53a6a5cbb90832 0x2e626a6c149009a) (w 0x2b141124b9988fe 0x354604c80d69a9f 0x19226a9c5550ac9 0x18e43234d558c72)) (q (w 0x2e061738b809aaf 0x3566092812b103d 0x93a6adcb990acd 0x17444d74d5d80b2) (w 0x14142854d5f87d6 0x142e23e855e8a0b 0x93a6b0cd5b068d 0x150c36c4d6385b2))) (q (q (w 0x359e0988b2c9acb 0x35a62d185d90c2d 0x35ae1e18c410889 0xd4a6b6c5430c5d) (w 0x15ca6b7c1f903f6 0x11ac2348d718212 0x27ae1bf89ea9ae7 0x118c22e83a3143d)) (q (w 0x35de31c86fc9aeb 0x53a6bcc4071265 0x6f430d4d7b8102 0xd141978c729afb) (w 0x3cc09d4d7f8696 0x72409d4d81837a 0x165c2ce85609b07 0x361635d87608b3b))))) (q (q (q (q (w 0x1b9c3b7870d1265 0x24926c3c46d08d6 0x1d6c3598d898cde 0x11ac373870d1266) (w 0x24626c5c92108da 0x11fc2b34d8d9ae6 0x24cc38089bc9b1f 0x11f449049bd8e1a)) (q (w 0xa8c148880a9b23 0x111420284070802 0xef40e184410672 0xc8426189291152) (w 0x1d9c6bc84409b27 0x35e63a38741075a 0x1e5a6cac5490c59 0x5d46b58445017a))) (q (q (w 0x16b40e183c50c36 0x12ec00289291152 0x5d637f8c76817b 0x11a4358865d124a) (w 0x20dc499846d097e 0x22a46b584bf8faa 0x101c20283ff1252 0x1f40a346b18802)) (q (w 0x1ac40e588510f2f 0x2bc42846b183a2 0x24ac15082f5053e 0x18443948445097e) (w 0x5640d984650d62 0x2f4446815b03a2 0xd442eb86e70e16 0x15cc2b780ff069e)))) (q (q (q (w 0x24a4454846b08d2 0x10141ff815108da 0x2a1a358c401080e 0x2a1e4958095015e) (w 0x2e3638c8b8d0ec9 0x15ca28fca870a3d 0x147c0d98c7781fe 0x5642e88465171a)) (q (w 0xffc235846903a2 0x31da28fc4071266 0x5c263bc46b08d2 0xa4407d808f0782) (w 0x364c38b880b0f46 0x11a42b9834f0dce 0x1449488a908d6 0x23e261846d001e))) (q (q (w 0x1004203840502a2 0x101c202808e869f 0xbd425f408f8802 0x198a25fc9291152) (w 0x1bfc35f84c38926 0x2234099834e8e2f 0xd3e358892f0a3e 0x24ac0738bfd0039)) (q (w 0x1e5e3cb84649017 0x7640d980b11016 0x31dc1ff834f10a2 0x22340e186b1125e) (w 0xd3e358892f0a3e 0x17441f88ac908c9 0x72c446885102b2 0x34cc1a7451f8386))))))) (q (q (q (q (q (q (w 0x1d121a7c46b08d2 0x19d449046b18ece 0x24407d81729017 0x329c17b879d0f52) (w 0x3c00289291152 0xcbc0b340fb8976 0x230c1c18345065a 0xef41d888db01f6)) (q (w 0x32542d085d1111a 0x110422183ad054a 0xd2a0b9c13302a2 0x1d6a3cec383042a) (w 0x29fa3adc6ff0d66 0x24ca6cbc46b08d2 0x5ce1a78d9702e6 0x61c1c3830107bd))) (q (q (w 0x2a1c04a8145019e 0x263423280ff00fa 0x214446d81590ba2 0x70c0e5851f111a) (w 0xd3c4958173036e 0x5ce478859d120a 0x184462082c714cd 0x10fc19d87110386)) (q (w 0xefc54286e70882 0x24a4454846b0642 0x147e236800f000a 0x223442881590f2d) (w 0x1e5e0db81c30396 0x35c0588541002d 0x214403e8095019e 0x744176892b05ee)))) (q (q (q (w 0x230c1c1897094cf 0x22340ac846514ce 0x110c22083ad078a 0x3fc28f88db0f2e) (w 0x5cc49785730ade 0x16742358469069e 0x5ce48288f10266 0xebc08887b10f9d)) (q (w 0x2c49488a9131a 0xe0c1a2434f801e 0xc7c66f80fb1186 0xf4c3d9811106aa) (w 0x2c49488a90522 0xeb448c8151001e 0xa94601834f11b6 0x2e09984410886))) (q (q (w 0x11ac007c397183d 0x31cc1a440fb88da 0x1b9c58d8be7063e 0xf1438688db111a) (w 0x11ac601800b069e 0xeb448c813308da 0x110407d8443054a 0x4462a989928017)) (q (w 0x2464005834f9266 0xe5e08e87968017 0xe5c0058407069d 0x2e48c8905123a) (w 0x11b423583210dcd 0x24740b9800a872f 0x1c14634400b91e2 0x11ac234857282e7))))) (q (q (q (q (w 0x159c01881468f2f 0x24640ee879701fe 0x15823d8c00b140e 0x1ec63d8846501ce) (w 0x1d823d9c2610cc9 0x11924c9c6b90bee 0x14c4533c01d002e 0x307e49584e7150f)) (q (w 0x297a51dc76d1475 0x1714497888d078a 0x28ec49985a10b86 0x167400587b1183e) (w 0xf8c0b3400b920a 0x19d446147b1873e 0x31060ed8148983f 0x76c5a44d9981be))) (q (q (w 0x36660058d9908ca 0x76c6cdc083028d 0x1c142bf4d9d88ca 0x125c31c8cf89b3f) (w 0x24944908da18e0a 0x368e46186730cea 0x36960058d99070a 0x158a6d3c2bb0441)) (q (w 0x36740738da988fa 0x19d42b9892101fe 0x369448c846b08d2 0x2c6cc83851186) (w 0x36661f587488017 0x52a501c3191405 0x5644464d9d811a 0x272e38289ca9b4b)))) (q (q (q (w 0xd2a543c53d150d 0xbfc5cf4d759aea 0x24ac6ba83e1157a 0x8541bf834a9aeb) (w 0x35cc6d189189b57 0xd2c1bf88f11b5b 0x36be1f2800b10de 0x36c62328213183d)) (q (w 0xd146d9c37f183d 0xf944908db101ca 0x36d46d58dac9b6b 0x2c43783e51b5e) (w 0x2e642b14dab91e2 0x85423280e71b5b 0x35d26d7c21f0436 0x35d63bc837f03c6))) (q (q (w 0x1b7c3858d871379 0x185c48c85d70e62 0x24742d681bd1ae6 0xeb41f1888d1aea) (w 0x19d4461837f068a 0x24846d8892101ca 0x23c4005886f1b5e 0xd2a6bacdab125e)) (q (w 0x361e49087b11b66 0x24926d5c66f1241 0x37c6c68dab1396 0xd226c3cd8701ce) (w 0x36a437d855b0f62 0x23c42ce8d751b0e 0x1d823d8c00b10de 0x1ec46c64d758bf6)))))) (q (q (q (q (q (w 0x1ec6478800b10de 0x361e35c86090ec1 0x2494617819d1395 0x1d1a6d7c5530cde) (w 0x36bc48c4db18ba2 0x2c4378daf9ae6 0x1d0a6d9c92111e2 0x36d6351871907d2)) (q (w 0x1dac6da841917e1 0x281c48c4db59256 0x1c2c3734db79ae6 0x36ee236846b1b73) (w 0x1e6412b87bf0415 0x2ec3a68091150a 0x281430b861b078e 0x27bc37381410676))) (q (q (w 0x16842e1891d037a 0x11b4002846b1b6e 0x24cc31e81510976 0x3cc6b989191b6a) (w 0x31541908dbb111a 0x154c50c8727086e 0x26f2002cd731232 0x24cc385876f19c6)) (q (w 0x11b423586e70e1a 0x144978d731232 0x1ec446d83211b66 0x16478800b10de) (w 0x1192048c3211335 0x2e2c2b180df090e 0x24cc05e8553123a 0x110420284070802)))) (q (q (q (w 0x54444681bb078a 0x2ee4378d731232 0x5ec1a486f915c5 0x119410f848718da) (w 0x21bc6b9891902b2 0x1cca0bdc9050176 0x7fc63685a11a7a 0x5642328339090e)) (q (w 0x5ec46d8321077e 0x24146b989190176 0x36bc49040bb90de 0x2c43780050176) (w 0x1a4a05dc92f11e2 0x110432180fb054a 0x11b423388a90886 0xa7c49082c50976))) (q (q (w 0xe340ff820d042a 0x11041d683450692 0x3ee48288f11256 0x101c4998ce31321) (w 0x23c46b9891901f6 0x21bc48281bb0e4e 0x5ee31c8a6881f7 0x3ea233c47d0c9d)) (q (w 0x2c0ac888d02c2 0x37c07380bb000a 0x364c6d240e581ca 0xc84236846b0dce) (w 0x39c2e5856081f7 0x39c4ce888c81cf 0x236c07d891d0642 0x23c4005886f01ca))))) (q (q (q (q (w 0x2ec3938005120a 0xd24109838c81cb 0xc844ce40e7868a 0xe7c07388db01f7) (w 0x16740b48167074e 0x394232886f120a 0x16478800b000a 0x1444685d11b6d)) (q (w 0x23c4005886f0176 0x2e0ed845c800b 0x2ee2be85150afd 0x2952072c5d11119) (w 0x174450340e783b2 0x15842758562874f 0x1a4e64385608977 0x110a3ccc31108bd))) (q (q (w 0x125c50e47b185ee 0x26764958a869323 0x2762502c5c50c55 0x2a1e4998a558e1a) (w 0x18ba643c5f51231 0x16c2be4d3d83c2 0x127c2bd4da58af2 0x175c52a8ce29b5f)) (q (w 0x36d634a86489b67 0x1b5a6dbc47d0c8d 0x177c52a4dbb8636 0x36fe190833a9b7b) (w 0x370603b838504f5 0x1e5c07f81db028d 0x24146b9886f00f2 0x1bec39e83449b87)))) (q (q (q (w 0x23a6e2c5630ace 0x35cc2228443078a 0x16b41dc80bc811f 0x23c1788767125e) (w 0x6dc0e88851111a 0x365c499814701ce 0x35cc437879701fe 0x23c40028dc302a2)) (q (w 0x1e46b8886e817b 0x142358469017a 0x175c60b40bd91e2 0x154c2b085a10c2e) (w 0x371e302801a9b87 0x12b26e4c55317f9 0x181400d853908f2 0x24ac24c8c170b36))) (q (q (w 0x373636f83549b97 0x2f448c8dcb0009 0x370e6e18918817b 0x370c0e183a71119) (w 0x15ec2cd8dc69b87 0x31026e3c4991b92 0x4846e34dcf8702 0x374629684b69b8f)) (q (w 0x24ba6e9c4991439 0x236c1cb870d1b8e 0x24cc090892b1b9e 0x165c00d4dc78222) (w 0x15ec2b0849f0976 0x4844958a550bae 0x370c4974dd58aa6 0x24141a785691baa))))))))) (q (q (q (q (q (q (q (q (w 0x1bcc3a2434f9b8e 0x23c41a780049b87 0x371e08c8146869f 0x110410a83bd11b5) (w 0x8ac1a8892104ee 0x1acc492865d0cde 0x23c17682f71186 0x1d8444688510d52)) (q (w 0x62c0e881d9120a 0x11b46e381b703b6 0x24cc03c879702a2 0x11a42b785d714fe) (w 0xc646e0408f88d6 0xd3c047891882a3 0x23e05e88f1000a 0x246205ecd7315a9))) (q (q (w 0x185c2d08d7318da 0x37063028c16869f 0x21bc6b98dcb1231 0x23e478808f000a) (w 0x36926e5c7730e89 0x11026eac6e90de6 0x17d460b4dd78376 0x376e6b989191bb3)) (q (w 0x21bc0ee80791b8d 0x14047891d1bb6 0x1714316400591e2 0x371e18c86d8811f) (w 0x11ca6edc47d0acd 0xbc256855700a2 0x246c23e850b14d2 0x2a1c4974ddd8a86)))) (q (q (q (w 0x1de43b9876d120a 0x2a1e31486310bae 0x142a4cec01b1339 0x2f1a6eecddd0dee) (w 0x2f1e23f814b00b6 0x45c197855b01d1 0x35c40ee886e9bbf 0x150c543846b08d2)) (q (w 0x24646658d889bc3 0x15826c4c5431bc2 0x378e2328de18aae 0x24846c4803100f6) (w 0x248460f88f11bba 0x2146f14d899bba 0x362460f84b700f6 0x36266ee89210a86))) (q (q (w 0x36226eecc2f1249 0xbb46504de38b86 0x22341e284450e66 0x16846f1892f0b8a) (w 0x36243128623036e 0x189638e8cea8c47 0x188e31181e31209 0xe044378d73190d)) (q (w 0xeaa1d2c3a508ba 0x188c00283a5082e 0xcb41838abd0ef2 0xe96478892b19d6) (w 0x146c20bc01b14cd 0x24ac36c86d709e2 0x362430e83a50b22 0xb8423043a58ef2))))) (q (q (q (q (w 0x35b230ec30304ea 0xe963118779074a 0x2672533c695199d 0x139c4cec5311256) (w 0x17141e2888c990f 0x24bc499870d0e62 0x32862d087730eda 0x170c48c8db3125d)) (q (w 0x175c23584690ade 0x16d46438ca10c5e 0x362447883a5120a 0x24ac20b43a58c46) (w 0x188e0908dae882f 0x51a650c0831245 0x155c6d44ccf81fe 0x378e2fc86289b5f))) (q (q (w 0x379629e85c9150d 0x24626f3c407087d 0x167c2eb85eb0ade 0x11ac23483970e16) (w 0x2a1c4ce8555000a 0x236c0eb8de50b8a 0x1d822f5c8f1074a 0x18ba4cec50f0a22)) (q (w 0x21bc0ee8c870eda 0xcec49980f30bee 0x24bc20b83cb0e1a 0x36242e185b50b82) (w 0xc842f5888d072e 0xe961d288db11e2 0xd522f5c4930959 0x321e1908a87880e)))) (q (q (q (w 0x17ec69e4d898212 0x37961df83389a7b 0x247a6f4c55b1395 0x26c06b4deb811a) (w 0x33ac36c4ded8a82 0x19bc490869514ce 0x148c2eb8c2f124a 0x22340de861b0c2e)) (q (w 0x246449585a10ba2 0x23c41d2891d1ae6 0x37c629686d69bdf 0x33ac14f8df38d7a) (w 0x1c7434e869b082e 0x37bc3a287490e36 0x14443684def9256 0x236c048888c9beb))) (q (q (w 0xeb41f283eb1bef 0x23c44978c551bde 0x338c65e4c55920a 0x24cc380892b0526) (w 0x2af45978df69bdf 0x241449583ad1bde 0x37be4788d731232 0x185c38585d71379)) (q (w 0x24642d681bd0e62 0x23c41d2891d1ae6 0x22346718c98937b 0x1f7e3d287de99c7) (w 0x24cc3808ce31209 0x23c46f78d731232 0x37be38f869299c7 0x1c9c6fbc4250ebe)))))) (q (q (q (q (q (w 0x185c2eb81690aa6 0x1c0467181bd0b5a 0x24746b989191266 0x24144788c55074a) (w 0xf8c0ea818299c7 0x185c2d085ad111a 0x1c341cb88db000a 0x37e647883a5123a)) (q (w 0x22341f185cf0305 0x105c6fc81b7037a 0x142eb86050bfe 0xe5c46d8d731232) (w 0x23c41d2891d0e1a 0x27ac4ba8dac9bf3 0x141f181d50692 0x35cc48c8553120a))) (q (q (w 0x11b423586e7063e 0x338c386839711b6 0x2f26fdc8f118aa 0xdfc4618dad0436) (w 0x26f41d68349068a 0x154c4828dfb111a 0x1b9c18f8d731232 0xe5c46d846d08d6)) (q (w 0x247462a8ce30e1a 0x11924dec8f1074a 0xc7c60b8be319ea 0x24cc3868df90dce) (w 0x24642a989bd0ede 0x11ac4828c551ae6 0x26f6478800508da 0x30b649488a91859)))) (q (q (q (w 0x33d4232832f17c5 0x6a5f1c553000a 0x158425d8cdd0b22 0x24943828c2f048a) (w 0x24ac10a89210cde 0x36a405e4c558aa6 0x24744788c551186 0x31565f18553074a)) (q (w 0x16842eb8dd50b3d 0x14b430d8619082e 0x1ec50e84b50a46 0xe9448e80050932) (w 0x24744de81c90aa6 0x369224ccbe3074a 0x29a41a786eb0bae 0x126446180bd08fa))) (q (q (w 0x26f40e488f118aa 0x2f8c2a983a5123a 0x305c2eb834e817b 0x26f40e488f108fa) (w 0x355a1a7c3a5123a 0x2f46c6449988fa 0x3946bc40bd91e2 0x23c439386951b26)) (q (w 0x39638583a5123a 0x9d4616822b097d 0xbb40ff82a317c7 0x111419c83ff080a) (w 0x1c343888db30882 0x724072892f077e 0x1c2c09984370712 0x24746b98919072e))))) (q (q (q (q (w 0x236c19089bd074a 0x39612988f1017a 0xbb40ff820717c5 0x111419c83ff080a) (w 0x1c343888db30882 0x1c2c4788321077e 0x18146ee4be384a6 0x35e434d84170cde)) (q (w 0x364c44685d11502 0x3944908be3125e 0x4cc21b83890392 0x35cc48c83970e16) (w 0x236c4de83a5123a 0x368a05ec8f1017a 0x230c33a8921069e 0x23c46b98919017a))) (q (q (w 0x133c03c84b2817b 0xd3e23e84ac81cb 0x1b424dec4910a5a 0x1bdc6d44be38d7a) (w 0x12d2616c47d0c8e 0x24940468c558926 0x21bc33a866f1186 0x1a546164ce3817a)) (q (w 0x30b46718920985b 0x70c2204ce38a5a 0xffc21289051af3 0x16ec67184169b1b) (w 0x45c2324ce38b9a 0x147c4824da38242 0x1d943b783ff1b4b 0xe9448e85d71b16)))) (q (q (q (w 0x18f43858321017a 0x19bc49286b30dfe 0x23c41cb870d1266 0x15bc08889189b17) (w 0x11ac2348d8b1b5b 0x1c3449980bd10de 0x338c49788f1072e 0x11ac2348dac9b17)) (q (w 0x368a6d6c0bd10de 0x154c380857d14b6 0xffc2128da494b7 0x2f447883a5123a) (w 0x147c1a8865c9b4b 0x1aa43598905124a 0x11a43af87650ede 0x23c41d2891d08da))) (q (q (w 0x36a228fc5d7017a 0x1e5c6d2851f0dda 0x36b42eb8a5b1232 0x24cc38580bd10de) (w 0x24bc47883970e1a 0x147e6c5892119c6 0x2f4437811d028d 0xc403c846494b7)) (q (w 0x6dc6ef8b1b14b6 0x11a42b786171232 0xe9448e800508d6 0x21ba018c0bd10de) (w 0x119252dc0bd03b2 0x377c4cc8da313ae 0x2f443780050aa6 0x12fa4ebc0310bae))))))) (q (q (q (q (q (q (w 0x1114385840506a2 0xf143988d8d0882 0x214444689050772 0x6dc52d81d103b6) (w 0x24cc3cb80bd10de 0x11a41d2891d14fe 0x1e321dcc8f108d6 0x20c23284bf8aae)) (q (w 0xee40d681470096 0x275c48c879701fe 0x175c05e886f000a 0x168428f88db0062) (w 0x1192018cce3125e 0x2ad4025c0770102 0x147e1c1821504fa 0x198c25a8511082d))) (q (q (w 0x11e437686f70aaa 0x2342b38561178e 0xe0c018866f124a 0x1192428c0bd10de) (w 0x2b8c196827913b6 0x2dbc1a382b10096 0x8543ce851f156a 0x24ac1c188511242)) (q (w 0x2482025c0bd10de 0x12c46186751bb6 0xc42b0404b8062 0x11f46d5451f8aa6) (w 0x16b4446479d924a 0x36940d783b903a2 0x1e5c2b780ff0bae 0x24641cb870d1266)))) (q (q (q (w 0x24bc02588db0a3e 0x2474002846b08d2 0x2f443788f1074a 0x10cc1ef81828097) (w 0x1449581d1035e 0x12c01880bd10de 0x1e5c07f8a7f1266 0x2474234856f0bae)) (q (w 0x6ba1dcc46b074a 0x364c482842503b6 0x3fc2eb83b9111a 0x29fc3cb856f1266) (w 0x142358469072e 0x1c9c05e886f11e2 0x2f61d2891d0096 0xba41dcca771929))) (q (q (w 0xc4025892b171a 0xee2002c005036a 0x15bc2eb80050866 0xc4235892b08d2) (w 0x31dc02580bd11b6 0x146cb8932800b 0x2462002c3a5123a 0x31b2002c0050a3e)) (q (w 0x2cac072403188fa 0x144958c97082e 0x119419980e88097 0x15642be8cb70b36) (w 0x1409187090096 0x156c6d4404b94ca 0x12e025807908ca 0x230a05ec5590af9))))) (q (q (q (q (w 0x125c492837d0ce6 0x52c00280830966 0x14091804b0106 0x1c240918a5c8097) (w 0x192c017846481cb 0xd9c37c8333009e 0xdb20dac00506d6 0x369c32342e98666)) (q (w 0x11921d2c6f70c96 0xee604180791b5e 0x1cca20bc543096d 0x170c2e2892f118a) (w 0x1ce42ea451f8b42 0x24cc21481d10ebe 0x51c28f891d14fe 0x15cc2b780ff0bae))) (q (q (w 0x874345856709e2 0x15541d2864b0c8e 0x158c37686f30dee 0xdf448288db0772) (w 0x24ac234837b06ee 0x12c48c800508d6 0x10c40da814a8773 0x29fc07f89330e06)) (q (w 0x1423584690ae6 0x247402589190772 0x147e1de8440836b 0x24641dc8c771349) (w 0x2772025c1b50096 0x7740a4459b8b8a 0x6d61dc81b50f2f 0x13408a808308c9)))) (q (q (q (w 0x12e002804b036a 0x5320dac24304f1 0x27ca1dcc11f00f2 0x1c241b848518ee6) (w 0x1a543b3874091e3 0x1acc53d49a58e32 0x1c1c2eb85df1266 0x11a4492856f000a)) (q (w 0x12c490866f08d6 0x275c1be8c1e93af 0x275e0258921000a 0x275e4eb8b1b1231) (w 0x19d449282431185 0x12da4edc0050cde 0x230c2a18a5b811a 0x247402589210cea))) (q (q (w 0x1da44c7404b93ae 0x90c1b649d78b86 0x2e3618f833a94f7 0x19a25e3c5d70c51) (w 0x249446186f91452 0x276c337867506da 0x1423e847f1242 0x1c1c3ce49db8096)) (q (w 0x1e76025800513b6 0xdf446186751b21 0x1e7602580050f3a 0x143ce847f124d) (w 0x2340a6404b8096 0x276e6f5814a8f3b 0x88260fc5f71911 0x10c41b84c6d8572)))))) (q (q (q (q (q (w 0x18e44e04c778e06 0x338e1ba83449913 0x340a6c5c3bf0881 0x340e3b684c70a62) (w 0x2f826c6c98906ad 0x2a7455f8be18856 0x364618a8309053e 0x15ec2be84a319f9)) (q (w 0xcb41a14cfd8e0a 0xbfc4f34d93842a 0x1adc18186d093cf 0x9ea6d1c74907be) (w 0xda26d2c23f0606 0x1442524da78e0e 0x36ae25684b70a2e 0x13126d6c6ff0cc5))) (q (q (w 0x31e26d9c4e30b0e 0x1c1c5464c798e0a 0x1acc37f866a951b 0x102c20689f49bab) (w 0x377e01b82209bbb 0x24c26f5c647056e 0x7441f4df98c72 0x37ee43e80170036)) (q (w 0x6a1d1c3a302cd 0x34b26fec52b0a6e 0x26241aa4d2d8852 0xe6c14f4dff8212) (w 0x38063a28741057e 0x1cbc015878b1b65 0x380e19c87310676 0xcea702c11b06cd)))) (q (q (q (w 0x156468f48dd91ba 0x1c345274d1f8e02 0x27462e089d09c0f 0x1efc0868c050415) (w 0x38263e987cf0f12 0xf2419c82ab0e65 0xd5c02485729c17 0x13ec2474e0d821a)) (q (w 0x101c2ef8a469c1f 0x7dc0fd8de49c23 0x385615882729c27 0x1fc268dc41b1a35) (w 0x4ac3f84e17977a 0x386e33788b09c33 0x38762ef81c70c31 0x158270fc2db04e9))) (q (q (w 0x1b9c2d08e218a96 0x29dc45c870d14be 0xeb40fe88b703f6 0xd9c0928e189c47) (w 0x84c711823b085a 0xdd41958345068e 0x4940958e169c33 0xcac70c88bb137e)) (q (w 0xdd45df4e1786ea 0x38662a186d2977f 0x22c259ac2491669 0x19cc4594e238cea) (w 0x389e33988a09c4b 0x1adc59a4e299c2e 0x22cc38386751162 0x38a670b88a11c52))))) (q (q (q (q (w 0x22c45bbc49716ed 0x1fcc4184e2b8cea 0x27064e088b89c5b 0x11ec2ad8a930039) (w 0x1a54324864718e6 0x152c2eb85788ab7 0x22e438686e70ea2 0x22ec35486b50ab6)) (q (w 0x125c635824b0cc6 0x7f445b81fb1c56 0x19d445886390e0e 0x2aea2adc6731166) (w 0x142c549c6470b42 0x1b9c2a58abb88fa 0x7ec35988bb0e1a 0x72635c63903fa))) (q (q (w 0x1a5c3f8829f0e46 0x29a4323821f0436 0x92c71488b708fa 0x18e433184930cca) (w 0x22cc38386751162 0x38a670b88a10ce6 0x1c342eb8ae71175 0x1bf42a586e70ade)) (q (w 0x31ac33184891c52 0x18e438381fd03f6 0x156c45686731166 0x385c45086751162) (w 0x22c431c89c10656 0x228433988b30cea 0x27342b8455b9c2e 0x273603681409383)))) (q (q (q (w 0x22c2635c0170fe1 0x19cc33a88b31b42 0x1a546aa4da19142 0x1bec1a34e17842a) (w 0x38ae07f87969c53 0x12dc717ca771afd 0x150c0468da5088e 0x38c645b866f1166)) (q (w 0x85434a8b6f0c91 0x38c67188e339162 0x1b3c32386b71c5d 0x150c31c84470d2a) (w 0x19cc33a88b31162 0x1dcc45b8e311142 0x6c00e87f09c5f 0x299c14f4e31802e))) (q (q (w 0x1b3c1a0821b0d6e 0x150c31c86950c92 0x19cc33a88b31162 0x38bc1c188a10ee6) (w 0x175c6174341916e 0xd5c08488ac9c5f 0x38de2a98ba09c6b 0xd5a71cc54b1741)) (q (w 0x38dc71a4e3b8212 0xd0443281fb03f2 0x35ba1a0c55b114a 0x86c5654e3587fe) (w 0x1c143798a209c7b 0x19cc34a88b30e86 0xdfc4508ad51b42 0x229420388a707ca)))))))) (q (q (q (q (q (q (q (w 0x22bc45688650ab6 0x156c4528d6f0682 0x28862a98da88683 0x22ec6b783ff17e1) (w 0x156c45288ad0682 0x156c45288651c76 0x2b621a0c1fb03f2 0x38945f8c6b30dfe)) (q (w 0x35bc53083ff1176 0xe0c1c088a1114e 0x22940fd81f90682 0x19bc71943418ab6) (w 0x36861a086731142 0xd0445b83e519d9 0x22cc71a8bf08683 0x156c45288bb1b42))) (q (q (w 0x7ec0fc8a6099db 0x229c71a83409b43 0x33b42ad88a51b42 0x33b61d687468683) (w 0x9d2634c63918d1 0x36844524e33841a 0xd0271ac8bb0ab6 0x1d9c71a4e3f8eea)) (q (w 0xd061a08e3f114e 0x38ea635c01b18d5 0x1d4271ac1fb03f2 0x1d9271fc70d0bbe) (w 0x7ec2eb856b1b72 0x1a443974db983fa 0x15ac67285609c83 0xd5c0fe86e70a96)))) (q (q (q (w 0x156c45281fb03f2 0x51c04688a08ad7 0x111440281d105ee 0x16b439484fb1106) (w 0x22a430b856f0b52 0x3fc71a8865116a 0x22940fc81fb06ae 0x15ac38786dd0ab6)) (q (w 0x22ca2b5c3411172 0x36e435486b30cba 0x7f42b5865d8ada 0x22ec0fd81f906ae) (w 0x22946b783ff1b42 0x197430c456b8ab6 0x7e41ab81fd0ad6 0xffc6d088bb03f6))) (q (q (w 0x15ae2ad88a51ade 0x15ac0e580e7108d 0xd5c07f8e3510ca 0x156c45281f903f6) (w 0x15ac37f8e248ad7 0x156c4528da11176 0xd1c10a89da8cbb 0x7e40fd835701fe)) (q (w 0x22841c1856b0dde 0x229471a88650cba 0x1bfc3af456b8ab6 0xe0c71583568cbb) (w 0x156c45281fb03f2 0x22ca394c56b115e 0x19cc2fd876d18ca 0x36846b788bb07fe))))) (q (q (q (q (w 0x156c45287291142 0x21922b5c56b115e 0x156c452856b1c6a 0x15ac4dd88ac8ad7) (w 0x7ec0fc835701fe 0x156c4528da11176 0x1ca628d801a8ad7 0x2292423c23f19a1)) (q (w 0x31962ad89bb9ade 0xd5c2a580ff0b05 0x16b430b85d70dce 0x78c0ea88af1106) (w 0x31941ff8459036e 0x7e435988bb0e1a 0xd0445c81fd03f6 0x2294382856b114e))) (q (q (w 0xd121a0c4970ab6 0x2af41a086630df2 0x1c1445b8319108e 0x15ac453837f092e) (w 0x33e402c8c788683 0x125c2ad87050cd2 0x18e471145838682 0xd061a088a10b06)) (q (w 0x3fc0848dcf10c9 0x22940fd81f906ae 0x22b42b588a70ab6 0x155c5cd43418682) (w 0x1dbc3598aa48ab7 0xdfc1ea8d928b07 0x31960dc81409737 0x2ad45b78b6d0fe1)))) (q (q (q (w 0x279c13a827d009e 0x229c1bf88b71736 0x22cc71382150ad6 0x106459e456b8682) (w 0x2db66a58bb9157a 0xd04459856b1c35 0x22841c28b0e8683 0x229c44181e70cea)) (q (w 0xd0445183bf0796 0x7ec6d488b10672 0x15ae1a088a303ee 0x15aa521c41f1485) (w 0x7ec0fe86e70a96 0xd0470988a28ad7 0x352e00d87f099a3 0x22dc2e785bd1c61))) (q (q (w 0x368609a85749b27 0x22cc450824319b9 0x22ea6dcc66f0cea 0x1b4c3b786a91c7e) (w 0x19cc45083190db2 0x11f432386391166 0x1cb43458db91162 0x17146c988af0a5a)) (q (w 0x1b9c2a585610b42 0x220c66888a703fa 0x7dc0fd833d01e6 0x15ac43283411146) (w 0x19bc55d88b09b73 0x36e437587071166 0x7ec0fe86e70a96 0x142c31c8a929577)))))) (q (q (q (q (q (w 0x19d445988b108fa 0x38ec4524a938ce6 0x7e42b588651576 0x364c58b456b83f6) (w 0x1b5c345852d0c86 0x19bc45986b316a2 0x7f40fb8da91162 0x1c3445d83190ede)) (q (w 0x7ec19c83cb1106 0x229c1a088a303ee 0x1ae46f84abb99a2 0x1a5c10b8d4a962f) (w 0x22cc33788b114d2 0x22dc36b86d90d66 0x2c5c2ab85550dee 0x352c29c8c6a9a97))) (q (q (w 0x22dc18c876f162e 0x229c55d85570aaa 0x2aee38688bb19a2 0x191c34c876f1949) (w 0x1bfc359847d0c72 0x19cc33a88b31162 0x2aec4508cd1114e 0x1c3445d870b116e)) (q (w 0xcc41b4456b8ad6 0x7dc0fd833c9577 0x22c2635c3411146 0x220a652c67516ce) (w 0xeb41de87450ba2 0x36e637985649a97 0x2a6e7c48914fd 0x352c451400b870a)))) (q (q (q (w 0x1c6419c8d4b8682 0x22e40fb8a911176 0x7e41a088a30ad6 0x1aec5d24df183f6) (w 0x22843128ca49c27 0xce41d6800b08be 0xd0445181f7116e 0x229c0ed8d6f07fe)) (q (w 0x15ac45c81fb1be2 0x32960b080e88c4b 0x37c62b587751171 0x51a70dc3011649) (w 0x1d9c45d4e23811a 0x18946f888a71522 0x228c2b588b903f2 0x2e82312c8650682))) (q (q (w 0x37c62e18dc39b86 0x220c715c6f31431 0x15ac45c83bd1a96 0x3e271dc3411146) (w 0x3400183d10fbe 0xb7a3efc28d0502 0x185c2ef88bb03b6 0xdec3ef816f02d6)) (q (w 0x219445b8e3b114e 0xce419e856b1172 0xd0445181f703f6 0x18c216fc625114a) (w 0xeb46f84e3b8a1e 0x7ec16f88af0672 0x228c2b588b903ee 0x1dcc45c42df8682))))) (q (q (q (q (w 0x185a721c2df0ad6 0x5ac45d8e458bbe 0x229c3ef876b02de 0x1b9a3efc56b1172) (w 0x7f40fd854d0e26 0x10ec0878a469c8f 0x340048619021f 0x13742d9443b8bbe)) (q (w 0x392408786169c93 0x22ec2ef8e470876 0x1eac3d688190ece 0x1f7c1de80f90f46) (w 0x390c4578c6b0672 0xc0fd862505be 0x22e40fb800d0012 0xe1a088a30ad6))) (q (q (w 0x262ef81c90c2d 0x362b58e391171 0x1b9c38587731a95 0x15ac45c81fd001a) (w 0x228c0fd81f70672 0x24457800d8682 0x1e644bd410f8006 0x1bcc160841d0aca)) (q (w 0x1d143a4815b114a 0xfac0c381831c6a 0x22dc63580f31106 0x1ddc00183411146) (w 0x78c2b588b90b86 0x10ee1bc88a085bf 0x15c43f2840f12ed 0x185c1e881350fba)))) (q (q (q (w 0x31ac0798e350672 0x229c16f88af0bbe 0xa040fb81fb021e 0x228c2b5828d050e) (w 0x291a087c0030682 0x392430c8135081e 0x1f743f187e51022 0xa34143828107a2)) (q (w 0x228c07985df0ad6 0x1b7453f42818682 0x1f34143cc6f09f6 0x186472484dd1026) (w 0x38d419c82810392 0x177c63580f31c8e 0x22d445481f703f6 0xc1a088a30ad6))) (q (q (w 0x1c1c59a410f821e 0xb7c00688a68503 0x2d6a006c10f115e 0x148c30c410f8662) (w 0x220c2e886b0851b 0xcf419c80f3075a 0xc00688bb0e32 0x15ac45c81f703f6)) (q (w 0x2702001c3411146 0x3fc37c8575169a 0x177c383836706d2 0xb7e1c28d7a801b) (w 0x12ca2b5c8b71c61 0x37a2312c4810106 0x156439446b1822e 0x2da44e5857b143a))))))) (q (q (q (q (q (q (w 0x189435887f10242 0x1c1431c84970cc6 0x156600188ad116e 0x3fc09183571149) (w 0xc45681fb03f2 0x1b6428886c48c4b 0x156445847298da2 0x145400e45598cea)) (q (w 0x16ec3f88cfd0afe 0x2042a985610976 0x22841c2814b00ee 0x22b445b87050ab2) (w 0xe146ce45598006 0x15662ac88b31c4e 0xce41de83a71105 0xc45681f703f6))) (q (q (w 0x1e6645383411146 0xeb419c45598ab2 0x156631285588f5b 0x1b6435e84e50ad5) (w 0xdc11083030da2 0xfcc1ef86490c8e 0x34dc4f986f10e36 0x13961a088b70d2a)) (q (w 0x228c0fb81fb0f59 0x174427247ad8682 0x159423b864289cb 0x22b40fe81f70aa6) (w 0x1eb43a4868b0006 0x11de2e884e51162 0x11dc44180f318d5 0xd04451855910ca)))) (q (q (q (w 0x139666884779172 0x118c1ff83791375 0x1394453831908be 0x1b9c2a58a928ab3) (w 0x7f60fd870d03fa 0x7f445081d50ab1 0x220c1d684e5114e 0x228c0fb83390796)) (q (w 0x7f60fd84770682 0x15645cb8e251141 0xce41ff83ad08be 0x7dc45b81fb1ade) (w 0x139445383411146 0x33aa2acc1fd1176 0x48c230836b0662 0x1564452837b083e))) (q (q (w 0x1c0427288a7116e 0xc45681fd1176 0x79c53688828f5b 0x228c0fb81fb0f5a) (w 0x139445384770682 0x29b459788828f5b 0x32f4149831308be 0x1c040fb88b703f6)) (q (w 0xd044518003115a 0x11dc2ac88a5083e 0x139445381fd1176 0x1d646758b1e8fbb) (w 0x139445388b70e42 0x1f742fe86030ad6 0x7f445d8003115a 0x2a54339843a8ad7))))) (q (q (q (q (w 0x22cc63580f31106 0x107c2b5875d0d66 0x229c45b8559114a 0x7f445d870109ca) (w 0x1eb44328003115a 0x220a0fec3411146 0x7ec0fe8a6d03aa 0x11dc1a088a303ee)) (q (w 0x1fc20fbc4e5114e 0x90c0948a4d010a 0x22c433788b318f2 0x154c1bc8da9196e) (w 0x22ca0fec003115a 0x36a463c88b10cde 0x3fc00188ad0aa6 0x22940fd81f906ae))) (q (q (w 0xdf46ce41fd83fa 0x7e43128a61114a 0x10ee0fe88a703f6 0x15fc28a8d930ac1) (w 0x298445287090afa 0x154c45381fb03f2 0x229223bc003115a 0x220c23b8a61025e)) (q (w 0x7e421d886501e6 0x229c00188ad03f6 0x31ac1a088a303fa 0x33443b788a683f3) (w 0x2040a541fb9172 0x7dc3b5879883fb 0x7dc0fd81f91176 0x22c20fbc1f91176)))) (q (q (q (w 0x7dc45086751442 0x21ba001c003115a 0x11b431b404b8096 0x7e63b38bf083ef) (w 0x31120fdc76d1789 0x1bfc5e74341863a 0x11b63838b568877 0x359a23bcd730095)) (q (w 0x19ec6d944e58e12 0x15ae38c8ab08ab3 0x29d2312c4d31a05 0x1bfc66346378026) (w 0x1e663b78b6c8eb3 0x33323d6c6e917ad 0x74c68947dd898e 0x1b2e3b586ca8fbf))) (q (q (w 0x19aa3f1cac51ac1 0x18da333c6670dd6 0x13343ac463780f6 0x19cc33a89508cd7) (w 0x2164337885a8eb3 0x1fc610289ee8fcb 0x2ffa432c20d1895 0x3352437c00301e2)) (q (w 0x262c5084883803a 0x82419e48a18ba2 0x22963b48a729147 0x1b62453c76d1b29) (w 0x20aa454c69d062a 0x13b43a4482b9012 0x22b62a2863089db 0x22be2a781030ae5)))))) (q (q (q (q (q (w 0xd4a458c703186d 0x4f2459c393072a 0x1dac32e48b58212 0x255463a465d8e32) (w 0x22e638186fc916f 0xfbc3a448bb8e32 0x40c2b8497b8d3a 0x17140f786309377)) (q (w 0x9e2508c7790a86 0x2352536c0770482 0x206c2f44a758cea 0x24cc4b3881b8fa2) (w 0x42c19483569527 0x2a566a783468653 0x53a558c1f3029d 0xe040408b3583b6))) (q (q (w 0x11bc2ea8564969b 0x1cca5abc4c909aa 0x8f41394b6d8b5a 0x4640898840978b) (w 0x114c137814e979f 0x9bc046827a84df 0x2f1414f426f8702 0x2d5c26b807713ce)) (q (w 0xf8c37d832f0d26 0xd1c1f083e507aa 0x2d5e5a683810696 0x2d5c1c082651669) (w 0x11bc03b8a4c978b 0xd1437d832f0ac6 0x9bc5e28b4d0702 0x214a137cb57178a)))) (q (q (q (w 0x217400d8017003a 0x2d5e71d862a969b 0x18b22e5c5cb0e8d 0x2002316c53d0b92) (w 0xcac671458d8b1a 0x2f160e28d189003 0x15ea591c4331645 0x2ca25ebc04d00a2)) (q (w 0x1d42594c705092e 0x1d4a5f8c7130bc6 0x1fdc2474bff9b9a 0x178c2f289f4986f) (w 0x14cc00b4c458006 0x1da44584c4b8a7e 0x31d637b856498d7 0x137630c84dd0c2d))) (q (q (w 0x1152556c0031559 0xc47944558006 0x1df6001877c91e7 0x1e2a3c0c0030f01) (w 0xc3c1478b8006 0x1e2600187888f07 0x1f523e9c0030fa5 0xc3e747d58006)) (q (w 0x1e1e00187868f9f 0xa423e5c0030f95 0xc65d42918006 0x27d600189f49977) (w 0xf4a653c003194d 0xc62943d38006 0x46001801098a7 0x2f7a60dc0031835))))) (q (q (q (q (w 0xc6884bdf8006 0x33360018ddc998f 0x380a46ec00311b9 0xc7044cd18006) (w 0xbb429186d88007 0x338e1d3889699ab 0x33f63c487c9046d 0x340e47c866f11f5)) (q (w 0x3924688c7f91029 0x24e40bd893a9a27 0x353e3c487d29a97 0x358640282f513e9) (w 0x359e149847d0451 0x35be15d82af0da5 0x1e3e037877d0f1d 0x35ce10587890f81))) (q (q (w 0x7400b801b1081 0x1e2c2624d939296 0x174c2df8dfa9b2b 0x11142008ca68b7f) (w 0x70c67445d38882 0x37362dd8dfa9b67 0x2a120f5c1eb08bd 0x61a6eec233081a)) (q (w 0x13b20c6c185031a 0x81419e44ed89d6 0x380e7098d449bd3 0x28f413d8085107d) (w 0x9ec01782749c13 0x389637a87409c27 0x2f5e0908bd7028d 0x1bb4091837b06d5)))) (q (q (q (w 0x204c2d84e278df6 0xac6b948138f9a 0x1eba6b9c3390676 0xdd455947af8f02) (w 0x17742ec87fc9c63 0x38e616586ae9c6b 0xd9c599823b151d 0x38ee1bb8b7e951f)) (q (w 0x29ea721c4290ec9 0x4241aa4a7b8e0e 0x90c3364e478642 0x19d418c88d09c97) (w 0x1a1c3418db69c9b 0x2f363838bcc9b6f 0x34e2727c4890ccd 0x34e66a683451afe))) (q (q (w 0x1ece34386850f65 0x1a14332805d0cc5 0x1fcc2474d7f8d0e 0x19cc4684e518ffa) (w 0x39561188a849ca7 0x395e1b48d5d06d5 0xcac6098d5d06d1 0x35766db89549827)) (q (w 0x363272cc6ff0eb9 0x24fc2ef8e5b8212 0x199c331822b0e0a 0x15d272ec6870d0a) (w 0x1e2c61b4e5f8212 0x3986386872c986f 0x2b461b8848915a1 0x22da731c7070cda)))))))))) (q (w 0x134c26b8db71c9a 0x1b946b844cd899a 0x23fc08484d386ae 0x198c11582430912) (w 0x1a1c0b9893f0cca 0x4d78d0a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1182075622925584638699248678375628351238979588),(2,1491011),(4,4685909894469454929945),(5,9445602264933595422873),(6,571985728915503451014106456151),(7,441397847553171511),(8,19949194611137382822494212),(11,1053962173398220933),(13,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(22,515044718053547161499015979150),(24,15369732311),(37,548888),(71,9445746397715199426717),(72,270246217769000985),(91,113260906021007),(93,1108003719927685270),(94,1108007568822427798),(114,122060220588185),(115,10268885137),(125,292764215905853465),(135,9224227824150620070045),(136,17114521753),(168,869287647956377735),(175,9224371956933029240979),(185,130857387704535),(186,1148555359436914878),(189,15504023716),(198,1004423675800428684),(218,8523224525001905701000),(244,725165861937872960),(245,77378373754336014173970577),(251,224307217989731),(252,140204712976574),(253,140202833838287),(254,828755250437603461),(261,10773348923201055662084),(283,10847144907794660253702),(284,10847144912193109417990),(311,1008912431551160473),(320,1071983720276615343),(323,4685909891720273322016),(326,114905475432480),(328,1806001728584532012),(331,9445804942310728138925),(359,30239925592079),(366,68009752131199995640807559),(367,869287647553724549),(372,9076626847212990808211),(392,1053948428160475281),(404,47832447107091),(416,140200686092433),(423,15369633990),(435,855785096552431766),(439,828761848849604741),(459,67074706038837),(465,981889732597473426),(466,8449559153044570308740),(467,16980304029),(468,1108009767241474203),(476,828762947488784519),(487,117268165960611931365933084),(489,307041168527758110209454997532),(495,1139539361270186141),(508,1135012671898681500),(510,8264789916147530276873),(523,15101100168),(524,1148546560793501868),(532,1148546560659218604),(541,1148544913740587177),(547,127008693756039),(554,314470321470415540720478142508),(562,80273342496835),(563,15839568036),(566,1040432681274720431),(567,108311694327940),(568,109411205955716),(569,116008275722372),(570,124804368744580),(571,5839020087),(583,1468229558850871302),(588,15839584485),(594,1035945575865442438),(605,1720525),(607,99516138307731),(609,1108016365720846543),(610,15053020595190753755202),(612,112709740839044),(614,15772164273),(615,113809252466820),(617,3210048751038498021398),(618,120406322233476),(619,1108014716452937753),(620,106115154387079),(622,53332622811168),(626,118210789040263),(630,1153060606586691772),(642,38387453479846891496267846),(644,9445602264933595545769),(645,15369732306),(655,292768064196575261),(680,1751949738842415122),(684,15053034108739421585474),(685,101167217836179),(693,9408969986663807099036),(701,122060220711062),(704,123709488226454),(705,631425590996296345203831603372),(710,1801492083522560018),(714,1144052860663341242),(717,1148557008301424797),(718,1794203),(735,9335047910074916995096),(741,9335178530961348853917),(745,122105418783588137889505312),(757,127007553347780),(760,9076811512392852299974),(773,9371954918370892693659),(782,77378373727307269114462368),(785,999917328669024391),(786,1148556458747240655),(790,9445746397714998100125),(795,8523422683936004055175),(797,15436906723),(814,9408979015306088816830),(819,130857387475110),(821,140203236368577),(840,1639370194458083372),(841,1135030266031128732),(848,1139536614974398660),(851,1135037413527748780),(855,1648378493358686254),(856,127008022667411),(866,1144045712428351662),(869,77078356160948071067795640),(907,140203236540623),(914,1144052860663316666),(916,9445877009802451091630),(940,15436906537),(941,1153061709118496990),(944,1153061708313116862),(945,125355601207437),(958,1751936540138848260),(959,436900847075696665),(960,1769950938648330244),(961,1787965337157812228),(962,9445602263833815408807),(963,1751958533056086060),(964,1823994134176776196),(965,1842008532686258180),(966,945855437886111891),(967,19948751844240868136501252),(969,3252489),(970,3318025),(971,123707407409302),(972,9408893426019897614496),(973,3285261),(974,828755250907390102),(975,3350797),(976,3350799),(978,3252501),(979,572010485097168925),(980,3318037),(981,3350805),(982,9261305965378909757502),(983,19949268380100378662846468),(984,292768063391268881),(985,9076856557183004123301),(987,3318043),(988,3350817),(990,3219749),(991,3252517),(994,3252519),(995,3285287),(997,1769972931565568044),(998,14352044320389790793794),(999,1783483730447679532),(1000,14499618272979467206722),(1001,1819512527466643500),(1002,1842030525603495980),(1005,3285297),(1006,76170591772475986719899784),(1007,515041091276020755919761637440),(1009,990893085239427240),(1010,126459139194896),(1015,3350847),(1016,454893802491289620),(1017,3252551),(1018,3318087),(1020,14794766178158820032578),(1021,14942340130748496445506),(1022,14610298737421724516418),(1023,1787978535861379090),(1024,103366375415977),(1025,1837518131762454546),(1026,32039854998555396720312336),(1028,3318097),(1029,15301369897),(1030,3219821),(1031,3252585),(1032,3318109),(1033,262472305979671133941301526556),(1035,3318111),(1037,311992929976338370547801489474),(1038,80273342496875),(1039,756685010740740136),(1040,1026900988382969956),(1041,864771401797632064),(1043,1134987379439861884),(1045,2990417),(1049,1143994578694602878),(1052,963850593599782998),(1053,819735405523927094),(1054,1035908187637710950),(1055,684627416702812184),(1056,1008886589873487968),(1059,1108012515215138985),(1064,1139536614907412668),(1065,657604719426961424),(1074,9334921796642577686697),(1079,14942159953224739758086),(1080,810728206269186100),(1089,8634058124478226407589),(1095,70730683699002957085638806),(1104,140754468380829),(1105,454892702778163205),(1106,9408979023553500029150),(1107,9408852909568585629841),(1108,1153060606787821713),(1109,16980385926),(1110,1153045214430232721),(1111,47833453633555),(1112,1153061709319749815),(1113,33539064520742),(1114,391843405828882440),(1115,1026940575633997924),(1116,9408965501757622247602),(1117,9408979012556504359090),(1122,1134992872366907445),(1134,2150098844208105591415719610859524),(1144,7932955736241568268438),(1145,2150098844208105591415721020260358),(1155,15369633928),(1165,15369773192),(1167,8412544059460740776073),(1169,125909181988997),(1171,887309742174822532),(1174,1040455772025577638),(1176,1040455772025577641),(1178,9408893443614701092999),(1206,463924093772251215),(1207,9076653869361651949718),(1208,846777897163497605),(1209,69827377741886),(1210,779213455983091866),(1211,69825297276990),(1212,4746655843864697994391114873102486),(1213,1153060607593193645),(1214,869298094323679385),(1215,140202162667727),(1216,1416241616446957777358985134688689933623803908),(1217,1148524020133961878),(1218,130857387319462),(1219,1013432525396541492),(1220,51682885394454),(1221,2056412),(1222,34088551882774),(1223,1153061709319864540),(1224,127008023093384),(1225,1153061707440578750),(1226,846776247694729353),(1227,84122774044758),(1228,1720453),(1229,270245118056046617),(1230,1153061706366836926),(1231,981885336094474395),(1232,1067452076055625780),(1233,1134995625105686592),(1234,140204712960220),(1235,833265441161150488),(1236,128655814025388),(1237,869295893421146248),(1238,55616233081574214498517032),(1239,1148557007965921468),(1240,274854729019115366590001463342),(1241,140752589668572),(1242,1153061709319733436),(1243,1148557007965921461),(1244,9445881512302634320044),(1245,423386199231766547),(1246,15369691343),(1247,1148519072331612310),(1248,572017632124526614),(1249,833250047998476328),(1250,833201119059836952),(1251,1108012517094514854),(1252,58035228545044531001163830),(1253,127008023134358),(1254,184665178586120209),(1255,118210855846020),(1256,15101214925),(1257,1153061709319864508),(1258,6863004042621361627236),(1259,140204713017569),(1260,572024229194113079),(1261,8412544059460740653206),(1262,1148557008301686972),(1263,125359358795872),(1264,6789090952340602093596),(1265,7010469897823791005838),(1266,135802304004277),(1267,1053948428160475305),(1268,1802445),(1269,9445602263833614033056),(1270,140752589652128),(1271,30240126828564),(1272,96113661366432238636785710),(1273,1153060608197492924),(1274,262470492037476332793191841836),(1275,140203773083820),(1276,1148557009240989885),(1277,103366442524819),(1278,846777897163530409),(1279,1153061708178522287),(1280,9076626847213796114495),(1281,9445881489759491399833),(1282,1153045214564450461),(1283,1802455),(1284,9408695262688423854230),(1285,572008835561603134),(1286,7010591510957722353799),(1287,9445872513899875238061),(1288,15101075613),(1289,77380587561800835915980974),(1290,7896039713597162946600),(1291,86321931665544),(1292,16980263069),(1293,833250047327371304),(1294,13758939272),(1295,1053947328648847525),(1296,1876183),(1297,13758922909),(1298,1679517),(1299,572010484829126688),(1300,69822808715649119333564548),(1301,1071983718196240553),(1302,7010591510958125162646),(1303,14765555891),(1304,7895931627206777421888),(1305,69825498669118),(1306,950360688727212182),(1307,1153060608801546416),(1308,9408668240540568174742),(1309,140202833739929),(1310,1040432680804884615),(1311,1071980420332527792),(1312,1153052360450875589),(1313,77380661164109754487087264),(1314,1153060606787821737),(1315,572008835561537558),(1316,7932928714643804045462),(1317,9371635123209427206198),(1318,869295894495019144),(1319,563017030140600349),(1320,563017030140657693),(1321,9076816019291618558130),(1322,572025878461554743),(1323,13154000905),(1324,121504424476732),(1325,114362364010649),(1326,135254830145686),(1327,69827377725500),(1328,571992890495352870),(1329,628941247698974383220416757902),(1330,13758922888),(1331,1153060608197230779),(1332,15369781412),(1333,1679496),(1334,6789226070776663449735),(1335,45633759518740),(1336,21103746043025664075431042373938323519),(1337,9445881522749001547998),(1338,139649252048997),(1339,1139539361270243502),(1340,4990022473769221393641325496246414),(1341,8523224525002509721750),(1342,32989040255012),(1343,572010484829143110),(1344,139102919516317),(1345,571992890495336480),(1346,34088551882790),(1347,571992890495352854),(1348,628940642424331266672850813070),(1349,9076852027745256251542),(1350,9224412492627606724791),(1351,631420149206582906963197501590),(1352,571992890495377446),(1353,76771438557433324471173196),(1354,8412544059460740776068),(1355,9445786914167585177745),(1356,140753461969069),(1357,77380550686334786272362700),(1358,140204578291884),(1359,9445786914167316676765),(1360,83015275585544),(1361,114905475416096),(1362,77380550686334786272100524),(1363,8191210155471317213334),(1364,103912238432348),(1365,184665178586136593),(1366,314473646127153998484904353836),(1367,83015275585556),(1368,1013416031379726472),(1369,846777897297813668),(1370,1031425481885687955),(1371,8634116660276118233255),(1372,131404458352762),(1373,9076653871010986516646),(1374,1053948428361834670),(1375,1053946228801650845),(1376,9224371956933029675165),(1377,1148538865957093533),(1378,101167217918125),(1379,572008834085085206),(1380,8117414157133615865989),(1381,1139536614974136484),(1382,864776896871931929),(1383,69825297104947),(1384,609126650398519927660924878935),(1385,1148553160883396798),(1386,8412530502476195242009),(1387,247720521641435143),(1388,9445881522749001547966),(1389,30240126844950),(1390,1720413),(1391,13960323208),(1392,391851654179504150),(1393,125909249327237),(1394,47833453846550),(1395,9408965512754617893047),(1396,238708374114467845),(1397,990895282853224595),(1398,62870636653085369849487502),(1399,68725651243059),(1400,563000534983155732),(1401,9076653869361651695667),(1402,15369732229),(1403,9371909852130196578344),(1404,1126035161940942995),(1405,945853788819996819),(1406,100615851262099),(1407,1148553160883421371),(1408,8523260544995784310824),(1409,7674552683927042113669),(1410,828750302635163671),(1411,7674606730971398152334),(1412,990912327162527901),(1413,101165607100566),(1414,9298023808193998979227),(1415,101166412464281),(1416,292766963879641105),(1417,67626274054214),(1418,76169411045734638519992476),(1419,140754602811568),(1420,114362363879557),(1421,1761476),(1422,562985690770677785),(1423,140753461944496),(1424,633902377769060657948834136209),(1425,9408839390520346411162),(1426,7674638264415596716168),(1427,8117414164280642871441),(1428,127008694296791),(1429,118210789040275),(1430,135254360244374),(1431,1053948428361777309),(1432,9076694401758298259591),(1433,77077654905422054654574742),(1434,106115221364872),(1435,69521019982603231002017926),(1436,995397782700515474),(1437,828754151395762311),(1438,9445602264933327036576),(1439,1153045214430601376),(1440,1153060607928934560),(1441,9445786914167585177760),(1442,1153045214095081632),(1443,4990042272347147856988088550359193),(1444,101165808427141),(1445,9076870067985174544455),(1446,981897982155816976),(1447,1605725),(1448,1153061708178972848),(1449,8781474434586324025489),(1450,9335106449725059424416),(1451,1153045214430617760),(1452,633896029395852146904256479377),(1453,9224227824150620029085),(1454,1153060608667295932),(1455,9408708773487305965734),(1456,846777897163235461),(1457,1108012517094375535),(1458,990895284665188509),(1459,1153060609606852796),(1460,1108012517093875847),(1461,9445872482560236757152),(1462,563009333559263261),(1463,124806919266468),(1464,140753462108336),(1465,77379960255393895804166304),(1466,127008761372838),(1467,127008962699430),(1468,8523224525002509566087),(1469,8191210148874247389329),(1470,936845490254913671),(1471,1031425481885761669),(1472,9076874545743393079471),(1473,633902378470221580884275290293),(1474,9076626847213997645974),(1475,8523251547150365376687),(1476,8523251547150365401238),(1477,1148541614467727510),(1478,98410317651988),(1479,9482639885311252045960),(1480,8191183131675536392342),(1481,8117414159882596360325),(1482,140200014946457),(1483,1148546563343655089),(1484,108313439436965),(1485,1031430430090764457),(1486,15101116552),(1487,77379886544978794631266476),(1488,16980386002),(1489,15369781453),(1490,1139539361538744494),(1491,1108012517093662791),(1492,9445881518900173586611),(1493,869295895434543254),(1494,69827377872958),(1495,127008693616775),(1496,9297978754048064987190),(1497,9445881518899099844780),(1498,9298194926832661831741),(1499,824242854582878340),(1500,9445602261634590810272),(1501,77380661402828025145704620),(1502,828761849185247365),(1503,100617462030469),(1504,810733703222796349),(1505,63777626210742464689619076),(1506,292766964148019217),(1507,1013430876397371487),(1508,140203236155558),(1509,6752265019837868179496),(1510,1071983720075288745),(1511,1008890439305035872),(1512,77378373727311667630825632),(1513,1153060609606516893),(1514,131400163344446),(1515,999917325514907783),(1516,4624934141285242556498746354671768),(1517,9445881522749001416894),(1518,103366643876021),(1519,14647012062339038109700),(1520,9408965480865357799581),(1521,1153051260871901359),(1522,118209446625427),(1523,118209647976595),(1524,1026926828717899792),(1525,34088551628819),(1526,34088551653395),(1527,864779643436367888),(1528,69826371084375),(1529,9445881522747390746814),(1530,106115690905654),(1531,869298094457921700),(1532,45633893752854),(1533,1153060607593251003),(1534,16980263117),(1535,572017629976780822),(1536,981897982156210240),(1537,69822679752751),(1538,247725470047715335),(1539,1144034165945630846),(1540,7674638256169058181253),(1541,9408979023552426025150),(1542,1148524020469465248),(1543,7121289989799294664864),(1544,53199119357155448965890183),(1545,4990042273254063587134293620932776),(1546,76774722469722402436710526),(1547,14899929223),(1548,16912310332),(1549,38085074315869460290191404),(1550,8389484636),(1551,9445881522749001441487),(1552,118211393142934),(1553,68725651243067),(1554,69827176046639),(1555,69825296998447),(1556,7010591510958125006983),(1557,7084396500551491420312),(1558,2072805),(1559,15503966423),(1560,106115490046133),(1561,122060220588182),(1562,1148557009711120606),(1563,30830486412040401280090116),(1564,14899929271),(1565,1148539963723669685),(1566,9298127387684947132540),(1567,30239858483222),(1568,106115221364886),(1569,68725651284027),(1570,2576128491667288936085707345477676),(1571,1148524020469465245),(1572,1153061707843240112),(1573,8634089656273022886021),(1574,184724061036560),(1575,77380661164111953577566384),(1576,1157525168114368566),(1577,168797668150216573936684183442075429158916),(1578,127007553347720),(1579,1139539361538736273),(1580,9445872497403912167588),(1581,8523702366),(1582,69825297104955),(1583,69825297129531),(1584,141304223744064),(1585,141295700901952),(1586,130618134431408136),(1587,130857722839185),(1588,1108016365720871127),(1589,1148557008301703351),(1590,810740302977540228),(1591,572024229395554336),(1592,572025876515348512),(1593,108312969494662),(1594,15235514564),(1595,1148518522240155798),(1596,15503909014),(1597,2029367050631890780169),(1598,1148544913002389673),(1599,105011884277854),(1600,9445795929612170174575),(1601,572024229395554366),(1602,69826370846779),(1603,571992890495377430),(1604,16980435173),(1605,140204712566957),(1606,115458519908484),(1607,932341890627543180),(1608,995374690807808016),(1609,8412683654554367066212),(1610,140204712886460),(1611,8634058129426028748932),(1612,9408947485158948700317),(1613,269902968788186869195566759980),(1614,1837529677708247086),(1615,1148553160413692070),(1616,125909182128261),(1617,8412508017467434606692),(1618,945858738031607955),(1619,14905446628855839596585),(1620,571992890025566240),(1621,1108012517094252719),(1622,981902380337037398),(1623,9445602263833748349104),(1624,125358687567913),(1625,14757962747159199006766),(1626,9408947493957323702462),(1627,118211594346631),(1628,114362968227976),(1629,21103644601263457654040081686669410348),(1630,9408947491757964665004),(1631,106115154485405),(1632,1819515279198765102),(1633,1071978770998018190),(1634,1153027620231151761),(1635,144296838723706290810476723457673614475268),(1636,131400163344478),(1637,127008023117960),(1638,2576128490155799620174094440783916),(1639,87971198992407),(1640,170161456337575601869779096912309474443270),(1641,77380587633866126401118382),(1642,140753326710833),(1643,77380661402830224773333190),(1644,563017030140698653),(1645,119688342092277903713206338),(1646,135255434059942),(1647,1761373),(1648,131400163115070),(1649,1139537163991171100),(1650,121502545199136),(1651,436899746557460497),(1652,563003286043754525),(1653,128655813984433),(1654,1139548160517701693),(1655,74357461301979076122427542),(1656,564557484106178380711456907418),(1657,7674633752568625479820),(1658,1761413),(1659,135254360342735),(1660,74357461319984127709347974),(1661,13960265861),(1662,252559716987521837668862312452),(1663,69827377872990),(1664,77380661402830224974545041),(1665,126459139506230),(1666,140754603188429),(1667,936844940499099788),(1668,1153061709118619823),(1669,8633904988345255444637),(1670,792726454291169289),(1671,463906499438460975),(1672,12876304794493026664514),(1673,2515281262251981717995589676318748),(1674,126455112310824),(1675,1148547662855405744),(1676,292766964148076561),(1677,74356059178275094828277929),(1678,130300517253180),(1679,140202431144134),(1680,8412683654553561759844),(1681,563017030878896181),(1682,140752589545632),(1683,1035945575395221638),(1684,1035950524204638342),(1685,6198795139782940852264),(1686,77380661434355422365933740),(1687,756688860172288040),(1688,1139548160517742812),(1689,122601385640006),(1690,16980385988),(1691,1153060609606852828),(1692,846777897163423897),(1693,121508719468666),(1694,1153061707440586897),(1695,1153047412648550576),(1696,64985961599428849659052072),(1697,9076798001593969991833),(1698,9408979023553499766974),(1699,50780529785106249844555816),(1700,950343643813716100),(1701,963860487056687190),(1702,101165808427143),(1703,262463237744553761983627837444),(1704,62870636653085369849487496),(1705,14765744324),(1706,129757876101284),(1707,129757876101316),(1708,824251100920053800),(1709,120957823156389),(1710,1925220),(1711,140204712665245),(1712,17614096561584327188230061121174118446),(1713,1035925232349929606),(1714,140753327890608),(1715,887308094383890564),(1716,563003285842878496),(1717,563000535318634528),(1718,140752589668512),(1719,130855843766437),(1720,391858252256043033),(1721,2028404386586195586886435954900998),(1722,1153061708313141438),(1723,9224480049372071608498),(1724,436884902144081949),(1725,828755250907390085),(1726,436899746758762521),(1727,135255702691975),(1728,436878302859436054),(1729,436884899660742676),(1730,1153061707239112879),(1731,140754602811582),(1732,4685864843627626668057),(1733,562985691710398496),(1734,423386197419933718),(1735,1802373),(1736,9408893419422357889169),(1737,1008926177124515936),(1738,262470492037476332790507159556),(1739,69825498636355),(1740,9445872506202152771741),(1741,87971199107205),(1742,101166412406934),(1743,1040449725517054102),(1744,3468379737510098706453),(1745,633901773380122498155723169949),(1746,1040432680737775752),(1747,8523251547150365376678),(1748,1876178),(1749,1076486769141743812),(1750,1148548762367180998),(1751,1876115),(1752,1139548160517439645),(1753,563003286044024861),(1754,139103590695076),(1755,1925349),(1756,16846127300),(1757,1153052360450580625),(1758,4686035998007800373303),(1759,32989040254996),(1760,14430101639),(1761,1153060607929057468),(1762,1157564205609975989),(1763,1153051260939149481),(1764,16980304077),(1765,1139548159779504316),(1766,9335047910078071111704),(1767,896286151345365074),(1768,13893140616),(1769,118211258417287),(1770,140203236311206),(1771,292768064666312729),(1772,15101255815),(1773,1876188),(1774,572013781216305199),(1775,887308094182588581),(1776,1802387),(1777,1013430876397756576),(1778,562985691106394148),(1779,571992890830938160),(1780,454892702778335252),(1781,71335072983966311997833381),(1782,7563957791726800871560),(1783,9408974522701712081052),(1784,140754468741308),(1785,140751381332143),(1786,1153051261006373040),(1787,5192928284126266615204974404575388),(1788,1040457421293019305),(1789,981897982155882520),(1790,1053966022494265479),(1791,423386197889835033),(1792,77380587633866128682901678),(1793,77078356160948071067795645),(1794,855785096552431769),(1795,572025878662783005),(1796,571983915231563073497886507032),(1797,563000534513369133),(1798,391858251249369095),(1799,1468229559052197894),(1800,4685909891719199383574),(1801,828759099802173573),(1802,57128534157826009028919432),(1803,1139537714687156393),(1804,130857723240624),(1805,7674633757517434462344),(1806,4685909891720205770769),(1807,7047484994707095077028),(1808,1802323),(1809,92919471218838),(1810,1153060608667254963),(1811,7933050317332106633369),(1812,116010826244260),(1813,16980598941),(1814,3006791),(1815,15503908959),(1816,846777347407683748),(1817,6789217067426303516838),(1818,119687567288493311217205314),(1819,16980386007),(1820,1648378493358686257),(1821,8449433044008532385925),(1822,1139536614974202029),(1823,572025879535558743),(1824,110016861820443817507520556),(1825,631424986976139924156146180268),(1826,572010485164728352),(1827,391847256133115929),(1828,12839492372788973019164),(1829,74357719596934552016576681),(1831,130857387212871),(1832,262474119257666047147430658054),(1833,15771959399),(1834,463904850171043881),(1835,609136019573626447386241253544),(1836,9445881521099197178046),(1837,423386197419933721),(1838,71032915189904069544566809),(1839,423386198426705945),(1840,69827377856604),(1841,4827785482278566801817606686490711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727957,get4 s2727957 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727957 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39363248ddf0c8d 0x15c2732c54f0dcd 0x1bfc6a24e678216 0x39a608b814a9a8b) (w 0x2b9a735c5c50c51 0x2b9e34286890bae 0x39b66db867512a9 0x4245634e6f91a2)) (q (w 0x177c2ba4e718bbe 0x39d60f281469ce7 0x39de1958377068d 0x2a5619583771529) (w 0x24fc2a9811d0af9 0x175c0e485df10fa 0x39e4382893e9cf3 0x99c5874e798bbe))) (q (q (w 0x39e44b486ff0cca 0x1a140db81c910fa 0x39bc26689130d0e 0x244c17684429cf3) (w 0x1bfc3b283ff099a 0x252c73c86850d12 0x90c54188fe9cf7 0x177c49f87050cca)) (q (w 0x1a1473c8e7b12d2 0x133448982ed0d0e 0x192273cc94b1cde 0xa7414d895513aa) (w 0x2f3214ec6870d06 0x39d24eac6870d0a 0x122449f8e7301fe 0x226c33286670e0a)))) (q (q (q (w 0x72443e80870386 0x101c22181cb10ba 0x1a144b489d511fe 0x244c4a582ed0d0e) (w 0xd4a5e6ce6f099a 0x2f341158e73959e 0x23fc73c8969080e 0x13344898e6f13aa)) (q (w 0xeb41a588e8979b 0x8ac133843f150a 0x1d943d9866507fe 0x275447f8bcd0dfe) (w 0xbb434386850d12 0x1ece73784cd1226 0xffc21f83ad0695 0x1a1434486ff0eca))) (q (q (w 0x99c266891305da 0xd0a5e6ce6f04c2 0x379c53083ad063e 0x99c1308bcd12d2) (w 0x244c73782ed0456 0x2fe46b84bcd899a 0xe0c5874bf98212 0x110c0db8bf910fa)) (q (w 0x12244b4893f080e 0x199433386ff0e0a 0xbb43438685179a 0x2f3626689131cde) (w 0xef44b285cb1135 0x1a2421f83ad077e 0x133448982ed0d06 0x25a437f87648b97))))) (q (q (q (q (w 0x1a1434483ff080e 0x2f342e588e88d13 0x133448986890f66 0x172c4ea88fe8b97) (w 0x101c50545cb9cde 0x1f2a344c6ff12d2 0x39ca3d9c7c30552 0x392a44dc969080e)) (q (w 0x282e34386850e0e 0x226a5e6c6850ccd 0x23fc5e6822b1b5a 0x244c34386851416) (w 0x172c2eb8e6f099a 0x363407f814a9137 0x24fc2eb84d710fa 0x8ac133866104d2))) (q (q (w 0x275447f85cb092e 0x1992134ce6f1136 0x24fc47f82690d12 0x226c244849713aa) (w 0x1a1473785cb0bae 0x9a626689130d0e 0x22266c37d1c09 0x19bc14e45cb8b42)) (q (w 0xcac1b4429d92ba 0x1a263378d5c8cc3 0x1f5244dc2d513e9 0xdc24eac3af0776) (w 0x110a505c3ff01fe 0x1efc3e74bcd8392 0x392e37783429abb 0x9a4737c68912b9)))) (q (q (q (w 0x1a1434186d104d3 0x39e6386872e9ceb 0x101c73dc5df0ea9 0x11562d184549cfb) (w 0x185273fc1ff067d 0xffc7024e818bbe 0x3a0e10283389c0b 0x1a0c342876f0da1)) (q (w 0x3b46634e8584d2 0x2f7c3e74e8781ea 0x24fc70e885c9d13 0x387629184970a8e) (w 0x397272fc5df1cbd 0x1a1413486d31c3a 0x387674289690d06 0x40409d429d853a))) (q (q (w 0x18d437387ff01b6 0x177c66d8db712aa 0x186c30c85a30b52 0x19e42a3885d038e) (w 0x1b4c291870d1256 0xc84341868504d2 0x3a144b4829d11d2 0x25747298e1d12ba)) (q (w 0x30e449f40db9c3a 0x71c30c85d70bbe 0x1b4c291854710ba 0xa76341868504d2) (w 0x23fa33cc3731825 0x3a144b480db053a 0x1dd44b287791296 0x3b46ca40db9226)))))) (q (q (q (q (q (w 0x23a61918338853b 0x23fe2f086ab0ea1 0x36e43e80db1ce9 0x135a495c7871049) (w 0x1dec344895d0dfe 0x1a0c34286d30a86 0x135e393843704d2 0x9342918ae70c31)) (q (w 0x1bfc6bf86650da6 0x7243bd867312ba 0x1a0c14d86850c1a 0x1c9c21b82690d0e) (w 0x2bea14dc4d711a2 0x135e2ab8333024a 0x1a1414d8e191295 0x36c43e82690d06))) (q (q (w 0x9a434186850da2 0x1a1c0b98e6e8537 0x18642ef893f0d0a 0x252c0e486d30a46) (w 0x1a143b3877312d2 0x1b444b282690d06 0x1a0c34280db0536 0x18a206dc87d04d2)) (q (w 0x8bc3c1429b8a8a 0x161c396422f8f9e 0x262419e487d8e1e 0x40c083878a92ab) (w 0x1c441db872e92cb 0x304e1ba896e95cf 0x1dfa6bfc1c91b15 0xde4230477f8b5a)))) (q (q (q (w 0x10401f84d29b17 0x1f2c3e14db78212 0x394e1ff84409c3b 0x1f4a70ece1d046d) (w 0x362a72ec4090806 0x8ac1ac4d8b883a 0x1a0c3428e189cdf 0xce24a5c94b04d2)) (q (w 0x217270ccd730546 0x148c2a386190396 0x1e9407c4e759296 0x39d43694e858f9e) (w 0x39d613486830d0a 0x9a4341868518cd 0x339e2d48ce698cf 0x1e0a745c5d90989))) (q (q (w 0x10043e74e8d821a 0x1df43d180f89d1f 0x2a1412a83389d23 0x79c0a44255887e) (w 0x1ec60e587b09d27 0x159a74ac22b1509 0x186c6d685a1094e 0x21742ef81cb12d2)) (q (w 0x1b4c6338e750a46 0x9a434386830d0a 0x24fc4a5868912ba 0xe140ed8b0e84d3) (w 0x39b446882691226 0x1a244ae817301b6 0x4f206dc6850d0e 0x31aa0b9c067020e))))) (q (q (q (q (w 0x12342b942698bf6 0x93a341c9650f16 0x1a160d9805505c6 0x1a1e0eb8c770862) (w 0x1a264448c77113d 0x1a1a42ec58b0dcd 0x140c67f46878bf6 0x244e2f2856f11a3)) (q (w 0x35428c80ad0949 0x78431845198962 0x229e2fd88a6927f 0x17ec218876d0ec1) (w 0x10c40fc494b8d66 0x25a6347872e92bb 0x1972587c7e70821 0x1d43ef465d884a))) (q (q (w 0x1c4439747df9046 0x31ae32d835898cf 0x2582736c9bf11d9 0x39d61b687070e06) (w 0xf461e882910fc1 0x1f8664c83e71765 0x32661dd8207067d 0x12b24b4c3c312d1)) (q (w 0x1e44134e978a86 0x338667086669d33 0x319a51cc3771471 0x1ddc2314e9b8766) (w 0x107c1b54e9d87ca 0x92c3344e9f86f6 0x1c2c63f836a9d43 0xcac51c4ea38dd2)))) (q (q (q (w 0x1a0433f86e69473 0xe040f98e9c8cff 0x8041dd833e9d3b 0x3a9e38984c49d4b) (w 0x2602754c41d08b9 0x117a4c0c3210402 0x8144c04eab863a 0x3ab6056805e9303)) (q (w 0x3abe38a83930ea9 0x3ac635986391b59 0x23e44a2826912b1 0x3a7e3818e9e9d67) (w 0x23ba75ac70306e1 0x52275bc88907d6 0x1a543274eb986f6 0x23a61db88e89d77))) (q (q (w 0x2aa75ec73f0c99 0x10143e742d385a6 0x3b0636f872c9d7f 0x23b447189a511d5) (w 0x15602a824e9d87 0x1bd435d86b31d6a 0x6cc381875f0ec2 0x242a762c11b0862)) (q (w 0x31b2763c7730eea 0x107c6054c6d8066 0x33b419d4ec98e06 0x8041e3833e99db) (w 0x3b2e3598e58878f 0x327e37f8639193d 0x3b36381841f0ebd 0x191a767c77311c1))))))) (q (q (q (q (q (q (w 0x1dcc47b4ed18de2 0x1bfc36088a49da7 0x2fae0858bea914b 0x238c4768c9f11c9) (w 0x3b563518220993f 0x1102118c231091d 0x355a0b7c16f02da 0x3b5e47188e51342)) (q (w 0xa7a20cc0db0831 0x36c4d4429f81b6 0x223e06d888e9353 0x2a2a4bcc0db12f1) (w 0x36c54f4a8b81b6 0x2a9606d8aa4953f 0x2afa1efc0db07bd 0x36c55e4abf81b6))) (q (q (w 0x2cbe06d8b2e957b 0x2d0a54dc0db1535 0x36c4dc4b4381b6 0x287e06d8a1e9373) (w 0x2a5a214c0db0851 0x36c5cf4a9781b6 0x2e9606d8ba4973f 0x2eea53bc0db14ed)) (q (w 0x36c5c14bbb81b6 0x2cce06d8b329707 0x2d6200bc0db002d 0x36c5904b5981b6) (w 0x284e06d8a129643 0x6a188c0db0621 0x36c00e401b81b6 0x24d606d8934803b)))) (q (q (q (w 0x334a62bc0db18ad 0x36c65e4cd381b6 0x342e06d8d0a997b 0x33aa365c0db0d95) (w 0x36c6804ceb81b6 0x1e6606d87989a03 0x2d525cbc0db172d 0x36c64b4b5581b6)) (q (w 0x380606d8e00992f 0x279a696c0db1a59 0x36c6d149e781b6 0x364606d8d909b47) (w 0x312a6fec0db1bf9 0x36c4414c4b81b6 0x160e06d85829107 0x2ada721c0db1c85))) (q (q (w 0x36c7014ab781b6 0x36e06d8a8e9c07 0x2364476865d11c9 0x2a3e60e89628cbb) (w 0x3b6602580d90f5d 0x21d276dc113104d 0x21c276ec1db03c6 0x4ac1b34edf802e)) (q (w 0x3b8e20287d29dc3 0x206a1e7c787079d 0x7441d4ee5999a 0x3ba66fe8ee7802e) (w 0xc24775c6b716a5 0x744134eed8492 0x7400d883c9ddf 0x7544224ef1802e))))) (q (q (q (q (w 0x362a5f7cbef03be 0x12242b94d8b8632 0x3bd61908e0c9de7 0x3bde0ea81e31125) (w 0x2cba77cc23b1579 0xc643b08c470d76 0x3b7a77dc4250ede 0x192277ec01d0036)) (q (w 0x94277fc2110d32 0x1a643274f0180ee 0x187455e4f038422 0x12f42f4461d842a) (w 0x279c22c44bd8972 0x7440f45e99352 0x279c2304f05802e 0x117420a89e69e0f))) (q (q (w 0x279c5e84f0988c6 0x2f4678483d9174a 0x29dc784c4331b09 0x3c36219829e9e17) (w 0xeaa5c1cb831001 0x36c14f83310312 0x3c3e1df873281b7 0x2a6a788c6df0671)) (q (w 0x6c7774f138d66 0xeec3e94eef802e 0xf144424f15875e 0x4ac09288209e2f) (w 0x3c6e78887309e33 0x224a78ec1c51089 0x211278fc1d103ba 0x27d2790c1d103b2)))) (q (q (q (w 0x7444424f238776 0x1d9c7858c949e4b 0x3c9e041881e9e17 0x33a794c31b04f5) (w 0x61c0cc83df0602 0x33a795c0950302 0x18c09f4f2d815e 0x283608f8a0c9e5f)) (q (w 0x3cc6181830f053d 0x56c14f4f3384ee 0x61c0c180991e6b 0x8547184f3787be) (w 0x10b4213829e9c63 0xbfc18580da9e73 0x300206dc41f08b6 0x7a79dc6010c12))) (q (q (w 0x3cf600b801d0036 0x3cfe1dd82070671 0x1b427a0c33314f5 0x3c127a1c6b3061e) (w 0x6c7734f058036 0x3d1620a829e9dcf 0xa7a7a3c32b14f5 0x24c25b2c3df16ca)) (q (w 0x8da7a4ca7b0df2 0xca45f58f4b859a 0x3d3e1218da69e9b 0x60c2f4c15b0bd1) (w 0x13cc18b80a49ea3 0x26a47a8817f08b2 0x78c47b45e98bd2 0x3d4e1208ee09ea3)))))) (q (q (q (q (q (w 0x2f427aac07b1499 0x26a27abc77703c6 0x3d6600584630616 0x21027a2c41b1e89) (w 0x13327adc1250256 0x10b451644cd9e72 0x3d7e15583389ebb 0x3d8679c8aa7053d)) (q (w 0x3b427b1cc25087d 0x21dc768cd370d2a 0x8a413a4f6590fe 0x28a47a44f679c26) (w 0x3d26675845e9453 0x1e223cbc11b0f2d 0xab41e74f69820e 0x3db668d8abc9ed7))) (q (q (w 0x38561068e151c95 0x3db27b7cf451459 0x8445654f6d8656 0x3ca60458f289597) (w 0xf8c4b889fd0bd1 0x27f635b86648bd3 0x2f8614f8a9d17c1 0x1b527b8c1090275)) (q (w 0x1cfc1818f738d7a 0x1cc6084f7594ee 0x30463b98d3680e7 0x20ea7bbc6a3053d) (w 0x44c4104f798226 0x3df655f834a9ef7 0xa7a7bfc05d04a1 0x83414f4f81858a)))) (q (q (q (w 0x3e0e1a2834b065a 0x6c2039c30d00e5 0x71c430430d82b2 0x3e1e08988709f0b) (w 0x727c4c68f1889 0x1d4a2e4c5b90b92 0x11ec3274f8b85a2 0x10ac7984f8d8d2e)) (q (w 0x16dc2e38efc9f1f 0x3d8e2048f629f23 0x129276dc1191db5 0x3e4e25984b70a1a) (w 0x193a7cac6a90ccd 0x192a7cbc2170902 0x4647bc4f998dd6 0x46408988329ef3))) (q (q (w 0x2cc659884709f37 0x209a7cec22b06ad 0x306a7cfc1250256 0x3e8e1ab8fa1859a) (w 0x24ac3484fa59c8e 0x2a9e2158aa69257 0x1b627d3c42d06e1 0x5740c04fa98a72)) (q (w 0x3e861e48fa09f57 0x3656246848b1b29 0x3e527d6c2351a9d 0x2c406a4f958912) (w 0x35766ae820a9f5f 0x2b62771c4011dc5 0x2b6637f86c10866 0xfa41ec89a91e0d))))) (q (q (q (q (w 0x284a783c1db1eb2 0x1a44b24f5985fe 0xcc44fe829e9f63 0x1c1c79c83710df2) (w 0x3ed6013833e9f67 0xc6434e8f4508b5 0x1c6406d4fb786f2 0x146206dc37917a2)) (q (w 0x18247734fb98116 0xf7c3a24fbb8c02 0x1a743048bba9f7b 0xf7c3a287430b7e) (w 0x8da2dfc7191a12 0x80c4c047b38f66 0x3efe16d8a129303 0x1c643ae851b17b5))) (q (q (w 0x3f0e2d08a129f83 0x27327e2c1c71555 0x16dc77449cd838e 0x2d04315862f1a4a) (w 0xf641884ee99ea2 0x10740ef8b5908c2 0x3f1e7a88d2496b3 0x3ba47e4c5ef1dcd)) (q (w 0x395a774cb411f8e 0x23ca3c2c3690f0a 0x1ad433343c7878e 0x3f2e34e84189f8f) (w 0x34a7e6c2491f65 0x22c70d42b98572 0x3f4634e89a89f9f 0x1b5a7e9c74308b6)))) (q (q (q (w 0x76c7544fd58d6a 0x3f5e04181449d53 0x192a7ecc2d90ccd 0x1b4276ac6471daa) (w 0x2e5c35981f91f96 0x120410f864a9f97 0x3f6e02c86688903 0x1b4438d86b51105)) (q (w 0x377c1f4831316ce 0x1a54324864708f6 0x219c33a88770c72 0x220c29686d89fbb) (w 0x191c38d8ceb08f6 0x19d44a24fdf8c92 0x3f7a7f1c8c91fc3 0x1a545b38a670de2))) (q (q (w 0x3f9653a89589fbf 0x19926a2c6c11a89 0x33ac4ff4fe78d82 0x1a545b383d9174a) (w 0x21da4ffc7190eb2 0x19d445e4fe98cea 0x25627f6c8e31fd7 0x23547ef8fef8cea)) (q (w 0x27fc4664ff19f96 0x3f7c43b49ff92c2 0x3fd624986669fe7 0x35127fbc31f08d9) (w 0x35165d283e90832 0x3d127abc3791ead 0x26a47a4486590ca 0x3d667ac845e9e93)))))))) (q (q (q (q (q (q (q (w 0x25627fcc1091ea1 0xde422d4ffb9fbe 0x3ffe35b8b709ffb 0x3d9e1bc823b1ecd) (w 0x33aa800c2c5078d 0x1ad4600500394ce 0x13b45b386d10e36 0x393432382b7055e)) (q (w 0x243c34a86390c92 0x94c33a8673121a 0x3f1e2498fc689db 0x3f9a7a1c69d1e85) (w 0x3f9e37f829f156e 0x3f52350c47b0d41 0x1a6c36c4fd58a5a 0x401e29686cea00b))) (q (q (w 0xa7c60090098d6e 0x1a545b38a670e36 0x1b442538fd8a017 0x402c53b86b70d9e) (w 0x18e471e864708f6 0x129e34a8673121e 0x38f635986b5180d 0x1d247ecc69d053d)) (q (w 0x1d14378871d1956 0x4036215829ea017 0x403e34e82b10da1 0x130a592c3091649) (w 0xb6436844c38d6a 0x404e087829ea023 0x34b280ac52d1df9 0x405e1ef83f30d76)))) (q (q (q (w 0x404280cc6bd0d9d 0x101c220501185ca 0x40760dd8892a037 0x3c3280fc22b1f29) (w 0x32ac14f4f0d8856 0x189a810c6f10e3a 0x223a811c52b0bf2 0x149430c50259e72)) (q (w 0x40a608d814ca04f 0x3dda815c7891e29 0x3ce48094f778e3a 0x3c12809c7470d46) (w 0x1bc4726502d8c02 0x27c419c502f8e82 0x40c64c0833893e3 0x4fa819c0471db1))) (q (q (w 0x2d044c3503580ce 0x2d066928f910c56 0x3bc27c8cad907bd 0x3e443a250378c02) (w 0x1d147bb87489f23 0xe6c1fa4f7787be 0x3e9e1248fa6a073 0xce281dc6c10501)) (q (w 0x1c1c7d3503d8402 0x31a63828c689f4f 0x283271dc32b1c75 0xdd47a34a0d86fa) (w 0x3de608d8f789e8f 0x307a536c37d14d9 0x18245914c1f8ed2 0x229e0f088a69647))))) (q (q (q (q (w 0x390a655c7071955 0x1c146774e438e06 0x1ebe02587ae99df 0x30da76bc7271dad) (w 0xdfc7b64c3788d2 0x2f8655f8be09edb 0x3c1a521c76f1485 0xde45e84f07870a)) (q (w 0x40fe3b78fca97a3 0x394280bc767202d 0xdd45c14e5188d2 0x17a61bf85e89707) (w 0x3eda6cac4691b29 0x1bd47514fb78eea 0x1f8621287e09d47 0x280a30ec37f0c39))) (q (q (w 0x1c7a64a03870a 0x36e3b580da9e9b 0x13b22dfc7670b7d 0x316c55644a7894e) (w 0x410637d8560955b 0x410e1f885d1068a 0x1ca521c3791485 0x7542f4407383a6)) (q (w 0x1f863b787e08bd3 0x3caa809c3df2025 0x22947004f2b83a6 0x18046fd48a597b6) (w 0x10ac6694bdb8c12 0x408c7e48626a08b 0x17bc2db86269f93 0x1d2438e8fd8a08f)))) (q (q (q (w 0x412e1ef90498e8a 0x41360e88f790299 0x39526dac2151b69 0x1bd41b84e5587fe) (w 0x3e3c3b0504f8dd2 0x12d27c7c6b9162e 0x2dec7b0505180f2 0x38b43574b7b9e72)) (q (w 0x2b6482281f89c5b 0xeaa56cc7670e32 0x6ec09d4f6182ca 0x41560ae81aea0a7) (w 0x2d5282bc2030679 0x724431505986f6 0x3abc1e9505b8386 0x2f3422082ef05e6))) (q (q (w 0x184258505d8392 0x151c7e7505f827e 0x24d400e8ede9f9f 0x3b7e2fb89358bda) (w 0x29dc798823b04f5 0x3e0a830c80107ba 0x3454465506394ee 0x19cc4a350658eb2)) (q (w 0x3fa443350679192 0x23543398960a0d3 0x39cc80f8756a0d7 0x22da739c5df14fe) (w 0x14ac6f15047a08e 0x41b633a88f88a57 0x101c739506f917e 0x1bac37c836aa0e3)))))) (q (q (q (q (q (w 0x18e46f58d54a0e7 0x41d624d84709bd7 0x1d9c0fc8f430851 0x3cc414b8fe69e87) (w 0x10ac6d6860120ef 0x1d9c0fc86b30eb6 0x19bc4b050798e32 0x19bc472507b92b2)) (q (w 0x251a83fc8e320fb 0xffc3ab508193be 0x199c37c86a906e2 0x15c424480ff0cd2) (w 0x420e2ef870714fe 0x29fc2b880470f5d 0x28a23d7c5df20e2 0x15ba514c37d124e))) (q (q (w 0x405c44b50858ca6 0x4ac419508792c2 0x21dc3378878a113 0x2346d29062a117) (w 0x423e3378894a11b 0x424653b8bfb053d 0x6c00e801708e9 0x42563788744a127)) (q (w 0x3f9a84bc5e5186d 0x3e1a84cc6f90662 0x387c1b44f878232 0x1cec39f90910476) (w 0xcac10a864f1f32 0x193e71883ef06ea 0x18643d384fb1009 0x31bc5384e1f89ba)))) (q (q (q (w 0x412a538c9770ea2 0x215c44985d11dda 0x3e666378aac9ddb 0x40c09d509b8dbe) (w 0x2bee2ab8afaa13b 0x1c1c1b8824b103e 0x41c09d509f9ab2 0xcfc10488dca143)) (q (w 0x16242b750a39932 0x42963fa87fb1c1e 0x1624853c1070ae1 0x1102854c7fb214a) (w 0x49443850ab9cba 0x1c6c3a050ad8256 0x34d623e8d34a15f 0x214634a8deb10a1))) (q (q (w 0x3c12858c6fb08d9 0x2862859c5bb0b9a 0x1d475650b58aae 0x92c24d812b216f) (w 0x42ee20f8fc0a173 0x19762eb85df0cb9 0x42f62eb8ec915ed 0x175c2ef8ec91101)) (q (w 0xfac0e08862a17f 0x10745ac845d1086 0x17446cc4b59836e 0x43066a289ae9b33) (w 0x2e94861c6b70dad 0x3b52862cc57063a 0x174423e8a691726 0x114c8614b938c72))))) (q (q (q (q (w 0x150c4f6900b174a 0x431e3bb85c30e0e 0x432622f83051425 0x173471e8a992049) (w 0x2430d85230b76 0x96c19f50cb8b42 0x1c1c80550cd888a 0x3a8e2ef8ea2a19f)) (q (w 0x432c86683ad219d 0x432e0a0813b01fe 0x3fc2a388a92049 0x432c4e6813b1096) (w 0x17444da89029153 0x3c5444484430812 0xeb41d783bd194e 0x1ac86681030f12))) (q (q (w 0x23f40b981410276 0x22a6454800511ae 0x185c46a85d71161 0x283c4c749b58012) (w 0xafc3a0498f8e32 0x2354507cea30e8a 0x40944da85a1131e 0x22a445f813b01fe)) (q (w 0x2182454c437071e 0x177c2918ec9218a 0x273430b861b0bae 0x151c86249b589da) (w 0x432e5fa81f910c2 0xcec36b86df1991 0x434686783ad08a2 0x223c75183e90e89)))) (q (q (q (w 0x43462ef841d21a2 0x148c86890c51095 0x3fc86585df0c32 0x168427689cd0276) (w 0x2e924dac8a9136a 0x3f3686783e91f9a 0x3f32862c54d14fd 0x185c7e6c0ff0b42)) (q (w 0x26d446090bd0276 0x2e924dac8a90ad2 0x40061d68eb72002 0x27340b9884d152e) (w 0x22fc46b88fd0716 0x22a44da800511de 0x26d60e484ec9153 0x42f65d282491dd5))) (q (q (w 0x1c9c648831d08be 0xfac86450cb883a 0x412c183845ea1a3 0xc7485e50d387d6) (w 0x107486988452192 0x71c0db89b52196 0x174486849b5837a 0x23044248885083a)) (q (w 0x71c0e481b7136a 0x3adc54b49b5837a 0x26d4477838b109a 0x22a40e481c7037a) (w 0x10c435f87649153 0x2430b889f0bae 0x26d6383888b1e7a 0x175c1b5899f035d))))))) (q (q (q (q (q (q (w 0x267e09d861701fe 0x5c4418ed5044d 0x31406380b10586 0x267c83981f514f2) (w 0x4ec07f87070c1a 0x23b2062c6170bae 0xffc21889170a3e 0x31c062888e818f)) (q (w 0x17442dd85df136a 0x1cd439c86170b9a 0x3fc1c785a10e7a 0x1a746d8451f8276) (w 0xdac1f986f50e6b 0x220e1c78707111e 0x2f343c483af194d 0x39b44b389330882))) (q (q (w 0xffc37a8ea31392 0x1a743a3499f8862 0x42aa4dad02507be 0x236c46c88ed0f12) (w 0x27263b3833b11ce 0x1bd434e8747075a 0xa84383836b063e 0x318c36f8e7a94f3)) (q (w 0x1d1c1d684411392 0x29e41ff899f0d3a 0x1c9c28f90250542 0x50403581731152) (w 0xe3c09d80ff0206 0x221406380c48a3f 0x17342e885bb0012 0x40942d0873d0e72)))) (q (q (q (w 0xe3c460813b01fe 0xa4c37a89b4818b 0x3a8c4da4739a04a 0x1ce44df88d51393) (w 0x2bca39cd0250526 0x29e6220833b07fe 0x31439c8885077a 0x22f4460813b01fe)) (q (w 0x1c1c454838f0a3e 0x147e1438618818b 0x31645487750189 0x22240e98b9320dd) (w 0x22fc86683ad077a 0x2134628873991ae 0x31445f89cd0282 0x245a062c8a90e4e))) (q (q (w 0x220c14984311392 0x220e2e8838f204a 0x11fc1ef90b10ac9 0x208c54bc095030e) (w 0x1744441812b024a 0x6dc1c78acd109e 0x42da441c1c70392 0xdc2579c24b0936)) (q (w 0x140c61b4b93863e 0x22a43ba88829cdb 0x1dd44604883818a 0x7244418c509cf7) (w 0x31639388a9018a 0xcfc6aa820510ed 0x1a743a383ad056e 0xbbc27f8cba9107))))) (q (q (q (q (w 0xffc2218a330eae 0x13742d08883111e 0x177c75186170c32 0x3a9443d804b1102) (w 0x33944c7488390da 0x7e43ad84290bae 0x2f4c43148a98e32 0x22a63b388a897a7)) (q (w 0x61a441c8671106 0x2642e88ea387e6 0x409443188431dab 0x220c0db81c30396) (w 0x140c44d488390da 0x15d44e0854d12ee 0x177c62f84dd0ae2 0x42c44548880a163))) (q (q (w 0xcea454c87b0096 0x61c1d683df1fee 0x210c41f85d1012a 0x72c095812510c6) (w 0x3fc45481b70386 0x21b41c78ea51106 0x2e4a441c86710d2 0x2e9419d8f450492)) (q (w 0x22a638383ad07d2 0x185c2d08775219d 0x21a444188a9217e 0x3aae20e8eaa9727) (w 0x174443181c11086 0x22a47fbc1b7219e 0x16ec2e68dfaa16f 0x2e4c3ba90b6a17b)))) (q (q (q (w 0x21ac441886901fe 0x3abc44d4b93818a 0x430444089c112ee 0x137430c85a109f6) (w 0x153443d804b0c2e 0x2d8c4e0489b8ae2 0x226c7fb876b1102 0x8141d688770c72)) (q (w 0x122419e833b0402 0x42fc5c985751312 0x219c43587071106 0x24fa062c0c510d2) (w 0x253c43085c30a8a 0x224c1de90cc9107 0x226e2e185d11216 0xdac1ff825d0885))) (q (q (w 0xeb438387450dea 0xe3c44d84ed219a 0x2d7212ec14101fe 0x3894500489b8d3a) (w 0x226c1d682bf0882 0x230446490250b86 0x1c1c1c780ff04ba 0x1dcc3b3894e84bb)) (q (w 0x397465384429137 0x3a948668789075e 0x1dcc7638949123a 0x41c081806b1136) (w 0x232249fc25d0282 0x31412e893f0ee6 0x7847678b4084bb 0x23840a0806d1096)))))) (q (q (q (q (q (w 0x976062825d117a 0x23bc03687391099 0x50409d825d117e 0x40942e8898e84bb) (w 0x220a39cc94f1126 0x227a49fc5c313ba 0x3acc12482691eee 0xcfc18f82051cea)) (q (w 0x170c49f83ad0676 0x25e239cc6510e72 0x1bcc37a836d0d3a 0x1c1c5ae90950e8a) (w 0x223446e493f8b86 0x10fc1ef867d05de 0xdb41ff82490ea6 0xc7c36f820306d6))) (q (q (w 0x24fc1d6833b067e 0x7140dd87391dda 0xe3c27687071d4a 0x24fe04c8ea28e73) (w 0x215c4498ed52049 0x25e60dd8773071e 0x1ce476381b7038a 0x3fc12e8173018a)) (q (w 0x212c49f888693bb 0x7140dd85c3204a 0x3fc4ee88d911c2 0x9740db838f018a) (w 0x3d6c2e88a9693bb 0x3f62500c8571126 0x1d1437a871d08da 0x15ca54bc5c316ba)))) (q (q (q (w 0x1b941928989212e 0x220c54b83ad0676 0x9a6500865104d2 0x1ce413481bb09d9) (w 0x9740db838f018a 0x4f4035806d02e6 0x6dc4bc426993ba 0x175c4aa473980da)) (q (w 0x15144868629040a 0x242c42785c31a6a 0x25562808c369107 0x1b9419289890ae6) (w 0x280409588aa92f3 0x9a444181bb0e72 0x9740db838f018a 0x9a64ee813d00da))) (q (q (w 0x261c2b8854b17f9 0x170c2a286290bae 0x1b413488e11096 0x6dc06289dd027a) (w 0x24fc812426984ba 0x312c06847398b86 0x1840c0815d0332 0x3fc6ac813d012a)) (q (w 0x170c42488850e72 0x230446481c50376 0x6dc1c780c504d2 0x170c456426984ba) (w 0x23bc0e2884d1da6 0x9740db826911ee 0x2c40d9425d818a 0x210239cc5f904d3))))) (q (q (q (q (w 0x3aaa441cafd1592 0x1b449fc8570eea 0x3fc45488c90282 0x143c06a49dd91c2) (w 0x24fa54bc0b10366 0x413a49fc8e11152 0x117c3a28a130492 0x224c2e887751427)) (q (w 0x10744ee893f0372 0x238412e80ff1152 0x5ec4a2493f818a 0x25e419e81ff040a) (w 0x5cc328813d00d6 0x77c1fe814093bb 0x23844ee893f036e 0xff6062825d1192))) (q (q (w 0x107449fc8a91425 0x1ddc2e189dd81fe 0x22b469a88589427 0x1ac4bc833d040a) (w 0x1944509813d00da 0x22b60b987770b86 0x22b44bcc7771681 0x284e3bb8df0915b)) (q (w 0x14045a0c041186d 0x1b9419289890ae6 0x8450983ad0676 0x194420e893f1ab2) (w 0x4f42e1877713ba 0x170c45688bd13ba 0x9741fe81e30eee 0x1421b900087fb)))) (q (q (q (w 0x3efc23148ad91fa 0x3fe409d493f88ba 0x1ddc456893f036e 0xe2c47b81730b86) (w 0x9741fe88bf11ae 0x214443b425d818a 0x433a1fec33f040a 0x170c1fe48ad8b86)) (q (w 0x219c43480c510ea 0x1dcc45643fd84ba 0x21d443583fd075a 0x8a2062c25d018a) (w 0x97613a8e130576 0xa7a1fec2911965 0x150c52248ad85b6 0x26ca4eec2431f66))) (q (q (w 0x3e02509c9ed0326 0x61c78a815b013e 0x2d7601087890306 0x3d143a182bb04e9) (w 0x29ec1b386f5089e 0x113e5e8824306f2 0xcec63784091e45 0x1b9436e854d12ee)) (q (w 0x177c8418c5f09ba 0x16ec2e68f3c8e87 0x3f1c5c9c5d116c7 0x2444f4c4ba19e) (w 0x32ce2d085d11126 0x34d612183bd1895 0x238447685cb2015 0x282c22045cb8e0e))))))))) (q (q (q (q (q (q (q (q (w 0x312c505c1bb20a6 0x172c69a833b063e 0x172e7a182430e0e 0x16842e88acd0c2d) (w 0x242c48b900b0bbe 0x172e7a187070b96 0x11140a082ed1a19 0x7240e28eec9897)) (q (w 0xc7c0ff8a0b1896 0x90c383833b067e 0x29145578fb29a1b 0x7242ef86190a46) (w 0x90c68688e111da 0x29bc8414aaf9e86 0x2abc46c890b122e 0x90c7a185cb075a))) (q (q (w 0x2b340638fc08b97 0x16ec2e68c011116 0x24c2063c74b0ba2 0x83c37888330936) (w 0xc3c34e82770e8e 0x90c44f8fb315fa 0x420c235874294df 0x29ba3a1c5df18b6)) (q (w 0x4ec07f83bd1966 0x7243a1814100c2 0x39fc62547438486 0x1d0e12181c90e86) (w 0x1c2c8278ab90cc9 0x3ecc34e87470de2 0x3cac42b4a6f8e0e 0x4ec09e81c500c2)))) (q (q (q (w 0x224c53780ff1eb6 0x2abe3a182431966 0x282e1de8b8d1415 0x1d9c3a18aaf1135) (w 0x1d0e38382431416 0x215c1ef831b1dd5 0x312c0e481c51126 0x1d0c1d6833f03fe)) (q (w 0x1d0e12187071416 0x420c36e854d14e1 0x23b40e485df09ba 0x1d0c47388db11c2) (w 0x1d0e12186510ece 0x18e4538c21715c5 0x3143a185ca955f 0x199c4c28ad08e87))) (q (q (w 0x25dc3a883ff0d52 0x1c1c2ef90830dba 0x242c1218c611573 0x172e06285cb0e86) (w 0x27b23a1c6f11c01 0x11c44984b8d8b86 0x83c0da4c4b88ea 0x494625835f1e72)) (q (w 0x1dcc5c64c618256 0x277269ac1b71a1b 0x1dcc4eeca130ee6 0x172e2e580c50b86) (w 0x1f4a6f8cf152145 0x163a712c3b10782 0x163e2f1854d0e26 0x4ec07f88a9089d))))) (q (q (q (q (w 0x113e3ba8bd1036e 0x23b206dcd4501b5 0x90c22788e11572 0x3142e580db1eae) (w 0x172e2e68fba889f 0x2fd437f90c11816 0x1bcc69848a99206 0x3f24605c69b17fa)) (q (w 0x39fe2e187730a86 0x1bfc3b485fb1149 0xbc45e648a58e32 0x1e446f88e5d00de) (w 0x37c664c87810f12 0x32646f8909b1145 0x322447c4c998392 0x1432885df1932))) (q (q (w 0x41c081814111fa 0x1d0a64cc1c90276 0x7e4684875b0b96 0x1c6437f876720f2) (w 0x39fc47b8c991206 0x113c46b825311de 0x183477445cb818a 0x4ec0db87438eee)) (q (w 0x32647fc87429933 0x3f4486947438c1a 0x22243ba85d11b32 0x1d0c47b81b7037a) (w 0xa7c5d28bfa9933 0xc6436b8a450d6e 0x185c29185a118a2 0x22a42ef8c990c32)))) (q (q (q (w 0x172c21b874311ee 0x113e0628727089e 0x11041ff8a1306e1 0x1dcc80583ad2082) (w 0x170c43582430e0e 0x172e062844f1a6a 0x21b23a1cf431101 0x2ae22e5c44f0b96)) (q (w 0xc8c19d48a98486 0x21ac454874297f7 0x113c06285cb10ea 0x19b437c8da68b97) (w 0x25dc24486a907fe 0x1c1c2b885751382 0xda45228f448cdb 0x382451383330a46))) (q (q (w 0x21d43ba831916b2 0xde41218707218e 0x15ba06dc0db1102 0x1d5c4bb86a91696) (w 0x21ac06d85ca8e87 0x1eca062c0c5089e 0x103420589111b6e 0xd5c64388b51b7e)) (q (w 0x42419089ef06aa 0x1aa47278bf881b7 0x424737810917fe 0x23842e188a4889f) (w 0x23b42e5c1091b06 0x101c22747b391b2 0x36c513c8d9114b 0x9e206dc2530ca2)))))) (q (q (q (q (q (w 0xd5c45a822b00c2 0x42419089ef03fe 0xd341c480db0f66 0x153c67e40db818a) (w 0x153c33f87ca8f67 0xe4c11b8cfd0f86 0xb340138db70552 0x391c1ab88b51b7e)) (q (w 0xd34002832113de 0x407c4e0467f8212 0x2d2e72f8d8d148b 0x6dc4bc88e10cba) (w 0x10dc08486510276 0x94c33f80db12f3 0x3f025acc651018a 0x16ec2e68efd084a))) (q (q (w 0x23b43b586ff2182 0x94c06d867f16b2 0x19fa06dc0c50ca2 0x42419089ef18f6) (w 0x15145e38ac696b3 0x172c47085c311da 0x42409d81b71b06 0x2d644bc88d88b97)) (q (w 0x2c824bcc651116a 0x25e4476876b1a8a 0x1b442585cb11b2 0x4ec0db8b59117a) (w 0x194406d838b116a 0x36e0628109069a 0x36342b8840d0f65 0x4241a680051bfe)))) (q (q (q (w 0x1ece7ca89c08b97 0xeec19f82a30889 0x2b1e2e88f9092f3 0x2c862ef81091695) (w 0x143c1758f350361 0x136c4fa45118a22 0x178c2f282d11bf6 0x1eb44ec87530942)) (q (w 0xd34002870b0e36 0x372c115840710f6 0x4340858b5d107e 0x22045758c871522) (w 0xd34002859b03ae 0xeec1d783ad10f6 0x12861de88630ba2 0x1c2c38c8e7d1101))) (q (q (w 0x177c4bb90708b37 0x1d9c44047ad880e 0x21d42cd87450f5a 0x21b41de88630ba2) (w 0x21b46df84a1075a 0x128606d8869018a 0xb4443b88a319f9 0x2fac3a986a3008a)) (q (w 0xffc4d48a8506aa 0xe2c38582531eb2 0xeb449f87450e92 0xd340028dbf1dba) (w 0x430444088690642 0x194430687770b86 0x166e25080db018a 0x124c55b86a51bf5))))) (q (q (q (q (w 0x1d4435486630cca 0x1ba4385871d0e36 0x1a8e3a28749212a 0xc5c352c08b1f5d) (w 0x6dc0e085231086 0x185c30a88631bf6 0x16842e885bb0b9a 0x1a8e43a85df0d46)) (q (w 0x1fc45a5c17b10ed 0x7fc25086a310ce 0x166c6df83ad13de 0x31606280db10d2) (w 0x10948608fc12179 0x31444086ff0b37 0x39ca062c0db0942 0x15d206dc5df12ee))) (q (q (w 0x4341ab8b598092 0x12843ba80c496bb 0xeb41de8bd2818b 0x2f1e2e88fbc8943) (w 0x90c11f904b1111 0x31ee0eb888a97a7 0x170c64cc5d71365 0x152c77989309a6b)) (q (w 0x372e37b85609a8b 0x17448258df19956 0x393e47b88931c13 0x34d606280f31a6a) (w 0x1bd43858cc91cc5 0x31fe3858c7f0de2 0x3ecc07f87b30ae9 0x222463f87410d3a)))) (q (q (q (w 0x170c0eb89ec8f67 0x170c5e987b31993 0x3cc72780c501e6 0x19b23d9cd35018a) (w 0x11ba69ac24901fe 0x121c241801b003a 0x65c12583668907 0x26cc4f688ab1426)) (q (w 0x15920cbc5c31112 0x9248254a1388e6 0xe3c66481969c9f 0x40920cbc0c501e6) (w 0xa4c03681c51542 0x242c2e8904b1dda 0x65c47b88c91126 0x31407987b3071e))) (q (q (w 0x1a54181825c832f 0x17446d1904b17a6 0x3cc45488890712 0x42c212ec197018a) (w 0x11141798ca71ed2 0x32cc62f90cf075a 0x22144458acd111a 0x316c306874b1112)) (q (w 0x393c55c47b38bbe 0x1b3c34a906e9543 0x72430c86b70a46 0x174455088ef2096) (w 0x3cc12e85df0f66 0x65c06280ed01ea 0x9760928c4a832f 0x11a6234846b0add))))))) (q (q (q (q (q (q (w 0x90c53783f31f65 0x159463a8d4488d7 0x11ac07f8f5b08fe 0xfcc441446b8ba2) (w 0x74c500902515e6 0x1ece44985d110ae 0x4fc20481072055 0xbdc0e28443088a)) (q (w 0xe3c46487b300da 0x24744a4889308d6 0x3cc76387731da6 0x65c06280ed01ea) (w 0xf7c3638746832f 0x1bcc37b89fd0cca 0x140c5a0446b9432 0x3d409b85751382))) (q (q (w 0x392209bc5df01da 0x1fdc40c8e0f218a 0x4dc09f810712ca 0x23bc0e486190012) (w 0x1c9c45486c7800a 0x177c07a80f30ca2 0x329c72e8bcc8e8f 0x41c81287890542)) (q (w 0x223462f813f01fe 0x316c442888b159a 0x3fc4e447b38bbe 0x4dc0e4813f1107) (w 0xacc3ef49c98ca2 0x61c5758ac916ca 0x17444278bef0a8e 0x220c7e247df87be)))) (q (q (q (w 0x272446085d10fbe 0x2ae412487b30ba2 0x3d40798651026e 0x194439386c701da) (w 0x1d1c2ef80f501e6 0x3140cb8747071e 0x65e77b8bd0826f 0xe2c2e881ef127d)) (q (w 0x1b1e44488f71d6e 0x23dc75b85d11b85 0x65e21b81971112 0x1d123a3d0c71125) (w 0x1ece1f585d11c56 0x31407981370e8e 0x31407981970d8e 0x2e920cbc137086e))) (q (q (w 0x1b1e8678ab90492 0x185c0db81c72195 0x177c44486c70b42 0x31407981970f66) (w 0x152c50c4197826e 0x1d1e2a585708d8f 0x4de09b8775032d 0x39b20cbc5c313b9)) (q (w 0x4fc2ba89c100ce 0x21464288fec8fbf 0x4dc2e188d7032e 0x16845079024832f) (w 0x22f43ef800901fe 0x3ac07888a9071e 0x235c0628651110e 0x65c47081c90bbe))))) (q (q (q (q (w 0x235c704813711b2 0x41c81a4197826e 0x21bc1508e5c9393 0x3fc083816f204a) (w 0xe3c45e87df0012 0x194407580f11152 0x235c46d88e7018a 0x65c76781c90bbe)) (q (w 0x20120b7c13711b2 0x15c44e085030a9a 0x27762ef85751f8a 0xffc00682491106) (w 0x22f482e861909ba 0x221c2e888a9071e 0x3b3c2ef81c902de 0x239c39388d9032e))) (q (q (w 0x3609b88d711b6 0x5be86388a911c1 0x65e0b785c310a1 0x6f430b8fcd0fbd) (w 0x22f43ba80eb01e2 0x194421b865d02de 0x1d147278c7e82df 0x5bc44383eb0ba2)) (q (w 0x1dd40cb88e10cba 0x4dc46b800d086e 0x3322006c0c50ca2 0x222c590890b1d8e) (w 0x289c0798109190e 0x18aa09bc00d018a 0x224a0b7c7770b86 0x6dc2eb816f1432)))) (q (q (q (w 0x152c09f8e5f0aea 0x33f477a803f0092 0xd5c1a6800504a6 0x391c20683210212) (w 0x814100800282df 0xfac19c8899110a 0xc841a68005075a 0x11641828f368007)) (q (w 0x11745908ef6832f 0xffc206840b0006 0x19440b7838b1c8e 0x3d4079800d069a) (w 0x4dc3ba80c501da 0x36345ac85ca8007 0xfac6e145cb8212 0x172a428c5c30eea))) (q (q (w 0x1dd412986511932 0x3c444348838b86 0x2c8447088511106 0xfac2e8819690a3) (w 0x6f43ef419783be 0x153c0cb888701e2 0x37fc2b8884b07fe 0x10dc084865d1f8a)) (q (w 0xf646758b9e8cbb 0x170c0f1893f07d2 0x22f432e88e10eee 0x4dc00188510716) (w 0x314328800d069a 0x362e88d8e8007 0x329a09bc885213e 0x197622284410806)))))) (q (q (q (q (q (w 0x174a3efc719158d 0x17b479e48519e2a 0x275c3ad8c1f0d36 0x227c44987190dfe) (w 0x1f7c4a748839136 0x31407988831992 0x33f2441c0031136 0x17745a0493f9b6e)) (q (w 0x4fc36385710ae6 0x3bd41668cfc93af 0x275e32889d69403 0x1c1c121846b1c11) (w 0x267c1b5446b8ba2 0x409414989b50dea 0x7244eb80ff020e 0x3b407a8917071e))) (q (q (w 0x23542e88707069a 0x220c079889f08d6 0x11ae001895d018a 0x1dd45fa81d521a5) (w 0x257444f85d108d6 0xd3406280f30006 0x1b1e3638ef488d7 0x65c48b81c910a1)) (q (w 0x94c7e2838b10c2 0xb34363878919fa 0xc84723835707fe 0x259c44f89030212) (w 0x3d407980030ca2 0x1444180c501da 0x1f7c444419788d6 0x1d9c0fc83ff1c8e)))) (q (q (q (w 0x11ac06280f3032e 0x18242e68efc832f 0x1d6c6848e010c02 0x1bfc38c876703f2) (w 0xe0cb800311da 0x178c0cbc54d0ae1 0x1b1e819856e88d7 0x2ebc37686f716d1)) (q (w 0x21462e188ab0ac2 0x3a42441c00310ea 0x8145a5499f8096 0x153c73349b583fe) (w 0x283e0e98f3693af 0x149478a80652149 0x1864204844504be 0x1ec417b861709ba))) (q (q (w 0x21b450788430396 0x19442e88e4f0eea 0x26d42ef887b0096 0x92411588a910ce) (w 0x1b9419c40659572 0x3f723d7c3bd0f5e 0x3bc3d74a278eea 0x26d4032886301ee)) (q (w 0x289c43688a910ce 0xc43480c51152 0x199c2558f3280cb 0x2adc35b81ff0dae) (w 0xfa41ec8ba50672 0x1dd418c86a3075a 0xc1c7e18616818b 0xeb422e845b036e))))) (q (q (q (q (w 0x219c1c589b50672 0x101c4368775018a 0x21ac19080db07fe 0x220c30685df00ca) (w 0x19600188691102 0x267c76c854f0ae1 0x8ac7ca8a7e818b 0x177c53089770eae)) (q (w 0x8b454244ab880e 0x1dac2cd46a3881a 0x35e4431459b8dfe 0x7e42df84a107fe) (w 0x21d42cd886d0ece 0x1c64001886910a2 0x3d02250c0650dfe 0x24322cdc37d022a))) (q (q (w 0x1c2c67645bf8cea 0x30123d7c755159e 0x13bc2b24851821a 0x220e14a80a489df) (w 0x223a4dac7d51939 0x34d44474a279e8a 0x223e22483e9174a 0x3d22537c1db20b1)) (q (w 0x1d143a4871d0d3a 0x2b1e1908e828e93 0x2e92365c41f0d95 0x2d06230846305c2) (w 0x11265d284491851 0x116c36c869d1e89 0x2d6638190ba9697 0x228a5b2c3bd1d05)))) (q (q (q (w 0x16ec6a94b6981ee 0x2f4e0798f7097a3 0x1a545b186b90da1 0x15d25f7d08f134a) (w 0x254a602cd8d0cae 0x4246c04c1f8cde 0x357c18c8bee98ff 0x31fc44b8673110a)) (q (w 0x16ec4d74bef9abe 0x1aec35c8ba51bf6 0x32645ed87609933 0x2f6e682842517de) (w 0x9d25f7c6731109 0x27e43b04c998632 0x42cc4fcc601135e 0x10946c38d051e0a))) (q (q (w 0x2d9c2dd88b6993b 0x33266828719135e 0x19cc77885bb13f1 0x361c6828f07193a) (w 0xfd24fccbdb084a 0x167c4c7874502ca 0x1d7c60086ed0b76 0x3cec7848bc71b0e)) (q (w 0x274a0b2c7191a0a 0x300434e86b9201e 0x380421585bb053e 0x27e479d8f0902ca) (w 0x263e6828719066e 0x3eea4fcca371a05 0x2e947018f090e06 0x11cc6464a37884a)))))))) (q (q (q (q (q (q (q (w 0x6c00b801d178f 0x26bc646c5bb17b7 0x10946c38d05146e 0x10c40b24a37931e) (w 0xcdc4c78a3711de 0x3f2c6828f3a82cb 0x263e0b287190eb6 0x28de1c2808d1499)) (q (w 0x1d22676c6951bd5 0xda23a4c5d103aa 0x158c684c6ed0df6 0x19bc7fd4d3598e6) (w 0x368e71085709a8b 0x28b40928e131065 0x240c1bc84d90476 0x227c4d481bd17a6))) (q (q (w 0x370e1f583e9174a 0x2f4c4818bf51ff9 0x370c3a4889f037a 0x1d2678383191102) (w 0x2a5c0d5860b0365 0x19bc47c460b815e 0xc641bf845a952f 0x35161f28d449b87)) (q (w 0x3c22701c66f1219 0xf6477e829f0c02 0x10946c383e507d2 0x16ec3378ef09c13) (w 0x361c70489af1992 0x26be2128d051f96 0xd0a664c1091f89 0x23b21a1c37f041a)))) (q (q (q (w 0x1bd41a14d459a8a 0xdfc6e18fd31352 0x2daa1a1c3e50632 0x38f2704c1db0702) (w 0x400c36885bb0b9a 0x29d44ac869513e6 0xd0c1f28d4512c2 0x361a53ac9af11da)) (q (w 0x334c600842b8856 0x383e1f28c309a8b 0x143c34e82b10da9 0x221463f88669c43) (w 0x1c642198e0098ff 0x3b4438d84829c57 0x5cc1e34e4f9a6e 0x2e9444a82c501e6))) (q (q (w 0x24844a983ad07d6 0x398e0798894878f 0x3dca733cced20cd 0x39b61ec8ba519d6) (w 0x1c0c6968e2114e5 0x17b43ad4d2d8d72 0xffc2eb8dfe9c43 0x39ce3048f089cdf)) (q (w 0x170c5d086fb0fc5 0x39f65d290488fc7 0x2d4175823f2101 0x1a6c6c986bd1352) (w 0x158437985550e82 0x1d0673e82930632 0x2d2a73fcfd52101 0x361a5a5c3190a5a))))) (q (q (q (q (w 0x14b425a4e91884a 0x3a8e8408493011a 0x3a962dd85cd1b25 0x2f8c14f4eab9c9e) (w 0x1bc438e8acb1e62 0x2f8c5d2471d8d2a 0xc647b34acb8632 0x1f144184be38526)) (q (w 0x1c7638e8e4e9d67 0x189a3a3c7470ac9 0x8ec5d245378a6e 0x313e1bc8c4e9d6f) (w 0x1f4a767c97b2121 0x5944644ed18816 0x4032769cfcb086e 0x22da76acd871ce6))) (q (q (w 0x3ba63048ed98c02 0xef43a285d1112d 0x3bae4668e83075a 0x38ac5b18b651e09) (w 0x7e43ef86090c02 0x341438c8eeb0eb6 0x2544774875a96cb 0x341438c832116ca)) (q (w 0x38ae304903696cb 0x16ec669842b1de1 0x23947158f0b1e12 0x3c2a215cd050e32) (w 0xc240164cd38c02 0x6f443c4ee98526 0x383c4604eeb912e 0x2222776c8bd117e)))) (q (q (q (w 0x38942e94ef3837a 0x16ae2d5861a8ba7 0x101477ac2ef0885 0x327446a45d38ba6) (w 0x155c6a44f239182 0x3fc795c561028e 0x368e0ed8d8f1b46 0x212418e80891f5d)) (q (w 0x42cc30b852d0382 0x31fc0ed8da30b42 0x31fe2ef87b3110a 0x223c2248b370ac1) (w 0x41646c7845b1796 0x39f420d83071386 0x1e2a224c8c1117e 0x4284262880500d2))) (q (q (w 0x1e9c0798141213a 0x223e2ef861909ba 0x1684224806520c9 0x31fc2ef874b0c2e) (w 0x1964608f23117a 0x219c0de87b31109 0x22fc03281b720b2 0x3c8c46088bd18fe)) (q (w 0x3c432d8cfc80cb 0x36344e08049081a 0x397c0de8dff0276 0x275c70488670212) (w 0xcdc4508eed110a 0x230479185df00ca 0x3c2a032c6751186 0x112668289b71e76)))))) (q (q (q (q (q (w 0x16ec79d8f091a89 0x26bc68287190892 0x363c7954449866e 0x316c08489dc936f) (w 0x44c23749c38bbe 0x363c4db85670232 0x31fe6c78a9493bb 0x25644d78fcb02c9)) (q (w 0x368c43b4d45921a 0x186426e89211386 0x270e2ef86170b42 0x2732537ca6f11f1) (w 0x117c5f481d51cc6 0x106c5378877078e 0x39f418389c311f2 0xf1e2ef86170b42))) (q (q (w 0x173406a80b1116d 0xc742a380890b76 0x70443b88591b46 0x177c3d98895037a) (w 0x243446583c7036e 0x387c72f43c79a8a 0x21dc08485df1f8a 0x232c49089531c12)) (q (w 0x270c70788f89387 0x21da4e1c8a1112a 0x6dc0de8b6b0702 0x238c45088951386) (w 0x1944868d45078e 0x19bc5b240659fc6 0x361c81643c79fca 0x22fc68284311162)))) (q (q (q (w 0x22c444449c391aa 0x2d8c44f8609113e 0x19d44e148b18ba2 0x41121e3c065078e) (w 0x270e38c8d871ce6 0x270c78290b319a5 0x29be46a88bd1a0a 0x123a1e3c3c70cea)) (q (w 0x196c16885031c5a 0x1d5c567835314fe 0x3844203810d12ee 0x2be440f4b6b8bbe) (w 0x363c12587370cbe 0x433c55c86d90dae 0x111417690650e0e 0x148c5b588bf077a))) (q (q (w 0x419232fc5df0c32 0x197c44287379542 0x219a32fcb6b117e 0x197c0db81c913ba) (w 0x185c0e188848cbf 0x177c32f85a10ba2 0xf045e2465f8cea 0xa1c550c80513ea)) (q (w 0x31fc162886717d3 0x185c26e85a11d9e 0x22140e187a70c32 0x365c45f88bd1142) (w 0x19d42ef8c5f18b6 0x1941e38b6b0cbe 0xffc0fc9064878f 0x197e03283bd0882))))) (q (q (q (q (w 0x405c47c867316c9 0x197c44a85d10e8a 0x19438c83c71196 0x2d962e889dc8cbf) (w 0x7240e18877112a 0x3b647854c7f836e 0x270c45b4cd39386 0x238c4e1ccd30b76)) (q (w 0xf1c63f8d050cbe 0xbdc402465f80ca 0x334e1de87a7088a 0x21626a2c1d1136d) (w 0x22526d1c44505ee 0x16841438cd30e6e 0x185c30c84dd11f2 0x232c490895316d6))) (q (q (w 0x2fa239bc5df18fe 0x317c30c84dd0f4e 0x37c48324be98bbe 0x238c5b588f91d9e) (w 0x25642ef8ce50e6e 0x1941e38c7f0cbe 0xf1e2048ef480cb 0x26ba032c0651fc5)) (q (w 0x197e46088d51da6 0x27cc1f483e5205d 0x14d436c47378d2a 0x185c0e08849063a) (w 0x177c39b85a12166 0x23046cc88850cbe 0x245a32fc0650d2a 0x317e19b844914ea)))) (q (q (q (w 0x19cc4ff8ced1fe1 0x40c2276cc5f09da 0xc8442889d70816 0x214462e898093ff) (w 0xc844eb89ff0672 0x6f441f498198b6 0x6c00b801d06f6 0x39b45b98b631dce)) (q (w 0x17342dd85d1174a 0x177c1d68981036e 0x400c36a49ff9b2e 0x2d9c38587510d52) (w 0x1b562ef869513fe 0xb606982bd0059 0x40e44ffc39f0355 0x46c016831507ea))) (q (q (w 0xcdc1d6898111de 0xa7c640875096e7 0x31765b38a670e16 0x213c0588ee916e6) (w 0x300456681c110da 0x177c34a86d51116 0x17342dd85d11b2e 0x185c30a8523036e)) (q (w 0x239236ac5a10bbe 0x3f7c34a83e51bd6 0x19cc25387370daa 0x129e032865f09da) (w 0x34dc276c6f30a15 0x1b5633988e48cbf 0x394c6c34b7399da 0x235485988850386))))))) (q (q (q (q (q (w 0x39546c34c5f8ba2 0x227c5b188971162 0x335430d4c818ba2 0x32040e18cd3888a) (w 0x1a541d68ced18be 0x317e32f85a1066e 0x227c0e183bd19a5 0x174434a8c5f13a6)) (q (w 0x27fa62fc65f0b42 0x22241fa90390236 0xeb40168981062a 0x2c47748c5d066e) (w 0x22145b188631922 0x148c0db81c30396 0x246cb86150c2e 0x1a543938c5f0bbe))) (q (q (w 0x17342e885a1086e 0x11d432343f58cbe 0x120c00d8017003a 0x1af453b49818d2a) (w 0x2674333906a93ff 0x29dc16d82d90a1a 0x26044ff86d10d9e 0x17342dd869516e6)) (q (w 0x27fe32f83f514de 0x86c14f900920d5 0x1bd460388ed0692 0x27fc5b38a6713a6) (w 0x197c2e685bb0d2a 0xc2401649ff87ea 0x324453b80b50a6a 0x70c0e5888716c6)))) (q (q (q (w 0x16843938e45036e 0xa7a016c5cd0ba2 0x14d4058821b1dd2 0x221c5b18c910692) (w 0x39140db81c30396 0xb45b38a670dea 0x17442e683f513fe 0x1c9c253865f0b42)) (q (w 0xc2414f402d80ca 0x129e32f806487eb 0x399c53b86bd200d 0x19434a84a71d4a) (w 0x1ad480344a7805a 0x129c4f98ea520ce 0xb60328695005a 0x19643181c11085))) (q (q (w 0x3af2253c9d7133d 0x5c241801d08ea 0x197e2e685bb0036 0x12da35ec0b10361) (w 0x46c5d549f38112 0x299e345864693ff 0x14a2537c24b1b4d 0x137472e82871012)) (q (w 0xbcc17b84410c32 0x2a2a404c5df088a 0xb25b1c3770236 0x23525b9c60d1cf6) (w 0x2eae306802d0ece 0xdc2b286ed16c5 0x286c1958a95068e 0x201262ec8bf117a))))) (q (q (q (q (w 0x11142208e5d05ea 0x1fec5b58c5d077a 0x1e9c26e8619050e 0x233c4618bab0bbe) (w 0x2bda5d5cb730386 0x2eac2d086170ece 0x70c306802d0ad2 0x309c5e64bab96e6)) (q (w 0x235457b8be90812 0x233c46185690ece 0x8c0b84be98386 0x219a011c0f10282) (w 0x18340168bab17d2 0x1f46a340f196e6 0xffc08d8afd0c16 0x23546f3843f117e))) (q (q (w 0x6c29a80d482e3 0x57440f809b00e2 0x60c564818715d6 0x824023899e9757) (w 0x1ebc19c8a7f01b2 0x10f45678a4712ee 0x1cec1f88171117a 0x2bc1848bab075a)) (q (w 0x6dc0e58849141e 0x1d9c57b88d50ba2 0x4cc2b4860d005a 0x1bec09b4171910a) (w 0x41c41ff88bf1432 0x344c832854d1466 0x137430b8619050e 0x233c461872702e2)))) (w 0x3c44428b731196 0xb43b38af711aa 0x9bc5690c1a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9335092931777203462169),(2,1491011),(4,4685909894469454929945),(5,9445602264933595422873),(6,16979828869),(7,441397847553171511),(8,19949194611137382822494212),(11,119860593524869),(13,119860593524871),(14,119860593524883),(15,702641815212294172),(17,2213753419977885687813),(22,1153060607861522519),(24,15369732311),(37,548888),(42,1035923583082487951),(50,5756068777312087449624),(57,779215654804922503),(71,9445746397715199426717),(72,270246217769000985),(91,113260906021007),(93,1108003719927685270),(94,1108007568822427798),(98,232759023514602583811332030468),(99,348491518001465393803381338904342764716057),(109,8522967772538641825847),(114,122060220588185),(115,10268885137),(120,76472970562580976406691869),(125,292764215905853465),(135,9224227824150620070045),(136,17114521753),(155,76472970562611763403743272),(168,869287647956377735),(175,9224371956933029240979),(178,633902378470203515901720395829),(183,2821306993683904321440137844098469052014542852),(185,391835709247488007),(186,1148555359436914878),(189,15504023716),(198,1004423675800428684),(203,51683154124822),(218,8523224525001905701000),(244,725165861937872960),(245,77378373754336014173970577),(251,224307217989731),(252,140204712976574),(253,140202833838287),(254,828755250437603461),(261,10773348923201055662084),(279,17613609726801645310645872814238875652),(280,98530332310453589293457414),(283,10847144907794660253702),(284,10847144912193109417990),(298,19647332235249081842548777),(302,8523220013704488730756),(308,8191286718314249896081),(311,1008912431551160473),(320,1071983720276615343),(323,4685909891720273322016),(326,114905475432480),(328,1806001728584532012),(331,9445804942310728138925),(333,1013431976714305681),(334,17614096554156082120614521895129235460),(335,12483674284),(348,62870636653088118829883534),(359,30239925592079),(361,1216014784571498502),(366,68009752131199995640807559),(367,869287647553724549),(372,9076626847212990808211),(390,8191210140627708829838),(392,106115355779217),(404,47832447107091),(416,140200686092433),(417,1153060605781254313),(423,15369633990),(435,855785096552431766),(439,828761848849604741),(459,67074706038837),(465,981889732597473426),(466,8449559153044570308740),(467,16980304029),(468,1108009767241474203),(476,828762947488784519),(483,571992889958408224),(487,262462633392378466706752110620),(488,307041168638452088749129302044),(489,307041168527758110209454997532),(495,139100905914525),(506,102266461061265),(508,1135012671898681500),(510,38085074311363111413989420),(523,15101100168),(524,140200686117036),(532,140200551833772),(533,9445881522747926691892),(541,1148544913740587177),(547,127008693756039),(548,1153061709319413824),(551,8522967767039405907993),(554,21104030009139818081447655068085469228),(562,80273342496835),(563,15839568036),(564,6308945987),(565,69825095983126),(566,1040432681274720431),(567,108311694327940),(568,109411205955716),(569,116008275722372),(570,124804368744580),(571,5839020087),(576,125909249466501),(577,125908712800453),(583,1468229558850871302),(588,15839584485),(592,1139537711398584407),(594,1035945575865442438),(595,232759023551496071958751133700),(597,69820151992636554038665266),(605,1720525),(606,1576329145255452749),(607,99516138307731),(609,135255434215631),(610,15053020595190753755202),(612,112709740839044),(614,824253301151547545),(615,113809252466820),(617,3210048751038498021398),(618,120406322233476),(619,12282208403),(620,106115154387079),(622,53332622811168),(626,118210789040263),(630,16846201052),(631,120960373596301),(642,38387453479846891496267846),(644,9445602264933595545769),(645,15369732306),(648,4239536171769933726358021428453518),(652,569517103277352646072343863432),(655,4685909895568966672416),(661,123709823770784),(667,1153045214564942029),(680,1751949738842415122),(684,15053034108739421585474),(685,101167217836179),(693,9408969986663807099036),(701,122060220711062),(704,123709488226454),(705,77078319199902630703136940),(710,1801492083522560018),(711,572007736318550042),(714,1144052860663341242),(717,1040432130579177619),(718,1794203),(725,436893149487693853),(735,125357210992681),(740,1013431426018943123),(741,314467601055266492132563820548),(745,122105418783585388170838045),(756,106115020169373),(757,127007553347780),(760,9076811512392852299974),(773,42207532655818064223487422742362464392),(782,77379701933420670235254944),(785,999917328669024391),(786,1148556458747240655),(790,9445746397714998100125),(795,8523422683936004055175),(797,15436906723),(807,9335083933376122888361),(814,122106193731489567527477280),(815,9335083947121561804964),(816,9076653869361651949734),(819,130857387475110),(821,140203236368577),(822,571983915489803958286568579094),(828,609136019684333933426464112808),(831,30830818381368988665061396),(833,1012666085185398941849200246788),(834,69521425837986203972141206),(835,631418941572030871145016434838),(836,53803323994527483543601180),(840,1639370194458083372),(841,1135030266031128732),(848,139103590695117),(849,571987392802971689),(850,7674777876554405118097),(851,1135037413527748780),(855,1648378493358686254),(856,127008022667411),(862,8191286718314249928849),(866,1144045712428351662),(867,232759024547737345529512894468),(869,9408979023550479794359),(874,126455917215785),(907,140203236540623),(910,9445872514449094181033),(914,1144052860663316666),(916,9445877009802451091630),(922,1139548157296091293),(923,9445872502353862074536),(924,8301967182756507205777),(928,633901773084929550930970746976),(929,609136323133165828765366542398),(931,990899676469977110),(932,5192925808546463896725505039851573),(940,15436906537),(941,1153061709118496990),(944,1153061708313116862),(945,125355601207437),(958,1751936540138848260),(959,563003286043729945),(960,1769950938648330244),(961,1787965337157812228),(962,42540285907390561996526975170991505576),(963,1751958533056086060),(964,1823994134176776196),(965,1842008532686258180),(966,945855437886111891),(967,19948751844240868136501252),(969,3252489),(970,3318025),(971,123707407655065),(972,1148524020201070752),(973,3285261),(974,828755250907390102),(975,3350797),(976,3350799),(978,3252501),(979,572010485097168925),(980,3318037),(981,3350805),(982,8522967772538641850423),(984,436884902143926289),(985,140754468479133),(987,3318043),(988,3350817),(990,3219749),(991,3252517),(994,3252519),(995,3285287),(997,1769972931565568044),(998,14352044320389790793794),(999,1783483730447679532),(1000,14499618272979467206722),(1001,1819512527466643500),(1002,1842030525603495980),(1005,3285297),(1006,76170591772475986719899784),(1007,1153061709319823517),(1008,1148553159809441949),(1009,1139534413132374184),(1010,126459139194896),(1015,3350847),(1016,454893802491289620),(1017,3252551),(1018,3318087),(1020,14794766178158820032578),(1021,14942340130748496445506),(1022,14610298737421724516418),(1023,1787978535861379090),(1024,103366375415977),(1025,1837518131762454546),(1026,32039854998555396720312336),(1028,314468810091766576702896283680),(1029,15301369897),(1030,3219821),(1031,3252585),(1032,3318109),(1033,262472305979671133941301526556),(1035,3318111),(1037,311992929976338370547801489474),(1038,80273342496875),(1039,756685010740740136),(1040,1026900988382969956),(1041,864771401797632064),(1043,1134987379439861884),(1045,2990417),(1049,1143994578694602878),(1052,963850593599782998),(1053,819735405523927094),(1054,1035908187637710950),(1055,684627416702812184),(1056,1008886589873487968),(1059,1108012515215138985),(1064,391843407506776071),(1065,657604719426961424),(1070,441403896880578610),(1074,9334921801040758481065),(1079,14942159953224739758086),(1080,810728206269186100),(1086,68726725271643),(1089,918837137985609860),(1095,21103644608690191195342609218869108761),(1101,141304223744096),(1104,140754468380829),(1105,454892702778163205),(1106,8522967767039607234585),(1107,140202833838225),(1108,8523220013702877814871),(1109,16980385926),(1110,105015844151468),(1111,47833453633555),(1112,9445872497949506191388),(1113,33539064520742),(1114,391843405828882440),(1115,1026940575633997924),(1116,9408965501757622247602),(1117,9408979012556504359090),(1122,1134992872366907445),(1128,572025878461669447),(1134,2150098844208105591415719610859524),(1140,68723436593188),(1144,7932955736241568268438),(1145,2150098844208105591415721020260358),(1151,572024229798355023),(1155,15369633928),(1161,572025877991931983),(1165,15369773192),(1167,8412544059460740776073),(1169,125909181988997),(1171,887309742174822532),(1173,32947139744644019507281964),(1174,1040455772025577638),(1176,1040455772025577641),(1178,77077323039681759478710324),(1183,138849662396972275202629149292962311643140),(1189,140203236532407),(1194,3763563672035219521540),(1198,140204712976567),(1202,15089828501747556081668),(1204,563017030409134125),(1206,463924093772251215),(1207,9076653869361651949718),(1208,846777897163497605),(1209,69827377741886),(1210,779213455983091866),(1211,69825297276990),(1212,292763115857379348),(1213,1153060607593193645),(1214,869298094323679385),(1215,140202162667727),(1216,1139536614437535948),(1217,1148524020133961878),(1218,130857387319462),(1219,1013432525396541492),(1220,51682885394454),(1221,2056412),(1222,34088551882774),(1223,77380661434277896930197557),(1224,127008023093384),(1225,1153061707440578750),(1226,846776247694729353),(1227,84122774044758),(1228,1720453),(1229,270245118056046617),(1230,1153061706366836926),(1231,1033125766064871882756),(1232,1067452076055625780),(1233,1134995625105686592),(1234,140204712960220),(1235,833265441161150488),(1236,12953575596),(1237,869295893421146248),(1238,55616233081574214498517032),(1239,1153061709319512116),(1240,274854729019115366590001463342),(1241,140752589668572),(1242,33551602663459632861003820),(1243,120957017727126),(1244,1153061707843354796),(1245,423386199231766547),(1246,15369691343),(1247,1148519072331612310),(1248,572017632124526614),(1249,77380661434349922794512484),(1250,833201119059836952),(1251,1108012517094514854),(1252,391835709717291015),(1253,127008023134358),(1254,436871705521192977),(1255,118210855846020),(1256,15101214925),(1257,1153061709319864508),(1258,15089914069593136472110),(1259,51682885427219),(1260,572024229194113079),(1261,8412544059460740653206),(1262,14765260953),(1263,125359358795872),(1264,6789090952340602093596),(1265,7010469897823791005838),(1266,135802304004277),(1267,106115355779241),(1268,1802445),(1269,9445602263833614033056),(1270,140752589652128),(1271,30240126828564),(1272,787363113913812902760973451300),(1273,114362363879569),(1274,262470492037476332793191841836),(1275,140203773083820),(1276,77380587579820731580940342),(1277,103366442524819),(1278,1108012517094187174),(1279,869295895434543257),(1280,138849662721518068680408353185193921757188),(1281,1153061705292783769),(1282,1153045214564450461),(1283,1802455),(1284,9408695262688423854230),(1285,609121813809266260121466642452),(1286,855784545856987271),(1287,1139531663682019473),(1288,15101075613),(1289,990899679960023172),(1290,7896039713597162946600),(1291,86321931665544),(1292,16980263069),(1293,833250047327371304),(1294,13758939272),(1295,105015844151461),(1296,1876183),(1297,13758922909),(1298,1679517),(1299,8523265057949247438998),(1300,8523283071797061427332),(1301,1071983718196240553),(1302,7010591510958125162646),(1303,14765555891),(1304,7895931627206777421888),(1305,69825498669118),(1306,950360688727212182),(1307,106114214838425),(1308,9408663735840623763606),(1309,140202833739929),(1310,1040432680804884615),(1311,1071980420332527792),(1312,1153052360450875589),(1313,1148524020133863584),(1314,69820151979125755559075862),(1316,7932928714643804045462),(1317,9371635123209427206198),(1318,869295894495019144),(1319,563017030140600349),(1320,563017030140657693),(1321,9076816019291618558130),(1322,572025878461554743),(1323,13154000905),(1324,121504424476732),(1325,114362364010649),(1326,135254830145686),(1327,69827377725500),(1328,571992890495352870),(1329,628941247698974383220416757902),(1330,13758922888),(1331,125909249589357),(1332,15369781412),(1333,1679496),(1334,824251651548455047),(1335,8523251547150365376647),(1336,125909249368197),(1337,9445881522749001547998),(1338,1153060605780803636),(1339,139100905971886),(1340,4989928379746658507590548987314196),(1341,8523224525002509721750),(1342,32989040255012),(1343,572010484829143110),(1344,139102919516317),(1345,571992890495336480),(1346,34088551882790),(1347,571992890495352854),(1348,628940642424331266672850813070),(1349,1107986675685302422),(1350,9224412492627606724791),(1351,16912310364),(1352,571992890495377446),(1353,76771438557433324471173196),(1354,8412539555860442194052),(1355,125356540223542),(1356,140753461969069),(1357,9445868003702574022860),(1358,140204578291884),(1359,1153027619828400285),(1360,144294679032498808325980660704658176843801),(1361,114905475416096),(1362,9445868003702573760684),(1363,9408839379524223475862),(1364,103912238432348),(1365,184665178586136593),(1366,38387896237737305700835372),(1367,127008962322565),(1368,1013416031379726472),(1369,846777897297813668),(1370,1031425481885687955),(1371,1040433780048076967),(1372,8523220012053610373207),(1373,9076653871010986516646),(1374,106115557138606),(1375,103915996954781),(1376,9224371956933029675165),(1377,1148538865957093533),(1378,101167217918125),(1379,454896551404675113),(1380,8117414157133615865989),(1381,77380587570800888680784041),(1382,864776896871931929),(1383,69825297104947),(1384,609126650398519927660924878935),(1385,1148553160883396798),(1386,8412530502476195242009),(1387,247720521641435143),(1388,140204712976565),(1389,30240126844950),(1390,1720413),(1391,13960323208),(1392,391851654179504150),(1393,125909249327237),(1394,47833453846550),(1395,68726724976693),(1396,238708374114467845),(1397,990895282853224595),(1398,62870636653085369849487502),(1399,68725651243059),(1400,563000534983155732),(1401,1040432129304043655),(1402,15369732229),(1403,9371909852130196578344),(1404,1126035161940942995),(1405,97867072192659),(1406,100615851262099),(1407,1148553160883421371),(1408,8523260544995784310824),(1409,7674552683927042113669),(1410,828750302635163671),(1411,7674606730971398152334),(1412,990912327162527901),(1413,101165607100566),(1414,9298023808193998979227),(1415,14462814842529937571886),(1416,292766963879641105),(1417,67626274054214),(1418,76169411045734638519992476),(1419,140754602811568),(1420,114362363879557),(1421,1761476),(1422,562985690770677785),(1423,140753461944496),(1424,8522967772538641768473),(1425,1148531716178313370),(1426,936844940499099784),(1427,8117414164280642871441),(1428,127008694296791),(1429,118210789040275),(1430,135254360244374),(1431,106115557081245),(1432,74356280539203979342659716),(1433,9408668240540568223894),(1434,106115221364872),(1435,69521019982603231002017926),(1436,995397782700515474),(1437,828754151395762311),(1438,9445602264933327036576),(1439,1153045214430601376),(1440,77380587377133459179102368),(1441,1153027620096901280),(1442,1153045214095081632),(1443,4990042272347147856988088550359193),(1444,101165808427141),(1445,633901772310026670653931184297),(1446,981897982155816976),(1447,1605725),(1448,1153061708178972848),(1449,8781474434586324025489),(1450,1139516820946346144),(1451,1153045214430617760),(1452,9445881522746383933623),(1453,9224227824150620029085),(1454,423386197420032007),(1455,9408708773487305965734),(1456,846777897163235461),(1457,135252212621465),(1458,139098959618201),(1459,1153060609606852796),(1460,454892702778236933),(1461,572010484829003831),(1462,563009333559263261),(1463,124806919266468),(1464,140753462108336),(1465,9334809159366584303656),(1466,127008761372838),(1467,127008962699430),(1468,8523224525002509566087),(1469,67102135271650004267352209),(1470,936845490254913671),(1471,1031425481885761669),(1472,9076874545743393079471),(1473,9445881522744773222569),(1474,9076626847213997645974),(1475,8523251547150365376687),(1476,8523251547150365401238),(1477,1148541614467727510),(1478,140754468741280),(1479,9482639885311252045960),(1480,8191183131675536392342),(1481,139103053660188),(1482,140200014946457),(1483,140203236270257),(1484,108313439436965),(1485,1031430430090764457),(1486,15101116552),(1487,9445746381770670342316),(1488,16980386002),(1489,15369781453),(1490,139101174472878),(1491,1108012517093662791),(1492,9445881518900173586611),(1494,69827377872958),(1495,127008693616775),(1496,9297978754048064987190),(1497,9445881518899099844780),(1498,9298194926832661831741),(1499,824242854582878340),(1500,9445602261634590810272),(1501,9445881518899099713708),(1502,828761849185247365),(1503,100617462030469),(1504,810733703222796349),(1505,63777626210742464689619076),(1506,292766964148019217),(1507,9798992004),(1508,140203236155558),(1509,6752265019837868179496),(1510,436884902143983641),(1511,1008890439305035872),(1512,16980336836),(1513,3209981195944173215769),(1514,131400163344446),(1515,999917325514907783),(1516,4624934141285242556498746354671768),(1517,14631420108),(1518,103366643876021),(1519,14647012062339038109700),(1520,1148517422460141725),(1521,8412584592957033013417),(1522,118209446625427),(1523,118209647976595),(1525,47832917008403),(1526,34088551653395),(1527,92369446559772),(1528,69826371084375),(1529,9445881522747390746814),(1530,106115690905654),(1531,869298094457921700),(1532,391851654649405465),(1533,32989308690452),(1534,16980263117),(1535,572017629976780822),(1536,981897982156210240),(1537,69822679752751),(1538,463922444504588310),(1539,1144034165945630846),(1540,7674638256169058181253),(1541,139103322210509),(1542,1148524020469465248),(1543,7121289989799294664864),(1544,1139548160047980764),(1545,9076653868811761819798),(1546,76774722469722402436710526),(1547,14899929223),(1548,16912310332),(1549,38085074315869460290191404),(1550,8389484636),(1551,15301697639),(1552,118211393142934),(1553,68725651243067),(1554,69827176046639),(1555,69825296998447),(1556,7010591510958125006983),(1557,7084396500551491420312),(1558,2072805),(1559,15503966423),(1560,106115490046133),(1561,122060220588182),(1562,1148557009711120606),(1563,3763487110841554223108),(1564,14899929271),(1565,1148539963723669685),(1566,9298127387684947132540),(1567,30239858483222),(1568,106115221364886),(1569,68725651284027),(1570,2576128491667288936085707345477676),(1571,1148524020469465245),(1572,1153061707843240112),(1573,8523220013704153186436),(1574,184724061036560),(1575,77380661164111953510400169),(1576,1157525168114368566),(1577,168797668150216573936684183442075429158916),(1578,127007553347720),(1579,139101174464657),(1580,9445872497403912167588),(1581,8523702366),(1584,8523256050199297187976),(1585,141295700901952),(1586,130618134431408136),(1587,68726724984891),(1588,130857387729111),(1589,4095641094161963606038),(1590,98967322140813),(1591,572024229395554336),(1592,572025876515348512),(1593,108312969494662),(1594,15235514564),(1595,1148518522240155798),(1596,15503909014),(1597,1013415480079679516),(1598,1148544913002389673),(1599,9335079376994165071905),(1601,572024229395554366),(1602,69826370846779),(1603,571992890495377430),(1604,16980435173),(1605,140204712566957),(1606,139103053660364),(1607,932341890627543180),(1609,8412683654554367066212),(1610,140204712886460),(1611,981902929958592644),(1612,869295894495019172),(1613,269902968788186869195566759980),(1614,9445881522745444204584),(1615,6641575533349660557364),(1616,125909182128261),(1617,8412508017467434606692),(1618,945858738031607955),(1619,14905446628855839596585),(1620,571992890025566240),(1621,127008761110703),(1622,981902380337037398),(1623,9445602263833748349104),(1624,125358687567913),(1625,628950012780200493316701388825),(1626,9408947493957323702462),(1627,118211594346631),(1628,114362968227976),(1629,21103644601263457654040081686669410348),(1630,1148553159809441964),(1631,106115154485405),(1632,1819515279198765102),(1633,1071978770998018190),(1634,1153027620231151761),(1635,144296838723706290810476723457673614475268),(1636,3579060193706555678737),(1637,127008023117960),(1638,2576128490155799620174094440783916),(1639,87971198992407),(1640,170161456337575601869779096912309474443270),(1641,77379959755438803841941536),(1643,77380661402830224773333190),(1644,563017030140698653),(1645,119688342092277903713206338),(1646,135255434059942),(1647,1761373),(1648,8523287566048020906046),(1649,1139537163991171100),(1651,563003284902903825),(1652,563003286043754525),(1653,12953534641),(1654,9335092958717722132648),(1655,8523395679381877997718),(1656,564557484106178380711456907418),(1657,7674633752568625479820),(1658,1761413),(1659,135254360342735),(1660,74357461319984127709347974),(1661,13960265861),(1662,252559716987521837668862312452),(1663,69827377872990),(1664,9445881518900173734033),(1665,126459139506230),(1666,140754603188429),(1667,936844940499099788),(1668,950363987329343654),(1669,828761849185288349),(1670,16980385952),(1671,463906499438460975),(1672,12876304794493026664514),(1673,2515281262251981717995589676318748),(1674,126455112310824),(1675,1148547662855405744),(1676,292766964148076561),(1677,74356059178275094828277929),(1678,130300517253180),(1679,140202431144134),(1680,8412683654553561759844),(1681,563017030878896181),(1682,140752589545632),(1683,1035945575395221638),(1684,1035950524204638342),(1685,6198795139782940852264),(1686,9445881522746383900855),(1687,756688860172288040),(1688,1139548160517742812),(1689,122601385640006),(1690,57430765657764013261602950),(1692,846777897163423897),(1693,121508719468666),(1694,1153061707440586897),(1695,1153047412648550576),(1696,64985961599428849659052072),(1697,9076798001593969991833),(1698,120956816400534),(1700,950343643813716100),(1701,963860487056687190),(1702,101165808427143),(1703,262463237744553761983627837444),(1704,62870636653085369849487496),(1705,14765744324),(1706,129757876101284),(1707,129757876101316),(1708,824251100920053800),(1709,120957823156389),(1710,262473513614020486333089488900),(1711,140204712665245),(1712,17614096561584327188230061121174118446),(1713,1035925232349929606),(1714,140753327890608),(1715,887308094383890564),(1716,563003285842878496),(1717,563000535318634528),(1718,140752589668512),(1719,130855843766437),(1720,391858252256043033),(1721,2028404386586195586886435954900998),(1722,1153061708313141438),(1723,9224480049372071608498),(1724,436884902144081949),(1725,828755250907390085),(1726,436899746758762521),(1727,4612122903329531928601),(1728,436878302859436054),(1729,436884899660742676),(1730,1153061707239112879),(1731,140754602811582),(1732,4685864843627626668057),(1733,1153027619761234080),(1734,423386197419933718),(1735,1802373),(1736,1148517422661345425),(1737,1008926177124515936),(1738,262474421489161483201370275844),(1739,69825498636355),(1740,1153060608667033757),(1741,87971199107205),(1742,101166412406934),(1743,1040449725517054102),(1744,3468379737510098706453),(1745,68914084830722792200937504),(1746,1040432680737775752),(1747,8523251547150365376678),(1748,1876178),(1749,1076486769141743812),(1750,1148548762367180998),(1751,1876115),(1752,1139548160517439645),(1753,563003286044024861),(1754,1139536614974202025),(1755,391843405828792327),(1756,16846127300),(1757,1153052360450580625),(1758,4686035998007800373303),(1759,32989040254996),(1760,14430101639),(1761,9445602264933595521193),(1762,1157564205609975989),(1763,1153051260939149481),(1764,16980304077),(1765,1859804),(1766,9335047910078071111704),(1767,896286151345365074),(1768,13893140616),(1769,118211258417287),(1770,140203236311206),(1771,292768064666312729),(1772,15101255815),(1773,1876188),(1774,572013781216305199),(1775,887308094182588581),(1776,1802387),(1777,1013430876397756576),(1778,562985691106394148),(1779,571992890830938160),(1780,454892702778335252),(1782,7563957791726800871560),(1783,9408974522701712081052),(1785,140751381332143),(1786,1153051261006373040),(1787,5192928284126266615204974404575388),(1788,1040457421293019305),(1789,981897982155882520),(1790,123709689569415),(1791,423386197889835033),(1792,9445872513898734149806),(1793,125357211312192),(1794,828762947891437631),(1795,572025878662783005),(1797,563000534513369133),(1798,391858251249369095),(1800,4685909891719199383574),(1801,828759099802173573),(1802,74657958578269128305721480),(1803,1139537714687156393),(1804,2028404386586195586889184733970438),(1805,7674633757517434462344),(1806,262474118076930293647676858374),(1808,9445881521098727366875),(1809,92919471218838),(1810,14905446628856040898589),(1811,7933050317332106633369),(1812,116010826244260),(1813,1148544363783618662),(1815,15503908959),(1816,1031427681043259561),(1817,6789217067426303516838),(1818,119687567288493311217205314),(1819,16980386007),(1820,1648378493358686257),(1821,1031424932129742981),(1822,1076487319165960318),(1823,572025879535558743),(1824,110016861820443817507520556),(1825,9408965508355497320620),(1826,572010485164728352),(1827,391847256133115929),(1828,12839492372788973019164),(1829,1112492474403037348),(1830,8707894651362471149736),(1831,1153060608197492942),(1832,32040297760945562395926534),(1835,609136019573626447386241253544),(1836,9445881521099197178046),(1837,423386197419933721),(1838,14905541226988472623148),(1839,4685909891719534927897),(1840,69827377856604),(1842,549493036447842323),(1844,968375085223272584),(1845,1013431975908999325),(1847,1004407726102994969),(1848,4685909891719199383577),(1850,55617340012335922936791142),(1851,100617461989529),(1852,69827377856572),(1854,1153060607593291950),(1855,9445759909613526188128),(1856,572010485164728400),(1857,454896551270432809),(1858,2150079032935904534211003999731716),(1859,144296838723706290810587421937615168020501),(1860,2150098843603716468584700197396484),(1861,1010191112170186332089059213378),(1862,119989097627488584571437060),(1863,119687567144360528807575596),(1864,140754602811585),(1865,869295893689606294),(1866,91813382119477),(1867,15101116612),(1868,9297848144166145523836),(1869,68726725025851),(1870,9335065917328211706009),(1871,9408708772937214402710),(1872,9076838540037124972679),(1873,8412724217738882654304),(1874,1139533865859792992),(1875,123315119627687931564097602),(1876,9445602263833815474329),(1877,9445872502354130616416),(1878,7305658333200229924999),(1879,69825297096763),(1880,140203236565190),(1881,3006759),(1882,9408695262138332397718),(1883,9334921799941246754983),(1884,869295344135118998),(1885,139103590449316),(1887,119687567144360529008975916),(1888,68726725247027),(1889,8117378109642684268596),(1890,77380661294713592918311065),(1891,141304223498304),(1892,1148557008100139191),(1893,1153061709118496958),(1894,9445881521098123124919),(1895,1153060607593193646),(1896,122106193731488467680346156),(1898,140754602811564),(1899,9334935305786890158132),(1901,1134991228871409788),(1902,106113677393944),(1903,9408852910117267865652),(1904,855785096552431751),(1905,14905446628856175190060),(1906,17614218290707897049534109230584750124),(1907,981897982156128310),(1909,8486204919017993150497),(1911,1135026966690889852),(1912,1035947774888738918),(1913,6715317457702084681753),(1915,106113677393948),(1916,7121294493398921978023),(1917,1148539963723554973),(1918,981897982156111924),(1919,125909249401001),(1920,69519950026403262925840521),(1921,125907236135081),(1922,981897982156013608),(1923,1153060605781155993),(1925,1148557008100360373),(1926,17114325164),(1927,563009333223759925),(1928,67623992074276),(1929,77380661429847974045417676),(1930,14905446628856040955950),(1931,6198808639032118452264),(1932,1026921330488934500),(1933,563000534983155748),(1934,5756032705080064180249),(1935,88520954478620),(1936,88520953921552),(1938,756693258352263196),(1939,6198795139782940868648),(1940,101166412513425),(1942,6494042131851214160008),(1943,144128933447737351),(1944,12483698857),(1945,837762450564874376),(1946,95669055627419),(1947,9335043388883304947857),(1948,12819292332),(1950,981897982155915292),(1951,454899300049502253),(1954,106115691372716),(1955,1040432131384615062),(1957,10847144917140509089798),(1958,10847144930335655264275),(1959,8523251547150365376681),(1960,869294794445946934),(1961,855785096552456327),(1962,869295894495019143),(1965,1008906931979452512),(1966,828762948495548566),(1967,490925348289396781),(1968,9224358429639392583858),(1969,572024227247915055),(1970,77379369905517797554552856),(1971,564558995337248886891071504553),(1973,269902967459890680502558244892),(1974,9076667382909313130665),(1975,58337460022479933414908054),(1976,391843406298685460),(1978,633901772826603069157905178793),(1980,84122774044726),(1981,8412404431376664789092),(1982,828761848916770973),(1983,1035937327917416615),(1985,846777897163538601),(1986,9371594577066535952409),(1987,810732055700734004),(1988,172884213794315999365151217887529065201710),(1989,572024227046481959),(1990,15369609380),(1991,1153061707239252137),(1993,1035945575193837702),(1995,129757741392005),(1996,314473645979557527896218501152),(1997,1143998428126150782),(1998,91812912316438),(1999,1135007721545826428),(2000,311998672742776795077575876647),(2001,2555846072693576652372803670343702),(2002,171519926963825246001728762837231802195990),(2003,1040432131183337622),(2004,140753327726768),(2005,990912325283455116),(2006,17614360195764928077432756408097587204),(2008,123615875086315979421130761),(2009,1040432130780610710),(2010,270245116042616837),(2011,9335119960524209971369),(2012,569517103277352646072947966097),(2016,9445881522749001294014),(2018,436871705521209361),(2019,15503843494),(2021,1153061709319823553),(2023,96218610139281),(2026,140752992198832),(2027,828750302635278469),(2029,9076838540037124710535),(2031,1153060608197271740),(2032,125359358738473),(2033,125359359328352),(2034,139653278924926),(2035,9408879933363091505321),(2036,125354526449688),(2037,98967321616436),(2038,125356406538292),(2039,139653278580777),(2041,77380587377135656591196184),(2042,130857387548838),(2047,1153048513300791471),(2050,1153060606788083888),(2056,140753327480999),(2057,76473782494107423305220253),(2058,981899631423553588),(2059,1148557005885464733),(2060,1153051260939264175),(2061,571992890830938144),(2062,8264843959344669401113),(2064,9335183040058936975532),(2065,140752589652175),(2066,1040432681274671254),(2067,436900846203306001),(2068,828762947488784520),(2069,2150098845719558045365482201071620),(2070,9408843893572164190248),(2076,7084410015749225414812),(2077,1148544913941913775),(2078,270245118056177705),(2079,140204712976577),(2081,139100570427549),(2083,633901773084934047934401052772),(2086,6789108968388379574326),(2087,1130507972356915350),(2088,114362498097287),(2089,292749920375586836),(2090,8191340761509778399382),(2091,238718270792957957),(2092,1139516820879048857),(2093,702645111263600673),(2095,7674737355143680040982),(2096,9334881264245931319432),(2097,1139511872942620841),(2098,15436906664),(2099,126458870956128),(2100,125355601100824),(2101,139653413142654),(2102,125356539822121),(2105,1022421581367271574),(2106,127006948868228),(2107,5192928279894472853236560499785897),(2109,139653413634174),(2110,126455917617204),(2111,126459139489844),(2112,126459139850336),(2114,499956189795901522),(2115,76473044444180145037426716),(2116,9371770231199187894398),(2117,126459139260440),(2118,9335092933978173546649),(2119,125354795393052),(2121,124809201172684),(2122,1153060608063275196),(2124,9408879909723121746089),(2126,391830761445163027),(2129,2150185501824687082370019671310342),(2130,551275048751903001356574278560723528859654),(2131,423386199231766535),(2132,551275048751903001356574278560723528859673),(2133,122106193731489567527501856),(2134,824257697989820468),(2135,1153060608667255003),(2137,1139532215585407016),(2138,16979828883),(2140,127005875118215),(2145,1153048512159940783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2727957 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c33790a51981 0x2fc453f85710812 0xa1c689854d1466 0x72400484dd0c32) (w 0x235457b813710ce 0xb42b487270ece 0x232c46788c30c1a 0x207a078c0f116e6)) (q (w 0x4de0e98c0916fa 0x16fa0b8cd110b65 0x3c4306802d0eea 0x10f61c08d38850f) (w 0x2ba22d9c06b12c9 0x316c4b3406b80d6 0x1ebe8548cc08e77 0x291e2e883f117b1))) (q (q (w 0x20225d5c67501e1 0x3712404c1c3077a 0x238c54a837708fe 0x3c45b588f91012) (w 0x1d9c4ac8953050e 0x20265d5860d005a 0x15342b880ff1a89 0x1c9c28f861702e2)) (q (w 0x25642ef892112a6 0x1744306802d0ece 0x31fc5d58809112a 0x2a82404cbab050e) (w 0xbdc22184030812 0x177c3d38619100a 0x177c28f4a958392 0x2a560e48a951543)))) (q (q (q (w 0xa7c12582191041 0x56c0ac83711f4e 0x1d8c0c2818b0312 0x23e461587070656) (w 0x12845b583f1148e 0x2a5444a85d120ca 0x10dc078880910ee 0x25644908953050e)) (q (w 0x2eac306802d0ece 0xf04179844481e3 0x3c463f84dc830b 0xb43b389590bbe) (w 0x3c65d582870c1a 0x6263a882d50d5d 0x3942143c6dd12ee 0x11e2b78571008e))) (q (q (w 0x1dd434a8499121d 0x18340168b730ce6 0x14bc78243c181e2 0x17442b343f18a76) (w 0x202644f875188fa 0x25de2ec85a50c2d 0x291e30b85a11bb5 0x417a54ac24b00bd)) (q (w 0x182a2b6c4890ada 0x70c52343098612 0x2dce1e080f1110a 0x225a523ca4701e1) (w 0x19cc52381c30932 0x3c434a83c116e6 0x191a1e0c0f10ea2 0x41aa3a8c47d18ea))))) (q (q (q (q (w 0x1d9c34a84998932 0xb407883c10bbe 0x10dc0b2402d8c1a 0x1dd453a40f18eea) (w 0xf06015899e82cb 0x3cda523c98f122d 0x227c43085d11f9e 0x1d9c63181c30396)) (q (w 0x222253ac1b70e4e 0x46c3ce4b7396ca 0x222a3cecb7306fa 0x1dd46e34b7396ca) (w 0x2f663ba8f069757 0x3cf25f4c47d14b5 0x2fa429d8bd10a5e 0x1e7229dc84508fa))) (q (q (w 0x3a323cec1b70386 0x318c523410b8216 0x1f2a62ec5df0e4e 0x17346004c5f8802) (w 0x14be2978c5498ff 0x2d9262ac6f70d41 0x46c0a54b6583a2 0x318c4c74c8186fa)) (q (w 0x1e2a4c7c74b0e4e 0x314a648c0f501da 0x13742ba84fb0b4a 0x16aa2d2c6190c2e) (w 0x1bc2d28e350a4e 0x3ac3c187810f22 0x1d9c7c745a5804a 0xd0e3ba83428b57)))) (q (q (q (w 0x1947e78ba518ad 0x1e460db87750f66 0x1d2648b8c630e91 0x19fa629c02d0e4e) (w 0x140c32d8c3701ea 0x27043a44c378092 0xb41298727186e 0x1d26084857513ae)) (q (w 0x245c44f85e911d9 0x1f263fa87c88bd3 0x11f425847f5891e 0x315e1ba9042986f) (w 0x1042d2854f0021 0x4ec2b88575004a 0x20ca631c469027e 0x10243574cc1815a))) (q (q (w 0x23f2357ca3317e2 0x146266ac9111d92 0x1dd46e1451988fa 0x4222432c3e510ca) (w 0x3c44d74ce5824a 0x12cc1728f7e935f 0x27e423e808d149a 0xc643ba86511a06)) (q (w 0x3c1c01642e5870a 0x14e46e649f98eea 0x11f45d58acb1eca 0x27e48458ff30d2a) (w 0x19bc32887270eea 0x30b448649f9805a 0x26ba4fcc66f13f2 0x21e24d7c76b1f96)))))) (q (q (q (q (q (w 0xb45ec8d118942 0x11f483a84b29a27 0x34de557808d1b5e 0x291a689c9f91a25) (w 0x373a523c74b0ece 0x23441a84b5050e 0x185c26e8523214a 0x177c28f8b5d0c32)) (q (w 0x23bc1908a47122e 0x3444689891111b2 0x27e6002802d13f2 0x3632629cc5311d9) (w 0x3bf23a4c1090e92 0x2b2c29c8e4f0b76 0x41fc4d08fdf1756 0x344e3ba866f0e4e))) (q (q (w 0x5c436b86a917e1 0x185c26e888f0a46 0x177c28f873b0c32 0x1dd46298d130e77) (w 0xc01687270632 0x26bc4fc80050266 0x3cc076816e98a7 0x239433f896101ea)) (q (w 0x94c4d78c5311f6 0x27e40998003005a 0x31744c7874882df 0x27e40b788d911de) (w 0x2d7470c844482df 0x340c1d6832113ae 0x185c2d089a5192a 0x263e3378651000a)))) (q (q (q (w 0x16ec4fcc5550ac1 0x19bc2d588b718a7 0x334a2d5c7671a0a 0x26945b385a1075a) (w 0x31763b387190d2a 0x94c4c785d70b56 0x2fa22d5c16f005a 0x41fc76185bb202a)) (q (w 0x1d2c01687270b56 0x1d9c682866f0ca2 0x263c62e908a931f 0x3bc24c7c65102de) (w 0xb47158f8f18a6 0x1b5a629c7671a0a 0x175c22182ed051a 0x1acc0fc875b07fe))) (q (q (w 0x1c640b7876718a6 0x2dac681428d931e 0x30b44c7c65120f6 0x2dac4404c5382de) (w 0xa346294c9590d6 0x23ec5b5896098a7 0x9dc0858f9c99a7 0x101420081ff0f9e)) (q (w 0x1114220833905da 0x23444f8b69077a 0x259c4ac8b651e7e 0x12ae01683210956) (w 0x11e424989f91dcd 0x148c2d084b7096a 0x177c04686190c2e 0xb466984ab1206))))) (q (q (q (q (w 0x314c688828d000a 0x34dc66944ab82de 0xa340b7802d0956 0x2392255cc531a22) (w 0x12ac46b88ed0f5a 0xa36629828d02de 0x3bf481c86eb1f81 0x17442dd8f030c8e)) (q (w 0x26847618b6708fa 0x1d9c68285ab20fe 0xb4393874b0e32 0x4cc001816f086e) (w 0x1d42255c66f051a 0x16ae3068bd31966 0x15345f8865314fd 0x2426e888f02e2))) (q (q (w 0x23f448185df1542 0x1c9c4c786950b56 0x12ac146816f000a 0x235c73888ec8b57) (w 0xa340b784ab0b56 0xd5c49f813e8957 0x263407a80ed080a 0x239408483210cfe)) (q (w 0xc255800511f6 0x94c0b7828d0266 0x1d9c224416f805a 0x85423e8eba851b) (w 0x11241a1890c8893 0x270a255c66f005a 0x29ca2d5c7671a0a 0x1bac7ba86b90a1e)))) (q (q (q (w 0x36d44d28b670cbe 0x16ac3b38719042a 0x263a2d5c66f005a 0x16ac255802d0892) (w 0x9bc487444982de 0xd0c43645ab90f2 0x18344d385ab211a 0x11240b7802d04a6)) (q (w 0x197e1a1890e8b57 0x197c5908165122d 0x23ba0b2c337005a 0x16ac0b283438686) (w 0x11240b7802d051a 0x10ae3b3842a82cb 0x10aa2d5c3832119 0x22023a8c33715b2))) (q (q (w 0x334c01685ab0f5a 0x594224816f0ea2 0x21ac2d588fa8ea3 0x11240b7802d0ea2) (w 0x10ae19b842a8ea3 0x4242158e1112c1 0x7e4737875a8857 0x263e38c8767127f)) (q (w 0x153c7a687f51ae1 0x36dc2ee85a50022 0x4ec09f8c63004a 0x263c59089670212) (w 0xb412987270856 0x2b6447d442b866e 0x5bc0b287510856 0x11a2d2c449000a))))))) (q (q (q (q (q (q (w 0x429441a82870d5e 0x318c30c84dd020e 0x11e55085df0012 0x10ac47e85a51206) (w 0x1c9c22481650ea2 0xcdc002802d04a6 0x2d0451b416582de 0x5be18c8775070a)) (q (w 0x1d22215ce03121d 0x5bc83d908b0bbe 0xb483f842b01e2 0x2f442968c0081e3) (w 0x11f45f4816f17fa 0x16963c8886c8893 0x11f432386f70892 0xb40db80f10d2a))) (q (q (w 0x36642a388448893 0x3ee2357c7751756 0x1abc427831b0a8e 0x11240de81c708fa) (w 0xb42b480f10d2a 0x12ac32f40f1836e 0x3c60b2802d01e2 0x1a544358d991de5)) (q (w 0x314447d8d0305ca 0xb439380f111de 0x333c6c640f182ca 0x10345b98b6919fa) (w 0x177c06d8b5d13ae 0x24345238321122e 0x1284046816f11b2 0x6dc002802d04a6)))) (q (q (q (w 0x5be078865102ca 0x5ba172c5ab0b49 0x59417284a11a6e 0x23ba0b7c0f1005a) (w 0xb94250816f17b2 0x5be0788165005a 0xa342f48b210685 0x4cc00181bd066e)) (q (w 0x59401680f102de 0x12d402b8d268007 0x1f940468547160e 0x2dac4044057a116) (w 0xb429d85d1134a 0x32542e889a481e3 0x15c0e180f110c6 0x5940db81c90396))) (q (q (w 0x15e0018569005a 0x15c0e4879d10d5 0x15e0b28003005a 0x1bfc35985471a01) (w 0x29d45b2889f108a 0x72c0e1802d16d6 0x2d9444440f18942 0xc0e184a101e2)) (q (w 0x21aa078c05702ca 0x16ac56c88810f5a 0xc0e4805701e2 0x2ff2001c165005a) (w 0x1434252801b18aa 0x2345f48bd10966 0x1b14368405788fa 0x8ec5d28fb71696))))) (q (q (q (q (w 0x293418c8775135e 0xb41be842b011a 0xb42b480570006 0x177c234873a81e3) (w 0x2d5483f907b036e 0xde418c8775135e 0x1c9c215908b10ca 0x5960788003005a)) (q (w 0x3d141b48eb71fbd 0x26920b7c3790eea 0x2fc2063c767018e 0x5c2146c54d210a) (w 0x147c30b84dd111e 0x3f3c80941718bbe 0x71c566884f0ba2 0x177c1468171036e))) (q (q (w 0x236443680c7122e 0x5bc4828911121e 0x191c37586f10df2 0x1a5423e8f030c9e) (w 0xb439380f102ca 0x2f4463f40c78006 0x18dc4118c731b1e 0x16ac7e38a37036a)) (q (w 0x90c1be859b011a 0x3b3c18190c281e3 0x3d1c095825c82cb 0x31c07884a1177e) (w 0x1282078c02d0006 0x2abc70b86471452 0x3c40b7c6950c72 0x31e001802d018e)))) (q (q (q (w 0xb4001808d1901 0x97600b847281e3 0x99c45d8b170aaa 0x1c6457c824106b6) (w 0xb963b38d050e06 0x421a1a1c0f31415 0xd6e3a59017211e 0xd341ad88b10e89)) (q (w 0x1d9c38c874b0006 0xb9407f8a7886b7 0x3cc1de83430276 0xc016870306b6) (w 0x422c83f81c90c76 0x1eba172c0c701e2 0x28cc5f8828d0812 0x2430c84dd02e2))) (q (q (w 0x177c5508c5b1b2e 0x1c9c83f82e520f6 0x31c078908b0392 0xb963b38b8282e3) (w 0x418c51681a11721 0xcac1ba812501d2 0x1ec70a8f3886b7 0x7d41ad88211ea6)) (q (w 0x315c5df83751e52 0x8ec83141f58dda 0x3c641b6435b86ea 0x2efc1ba835b03ea) (w 0x256c02341f58656 0x41ec0fa866f124a 0x7240b8833705ca 0x183439380f12116)))))) (q (q (q (q (q (w 0x10dc001802d04a6 0x1aa44f84047818e 0x39743f786d30546 0x1fec29182ed184e) (w 0x13742228441098a 0xef44bb8aa10c32 0x177c62d8d970386 0x7400d847481e3)) (q (w 0x274c68285bb1a5a 0x5c634a8767134a 0x23b407983bd067d 0x98c1b841f59102) (w 0xb9637c86eb20e6 0x7d40788f39215a 0x32cc43140f183fe 0x7d63068c750ba2))) (q (q (w 0x7d21adc5d118e9 0x3aec323817101e2 0x11f402b8f971e06 0x1a5406380030ad2) (w 0x9d2063c02d008e 0xf7453b8f310476 0x31c1ba82151c62 0x11e001802d008e)) (q (w 0x312c0da820f0999 0xdf42cd8637011a 0xc02382430942 0x4ac62540c7805a) (w 0x12a42b140f19e8e 0x155c8309063108e 0x2efc1ba870701e2 0xc02380c701e3)))) (q (q (q (w 0xb4023816f005a 0x24a43c340038006 0x41c10587bb0efa 0xcfc1648323064a) (w 0x110419d813b12f2 0xb61de80f3088a 0xb4023cfb50281 0x419a016c3bd01e6)) (q (w 0x13b469840c78006 0x419434a80c70b86 0x5be0f188c0818f 0x38920b8c5c31815) (w 0x155456141b590de 0x12dc02884ac83eb 0x1126095837087bb 0x5a234c1e313d9))) (q (q (w 0x411a255c52d0a72 0x170c0b885432046 0xc840866f0ee6 0x41c2468574899b) (w 0x13b62a789ba891b 0xb20f6c1ed0535 0x1c74608402d8376 0x7c40a7429b8b86)) (q (w 0x7c6481837d010e 0x21d228fc7730535 0xc2b4851f00ae 0x3aaa02bc4cd018e) (w 0x3b1c18c8bab1bea 0x224a29dc90b0d2a 0x854470802d06b6 0x14ec23e86471d76))))) (q (q (q (q (w 0x18f412980030d2a 0x31c26680570a3e 0x408c2f78ef080af 0x170c3b989b302e2) (w 0x15e02b8003128e 0x42ba063cde11081 0x199c6c986cd0d92 0x126c1228a1d096a)) (q (w 0x2347528d8f018e 0x3a92063cfe31d46 0x3b1c18c87411cfe 0xd6e0018fe31216) (w 0x253c44d8719127d 0xd6c07888f7114a 0x3f8c06388750942 0x29da001c0570006))) (q (q (w 0x1bdc1c68c591956 0x25ec5d087e31ab6 0x1122063c7730b86 0x150c0b240f18496) (w 0x1c1c33041658ee6 0x5921adc24306ea 0x111c45541658b86 0x15c00184a10893)) (q (w 0x27b40f180c6899b 0x5942e184490ee6 0xe02b8003099a 0x2dfa063c0d9133d) (w 0x15a0b2c487145e 0x2562001c0031912 0x1e1c3eb40578ce2 0x1ba4810444985f6)))) (q (q (q (w 0x1c542058754899b 0x256c63e893c8a3f 0x14ee46788fd12ce 0x32ac3318297053d) (w 0x3964378871f0e42 0x107c3b786b3172e 0x2a3c2d080308b4b 0x18de3598c688b57)) (q (w 0x254a327c5f31865 0x24f44b3895b0c6e 0x18dc33a853a8c6f 0x18de041814a8a77) (w 0x23f42a9812f1715 0x259c36589108cbf 0x19840e48c5c8cc3 0x307c4b387090b56))) (q (q (w 0x24f447e865f1292 0x254a32fc53b12ce 0x14ec49e866f0b56 0xde462e89108b57) (w 0x19cc33788cf12a6 0x14ec47e89670b56 0x3352330c87b0cbe 0x16ac33081c90c0e)) (q (w 0x16ae49e896710f6 0xde4330c673119d 0x19861ba86608d5f 0x193e47e864f1291) (w 0x19ec3308d2311cd 0x23f435789110d02 0x258c3b48bf28cc3 0x17cc327835f0cc2)))))))) (q (q (q (q (q (q (q (w 0x21ec32f85ab1292 0x14ec4b3893d11fa 0xd7c30380e486bf 0x39649e88fd12ce) (w 0xd7e4738d231221 0x14ee47e8c391279 0x39429d85d718b5 0x191c34b85d481cb)) (q (w 0x36a42b386f70aaa 0x1b146b7453b88fa 0x16ae14984c70a72 0x1cca117c22d045d) (w 0x16d4314464f82da 0xac6ae465f8bde 0x1abe3bc8d8a8cc3 0x3d41178bdf06ad))) (q (q (w 0x932362c32101da 0x176332866300ba 0x1b2e37486ef16b5 0x2d0c5cf83d519d5) (w 0xc48446cd9772 0x1cee1bc8a2c8e3b 0x1d0646386731275 0x1ddc4328be31cf9)) (q (w 0x32c446347498b86 0x1da60018e370ea3 0x1da43bb85c30e6d 0x1da43bb829a8ed3) (w 0xa6c3a487688537 0x11bc64b8e968e93 0x1da600d801d002e 0x11ba0fac5bd03e9)))) (q (q (q (w 0x2423bbc1310252 0x9409d40918796 0x310c3e74025827e 0x11f42b6477d9ad6) (w 0x158c2c985d48adb 0x22442545938ace 0x20c08988528f23 0x53c0a48d4d0112)) (q (w 0x1ebe1e4903c8f3b 0x2b8a062c4a70189 0x3472253c21f16de 0xd2c32685a1075a) (w 0x87c243816516de 0x5640b083fa82cb 0xfea243c113097e 0x168c26247bb873e))) (q (q (w 0x177c00484dd0fc7 0x1f9c209870d18de 0x104e0e487d50f96 0x110a3f2c2f11009) (w 0xfc6a747f5987e 0xd64012813f064e 0x20265f687f506aa 0x211e68b877b0db1)) (q (w 0x1d1e2d0860f0e8d 0x1aba432c33119d5 0x20462546af83c6 0xdf4121827914da) (w 0x2af47c1459b8b36 0xc46f488f86fe 0x22ae5e08a5e9137 0x2ffa458c4e31025))))) (q (q (q (q (w 0x168439948bb880e 0x1c643b38b669253 0x5247118386927f 0x25ee2e08b3e92ef) (w 0x2d124c7c40b1909 0x16d431549a183c6 0x26be3458e60934b 0x1e242a685e3214d)) (q (w 0x3d407980ed0b62 0x17d461c49bb9022 0x168c2ee89f49387 0x16842b249d38b52) (w 0x22e619588b893e3 0x1c7c39090771b59 0x1db43ad86b30de2 0x282e36e857293f3))) (q (q (w 0xe6c149842307f5 0x260c02c8b5e9453 0x20e2517c32b06e6 0x1e02523c115023e) (w 0x391c008478181da 0x29b61a6800517d6 0x2c4253acaef1d05 0x14fc6034a798396)) (q (w 0x119c83d453f8a66 0x1ccc3458f1b03fe 0x2562547c5ad0796 0x1a2c54786411aaa) (w 0xf2c78d873303fe 0x10044e94a8f8b5a 0x110430d86190592 0x6f42f449d3888a)))) (q (q (q (w 0x151c43045e98392 0x2abe030806d096e 0x574241853f1bc5 0x159c0c381830ec6) (w 0x71444f88610b8a 0x142a241c1b70376 0x34923b1c47d074a 0xdc2b34ac383c6)) (q (w 0x36a423e83a4960f 0x2d062ff80bc967f 0x5225a2c4ab096d 0xbc0a74b4b9f36) (w 0x301a5a5c1dd1696 0x4b44194b558b7a 0x2bf44194b5b824e 0x2dae2d08f1a96cb))) (q (q (w 0x30525b9c1ff160e 0x3f6c67c4b838252 0x173c2de80169717 0x1c1424e85f09723) (w 0x17c65108fe4893b 0x41ea5cfc5b50ac1 0x2d6c51085531396 0x164463a4bab806e)) (q (w 0x14e41328c07138e 0x30bc25684b30a5a 0x2eac83d8705092e 0x11122f8ca210be2) (w 0x20ca4e3c2ad054e 0x41ea5d5c9fb0482 0x8541068f4506b6 0x2af44fd88329773)))))) (q (q (q (q (q (w 0x18e47a28cab14de 0x3f94835821b043e 0x29be19583731772 0x24b25dccdaf1065) (w 0xde45264bd18c72 0x13402d8bd120d6 0x1c8c7b04bd380b2 0x1a5c14f8c070662)) (q (w 0x1c1c6ab8cab0986 0x8748358f450c72 0x2f4c5dc8037042e 0xc647098ce497a7) (w 0x3f9483d83790486 0x3844194bd397a6 0x37e47a2805b1e9e 0x5fa070c21106f2))) (q (q (w 0xf2c19f40df81be 0x15643974bd981e6 0x1a0c4b04be39e36 0x14045f18cab064a) (w 0x262463a8b2f0ae6 0x168444f86df0dca 0xdc78d8bd90672 0x25ac0ff89330042)) (q (w 0x23b407f89430006 0x17c45378bd3075a 0x1a0c2808be2806f 0xc944c480f50ae6) (w 0xce419f86df0dca 0x8a411080e112c2 0x2f4c1d682b7006e 0x24cc07f8a6f11da)))) (q (q (q (w 0x250c001896b03fe 0x2fd422c40378be2 0xde41a6831903aa 0x25ac4768bd9113e) (w 0x3860ff89430006 0x38415b8f6f165d 0x23b45ec889f06f2 0x7fc4a1800312d6)) (q (w 0x31d4533872e81c3 0x88c6ef85a10dbe 0xeb415b8f1b0672 0x7fc001896b11da) (w 0x185c0688f848447 0x2d40d985d70a1e 0x253c603815b053e 0x165c2d085c50b9e))) (q (q (w 0x884017817f030e 0x185a341cc6d1e8a 0x2ba44b28a679d16 0x1b47e281c719ce) (w 0x301c27c8c8f10c2 0x16842e285cf129e 0x259c4ba81870b2e 0x2f6444f81d51266)) (q (w 0xabc0ff800312d6 0x31b411181d50d06 0x2f6444f80e111aa 0xc4b581ff11da) (w 0x2e2483540e19286 0x3841b9834d17ea 0xd9c55e8baa8447 0x8341098f45145a))))) (q (q (q (q (w 0xdc07083730446 0x91483d40378be2 0x27ec4198f55042a 0x158a070c21306fe) (w 0x165e25482238aae 0x369435b86671066 0xbfc83d8a3d156e 0xdfc0708abd07aa)) (q (w 0x38610a820d0426 0x391c1ab8fa114f9 0xc84084843712ce 0x23b40ff800312d6) (w 0x240c2f8894301c2 0xedc11740e1806e 0x29f43d780ed01ea 0x8be190835713de))) (q (q (w 0x7fc499896711da 0x2354084800312d6 0x1a0e2da8d5287ab 0x4fc45a816b0c9d) (w 0x25ac508889f155e 0x12c20b5c1090006 0x2ee4258c49b00ea 0x253c7e288610a8e)) (q (w 0x11f4323868b02d6 0x41ac7f2821f0c72 0x5ae1ea88d50212 0x253a258c5470961) (w 0x12c44308fc51d2e 0x1404728464f8936 0x240c070816a92eb 0xde2f88943006e)))) (q (q (q (w 0x120a070c86f0ba5 0x5ae2e28d5b056e 0x27ec28583ad1251 0x193c34588330aae) (w 0x3f9410f847d1aae 0x424001896b20d6 0xd3401b8133071a 0x17c44a1825307aa)) (q (w 0x120e3ea855887ab 0x25d22e9c3211bc9 0x162c50585711c1a 0x1ccc39784e10dba) (w 0x1b6c321458b8c7e 0x3d3407e463f8e5e 0x36dc09f88b50376 0x1ea43e18f4b0002))) (q (q (w 0x10041ab8ee30f96 0x60848355080a 0xf0c347858b0c7d 0x19bc2e981090002) (w 0x162e2f487f48003 0x1fec40989f51dc6 0x21f427083c3078a 0x259c760872f0c86)) (q (w 0x23b410a89591266 0xf5446a81ff0ba6 0x140419386e30dbe 0x4244c486e50ae6) (w 0x17c44a1800312d6 0x2a8a270c037122e 0x2e744a788470bd2 0x1cac4ca834504da))))))) (q (q (q (q (q (q (w 0x1a2c476896b075a 0x206c202858a84db 0x1cc42ac85870faa 0x1384347868d04da) (w 0x26242b984890a02 0xc7c36f86e5064e 0x24cc4b3907b0002 0x23b410a89590212)) (q (w 0x25ac01b89170ba6 0x7fc2f889430006 0x29ea000c3d511aa 0xdd4109907b19ca) (w 0x9b631e831f11da 0x1f640838f2f05f5 0xb243e987cb0f12 0x2a4a1eac4450882))) (q (q (w 0x26242b985010b0e 0xf5409ac1c9026a 0xc8c19f8f1b01ea 0x235413683bf064a) (w 0x25ac0ff893312ce 0x1b9448b89430006 0x25ac347868d0cea 0xdc2f889430006)) (q (w 0x1262136c0011206 0x2564345849984a6 0x1b9409a44e184da 0x110416483fc826b) (w 0x138c09a89c7088a 0xefc191833f1e36 0x138446a821511da 0x7fc4b3826d12b2)))) (q (q (q (w 0x17c44a1800312d6 0x4d60008037122e 0x130c34b8d53180d 0x18e424c847d04db) (w 0x23548358fe50e0e 0x16841d688ed1002 0x4d4760872f1a46 0x250c001896b0dbe)) (q (w 0x240c01b89170be2 0x191413641358002 0x41ac24c87070c72 0x1a5c5aa426d91aa) (w 0x9b438386390986 0x23547f2906b0932 0xeb41e2889f1002 0x379447680011206))) (q (q (w 0xc4b581ff026a 0x17c44a18037122e 0x9b61368fe489c3 0x84c6858ce51eb9) (w 0x227c136858b86ea 0x1ccc22285a10376 0x3794476832b09c2 0xc4b581ff026a)) (q (w 0x17c44a18037122e 0x2d92136c0011206 0xffc44f8f5319ca 0xeb4222843f0376) (w 0x13861ba82131002 0x5ae0e4816b129d 0x356a2f4c21b1fc9 0x12647f2463f8b8a))))) (q (q (q (q (w 0x190e345849991aa 0x4136890309c2 0x7fc09a8de511da 0xdc48b800312d6) (w 0x352136c5f11286 0x74c57e8c091982 0x386c68544e181fe 0x5ac2a283750116)) (q (w 0x7244a781b70656 0x162a0b5c1c510c2 0x1d4270458b8656 0x185c30c88330e8e) (w 0x151c5cc894f1812 0x2dec2eb816b0c7e 0xbb4000890315fa 0x7fc09a8de511da))) (q (q (w 0x17c44a1800312d6 0x235417b886103a6 0x1d601b891704da 0x1d20b5c21f1fc9) (w 0x240c0b58ce50bd2 0x4d46f288ed0002 0x250c001896b03fe 0x162c01b89170be2)) (q (w 0x7fc09a8de511da 0xdc48b800312d6 0x448185f11286 0xff43218c6680eb) (w 0xb244b388d505e6 0x25ac1e281bb0882 0x1eec25f416b8006 0x3d4c67288331002)))) (q (q (q (w 0x5ac1ba820d0426 0x6ec1e2844107fe 0x23b41368075113e 0x448181351bca) (w 0x25ac0ff8037122e 0x62f889430006 0x84c40084871065 0x250c00188ed041a)) (q (w 0xde00088810be2 0x1b7c1fe89c70e5d 0x259c01b8de50646 0x1114164843703fe) (w 0x11041ff8903141a 0x17c44a1800312d6 0x25ac1e280011102 0xde2f889430006))) (q (q (w 0xe0c1098f9b1b39 0x22040ff85d311da 0x250c001896b0002 0x20ca01bc0370be2) (w 0x328448d807580f2 0x201209acfe51b5e 0x36cc30d85dd09be 0x1cc417b870f0e66)) (q (w 0x4d44a785ad088a 0xf1446a893312ce 0x23b209ac00312d6 0xdc09a416b8ba6) (w 0x17c44a180011102 0x3f946d78074806f 0x4d6017808d00eb 0x744136cf9b028d)))))) (q (q (q (q (q (w 0xe0c0b54487826a 0xbc4742833e82d7 0x1114191832505ea 0x84c47683bf1bca) (w 0x7fc4b384870042 0xc000888112d6 0xdc44f85f11286 0x23b41df8b72890f)) (q (w 0x250c001896b0426 0xdf40a244bf8be2 0x53a270c9031496 0x25ac2e988ed0706) (w 0x12fc270c4e10006 0x7fc243886103ca 0xdc44f81351286 0x121e2f880011102))) (q (q (w 0xa7c1768f2d10c1 0xeb415b844514f2 0xe7e0c08187073e 0x27d40688ce710c1) (w 0x24cc4b382c5016a 0x25641df8a74897f 0x87610c821d11da 0xeb41ed8f1b11d9)) (q (w 0x87414f815b02fe 0x17642ee8523097e 0x35ac621861b180e 0x16842e785bd0c2e) (w 0xc4b581ff073e 0x1714583421d8066 0x744136821d129e 0x227c09a848711aa)))) (q (q (q (w 0x250c0008881006e 0x1f7443040378be2 0x16f44a78c070396 0xcc58385c50b9e) (w 0x9b209ac003005e 0x1d44a18135036e 0x250c0008881026a 0x2a203ac0370be2)) (q (w 0x35406882af0066 0x16d4603853f0162 0x2c1c13641358b82 0x21844a78089026a) (w 0x1d444f81bf0386 0xdc0db80011102 0x7c40b58b4a80eb 0x6fc0e18861129e))) (q (q (w 0xc4b581ff113e 0x6dc0ff84e0826b 0x604586818682d7 0x5ac0198213041e) (w 0x4d40db84370006 0x218401987dc82d7 0x253c60381cb09c2 0x5ac2e285cf0b7a)) (q (w 0x4d40db800303fe 0x72c5a5894e8067 0xcc138808710c2 0x17c44a1803700ea) (w 0x2d2a019c0011102 0x22040198917070a 0x35ec7cd40378002 0x1d60f383851d26))))) (q (q (q (q (w 0x227a09acfa306a9 0x9bc4768a8f00ea 0x253c4a1800312d6 0x22042f88037122e) (w 0x126201bc0330002 0x1d619b82210576 0x1d447683810291 0xcc0008881122e)) (q (w 0x8b460d416b806e 0x21444cf832917d6 0x27bc19083390f5e 0xdec4768903151e) (w 0x8401781450702 0x22040ff896702d6 0x235401989170002 0x253c001896b006e))) (q (q (w 0x1d20b5c5f11286 0x1ebc09a41f1806e 0x87607f832114fa 0x874481837b029d) (w 0x7fc4b381f1005e 0xcc48b80011102 0xc4b5803711aa 0x3f920f8c5f11286)) (q (w 0x250c001896b02ca 0x23b47cd88810702 0x245c000888103e2 0x5ac2f880370066) (w 0x245c000888103b6 0x36bc11241658066 0x353415b802f1066 0x23b41c0843d1562)))) (q (q (q (w 0x245c0b281f3006e 0x600088810066 0x171444f83cb16e5 0xc4b58075160e) (w 0xdc0b280011286 0x6fc22240018be2 0xdfc64c4033878a 0x1d624b8e96806f)) (q (w 0x3ab20b2c5bd0ac1 0x2b4531860b05b2 0x7c61e2901a82d7 0x3ea210ec76d1891) (w 0x1e4438422d8d3e 0x131c26885d484db 0x325c248801684e3 0x121e2da8efc873f))) (q (q (w 0xa7a24cc5c11df9 0xe7c2bf44bf85ce 0x154c6e48a5d0bfe 0x150468344e1825e) (w 0x1504802453f8136 0x14c429e8efc8b17 0x17c633988bc8bd3 0x1b6436b82bf097d)) (q (w 0x128c27244bf8736 0x1aec1168a9c89cb 0x33ac58b86d71dfa 0x116a116c7210e3e) (w 0x1adc552460b90ca 0x3bf231fcb2f07ce 0xc1c59746438a82 0x191654f81d51686))))))))) (q (q (q (q (q (q (q (q (w 0x15ba327c5df12e5 0x34fa347ccff174e 0x56c0bf46db8a72 0x2ca423c8efc8dc7) (w 0x1d62a9849d00ea 0xc44de89d1090d 0x1d62a9807520fe 0x355a243c5990df9)) (q (w 0x71c0a0449d8d2e 0x212c0e3813e8b33 0x184046808b10d2 0x154c4e580ff1996) (w 0x143c2ff8efc8e57 0x3fb4617872b0a72 0x2382395ca2120fe 0x398203ac72b00ea))) (q (q (w 0x355c475868b13e2 0x1cae328863d1dae 0x17a23a3c7091a85 0x22a447647bb8b6a) (w 0x70430d47dd8876 0x168429185471096 0x16f444387bb11c2 0x235a3ddc4e7202a)) (q (w 0x1d4a400c1090862 0xa40a04813880e 0x355a014c069017e 0x1d444d40bf8d32) (w 0x211e0978c789037 0x3522430c5451a79 0x28427b486f8106 0x24a63808c3490fb)))) (q (q (q (w 0x7aa4bac5471b75 0x180c49441eb863a 0x6243aa49298d72 0x26563b38d048313) (w 0x237a4cfc3851675 0x76c4cf4a0d80ea 0x1eec315415182a2 0x128c6cf499f8c5e)) (q (w 0xccc094836c8947 0x1dd473e4a2d8e12 0x1ec24a8c369497 0xa0c7578e4094c7) (w 0x285c4434a6f8e1a 0x2a3e09684a2942f 0x103a549c16117c9 0xb5475789f50786))) (q (q (w 0x1fb4386875519fe 0x1de44bd4aa38ff6 0x2ade2de8ac0955f 0x2f92560c5bd1f55) (w 0x341c5974b0782c6 0x77c04d818d161b 0x23ac3ba858a9653 0x221a2c5c31d0b5a)) (q (w 0x162e2d0858b1652 0x2022172c2e50c8d 0xb9c5394b3b854a 0x1d9c38c875f1c02) (w 0x27de4fb8e428e33 0x31e224cc5b50931 0x2a52539c47f0eee 0x1e0254ac0790936))))) (q (q (q (q (w 0x4744d5478181ea 0xe6c15888ac9687 0x3d401389ee915b 0x3cc4484b4b95d2) (w 0x2d9646f8b5590e6 0x25e242809709ed 0x3a825b9c003125d 0x294a5bdc7070936)) (q (w 0xd843c6455d8aba 0xdc21b0c32b068a 0x1c1c124828105ce 0x145c5d1801c8503) (w 0x1bf4391892d0cca 0x1c1c31c832b0aae 0x1bf41d483a106c2 0xcac31c87070aae))) (q (q (w 0x192415f834886c3 0x92414f83a98436 0x1e361b0832b0c72 0x1a86350871b0039) (w 0x1bf435085950ac1 0xa7c81d828101c6 0x24b433285170752 0x18e438383610f1a)) (q (w 0x2b8c23742818656 0x92c238821f0c96 0xa0431c86650cc6 0x1b2425643618e0e) (w 0x120423e84710c8e 0xa0431c836116f6 0x3c638380f08503 0x19a21b0c11f16f1)))) (q (q (q (w 0x31b427b43a980b6 0x1a862aa85628b2b 0xdc41b3832b071d 0x11f417284668d93) (w 0x141c2c389b085cb 0x10fc3aa87530596 0x348c27187271832 0xb2e1df8a5f0e1a)) (q (w 0x3c142ab816301d1 0x119e23f847908de 0x1e362da85c11e09 0x3914398871107f9) (w 0xbc417a878d1192 0x21240df80330882 0xd342b380e70b42 0xc46983c5119e))) (q (q (w 0x51c57e8f26925b 0x119a529cf25110a 0x24b423f846f0666 0x2ae446a446794a6) (w 0x126c2238dd51192 0x3f1c2338c79118e 0x24b64338c79118e 0x9ec5ccc331143d)) (q (w 0xdf40468a7b06ce 0xbdc019459b8b36 0xee40ca836685ef 0x214a1dcc24b152a) (w 0x62c1b54a7b9622 0x62e2ab833301d2 0x6dc0ec83bf14f5 0x13245b181491dfa)))))) (q (q (q (q (q (w 0x18dc38384cf09aa 0x62e0c5814889ab 0x1c1c0c583b909a9 0x19d45e88da28317) (w 0xee6125849b15e6 0xee403c81b7028d 0xf141df8a168773 0xee603c83b909ab)) (q (w 0x88205fc47d017d 0x5ec23e80bf1632 0x14ac4f488b6952b 0xbdc39c885895e7) (w 0x17142e08895116e 0x214a579c65f15e6 0x2bf40a380e70106 0x2bf404188709623))) (q (q (w 0x2c661df8bc109aa 0x11c4420846f1d2d 0x2c440a381cb0106 0x214a5d3c1b715fa) (w 0x22525d5c01f037e 0x2f460df8bb98cea 0x36bc5e8867510b1 0x51c04180891756)) (q (w 0x12ca5d3c1b7174e 0x12aa5d5c47108de 0x2f4623f84b70d42 0x51c0b181dd0d25) (w 0x2eac2ab833301d2 0x2f4e08d872717a2 0x2d8c58c8ba70889 0xb0c176811b0e0e)))) (q (q (q (w 0x11e42b384f309e2 0x94c6d7822700f2 0x2bf41fc81470106 0xa7c393870716c6) (w 0x3e9c2ab80e902c2 0x58621b811b0666 0xd74349867515e5 0x58400e8fc70a5a)) (q (w 0x58c0c58bd30286 0x36bc19980e915fa 0x46c39380190aae 0x29ec0418bd08287) (w 0xee458c8ba70286 0x50e08d870716c6 0x2240ec8b1117a5 0x2d8c1dc81430172))) (q (q (w 0x14ea0a1c7070236 0x20c4918d9b03a2 0x11f432382bb0442 0x27720b0c63902f6) (w 0x90c2cd418b8b42 0xb0e52f88d4844f 0x1584349876d0b42 0x14b40b486f71536)) (q (w 0x131c26884c30d6a 0x92c1df846714a6 0x24b40b088bd118e 0x31e45b18143044e) (w 0x4cc08d87270e0e 0xb2426f89f48287 0x1114220873302c3 0x3daa1aecd6b1886))))) (q (q (q (q (w 0x1cb439883b98726 0x396c2b882cd0dba 0x2b821fcc1091bfe 0x3d2a233c041007e) (w 0x3192263c48f0f92 0x1c847f3453b81e6 0x124536459b8de2 0x2fe47b88359004a)) (q (w 0xb6c54e47c98212 0xd5a491c21d0eb6 0x346a496c3551e96 0xa9c3974a5386f2) (w 0x33fa536c3c3087e 0x6c253dc97305aa 0x1dac5ac4ae182b6 0x2bf63b78e9095e7))) (q (q (w 0x2a4a523c123148d 0x106c39d4a93866a 0x1cee1bd8ea88837 0x14da39cc1e10e71) (w 0x155455b45378b82 0x2c463ba8fde956f 0x16923d9c7750f65 0x22b425f45a58e06)) (q (w 0xee633d83b8897f 0x26d2263c049098d 0xa4c7b349b58cfa 0x1cde3ba87369633) (w 0x2b2a366c7790d99 0x10143fa4acb8eea 0xa2e14587e48feb 0x3582288c5130a21)))) (q (q (q (w 0x30743be428b8516 0x1df662d8aa28a27 0x255a1aecc1d06b9 0x38ca3f2c95f0cde) (w 0xd6c20a8f4513ce 0x150c10e44158486 0x2d661d68e789547 0x165634b85951f19)) (q (w 0x12721afc67b06bd 0x1c7c710449d88f6 0x19cc4af4b638eda 0x2ece2148bb2974f) (w 0xa3255dc4291575 0x2c5c6fd428d8bc6 0xc6c3524bd19102 0x2f4e1e18bc48d4b))) (q (q (w 0x35925d9c7031765 0x234a5f1c699061e 0x2a6a5f2c9570cea 0xb643324a419482) (w 0x2fa637f86f1153a 0x14825f9c1c50885 0x54c2c74c078a62 0x13142f1818882a7)) (q (w 0x29f22c7cea7106e 0x302e1e48e790556 0x161e38785870e61 0x1a7e051869f09ed) (w 0x30561b98f4506d1 0xd524cdc3cb1335 0x18a21cac3950726 0x2f543694c278a62))))))) (q (q (q (q (q (q (w 0x30ce2a48cf297ab 0x33fa468c50111a1 0xa7a27fc4ff09fa 0x4c44784c359dfe) (w 0x30e61df844491e3 0x30d637c83311869 0x6c261fc3df1b61 0x31460ac817f115a)) (q (w 0x2692629c00311a5 0x1b442f49a58bde 0x315e2e28d8e98ab 0x167e0ae85b90b3d) (w 0x16e62aa85b50a15 0x8545cd89e704e9 0x71c42f4c5986fe 0x318e32d89c098bb))) (q (q (w 0xa3c14184011011 0xc641c2846098cb 0x31b610b827c98d3 0x31562a38c550281) (w 0x1d7a63ec0831d31 0x9f263fc71f0c02 0x84c5de832d1e62 0x36741c18edb0102)) (q (w 0xf42334c818706 0x31263b78c4888cf 0x12c403f8daf104d 0x19cc4af8be508fa) (w 0x2f9423e84b711a6 0x15546d444b18a8e 0x12dc2968eef190b 0x127423e8daf18fa)))) (q (q (q (w 0x22740798c54896f 0x87c28588eb0b7a 0x14b4777855502f6 0x3324480421f893a) (w 0x71c10f82210502 0x2fc0bd8543129a 0x12dc43f84b110be 0x2f94469867312be)) (q (w 0x1c8c2aa8d76843f 0x130c14f8eef0662 0x2fc31c87071956 0x332442f4723893a) (w 0x240425b887f0962 0x234c339895f0e46 0x17ac77744b197ca 0x87c258894d0b72))) (q (q (w 0x257c5f2847d093a 0x2e2a10fc8d30ce6 0x125c31c8c790e46 0x257c10f89410e0a) (w 0x87e4698be50ce6 0x87a258c555173d 0x18240b544b79902 0x17ae1958a488b73)) (q (w 0x16ce09d85b30281 0x3f4457856d20fd 0xf14291813b004a 0x185c27e85d906ba) (w 0x19440e4861b11b6 0x30d483f456d8f56 0x135c438824118ee 0x4244b288d70042))))) (q (q (q (q (w 0x1f54162856d01fe 0x310c6b588bd11ce 0x13f42ec835d1782 0x72430d88db0c2e) (w 0x74c352456d8ca2 0x136c6738efd1096 0x5d437887dc8e47 0x3b8c47283ff11ae)) (q (w 0xa2c3fd856d179a 0x2f040fa8723098a 0x13f42ec852306ba 0x310c30b861b0bae) (w 0x72446d88e71ad6 0x15b603a88df117a 0x90c5e48ad11ba9 0x90463b47238e06))) (q (q (w 0x9443880ff186a 0x19bc3c588e30042 0x135c39188e5091a 0xb141ff840511ae) (w 0x239c14589f5179a 0x1eae27681c911b6 0x1a2c64d8d1720f9 0xe441d98f3118ce)) (q (w 0x183c4028bd30f56 0x168c2d68887117a 0xe4647385a911b6 0x212c198807313ed) (w 0x9040148c77209e 0x2594169802110e2 0x10c43d088db020e 0x18dc826407381fe)))) (q (q (q (w 0x21a41be87ab811a 0x18442eb80ff00e6 0x239c2d185dd098a 0x235c26b85a911b6) (w 0x206c47585ad110e 0x1eaa039c07511be 0x1eae46b837d0236 0x1f54633866f1935)) (q (w 0x24c061843905e2 0x1c169806f17a6 0x4fc09d802501fa 0x1e943c9861100e6) (w 0x13143cf87a11c6a 0x16a446d85a30bba 0x23643d5886911ce 0x221c45e85d71df6))) (q (q (w 0x23ac03a88df0b5a 0x146447140739036 0x19bc045854703a6 0xecc4fa82f11096) (w 0x110c22082ed0786 0x168c46d88e700e6 0x23642ee86110b52 0x175c03a88df1df6)) (q (w 0x23ac2d68887117a 0x1352039c6511036 0x21a40468d8f1f0e 0x206c47587c90882) (w 0x1a9404d8efc8187 0x22c2a381d301ae 0x111417682f51096 0x239c0618ee30786)))))) (q (q (q (q (q (w 0x30e443881b11d6 0x239421d86f102e9 0x30c46b80730862 0x1fec0fa8efb11b2) (w 0x239c2eb86110bba 0x168c2d088bd11b6 0x23ac2d688870b52 0x1ce03a88df1036)) (q (w 0x236c47383910989 0x206c47585a90b46 0x30e291807511be 0x41fc34b80ff05c9) (w 0x13e42458efd0aea 0x1c8c30c88e50186 0x7d43d5843110d2 0x16b444388d7117a))) (q (q (w 0x1d446f881b11d6 0x363c7c38a168187 0x206c47585a10b5a 0x296a06bc8bd011a) (w 0x7d47c3847f0956 0x3f60468887142e 0x35ac30d84fd02c1 0x111439985870882)) (q (w 0x3f41e281c31b66 0x23ac46d88e71886 0x35e06b88bd1036 0x23ac46b81430da9) (w 0xdec62040fd9036 0x150c51d41618236 0x236407e80d685a7 0xb4c47088d702c2)))) (q (q (q (w 0x29e45858bc081fb 0x58640d88eb0f22 0x53417b81d91095 0x206c4758161142e) (w 0x2f0427e835c829b 0x74430b861b1ad2 0x363c0a785a1036e 0xe1c0a68f870106)) (q (w 0x236c21b80d704a6 0xb4c470881b11d6 0x3f41a6807511be 0x21c46d78fec829b) (w 0x586046808300f2 0xb0616084f50d4d 0x267a17bc5df14f5 0xe463b6897b1dbe))) (q (q (w 0x17dc77e816115bd 0x10e647086210bda 0x1d842f48a991245 0x10ee3b686b316c6) (w 0x10ec83f81611235 0x13563b689b282c3 0x13d62e28d8f0ec5 0xd5228cc3b30881)) (q (w 0x12142b345e995ca 0x1a965c08e568c43 0x2a6a18ac31507e9 0xbc53443f58a2e) (w 0x35e228bc6f7074a 0x271c73c4723880e 0x104c2d1877d0ec7 0x31bc4b9861709ba))))) (q (q (q (q (w 0x1c340e48c7105ee 0x1c340c444138bbe 0x31bc3fd88350bbe 0x1c3432888db11ce) (w 0x128447585a90b46 0x1e462ef86170266 0x1c3473083b90e61 0x8e412f88bc8773)) (q (w 0xec26c87c70272 0xa9415487eb0aea 0xf3c20788d110e2 0xeb41c9877d1592) (w 0x23641a688db11ce 0x221c26b8973036e 0xa9c11c825e8727 0x1fac3e587c70556))) (q (q (w 0x3fb211cc40f0fce 0x22f412f81ff1aaa 0x203433a869084bf 0x8ac55c43cf8fb2) (w 0xa0c1e782fd04be 0x15d408381390472 0xe4c73c868b11a2 0xee42d085a30b52)) (q (w 0x71c42582f712e6 0x1e4432885df037a 0x239c46d834d0826 0x22f409984a111d6) (w 0x168c2d489b11152 0x38fc17b89730772 0x177c2098791037a 0x19441a688db11ce)))) (q (q (q (w 0x23b409984a111d6 0x8e63bc84688273 0xdc212fc50b1fd9 0x3fc12f8243130a) (w 0xffc35485750a96 0x25cc67f88d11226 0x4cc25088eb0e0e 0x97e27c84990bca)) (q (w 0x3bf473c8ab71781 0x39743fd84db0d1a 0x238c2eb86af11b2 0x33fc5f887530542) (w 0x1aa435a829f186a 0x1be4198898513fa 0x1c1c46d88e70dea 0x23ac121825f0e1a))) (q (q (w 0x157a17ec1330942 0x15cc23f83938a96 0x3c407f812510e2 0x1aa43a983ff06e2) (w 0x1c1c49886650912 0x2f046eb40f18486 0x3c21dcc8d9110e 0x23ac38682fd1b96)) (q (w 0x2382078c1330942 0x25a455642fd8472 0x13d431488e30bae 0xf3e2a1870d03ae) (w 0x100c20484831559 0x6ec0c28e790e62 0xf3c4438bc10772 0x3c445e82fd11b2)))))))) (q (q (q (q (q (q (w 0x1c3432888db11ce 0x97c09984a111d6 0x28ac7f640f191c2 0x1c1c26184930c72) (w 0x238407884990d6a 0x3c650688ed0272 0x3fb454a87bb1bb5 0x4e6078886904a6)) (q (w 0x3c40c2c11b10d1 0x21a409c88bd044e 0x49463b40f181e2 0x4e612180f10666) (w 0x90c078849b1ba9 0x97e23f8038844f 0x21c410780851e65 0x90c14a8139044e))) (q (q (w 0x12242ba88de8273 0x390c51585d70aee 0x426475a80ff0b36 0x3c409c84290486) (w 0x1d9209cc0f10d66 0x89e379854b1a66 0x35f209cc1391fd5 0x2a7454642fd8b5a)) (q (w 0x89c05f83cf853e 0x3ac481d86b30912 0x238c31c80f10e0e 0x10c403a88df0272) (w 0x2f8c5d940f181e2 0x26ba09cc76d0bf6 0x22f428582e50b42 0x3c4472867320fe)))) (q (q (q (w 0x89e03a889b11d6 0x89a172c5a11155 0x23ac386875307fe 0x18a2113c0751136) (w 0x21a2172ce6b05ca 0xb940ee81d70772 0x23ac21b89730bae 0x238a172c0751136)) (q (w 0x16bc2858cbb12d2 0x2f0452f85a10b4e 0x1c3446d88e7110e 0xee603a889b11d6) (w 0x75c73589d1130d 0x150c172874f0772 0x239411386ad0d56 0x366c136422781e2))) (q (q (w 0x135c44381d1142e 0xd34209886904db 0x36cc44388e711b6 0x226c47588df0bbe) (w 0x89c47043b980ea 0x2d3c52f42278772 0x23ac23f8c571782 0x49443880751136)) (q (w 0x612234c2270256 0x89c23488e10826 0x1d446f889b11d6 0x6161a688db11ce) (w 0x35a113c26d110d 0x3c447288690ce6 0x1ca06bc18511da 0x19cc2b680738c1e))))) (q (q (q (q (w 0x61447680f111ca 0x206c47588e101ae 0x185c33980c284db 0x23940e4834d04da) (w 0x23b407888e101ae 0xd7430d40c3830a 0x22f206bc5ad078a 0x2394339907f0272)) (q (w 0x150c1a7413981e2 0x23b2136c48920fe 0x30e06181850272 0x2f0a09cc66f11c5) (w 0xd3445e8a1b03fa 0x239433980c30aae 0x15ca0c2c11b01e2 0x154c46f80ff04da))) (q (q (w 0x7f607880c30a96 0x4c042838f166d 0x13c1c78a3484db 0x3c4136887100f6) (w 0x6140618557086e 0x2cc425a426d83fa 0x1bec3768437071e 0x21c46fe826d030a)) (q (w 0xd3e06185550aae 0x15cc2448c370271 0xffc17288ed1002 0x37f41a7824106e2) (w 0x152c37d86ed10e2 0x237c43485550aae 0x30c2a980f111ca 0x4e613681fd030a)))) (q (q (q (w 0x616009847f1f25 0x154c078826d0272 0x29c483f41398186 0x3c412081fd90e2) (w 0x9b606185570dee 0x1bdc078812b03f9 0x23b20fec0c30aae 0x1bec0fe83b918ee)) (q (w 0x9b409c88e10186 0x30e07888e50be2 0x16a430a84df0e59 0x107c71387468273) (w 0x1dbc1168ecc83fb 0x1d446f85df11da 0x186c29186170bae 0x206c47585ad036e))) (q (q (w 0x30c46c81d5110e 0x89e08d8226845b 0x9b618e854716f9 0x8443884d90be1) (w 0x30c46c80f111ca 0x23ac2d6888709ae 0x2ca4425434f9036 0x22f477e89cd0a72)) (q (w 0x1c0c3f08a4303ea 0x13e436e88ff11da 0x365400884c50ade 0x1234276834f0f16) (w 0x3c447288db11ce 0x168411680c311b2 0x21a444385a30b52 0x206c47585ad044e)))))) (q (q (q (q (w 0x23b438187e0844f 0x221c11385d70bbe 0x23ac06188d90b5a 0x2aa460642279036) (w 0x32f476683130e16 0x177c47687030ede 0x8b406188d90bae 0xd3e113881b11d6)) (q (w 0x3b1444381bd10d1 0x1c0c3b78a430fc2 0x1df21aec0c311b2 0x1c3409c8731051a) (w 0x23941a688db09fe 0x185440d88eb01e2 0x212c2e78b28851b 0x21a40de81c7110e))) (q (q (w 0xd7463f8efd01fa 0x23b4381876f15fa 0x185c30a8523051a 0x10741a68227069e) (w 0x283411680c311b2 0x106c61a836a81fb 0x8b60428c6c844f 0x22f406186af11b1)) (q (w 0x238407888e50ce6 0x10143c340c381fa 0x1c7c300817481e3 0x1c5c1268efd05c2) (w 0x19d406188ed193e 0x884009849d0c72 0x19cc47280bf02f6 0x1a3a05fcfed117a)))) (q (q (q (w 0x1cac2ef86ed0a96 0x11f431c88df017e 0x19cc7f6807511ca 0x238445e881b11d6) (w 0x235c5908868817f 0xb7c7c340fd8186 0xe1404681db1356 0x1eb446c80bf01fa)) (q (w 0x1d446f80c311ae 0x11fc6b340fd91c2 0x28dc13e8f9304a2 0x30c18c838502a2) (w 0x4246024151811a 0x3f4472815110d2 0x36f446c85df017e 0x206c475807511be))) (q (q (w 0x3f606188d711c2 0x26c20a8c5350c85 0x1dbc634428d8b46 0xd3e3b78a0285bf) (w 0xd7605f80fd11da 0x53607e814d11d9 0x23921aec35d11b2 0x8ac244848b1baa)) (w 0x21a40848e5b0aea 0x30c46b85dd06ba 0xd7647080fd11da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17047003262),(1,2072663),(2,1491011),(4,4685909894469454929945),(5,9445602264933595422873),(6,16979828869),(7,441397847553171511),(8,19949194611137382822494212),(11,119860593524869),(13,119860593524871),(14,119860593524883),(15,702641815212294172),(17,2213753419977885687813),(18,17593863946245),(20,2951623180726640427013),(22,30226355516597670351446041),(24,15369732311),(25,562985690770677777),(27,869294245227577508),(35,2213847997219260760069),(37,548888),(42,1035923583082487951),(43,1144039658134233129),(46,74357719596934550942761128),(50,5756068777312087449624),(53,238713322386694149),(57,77075662265200542224908328),(58,14429880372),(71,9445746397715199426717),(72,562980193548083225),(75,8707854109071897665669),(91,113260906021007),(93,1108003719927685270),(94,1108007568822427798),(95,123157383282740),(97,12282396724),(98,28412966620526596182818820),(99,1033125767164584837124),(107,309514329593235973809167925277),(109,8522967772538641825847),(111,6936696433976968110220),(112,17613609744132805676119706132193386502),(114,7181353014),(115,10268885137),(120,117571946960034927953240108),(125,292764215905853465),(126,123157382946868),(133,14647106643980540108804),(135,9224227824150620070045),(136,17114521753),(154,311992928795593608199726792726),(155,62870636630565721706995752),(156,563017030140936269),(161,1040432129505206337),(166,1008905282845679668),(168,981899629812654132),(169,698236568946338024480699547666),(175,9224371956933029240979),(176,9408852909565901217844),(178,14698561693),(181,42207532655818064186526375102639046791),(183,1013402285940146216),(184,16980385997),(185,391835709247488007),(186,1148555359436914878),(189,15504023716),(194,126458199605381),(196,13503588686185123004494),(197,10738671709),(198,1004423675800428684),(203,51683154124822),(218,2150098845719558013830939430526982),(244,725165861937872960),(245,9445602264933595324561),(246,1013431976714281105),(248,4686035980413466574877),(250,17114554525),(251,224307217989731),(252,140204712976574),(253,140202833838287),(254,9408839394919601070233),(261,10773348923201055662084),(270,1148544913673683120),(271,16912810108),(273,1605779),(275,609135717452879030319060426902),(278,1031425481550143621),(279,2535563663694092707814497113546774),(280,98530332310453589293457414),(283,10847144907794660253702),(284,15101296833),(298,19647332235249081842548777),(302,8043730788922128744582),(303,90169349832837),(308,8191286718314249896081),(310,106113610686599),(311,1008912431551160473),(312,1135030266232430748),(320,127008962437301),(323,13503588675189469765710),(325,2150158271677774314969489882955825),(326,20771439044079435365527062735395242030),(328,1806001728584532012),(331,9445804942310728138925),(333,139103590686913),(334,17614096554156082120614521895129235460),(335,12483674284),(348,62870636653088118829883534),(352,138554371768461),(353,9371702662907501707304),(357,38388006918186353922916405),(359,30239925592079),(361,17114603673),(366,68009752131199995640807559),(367,9408708776784901177497),(370,68009752009575310528331828),(372,9076626847212990808211),(379,572025878663061551),(382,563003285104205849),(388,5152286701149666038394332898271368),(390,8191210140627708829838),(392,106115355779217),(394,12483698833),(404,47832447107091),(416,140200686092433),(417,74355690162263947768733721),(423,140200685936793),(429,1040435979809628329),(430,1008905278416609332),(431,864790092891242603),(432,8523224525002509590663),(435,855785096552431766),(439,828761848849604741),(456,1148541612118507572),(457,14765555795),(458,33539064520726),(459,67074706038837),(463,119861197504711),(465,981889732597473426),(466,8449559153044570308740),(467,16980304029),(468,9076838540034977226887),(480,1365185175439622160390),(483,571992889958408224),(487,77077544414123640489361580),(488,307041168638452088749129302044),(489,307041168527758110209454997532),(490,1182057924753260983506807394971399410128404484),(494,13960249479),(495,139100905914525),(504,981899629007347752),(506,77380550641284494938177735),(508,20771337602317833480711281319243644953),(510,38085074311363111413989420),(522,8523265057949247512745),(523,15101100168),(524,140200686117036),(525,869295345141883030),(532,140200551833772),(533,126459139588160),(540,77077249059025938228707380),(541,9408879932815751675956),(542,869298094323531929),(547,127008693756039),(548,32038674262801896899411984),(551,8522967767039405907993),(554,21104030009139818081447655068085469228),(562,80273342496835),(563,47832446869511),(565,69825095983126),(566,1040432681274720431),(567,108311694327940),(568,109411205955716),(569,116008275722372),(570,124804368744580),(571,5839020087),(576,125909249466501),(579,9076816020391130185906),(582,463922444504342535),(583,1468229558850871302),(588,1013431426019131444),(590,15504023757),(592,1139537711398584407),(593,1040449725516660871),(594,1035945575865442438),(595,125906430894213),(597,14631444613),(600,1843419),(603,138550613057660),(605,1720525),(606,1576329145255452749),(607,140751448563901),(609,135255434215631),(610,15053020595190753755202),(611,3763487110844574400551),(612,112709740839044),(614,1139548709937668268),(615,113809252466820),(617,3210048751038498021398),(618,140202833854684),(619,12282208403),(622,53332622811168),(624,139104731455671),(626,127008022913159),(630,51682885181459),(631,120960373596301),(639,69827377635407),(642,38387453479846891496267846),(644,9445602264933595545769),(645,15369732306),(648,517521505343009488080813162653),(649,14610384306913283522592),(651,8449559153044570308745),(652,562985691710447648),(655,69825297080375),(661,123709823770784),(663,127007485730952),(667,140752589668557),(669,238706724847099912),(671,923334141617086609),(680,1751949738842415122),(684,15053034108739421585474),(685,101167217836179),(686,9076816019291618295955),(693,9408969986663807099036),(694,5172460145127829640679877461213209),(701,122060220711062),(704,123709488226454),(705,77078319199902630703136940),(707,68725852823612),(709,4523492386635234731924446193098804),(710,1801492083522560018),(711,1010197459362812227416389943362),(713,1135030265091489948),(714,69219120677191388044361896),(715,13355868297),(716,436862909092601864),(718,1794203),(719,9224385468831423414429),(722,140203236270263),(725,1144040762948034725),(729,123615875086324776118198292),(732,304930057332491587581295972818287269576839),(735,125357210992681),(740,1013431426018943123),(741,314467601055266492132563820548),(745,562985691240636452),(756,391851654649405462),(757,7932928714644005372054),(773,77378373754336014711054515),(782,77379701933420670235254944),(784,14765629573),(785,999917328669024391),(786,1148556458747240655),(790,9445746397714998100125),(795,101165338640517),(797,15436906723),(799,633901470964173111270768509085),(802,140750441873565),(807,572025878663061566),(814,122106193731489567527477280),(815,123709756670112),(816,262473513614020486333089488917),(819,130857387475110),(821,140203236368577),(822,571983915489803958286568579094),(828,609136019684333933426464112808),(831,30830818381368988665061396),(833,15101288644),(834,69521425837986203972141206),(835,631418941572030871145016434838),(836,53803323994527483543601180),(840,1639370194458083372),(841,1135030266031128732),(847,8117504253867792375965),(848,1794244),(849,571987392802971689),(850,609138741132487128346504085672),(851,1135037413527748780),(856,127008022667411),(862,8191286718314249928849),(866,65965089389670053909351535265074847765),(867,232759024547737345529512894468),(868,609124534778335596562311479446),(869,1112493574183149725),(870,1013416031379955872),(874,126455917215785),(877,140752857964720),(881,846779545021554828),(907,140203236540623),(908,1148557009710989532),(910,139102583783488),(913,4685909879624235933725),(914,1144052860663316666),(916,9445877009802451091630),(922,1139548157296091293),(923,1139536614571647144),(924,1013423728363749521),(925,1153027620096893081),(928,126458199867478),(929,609136323133165828765366542398),(932,139103321989303),(936,125358688239702),(940,15436906537),(941,1153061709118496990),(944,1153061708313116862),(945,4686035980413802225696),(948,1013429777355882700),(955,968382234062151812),(958,2576175533086661015109635825705014),(959,563003286043729945),(960,14499438108649850052614),(961,1787965337157812228),(962,42540285907390561996526975170991505576),(963,1751958533056086060),(964,1823994134176776196),(965,1842008532686258180),(966,1013431426019033128),(967,19948751844240868136501252),(969,3252489),(970,3318025),(971,123707407655065),(972,1148524020201070752),(973,3285261),(974,101165808427024),(976,3350799),(978,3252501),(979,572010485097168925),(980,3318037),(983,562979093835259945),(984,436884902143926289),(985,16980123805),(987,3318043),(988,3350817),(990,3219749),(991,3252517),(994,3252519),(995,3285287),(996,3210012722241076428825),(997,1769972931565568044),(998,14352044320389790793794),(999,1783483730447679532),(1000,14499618272979467206722),(1001,1819512527466643500),(1002,1842030525603495980),(1005,3285297),(1007,1153061709319823517),(1008,1148553159809441949),(1009,1010196854899879905402200621122),(1010,138553902006396),(1015,3350847),(1016,454893802491289620),(1017,3252551),(1018,292764215503224854),(1020,14794766178158820032578),(1021,14942340130748496445506),(1022,14610298737421724516418),(1023,1787978535861379090),(1025,1837518131762454546),(1026,32039854998555396720312336),(1028,2150098845719594947859730302967830),(1029,15301369897),(1031,3252585),(1032,3318109),(1033,572024230267854903),(1035,3318111),(1038,80273342496875),(1039,756685010740740136),(1040,1026900988382969956),(1041,864771401797632064),(1043,1134987379439861884),(1045,2990417),(1049,1143994578694602878),(1052,963850593599782998),(1053,819735405523927094),(1054,1035908187637710950),(1055,684627416702812184),(1056,1008886589873487968),(1059,15503909047),(1064,391843407506776071),(1065,657604719426961424),(1070,441403896880578610),(1072,140754602958993),(1074,106115154469041),(1079,116008745582729),(1086,71334740861516989099909253),(1089,918837137985609860),(1095,106115020210345),(1101,139102583685172),(1104,140754468380829),(1105,454892702778163205),(1106,8522967767039607234585),(1107,140202833838225),(1110,12819341489),(1111,47833453633555),(1112,269902968640626434001976442908),(1113,33539064520742),(1114,391843405828882440),(1115,1026940575633997924),(1116,9408965501757622247605),(1117,572017630178107414),(1122,1134992872366907445),(1128,69827377619015),(1134,2150098844208105591415719610859524),(1140,68723436593188),(1144,7932955736241568268423),(1145,2150098844208105591415721020260358),(1151,572024229798355023),(1155,15369633928),(1161,572025877991931983),(1165,15369773192),(1167,8412544059460740776073),(1171,887309742174822532),(1172,140204712845519),(1173,32947139744644019507281964),(1174,88859811125191751070040070),(1178,77077323039681759478710324),(1183,140204712960188),(1189,140203236532407),(1194,3763563672035219521540),(1198,140204712976567),(1202,15089828501747556081668),(1204,563017030409134125),(1206,463924093772251215),(1207,9076653869361651949718),(1208,846777897163497605),(1209,69827377741886),(1210,140753461649553),(1211,7084369478403434422422),(1212,292763115857379348),(1213,140752589529248),(1214,869298094323679385),(1215,140202162667727),(1216,1139536614437535948),(1217,1148524020133961878),(1218,130857387319462),(1220,51682885394454),(1221,2056412),(1222,34088551882774),(1223,69826370822199),(1224,127008023093384),(1225,1153061707440578750),(1226,17114833101),(1227,84122774044758),(1228,1720453),(1229,562979093835128857),(1230,1153061706366836926),(1232,1153045214095081665),(1233,1134995625105686592),(1234,140752589643936),(1235,833265441161150488),(1236,12953575596),(1238,55616233081574214498517032),(1240,274854729019115366590001463342),(1241,140752589668572),(1242,4095636594410358423596),(1243,120957017727126),(1244,1153061707843354796),(1245,67294743390343628106073905321132367893),(1246,15369691343),(1247,1148519072331612310),(1248,572017632124526614),(1249,15101255863),(1250,833201119059836952),(1251,59927746158624),(1252,391835709717291015),(1253,127008023134358),(1254,436871705521192977),(1255,118210855846020),(1257,170158797699022539169002621727426616852512),(1258,15089914069593136472110),(1259,51682885427219),(1260,572024229194113079),(1261,8412544059460740653206),(1262,14765260953),(1263,125359358795872),(1264,6789090952340602093596),(1265,7010469897823791005838),(1266,135802304004277),(1267,106115355779241),(1268,1802445),(1269,9445602263833614033056),(1270,140752589652128),(1271,30240126828564),(1272,14094467165),(1273,114362363879569),(1274,262470492037476332793191841836),(1275,9408965499556988379308),(1276,1148544913673797801),(1277,103366442524819),(1278,1108012517094187174),(1279,869295895434543257),(1280,138849662721518068680408353185193921757188),(1282,1153045214564450461),(1283,1802455),(1284,9408695262688423854230),(1285,67625804152854),(1286,12080300084),(1287,1139531663682019473),(1288,15101075613),(1289,990899679960023172),(1290,7896039713597162946600),(1292,16980263069),(1293,833250047327371304),(1294,13758939272),(1295,105015844151461),(1296,1876183),(1297,13758922909),(1298,1679517),(1299,8523265057949247438998),(1300,9408974489714014150812),(1302,968375087236694163),(1303,1148524020133961863),(1304,7895931627206777421888),(1305,69825498669118),(1308,9408663735840623763606),(1310,1040432680804884615),(1311,1071980420332527792),(1312,9445868003702574022853),(1313,1148524020133863584),(1314,69820151979125755559075862),(1315,824242854582845526),(1317,139102986444974),(1318,869295894495019144),(1319,563017030140600349),(1320,563017030140657693),(1321,9076667379610442653865),(1322,572025878461554743),(1323,13154000905),(1324,121504424476732),(1326,135254830145686),(1327,69827377725500),(1328,571992890495352870),(1329,1031438677770051719),(1330,13758922888),(1331,8275485590898055752009130818682912),(1332,15369781412),(1333,1679496),(1334,563017027993190445),(1335,110016935620930912435929147),(1337,127008023027895),(1338,4612140932571314167849),(1339,139100905971886),(1340,436884902009708561),(1341,69827377741871),(1342,32989040255012),(1343,572010484829143110),(1344,139102919516317),(1345,571992890495336480),(1346,34088551882790),(1347,571992890495352854),(1348,628940642424331266672850813070),(1349,1107986675685302422),(1351,127008023134343),(1352,571992890495377446),(1353,14429937811),(1355,125356540223542),(1356,140753461969069),(1357,9445868003702574022860),(1358,140204578291884),(1359,1153027619828400285),(1360,572010484829118496),(1361,140203236532400),(1362,9445868003702573760684),(1363,9408839379524223475862),(1364,103912238432348),(1365,184665178586136593),(1366,38387896237737305700835372),(1367,123708817023136),(1368,1013416031379726472),(1369,846777897297813668),(1370,1031425481885687955),(1371,137453853434013),(1372,8523220012053610373207),(1373,77078097640791172657283238),(1374,106115557138606),(1375,103915996954781),(1376,120407261945996),(1377,140752589545665),(1378,101167217918125),(1379,454896551404675113),(1380,8117414157133615865989),(1381,9335115464621499588777),(1382,864776896871931929),(1383,69825297104947),(1385,1148553160883396798),(1386,8412530502476195242009),(1387,247720521641435143),(1388,140204712976565),(1389,30240126844950),(1390,1720413),(1392,8191210155471317213326),(1393,125909249327237),(1395,68726724976693),(1396,238708374114467845),(1397,990895282853224595),(1398,62870636653085369849487502),(1399,68725651243059),(1400,563000534983155732),(1401,1148557007093506231),(1402,15369732229),(1403,9371909852130196578344),(1404,1126035161940942995),(1405,97867072192659),(1406,17114456257),(1407,1148553160883421371),(1408,8523260544995784310824),(1409,7674552683927042113669),(1410,828750302635163671),(1411,120410953105555),(1412,990912327162527901),(1414,62871263914441470012170380),(1415,14462814842529937571886),(1416,139103590424764),(1417,67626274054214),(1418,76169411045734638519992476),(1419,140754602811568),(1420,68915892985504014513070249),(1421,1761476),(1422,562985690770677785),(1423,140753461944496),(1425,1148531716178313370),(1426,936844940499099784),(1427,8117414164280642871441),(1429,118210789040275),(1430,135254360244374),(1431,106115557081245),(1433,9408668240540568223894),(1434,106115221364872),(1436,995397782700515474),(1437,17613609744134922034277388468646780950),(1438,9445602264933327036576),(1439,125906162352260),(1440,135254628819094),(1441,968380035106021512),(1442,119859921879173),(1443,4990042272347147856988088550359193),(1444,101165808427141),(1445,247727118711201797),(1446,981897982155816976),(1448,1153061708178972848),(1449,8781474434586324025489),(1450,7895909108658213396501),(1451,1153045214430617760),(1452,103912372674668),(1453,1144032512986611838),(1454,423386197420032007),(1455,9408708773487305965734),(1456,846777897163235461),(1457,140203236532443),(1458,7896017197252722999317),(1459,1153060609606852796),(1460,454892702778236933),(1461,995364241152581668),(1462,563009333559263261),(1463,124806919266468),(1464,140753462108336),(1465,8322211907),(1466,127008761372838),(1467,127008962699430),(1468,8523224525002509566087),(1469,127008761110663),(1471,1031425481885761669),(1473,9371914363979785339006),(1474,9076626847213997645974),(1475,8523251547150365376687),(1476,8523251547150365401238),(1478,140754468741280),(1479,9482639885311252045960),(1480,121509860581509),(1481,139103053660188),(1482,140200014946457),(1483,140203236270257),(1484,860288146155643045),(1485,1031430430090764457),(1486,15101116552),(1487,15101288658),(1488,16980386002),(1489,15369781453),(1490,139101174472878),(1491,138553901154345),(1492,9445881518900173586611),(1493,80273476731012),(1494,69827377872958),(1495,127008693616775),(1496,9297978754048064987190),(1498,9298194926832661831741),(1499,824242854582878340),(1500,125354794885148),(1501,9445881518899099713708),(1502,828761849185247365),(1503,100617462030469),(1506,292766964148019217),(1507,9798992004),(1509,6752265019837868179496),(1510,436884902143983641),(1511,1008890439305035872),(1512,77379296154583495754104856),(1513,562985690569318417),(1514,8707800048278948495422),(1515,999917325514907783),(1516,562979092895604761),(1517,14631420108),(1518,103366643876021),(1519,14647012062339038109700),(1520,1148517422460141725),(1523,118209647976595),(1524,9408970011955728621740),(1525,47832917008403),(1526,34088551653395),(1527,92369446559772),(1529,292768063860973585),(1530,106115690905654),(1531,869298094457921700),(1532,391851654649405465),(1533,32989308690452),(1534,16980263117),(1535,572017629976780822),(1536,981897982156210240),(1537,69822679752751),(1539,8781663611061588770958),(1540,7674638256169058181253),(1541,572025875844210733),(1542,1148524020469465248),(1543,7121289989799294664864),(1544,1139548160047980764),(1545,9076653868811761819798),(1546,74356059173770395689255078),(1547,14899929223),(1548,16912310332),(1549,38085074315869460290191404),(1550,8389484636),(1551,15301697639),(1552,118211393142934),(1553,68725651243067),(1554,69827176046639),(1555,1013431976714690720),(1556,7010591510958125006983),(1557,7084396500551491420312),(1558,2072805),(1559,15503966423),(1560,106115490046133),(1561,8301823051074750234764),(1564,562985691106377760),(1565,1148539963723669685),(1566,9298127387684947132540),(1567,1139548160517324957),(1568,106115221364886),(1569,68725651284027),(1570,2576128491667288936085707345477676),(1571,1148524020469465245),(1572,1148544912532709552),(1573,8523220013704153186436),(1574,184724061036560),(1575,77380661164111953510400169),(1576,67101913856676274285691020),(1577,92367298945064),(1579,15100780677),(1580,1031430429688012966),(1581,8523702366),(1582,9297807599672186118169),(1583,118780872779649556926545964),(1584,8523256050199297187976),(1585,38387195225429858958237718),(1586,19949674366113580356673558),(1587,68726724984891),(1588,9445602264932320280729),(1589,4095641094161963606038),(1591,572024229395554336),(1592,572025876515348512),(1593,108312969494662),(1594,15235514564),(1595,1148518522240155798),(1596,15503909014),(1597,1013415480079679516),(1599,1153061708849963198),(1601,572024229395554366),(1602,1876187),(1603,571992890495377430),(1605,140204712566957),(1606,139103053660364),(1607,932341890627543180),(1608,15089733919008555704326),(1609,8412683654554367066212),(1613,269902968788186869195566759980),(1614,9445881522745444204584),(1617,8412508017467434606692),(1618,945858738031607955),(1619,14905446628855839596585),(1620,571992890025566240),(1621,127008761110703),(1622,981902380337037398),(1623,9445602263833748349104),(1624,125358687567913),(1626,9408947493957323702462),(1627,118211594346631),(1628,114362968227976),(1629,21103644601263457654040081686669410348),(1631,106115154485405),(1633,1071978770998018190),(1634,1153027620231151761),(1635,144296838723706290810476723457673614475268),(1638,2576128490155799620174094440783916),(1640,170161456337575601869779096912309474443270),(1643,77380661402830224773333190),(1644,563017030140698653),(1645,119688342092277903713206338),(1646,135255434059942),(1647,1761373),(1648,8523287566048020906046),(1649,1139537163991171100),(1650,1144014920800567422),(1651,563003284902903825),(1652,563003286043754525),(1653,12953534641),(1654,9335092958717722132648),(1655,8523395679381877997718),(1656,564557484106178380711456907418),(1658,1761413),(1659,135254360342735),(1661,13960265861),(1662,252559716987521837668862312452),(1663,69827377872990),(1665,126459139506230),(1667,936844940499099788),(1668,950363987329343654),(1669,828761849185288349),(1670,16980385952),(1671,463906499438460975),(1674,126455112310824),(1675,1148547662855405744),(1676,292766964148076561),(1679,140202431144134),(1680,8412683654553561759844),(1681,563017030878896181),(1682,140752589545632),(1684,1035950524204638342),(1685,6198795139782940852264),(1687,756688860172288040),(1690,57430765657764013261602950),(1693,121508719468666),(1695,1153047412648550576),(1696,64985961599428849659052072),(1701,963860487056687190),(1702,101165808427143),(1703,262463237744553761983627837444),(1704,62870636653085369849487496),(1706,129757876101284),(1708,824251100920053800),(1711,140204712665245),(1713,1035925232349929606),(1716,563003285842878496),(1717,563000535318634528),(1718,140752589668512),(1720,391858252256043033),(1721,2028404386586195586886435954900998),(1722,1153061708313141438),(1724,436884902144081949),(1727,4612122903329531928601),(1728,436878302859436054),(1729,436884899660742676),(1730,1153061707239112879),(1731,140754602811582),(1732,4685864843627626668057),(1734,423386197419933718),(1735,1802373),(1736,1148517422661345425),(1737,1008926177124515936),(1738,262474421489161483201370275844),(1739,69825498636355),(1741,87971199107205),(1744,3468379737510098706453),(1746,1040432680737775752),(1747,8523251547150365376678),(1748,1876178),(1749,1076486769141743812),(1751,1876115),(1753,563003286044024861),(1755,391843405828792327),(1756,16846127300),(1758,4686035998007800373303),(1759,32989040254996),(1760,14430101639),(1761,9445602264933595521193),(1764,16980304077),(1765,1859804),(1768,13893140616),(1769,118211258417287),(1770,140203236311206),(1772,15101255815),(1773,1876188),(1774,572013781216305199),(1776,1802387),(1777,1013430876397756576),(1779,571992890830938160),(1780,454892702778335252),(1782,7563957791726800871560),(1783,9408974522701712081052),(1785,140751381332143),(1787,5192928284126266615204974404575388),(1789,981897982155882520),(1791,423386197889835033),(1793,125357211312192),(1794,828762947891437631),(1795,572025878662783005),(1797,563000534513369133),(1798,391858251249369095),(1806,262474118076930293647676858374),(1812,116010826244260),(1815,15503908959),(1816,1031427681043259561),(1818,119687567288493311217205314),(1819,16980386007),(1820,1648378493358686257),(1821,1031424932129742981),(1822,1076487319165960318),(1823,572025879535558743),(1826,572010485164728352),(1827,391847256133115929),(1828,12839492372788973019164),(1829,1112492474403037348),(1830,8707894651362471149736),(1836,9445881521099197178046),(1837,423386197419933721),(1838,14905541226988472623148),(1839,4685909891719534927897),(1840,69827377856604),(1842,549493036447842323),(1844,968375085223272584),(1845,1013431975908999325),(1848,4685909891719199383577),(1850,55617340012335922936791142),(1851,100617461989529),(1852,69827377856572),(1856,572010485164728400),(1857,454896551270432809),(1859,144296838723706290810587421937615168020501),(1860,2150098843603716468584700197396484),(1863,119687567144360528807575596),(1866,91813382119477),(1867,15101116612),(1869,68726725025851),(1870,9335065917328211706009),(1871,9408708772937214402710),(1879,69825297096763),(1881,3006759),(1884,869295344135118998),(1887,119687567144360529008975916),(1888,68726725247027),(1892,1148557008100139191),(1893,1153061709118496958),(1894,9445881521098123124919),(1896,122106193731488467680346156),(1898,140754602811564),(1902,106113677393944),(1904,855785096552431751),(1905,14905446628856175190060),(1906,17614218290707897049534109230584750124),(1907,981897982156128310),(1909,8486204919017993150497),(1915,106113677393948),(1916,7121294493398921978023),(1917,1148539963723554973),(1918,981897982156111924),(1920,69519950026403262925840521),(1922,981897982156013608),(1925,1148557008100360373),(1926,17114325164),(1927,563009333223759925),(1928,67623992074276),(1929,77380661429847974045417676),(1930,14905446628856040955950),(1931,6198808639032118452264),(1933,563000534983155748),(1934,5756032705080064180249),(1935,88520954478620),(1936,88520953921552),(1938,756693258352263196),(1942,6494042131851214160008),(1943,144128933447737351),(1946,95669055627419),(1948,12819292332),(1950,981897982155915292),(1951,454899300049502253),(1954,106115691372716),(1955,1040432131384615062),(1958,10847144930335655264275),(1960,869294794445946934),(1961,855785096552456327),(1965,1008906931979452512),(1966,828762948495548566),(1967,490925348289396781),(1969,572024227247915055),(1974,9076667382909313130665),(1976,391843406298685460),(1980,84122774044726),(1981,8412404431376664789092),(1982,828761848916770973),(1988,172884213794315999365151217887529065201710),(1989,572024227046481959),(1990,15369609380),(1996,314473645979557527896218501152),(1999,1135007721545826428),(2002,171519926963825246001728762837231802195990),(2003,1040432131183337622),(2006,17614360195764928077432756408097587204),(2008,123615875086315979421130761),(2009,1040432130780610710),(2018,436871705521209361),(2019,15503843494),(2026,140752992198832),(2027,828750302635278469),(2032,125359358738473),(2033,125359359328352),(2034,139653278924926),(2036,125354526449688),(2039,139653278580777),(2042,130857387548838),(2047,1153048513300791471),(2056,140753327480999),(2060,1153051260939264175),(2062,8264843959344669401113),(2066,1040432681274671254),(2067,436900846203306001),(2068,828762947488784520),(2069,2150098845719558045365482201071620),(2070,9408843893572164190248),(2077,1148544913941913775),(2079,140204712976577),(2088,114362498097287),(2089,292749920375586836),(2090,8191340761509778399382),(2091,238718270792957957),(2092,1139516820879048857),(2093,702645111263600673),(2098,15436906664),(2099,126458870956128),(2100,125355601100824),(2101,139653413142654),(2102,125356539822121),(2109,139653413634174),(2112,126459139850336),(2117,126459139260440),(2119,125354795393052),(2121,124809201172684),(2122,1153060608063275196),(2126,391830761445163027),(2129,2150185501824687082370019671310342),(2133,122106193731489567527501856),(2137,1139532215585407016),(2138,16979828883),(2140,127005875118215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2727957 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee646c8efb110d 0x1e3c209c56d01d6 0x23b405f825311b6 0x175c012813b01fa) (w 0x42409f84670c2e 0x30c46b88e110d2 0x11a62b4889b11d6 0x149c26284130f15)) (q (w 0x942eb846708d2 0x185c6b4813f0276 0x2fc12988db11ce 0x4241ae80fd11da) (w 0x30c46b88e110d2 0xd762b4889b11d6 0x184c0e481bd07f1 0x238443488e706ba))) (q (q (w 0x226c47580c311ae 0x6f41dc435d8ad2 0x185430d85d70392 0x3f447680bf06ba) (w 0x3bf21aec8e110d2 0x2bf477d81510b16 0x7240e388d91096 0x7d443480bf11c2)) (q (w 0x275a0a8c0fd11da 0x94233801100e6 0x221c0a8813f0276 0x21a4084835d0b5a) (w 0x94c06188d711b6 0x23ac07e88ed017e 0x1ce47085691136 0x1ca0a8c1c301ad)))) (q (q (q (w 0xd3c46c414d829a 0x3f447680bf029a 0xe44039ca0d00e6 0x2fc21c8160817f) (w 0xb9205fc0730c1a 0x235c20380730a86 0x2fc47680fd8186 0x3f446c40bf91b2)) (q (w 0x17cc6ff88de81fb 0x1cc06188d70bae 0x2fc43480730876 0x35d20a6c0fd11da) (w 0x5340b0c07307fe 0x3f4476876d0d66 0x53645e86d500e6 0x9d413e804f04a1))) (q (q (w 0x24d2128c30f0422 0x150c6d589b308f2 0x1db435c80750932 0x2fcc42542e580e6) (w 0x21a45b8897505da 0x1db40b0814d017e 0x58646c82e500e6 0x23ac5d68c6b17f1)) (q (w 0x235c46f889b0212 0x23b420380750186 0x236446b88e502c2 0x1d605f88690186) (w 0x3f447685fb13f1 0x1d6039814d00ea 0x2fe03a823900e5 0x1262061c53d1a7d))))) (q (q (q (q (w 0x1cc03a87791586 0x75c7354073817e 0x2f7467540758bf6 0xe041f28e9d017f) (w 0x2fe1f280be81fb 0xd1437a8b670ea1 0x9bc1c0877507ca 0x7cc13740fd81fa)) (q (w 0x2a920b0c9eb029b 0xb9c1f083190c3a 0x58455e814d08c2 0x3f618c80fd0702) (w 0x3f607e877904dd 0x53603983810f31 0x1bfc359863900b9 0x11844328b4680bb))) (q (q (w 0x2af4039416186f6 0x16dc38d8c1085cb 0x1a540618acb195a 0x24ea061c3d919d6) (w 0x30c49c866f1ffe 0x30e1ec8ceb174a 0x30e061829b0ea1 0x32b214dcb9b00e5)) (q (w 0x1ca1a7c5b70b8e 0x2d946df435d87ca 0x4cc55e8b2f00e6 0x17dc6564391875a) (w 0x14c465643b98bda 0x25ec315862f0b6a 0x13c55a882687b3 0x279c2538c5904fa)))) (q (q (q (w 0xdfc00182151736 0x199c2cb8826842b 0x369411f86b7010a 0x1f9418c8a3d111e) (w 0x856001821506fe 0x341a1fcc101198d 0x2bc0e981b102ee 0x2fac2028e8e8827)) (q (w 0x1f043df87a901f2 0x31221cc02b0416 0x4647bd40c596ba 0x22dc2dc88208877) (w 0x56c0ae8159053e 0x10ec0e989e30366 0x3a2234c09b0132 0xa7c4108555073a))) (q (q (w 0x2c405780ad116e 0xe8414f439d8356 0x69405788b7156e 0x69604d80990162) (w 0x120e26b812b1041 0xc44175822b1cb5 0x39c44868b2f07ae 0x12660e4844487af)) (q (w 0x7d4253c609116d 0x22dc28d83d689b3 0x21dc0be85610aaa 0x175c24188f90876) (w 0x6940d884d912b2 0x74c04c8095073a 0x22da1ebc09b02ee 0x348227ac5ef0bf2)))))) (q (q (q (q (q (w 0xf5c49c856d825a 0x6940d884f5128a 0x26c04c81d3073a 0x22da0d2c177012a) (w 0x21da1cec6050bfe 0x143c06a80711ce2 0x15542ab8473116e 0x25141ce89390ac2)) (q (w 0x11021ebc0af09ea 0x151473545778392 0x24341d68577128a 0xf5c0d6843b10ee) (w 0x23e421a8959015e 0x3c34456839b121a 0x6941ff89a91e72 0x2640e9817702fa))) (q (q (w 0x14820bec0950136 0xb9c02f80cb8196 0x6c0d9849f05c2 0x60c410815d025a) (w 0x5f404a81d315d6 0x4b604d839d015e 0x4b40bc856d0359 0x25404d81d3073a)) (q (w 0x36f447c412d815e 0x2c8c2418959034b 0x255c45b8945035a 0x17442de85c502f2) (w 0x14cc16e80d482f3 0xbac066852085bb 0x251473889590d86 0x16443b88f905ba)))) (q (q (q (w 0x10ec241804d00b6 0x2bac410801b0336 0x5f40e980af02f2 0x16e0ae809b012a) (w 0x352028c0510195 0xb6c028805f0a1a 0x16c0d982e105ce 0x60c410815d0036)) (q (w 0x26c0e9817915d6 0x24e4057817d012a 0x39c447c4051825a 0x5ac234848310ee) (w 0x2bc04a81d305b6 0x16e4a289591272 0xbaa065c5bd1611 0x6740b580c9009e))) (q (q (w 0x692066c0af0342 0x326064804f16a6 0x255c064805b01a9 0x2bc06681830ba2) (w 0x13644ac812d1272 0x143c28d84f5128a 0x74c0be80cb116e 0x255a02dc0510136)) (q (w 0x2bac47c85d11b7a 0x251402d882109ae 0x14426c84f512b2 0x26c0e9812d1272) (w 0x6c2028c17d012a 0x324a02dcf0d0c12 0x23e46de89391526 0x56c57081ad1e72))))) (q (q (q (q (w 0x33679c81a48193 0x3340d584830349 0x2564064839d1272 0x17144ab894500b6) (w 0xa7c0ad81830ba2 0x2c404a809900a2 0x74c0be80cb116e 0x33c41c540518136)) (q (w 0xc7406a84590116 0x35202dc821066a 0x120c02d804d063a 0x74c0ad81ab0876) (w 0x10ec72d887680b7 0x135c0ac88f90356 0xbac115804f1042 0x16c14f831101aa))) (q (q (w 0xe7428d850f1272 0x22dc05880950bae 0x26c0e9817d0196 0x264028890d1352) (w 0x16428880d480b7 0xc440ac8821009a 0x16c57081b10366 0x2c4028890d1352)) (q (w 0x2640e980cb116e 0x1460be80950136 0x22da02dc0ff1319 0x25642e780c983ea) (w 0xf7c2d0895714be 0x2bc0bf8181075a 0x56402881d30162 0x139c28788b6819b)))) (q (q (q (w 0x604456859101a6 0x74c06681ad02fe 0x1722066c15900a2 0x1084597412d8a66) (w 0x24340e4813e82d7 0x184096894502d6 0x31440c080cf01a6 0x68c0d380df10ee)) (q (w 0x74c06680ff0876 0x129a066c15900a2 0x2c406440df8b22 0x173c0e980df0362) (w 0xeb42bb40c992b2 0x37c20380c881bf 0x2c42fc81b08193 0x60406489450b92))) (q (q (w 0x10ec092887711f2 0x3340ac805103a6 0x16442e788b68193 0x5640d580b1035e) (w 0x74c064818103a6 0x326066815900a2 0x6042c884e7116d 0xc140d880d30a1e)) (q (w 0x3244868b2f015e 0x3340ac805103a6 0x1440e9815902fe 0x125c53984b280a3) (w 0x3362b580728193 0x1ca206fc65b1cbd 0x112c4d484210d32 0x5ae228863e825b))))))) (q (q (q (q (q (q (w 0xb5a0bcc5ef0b3d 0xb3c35682331806 0x57c4e7417d881a 0x36fa0afc71f0bfa) (w 0x1fb407a8411076e 0x122c09c87fb1b2a 0x13b42ba86dd0a9a 0xd5c1198e470ae2)) (q (w 0x8ba0cdc3210212 0x7bc502419d840a 0xd5c1668fac8343 0x2f20d2c321131a) (w 0x27a205ec7010bfa 0x1254256422f8b82 0x106454e83aa859f 0x3be462c42d7853e))) (q (q (w 0xb765df807285b7 0x266c1e585ad15dd 0xb9e013878e85c3 0x409a182c70909c1) (w 0x6aa188c4c51c6a 0x399219ac1af0a3a 0x182c3c2439b864a 0xf5e27886a68757)) (q (w 0x10ee2a187791341 0x5a225c5c10471 0x3a5a228c47f0d06 0x78c31744698926) (w 0x4c2a187791a52 0x33ec23f845108d2 0x10ee21d844b0a86 0x7423784710959)))) (q (q (q (w 0x2902228c5430036 0x146c28a8e9708fa 0x150c3bc87490c5e 0x8e2228c45103c6) (w 0x10ee21d84510b6a 0x10ea228cc3b00e5 0x1c34554443b8896 0x11a608a8eb88897)) (q (w 0x1422241ccbf00e5 0x1f9c207449f86f2 0x1366155833e894f 0x260a270c3c91cf2) (w 0xdcc3cc8c3b0326 0xb6e16d8e3089e3 0x24ec27ac66f1271 0x14a441586908a13))) (q (q (w 0xeb4618450f89be 0x144638680730e62 0x303a28dc1d51121 0x225a28ec3e303aa) (w 0xb6c28e8529a11e 0x10561b98319082a 0xc1c67586cb0cf1 0x147620e83e30a3a)) (q (w 0x1474299cbef112d 0x2ee4442451d8502 0x1cc65f85110b5a 0x15b6537840e8ad7) (w 0x15aa2bbc673112d 0x14442d684150a3a 0x85410f441580e6 0x294c44742159282))))) (q (q (q (q (w 0x87c10a87090656 0x21fa10fc073082a 0x29642854415896e 0xd1c1d68f6d044a) (w 0xdcc42080e313f6 0x1661958c1500b2 0x1645de8b7f1fc5 0x166195870d06e6)) (q (w 0xdcc02c83e10689 0xb6c84040598656 0x164383807320ce 0x106c833405980e6) (w 0xdcc1f08abd144e 0x87c4a68059068a 0x1cc19583730876 0x370c5cb8d6280b3))) (q (q (w 0x13c483540e388b6 0x2af47a28b870476 0x87e1f0832b06e6 0x33948358213006d) (w 0xd9c195837316be 0x87c55e8f45170e 0xde195837307c2 0x87e01b800117ed)) (q (w 0x1dbc51780e316bd 0x16401b821f083e 0xde039832b06e6 0x1dd41f280bf195d) (w 0xde0398373006e 0x1dd420e849f20c9 0xc49d40599622 0x38e0018936817f)))) (q (q (q (w 0x1d4210fc7750e75 0x1dd424f8b11060a 0x16419b821f0942 0xdc202cc41d006e) (w 0x92437c82eb031e 0x63e3838cab0d6e 0x416424b84a10ea1 0x1adc124818f0cce)) (q (w 0x24e20c7c307066e 0x63c832421f8006 0xdc02c8ba5083a 0xb6e036853a831f) (w 0x21cc46388551122 0x16ec00b43738006 0xdcc478812908ea 0x151c352837106f6))) (q (q (w 0x1b6436886eb0df2 0x37cc39b8e4d2022 0x63c34a8ced0db6 0x10743ba8037066e) (w 0x2e9418383eb07d2 0x30b458c418f80b2 0x1645d28307031e 0x115202cc037066e)) (q (w 0x1f2c253418f8b52 0xf9627c8ee686e7 0x197214ec0f50539 0x35ca1f4c3c71e2a) (w 0x41521f5c33b01da 0x1b7c691441b8c02 0xac415b827488ab 0x127e1e187d4856f)))))) (q (q (q (q (q (w 0x2e1a22ac4550675 0x2b5403944a7885e 0x14760e08ce88a23 0x22222b5cabf030d) (w 0x161c06b458b9b66 0x65e2ec819681af 0x18822c8c3cb16d9 0x36fa2cbc0171722)) (q (w 0x100428c459b877e 0x167e7a680f88a33 0x3b8c086802b0f11 0xca419c833b1e7e) (w 0xd340028a8506ae 0x8ac67745b78642 0x16e66438a9101fe 0xefc12ac32104a9))) (q (q (w 0x172608e8c208b8f 0x171a0b2c55502c9 0x10cc0d845f1880e 0x3c5c46941b1815e) (w 0xf1444845f39182 0xacc054460b9212 0x972054c0d501a2 0x25542b840d18036)) (q (w 0xace5ef898c84bb 0x183e1e48f5f0e5d 0x36fc309c6c50f9d 0xc841a680050f5e) (w 0x18862e28de08c3b 0x3c2315c1bb1e39 0xf8c03940f18802 0xe861d087248c7f)))) (q (q (q (w 0x26945578d251e09 0x3272321c43702de 0x181c46a465d8ed6 0x164e25d85928cf3) (w 0x19740b4860d1bed 0x19e43b785530e02 0x1a343fe467991aa 0x3dc70687831ae6)) (q (w 0x1ccc36e870f01de 0xf2c70587311b7e 0x1b744b640ef8642 0x16b41e580ef0e62) (w 0xb5c10d90648d1f 0x1a3c0398abd0692 0x1bb437786930b3a 0x1d6c6c2875f119a))) (q (q (w 0x183446788c30ede 0xb5e32e88d302d2 0x183416b86f31bdd 0xb5e32e842502d2) (w 0x2c4a347c76f0ebd 0xf2c077873109f6 0x219c0db814d0d33 0x175c3bf86170c2a)) (q (w 0x16b433c88c705ae 0x233c461865d11a6 0x47462042d791aa 0x221438087e08cf3) (w 0x1a9646a82d70c0e 0x2bf4353c9e91e09 0x1cc4357c5a103ea 0x122c4964395872a))))) (q (q (q (q (w 0x1f9c3f587d10f8e 0x1b7409c83950822 0x26242b88049059a 0x230c0cb85751b1a) (w 0x1a944638437119e 0xb5c4428d5f11a6 0x56419a439591aa 0x366c03c8f05103e)) (q (w 0x219c365c147144a 0x1b5607f81090836 0x1b544c4839506a9 0x1a9446381d5084a) (w 0xe5616b888511aa 0x1f240e383411091 0xd5418f897d10ce 0x22144c6807307c6))) (q (q (w 0xd5c32b84c68683 0x17741a086df1416 0x235435288c7072a 0xc4c606439585ae) (w 0xd5c190807317c2 0xab460d82c5059a 0x1abc398872d075a 0x10dc4678341072a)) (q (w 0x23540ea8d5f11a6 0x1a9446382d7110a 0x231c0ea84250daa 0xb5c44288d50d4a) (w 0xc4e00188c685af 0xc4c2fe8dc91e09 0x4192189caf31d92 0x14e433584790b2a)))) (q (q (q (w 0x32fc57e81f51e0a 0xc4c46985ad110a 0xe7a1a0c8bf0b42 0x4a45958a25017a) (w 0x154c65b8d8f103e 0x25fc78240bd917e 0x2f42a985cf0b7a 0x13ac2a98592817b)) (q (w 0xe56189860d140e 0x221417084f100e5 0x3c12189c31311a6 0x219c0fe85fd0c06) (w 0x22fc05e83950626 0x7f6304902c817b 0xc4e20f87030d1d 0xf2c1a2c34500e5))) (q (q (w 0x1bd43858731075a 0xc4e76488d30626 0x1b7407b86c70ae1 0xf2c18f87310676) (w 0x46c46980731d3e 0xc4c2eb865d172a 0x22fc21b8867138a 0x2f605e88c70682)) (q (w 0x175c46982e108a1 0x2f40de86170cba 0x34aa05ec341117e 0x3a7c0a28fd70666) (w 0x219c4e2811b03ce 0x2f444288bf086e 0x5166758c4681ef 0x2c32134c60904d1)))))))) (q (q (q (q (q (q (q (w 0x148c42481eb0136 0x3c1430b8615038e 0x1dbc3f08afd0bae 0x1bcc2b141eb83aa) (w 0x3dc0fa81ea8627 0x107c1a080bd110a 0x235416b88bf0e06 0x18c42fb878c817b)) (q (w 0x1dc40b785430c5e 0x10dc46a80bd1192 0x3de3bc8642817b 0x26f40b7cc2f20c9) (w 0x209472f856c83d7 0x1f3433786530fce 0x13742d189b10fa2 0x25cc17b8e3f0c2e))) (q (q (w 0x2c4186813685af 0x6dc0e38849063a 0xffc3bf82d7110a 0x231c57b8c5312e6) (w 0x233c461886703d6 0x3dc464874b086e 0xc3629684f9017a 0x34bc2ba848919f5)) (q (w 0x704424434181fe 0x6cc36580b1110a 0xe560db84d10682 0x15d40cb86531361) (w 0x185c2d6888487c7 0x3fc0ed83950d96 0x25cc09c83ff07c6 0x314c3868e3f05ee)))) (q (q (q (w 0x13e426888cf1186 0x1d2c57b830d0a5a 0x3dc46480bd118e 0x15ec67d8d40872b) (w 0xc341ca84910c46 0xe56302830d8a5a 0xcd418e8159026d 0x6dc0e380ff1092)) (q (w 0xb5c1f183ff110a 0xbdc09c89730efe 0x230c629870d1c7e 0x14b427c8437119e) (w 0xe54463830d0bae 0xb5e07b88c9017a 0x1b2c424851d1109 0x12d41a083ff0112))) (q (q (w 0x76c05e8c5312e6 0xe5446382d710ce 0x232418685d70a2a 0xb5e29684d101ee) (w 0x207a186c4910b91 0x33d460b857b024e 0xe564d380728683 0xbdc09c8eaf13e9)) (q (w 0x233c46188c715ee 0x1cb439882ad0e96 0x1df21f1c0bd0e1a 0x5ba228c973199a) (w 0x326c31e84510bae 0xab405e88cf1186 0x1a3451088ca82df 0x1cb439883e302de))))) (q (q (q (q (w 0x2f438680f71192 0x704511888482df 0x11e43e58807189a 0x185c30a8eaf05aa) (w 0x176c5198f0519fe 0xab416b88cf0b0a 0x3dc464872d0e62 0x18520e0c0bd0e1a)) (q (w 0x7040b784ff0bc2 0x5be05e80f71192 0x7066c78d2f136d 0x32c56083e70149) (w 0x9b4052c4cb03aa 0x22140ea8de1103e 0x168407b88c90b5a 0x289478242d582de))) (q (q (w 0x23242d6888505aa 0x363c16b816f01ee 0x231a0b7c16f0b42 0x234c62990b3140e) (w 0x15ea0b7c2d702de 0x1d8c72e42d5824e 0xf8e6478f0485af 0xf9e6c38c7f1e09)) (q (w 0x1ca263c6051e09 0x168c30b432f865e 0x25c056881e89d7 0xfdc15882bf15da) (w 0x283c0ac815b165e 0x341c04d8181030e 0x10c463f40978136 0x13c6001896287ef)))) (q (q (q (w 0x25e21c0c38100e5 0x3c4228ac1bb01e6 0x271c2228d230546 0x10f4039456d8776) (w 0x164e0908c78887b 0x1ca1f6c3ed00e5 0x83403942198432 0xd1e1a38072841b)) (q (w 0x1ca1b7c36f00e5 0xf84039459592de 0xd261a4807287c3 0x1ca1a5c34b00e5) (w 0xdfc03945c992e2 0xe0e1c1807286ff 0x1ca109c21300e5 0xddc039437586ea))) (q (q (w 0xcae195807286ef 0x1ca196c32d00e5 0x86c03943db87b6 0xe3e19b838e8437) (w 0xe221c5c3370715 0xcdc1c34389866e 0x88619b8220870f 0x1ca114c3370451)) (q (w 0x2acc03943ef87de 0x180e54580728bfb 0x1ca311cabf00e5 0x2e54039463196c2) (w 0x190e56280728c7b 0x1ca329cb1500e5 0x2e14039465794ee 0x1a3e5bf80728cbb)))))) (q (q (q (q (q (w 0x1ca352cb6f00e5 0x247c03946af97ce 0x1b5664580728d8f 0x1ca36ccc2b00e5) (w 0x342c039455b8ab6 0x1c964ed80728db7 0x1ca1d2c3370749 0x9bc03947299b22)) (q (w 0x1cae450807284df 0x1ca39bce4b00e5 0x304c039473b9c76 0x1d2651c80728e8f) (w 0x1ca3a9cb8900e5 0x3db4039475b9e16 0x1d967a380728ec7 0x1ca3b5cbe100e5))) (q (q (w 0x2794039477d9c62 0x1e167be80728eff 0x1ca3c8cad900e5 0xd6c03944818902) (w 0x1b36366807286b7 0x25da250c3370941 0x22e40394799866e 0x1eae4fd80728f3f)) (q (w 0x1ca3d6ca2f00e5 0xcdc1af42818502 0x1eee60a807286bf 0x1ca2f5c5eb00e5) (w 0xcdc28b44b7896e 0x1f0671480728a2f 0x1ca3e3ce7700e5 0x3f40394415882a)))) (q (q (q (w 0x85610a807281fb 0x1ca3e6c337167d 0xcdc04b40738ad6 0x17602e893a812f) (w 0x20e219bcbdf0279 0xe422b5c12b024a 0x78c23084630842 0xc6421d88f50ef2)) (q (w 0xee44b989428843 0xf644a083ff0bae 0x7cc6868c69155e 0x205c2f343d98ef2) (w 0xedc65687d30b0a 0x18b40478cd10a62 0x224416885d70a0e 0x266c3868bad12e6))) (q (q (w 0x2e344d489410542 0x26341a98943020a 0x18341ff842517da 0xc843bc8919127a) (w 0xf64439842106fe 0x3342047c43b11ea 0x1c345d689730d56 0x250c2fd8efa88c7)) (q (w 0xd4c0828cfd08c6 0xc8448c893d131a 0x3b45aa8a7d0056 0xe4416283ad1b7e) (w 0x10841bf80c31282 0xf64439843b11ea 0xc643bc808f08be 0x17ec6c24353918e))))) (q (q (q (q (w 0x35540b544638ef2 0x102c3458cc71276 0x118c4a18c0b1cf2 0x3b41c882c506a6) (w 0x25040ff802b16aa 0xeb40618a7d1b7e 0x246449e808f08be 0xdfc19083190ef2)) (q (w 0x231c1ec88730842 0x23e0f1843b11ea 0xc841ab86a31d11 0x5ae07a90568187) (w 0x804542840b0185 0x16b407740c38406 0x177434c861481df 0x16b4398868101de))) (q (q (w 0x3be1e5834d000a 0x8063118b270ed5 0x80e19683db0691 0x25fa1a9c3b3093d) (w 0x3ac84e43b38aa6 0xf6e337889687b3 0x16d400e81270b01 0x133a210ca070b82)) (q (w 0x10846ec85531332 0x281c2da85c10ed2 0x118e0eb862c8843 0x127e6c68a450ae9) (w 0x1606084844f0e9e 0x318462582b70c61 0xd6c092812b1e72 0xade12183750eca)))) (q (q (q (w 0x179e2e085b51801 0x9d230ac6ef068d 0x313a316c27d1e02 0xa2318c3190ede) (w 0xa617d80ab0a4e 0x348c055c4e30d21 0x27d2293c3bf0e62 0x1743a8469198de)) (q (w 0xb7a02ec8c70ce6 0x17216fc943084a 0xd343b78461060e 0xb7e16f8943084a) (w 0x2aa183c32f15f5 0xa0c4748ae7040a 0xdec00583aa8157 0x89c1168a468507))) (q (q (w 0x19cc33788c71272 0xa0c49d837b08a6 0x1dbc20f87030b4a 0x290c0b042279212) (w 0x107c38185a5044e 0x32b20b0c9090ede 0x1c7c6248b1f133a 0x24ec5cb86b31cb2)) (q (w 0x89e463876f0ce6 0x176113842300b9 0x23d43a582df070a 0x8b602e8908844f) (w 0x40fc141c5911281 0xc643b78b510d16 0x224428482df81fa 0xeae4848a3103ce))))))) (q (q (q (q (q (q (w 0x1b4434586950505 0x2244518876f0756 0x242407e831903ce 0x2c1d68a7c8507) (w 0x944316841903fe 0x3f418c83850ede 0x79c44882df11ea 0xa0c35d84f5044e)) (q (w 0x224411682df1276 0x5841138a3103ce 0x19bc49d400b9212 0x21ca0b0c6b301fb) (w 0x266c28d42278722 0x89c22f893f1282 0xc84439876f084a 0x94414f422791ea))) (q (q (w 0x24e4113837f0536 0x2c35986bb02c2 0x32b20b0c9090632 0x1b5c58f899d0c02) (w 0xc640b084250ec2 0x242402e89090ede 0x2504170889080bb 0x1d020b0cba5165e)) (q (w 0x89e02e89090b4a 0x58435d8ba914a5 0x24dc11386310ec6 0x17421d841f0e06) (w 0x2c43989090ede 0x1760f186cc8017 0x221430b85dd01ad 0x35e46388c90be6)))) (q (q (q (w 0x241a0b0c6df0e5d 0x342113cdaf10de 0x191c25984e90a1a 0x21bc2aa86f708fa) (w 0x89e6d482271b5e 0x186a116c9810ba9 0x9464318845038e 0xa0e42f853b10fd)) (q (w 0x224c42b853b10e9 0xb84032861a8537 0x1841138283044e 0x8b42dd829b04a2) (w 0x139c2a185470a5a 0x12cc25680610a46 0x9462d0822708fa 0x129424e8c850ba9))) (q (q (w 0x9442b4800304e2 0x295c0a042838c1a 0x224443981bd0c36 0x11f41418a2116aa) (w 0x38a141c5a1044e 0x7fc5ec429b8b86 0x21d413884a502f6 0x944113894d1126)) (q (w 0x11c2138c2830536 0x145c6d442839b5e 0xa0c14dc47d010a 0x288412882711236) (w 0x2e8c48d85d484a3 0x30b43e686f700f6 0x94400986a11b52 0x94623e856708fa))))) (q (q (q (q (w 0x2e8c03d8dd10035 0x1bdc2aa83a508e6 0x11f42af8af51bc2 0x11cc2968a6284e3) (w 0x11f42ab80d1074a 0x6c29682ce8507 0x16f41418da8859f 0xa0e12882710b9e)) (q (w 0x16f4141829b1689 0x94623e825104e2 0x3441678481099d 0x28946d481650dee) (w 0x9c623e82510446 0x12b42af85430459 0x11c426484cf08e6 0x8b6138847d0446))) (q (q (w 0x9c6167853907b9 0xa0e24086f71331 0xa0c23e82710459 0x21fa116cc8504a2) (w 0x71c42a427198ba 0xa0e138800310e6 0x3462ab855501a1 0x148457f80b5053d)) (q (w 0x419a14dc6b90c12 0x318c2e542cf8502 0x177c0848e5b1cbe 0x32d21c8c0f505bf) (w 0xeae30483a58dd6 0xf7641f859910a5 0x108e39e90190cad 0x114e30c8ce71c69)))) (q (q (q (w 0x12062d989c91921 0x29a224ec5df1381 0x31dc1b5838f04c6 0x11f42858c750df6) (w 0x11f62188703044e 0x230461c82ed026d 0x35c46944a591a6 0x230444281c31186)) (q (w 0x5a446985ad1192 0x14dc1f340d78c1a 0x17ec38184310eda 0x188c10c86d887cf) (w 0x207c37a89bf071e 0x9241258175153a 0xc06b888509ae 0x1b241f388c9118e))) (q (q (w 0x1d2c05e87030862 0x13a637984ba8993 0x22142e7847d20c9 0x2f40fe800301ae) (w 0x232430388c70e96 0x28c0c6447d87ce 0x207c12386230ed6 0x152c2b78d950042)) (q (w 0x11e463a847d0f3e 0x1c0c21886c9119e 0x168c27685cf09b6 0x314c0e485d70c2e) (w 0x35c44284d709d2 0x7f430388c70006 0x23041f388c910ce 0x11f6466874b017a)))))) (q (q (q (q (q (w 0x188c15f838f2049 0x284242818d09ee 0x11f4124824b103e 0x135c2e786190a46) (w 0x231c00180d7110a 0x1b242eb860703fa 0x219c0e487030862 0x2f446083e71192)) (q (w 0x132468a418d8e96 0xfac18f8a088493 0x230c1c783bf0ada 0x219c3a580bd1182) (w 0xafe11688ca8497 0x39aa1f3c16f1181 0x8b483243eb8a86 0x1102242c65108fb))) (q (q (w 0x1db44c942d785ae 0x17e40eb8c268993 0x169c3fd44e98b8a 0x6dc39882d70b5e) (w 0x314c38688c3119e 0x5bc46085f31bc6 0xc29881fb11aa 0x221427c8421118e)) (q (w 0x189416141fb89d2 0xc0b7822d0be6 0x13a421088c718a6 0x3c120fdc1fb0b42) (w 0xfaa161c1fb045e 0xb0e0eb82c30bde 0x31c41ea81570045 0xb5c22287b705ea)))) (q (q (q (w 0x784433884907b2 0x233c2c2865f03ba 0x17cc4428c531186 0xb0c21088c70006) (w 0x244a011c0f71182 0xb5c2d387fb0726 0x136c23c870d0e62 0x230c46780231e0a)) (q (w 0x22140fd878d18a6 0x108446380030be6 0x150c07b88c10586 0x6dc32f86a68047) (w 0x8c2a181fb0f1a 0x3c145b1847c8047 0x8c46a81fb0a7a 0x3dc2fd862681ef))) (q (q (w 0x23543b681fb0f1a 0x17ec26a40238046 0x15c4084840e81ef 0x26c42c7854d0fde) (w 0x24242828c82af 0x233c468816f1182 0x4e417b8e3f1186 0x1c3401188c90bbe)) (q (w 0x2a844d841fb98a6 0x230c46781c9090a 0x177c09c82f71c7e 0x15341f38c530e1a) (w 0x8c46481fb14fe 0x232c0c6824883f7 0x3fc084822d117e 0x177430c84fb0aea))))) (q (q (q (q (w 0x72446a81330ad2 0x23240fd80bd1182 0x86c3b5428d8046 0x91c19586230692) (w 0x207c364824b1196 0x10c426b818d0492 0x259445f80210e06 0x230c07f81070212)) (q (w 0x1e2a0c6c1330ad2 0x15d4012813f0082 0x13742d184c5031a 0x230c46784ed0c2e) (w 0x23040e488d518a6 0x7ec05e80d7110a 0xc01188c90ad2 0x1ca409b4041851a))) (q (q (w 0x22fc1f884d7094a 0x7240318db71092 0x35c44281f51182 0x8c4648569017a) (w 0x18e0fd88d50006 0x2e4430d85230535 0x27dc379856513e2 0x175c46081c918e6)) (q (w 0xa6400984d70e06 0x35c44288d50ed6 0xc2b481fb017a 0x4de01188c90082) (w 0x1bcc3858add0e61 0x4dc1a483ad13ee 0x2214629876b0532 0xc2b480bd01ae)))) (q (q (q (w 0x8c46480410bae 0x4de19581fb11aa 0xfb40c6c2190691 0x2f406b8885026e) (w 0x8c464856903f6 0xafa09bc32b0006 0x4dc6ac82198492 0x230c00888af0912)) (q (w 0x4ec01285d70266 0x23040e4813f00c6 0x2f406b804111aa 0x8c464856903f6) (w 0x156463341378006 0x1e0c3c583fd0a26 0x15b461c80ed0592 0x22fc09b8d7f077e))) (q (q (w 0xa3462988c3119e 0x18c012813b0082 0x2f446081c9027e 0x4de01188c903f6) (w 0x27d43ca8ce700dd 0x1ba10dc1c91dc6 0x35ac2d48e350f26 0x1fd43e4821b17a6)) (q (w 0x4fc031813718ca 0x314c46188cf004a 0x724001856901ae 0xa340fd80bd1182) (w 0x8c46480410bb2 0x42410c88be80c7 0x1042eb806301fe 0x15a409981fb11aa))))))))) (q (q (q (q (q (q (q (q (w 0x35c79281488083 0x8c4648003086e 0x1044338a1b0ad2 0x2f2c39d906480c7) (w 0x221436d8b8700c6 0x3ce4001843701ae 0x22fc50d832b0c86 0x8c464804110ce)) (q (w 0x294444240638ad2 0x230405e84830e1a 0xcac1a283ad00c6 0x232462988bf1436) (w 0x18e02088670046 0x80404c85cf07c5 0x1be3b581f50e52 0x3c940e5818b0c2d))) (q (q (w 0xc2b4843701ae 0x23241f3804110ce 0x14fc78240998046 0x8ac6c680ff04d2) (w 0x10cc35d80af05d6 0x21240fa872900de 0x314c6de88d50132 0x10dc06b8f25110a)) (q (w 0x10443380030ad2 0x8c464806307ce 0x4de2e789dc8133 0x7ee3948095191d) (w 0x13143ea83531a31 0x21240e58ce70a32 0x2d40d98d2f03f6 0xb1421981371e0a)))) (q (q (q (w 0x175c0fa88c3119e 0xd4a05ac5d90bba 0x3b8c220844305e2 0x72c67387fb098a) (w 0x1dac03782a11092 0x2642ee85d9016a 0x35c46a88851e4a 0x18c1f384371b7a)) (q (w 0xc2b488c3119e 0x219c01188c918a6 0x42c0cb40638082 0xac29287cf0ff6) (w 0x36fc4e984011dc6 0x30e41648ce70ba6 0x1be1df81cb0882 0x1bc45f811b0d95))) (q (q (w 0x72c2b6844107fe 0x8c46488c3119e 0x7d4020886703a2 0x1d2c05e88c1077e) (w 0x25a037cc5300c6 0x2bb204bc5cf0a82 0x9a45538f0d062a 0x2c429a8b031a5e)) (q (w 0x212404b8f0503fa 0x219c0e8806300de 0x1be44281f50082 0xefc52f85a10381) (w 0x74403788d507ce 0x219c442806318a6 0x149417d40418082 0x35c70380bc80df))))) (q (q (q (q (w 0x314c00180630082 0x10601188c90ad2 0x18e0208111118d 0x22fc303812f0af9) (w 0x25e46087010802 0x23346d4866f1195 0x1044638553185e 0x1374037828a8133)) (q (w 0x2642eb84eb0c32 0x15b404b87870fae 0x7246bf84450592 0x23041df806310ce) (w 0x230c46788d5017a 0x231c2a980231192 0x31c434840638082 0x11142d485a3054e))) (q (q (w 0x297c69181c91ec6 0x13aa037c70d077e 0x17fc26340978bb6 0x10466f88c68133) (w 0x1cc41df83e6816b 0x18e031870d016a 0x1c241bb81230c05 0x2f5c3578c72816b)) (q (w 0xeb41a489d90bae 0x1c0446a870d14be 0x266440f40bd8dde 0x231c2a98121022e) (w 0x3c9405e40d78082 0x2d445f80d70176 0x2c6c0b481651e0a 0x231c2a984bb15ba)))) (q (q (q (w 0x2f646080630082 0x17cc52f811111a9 0x154c56e8727017a 0x19e205ec041118e) (w 0x10446380bd0702 0x173c503406380c6 0xd0205ec041118e 0x231c05e8099073e)) (q (w 0x16f450340bd8082 0x2f602088c7017a 0x186c0a884fd1b65 0x35e2d687310e1e) (w 0x72405e88850be6 0x18c433816f1182 0x1c9c01188c91186 0x2ff404c81ea8047))) (q (q (w 0x8c46990b30aa6 0x231c5038041118e 0x17142b040238082 0x18e1d78bfa8083) (w 0x263204cc2a314f9 0x8e2022ca85008a 0xe1401140bd8b86 0x4de0228e1c8217)) (q (w 0x26343e1840518bd 0xc8400380d9125a 0xcac1bb8724800f 0x10347c58a8481b3) (w 0x1ac3c483e882a3 0xa0415b906882df 0x7ae116908a8383 0x13fc35585e50a09)))))) (q (q (q (q (q (w 0x8064b48e5c83fb 0x7aa0e0c1c103d5 0xb2c0e041eb8ca2 0x21b41ff804b03d6) (w 0x198478d4219883a 0x86e1df8c4315e2 0x86610c84311101 0x3b42123c4070595)) (q (w 0x86a124c40d1816 0xc847058a85080a 0xcd405b89e28437 0xee426a424b83a2) (w 0x1102145c5c3132a 0x2f44848407075a 0x19bc26180be851b 0x1d14374871b195a))) (q (q (w 0x5c40db828d212a 0x1dcc2e1893913da 0x8b447a828b1286 0xd4c6128ca882e3) (w 0x25c3fd84c505ae 0xa2e38681cb19ce 0x8a146c4ab095d 0x18fc1a5427d84fa)) (q (w 0xa9e37c83448537 0x1daa15bc32f068d 0xafe59287291aa2 0x172161c1db0879) (w 0x26a459e42d78702 0xf841c081db05ca 0xb5c13742eb8586 0xc563b782ea85e3)))) (q (q (q (w 0xd7425b818b0895 0x62e16182eb08ae 0x1ccc34586491fc9 0x16b418a80010d4a) (w 0xd7425b83ad0702 0xbc60c582f10586 0x18fc178814d113d 0xb0c0c582eb08ae)) (q (w 0x156c5a48840829b 0x115c1c0826f1a9a 0xb5c0a682c305d6 0x1de03b8022829b) (w 0x23e20c5c32b06c1 0x89c681426f844e 0x9e613c80228587 0x2eaa16bca4d0045))) (q (q (w 0x26746c942eb8d62 0x1c7c5cb8b1f1892 0x1acc37f84250eba 0x12246ea42f18ede) (w 0x396c2ba83158456 0x10142008e88866b 0x122411584d28683 0xd4e08486630cca)) (q (w 0xffc5fc831506b1 0x1acc0848353074a 0x17fc6c943158dfe 0xbcc3ea43538c0a) (w 0x275422084450806 0x141c4da4361878e 0x1b7c56788130703 0x145416488dc870b))))) (q (q (q (q (w 0x4ec222803d0882 0xe4e07983bd0282 0x114063c02b018d 0x188a1e3c98d0773) (w 0xdd419583690476 0xb642a080d287b3 0x26c2e78073015e 0x106c1348dfb00e7)) (q (w 0x10c4381832b06e2 0x2d4c361859687c7 0x7ec2cb43e783ea 0x4ac092883f03ea) (w 0x18f4421905b07c6 0x11f21f1c1b70396 0x4ac092883f05ba 0x1d1c342837087e3))) (q (q (w 0xcac2fd843107e2 0xf8c43a8703036e 0x2bc02a43e38c7a 0x17ec21881b30e8e) (w 0xcac1a6862b0d12 0x6ec381874b036e 0xcac343405587c6 0xdd44df405580aa)) (q (w 0x364a02ac32b00aa 0x31dc20d826900e6 0x15444988570862 0x7240e281b70656) (w 0x33a02ac3e30376 0x358c12780af00fe 0x1ce7ad80950256 0x63203fc72907cd)))) (q (q (q (w 0x1cc03f876b0c46 0x1722039cf5b0656 0x10c4039837507b2 0x1c0c44988571eb6) (w 0x214c2e288a680e7 0x118c63f801680ff 0x1fc2fd876d0992 0x1cc381812b024a)) (q (w 0x7140e481bb00aa 0x1fe21881b707c6 0x17ec381876d1775 0x3cf40b386bc831b) (w 0x59e14a85c10b6a 0x6c614c8b390361 0x17ec0d881670319 0x18ac09288a70862))) (q (q (w 0x6ec02a807300fe 0x6dc1f181c50392 0x3f8a039c94b00ab 0x10c41ad82810392) (w 0xd6c834805500e6 0x1fe02a82810862 0x1fc1bb84a70db5 0x21d202ac0550656)) (q (w 0x18f403fd05b203a 0x52202ac07300aa 0x1ce1bb811b036e 0x30a20b3c3d908f9) (w 0x18542168c730256 0x171436d84d70aca 0x59a0c6c6ed0656 0x1b6c1a2846d085a))))))) (q (q (q (q (q (q (w 0x215a0b3c18d0656 0x21d20c6c8430392 0x1b6a0d8c1c50396 0x33a0d9c32b0cba) (w 0xb7405782d90d8e 0x25479c83690db6 0x6cc7ad868f06de 0xb7483240cf8656)) (q (w 0x1c1c1958f5b0d1e 0x3d74311877c8367 0x1c1c0d9908120ce 0x6340e081c9019e) (w 0x1cc0db81670362 0x2bc04a8c32819f 0x34c50f85fc82cf 0x6b42fc8f3d013a))) (q (q (w 0x3ce409580190746 0xae200cc0ad084e 0x13c1b68737055e 0xcac00c84cb0152) (w 0x2b479c812b0026 0xac415e80d28027 0x18ac05685490026 0x3ce403f81b70376)) (q (w 0x1cc0e08073019e 0x7040dd85768027 0x2de40098f530046 0x1cc067832b0256) (w 0x49416e801e8027 0x7c65283fa8033 0x1bb416e86430efe 0x6619580190b2a)))) (q (q (q (w 0x13e21b87270a66 0x13c04ec2811771 0x10dc39380190046 0x4e06781bb0026) (w 0x165200cc0031121 0x227400c8709025e 0x4e0dd80cf0026 0x4c4e180190ca5)) (q (w 0x1fc21b832b0376 0x1cc0e08073019e 0x8c04e88968027 0x19cc00981bb06ea) (w 0x70400983750046 0x1cc0e0404f80e6 0x13c3b9872a80e7 0x4ac39c801a813b))) (q (q (w 0x2a42378a128153 0x60c0ae81870136 0x3ce2054caeb1592 0x1bf2054c0a9164e) (w 0x6ac00e847306c6 0x26c00d90930742 0x59c2fc85ef02ee 0x3ce420980af1866)) (q (w 0x152419583ed0c46 0x26c2e280a88137 0x6dc009804f013a 0x17e41f5405580aa) (w 0xd43418b4c8137 0x66442981810142 0xd626b85c50256 0xdc40c086ed09dd))))) (q (q (q (q (w 0x17bc0d4819f169a 0xcac05b803507d6 0x10b431140358b8a 0x2d3204ec1830356) (w 0x6dc04e815d045e 0x1cc0e2804f0b8a 0x4ac62b8852813b 0x135c04d8035013a)) (q (w 0x71402781b700aa 0xb3c7f1403580e6 0xdd403981c9006a 0xc47a40138026) (w 0x13e2c384ea806b 0x15663780971975 0x20e4039c46f1635 0x159204bc8270006))) (q (q (w 0x15aa04dc0f31726 0x1c0c1fb409d825e 0x2a61bb818a8143 0x632056c5f506a5) (w 0x1a041af40af8362 0x33e0ef826c816f 0x7b200ac01500a1 0xcac3dd40518b8a)) (q (w 0x59e33d892a81a7 0x26c20bbc0151945 0xefc22a41818cfa 0x36611380d88317) (w 0x108a0c6c70d1ec5 0x122c0fe41998e7e 0x6a61858022833f 0x8a0d5c30f0045)))) (q (q (q (w 0x83401141ad841e 0x6ce17f80228363 0x8a0e0c3170045 0xde401141ed8632) (w 0x8361bf802283fb 0x8a107c31b0045 0xc0c011424f84c2 0x9a6180802284c3)) (q (w 0x8a133c2670045 0x22c0114087810e 0x23604680228117 0x8a040c0810045) (w 0x84c011407b80f6 0x9b61be80228427 0x8a14ac3750045 0x8f4011423b8476))) (q (q (w 0x8fe11f8022847b 0x8a122c2450045 0x84401142438486 0x85e10b80228423) (w 0x8a042c0850045 0x98c011426b84d6 0x996132802284c7 0x8a120c2410045)) (q (w 0x9d401142998706 0x9ce139802284eb 0x8a13dc27b0045 0x94c126402384ee) (w 0x8961298224849b 0xe32110c2530441 0x94c1c7427784a6 0xae6129838a8563)))))) (q (q (q (q (q (w 0x1142129c253070d 0x2cec22042bd98b6 0xaec11042cf8886 0x12ca16ec6470c96) (w 0x89c48642ff811a 0xc0e38180008603 0x7fc2378b6b0abd 0xc2e04b83bf08e6)) (q (w 0xc3e237847105fd 0xc5e33a822d1041 0x11c4331430f861e 0xc6641984750d66) (w 0x107412181fd06cd 0x116411d8b2e8637 0x7f4097841d06ce 0x2d5c068855e86a7))) (q (q (w 0x11bc2e281ef155e 0x17ec419435b8ef2 0x168404b83cb14be 0x11bc1ad801f0ace) (w 0x18bc2a2885286b7 0x20ec7b881b70372 0x168452f88331d9a 0x159c18980f30796)) (q (w 0x1de41ad81a1003e 0xc3c41f846f012e 0x2bc20d0c0731072 0x159c07985a1077e) (w 0x20fc2378097003e 0x6860d08823061e 0x11bc0d085c50acd 0x7b40fe84608343)))) (q (q (q (w 0x20ec102841d0373 0x20ea189cdbf067e 0x20fc1ff841d1c8e 0xcfe0398839061e) (w 0xd6e0e28bd32155 0x7b4429806d07b9 0x2bc41d6845f198a 0xcfc170801f03aa)) (q (w 0xd7e04b830f107e 0xeb422f831703d9 0xcfc170801f03aa 0x210404b830f107e) (w 0x280456d43638342 0x6960848e47034a 0x7b423081fd1076 0xaac326882114ea))) (q (q (w 0x7fc36e87110d16 0xd8c78d87310e66 0xcfc1af80f501da 0x11bc40e846503aa) (w 0x20fc170801f08ea 0x1cc41c8097061e 0x692155c1a11082 0xc4c41d86dd01da)) (q (w 0x11841d681fd0e5e 0x7b43208ae7188e 0x75410382050412 0x1dbc19f82e1003e) (w 0x119440e830f107e 0x21040398839012e 0x1a5c06841a58342 0x694410864d0abe))))) (q (q (q (q (w 0x168423a846f03fe 0x6963b782ab15fa 0xeb40fe8a7d1075 0x1dbc0f68c4708c2) (w 0xcfc0d2831703aa 0xc3c41f82e1003e 0x6960d08841012e 0x1f2c08389890c1d)) (q (w 0xb7c20787e70f02 0x25cc17b870d01ea 0x13841b942058bbe 0xc5c10289ef0557) (w 0x177c4b982f711d2 0x210441181a51066 0x20fc03988390342 0x119440e8097061e))) (q (q (w 0xeb43208e78840b 0xb7c41d81fd08b2 0x7b432588210412 0x25cc1ff847508de) (w 0x69441985df03aa 0xb8400f80731072 0x20fc0d08841012e 0x81418b81ff061e)) (q (w 0x2ac289401f9046 0x3b43c48783194e 0x2724035882d11e6 0xc42055c3bf0902) (w 0x1f6428982fb0b52 0x3b43c087830f16 0xefc02790a301ea 0x13e6bf82c90392)))) (q (q (q (w 0x20f40d2c6ff0631 0xc2c32588210cde 0x119400f806f1066 0x11d42378097103a) (w 0xc3c41f81a11082 0x25e6128448803f 0xd6419382d10709 0x69441941a186aa)) (q (w 0x147c2818156834b 0xbdc71f8e5f0272 0x1c342ef8dbd0c9e 0x204c4b481a0840b) (w 0x21620d0c70d080e 0x9f200ac895002a 0x19d44ab420983da 0x9c19e42df845a))) (q (q (w 0x8a09ec0f5027a 0x6541f5430b8486 0x2ae43ab894d0bae 0x31e41b8894107fe) (w 0x1be433386a900a6 0x37544b587070cd2 0xd0c44e40538936 0x4ac02f8053032b)) (q (w 0x9b414a891510fe 0x126c03d870703fa 0x4ac5bc40538486 0x126c33486f900a6) (w 0x1f9433a87070486 0x1ca029c22d12ae 0x17e1368081145a 0xdb2187c1fd05ad)))))))) (q (q (q (q (q (q (w 0x8a419982951f3e 0x2272188c707178e 0x2ae41a1894d18ae 0x46c31b43138e0e) (w 0x31d4332431784da 0x25ac44e86b31722 0x24bc0e483130726 0x847e3870712c6)) (q (w 0x253219fc91508fe 0xc5c43f833f082e 0xbc109847f061e 0x245426b8194805f) (w 0x3fc141813e832b 0xdb44a680610116 0x6540fe843b061e 0x6c419987070266))) (q (q (w 0xd0e046827a8507 0x6ac141887f04da 0x1f940178bc70622 0x250411689570cea) (w 0x21fc0ca8bc6805f 0x23404281fd052a 0x255c33a802304ea 0xbc11687e50e0e)) (q (w 0x22b40ca834a84eb 0xa52141c7071b4e 0x7b43838283032a 0x6ac130829f0662) (w 0x9b40468278832b 0x17ec19f894c8507 0x1acc2148665074a 0xc464a0887f0e0e)))) (q (q (q (w 0xa54188831312d5 0x654413808504f2 0x6ac48a828310fe 0x2504017827503da) (w 0x8b44ab86750fca 0x12cc0428c3c805f 0xbc24b8a7318f2 0x8b44ab86750fca)) (q (w 0x369c0d68f44805f 0xe4a0cac1fd04f2 0x11e07983bd008e 0xbe1218053005d) (w 0x2972029c1bb008d 0x83422d42758e0a 0x6ac130829e8623 0xcfe121827a8627))) (q (q (w 0x2d7a1afc08d0969 0x2b6a1b1c24303fa 0x1b840848d710cb2 0xdd60408ab086df) (w 0x21fa1bcc5a114bd 0x1be43a1437d8006 0x3fc1b3836d07fe 0xdfe38382430cda)) (q (w 0x23a419d802b0415 0x1ef43e583b70646 0x16d42e08dfa8707 0x3b4192833c870b) (w 0x33d41118840870f 0xccc243839e8447 0x15f44208b2d0c76 0x11fc23c877714e6))))) (q (q (q (q (w 0xe2e2a98cb70e12 0x57a1c6cb911b1d 0xecc1c68d1f0b7a 0xefc0f4818282bf) (w 0x4545e341e9875a 0x2f1a1c9c11f071f 0x420208cc1190226 0x6440ba43a1844e)) (q (w 0x91433341758326 0x44c07441918936 0x1a4c4cc859d0632 0x1d2c33289850dee) (w 0x3a635981910dfe 0x2b8a089c2130f8d 0xd120c9c639042e 0x88a18cc5611a76))) (q (q (w 0x2344d642238716 0x16ac110438b8216 0x4204121830e8443 0x652187c9450cea) (w 0x6cc114829f0662 0x90c13d82790352 0x8a623d8a64832b 0x88a1d1c2130695)) (q (w 0x88e2a98cb7045a 0x9ea02fc24300bd 0xe961b3836d1732 0xcc41b3823b053d) (w 0x9f21d9cb330852 0x2f3c0a543d98356 0xf8e32883a087bb 0x2104187821704f1)))) (q (q (q (w 0x90c136811f022a 0xb2a187c3e3128e 0x90c136891d1c0a 0x44c42043e7928e) (w 0xcac054836d022a 0x251c121826d0e0e 0x6a413d40a987c6 0x90c136830f144e)) (q (w 0x2a41f3890b128e 0x15a4071894d07c6 0x2f1c08a82e88153 0x2a4089c0770102) (w 0x251c383826d0486 0x89c4a240a987c6 0x2a605482e98cea 0x19d449680ff0715))) (q (q (w 0x1f3c3e2830f9216 0x302c4a4870d02a2 0x2514190891d048e 0x15a4071894d044e) (w 0xe2e1f180a911ee 0x1c343468c450311 0xa7a1f3c7d5106e 0x56c04f84590366)) (q (w 0x61c42083ff0216 0x1144288aeb03d2 0xf2c1c588930076 0x1cb473c85a1075a) (w 0x89c4a2894907ce 0x1c340a883211816 0x2474123890b03b6 0x15a4071894d07c6)))))) (q (q (q (q (q (w 0xc3a0f4c0a911ee 0x17944688575021a 0x25243e787c503d2 0xc846058227128a) (w 0x2474123870d02a2 0x38c4a680a911ee 0x33420f4c3e30ad2 0xedc2f28beb008a)) (q (w 0xc840f4851f0816 0x23dc3868949123a 0x15a4071894d0152 0x3a6c346818083d3) (w 0xa2638688130512 0x29b4409818d1369 0x26d2187c4070e1a 0xe2e2f2870d14da))) (q (q (w 0x28c5e380b31b25 0x5740ad829f013e 0x27e57581870306 0x2f1c05985cf1b25) (w 0x28e544815902ba 0x5fc21a84f31105 0x8405c80a3035e 0x13143dc878b039a)) (q (w 0x27c2d08e610d1a 0x110c07f810d1512 0xe2c1628c030342 0xeb41e288931e3e) (w 0x178c2f28289061e 0x27644098beb0bae 0x7a40a6890b080e 0x2a447b8227128a)))) (q (q (q (w 0x24743a5870d07c6 0x38c4a681331292 0xbc41d0409f8ad2 0x2c3a051c09f129e) (w 0xedc5fd40a98f96 0x15cc28085708167 0x85c1c783b28173 0x4204046827d0422)) (q (w 0x57613682430482 0x9b40ae811304f5 0x44e04f894f0e06 0x174c0ff808d0045) (w 0x38c4a683430532 0x23dc051890b0ad2 0xadc5e3415d8226 0x5fe03b808104ca))) (q (q (w 0x7fc2e9821307b9 0x15a4071894d04fa 0x92a0c3c0a31216 0xbd4019889302b2) (w 0x16dc1ff810d1ae6 0xefc1908a8515b6 0x5fc5e38bcf10ae 0x61c03b8081010e)) (q (w 0x8ac1948949123a 0x242c2b480e3129a 0x5b406340778146 0x4346b9821b0ada) (w 0x174c2cd8adb0b6e 0x1dc14c83bf0642 0x23dc0ae822b0652 0x4cc4a4891d0226))))) (q (w 0x38c4a680a31216 0x3fc12540778ad2 0x1e140ad8f0d15b6 0x27c4a780331126) (w 0x38c4a680a31216 0x21e11588570ad2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17047003262),(1,2072663),(2,1491011),(3,2150187977402165231815292388286483),(4,4685909894469454929945),(5,140202094542912),(6,16979828869),(7,441397847553171511),(8,19949194611137382822494212),(9,100609676443681),(10,1026901535856230416),(11,119860593524869),(12,139102583488540),(13,119860593524871),(14,119860593524883),(15,80273342496821),(17,792724804889280552),(18,17593863946245),(20,27771541841931476980144017406425353823809196572677),(22,30226355516597670351446041),(23,1135034111972311080),(24,15369732311),(25,562985690770677777),(26,139102583701558),(27,12953509940),(32,15101214877),(34,34088551882759),(35,32038969482768517775466521),(37,548888),(39,11419163618633396061733883742707852907070575812614),(40,123709957578897),(41,3911007016939516305433),(42,1416267481563032150045984118791972550156320800),(43,1144039658134233129),(44,16980123831),(45,83017289097269),(46,123708011642932),(47,69823399006939383589814312),(49,35738087759892),(50,5756068777312087449624),(53,238713322386694149),(55,314474552821496176064613228569),(57,118207298977924),(58,140202833739933),(59,8264934062675379019816),(61,9195020328),(63,1008892088639037473),(64,84121834528808),(66,9195003944),(67,20463108292785439719822325649778410158549918736432),(69,9731907624),(70,10268778536),(71,1013427576855248936),(72,562980193548083225),(75,314473646126955815360006520848),(76,270246217769164845),(77,76472306650985532246663189),(78,100615448461398),(79,1008890437694128215),(80,140754602909879),(81,1008912429671514199),(82,986394431803490436),(84,38085074315869460088864812),(85,1393940869088431678397517173148394534832701465),(86,122609976574048),(87,1008889889078911009),(89,68723436593172),(90,118209782161460),(91,105561505751093),(92,47834259382294),(93,1108003719927685270),(94,16980385985),(95,139103657705574),(97,2576128482901396048662391750434841),(98,232759023551595153349777989636),(99,1365185175439756402694),(100,127008022913160),(101,120409141018781),(102,9408969986663806894132),(103,12953198727),(104,14161658060),(105,9076667379610039926836),(107,37782510828580774923730973),(108,100615582826548),(109,8522967772538641825847),(111,314470321470447071964445335577),(112,17613609744132805676119706132193386502),(113,139103255052384),(114,7181353014),(115,10268885137),(116,631425590885584321476839022632),(119,37782510923150869070675997),(120,14352044306644888641580),(123,17114603740),(125,292764215905853465),(126,126458199318614),(133,106115288473640),(135,9224227824150620070045),(136,17114521753),(140,10268893316),(150,77380624437279532963586233),(154,311992928795593608199726792726),(155,17614339903451804111510816558892253223),(156,563017030140936269),(158,238718269719232517),(161,1040432129505206337),(162,1148524020469547165),(166,12953264180),(168,572024226576769071),(169,698236568946338024480699547666),(171,95042822815491960840291923270454037870851494013943833),(175,140202431144093),(176,68726724984883),(178,1794205),(179,4021840609816753848364),(181,238718270792998917),(183,21103644531931258745191346493158735878),(184,1139534415145648214),(185,391835709247488007),(186,1148555359436415127),(187,1026917482600996964),(188,1126023616599310493),(189,15504023716),(190,572013781216280623),(192,33551455035463848864268334),(194,126458199605381),(196,13503588686185123004494),(197,563009331411722260),(198,572025876515356719),(199,2576175538225075449395465035399212),(200,130857386958888),(201,127008962027560),(202,571997214042835696264117919784),(203,53332421566486),(204,9335047911177784369204),(205,1405117106305249999676573964665131479547158553),(206,2535563674272599466825920662413334),(207,572025879065714767),(208,38388006918205595376345110),(210,1040411787265081470),(212,106114751766568),(213,11879686184),(214,95118829854760),(216,95118829191208),(217,106114751782952),(218,2150098845719558013830939430526982),(220,9445602264933259804712),(224,106114751537192),(245,10201391128),(246,12953460776),(248,4686035980413466574877),(250,17114554525),(251,224307217989731),(252,140204712976574),(253,77076658673141387415822388),(254,106115288719400),(256,1000293939749595542457611198527),(257,102815344336948),(258,2576175536713881281385732613005337),(260,869295894159228968),(261,10773348923201055662084),(262,106115287646248),(263,11879456808),(264,125905692565544),(265,90718635196456),(266,1135024766794563636),(268,860288144343277592),(270,1148544913673683120),(271,139103523487844),(272,76775275971131501166633001),(273,123159732215904),(274,1026915284114505769),(275,1876121),(276,15369609352),(278,229),(279,1843405),(280,98530332310453589293457414),(283,10847144907794660253702),(284,15101296833),(285,100617059360808),(286,96218475716648),(287,127005338427432),(288,100616522227752),(289,127005875298344),(290,127004801294376),(291,38388006918186353922859061),(292,122106193817080500637327413),(294,819750800901324841),(295,97317987590184),(296,1876021),(297,864792845494951977),(298,2398355985748178935849),(302,252566065176379990021716885508),(303,90169349832837),(304,11879702568),(305,101716034101288),(306,91820295004200),(307,101716705206312),(308,97318524297256),(309,101716033871912),(310,101717107744808),(311,100065826603062),(312,9297843639466133823521),(313,6789194543930004275240),(314,127008492937366),(315,864792845495762985),(316,828753601908244520),(317,828759099600601128),(318,828759099466383400),(320,127008962437172),(321,824250002281013288),(323,13503588675189469765710),(325,314474552821496182661750202385),(326,981893583572369541),(328,1806001728584532012),(330,101717106917416),(331,9445804942310728138925),(332,101715093651496),(333,869295894159401012),(334,2150158270771006118239077379776518),(335,12483674284),(339,124807187726388),(341,21104029996748629407316374589932945428),(344,864792843481686057),(345,119988322846223092274110468),(347,101166076813364),(348,833265996822650921),(350,2576175533086661015109635825705004),(351,77076695566629534834950196),(352,138554371768461),(353,126456052260918),(357,38388006918186353922916405),(359,262463238002880242657853120534),(361,17114603673),(362,122060220711059),(363,869295894293446696),(365,238713322185367569),(366,8449626707035758698537),(367,16912449577),(368,563003283292266521),(370,106115557081140),(371,19948751929810361037955078),(372,123155570753577),(373,8523364120095464931460),(379,572025878663061551),(382,563003285104205849),(383,108864805740584),(384,105563384741952),(385,135801968304254),(386,16980304055),(387,86321730314292),(388,5152286701149666038394332898271368),(389,8523220017553651859496),(390,14430101657),(392,77378373754336014173110312),(393,12483698728),(394,9408879931157423513625),(395,100615582687272),(396,7748461271154372329524),(397,1040437629076815912),(404,47832447107091),(405,12282388532),(406,12550823988),(407,12013690932),(410,77077543819580861120192534),(411,119988322814681399993368580),(415,8523224525002375233576),(416,2150098845719631841347877252292612),(417,828759099600740392),(418,103366442500148),(419,101167016476724),(420,103366039732276),(421,103366442385460),(423,9335065932723589333078),(425,64986884071754269598130216),(429,1000293939749523462320833110033),(430,139101174472756),(431,114362498097192),(432,123617351006007853526097952),(433,9408879915220948369448),(435,855785096552431766),(439,3800475183379724541977),(441,32038895686787773938122796),(442,8301904129062719234088),(443,101717107744820),(444,121504558719036),(446,83571205922840),(447,69822255308792517060386856),(448,4095636603756207259692),(449,973058653721331985961728704552),(450,1013431426018902040),(451,29139474259987),(452,864792845495762997),(454,13825712261),(456,314466089639593440526574231573),(457,100615582834820),(458,833201118925619224),(459,67074706038837),(461,549493036447866899),(462,1026943325017047140),(463,119861197504711),(465,846777893941313576),(466,609122116668365387428021731368),(467,16980304029),(468,9076838540034977226887),(469,1148548762098589886),(473,9408668240540165390376),(476,153521189556928375632842383381),(480,1365185175439622160390),(483,18740379584585983353618453),(487,77077544414123640489361580),(488,307041168638452088749129302044),(489,307041168527758110209454997532),(490,1182057924753260983506807394971399410128404484),(491,1135037413527888044),(492,828757450198941736),(493,126454307004444),(495,139100905914525),(496,106115557072948),(498,981896881167261750),(500,122106193731489567057715232),(501,123709957603485),(503,139100905906228),(506,77380550641284494938177735),(508,144296838723706290810476723457673614516228),(510,38085074311363111413989420),(522,138546787024920),(523,15101100168),(524,140200686117036),(528,1843415),(532,140200551833772),(533,126459139588160),(540,144296340689155804304038070802436505927701),(541,15101075639),(547,127008693756039),(551,8522967767039405907993),(553,8032143720095996112946961548836881),(563,47832446869511),(564,869295344135118995),(565,69825095983126),(571,5839020087),(582,463922444504342535),(583,1468229558850871302),(588,436884902009765913),(590,572017632325853206),(591,8522967770889374326806),(592,1139537709519003701),(593,1040449725516660871),(597,14631444613),(600,1843419),(605,1720525),(606,1576329145255452749),(607,140751448563901),(609,135255434215631),(610,15053020595190753755202),(612,140202833731774),(614,1139548709937668268),(615,113809252466820),(618,140202833854684),(619,12282208403),(620,490925348289355796),(624,572025875709927444),(626,127008022913159),(630,51682885181459),(632,8322375767),(634,125358687707222),(639,69827377635407),(647,4021840612566875078672),(648,8412152194057900466201),(652,562985691509088288),(654,563003286043729937),(655,69825297080375),(659,110016861820443816769265708),(660,126459139293212),(661,123709823770784),(663,127007485730952),(667,140752589668557),(680,1751949738842415122),(684,15053034108739421585474),(686,9076816019291618295955),(694,562985691106353184),(701,122060220711062),(704,8522967780235223162905),(705,77078319199902630703136940),(707,68725852823612),(709,55011880739619910873260086),(710,1801492083522560018),(712,563009333559205917),(713,127008022667399),(715,119860593139845),(717,562985691240636436),(719,48854727042712330370368120658547875844),(722,140203236270263),(731,262473816915472123455556984870),(732,571995401465826033167269027893),(735,125357210992681),(739,4611978786491718869033),(741,314467601055266492132563820548),(745,562985691240636452),(755,1013431426019229760),(756,391851654649405462),(757,7932928714642998607924),(760,4686035980413466746921),(766,846777897297674292),(769,1107986675685048372),(773,7896071240446439505981),(775,563017027187785773),(777,17613609726801645568909298694829056021),(778,135802035404852),(782,2535563661880814667870792604524569),(784,15100780691),(785,103915527053364),(786,1148556458747240655),(795,101165338640517),(797,15436906723),(798,140200014716980),(799,106115556941876),(801,101167016550452),(802,140750441873565),(809,76169411045734638318485556),(811,139100905914420),(815,123709756670112),(821,140203236368577),(828,118210453504153),(831,30830818381368988665061396),(841,1135030266031128732),(847,8117504253867792375965),(849,571987392802971689),(850,124806919127092),(855,118208037281844),(856,127008022667411),(866,65965089389670053909351535265074847765),(874,140204712501300),(877,828760199649271860),(881,846779545021554828),(907,140203236540623),(908,1148557009710989532),(910,139102583783488),(913,4685909879624235933725),(914,8412544057809795465268),(916,1148515222295814196),(922,1139548157296091293),(932,9408663727593414115380),(937,8523251547150365147188),(940,15436906537),(941,1148557008100360244),(944,1153061708313116862),(949,1148513574035103796),(959,135802304004148),(960,14499438108649850052614),(961,1787965337157812228),(963,1751958533056086060),(964,1823994134176776196),(965,1842008532686258180),(967,19948751844240868136501252),(968,140204712976436),(971,123707407655065),(972,7084369467407848357941),(973,3285261),(974,101165808427024),(976,3350799),(978,3252501),(979,572010485097168925),(980,3318037),(981,103366442246196),(982,1148524020133584948),(983,562979093835259945),(984,436884902143926289),(985,16980123805),(987,3318043),(988,3350817),(991,3252517),(992,116010826104884),(994,3252519),(995,100616321048628),(996,3210012722241076428825),(997,1769972931565568044),(999,1783483730447679532),(1001,1819512527466643500),(1002,1842030525603495980),(1005,3285297),(1007,1153061709319823517),(1008,1148553159809441949),(1009,1010196854899879905402200621122),(1010,138553902006396),(1016,454893802491289620),(1017,3252551),(1018,292764215503224854),(1020,14794766178158820032578),(1021,14942340130748496445506),(1023,1787978535861379090),(1025,1837518131762454546),(1026,32039854998555396720312336),(1028,2150098845719594947859730302967830),(1029,15301369897),(1031,3252585),(1032,3318109),(1033,572024230267854903),(1035,3318111),(1038,80273342496875),(1059,15503909047),(1070,441403896880578610),(1072,140754602958993),(1079,116008745582729),(1086,71334740861516989099909253),(1105,454892702778163205),(1106,8522967767039607234585),(1110,12819341489),(1111,47833453633555),(1112,269902968640626434001976442908),(1113,33539064520742),(1114,391843405828882440),(1115,1026940575633997924),(1117,572017630178107414),(1122,1134992872366907445),(1128,69827377619015),(1140,68723436593188),(1145,2150098844208105591415721020260358),(1151,572024229798355023),(1161,572025877991931983),(1171,887309742174822532),(1172,140204712845519),(1198,140204712976567),(1202,15089828501747556081668),(1204,563017030409134125),(1206,463924093772251215),(1209,69827377741886),(1212,292763115857379348),(1213,140752589529248),(1221,2056412),(1222,34088551882774),(1223,69826370822199),(1224,127008023093384),(1226,17114833101),(1227,84122774044758),(1228,1720453),(1229,562979093835128857),(1233,1134995625105686592),(1234,140752589643936),(1236,12953575596),(1242,4095636594410358423596),(1244,1153061707843354796),(1245,67294743390343628106073905321132367893),(1250,833201119059836952),(1251,59927746158624),(1252,391835709717291015),(1253,127008023134358),(1254,436871705521192977),(1255,118210855846020),(1259,51682885427219),(1262,14765260953),(1263,125359358795872),(1264,6789090952340602093596),(1271,30240126828564),(1273,114362363879569),(1274,262470492037476332793191841836),(1278,1108012517094187174),(1279,869295895434543257),(1283,1802455),(1287,1139531663682019473),(1288,15101075613),(1290,7896039713597162946600),(1292,16980263069),(1294,13758939272),(1296,1876183),(1298,1679517),(1300,9408974489714014150812),(1305,69825498669118),(1311,1071980420332527792),(1315,824242854582845526),(1317,139102986444974),(1319,563017030140600349),(1322,572025878461554743),(1327,69827377725500),(1328,571992890495352870),(1331,8275485590898055752009130818682912),(1333,1679496),(1334,563017027993190445),(1340,436884902009708561),(1341,69827377741871),(1342,32989040255012),(1344,139102919516317),(1345,571992890495336480),(1346,34088551882790),(1347,571992890495352854),(1351,127008023134343),(1352,571992890495377446),(1355,125356540223542),(1356,140753461969069),(1357,9445868003702574022860),(1359,1153027619828400285),(1360,572010484829118496),(1361,140203236532400),(1365,184665178586136593),(1366,38387896237737305700835372),(1367,123708817023136),(1368,1013416031379726472),(1372,8523220012053610373207),(1373,77078097640791172657283238),(1379,454896551404675113),(1382,864776896871931929),(1385,1148553160883396798),(1387,247720521641435143),(1389,30240126844950),(1395,68726724976693),(1396,238708374114467845),(1397,990895282853224595),(1400,563000534983155732),(1404,1126035161940942995),(1406,17114456257),(1407,1148553160883421371),(1408,8523260544995784310824),(1410,828750302635163671),(1411,120410953105555),(1419,140754602811568),(1422,562985690770677785),(1423,140753461944496),(1426,936844940499099784),(1429,118210789040275),(1431,106115557081245),(1434,106115221364872),(1440,135254628819094),(1441,968380035106021512),(1444,101165808427141),(1445,247727118711201797),(1450,7895909108658213396501),(1452,103912372674668),(1453,1144032512986611838),(1454,423386197420032007),(1457,140203236532443),(1460,454892702778236933),(1465,8322211907),(1466,127008761372838),(1467,127008962699430),(1469,127008761110663),(1473,9371914363979785339006),(1479,9482639885311252045960),(1480,121509860581509),(1481,139103053660188),(1486,15101116552),(1487,15101288658),(1488,16980386002),(1491,138553901154345),(1494,69827377872958),(1495,127008693616775),(1496,9297978754048064987190),(1498,9298194926832661831741),(1499,824242854582878340),(1500,125354794885148),(1506,292766964148019217),(1507,9798992004),(1510,436884902143983641),(1511,1008890439305035872),(1512,77379296154583495754104856),(1513,562985690569318417),(1514,8707800048278948495422),(1516,562979092895604761),(1517,14631420108),(1519,14647012062339038109700),(1524,9408970011955728621740),(1526,34088551653395),(1530,106115690905654),(1532,391851654649405465),(1535,572017629976780822),(1537,69822679752751),(1539,8781663611061588770958),(1540,7674638256169058181253),(1541,572025875844210733),(1547,14899929223),(1548,16912310332),(1550,8389484636),(1551,15301697639),(1553,68725651243067),(1559,15503966423),(1564,562985691106377760),(1567,1139548160517324957),(1570,2576128491667288936085707345477676),(1579,15100780677),(1581,8523702366),(1589,4095641094161963606038),(1591,572024229395554336),(1592,572025876515348512),(1593,108312969494662),(1596,15503909014),(1597,1013415480079679516),(1599,1153061708849963198),(1601,572024229395554366),(1603,571992890495377430),(1606,139103053660364),(1608,15089733919008555704326),(1622,981902380337037398),(1624,125358687567913),(1627,118211594346631),(1628,114362968227976),(1633,1071978770998018190),(1635,144296838723706290810476723457673614475268),(1638,2576128490155799620174094440783916),(1643,77380661402830224773333190),(1644,563017030140698653),(1645,119688342092277903713206338),(1646,135255434059942),(1648,8523287566048020906046),(1649,1139537163991171100),(1651,563003284902903825),(1652,563003286043754525),(1658,1761413),(1659,135254360342735),(1661,13960265861),(1662,252559716987521837668862312452),(1665,126459139506230),(1668,950363987329343654),(1671,463906499438460975),(1675,1148547662855405744),(1681,563017030878896181),(1690,57430765657764013261602950),(1701,963860487056687190),(1702,101165808427143),(1703,262463237744553761983627837444),(1711,140204712665245),(1716,563003285842878496),(1717,563000535318634528),(1718,140752589668512),(1720,391858252256043033),(1724,436884902144081949),(1727,4612122903329531928601),(1728,436878302859436054),(1729,436884899660742676),(1730,1153061707239112879),(1732,4685864843627626668057),(1734,423386197419933718),(1735,1802373),(1738,262474421489161483201370275844),(1739,69825498636355),(1741,87971199107205),(1744,3468379737510098706453),(1747,8523251547150365376678),(1753,563003286044024861),(1755,391843405828792327),(1756,16846127300),(1758,4686035998007800373303),(1759,32989040254996),(1760,14430101639),(1764,16980304077),(1765,1859804),(1769,118211258417287),(1773,1876188),(1774,572013781216305199),(1776,1802387),(1779,571992890830938160),(1780,454892702778335252),(1782,7563957791726800871560),(1793,125357211312192),(1795,572025878662783005),(1797,563000534513369133),(1798,391858251249369095),(1806,262474118076930293647676858374),(1815,15503908959),(1818,119687567288493311217205314),(1819,16980386007),(1820,1648378493358686257),(1822,1076487319165960318),(1823,572025879535558743),(1826,572010485164728352),(1827,391847256133115929),(1828,12839492372788973019164),(1838,14905541226988472623148),(1839,4685909891719534927897),(1840,69827377856604),(1844,968375085223272584),(1848,4685909891719199383577),(1850,55617340012335922936791142),(1852,69827377856572),(1856,572010485164728400),(1857,454896551270432809),(1859,144296838723706290810587421937615168020501),(1866,91813382119477),(1881,3006759),(1887,119687567144360529008975916),(1888,68726725247027),(1893,1153061709118496958),(1898,140754602811564),(1902,106113677393944),(1904,855785096552431751),(1905,14905446628856175190060),(1906,17614218290707897049534109230584750124),(1909,8486204919017993150497),(1915,106113677393948),(1927,563009333223759925),(1929,77380661429847974045417676),(1936,88520953921552),(1942,6494042131851214160008),(1943,144128933447737351),(1946,95669055627419),(1948,12819292332),(1951,454899300049502253),(1958,10847144930335655264275),(1960,869294794445946934),(1965,1008906931979452512),(1976,391843406298685460),(1980,84122774044726),(1988,172884213794315999365151217887529065201710),(1990,15369609380),(1996,314473645979557527896218501152),(2002,171519926963825246001728762837231802195990),(2003,1040432131183337622),(2008,123615875086315979421130761),(2009,1040432130780610710),(2018,436871705521209361),(2019,15503843494),(2026,140752992198832),(2032,125359358738473),(2036,125354526449688),(2039,139653278580777),(2042,130857387548838),(2066,1040432681274671254),(2068,828762947488784520),(2069,2150098845719558045365482201071620),(2077,1148544913941913775),(2088,114362498097287),(2089,292749920375586836),(2102,125356539822121),(2109,139653413634174),(2112,126459139850336),(2117,126459139260440),(2119,125354795393052),(2138,16979828883),(2140,127005875118215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2727957 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c47b811b0765 0x27c4a78267049e 0x1c0c55d408785da 0x2045e781488227) (w 0x174c0ff827903a2 0x23dc01988930ed6 0x242c04f894f0226 0x15a4071894d0146)) (q (w 0x984043885705da 0x1dc0d58313041e 0x12f405c8ee48067 0x24744eb854f0b0e) (w 0x15a4071894d013e 0x242c4a48ee3102e 0xd443d480f90146 0x252410385b71dc6))) (q (q (w 0x174c01583bf0266 0x242c2b480e3129a 0x8b44a240878146 0xcec21f8087013f) (w 0x30e447b81bf0642 0xcc14c826d077e 0x1dc176820f10ae 0x38c4a680a31216)) (q (w 0x9e2019c2e90ad2 0x1ab45d64077874a 0x177c24640878812 0x38e11690808147) (w 0xf84172823b01a5 0x44e0d6802281a7 0x1f9208dc6b30321 0x8341a5415b845a)))) (q (q (q (w 0x2a645f4415d86ba 0x6a414f416d843a 0x117c39086c102ff 0x7a0c3c75f0ec2) (w 0x5e00b801d0036 0x6e4d285f917b5 0x35b42fb85ed17b5 0x6c317401d92f6)) (q (w 0xaec13e401f955e 0x6c42fe41ad856a 0x90409885ea839b 0xfbc0e64131852a) (w 0xcc49b41cd852a 0x82c3df882883d3 0x85e6f68bda8417 0xfe210dc0b712c5))) (q (q (w 0x162442e421d92f2 0x82e10585268497 0x62a058c0b117b5 0x23a20c5c0b302ce) (w 0x3d41fe87110416 0x1f6417d8ce70316 0x126422082c90706 0x82e1df81c90ada)) (q (w 0x99e2b686111c15 0x312144c68d1e1d 0xac190843904ce 0xf62133c59b0ba6) (w 0x22b413942b58362 0x8ac011427386ca 0x3ec40a042bb8652 0x42c55842e98276))))) (q (q (q (q (w 0x18045ed42f1811a 0x28a435d8d85163e 0xd743b78b1705ca 0x7a443a42f58c7e) (w 0x4960928370861f 0x69603d80850349 0x9ea1a5c6ff19ad 0x1e8a1a8c261047e)) (q (w 0xac07c83c701e2 0x3c61038007800e 0x3e63e28f4d0f05 0x81e1158b0515b5) (w 0x26e41a58313052d 0x1acc37f85fb15fe 0x27ba14bc76d16c6 0xa044a2425784ae))) (q (q (w 0xa063398675128e 0xd2e477814d10d5 0x1db4359816d1d95 0x107c48a416d8a86) (w 0xc843d743659202 0x1cc4156872c86e3 0xe0e0a68876855b 0x24321c5c3b71845)) (q (w 0xcdc3e743838706 0xbcc1e18444866f 0x10041df861c85e7 0xbbc055438f880a) (w 0x7ec03e82168157 0x12642b680aa80fb 0xf1c2e940ab8392 0x343c10e8d8283f7)))) (q (q (q (w 0x166a10bc1c90642 0x39a44e741fb83f6 0x48c04686370afe 0x1c6210ec55304da) (w 0x1c044ca8929191a 0x35e1e280d685df 0x2d2c6df83af042d 0xb8444442178392)) (q (w 0x11c47743a191ee 0x35a023c0051112 0x6ec02340d78386 0x28941cf40479112) (w 0xe84435415f82be 0x35c003859a8387 0x2b6a003c86d0ba6 0x157434943a197be))) (q (q (w 0x273c0af8561065e 0x8b467a85790c76 0xe9617785530e02 0x422c0af82e10a51) (w 0x154c380822d0af2 0x44407182ef02b6 0x4462108c2f074a 0x218a0afc38f0b8d)) (q (w 0xbbe025886d01ae 0x37b2088c6070221 0x154c25d438f83ca 0xece0468a6a874b) (w 0x15821e1c22d1fd1 0x154c24b84ad09ce 0xa2c04b43c788f2 0x2c406a409798e2)))))) (q (q (q (q (q (w 0x2f6a058c1d31bda 0x37b405880d58a6a 0x204c07240b1841e 0x40aa107c6810cfa) (w 0x1a8c2038255008a 0x2c60e980b084ab 0x3ce414f833106d5 0x9a61348f2c86d7)) (q (w 0xdaa1a9c1d506a5 0xd4c09781a90366 0x2f6a1a9c1fd0e12 0x44a1b5c5cf0b7a) (w 0xf243e74113810a 0xf765ef83d9876e 0x11fc26884910519 0x2f1a146c38d010a))) (q (q (w 0x135c65b8cf7071a 0x2f6a1f0c5530e12 0x31cc20b43e39682 0xf9e5e3808504fa) (w 0x8a47c680830441 0x8a64d4845c8443 0x9a41ef86e3053d 0x7540d4822884d3)) (q (w 0x37042674229953e 0xfb62e08bda87bf 0x2cba1f7c3bd0e45 0x7bc0c387610d82) (w 0x3e920c3c6ff0ee2 0x6520f7c1090642 0xd8c19981fd034a 0x150c03a43638e96)))) (q (q (q (w 0x84610883ce87e3 0x11621e7c39b198d 0x7a1fbc1d5165e 0x3cba00fc7790a86) (w 0x2c9459743fb838e 0x1cba204c5470196 0x103e3868a5f1162 0x104e62b84d7178d)) (q (w 0x1acc1218dcb0cc9 0x6cc597441b8e06 0x53a114ca9f0452 0x6b4368441f83ce) (w 0x1dbc0f686b30b06 0x108e046814e835b 0x283a184c42d0611 0x1afc7fa44278ba2))) (q (q (w 0x10d613687968867 0x7c221cc6a91759 0xc7c4cd41bf837e 0x21fc1138956863f) (w 0x21e41138950887b 0x22040f8886a887f 0x11262d1838a83e3 0x397c09e81971b29)) (q (w 0x177c27683210212 0x21403d8bc68897 0x4ae0958bc688a3 0x177c24e80df1b19) (w 0x1156116895881bf 0x29f222bc18d11e5 0xf06190833b0782 0x19fa22dc22d10ed))))) (q (q (q (q (w 0x38741d043918722 0xe861a680050f9e 0x83c5418c03026d 0x7246c484071522) (w 0x5545ef87b488bb 0x102c1cc85db131a 0xd3400287150a3e 0x3b40798a7d0056)) (q (w 0xc6a0aac3210676 0x55430e431b825e 0x2fe05f895e8733 0x242200cc0191139) (w 0xaca22fc9411abe 0xe2c70587cf0152 0x2f448442b38642 0x321c080825488c3))) (q (q (w 0x225c18d888884ab 0xd4e1a988fa88c7 0xda219bc0b3066d 0x11844a044658476) (w 0xcc40d9817e88c3 0x7f420e836908b2 0x5860b0833a82ff 0x250a023c04711dd)) (q (w 0x444481400b8016 0x42d45e341b391ea 0x2584088893a8663 0x11be3d9890888db) (w 0x2502238c02f1201 0x2ae2239c96b0222 0xe4448084758486 0xa1a23dc569017e)))) (q (q (q (w 0xa1e3ff858d0982 0x6264188cdb0311 0x24ec44b8353121d 0x2eb41c0897286a7) (w 0xdce27080b306e6 0x243c4858b011571 0xc7c6d34381869a 0xfdc4a388930486)) (q (w 0x10740fe82c505ee 0x19f471f8948863f 0x2b9c458838a88fb 0x1403788f68903) (w 0x3d6a241c437016e 0x25a47d989450326 0x251c72e82430542 0x2dc165806f1376))) (q (q (w 0xefc52f84e3086e 0x3624241870d1a46 0x12166cb891c8327 0x121e48b81111211) (w 0xc6e2d2831b1285 0x122649b8111129d 0x3a1a1dbc3b702a9 0x343c1fc448b8642)) (q (w 0x4444b343f98642 0xc4a6448d927a 0xd601a89008923 0x58224dc71d1229) (w 0x379a0b0c3c909b2 0xd5204cc3bb0132 0xc8420588e90772 0xee62e68c8c86ab))))))) (q (q (q (q (q (q (w 0xc8e19183b50675 0x227a1dac461126d 0x2a421d3c943074e 0x24e209bc407026e) (w 0x8a230c9590222 0x16447a449d8116 0x22c05844a59212 0x30bc6e480ac894f)) (q (w 0x243c02c88fa895b 0x1bc45bd44af92be 0x1a740898c3f178e 0x44e12182930356) (w 0x344255869b10f9 0x26e23f809b0aaa 0x125c59584510191 0x6ae00289251232))) (q (q (w 0x1f3c011840d1d29 0x27bc5ef806103fe 0xc8c5b481410276 0x254444b8eeb01e6) (w 0x2f44a3822d0f66 0x243c257832103da 0x2f6a05ec95f0356 0x372414690b507be)) (q (w 0x2f402988971502 0xe7205ec1ab12be 0xe7656d822b16ee 0x18142ff83c717b5) (w 0x2f605e83c7985e 0x55622e83af02a9 0x16e411585d719c1 0x316a22ec4071522)))) (q (q (q (w 0x2f605e895b1c5e 0x2f605e83c708d9 0x41452582c50741 0xc8c6c08b690772) (w 0x7b44488b551faa 0x8b449c87750f66 0x242449d893d0642 0x12be05e8941094a)) (q (w 0x3fc04e809b0275 0x135c66e81131f66 0x224412187070ba2 0x7240aa805311ea) (w 0x24ec49e81ab095e 0x2eba04dc0bd1282 0x18845e3811388a2 0x6ac029889118ae))) (q (q (w 0xed449b893b127a 0x1f7a04dc0bd0136 0x14c44881558ece 0x26c0058943127a) (w 0x6ac05e893b1282 0x175c1f580188137 0x42424f80f31346 0x2fc23d84910cfe)) (q (w 0x10ec01a40bd8ad2 0x11ec2488915017a 0x44c20940bd8ad2 0x14c01a801909ae) (w 0x11ec24880bd1b12 0x15a405f8b7309e2 0x9c40e0849c817b 0x61c53e849103fe))))) (q (q (q (q (w 0x4fc2ba85d703de 0xb3467e8db70092 0x2b6c1ff80190456 0x391c07a80f301da) (w 0x2dcc278867f0212 0x15a405f80bd12d6 0x44e04d8003122a 0x18e481d821102f5)) (q (w 0x90c0fe83631a12 0x2454089803506ca 0x15a405f80bd12d6 0x1242089c09b0006) (w 0x7242eb885f00a2 0x12409f8575038a 0x2b6c2028cfd1b6e 0x42472380f501da))) (q (q (w 0x2dcc02980190cfe 0xeaa028c56909e2 0xd20c3c7170d7e 0x7062b4802f805e) (w 0x90c7e3836b0835 0x44c02881c0838b 0x26c2b48003017e 0x27bc1548dbe8137)) (q (w 0x7060798ce28227 0x44c47d830512bd 0x26c1e3895f0382 0x9c6231888a8423) (w 0x31e406480851705 0x32604c846e810b 0x3cfc53e81ff1a95 0x3244a1845f0776)))) (q (q (q (w 0x128404d811316aa 0x3261908211017e 0x135c5e3809504d1 0x215404590b903a6) (w 0xa840298bc51122 0x23d425283bb050a 0x12840d580c90942 0x25610880bf0136)) (q (w 0x1242ba85d70fc1 0x2b6c48a801919fa 0x14407a80f301da 0x24bc13f867f0212) (w 0x2fc05e896b0dfe 0x2fc04a802f1282 0x30a017c09b0422 0x11b40e089ef04b2))) (q (q (w 0xd34002856912b6 0xc840b5825480a3 0x3a0a04ac34d000a 0xe7462d851f07a2) (w 0x12b407f85d71b02 0xc8463c8c2f1b92 0x26e01780510d46 0x14404d849708b9)) (q (w 0x26645ad409b805e 0x26c05ec55318f2 0x146088802f00a2 0x2e4a04dc1c10225) (w 0x30e6178a070c0a 0x14404d811301e6 0x14418288fa80a3 0x3fc6c080c280a3)))))) (q (q (q (q (q (w 0x185a04dc4ad18f2 0x1c4c3a686191c92 0x96c0fb8bcd0dce 0xc941c380dd1bd2) (w 0x4ec0a0803d02de 0xfa4408836100a6 0x26c028403d8392 0x23e402c890c80a3)) (q (w 0x165c6c0889c80b3 0x49c4a685ff178e 0x30bc5478cf701fe 0x1c142a98c790842) (w 0x5ea028c05112be 0x1fc44f7893903fe 0x26c3d98b548137 0xbc04a84a11212))) (q (q (w 0x14405f84a1127a 0x2fc25084a4812b 0x1cd2061c09500a2 0x11fc8128db907e6) (w 0x135c09f8bc701fe 0x1e2401d80670ba2 0xf41f4806b01da 0x14c44880bf0392)) (q (w 0x34201ec919127a 0x2e8411786f70986 0xac401e89370e0e 0x25447a80c3086e) (w 0x14405f84a1005e 0x26c0aa8b54807b 0x23d2033c4a11286 0x12844a1806712ba)))) (q (q (q (w 0x14405f802f007a 0xf416f802e807b 0x2b6c12b88b4805f 0x2d2c6a7403d8212) (w 0xc8c08981050202 0x140798d81037a 0x1ecc44a4051869a 0x5f4028866f121a)) (q (w 0x307c328907b0642 0x2222028c111045a 0x19bc02c4067860a 0x1460178051045a) (w 0x281c07f80bb0771 0x16638485531b02 0x19bc035c22d1271 0xc028802f012b))) (q (q (w 0x26e27880e480a3 0x26422083af07f1 0x141078407190e 0x3ec5a583a7069a) (w 0x2ee08885690392 0xc45e38cb711f1 0x19c2e8800d216a 0x2ec029866f0aa6)) (q (w 0x19c00683308063 0xc40028059196e 0x14405d809b0aa6 0xc04a400d805e) (w 0x122a006c00d005e 0xd3400283bb075e 0x122a018c3211a1e 0x110453e82a30802))))) (q (q (q (q (w 0x72410b8031088a 0xc84687834d000a 0x146278893c8063 0x251202cc0030769) (w 0x38dc07140679442 0x36017800d0ca2 0x19bc006822d043d 0x108448c400d805e)) (q (w 0xbc328815a812b 0x8ec13d400d801a 0x107426b83f708a2 0x30245e3402f83fa) (w 0x35b44bd801a8137 0xc74067809a8037 0xf1c448409b83be 0xf1c49e40bb912e))) (q (q (w 0xfc56d40c392b6 0x2cc1d0833717be 0x19da064cdbf07b2 0xf64064880f1146) (w 0xc8427081ab0186 0x3438681511b7e 0x23d40fe82288193 0x33e05d83c71212)) (q (w 0x23d4017c1ed005d 0x2ec1e3890901bb 0x3417080c906a6 0x3ee13888908193) (w 0x56409385ff035d 0xa3442d8073094e 0x1024253407396ea 0x1cc48488550116)))) (q (q (q (w 0x2ec14386e70c66 0x8ac01f813f036e 0xfec41783ff15b6 0x1f3c01d8045020a) (w 0x30c1d087cb0522 0x302c19080ed05c2 0x3d43868151076e 0x1dea01dc00d0192)) (q (w 0x3ec06783c701ba 0x1834393803b06a6 0xee3a5800d05c2 0x2a82039c0b30555) (w 0x2ee2ef88d11b42 0x2ec0c0844902ad 0x38fc4b9813900e6 0x11f41c885df05ee))) (q (q (w 0x1c34306803b1b2e 0x365c0d5403b801a 0xec21b80b700de 0x444448403b801a) (w 0xf1c00540c3913e 0xe82064c03b08da 0xd8a054c0a9008a 0xd0409f40cf845a)) (q (w 0x9f40308d7f1696 0x12640ff82ed0546 0x10dc1a685d30712 0x3760e4800d077e) (w 0x21207dc1c51285 0x3740d980fb0222 0x11b424680c30192 0xec00682e10356)))))))) (q (q (q (q (q (q (q (w 0x184460e82b2810b 0x33f46db8b5d027e 0x3d40768adb059a 0x19fc23b8e470212) (w 0x1dbc11440c98642 0x243c47d896103fa 0x37606482e1112e 0x227c0e180cf1115)) (q (w 0x61c3358bda81f7 0x240c477842503ea 0x40fe82788203 0x135c22881c5122e) (w 0x32407d81010486 0x21406e860d05c2 0xf52064c00d0076 0x11dc5a5840101da))) (q (q (w 0x2dc6bf83bf0cfe 0x3760e4856d086e 0x129c08383fb10b5 0x25840fa820b009e) (w 0x2dc1708925112e 0x15b41df8499086e 0x8a027c0dd0392 0x240c12184d708a2)) (q (w 0x106c0e14023913e 0xe2c2d0804f0046 0xff447481ff0c1a 0x7242b68d7f0592) (w 0xefc24c82ed01ba 0x2140648437016e 0x3ee00682e10076 0x4060c381f517b5)))) (q (q (q (w 0x13c01180fb144a 0x3741fe88e903fe 0x15b41ff82c905da 0x7246bf80b70932) (w 0x2140648437077e 0x8e00682e10076 0x145a58bdf0275 0x151c04d403b869a)) (q (w 0x243400a8859112a 0x19bc027c22d002b 0x1f3c01d8085838e 0xd3400282e10916) (w 0xedc605832102fa 0x2bac60b881c8077 0x16841d685d71b1e 0x306462d889903aa))) (q (q (w 0xec49e80b7183a 0x115201dc2e10e4e 0xec00581110cde 0xf8401789088077) (w 0xb84116908f152e 0xee00680230076 0x1bc44683e11231 0x2dc170860d0906)) (q (w 0x19bc230409b886e 0x376337820a8193 0x10dc05b80310136 0xee011800d0076) (w 0x13141ec85a314bd 0x1cc07a8c910f06 0x13b44b981390896 0x11f417b85df00de))))) (q (q (q (q (w 0x1c340518d9711fe 0x1e0c3f4406f8c1a 0x1a04147839b0822 0x16a414e8f7080e7) (w 0x66c15985dd0c22 0xdbc723847700e6 0x8d4190813d032e 0x1bc0848adb0466)) (q (w 0x28e2d487e280e7 0x9c2878ec10679 0x339c262402780d2 0x9e01389650f1e) (w 0xb8405182e9009d 0x1494173833c81f7 0x17744b686190dca 0x186c2ec80268227))) (q (q (w 0x44c33780fb0c2e 0x50409d81070206 0x9e1708161010a 0x3d4648896507f5) (w 0x3ec0518a6681f7 0xb8402780fb99ce 0x13a013c66f004e 0x9c2ee86190a4a)) (q (w 0xb8404282e10cde 0x2414017888c804f 0x341708027000a 0x3cd2013c0230076) (w 0x116411d81830352 0xeb438181d502fe 0x22645fa81fd0b42 0x307460c88fd12ce)))) (q (q (q (w 0xb843938027016e 0x8c01d807300de 0xc406e4027801a 0x1bc0138437016e) (w 0x8e00680230076 0x242200dc1e30035 0x24da013c937011e 0x2f6a018c947078e)) (q (w 0x14ac4c580d102f2 0xc201dc5c5045e 0x13e01180270842 0x1944013842101c5) (w 0x23da013c023009e 0x251c485894f019e 0x23dc0f6831e809f 0x3d446b640739216))) (q (q (w 0x1562042c43b0ef2 0x213c52f8e7905d2 0x6dc63d81e10796 0x2c047e385e70c52) (w 0x150c042890f120a 0x29ec2eb85e500e6 0x7a039c67f06e6 0x245a042c43b1ea2)) (q (w 0x13c042890f052e 0x222a027c67f00e6 0x32a039cc7b0076 0x25145ed868d16b2) (w 0x251c449822d1f8e 0x7c445408f89b6 0x4fc0db808f07d6 0x31142eb822b007e)))))) (q (q (q (q (q (w 0x10342e58adb1c3a 0x391c0848c0b0816 0x13c07980f508ee 0x224c01788f6811f) (w 0x214039402f9216 0x3040e7402f805e 0x1f6c3dc809305f2 0x16c440a88190f36)) (q (w 0x1cbc24084e309fa 0x15d430781ef0152 0x12409f85890dba 0xfc02182b31c1a) (w 0x23c56d82cd19fa 0xc8423b8e470212 0x3d407980ed005e 0x9c011800d009e))) (q (q (w 0x102c09e83ce807f 0x4241b78ddd1816 0x1c3419084771c8e 0x12632880e28087) (w 0x194411680850855 0x36fa021c0430092 0x1202024c16103de 0x206420885b10972)) (q (w 0x1243c08c910fce 0x8d411982b30496 0xdbc048813d15b6 0xc8423b8e470212) (w 0x21407b89168093 0xf2c57885a101c6 0x3bdc3b781b8809f 0x242c4a788f717ea)))) (q (q (q (w 0x245c03a888a80e7 0x13c03980850a86 0x13e02180490ca2 0x12402780f3005d) (w 0x34013803f0086 0x78c00f40278046 0x9c4888949005f 0x7b451f40278046)) (q (w 0x15bc083848e807f 0x13042f1854d08d6 0xea024c5b10087 0x26ec100403b83ae) (w 0xec44688950596 0x1c3421b80b71bb6 0x297c73c84e30b42 0x2064024404f877e))) (q (q (w 0x18c0b087d50fee 0x63421b80b7009e 0xefc52f8e7909c6 0x1b944898aac8093) (w 0x64c0b0833b188a 0x2dc48e82cb0806 0x138c0c6870d086e 0x1ce1df8a5f1cf2)) (q (w 0x7fc0a080610615 0x6ec02382ed124a 0x3cc58e805317b2 0x3624039804902d2) (w 0x24ca023c437016e 0xa5c44b40499546 0x5b2039c03b113e 0x124492407587fe))))) (q (q (q (q (w 0x1cc58e805305da 0x2ba024c437016e 0x3cfc07683d5094e 0x166c20081f5027a) (w 0x23dc1908e470212 0x8b44498945038a 0x251c48e894f00a6 0x2dc1df80470092)) (q (w 0x340118027086e 0x376c01d908e808f 0xefc52f80498b42 0x19bc0b3407381e6) (w 0x138c043806302c2 0x18e1df8a5f1cf2 0x16141ad84a710ad 0x224c48e840f1376))) (q (q (w 0x138c03180f300e6 0xefc52f8e79033e 0x1352031c437016e 0x17ec039cbdb0b6a) (w 0x8b401d889f0c4a 0x19bc0164085845e 0x18c0718727010a 0x9c01180470ca2)) (q (w 0xec5aa402d801a 0xc2023c02d0842 0x11c49b80670cde 0x2242018c02d0046) (w 0xfb2023c4210076 0x39402940638b6a 0x25402383bf1b7e 0x340138031005a)))) (q (q (q (w 0x166c1f088f6808f 0x247449b80531126 0x9c01180471292 0x8e018802d001a) (w 0x8b426a862500c5 0x108433a806a804f 0x1b141ec402d8046 0x14c1f088928063)) (q (w 0x120c04d891d126e 0x23e2023c20f02be 0x32c433a8759108e 0xf745634063845a) (w 0x19e190816b033a 0x27341cc83b70061 0xe5c0338015128a 0x302c35180910e1a))) (q (q (w 0xc433a89528063 0xc60238063045a 0x8a023c22d1fc1 0xb6006802d0062) (w 0x2432018c3bf08ad 0x18e11688f90876 0x13a033c1610315 0x14c27180670092)) (q (w 0xefc52f8d23031a 0x1834386867500c6 0x19d411689208093 0x302c2058612809f) (w 0x124723803d0d46 0x168411c4049809e 0x12602480b7183a 0xc60b981610061))))))) (q (q (q (q (q (q (w 0x3401180490059 0xbdc03783728093 0xf40188675013e 0x1fcc021403188fa) (w 0x2ec09c81890302 0xbdc71f85df00de 0x11f401880470e1a 0x340168049090a)) (q (w 0x13245ed402d8046 0x17ec05084310a6e 0x19d423040318eda 0xf60168023045a) (w 0x218444a82db10b1 0x8b44ac876d07e2 0x19d401140438cea 0xb40218022808f))) (q (q (w 0x251449080aa8087 0x3433a822d077e 0x126021803d0046 0x13e0a28721021d) (w 0x27243c1852508a5 0x71c57480ed01f6 0xb8400a806d139a 0x8b402389451242)) (q (w 0xf4011800d0092 0x13c15c40158086 0x1dbc1d688990c8a 0x30644b38591084a) (w 0x5433d8949016e 0xb4011800d0e4e 0xf1c845400d8086 0x34439800d045a)))) (q (q (q (w 0x370416a8bc6802b 0xee423f839f0c0a 0x154c50385630b76 0xb619981248047) (w 0x105c5d7847f178d 0x864016403d88a2 0x2f6a016c7070486 0x197c045852f14d6)) (q (w 0x7c40df81b71086 0xb443585430e96 0x54250887f007a 0x3b7400f402d801a) (w 0xb43108862803f 0x21d401e801f10da 0x754575402d801a 0x2f1c1e085a1075a))) (q (q (w 0x1e2427f80211d02 0x147c124886d136a 0x36f44eb8c0b16ba 0x64423a886b0642) (w 0xbdc71f87550d52 0xb42ef8a4f10c6 0x194443d804b0e1a 0x3400a84a110fe)) (q (w 0xd8c0e282ee8043 0xa5c43a822d10fe 0xb600a800d0942 0x12c4368f3f000d) (w 0x1e190800d10f6 0x19ac765871f17a1 0x1c3b781ed084a 0xa5c43a802d10d6))))) (q (q (q (q (w 0x21fc010888108b6 0x3400a86510942 0x21e400681ea800f 0x341e1800d000e) (w 0x1dc18b8a46800f 0x90c383826d011a 0x24ea00ac007001b 0x54010c9470842)) (q (w 0x2d8c1238942802b 0x2e74484849317b6 0x12c0f488f505e2 0xecc04680150266) (w 0x2b4617402d800e 0x5c401689408087 0x541d9804303d2 0x2f6a00ac021000e))) (q (q (w 0xf42498557173e 0x1c0468b9d0766 0x8600a80070066 0xea2016c149000d) (w 0x10d40194043848a 0x1e62023c007002a 0x1c024c1dd0232 0x15a40108185086e)) (q (w 0x1c04680150066 0x4640164047808e 0x243c0f9810b06ea 0x540198021008e) (w 0x3447a4015800e 0x11fc175400d800e 0x23424b859305fe 0x36003800d0043)))) (q (q (q (w 0x9b4091805f0295 0x72c426402d89ca 0x7d41ff84a70882 0x35c44483b30202) (w 0x12c4818035077e 0x194400a85690266 0x2312023c007001a 0x363c21984451722)) (q (w 0x6dc5db800105da 0x40a403b828304f6 0x11c13682430e0e 0x1c046800d0006) (w 0x7447bc8798808f 0x381c2d088891b1e 0x11d401a83bf14be 0x1c0068569008e))) (q (q (w 0x3621b8651002a 0x1c09980ef04cd 0x174c077859b01e2 0x11e00a80070266) (w 0x4cc19c80c70675 0x109c42a404f800e 0x175c13a89410032 0xb4422187570396)) (q (w 0xebc09b82c5058e 0x2984022820f009e 0x263407f83ef0132 0x101c1908651002a) (w 0x4cc0258247001a 0x660068651000e 0x35e2022c1f91285 0x541de804507fe)))))) (q (q (q (q (q (w 0x11600380210ca2 0x250c02281550185 0x5a022c0070042 0x2a141ff818715a6) (w 0x3430680e90456 0x1c35983b30dfe 0x250c328801502d2 0x1160038021008a)) (q (w 0x68c0d384931985 0x7440fa8799195a 0x30c35980070202 0x10dc4a183b3008a) (w 0x1c010800d069a 0x16dc11580e8808b 0x10f43068169077a 0x11c4b580070266))) (q (q (w 0x194400a84370436 0x14e0228003001a 0x7441ff805b0f31 0x14c44e8a250202) (w 0xc10d804712d6 0xd3421b8651008a 0x64022c007001a 0x34022840701b6)) (q (w 0x2a006c651002a 0x6600680070042 0x1163d287c50b3d 0x13e190810d009d) (w 0xac00381330189 0x14e190833b0672 0x38d420885a90715 0x263456d82cd00a6)))) (q (q (q (w 0xac02287e9009e 0x12c19c833b1832 0x3bc19080070266 0x3fc3cc402b802a) (w 0x222c09a81d1008b 0x1c190834d1222 0xac1e4801501de 0x413e404f8006)) (q (w 0x278202dc1ed035a 0xc84003813501fe 0x17c20f889880bf 0xac1e4804f0216) (w 0x234001801501de 0x42c02d402b800e 0x89c046802b122a 0x194400380190006))) (q (q (w 0x10a469a4019801a 0x1dc1578115023e 0x23bc37f827b04f2 0x4cc4e289171602) (w 0x89c046805b011a 0x4cc0068019138a 0x121a027c003000e 0x6402781b30636)) (q (w 0x1146c64019801a 0x302c4458e1d03a2 0x1c48a80ef05ee 0xc845ae834d0006) (w 0x542ef851f18b6 0x42c0ed8422808b 0x640068007008a 0xc5c5db40458ca2))))) (q (q (q (q (w 0x23bc383808d00ee 0x3402289c51602 0x1e72027c0070266 0x222428e8ce9036e) (w 0x89c0468195083e 0x194400a80190bbe 0x4cc0068045138a 0x114238804f000e)) (q (w 0x8448440158006 0x6600a800d000e 0x5404089970291 0x9ea010c0070216) (w 0x1c0858021040e 0x640ed801903da 0xb44774019800e 0x90c4ff40219212))) (q (q (w 0x8409989c511ea 0x1c00680150032 0x8409989c50cf2 0x1c00680150032) (w 0x47418683e2801b 0x1fec0518288802b 0x3b8c2ee85d90faa 0xefc0fd80530802)) (q (w 0x12c68782671e7e 0x3bc19080070266 0x243c4ad80468033 0x10aa010c00d12be) (w 0x64003802d844e 0xc010800d0436 0x18942f688b68033 0x41ec33780270766)))) (q (q (q (w 0x89c006801903d2 0x56c0018021000e 0x257a00cc003001a 0xae001800d0056) (w 0x7a2022c0ef211d 0x11e00c800705e2 0xac023804502b5 0x6421b810b083e)) (q (w 0x234113800d0006 0x3242364019800e 0x3400382270032 0x6145db814a8033) (w 0x116136802b811a 0x3402282c3000d 0x54a00cc0070032 0x23fc0c782bd0f6e))) (q (q (w 0x275c029851f0492 0x4cc02580211816 0x1c343aa8e3f000e 0x86c09c8d030bbe) (w 0xc00685df149e 0x61402440218e1a 0x89c01081e9011a 0x66003800d0032)) (q (w 0x23400c810b1669 0xc006815b000e 0x9b4006802a8033 0x13d200cc0070032) (w 0x6449d8007044e 0x91c4874019801a 0x1c099804b11f6 0x89c50c88948043))))))))) (q (q (q (q (q (q (q (q (w 0x34003855302b6 0x257a015c66f0032 0xfbc015404599c6 0x6400683ef008a) (w 0x108400680e28057 0xb0a015c02b0032 0xae0158007001a 0xac003800d0059)) (q (w 0x101c32a8bac8057 0xac0068a910042 0xb400680070586 0x41ea010c00d000e) (w 0x340038021044e 0x62006c0190222 0x34003810b0cf2 0x1c2410e8006801b))) (q (q (w 0x1a006c00d0032 0x128c21f401980f2 0x19cc33a81330aa6 0x860038121001a) (w 0x52c08b8cf5178d 0x341298021000e 0x2f1c358843e8057 0x19d400381330106)) (q (w 0x84015800d0ce6 0x20c3588bc68043 0x6600c8dd28057 0x3400382210eb1) (w 0xb40158990805b 0x1c2408880150032 0x29200cc021000e 0x28941c68bdb01ce)))) (q (q (q (w 0x8e6e480228043 0x6bc5a1844d0259 0x2f1c16e81630952 0x17fc6cd8c170af6) (w 0x88400a8bdb0dd6 0x76c08e8111001a 0x1d64003830d0032 0x21bc50e4019801a)) (q (w 0x1ac424b89cb002a 0x1c08e80190e0a 0x4cc1aa80b28033 0x89c4ac402b800e) (w 0x116113821e805b 0x11a46a68b49178d 0x1a023c1e706f6 0x3433a8019008a))) (q (q (w 0x1c1138938808b 0x12600686750032 0xc044da84f90041 0x91c1b8802b01fe) (w 0x1d64339804b093e 0x225417b8e3f0bbe 0x11421e80491c0e 0x19d412880070266)) (q (w 0x50c1804021801a 0x2254010826f008e 0x19d4022843d1c0e 0x9443ac80070266) (w 0x3c843ce4021801a 0xefc06b825314f2 0x11421e804b086e 0x3433a80070266))))) (q (q (q (q (w 0x2bf463f80168057 0xc043b7866b084a 0x8401686ff0056 0x9443ac80070cea) (w 0x249c0a34017801a 0x151c4f981e508fe 0x29e444a88590112 0x169418083bf01ae)) (q (w 0x1d64010802d002e 0x11421e804b04a2 0x1c099800d0cea 0x863b68f12802f) (w 0xb42f8801f0601 0x1d642a1822f0042 0x19d4022843d04a2 0x5c0f48133001a))) (q (q (w 0x1d6200fc0070032 0x10ec18082510286 0x5c0f4801f04de 0x1c0998045087a) (w 0x1e00686750032 0x36f4436400d82ba 0x66003805c802f 0x35200fc007060d)) (q (w 0x2f1c03882bf071e 0x1ca403e8119003e 0x7e00381f503a2 0x2f32010c20d0535) (w 0x7245368c83012e 0x1c341a68005080e 0x8600380208057 0xd3400280df0409)))) (q (q (q (w 0x2f4c3c7402d8212 0x3ac6db87890fa6 0x4fc01285190fea 0xada022c1bb20a6) (w 0x2e41184047800e 0x1e0c2a78329115e 0x4241a680050fe6 0x183423e802c8093)) (q (w 0x225c01d8946805b 0x14e00380b4809f 0x16e2d789c702cd 0xdaa02ec4210445) (w 0x154c2b086af07be 0x2f4c4fa405f800e 0x21cc0a6890880c7 0x36f41be4067800e))) (q (q (w 0x301c30f86d680d7 0x3f1c12682e305b2 0x1ad429884470926 0x1be003834680db) (w 0xd22038c0070689 0x1c1974077800e 0x1f6003832a80f3 0xd72041c0070659)) (q (w 0x1c1ca4085800e 0x2260038a14810f 0x180a047c0070bf9 0x1c3114091800e) (w 0x25600382e48127 0x190a04bc0070c79 0x1c3294099800e 0x27e00386568137)))))) (q (q (q (q (q (w 0x1aba050c0070d49 0x1c06640a3800e 0x2a600386d4814b 0x42055c00707a5) (w 0x1c2884011800e 0x2ce00386da815f 0x1ca205ac0070e49 0x1c3a440b7800e)) (q (w 0x30600387528177 0x1daa062c0070eb5 0x1c3bf40c7800e 0x32e00387aa8193) (w 0x1f02066c0070f59 0x1c3e340cf800e 0x36e003841481ab 0xda06ec0070429))) (q (q (w 0x1c1bb4037800e 0x38e003863e81bf 0x80a073c0070f21 0x1c0cc40e9800e) (w 0x3be003861481db 0xa62078c0070299 0x1c10640f3800e 0x3de00382a681eb)) (q (w 0x4a07dc0070425 0x1c14a4013800e 0x36600380d88207 0xe8a083c0070361) (w 0x1c188410b800e 0x43e00382f4821b 0xad2089c0070399 0x1c18c4115800e)))) (q (q (q (w 0x47e0038130822f 0xe0a069c00701a5 0x1c1a54121800e 0x1e00382808247) (w 0x4965a481190291 0x1222093c083053d 0x2f6a019c8750066 0x305c5e3412d8986)) (q (w 0x29542eb813199ea 0x336407988630146 0x225a051c0db0e1a 0x154c67a89cb00be) (w 0x28c13b8673023a 0x8c06d870d19b2 0x5437780b48147 0x5611683a5023a))) (q (q (w 0x218c02fccf500bd 0x8c06d870d19b2 0x3ca051c0a3002a 0x21ac00ac0150cea) (w 0x28e11680a311f2 0x21cc49c86750111 0x3ec12f4089845a 0x7440ec8119014e)) (q (w 0xecc092814b022a 0x22433a80a7811a 0x8b405188731272 0x242400a886c8113) (w 0x2261168089121a 0xb3c07f8c7902b5 0x724057820f0056 0x28e011822d080e))))) (q (q (q (q (w 0x6d417d80690281 0x1e1c0828bdf0fae 0xa941d888090f9e 0x2a0c2208c03041e) (w 0x35c4804069880e 0x1402f80231112 0x28e04480050146 0x1e843c580290ff1)) (q (w 0x1544401858d0fae 0xa611681c9015e 0x18d411b8eb31c71 0x147c6378029001e) (w 0x2ac38a88b3131e 0x300c5198105054a 0x1a4167844117da 0x24f4203802b179a))) (q (q (w 0x72405188f51272 0x8b40448005015e 0xa602f888a801f 0x33345d686a90d9d) (w 0x3984291868b0d1a 0x16b43d382fd055a 0x24543868c6f0052 0x243448880230ef6)) (q (w 0x2b32014c22d0e96 0x23bc484802900be 0x3e0028089001e 0x5611680151289) (w 0x26d2014c0231299 0x29545d685070cde 0x300c152802918e2 0x251420384430882)))) (q (q (q (w 0x17c03f4029845a 0x24dc48580150052 0x242007c00f11ee 0x19d438480158206) (w 0x8b4029812f10ee 0xa405780148053 0x56116812f0e12 0x3a014c0fb00dd)) (q (w 0x1c1c07e4015802a 0x24e418b8a470122 0x24e433a822d01be 0x27c038402b845a) (w 0x44c79c83670476 0xc22034c10300fa 0x2cc42a845103a6 0x31bc448828b09ae))) (q (q (w 0x1a44a0870d01ae 0x2bc0818029013a 0x5448c802b10e6 0xd34072807d0e96) (w 0x56116800f0026 0xa45e381290121 0x1c2403e8103023e 0x5402e89368057)) (q (w 0x2bc4364015801e 0x242c48480530056 0x3e116800f002a 0x38c0ea89a908b1) (w 0x8f44fe908a802b 0x3dc5e38083053e 0x3ec06580710192 0x3c401080e3020e))))))) (q (q (q (q (q (q (w 0xb5a029c22d01ea 0x1dd4086405d81ea 0x26a2034c08503da 0x360068069020e) (w 0x1a6065810b178d 0x422a03fc02301b5 0x1e45834083951e 0x2265e380858d26)) (q (w 0x34c038409d8aa6 0x1c607a807d0e12 0x154c67a80830139 0x14c03f822d0e4e) (w 0x148c65c405381e2 0x18142ff861917b6 0x11444e781310bae 0x22740de808519ea))) (q (q (w 0x1fe2a9802300be 0x8408381ed0029 0x3c03f8052802b 0x5607a80148043) (w 0x8b444a8a8f07b5 0x2f1c03c811680ff 0x33d402f807f0107 0x17e07a85530e1a)) (q (w 0x137c66681ed17a9 0x19ec34582fd0a46 0x39842ed85e1079a 0x14386861714be) (w 0x1fe2d681bd00e2 0x2241168a8f1a05 0x1fc2a9872719ea 0x84038801500be)))) (q (q (q (w 0x2b2010c00f00a6 0x20c03d8c1714d6 0x2534386855319ea 0x3c07a8021001a) (w 0x14e33a81208043 0x8b40078437015e 0x8b40108fe10042 0x1ec122805c8043)) (q (w 0x1b4c666843880bb 0xab40f6868b0d1a 0x31bc3d385230e5a 0x22440de82fd0b5a) (w 0x24644a080150e1a 0x24e449b80af127a 0x3c21b802100ce 0x24dc057800d045a))) (q (q (w 0x3c21b802100ce 0xdc47a405f845a 0x3e007802100be 0x86079806b010d) (w 0x37840688495178d 0xecc6c7835f0ac2 0x19e1fa8bda80bf 0x1ae007800301b5)) (q (w 0xd4408a81270165 0x1ac053801680e3 0x126a00bc00f0042 0x5c01685691ce2) (w 0x9841a14017801e 0x8603e80b30476 0x21dc11680f311f2 0x177c6d9866f112a))))) (q (q (q (q (w 0x234038407f845a 0x3cc01080f311f6 0x90c04d8da68043 0x84444889700fa) (w 0x3cc2ef8db30e4e 0x40c10c83688043 0x21ac121870700fa 0x8603f802110f2)) (q (w 0xc5c0468bb701b1 0x1ac010886d11de 0xd9a010c017001e 0x1ae081823b085a) (w 0x1fe328800302b5 0x20e08182411dc1 0x40c03f837f017d 0x1fe2ef8569006a))) (q (q (w 0x8ec120809f00d1 0x5c03f40858206 0x25a47cc407f801e 0x23bc47c81c90cde) (w 0x226116870d0bbe 0x186414585a31009 0x121423e8c6f0012 0x3c2ef81c90272)) (q (w 0x8b470140098e1a 0x224004800f0702 0x1fc0078021002e 0x1dc14982248013) (w 0x5e82880ed049a 0xee47e384930a5a 0x1bb437785611332 0x11e40964021845a)))) (q (q (q (w 0x15842b386f70aaa 0x1be467d801680ff 0x3f1c24984c30a5a 0x8b4010807f0772) (w 0x3c00182de802f 0x1fe00189148043 0x2ab2010c0210011 0x25a40b28a2507ca)) (q (w 0x1c342ef88f90cde 0x152044c22d1b7a 0x1c3409c82f705e6 0x2242c540558bbe) (w 0x36f423e80550026 0x16fc025800f0bbe 0x22611680210012 0x3c242847d00a9))) (q (q (w 0x2404485bf0392 0x892004c22d0042 0x3406e40218132 0x2e9a006c00f0ad2) (w 0x177c084849f0006 0xd202ac0f106fa 0x15a40068055006e 0x192006c00f0012)) (q (w 0x25472283510116 0x16b4845805d00d2 0x3c407a801510c6 0x34007802d045a) (w 0xdc09140558012 0x16b47224065886e 0x5401b8889037a 0x3c004805500ca)))))) (q (q (q (q (q (w 0x10dc0294055801a 0x8b402a800900a7 0x36006800f005a 0x154116803720d9) (w 0x255a004c009001a 0x3a006c22d043e 0x682016c0090922 0x101c45d85e918d6)) (q (w 0xc3c4a280558212 0x3c004890b0ad2 0x67c4a34065845a 0x169c1ff89f50182) (w 0x297c220818d0b5e 0x1ac0598893078a 0x247408180291eb6 0x251438689691292))) (q (q (w 0xb40098c7100fa 0x8b400780091216 0xb403288f7000e 0x244ef40658012) (w 0x16bc7c44089845a 0x24744a28a5f1cf2 0x8b400780091292 0xeb402e80688117)) (q (w 0x127c4c7840d0116 0x2244a38581089e 0x19407a80151126 0x15a4187802d0212) (w 0x122007c009001e 0x560848ad7004a 0x244a28675001d 0xdc47b400f845a)))) (q (q (q (w 0x260328009001e 0x8b449c800f8842 0xb42b4800c805b 0x1960ee84228093) (w 0x8b443b800901e6 0x277403688b68113 0x8b40ee84b1045e 0x21dc1a6867312a2)) (q (w 0x1b611680090112 0x1b447c80df0f2d 0x1b6116800910ee 0xb4432d83271369) (w 0x29b41ac8a870bca 0x42452a8bf91026 0xb4036870d080e 0x16c73c402d8092))) (q (q (w 0x4c63883c514be 0x8b4024802d11f2 0x135c095806a805b 0x16e03e80290166) (w 0x1241e2818d0059 0xb401d8894805b 0x2432016c22d0012 0x8b4004802d005e)) (q (w 0xbe07980a6805b 0x3c00481711281 0x182c1bc4049869a 0x24ec01e86211bc2) (w 0xb4004866f0cea 0x126007804900d7 0x1adc02e809500d1 0x19d401f893b01ea))))) (q (q (q (q (w 0x12401685430cde 0x1d1201fc00f0012 0x369c66e84bf069e 0x40c3838243099a) (w 0x19bc33a80bf0226 0x1dcc47a807d0a86 0xfc01680091282 0xbb419f4049801e)) (q (w 0x4c09f844300c2 0xda41ff836d01fe 0x1f408187070486 0x3c035804880bb) (w 0x3c01f88f50876 0x9ac5ce400f8012 0x37841c28fc70926 0x24079908b007a))) (q (q (w 0x194004403f845a 0x3f1c12786d28093 0x2641c283d70d6a 0xf403c8de1008e) (w 0xdf484587270a86 0x2401f8049045a 0x229405f403f801e 0x2ffc1ac8bf90cb6)) (q (w 0x15a401a8109080e 0xb402a800e8093 0x2ec41bc8de080ab 0x154681803b007a) (w 0x3c00480490e4e 0x1a346664055845a 0x17942d08e61055a 0x1c34235849f1bc2)))) (q (q (q (w 0x1fc084803d089e 0x154477842b1222 0x2408180f5000a 0x8b4016803f001e) (w 0x2fc337802c80cb 0x3c2b4804900ba 0x378404183e68093 0x11142d083ff05da)) (q (w 0x16c5da8a5f0882 0x19bc02a801300ba 0x124393802d0012 0x16406e807e8027) (w 0x45a024c5690c1a 0x10ac01e80790aae 0x1c3400980090032 0x1940098049045a))) (q (q (w 0x19d401f800f0012 0x840374009805a 0x19c1af400f845a 0x2345c7805e8027) (w 0x12c411780130a86 0x9ca009c22d0a86 0x34c034401981f6 0xb607984228043)) (q (w 0xbe116802f10ed 0x216405c8ce700c5 0x440fa80b10a9e 0x9444a80611b6e) (w 0x360c3fa813f0a32 0x25640e480d71ad2 0x8b423089530212 0x17ec013403d8012)))))))) (q (q (q (q (q (q (w 0xc4ac803d128a 0xbc004822d08c2 0x23e44ac8111001a 0x9e004822d000a) (w 0xbe43981111101 0xba01ec00901e6 0x19bc013402f8012 0x2f6c30080c4804f)) (q (w 0x1d9c0548ed50772 0x291c05d403f932a 0xac04280291286 0xbc004810300fa) (w 0xbe06d800301b6 0x1265e380a515f1 0xda411d82410166 0xa410c88810e06))) (q (q (w 0x156004807d0206 0x3541c983030121 0x40c03e802900aa 0x19bc00640558012) (w 0x1192015c0270056 0x1c0c081807d085e 0x8b4004907a80b3 0x126381804880b7)) (q (w 0x124120809b06d1 0x16c38180590166 0x10dc014802b0e4e 0x40c03e86510c76) (w 0x23a013c22d004e 0x134214810704e6 0x124120836d06d2 0x40c03e80290166)))) (q (q (q (w 0x2582014c0590e06 0x244a18027017a 0x52c0218bc68057 0x284079808d1332) (w 0x402380ef019e 0x2204079802712c2 0xaec00840438012 0x9403084670626)) (q (w 0x253c0e48d83027e 0x444f803b01d2 0x1f3a008c0090212 0x114008403b97a6) (w 0xc4b5810912ce 0x240c01580430012 0x29a008c009000a 0x440888873007a))) (q (q (w 0x3f1c1b585608057 0x8fc0498076807b 0x1e42ab803d04c6 0xc4c1608d168087) (w 0x11fc25580e90072 0x10c2288bc701f6 0x7d401cc22d0236 0x218c07988790006)) (q (w 0xb2021c02701e6 0xb6013887903a2 0x155c02382650079 0xf60048071034a) (w 0x52a016c043005a 0x234052814f02ea 0x10c016889710c6 0xca016c027086e))))) (q (q (q (q (w 0x9c43c80d7052e 0x2400180db005a 0x3cc00180128087 0x4c06b80328027) (w 0xc06d802d0086 0x4401580050012 0x39c01c803c8027 0x24061802b83ea)) (q (w 0x35c01f8472805b 0x24013846d005a 0xb414b8488805b 0x9c2368011000a) (w 0xec42d402d8012 0x94253846701f2 0x72409f85190fea 0x256c44b804f03ea))) (q (q (w 0xe60848111017e 0x42418a85d70669 0xe600280390077 0xd5c372825d1ae1) (w 0x94075846719fa 0x6ec829813f0fea 0x9600281090072 0x35c220807511ed)) (q (w 0xac4448bb10376 0x9c01288fb006a 0xb40018111000a 0x152008c0130022) (w 0x42a009c22d0c76 0x8641c980810032 0x4c1218e751b4e 0x24081807d005e)))) (q (q (q (w 0x18ec01489608027 0x4c02e822d0012 0x460088437004e 0x4e12184311b4d) (w 0x11c22880f50411 0x4448b800101ea 0xec21540018012 0x8b400880870033)) (q (w 0x29c00c886c804b 0x400888ef004a 0x45420c4019845a 0x43c034810d00f6) (w 0x640f6876f01ea 0x4400081110016 0x1f400940118012 0x33401040138206))) (q (q (w 0x1c0c009863b0052 0x8b400080110206 0xc01189428003 0x247f740118012) (w 0x15a009c22d0002 0x660008009045a 0x644b08e3d1535 0x28940b28bdb0a5a)) (q (w 0x36c3bd80d7113e 0x253c07889170022 0x24116804b1102 0x66088800c8023) (w 0x24ea010c6710001 0xc0008873002e 0x6406d81110042 0x17643fd40178022)))))) (q (q (q (q (w 0x339c30b8d6b1dc6 0x168427c87b10396 0x7444ee8bdb10b2 0x22545128165003e) (w 0x243443b846101ae 0x8b4000804b12a6 0x19d400040198012 0x440198019003f)) (q (w 0x200bc0170012 0x5e00b822d00a6 0x5c116906d0001 0x47f48011012e) (w 0x4600982d3045a 0x315c13b86fb001d 0x3e0008a110082 0x8b400080111fd1))) (q (q (w 0x2bc01d87588023 0x4836822d0002 0x2ee40004017845a 0x4400b80128033) (w 0x5e11680011fc2 0x408886750019 0x11e429c869e801b 0x61c08080c706d6)) (q (w 0x1d64218807d1f4e 0x8b4000801301fe 0x216405b81768043 0x4c0108fc5003e) (w 0x7e000822d0022 0x62006c00d0025 0x5c00f800d01ae 0x8b4000880b045a)))) (q (q (q (w 0x400b80370b7e 0x400b8007045a 0x42108cb0800f 0x3847b8400d845a) (w 0x144808051113a 0x5475f40058002 0x222444c87c90a32 0x14dc03940158002)) (q (w 0x11041ff84c90bf6 0x141798015078a 0x3421080031392 0x3c3b6801d036e) (w 0x4c00880010266 0x4245554003800e 0x6c0f088ef109e 0x43b6801d036e))) (w 0x4c00880030016 0xc400480070842 0x70026 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h52 h58 h59 h60 h64 h74 h79 h81 h100 h106 h108 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2727957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R u1 Z3 1),(R u1 Z3 1)⟩,Z894,Z1554,(R u79 Z2424 79)⟩,⟨⟨Z181,Z3939,Z181,Z181⟩,(R u21 Z1045 21),(R u100 Z1754 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z515,Z4063,Z515,Z515⟩,Z1214,(R u37 Z1969 37),(R u121 Z3037 121)⟩,⟨(R Z719 u74 74),Z1432,(R Z2221 u108 108),Z3319⟩⟩,⟨⟨⟨Z35,Z3774,Z35,Z35⟩,(R Z930 u81 81),(R u79 Z1587 79),Z2470⟩,⟨⟨Z291,Z3981,Z291,Z291⟩,Z1076,Z1810,Z2796⟩,⟨⟨Z547,Z4087,Z547,Z547⟩,(R u57 Z1239 57),Z2009,(R u121 Z3144 121)⟩,⟨(R u79 Z766 79),(R u85 Z1482 85),Z2329,Z3390⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3870,(R u1 Z92 1),(R u1 Z92 1)⟩,Z970,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u52 Z2554 52)⟩,⟨⟨(R Z376 u136 136),Z4019,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1112 85),(R u37 Z1879 37),Z2850⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4131,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1325,(R u120 Z2053 120),(R Z3205 u122 122)⟩,⟨Z792,Z1514,(R u106 Z2366 106),Z3495⟩⟩,⟨⟨⟨Z141,Z3917,Z141,Z141⟩,Z1016,Z1657,Z2640⟩,⟨⟨(R u65 Z446 65),Z4041,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1166 85),(R u37 Z1910 37),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z656 79),Z4153,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1375,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3261⟩,⟨(R u79 Z812 79),Z1537,Z2390,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3694,(R u1 Z10 1),(R u1 Z10 1)⟩,Z903,Z1562,(R u79 Z2428 79)⟩,⟨⟨(R u100 Z185 100),Z3945,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1050 21),Z1765,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z522,Z4069,Z522,Z522⟩,(R u120 Z1218 120),(R u37 Z1974 37),(R u121 Z3041 121)⟩,⟨(R u79 Z751 79),(R Z1443 u124 124),(R u37 Z2281 37),Z3325⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3813,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z934 u81 81),Z1592,(R Z2483 u108 108)⟩,⟨⟨(R Z298 u69 69),Z3989,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1081 21),(R u100 Z1848 100),Z2806⟩,⟨⟨Z554,Z4091,Z554,Z554⟩,(R u57 Z1251 57),(R (R Z2034 u36 36) u56 56),Z3168⟩,⟨(R u79 Z770 79),(R u85 Z1493 85),Z2343,Z3418⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3900,(R u1 Z104 1),(R u1 Z104 1)⟩,Z980,Z1635,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z391,Z4025,Z391,Z391⟩,(R u21 Z1131 21),(R u101 Z1890 101),(R u120 Z2888 120)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4135,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,(R (R Z1339 u74 74) u122 122),(R u120 Z2057 120),(R Z3210 u122 122)⟩,⟨Z796,Z1518,Z2370,Z3505⟩⟩,⟨⟨⟨Z152,Z3923,Z152,Z152⟩,Z1021,(R u37 (R u1 Z1672 1) 37),(R Z2644 u116 116)⟩,⟨⟨(R Z455 u74 74),Z4045,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u85 Z1171 85),(R u101 Z1934 101),(R u121 Z2935 121)⟩,⟨⟨Z671,Z4161,Z671,Z671⟩,Z1389,Z2170,Z3293⟩,⟨Z816,Z1541,(R Z2406 u15 15),Z3609⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3706,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z922,(R Z1577 u15 15),Z2439⟩,⟨⟨(R Z270 u5 5),Z3951,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z1796 100),(R Z2776 u56 56)⟩,⟨⟨(R Z534 u15 15),Z4073,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1222,(R u101 Z1987 101),(R u57 Z3112 57)⟩,⟨(R u79 Z756 79),Z1447,(R u101 Z2304 101),Z3352⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,(R u79 Z1598 79),(R Z2487 u108 108)⟩,⟨⟨(R u79 Z335 79),Z4001,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1104 85),(R (R u100 Z1867 100) u116 116),(R Z2830 u56 56)⟩,⟨⟨Z558,Z4100,Z558,Z558⟩,(R u121 Z1274 121),(R u120 Z2045 120),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z774 79),Z1503,(R Z2351 u42 42),Z3425⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3904,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z988 u81 81),Z1643,Z2594⟩,⟨⟨Z401,Z4029,Z401,Z401⟩,(R u21 Z1142 21),(R u101 Z1895 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z618,Z4141,Z618,Z618⟩,Z1358,(R Z2086 u42 42),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z804 79),Z1524,(R u106 Z2374 106),Z3522⟩⟩,⟨⟨⟨Z172,Z3927,Z172,Z172⟩,Z1029,(R u101 (R u65 Z1698 65) 101),(R u52 Z2651 52)⟩,⟨⟨Z470,Z4051,Z470,Z470⟩,Z1190,(R u101 Z1939 101),(R u121 Z2939 121)⟩,⟨(R Z692 u142 142),Z1393,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3300⟩,⟨Z821,Z1545,Z2413,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3749,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,Z1583,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z287,Z3955,Z287,Z287⟩,(R u85 Z1066 85),(R u100 Z1800 100),(R u120 Z2792 120)⟩,⟨⟨(R u79 Z543 79),Z4083,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u120 Z1226 120),(R u101 Z1997 101),(R u121 Z3132 121)⟩,⟨(R u79 Z761 79),(R Z1470 u157 157),(R u101 Z2316 101),Z3375⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3854,(R Z87 u74 74),(R Z87 u74 74)⟩,Z962,Z1608,(R u121 Z2516 121)⟩,⟨⟨Z353,Z4013,Z353,Z353⟩,(R u85 Z1108 85),(R u37 Z1873 37),(R u120 Z2840 120)⟩,⟨⟨Z570,Z4125,Z570,Z570⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 (R u100 Z2049 100) 120),Z3198⟩,⟨Z788,Z1510,Z2359,Z3475⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3910,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u52 Z993 52),Z1653,Z2610⟩,⟨⟨(R u1 Z408 1),Z4035,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1156 85),(R u101 (R Z1904 u69 69) 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u79 Z645 79),Z4147,(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2102 121),Z3251⟩,⟨(R u79 Z808 79),Z1530,Z2383,Z3546⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3933,(R u100 Z176 100),(R u100 Z176 100)⟩,(R Z1039 u116 116),(R u106 (R u100 Z1749 100) 106),Z2700⟩,⟨⟨(R Z481 u42 42),Z4057,(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1204 u56 56),Z1958,(R u121 Z2943 121)⟩,⟨Z706,Z1425,(R Z2217 u108 108),(R u120 Z3310 120)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1549,(R u79 Z2417 79),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,Z897,Z1557,Z2425⟩,⟨⟨(R u100 Z182 100),Z3941,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1046 21),(R u106 Z1755 106),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z516,Z4064,Z516,Z516⟩,(R u120 Z1215 120),(R u37 Z1970 37),(R u121 Z3038 121)⟩,⟨(R Z720 u74 74),Z1434,Z2222,Z3321⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3795,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z931 u81 81),Z1588,Z2476⟩,⟨⟨Z293,Z3983,Z293,Z293⟩,(R u21 Z1077 21),Z1811,Z2797⟩,⟨⟨Z548,Z4088,Z548,Z548⟩,(R u57 Z1242 57),Z2011,(R u121 Z3150 121)⟩,⟨(R u79 Z767 79),(R u85 Z1487 85),Z2332,Z3412⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3895,(R u1 Z100 1),(R u1 Z100 1)⟩,Z971,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R Z377 u136 136),Z4020,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1128,(R u37 Z1882 37),Z2852⟩,⟨⟨Z608,Z4132,Z608,Z608⟩,(R Z1336 u122 122),(R u120 (R u100 Z2054 100) 120),(R Z3206 u122 122)⟩,⟨Z793,Z1515,(R u106 Z2367 106),Z3500⟩⟩,⟨⟨⟨Z146,Z3918,Z146,Z146⟩,Z1017,Z1658,(R Z2641 u116 116)⟩,⟨⟨(R u65 Z447 65),Z4042,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1167 85),(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z657 79),Z4158,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1377,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3262⟩,⟨(R u79 Z813 79),Z1538,Z2394,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3697,(R u1 Z11 1),(R u1 Z11 1)⟩,Z906,Z1566,Z2429⟩,⟨⟨(R u100 Z186 100),Z3946,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1052 21),Z1782,Z2753⟩,⟨⟨Z528,Z4070,Z528,Z528⟩,Z1219,(R Z1983 u167 167),Z3105⟩,⟨(R u79 Z753 79),(R Z1444 u124 124),(R u37 Z2284 37),Z3327⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,(R u79 Z1595 79),(R Z2484 u108 108)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3990,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1083 21),(R u100 Z1851 100),Z2823⟩,⟨⟨(R u79 Z555 79),Z4092,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u121 Z1265 121),(R u100 Z2042 100),Z3178⟩,⟨(R u79 Z771 79),Z1496,Z2344,Z3420⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3901,(R u65 Z115 65),(R u65 Z115 65)⟩,Z982,Z1637,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z392,Z4026,Z392,Z392⟩,(R u21 Z1133 21),(R u101 Z1891 101),(R u120 Z2889 120)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4136,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,(R (R Z1340 u74 74) u122 122),Z2064,Z3211⟩,⟨Z797,Z1519,Z2371,Z3517⟩⟩,⟨⟨⟨Z155,Z3924,Z155,Z155⟩,Z1023,(R u37 (R u1 Z1677 1) 37),(R Z2645 u116 116)⟩,⟨⟨Z460,Z4048,Z460,Z460⟩,Z1180,(R u101 Z1936 101),(R u121 Z2936 121)⟩,⟨⟨Z683,Z4167,Z683,Z683⟩,Z1390,Z2183,Z3294⟩,⟨Z817,Z1542,Z2409,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,(R u65 Z19 65),(R u65 Z19 65)⟩,Z923,(R Z1579 u15 15),Z2444⟩,⟨⟨(R Z272 u5 5),Z3952,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1060 85),(R u100 Z1797 100),(R Z2777 u56 56)⟩,⟨⟨(R u79 Z539 79),Z4074,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u120 Z1223 120),(R u101 Z1988 101),(R u57 Z3117 57)⟩,⟨(R u79 Z757 79),(R u21 Z1449 21),(R u101 Z2307 101),Z3353⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,Z954,(R u79 Z1599 79),Z2488⟩,⟨⟨(R u79 Z344 79),Z4003,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1105 85),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2837 120)⟩,⟨⟨Z565,Z4101,Z565,Z565⟩,(R u121 Z1277 121),Z2046,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z775 79),Z1504,(R Z2354 u42 42),Z3427⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3905,(R u65 Z125 65),(R u65 Z125 65)⟩,Z989,Z1646,(R u52 Z2600 52)⟩,⟨⟨Z403,Z4032,Z403,Z403⟩,(R u21 Z1143 21),(R u101 Z1896 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4142,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 (R u106 Z2093 106) 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z805 79),Z1525,Z2375,Z3524⟩⟩,⟨⟨⟨Z173,Z3930,Z173,Z173⟩,Z1036,(R u101 (R u65 Z1703 65) 101),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z471,Z4052,Z471,Z471⟩,Z1193,(R u101 Z1940 101),(R u121 Z2940 121)⟩,⟨(R Z693 u142 142),Z1421,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z3304 120)⟩,⟨Z822,Z1546,Z2414,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3752,(R u65 Z27 65),(R u65 Z27 65)⟩,Z927,Z1584,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z288,Z3956,Z288,Z288⟩,(R u85 Z1068 85),(R u100 Z1801 100),(R u120 Z2793 120)⟩,⟨⟨(R u79 Z544 79),Z4084,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u120 Z1227 120),(R u101 Z1998 101),(R u121 Z3137 121)⟩,⟨(R u79 Z762 79),(R u85 Z1475 85),(R u101 Z2317 101),Z3376⟩⟩,⟨⟨⟨Z88,Z3865,Z88,Z88⟩,Z967,Z1609,(R Z2537 u81 81)⟩,⟨⟨Z366,Z4015,Z366,Z366⟩,(R u85 Z1109 85),(R u37 Z1874 37),(R u120 Z2841 120)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4126,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u100 Z2050 100),Z3199⟩,⟨Z789,Z1511,(R u106 Z2361 106),Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3911,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1001,Z1654,Z2613⟩,⟨⟨(R u1 Z415 1),Z4036,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1157 85),Z1905,(R u57 Z2923 57)⟩,⟨⟨(R u79 Z647 79),Z4148,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1369,(R u121 Z2106 121),Z3258⟩,⟨(R u79 Z809 79),Z1532,Z2385,Z3548⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3934,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1040 u116 116),(R u100 Z1750 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z483 u42 42),Z4058,(R Z483 u42 42),(R Z483 u42 42)⟩,(R Z1205 u56 56),(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨Z707,Z1426,(R Z2218 u108 108),(R Z3313 u124 124)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1550,(R u79 Z2418 79),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,Z898,Z1558,(R u79 Z2426 79)⟩,⟨⟨(R u100 Z183 100),Z3943,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1048 21),(R u106 Z1756 106),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z520,Z4065,Z520,Z520⟩,Z1216,(R u37 Z1971 37),(R u121 Z3039 121)⟩,⟨(R Z722 u74 74),Z1437,Z2276,Z3322⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3810,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z932 u81 81),(R u79 Z1589 79),Z2477⟩,⟨⟨(R Z296 u69 69),Z3985,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1078 21),Z1817,Z2799⟩,⟨⟨(R u79 Z550 79),Z4089,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u57 Z1245 57),Z2020,Z3155⟩,⟨(R u79 Z768 79),(R u85 Z1488 85),Z2333,Z3415⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3896,(R u1 Z102 1),(R u1 Z102 1)⟩,Z972,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2586⟩,⟨⟨Z381,Z4021,Z381,Z381⟩,Z1129,(R u37 (R Z1888 u5 5) 37),Z2858⟩,⟨⟨(R Z612 u74 74),Z4133,(R Z612 u74 74),(R Z612 u74 74)⟩,(R (R Z1337 u74 74) u122 122),(R u100 Z2055 100),(R Z3207 u122 122)⟩,⟨Z794,Z1516,(R u106 Z2368 106),Z3501⟩⟩,⟨⟨⟨Z147,Z3920,Z147,Z147⟩,Z1018,Z1659,(R Z2642 u116 116)⟩,⟨⟨(R u65 Z449 65),Z4043,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1168 85),(R u101 Z1932 101),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z660 79),Z4159,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1384,(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3263⟩,⟨Z814,Z1539,Z2399,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3701,(R u1 Z15 1),(R u1 Z15 1)⟩,Z920,Z1571,Z2435⟩,⟨⟨(R u100 Z187 100),Z3947,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1053 21),Z1785,Z2770⟩,⟨⟨Z532,Z4071,Z532,Z532⟩,Z1220,(R u101 Z1985 101),(R u57 Z3106 57)⟩,⟨(R u79 Z754 79),(R Z1445 u124 124),(R u37 Z2287 37),Z3328⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,(R u65 Z62 65),(R u65 Z62 65)⟩,Z941,(R u79 Z1596 79),Z2485⟩,⟨⟨(R u79 Z331 79),Z3997,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1085 21),(R (R (R u100 Z1865 100) u108 108) u116 116),Z2824⟩,⟨⟨(R u79 Z556 79),Z4093,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u121 Z1268 121),(R u120 (R u100 Z2043 100) 120),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z772 79),Z1500,Z2345,Z3422⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3902,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z983 u81 81),Z1639,(R Z2592 u122 122)⟩,⟨⟨Z395,Z4027,Z395,Z395⟩,(R u21 Z1140 21),(R u101 Z1892 101),(R u120 Z2893 120)⟩,⟨⟨(R Z616 u108 108),Z4139,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1341,(R u57 Z2076 57),Z3227⟩,⟨(R Z799 u15 15),Z1520,(R u106 Z2372 106),Z3519⟩⟩,⟨⟨⟨Z158,Z3925,Z158,Z158⟩,Z1026,(R u37 (R u1 Z1678 1) 37),Z2646⟩,⟨⟨Z462,Z4049,Z462,Z462⟩,Z1182,(R u101 Z1937 101),(R u121 Z2937 121)⟩,⟨Z684,Z1391,Z2188,(R u120 Z3298 120)⟩,⟨Z818,Z1543,Z2411,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,Z1580,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z284,Z3953,Z284,Z284⟩,(R u85 Z1062 85),(R u100 Z1798 100),(R u120 Z2790 120)⟩,⟨⟨Z541,Z4077,Z541,Z541⟩,(R u120 Z1224 120),(R u101 Z1995 101),(R u57 Z3118 57)⟩,⟨(R u79 Z758 79),(R u21 Z1452 21),(R u101 Z2310 101),Z3357⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,Z956,Z1601,(R u57 Z2490 57)⟩,⟨⟨(R u79 Z346 79),Z4005,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1106 85),(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 Z2838 120)⟩,⟨⟨Z566,Z4102,Z566,Z566⟩,(R u121 Z1280 121),(R u120 Z2047 120),Z3187⟩,⟨(R u79 Z776 79),Z1506,(R u106 Z2356 106),Z3445⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3908,(R u65 Z126 65),(R u65 Z126 65)⟩,Z990,Z1647,(R u52 Z2601 52)⟩,⟨⟨Z404,Z4033,Z404,Z404⟩,(R u21 Z1144 21),(R u101 Z1898 101),(R u120 Z2909 120)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4143,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 (R u106 Z2096 106) 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z806 79),Z1527,Z2379,Z3525⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3931,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1037 u116 116),(R u101 (R u65 Z1704 65) 101),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z473,Z4055,Z473,Z473⟩,Z1196,(R u101 Z1941 101),(R u121 Z2941 121)⟩,⟨(R Z695 u142 142),Z1422,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3305 120)⟩,⟨Z829,Z1547,(R u79 Z2415 79),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3755,(R u65 Z32 65),(R u65 Z32 65)⟩,Z928,(R u79 Z1585 79),Z2463⟩,⟨⟨Z289,Z3959,Z289,Z289⟩,(R u85 Z1073 85),Z1808,(R u120 Z2794 120)⟩,⟨⟨(R u79 Z545 79),Z4085,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u120 Z1228 120),(R u101 Z1999 101),(R u121 Z3138 121)⟩,⟨(R u79 Z763 79),(R u85 Z1478 85),(R u101 Z2320 101),Z3378⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,Z968,Z1614,Z2541⟩,⟨⟨Z369,Z4017,Z369,Z369⟩,(R u85 Z1110 85),(R u37 Z1875 37),(R u120 Z2842 120)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4127,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2051 120),Z3200⟩,⟨Z790,Z1512,(R u106 Z2362 106),Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3913,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u52 Z1008 52),Z1655,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u1 Z421 1),Z4037,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1158 85),(R u37 Z1907 37),(R u57 Z2924 57)⟩,⟨⟨(R u79 Z648 79),Z4149,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1372,(R u121 Z2109 121),Z3259⟩,⟨(R u79 Z810 79),Z1533,Z2387,Z3598⟩⟩,⟨⟨⟨Z178,Z3935,Z178,Z178⟩,(R Z1041 u116 116),(R u106 (R u100 Z1752 100) 106),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z484 u42 42),Z4059,(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1206 u56 56),(R u37 Z1960 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z717,Z1428,(R Z2219 u108 108),Z3317⟩,⟨(R u21 (R u1 Z849 1) 21),Z1552,Z2420,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,Z901,Z1560,(R u79 Z2427 79)⟩,⟨⟨Z184,Z3944,Z184,Z184⟩,(R u21 Z1049 21),(R u106 Z1758 106),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z521,Z4066,Z521,Z521⟩,(R u120 Z1217 120),(R u37 Z1972 37),(R u121 Z3040 121)⟩,⟨(R Z723 u74 74),(R Z1442 u124 124),(R u37 Z2278 37),Z3323⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3811,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z933 u81 81),(R u79 Z1591 79),(R Z2482 u108 108)⟩,⟨⟨(R Z297 u69 69),Z3987,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1080 21),(R u100 Z1845 100),Z2804⟩,⟨⟨(R u79 Z551 79),Z4090,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u57 Z1248 57),Z2026,Z3158⟩,⟨(R u79 Z769 79),(R u85 Z1490 85),Z2339,Z3417⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3898,(R u1 Z103 1),(R u1 Z103 1)⟩,Z979,Z1634,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z387,Z4024,Z387,Z387⟩,(R u21 Z1130 21),(R u101 Z1889 101),(R u120 Z2887 120)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4134,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,(R (R Z1338 u74 74) u122 122),(R u120 (R u100 Z2056 100) 120),(R Z3209 u122 122)⟩,⟨Z795,Z1517,Z2369,Z3503⟩⟩,⟨⟨⟨Z149,Z3922,Z149,Z149⟩,Z1020,(R u37 (R u1 Z1666 1) 37),(R Z2643 u116 116)⟩,⟨⟨(R u65 Z450 65),Z4044,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1170 85),(R u101 Z1933 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z669 u69 69),Z4160,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1388,(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R u120 Z3292 120)⟩,⟨Z815,Z1540,(R Z2404 u15 15),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3703,(R u1 Z16 1),(R u1 Z16 1)⟩,Z921,(R Z1574 u15 15),Z2437⟩,⟨⟨Z261,Z3948,Z261,Z261⟩,(R u21 Z1057 21),(R Z1788 u36 36),Z2771⟩,⟨⟨(R Z533 u15 15),Z4072,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u120 Z1221 120),(R u101 Z1986 101),(R u57 Z3111 57)⟩,⟨(R u79 Z755 79),(R Z1446 u124 124),(R Z2299 u173 173),Z3351⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R u65 Z64 65),(R u65 Z64 65)⟩,Z944,Z1597,(R Z2486 u108 108)⟩,⟨⟨(R u79 Z334 79),Z3999,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1103 85),(R (R u100 Z1866 100) u108 108),(R Z2829 u56 56)⟩,⟨⟨(R u79 Z557 79),Z4099,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u121 Z1271 121),(R u100 Z2044 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z773 79),Z1501,Z2349,Z3424⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3903,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z985 u81 81),Z1640,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z400,Z4028,Z400,Z400⟩,(R u21 Z1141 21),(R u101 Z1894 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4140,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,Z1353,(R u57 Z2080 57),Z3231⟩,⟨(R Z801 u15 15),Z1521,(R u106 Z2373 106),Z3521⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3926,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1027,(R u101 (R u65 Z1692 65) 101),(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨Z465,Z4050,Z465,Z465⟩,Z1187,(R u101 Z1938 101),(R u121 Z2938 121)⟩,⟨Z690,Z1392,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3299 120)⟩,⟨Z819,Z1544,(R u79 Z2412 79),Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3747,(R u65 Z23 65),(R u65 Z23 65)⟩,Z925,(R u79 Z1582 79),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z286,Z3954,Z286,Z286⟩,(R u85 Z1064 85),(R u100 Z1799 100),(R u120 Z2791 120)⟩,⟨⟨Z542,Z4078,Z542,Z542⟩,Z1225,(R u101 Z1996 101),Z3129⟩,⟨(R u79 Z760 79),(R u21 Z1456 21),(R u101 Z2311 101),Z3372⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,Z959,Z1606,Z2511⟩,⟨⟨(R Z349 u69 69),Z4006,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1107 85),(R (R (R u100 Z1870 100) u108 108) u116 116),(R u120 Z2839 120)⟩,⟨⟨Z567,Z4124,Z567,Z567⟩,Z1288,(R u100 Z2048 100),Z3193⟩,⟨Z777,Z1507,Z2358,Z3447⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3909,(R u65 Z127 65),(R u65 Z127 65)⟩,Z992,Z1648,(R u52 Z2604 52)⟩,⟨⟨Z405,Z4034,Z405,Z405⟩,(R Z1154 u151 151),(R u101 Z1901 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4146,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 (R u106 Z2100 106) 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z807 79),Z1529,Z2382,Z3545⟩⟩,⟨⟨⟨Z175,Z3932,Z175,Z175⟩,(R Z1038 u116 116),Z1712,(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨⟨Z476,Z4056,Z476,Z476⟩,Z1199,Z1957,(R u121 Z2942 121)⟩,⟨Z705,Z1423,Z2214,Z3306⟩,⟨(R u21 (R u1 Z836 1) 21),Z1548,Z2416,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3756,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z929,Z1586,Z2464⟩,⟨⟨Z290,Z3960,Z290,Z290⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1809,(R u120 Z2795 120)⟩,⟨⟨Z546,Z4086,Z546,Z546⟩,Z1235,(R u101 Z2000 101),(R u121 Z3143 121)⟩,⟨(R u79 Z765 79),(R u85 Z1481 85),Z2325,Z3380⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,Z969,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u52 Z2553 52)⟩,⟨⟨(R Z375 u136 136),Z4018,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1111 85),(R u37 Z1878 37),Z2849⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4128,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2052,Z3204⟩,⟨Z791,Z1513,Z2365,Z3491⟩⟩,⟨⟨⟨Z139,Z3916,Z139,Z139⟩,(R (R Z1010 u28 28) u148 148),Z1656,Z2633⟩,⟨⟨(R u65 Z443 65),Z4040,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1159 85),(R u37 Z1908 37),(R u57 Z2925 57)⟩,⟨⟨Z651,Z4152,Z651,Z651⟩,Z1373,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3260⟩,⟨(R u79 Z811 79),Z1536,Z2388,Z3601⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3938,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1044 21),(R u106 (R u100 Z1753 100) 106),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,Z1213,(R u37 Z1961 37),(R u121 Z3036 121)⟩,⟨(R Z718 u74 74),Z1431,(R Z2220 u108 108),Z3318⟩,⟨Z883,Z1553,(R u79 Z2421 79),Z3666⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
