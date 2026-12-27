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
private def s2727957 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 16912449603) (lf 548869) (lf 548869)) (lf 828759099802157192) (lf 1679555) (lf 2023635)) (node (lf 112711552966797) (lf 12953460909) (lf 1794259) (lf 17249050849)) (node (lf 1253401) (lf 9224227824150620029082) (lf 69825364451415) (lf 3195245)) (node (lf 123708011454617) (lf 17114325175) (lf 1108012517094375590) (lf 15033172003))) (node (node (node (lf 11074117765) (lf 139653010145376) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 15906513101) (lf 8523849851)) (node (lf 7674638256168252833928) (lf 1482805) (lf 1108007568553951382) (lf 3293467)) (node (lf 120409073885339) (lf 68723570810909) (lf 140202699579599) (lf 105562780467216)) (node (lf 125905692598437) (lf 9445602264933595480224) (lf 1941613) (lf 15771959336))) (node (node (lf 11208351879) (lf 7449485359) (lf 14966989007) (lf 68727664771132)) (node (lf 12147957893) (lf 101717107957927) (lf 9224371956933029675162) (lf 3277117)) (node (lf 12819112079) (lf 139101174472861) (lf 141302345474209) (lf 10201096216)) (node (lf 56628540137479) (lf 15369543813) (lf 69826438291503) (lf 12214362166))) (node (node (lf 10268778631) (lf 35737416622097) (lf 14027448465) (lf 69827176546398)) (node (lf 10268893331) (lf 106115288703145) (lf 16980386013) (lf 3178833)) (node (lf 35736342700049) (lf 11732696719620923932718) (lf 129757741859012) (lf 13087506460)) (node (lf 26940786663461) (lf 127008023044231) (lf 15906513073) (lf 12885778496)))) (node (node (node (node (lf 1204359) (lf 123159664394326) (lf 1204359) (lf 1204359)) (lf 876603) (lf 1794255) (lf 2056371)) (node (lf 13892722831) (lf 11879653521) (lf 1810643) (lf 1157564759124213952)) (node (lf 17593863946248) (lf 68723839311931) (lf 123710025195735) (lf 3285391)) (node (lf 417827) (lf 292768064666468384) (lf 843817) (lf 16912449571))) (node (node (node (lf 1105927) (lf 138553766936676) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 8707854109071898083468) (lf 8523833403)) (node (lf 1269907) (lf 4026966052) (lf 1794139) (lf 3227943)) (node (lf 33537319477275) (lf 95509714816837451367415836) (lf 9371954918371161194702) (lf 123154966773776)) (node (lf 125906229502117) (lf 565315) (lf 16980484325) (lf 105565196386356))) (node (node (lf 13356032135) (lf 4228243471) (lf 13893165199) (lf 141304224653533)) (node (lf 1286277) (lf 7010591510958326464662) (lf 68725718605853) (lf 3309887)) (node (lf 999887088542466190) (lf 139100905906333) (lf 9445746397716005126304) (lf 125354526933016)) (node (lf 96218610196615) (lf 56630687948871) (lf 16040911055) (lf 125356540198966))) (node (node (lf 10268778629) (lf 11215841098488869093392) (lf 15101206733) (lf 9445881521099734106334)) (node (lf 12282175639) (lf 864792845495992472) (lf 139103322218653) (lf 3227987)) (node (lf 10805813401) (lf 140200686117051) (lf 129757741613220) (lf 126454307012636)) (node (lf 3288670217) (lf 114362498449544) (lf 1153052362329948336) (lf 14362001475)))) (node (node (node (node (lf 1089541) (lf 15772336214) (lf 1089541) (lf 1089541)) (lf 1925293) (lf 1053962173398220994) (lf 1126035161941164210)) (node (lf 927837190414786694) (lf 3959857203) (lf 1761367) (lf 3227907)) (node (lf 12416393353) (lf 35738221977645) (lf 140202833862871) (lf 3187075)) (node (lf 29139809902597) (lf 35738154827808) (lf 893035) (lf 105564391079976))) (node (node (node (lf 2617434119) (lf 138553901154406) (lf 2617434119) (lf 2617434119)) (lf 11611185293) (lf 7449747535) (lf 16980598971)) (node (lf 12147957907) (lf 846777897163571364) (lf 4501428942933745877018) (lf 3195179)) (node (lf 103914654638235) (lf 103916399665309) (lf 53332689952801) (lf 138548129792016)) (node (lf 1026915284316102788) (lf 1614019) (lf 16980484269) (lf 123157382692916))) (node (node (lf 22541666164743) (lf 12819243183) (lf 53331750412305) (lf 1153060609606910172)) (node (lf 1237015) (lf 9076653869361651826838) (lf 12839366271999406604316) (lf 3293511)) (node (lf 999903581216882830) (lf 35738356244535) (lf 6913040483) (lf 138548666662936)) (node (lf 127004935774343) (lf 15503843527) (lf 16040714415) (lf 138550679928886))) (node (node (lf 11342585993) (lf 11879702697) (lf 15101206673) (lf 9445881518900173848766)) (node (lf 118209782161559) (lf 4228358203) (lf 139103053652125) (lf 3293533)) (node (lf 10805780625) (lf 12953575599) (lf 56631493189671) (lf 139648446742556)) (node (lf 101716705222823) (lf 13960249480) (lf 1007699) (lf 15301640259)))) (node (node (node (node (lf 1122437) (lf 126458870415456) (lf 1122437) (lf 1122437)) (lf 1417261) (lf 6241755205) (lf 16577781975)) (node (lf 6493974569610265067656) (lf 12282405043) (lf 51682885550102) (lf 3350935)) (node (lf 1270064576834265106) (lf 68723839311917) (lf 17114603743) (lf 85771570872336)) (node (lf 88253503491431971867082756) (lf 106115557105825) (lf 1941739) (lf 123156577386536))) (node (node (node (lf 10134560903) (lf 17046683755) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488437388) (lf 7449862223) (lf 2072701)) (node (lf 1482899) (lf 34088551858214) (lf 16846151899) (lf 3326251)) (node (lf 10805797015) (lf 106115557138589) (lf 53332488618016) (lf 92369177608216)) (node (lf 30239724216359) (lf 1679557) (lf 139104127393965) (lf 15772057652))) (node (node (lf 9740061023700435124228) (lf 16040583343) (lf 1712335) (lf 1153060608667254972)) (node (lf 47830433718279) (lf 101717107974297) (lf 16980353243) (lf 3244363)) (node (lf 53328528777241) (lf 69823350956079) (lf 1876069) (lf 98966515908636)) (node (lf 819750800968704134) (lf 15503777927) (lf 16040960209) (lf 117660629778496))) (node (node (lf 86321394720901) (lf 106114751766697) (lf 6107619411) (lf 141304359002305)) (node (lf 12282159239) (lf 12685107355) (lf 69825498701915) (lf 3318163)) (node (lf 15100813457) (lf 140200551866551) (lf 135805189808295) (lf 12885426211)) (node (lf 828759099802173604) (lf 745551) (lf 679987) (lf 876611))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16913031292) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 1794253) (lf 2023603)) (node (lf 918828892453707908) (lf 11879686289) (lf 1728659) (lf 17249050817)) (node (lf 18143619768329) (lf 1548349) (lf 69825364418639) (lf 3309933)) (node (lf 8265006124671490523280) (lf 17114325167) (lf 1108016365720617126) (lf 15301640227))) (node (node (node (lf 1351813) (lf 126459138850916) (lf 1351813) (lf 1351813)) (lf 7315234853) (lf 14832738501) (lf 8389615707)) (node (lf 5570224147) (lf 32988906012708) (lf 1108003719927611542) (lf 3178789)) (node (lf 14698373275) (lf 68723570745373) (lf 14967038159) (lf 9664225296)) (node (lf 99517145063557) (lf 9445602264933327044768) (lf 68726792429645) (lf 138549740404776))) (node (node (lf 13355835527) (lf 4228243495) (lf 16040730831) (lf 68726725247036)) (node (lf 1253509) (lf 105015777091735) (lf 1810525) (lf 3211583)) (node (lf 14966546583) (lf 103915996946589) (lf 1153045214564942032) (lf 13087473688)) (node (lf 88859811084653856798556166) (lf 15369609413) (lf 13503516619794991923246) (lf 13087719478))) (node (node (lf 11342520455) (lf 35737416605737) (lf 15101206733) (lf 69827176546366)) (node (lf 100615582834835) (lf 106115288703129) (lf 15101304989) (lf 3211601)) (node (lf 53328528744465) (lf 11732696719070832541742) (lf 129757741858980) (lf 117658213859356)) (node (lf 22542605918217) (lf 8486466157489704943750) (lf 140753462198480) (lf 15772155968)))) (node (node (node (node (lf 1597575) (lf 125358687682646) (lf 1597575) (lf 1597575)) (lf 10994736881380318609442) (lf 1925327) (lf 1859795)) (node (lf 11745222791) (lf 12953460881) (lf 1728709) (lf 3162371)) (node (lf 2147688456) (lf 33539064504349) (lf 140202833862875) (lf 3309935)) (node (lf 811043) (lf 35738289143856) (lf 827433) (lf 17046683683))) (node (node (node (lf 1543577607) (lf 139653278580836) (lf 1543577607) (lf 1543577607)) (lf 11879686285) (lf 1695823) (lf 114248139091603012690067514)) (node (lf 1466515) (lf 103916265447589) (lf 6376104027) (lf 3260711)) (node (lf 270233571774644236) (lf 106115557187765) (lf 1843297) (lf 125353990062096)) (node (lf 125905692565637) (lf 581699) (lf 15906676941) (lf 12080144436))) (node (node (lf 7305658333200028598407) (lf 7449600047) (lf 16040845519) (lf 141304224653501)) (node (lf 1482909) (lf 9076653869361651925158) (lf 68725987057741) (lf 3326271)) (node (lf 999903581619568790) (lf 7084401006900703232156) (lf 1153045214564843680) (lf 126454038577176)) (node (lf 127005338443943) (lf 56630687883271) (lf 16040911023) (lf 126456051843126))) (node (node (lf 11342520453) (lf 11215908654132681342992) (lf 123709085556881) (lf 9445881521099734106302)) (node (lf 14429659287) (lf 833265998702641304) (lf 16980353229) (lf 3342675)) (node (lf 10805813393) (lf 106115691372719) (lf 1892455) (lf 10469859356)) (node (lf 216195324652584968) (lf 114362498449544) (lf 140753461969072) (lf 14362894422)))) (node (node (node (node (lf 872488965) (lf 138552827412566) (lf 872488965) (lf 872488965)) (lf 1925295) (lf 1679437) (lf 17114783975)) (node (lf 44531361882121) (lf 3557187603) (lf 51682885648454) (lf 3252619)) (node (lf 828750302635278472) (lf 35738221977629) (lf 15101321431) (lf 3219847)) (node (lf 55528894308389) (lf 106115691421857) (lf 909419) (lf 11274838056))) (node (node (node (lf 4764917767) (lf 139653412798566) (lf 4764917767) (lf 4764917767)) (lf 15906218149) (lf 6375989319) (lf 17114816731)) (node (lf 1253523) (lf 1499191) (lf 14967087323) (lf 3244331)) (node (lf 12684861595) (lf 139100906021045) (lf 53332622934096) (lf 139647641436176)) (node (lf 1026919682362613892) (lf 1630403) (lf 15906480301) (lf 125356405981236))) (node (node (lf 13745036271621) (lf 12819226791) (lf 53331750395921) (lf 1153060609606910140)) (node (lf 30238247673875) (lf 9076653868811560468630) (lf 12839492372788972978204) (lf 3342663)) (node (lf 1318945) (lf 69823350956091) (lf 106993846205060452603936802) (lf 139648178307096)) (node (lf 100617059360903) (lf 13893165191) (lf 140203773452495) (lf 139650191573046))) (node (node (lf 11342651529) (lf 106114751783057) (lf 1712273) (lf 9408965512754617893054)) (node (lf 12282159251) (lf 4094124083) (lf 9298167940976811278492) (lf 3342685)) (node (lf 12953329817) (lf 140200686117039) (lf 61029808136231) (lf 11274616867)) (node (lf 97318121824393) (lf 630851) (lf 1007667) (lf 15302418532)))) (node (node (node (node (lf 11074084997) (lf 15033262176) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 7315628109) (lf 16577781943)) (node (lf 7674566190327676371080) (lf 12550840499) (lf 122609976533143) (lf 3178761)) (node (lf 10537361555) (lf 68723839311901) (lf 140202699612375) (lf 92368640737296)) (node (lf 88255274378863047984037892) (lf 7121298999747529801888) (lf 1958123) (lf 125355600674856))) (node (node (node (lf 11208302727) (lf 17047576702) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 7449731087) (lf 68727731888189)) (node (lf 10537345157) (lf 34088551858198) (lf 14967070875) (lf 3178801)) (node (lf 12819112091) (lf 139101174472885) (lf 123710025212113) (lf 98966247473176)) (node (lf 30239321546759) (lf 15369609413) (lf 9298226494919463764140) (lf 138550545711156))) (node (node (lf 92918464454791) (lf 8781505959783715618958) (lf 14027448465) (lf 2089087)) (node (lf 47832447000599) (lf 106115288719529) (lf 14832853149) (lf 3260747)) (node (lf 35736342732817) (lf 69823216705591) (lf 7315693637) (lf 100066027552796)) (node (lf 1035923583082487942) (lf 127008023109831) (lf 16040960177) (lf 123158187999296))) (node (node (lf 95118293082253) (lf 97318390276241) (lf 5839151123) (lf 17249067233)) (node (lf 14429642887) (lf 16845873339) (lf 53332690001999) (lf 3342691)) (node (lf 15101075617) (lf 17114325179) (lf 1108016365720846534) (lf 548899)) (node (lf 792726454291169416) (lf 745539) (lf 67076786634802) (lf 1925187))))) (node (node (node (node (node (lf 1106053) (lf 17046683715) (lf 1106053) (lf 1106053)) (lf 876589) (lf 1925325) (lf 2056419)) (node (lf 9731956871) (lf 106114751733905) (lf 14698602707) (lf 141304224555201)) (node (lf 2147688470) (lf 35738222026805) (lf 12913153249393756520526) (lf 3211631)) (node (lf 303139) (lf 9371810785588751548590) (lf 9076870067985174806694) (lf 15435874339))) (node (node (node (lf 1613957) (lf 15301697636) (lf 1613957) (lf 1613957)) (lf 7315365933) (lf 15906480325) (lf 8389615675)) (node (lf 369322658980085779) (lf 4026966066) (lf 1108007568553853078) (lf 3227941)) (node (lf 981886983818403986) (lf 95507501207548606221221916) (lf 17114587351) (lf 13087408144)) (node (lf 125906229469349) (lf 9445602263833815416992) (lf 68726792429613) (lf 139649252048936))) (node (node (lf 11208417415) (lf 3154436111) (lf 14966972615) (lf 141304224768221)) (node (lf 1482905) (lf 105015642742935) (lf 68725987057755) (lf 3244351)) (node (lf 12819062927) (lf 139100905971885) (lf 1013431976714698912) (lf 117657945423896)) (node (lf 88859811120685952352403462) (lf 15369543813) (lf 13503584176538449985582) (lf 117659958689846))) (node (node (lf 9731907717) (lf 35737416605713) (lf 1712333) (lf 69827176415294)) (node (lf 118207768879251) (lf 101716973658265) (lf 139103322218701) (lf 3293521)) (node (lf 53330676293657) (lf 106115691405495) (lf 125909249589412) (lf 123155772080156)) (node (lf 2751782949) (lf 14027382981) (lf 140753462198448) (lf 138551351017536)))) (node (node (node (node (lf 1597587) (lf 126458199326806) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 1794243) (lf 1859763)) (node (lf 13892706439) (lf 1466419) (lf 1810629) (lf 3187075)) (node (lf 10805780617) (lf 68723570860085) (lf 15101321435) (lf 3342703)) (node (lf 1351717) (lf 35738289143840) (lf 197918938923048) (lf 98967321215016))) (node (node (node (lf 2617319431) (lf 15435915366) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 5436465223) (lf 17114833147)) (node (lf 1728659) (lf 12416622757) (lf 6241869907) (lf 3309863)) (node (lf 414348759850500108) (lf 106115557187741) (lf 53332690051153) (lf 126453501706256)) (node (lf 125906229436549) (lf 680003) (lf 15906676909) (lf 13087703092))) (node (node (lf 1122313) (lf 4058562945784431820814) (lf 14966972559) (lf 141304224522429)) (node (lf 1482885) (lf 9076653869361651925142) (lf 68725987057693) (lf 3350935)) (node (lf 999903581619568782) (lf 9298023808194401632412) (lf 1153045214430625952) (lf 10201423896)) (node (lf 100616656707719) (lf 12027736546106338197510) (lf 17114718415) (lf 12214689846))) (node (node (lf 92919001391241) (lf 106114751783081) (lf 14027432081) (lf 9445881521099733975230)) (node (lf 100615582834823) (lf 864792845361676440) (lf 14832738461) (lf 3178845)) (node (lf 12953329821) (lf 12953575607) (lf 7449927751) (lf 15771861020)) (node (lf 97318121824421) (lf 13289160840) (lf 140753327751344) (lf 15033172035)))) (node (node (node (node (lf 2483101701) (lf 139652339056726) (lf 2483101701) (lf 2483101701)) (lf 1925307) (lf 6241787981) (lf 17114783959)) (node (lf 88520417992845) (lf 3959873587) (lf 51682885648406) (lf 3293443)) (node (lf 1269787) (lf 68723839311925) (lf 140202833862863) (lf 3277179)) (node (lf 55528894341157) (lf 106115691323553) (lf 876643) (lf 13087604776))) (node (node (node (lf 4765048839) (lf 16912449643) (lf 4765048839) (lf 4765048839)) (lf 12684992653) (lf 7449731143) (lf 17114816699)) (node (lf 12147990675) (lf 34638307680279) (lf 16846135515) (lf 3260715)) (node (lf 14832345243) (lf 139100906021021) (lf 53332622934048) (lf 85772107743256)) (node (lf 1026919682631049348) (lf 1728707) (lf 139104127590605) (lf 126455917625396))) (node (node (lf 22541666164741) (lf 11745419407) (lf 1513254010252525584) (lf 1153060609606779068)) (node (lf 47830433718291) (lf 106115288719541) (lf 15101305051) (lf 3162443)) (node (lf 18143888220177) (lf 35738356211759) (lf 15504023779) (lf 10469269532)) (node (lf 127005875364007) (lf 15503909063) (lf 140203773452463) (lf 12885450816))) (node (node (lf 24740957921293) (lf 12953460911) (lf 15101206673) (lf 17249067261)) (node (lf 14429642899) (lf 8254890043) (lf 1826911) (lf 3211615)) (node (lf 15100813465) (lf 17114341567) (lf 495452590436827174) (lf 12080021539)) (node (lf 97318121808009) (lf 745549) (lf 811091) (lf 15435874371)))) (node (node (node (node (lf 13221568645) (lf 15772418144) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 14027432133) (lf 16577650871)) (node (lf 7674638256168252850316) (lf 12550856883) (lf 1108007568553951430) (lf 3211529)) (node (lf 12550643867) (lf 33538661785629) (lf 14967070935) (lf 98965710602256)) (node (lf 99517413531813) (lf 9445602264933595545776) (lf 1925347) (lf 126455112319016))) (node (node (node (lf 13355786375) (lf 139654889193596) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 4058707078566841466894) (lf 68727664902236)) (node (lf 12147990681) (lf 30239925518358) (lf 14698569883) (lf 3211569)) (node (lf 10805764239) (lf 106115557073053) (lf 123710025113761) (lf 100065759117336)) (node (lf 56628540153895) (lf 1876165) (lf 1957999) (lf 139650057355316))) (node (node (lf 9731907719) (lf 1450033) (lf 15101206735) (lf 69827243532351)) (node (lf 47832446984211) (lf 106115288719513) (lf 139103053766813) (lf 3293515)) (node (lf 53328528777233) (lf 69823216672815) (lf 7315693605) (lf 105563585773596)) (node (lf 1035927981531652230) (lf 118211393151111) (lf 17248936145) (lf 125357211287616))) (node (node (lf 112710479126669) (lf 11879686313) (lf 12470404365078690807826) (lf 17249067201)) (node (lf 14429905047) (lf 12819325083) (lf 69825498701911) (lf 3228009)) (node (lf 106113677893777) (lf 12819292335) (lf 1108016365720846502) (lf 1597475)) (node (lf 828755251310133384) (lf 12175328519692063703106) (lf 2056439) (lf 1597547))))) (node (node (node (node (node (lf 1597573) (lf 17047249022) (lf 1597573) (lf 1597573)) (lf 876591) (lf 1695939) (lf 2056403)) (node (lf 11745239183) (lf 12953460905) (lf 14430134419) (lf 17248821441)) (node (lf 1677901832) (lf 35738222026781) (lf 12913288357932669026382) (lf 3244399)) (node (lf 319523) (lf 1581121) (lf 843877) (lf 1925155))) (node (node (node (lf 13221798021) (lf 15772450916) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 15906611405) (lf 8523833435)) (node (lf 1237139) (lf 3557179428) (lf 9076798001593970114710) (lf 3211559)) (node (lf 1286173) (lf 95509714830349899919622172) (lf 17114587343) (lf 117657408552976)) (node (lf 125905424130181) (lf 1597507) (lf 13429720636300764741676) (lf 100067638165556))) (node (node (lf 13355901063) (lf 7449468967) (lf 16040714439) (lf 139105067180221)) (node (lf 12147990661) (lf 135801968320663) (lf 53332555816989) (lf 3277119)) (node (lf 855771900466610318) (lf 139100905971869) (lf 1153045214564941984) (lf 123155503644696)) (node (lf 100617059377319) (lf 1630279) (lf 17114718439) (lf 123157516910646))) (node (node (lf 92919001325701) (lf 35737416572945) (lf 14027432081) (lf 69826371108926)) (node (lf 10268893319) (lf 106115288604825) (lf 123709890863261) (lf 3162451)) (node (lf 53330676293649) (lf 12953575611) (lf 1062975421309026468) (lf 125354795368476)) (node (lf 26940786647049) (lf 13960265924) (lf 130857723101360) (lf 139650862661696)))) (node (node (node (node (lf 106662426886276) (lf 14362173526) (lf 106662426886276) (lf 106662426886276)) (lf 1532077) (lf 1925339) (lf 1728691)) (node (lf 13892968591) (lf 3691421747) (lf 14765670596) (lf 3195139)) (node (lf 12416458905) (lf 68723570860061) (lf 123710025162959) (lf 3252619)) (node (lf 29140078370853) (lf 35738289045536) (lf 1925227) (lf 100066832859176))) (node (node (node (lf 4764803079) (lf 15772467302) (lf 4764803079) (lf 4764803079)) (lf 12684992677) (lf 6376005711) (lf 16980599003)) (node (lf 10537345171) (lf 12685058213) (lf 8255152219) (lf 3162411)) (node (lf 414364153214640154) (lf 139101174472891) (lf 53332690051105) (lf 15771762704)) (node (lf 810742502202318980) (lf 811075) (lf 16980484301) (lf 117659824472116))) (node (node (lf 13745036271623) (lf 11879702695) (lf 1712209) (lf 139104127525053)) (node (lf 810733705035399300) (lf 9076626847213796245654) (lf 68725718491165) (lf 3227975)) (node (lf 999903581619536014) (lf 1564735) (lf 1859683) (lf 15771828248)) (node (lf 127005875314855) (lf 14430101703) (lf 17114718383) (lf 15772074038))) (node (node (lf 10268844169) (lf 97318524493969) (lf 1843409) (lf 9445881521099197104318)) (node (lf 118207768879239) (lf 1531963) (lf 16980353181) (lf 3277149)) (node (lf 15100813469) (lf 140200686117047) (lf 6912794663) (lf 138548935098396)) (node (lf 101716168335525) (lf 13960265864) (lf 1007715) (lf 15033983072)))) (node (node (node (node (lf 9463472261) (lf 125359358771296) (lf 9463472261) (lf 9463472261)) (lf 128655344124076) (lf 7315529805) (lf 17114783927)) (node (lf 97317584773263) (lf 3691405331) (lf 47834259308566) (lf 3326211)) (node (lf 1270046982634954770) (lf 35738221912093) (lf 15101321423) (lf 83572547584016)) (node (lf 55528894275589) (lf 106115557171377) (lf 1007723) (lf 117659019165736))) (node (node (node (lf 9597689991) (lf 16913358972) (lf 9597689991) (lf 9597689991)) (lf 15906349229) (lf 5302181903) (lf 16846119099)) (node (lf 1286291) (lf 34638307581975) (lf 14832853147) (lf 3309867)) (node (lf 8117414157133615939724) (lf 106115557138605) (lf 53332622835744) (lf 10200834072)) (node (lf 1368103) (lf 1859779) (lf 139104127590573) (lf 12080472116))) (node (node (lf 22541666230281) (lf 16040452263) (lf 15101206735) (lf 1139548160517701820)) (node (lf 30238247673863) (lf 101717107974313) (lf 139103322218715) (lf 3195211)) (node (lf 35736342732825) (lf 69823350956087) (lf 1053968771944571074) (lf 92369446043676)) (node (lf 127005875298439) (lf 14430036103) (lf 9372022478413690945710) (lf 13087801408))) (node (node (lf 9887797121270329483268) (lf 11879702673) (lf 1728595) (lf 141304359002337)) (node (lf 118209782145171) (lf 12819341499) (lf 53332690034775) (lf 3293535)) (node (lf 12953329809) (lf 12819325111) (lf 131407143526567) (lf 12214255651)) (node (lf 6789194545579406164104) (lf 647235) (lf 811059) (lf 15436636262)))) (node (node (node (node (lf 1155205) (lf 138553498501216) (lf 1155205) (lf 1155205)) (lf 7315267629) (lf 14832771277) (lf 2056315)) (node (lf 7674638256168252850312) (lf 12282388627) (lf 999917328870719638) (lf 3244301)) (node (lf 14698127515) (lf 68723570810925) (lf 17114587355) (lf 100065222246416)) (node (lf 95119098552453) (lf 9445602264933595545760) (lf 2056427) (lf 11275165736))) (node (node (lf 10134610055) (lf 4228259887) (lf 14027448519) (lf 68727664902204)) (node (lf 1286297) (lf 34088551759894) (lf 16846119067) (lf 3178813)) (node (lf 14966595735) (lf 139101174472877) (lf 123709890896033) (lf 105563317338136)) (node (lf 56628540203047) (lf 1613957) (lf 69826438291535) (lf 105565330604086))) (node (node (lf 92919001325703) (lf 35737416622121) (lf 123709085573265) (lf 69826438225983)) (node (lf 47832446984199) (lf 101717107875993) (lf 15101305037) (lf 3342667)) (node (lf 53330676293661) (lf 11732417495893935570990) (lf 486444291670442020) (lf 10469531676)) (node (lf 1384489) (lf 127007486173319) (lf 17248919761) (lf 126456722931776))) (node (node (lf 112711552868493) (lf 106114751766673) (lf 1761491) (lf 141304358772929)) (node (lf 118209782145159) (lf 16845889723) (lf 69825498701903) (lf 3178861)) (node (lf 123705863905425) (lf 140200551833775) (lf 1071983720075411622) (lf 14362001443)) (node (lf 828759099802173576) (lf 1695949) (lf 2023651) (lf 1925315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x124a315c5970c55 0xb4241fc3c909f6 0xb32164c2c90c06 0x188433242d18532) (w 0xda41b982169083 0x210e2f8866486d3 0x82c1ae81b90571 0x1a4c35186b30336)) (q (w 0xc34586910d1a 0x180c306857c908b 0x145c2868410908f 0x212e2fc84949093) (w 0x1942426c28f0575 0x1854250484f8c5a 0x1292429c0eb10a3 0xf3c24fc49f0c02))) (q (q (w 0xc4c15244a58a1e 0xa7c14e812490ab 0x1aae38486aa90af 0x21663dd85a90f65) (w 0x85a42dc1750225 0x44a42ec36706e2 0x2186173885f82e6 0x218e31686790ca9)) (q (w 0x150a432c7130dad 0x18b432a486788de 0x21ae19d886290d3 0x2142436c383042d) (w 0x1f6a437c47f0a4a 0x44c0ba879910c2 0x21c61ba866c90c3 0x51a439c37502a1)))) (q (q (q (w 0xe0416648758702 0x16a42b048778c2e 0xb7c3df4879877a 0xb9c3c7487b8f22) (w 0x1cfa43dc87b05ba 0x21ec39e873905b6 0x21fe30e82cc90fb 0x22063f388770f7d)) (q (w 0x1982441c3d50945 0x221e24988858be2 0x194a444c3b9091d 0x209c10b488b8c5a) (w 0x127a446c19d034a 0xd5c332488f87ae 0x224e33b88689123 0x1d7244ac587102d))) (q (q (w 0x225e089885f02d2 0x1d6244cc169028d 0x9e410b489b818a 0x92412282b8913b) (w 0x926237854c848b 0xd8a44fc28f054d 0x22862f982910cc2 0x1962451c0c50f19)) (q (w 0x182432948a58b52 0x22a606287bc914f 0xff435b86f90db9 0x173c10b48ab8416) (w 0xcbc19f88ad8b36 0x22c60e682ce915f 0x221a459c0b9001d 0xe7221bc4370876))))) (q (q (q (q (w 0xf5c007443b850e 0x22d62e785e4910f 0xe8a45bc34f0599 0x195245cc17306ea) (w 0x4b409584c30606 0x82c34c86b8825b 0x22ee30b82cc8d73 0xb2245ec8430925)) (q (w 0x85a45fc36d039a 0x149442948c18c62 0x226e05f889a90a7 0x230e3c682df0f4d) (w 0x230c17282d90f1d 0xfb420e83ee9187 0x231e1138216918b 0x13c627885af0cb1))) (q (q (w 0x14da464c3d70945 0xa7c00748cb89fa 0x73c30d8582919b 0x23460e382c8919f) (w 0x221a1bcc379042d 0x189c33248878766 0x180430782ce91a7 0xe26189838891ab)) (q (w 0x179246bc4e50a85 0x185c16748d98b52 0x1ade35b820a91b7 0x23760ba85190a95) (w 0x178a46fc1d103fd 0x233416748e1884a 0x23360e7861b07b2 0x111425984230821)))) (q (q (q (w 0x802471c54b0a9a 0xe8a472c279033a 0x9f42f648e7850e 0x210c24a48e98b62) (w 0x23b630e82ce91d7 0x23be07680e3001d 0x1f4a478c28703fd 0x1902477c80711de)) (q (w 0x22ca479c4cd0642 0x1341f848b3819a 0x11fc25048f5889e 0x23e6310864091ef) (w 0x14a247dc3570571 0x53c0a384450976 0x23fe1de856491fb 0xee4480c46507e1))) (q (q (w 0x24162fc82a49207 0x170c1fe88650e09 0x19a2432c3590e0b 0x1c3c34849078c5a) (w 0x85a484c0030d66 0x215a485c333068a 0xb340a7815102d6 0x243e3048672921b)) (q (w 0x124a488c28f0545 0x1374260491389fa 0x16d42b044dd823e 0x24561ab838e8b6b) (w 0x85a48bc28f0571 0xe1219ac3350692 0x24660a7814905fa 0x184234bc6990d2d)))))) (q (q (q (q (q (w 0xa7410b4699853a 0x24761ab89169237 0xa9a48fc62f0c21 0x16cc2084921831a) (w 0xecc2f585e5087e 0x17ac11685e29247 0x249e2f185bb124b 0x2172494c635042d)) (q (w 0x5b41d283a3067a 0x1a4c34880029257 0x1a4e22785e28d23 0x17942f584210b75) (w 0x24b618186408b77 0x1c32497c0570211 0x34408249318d72 0x75448d82cc9267))) (q (q (w 0x24de14c82b0926b 0x24d414e82ff0c21 0x85a49cc1d5042e 0xd3c331493b8396) (w 0x2426484820a927b 0x82a49fc5a10c79 0x1b641fe46b38d66 0x250619582168db3)) (q (w 0xcc61a18331042d 0x147c1a1c11f0981 0x17cc44849438c66 0x251e2db8562928b) (w 0x25260b281590eb9 0xa4a5c5f30cc9 0x14d2345c68d0d16 0x34424c468d82b2)))) (q (q (q (w 0x24a62cf8928929b 0x24c24a7c62d0cd5 0x199412585c306a6 0xa3c15e49318cc2) (w 0x254e1dc83f092a3 0x125a4aac3c50ac9 0xe0433949578bf2 0x256e2f9864092b3)) (q (w 0xa34166495d854a 0x1e5c27e87a492bf 0x120c14f861092c3 0x25961bd867292c7) (w 0x259e3df81cf0f21 0x25924b4c06d013d 0x95404849658c6a 0x25ae133839084ab))) (q (q (w 0x3a41c0890f10ed 0x250619b8940921f 0x1ca24b4c28912d1 0x144c2a2496d80ae) (w 0xc6c0ab839092df 0x17ac21085e492e3 0xe9413f836892e7 0x89c1584975873e)) (q (w 0x25de11686530c12 0x12724bcc087013d 0x142424e497b8a1e 0x121c251497d890a) (w 0x260630e80f712ff 0x260e196833d042d 0x83c14d81b10561 0x11c02482ce930b))))) (q (q (q (q (w 0x16fc2e088aa930f 0x22ce1d988b29313 0x76a4c5c5550af9 0x2354166898d84a6) (w 0xec089498f8c1e 0xb344c3898c9323 0x263607884a3059e 0x15324c9c2750745)) (q (w 0x265e272899588c6 0x21263d687b91091 0xe7c1d2828110b9 0x266e1e385849333) (w 0x21724cec0190225 0x267e1cf83a504fe 0x85a4d0c08704b5 0xe941b2836b0502))) (q (q (w 0x75416549a3873e 0x269e1b28216934b 0x19624d4c11d0601 0xdbc16549ab89c2) (w 0x16f42bd49ad8c2e 0x26460228990935f 0x231a4d8c5a90ca5 0xf42c048c784a2)) (q (w 0x26d630682b09367 0xa4dbc46f0bd5 0x142424f46978d2e 0xe8c12c85e89373) (w 0x18642c049bb84ea 0x75c16749bd8aaa 0x2706042809e937f 0xb2a1bcc37f06f1)))) (q (q (q (w 0x186c4d2437f84ae 0x271630d82d09387 0xb424e3c51110a1 0x19aa168c36f0c2e) (w 0xef40d849c99252 0x273623783ee9397 0x273e0bd885d0745 0x27462d583bb0ac1)) (q (w 0x274e19f832f042d 0x198a4eac6090cd5 0xf644e649d78c42 0x1f4418d875a93b3) (w 0x19b42e7892893b7 0xc6c3b449dd8ce2 0x3a443b49df9062 0x21b44ee49e18532))) (q (q (w 0x21b630985c712ca 0x278e19b82810749 0x279632886050acd 0x19be33785fd0ce1) (w 0x175a020c04104a9 0xecc1f142558b36 0x155e1db855687c7 0x2782168c2d505a1)) (q (w 0x16442d345d785b2 0x7160c381c48b4f 0x11f20e1c1870385 0xeac1e6447d875a) (w 0x6660c28198879b 0x170a2e2c5930b89 0x16542a945c38b26 0x66e0c2819a8aa7))))))) (q (q (q (q (q (q (w 0x237a338c0f9117d 0xb8447248bf80c6 0x23961a2897691bf 0x24d2471c3b111c5) (w 0x84449149358c36 0x248e0bb899e8423 0x23324bbc601131d 0x140c21b48cd8766)) (q (w 0x26262c98988886f 0x228249cc61b1271 0x61442248a1851e 0x1a5634a8002908b) (w 0x82a001c68f0005 0x1ac4105468f8d5e 0x82e35a820a8d5f 0xff2358c6d507f9))) (q (q (w 0x1b6c1fe46b58dae 0x1b5e36e83fc8dab 0x11f21fec6df07f9 0x1bac23e46db8dd2) (w 0x11f6373847c8dbb 0x18aa2a9c6fb0aa5 0x1c44347462b8e2a 0x1ac638886b08d1f)) (q (w 0x1c0223ec71108f9 0x1c4c00146df8e26 0x1abe38986ae8007 0x1a9235ac7130d69) (w 0x1c3c35446a58e1e 0x1b3e38786ce8d53 0x1b6a373c70f0df9 0x1c2410546db8e1e)))) (q (q (q (w 0x1b5638486d48417 0x1b42350c6f90d41 0x1be437246d18df2 0x1ba637c86f08dcb) (w 0x1a52375c6f90ded 0x1be436b46958df2 0x1b2e36686ca8daf 0x3a366c7ff001d)) (q (w 0xed40074407880e 0xec61d8800e876b 0x3a378c77d001d 0xe9c00746f78ffa) (w 0xece1d9800e874f 0x3a1dbc3b7001d 0x103400744018802 0x1be63ca800e881b))) (q (q (w 0x3a37dc7f3001d 0x200c00746fd8fae 0x1c26403800e8e03 0x3a387c7eb001d) (w 0x1fdc00747118f86 0x1c563a1800e8e27 0x3a3a1c7ef001d 0x1c94007477d8f5a)) (q (w 0x3e3b0800e8e4b 0x1042006c00d0821 0x2c2084007800e 0x104616d86708017) (w 0xb222a9c18b0aa5 0x18744c64761926a 0x1eb603089d88f2b 0x1f0e14982911211))))) (q (q (q (q (w 0x1f5e15482a50322 0x11bc3f5c3bd07e1 0x3b407183b08fdf 0x1fde30d85808fe7) (w 0x145400547fd839e 0x8dc32a47ff8a16 0x7f411381b49007 0x22ea403c1d1117e)) (q (w 0x30c37c490986f2 0xecc1f649358166 0x263607180ed0fe6 0x263e18a831b0eb1) (w 0x267e46a81cd0769 0x14544f0c45d0a85 0x27a62e3884693cf 0x27ae07680e30df1))) (q (q (w 0x27b607680e30ef9 0x171c4f7c1cf0af9 0x9cc13f89a693e3 0xe8a4d3c3a5073e) (w 0x16f433149f386d6 0x181430f858513eb 0x27e601182b093ef 0x85c4c2c9850536)) (q (w 0xe941cf88e504a2 0x195411688c093f7 0x18b433648c18cb2 0x27ee19d89fa93fb) (w 0x9fe13f8273042d 0x234a4ffc0d30d21 0xa6c4d448d389f2 0x147424284dc9403)))) (q (q (q (w 0x5dc39544dd8c5e 0x281614b82ba9407 0xdb41664a0781a6 0x187414c82d501fa) (w 0x282e27c85349413 0x283630a852513f9 0x1f4a507c61513f9 0x24da508c36d06ea)) (q (w 0x17e415d4a1385aa 0x285e3188654942b 0xca6194820b0d81 0x282a50cc375141d) (w 0x3341d34a0b898e 0x13ac4444a1b8172 0x2c00686fc943b 0x17cc15c4a1f800e))) (q (q (w 0x6ee0dd82bc9443 0x20ec003800b0e11 0x1e403280a09447 0x289633c89fc80f3) (w 0xe824e0c05d1381 0xb541cd4a2786ea 0x21403d80989453 0x28b616a82cc9457)) (q (w 0x27fa514c36d1451 0x3fc38449ff81ae 0x28c607d888e945f 0x16442cb863f1069) (w 0xc9635f83249467 0xbc41b0820b0d8d 0x28d62cb863c8d7f 0x17ea51bc0fb1191)))))) (q (q (q (q (q (w 0x18943204a39852a 0x198a187c30f1477 0x199a51ec23f0482 0x222a51fc23f0482) (w 0x1ec42e4a418cf2 0x8f45108a3c9487 0x19f45134a21847e 0x291634786ba944f)) (q (w 0x1b8622a86b10dc1 0x291e30c83d50939 0x23da4d0c37d1341 0x19d44834a498c3a) (w 0x29361c089fc9497 0x293e30e80fd11ed 0xdbc1ce833713b9 0x1c02528c67d05aa))) (q (q (w 0xafa529c0ff01ee 0x28d252ac23f047a 0x8743214a358b22 0x29661848a3a94af) (w 0x17aa52dc16d144d 0xcec49b4a5d8b8e 0xfd422a4a5f85aa 0xdbc1ce43f587f2)) (q (w 0x1f4434187be94c3 0x200434187d494c7 0x299e2d8885c94cb 0x29a62cb85930cc1) (w 0xd4c535c6290cc9 0x19d434187e694db 0x1f9433e883c94df 0xf542bd4a7194de)))) (q (q (q (w 0xfaa53ac5c714e7 0x10c43304a7788e6 0xe3253cc4ff0a6e 0xa645164a7b86a6) (w 0x29f601383b0945b 0xf5c53fc0b90df5 0x2a0623f84a3019a 0x1c006800b0df5)) (q (w 0x295e10f8a569507 0x220a542c5c70ce5 0x78c15e4a8788fe 0x2a2e06687009513) (w 0x2a3630a85c70b05 0x127a547c34f0cc9 0x287a548c0d109ea 0xa0c2f44a1f8fc6))) (q (q (w 0x2a5627f86649527 0x222a54bc6290cc5 0x2a4a54cc3450b62 0x16f449e4a938b7a) (w 0x1c642778730927b 0x4140688a809537 0x2a7633a88689503 0xe8254fc00d0765)) (q (w 0xdd40b689dd0502 0x1c0c2d34aa18cfa 0x1c342e14aa38dae 0x1e44e086fa954b) (w 0x16842f64aa788e6 0x208c30c8a809553 0x2a9a540c58b0b12 0x299c2f64aab82d6))))) (q (q (q (q (w 0xa2c5534a678742 0x1d9c3ee872b016a 0x54c0ac816502c6 0x29ea540c58b1502) (w 0x98c35b4a7b8612 0xd641c74aa784be 0x172c0ea857c955b 0x2a6633a8a98955f)) (q (w 0xdbc528828113b9 0x1c3a528c67d0c2e 0x204400680070016 0xb541b6839c9563) (w 0x2ad62c5880a9567 0x1b1c1b14a819502 0x2ae63028672956f 0x14e42de85a10d25))) (q (q (w 0x3fc25146938c7a 0xfa255dc61d07ae 0x29b44554abd8772 0x25164a282ba957f) (w 0x2b0633e836913b9 0xa0413a83691391 0x1c2c2e149c98cfa 0x11cc0bb8a669587)) (q (w 0x25ca533c6830516 0x19f42e389c90b8e 0x291e23f8a46958b 0xfba563c5bd0cc1) (w 0xbec4c24ac987aa 0x2b2e318865285f7 0x194a566c5cb0b05 0x2b3e10b890b0b62)))) (q (q (q (w 0x15ea568c00b14f9 0x1902569c6690c0a 0x1b6256ac4cd0636 0x288a56bc4ff09f2) (w 0x199a511c83b001a 0x14944024ad98b7a 0x2b76261853495b7 0x14d2229c4530a71)) (q (w 0x9d410b4adf899a 0x2b8e1ce8ae18502 0x2b96253860b0b01 0x2b9e06580cd001d) (w 0x2a7e1e783d7153d 0x2b9a574c05d07dd 0xd5c4a24ae78172 0x15ec12b81d8928b))) (q (q (w 0x11cc1f74aeb8b02 0x16742ab4aed80ba 0xfbc00e83e68aaf 0x2bbe3108660803b) (w 0x19aa578c2270131 0x9dc494821706f6 0x17344934af38506 0x16bc275884e95eb)) (q (w 0x9dc043809c95ef 0x173c1c1866a810f 0x26961be89a495f3 0x2b8a579caf30bd5) (w 0x29141344ae3930a 0x2bee02681fa948b 0x2bf61aa81bf0571 0x1a544ff81c10579)))))))) (q (q (q (q (q (q (q (w 0x1e7257fc6b70d66 0x171c2f34b018b0e 0x2c1613283909607 0x2a32583c1c70595) (w 0x29d2546c3d5039e 0xc5431f4a758c2a 0x27c00b80829613 0x115c2a54017813a)) (q (w 0x11241f14b0b8a2e 0x2c3e22283e2961b 0x253a588c48d07d1 0x39c37c4b138c2e) (w 0x1a043284b1581c2 0x2c6627a8492962f 0x27ca58dc5a90ca1 0x268c19789d315c2))) (q (q (w 0x26fe30d89be9347 0x272630985c71391 0x17b24d9c03b1365 0x39437c4b1d8b56) (w 0xe742ed8a40963f 0x176e4a785cf13a6 0x253a0e9c1d30591 0x1a0c4d14a418cf2)) (q (w 0x2c8603083b49347 0xe7a591c0e70225 0x272a592c9e306d2 0x15542b149cb877e) (w 0x2ca62aa8560964f 0x1be21bfc25906fd 0x1be2595c0f301f2 0x76a596c0cd0172)))) (q (q (q (w 0x13bc4314b2f808a 0x10dc21e4b318682 0x10f623f848e886f 0x123a599ca0912c1) (w 0x93c0ed4b35877a 0x2ce623785ec966f 0x2cee26284f70a69 0x295e18c8a570721)) (q (w 0xae259ec46f0a95 0x125a59fc1870312 0xeb41d58b4181b6 0x201431088009687) (w 0x18425a2c67f0d0a 0xd5c4024b478aaa 0x2d2e012848e9693 0x1d7a5a6c1590a71))) (q (q (w 0x5640824b4f823e 0x2d4e0b2810496a3 0xe9a5aac159169d 0x12f45a58b578152) (w 0x173c3374b59896e 0x2d5e0618b5696b7 0x1fa25aec5870fe9 0x18544384b5f9686)) (q (w 0x1fc2438c621100a 0xc4c3af4b61877a 0x3245b1c28f054a 0x2a450d83a70f56) (w 0x86c105862a96cb 0xe441aa835706a2 0xc4c0af838d0546 0xa3c1fd87f90ef6))))) (q (q (q (q (w 0x19d45a4838c96cf 0x2d2632b86510606 0x161c402886d0fe9 0x1fc43fd838d06ae) (w 0xc0c5b4c2370b52 0x12fc34086550ca2 0x2d3a5b5c4b70976 0x184c5424b4f82b6)) (q (w 0x17142ba87f5150b 0x20141d783f70756 0x125a1fbc6b90e1a 0x17161d683ab01a2) (w 0x82c03a83170255 0x125c15a85fb0c56 0x1fe43bd83ad0756 0xd5c1aa83fb075e))) (q (q (w 0x9941fb407586a2 0x15ea1fbc7f90ef6 0x184c2e983fb87a2 0x2db62c587f08c57) (w 0x2dbe30985c70cd1 0x2dc61d683ab1225 0x2dce14783150549 0x214a17ac2f51471)) (q (w 0xa3c2fd485388fe 0x29ca51cc3af075a 0xeac24b4b758c32 0x14543374b77875a) (w 0x1c1d34b798b9a 0x2df622e8b7b801a 0x49246ec67b11b9 0x1e4a5bfc2f90672)))) (q (q (q (w 0x18642514b818b16 0xf542aa8aea9707 0x1fd43f88b858c32 0x2e1e3c985890b16) (w 0x1a45c4c233035d 0xef43f788ff0ac2 0x162c3fa87f10aaa 0x19625c5c7930b12)) (q (w 0xa1c45c4b8d8682 0x220e30c8882971f 0x2df25c8c3410ca9 0x161c3f84b7d88d2) (w 0x2e4c44187f49727 0x2e5e28c866e972b 0x2e662e685270cdd 0x1fd452381431105))) (q (q (w 0x195a5cdc47f0b0e 0x2e6c3f44b9d89de 0x1f045ab87411686 0xcfc3294b9b8fe2) (w 0x19525cfc5b70c5a 0x28325d0c2f909d6 0x1fec33c8b9f06d2 0xbe40548124973f)) (q (w 0x187c2fd4ba38caa 0x66a5d2c3af075a 0x245c34f81e30d4a 0xc74049865d00ee) (w 0xa9409685350a72 0x56444f85fb0216 0x2e8c26184e10fda 0xfcc1d78001075a)))))) (q (q (q (q (q (w 0x2e7c4028559022a 0x2e943af8b430fd2 0x18e41c38a65051e 0x2a406483a68003) (w 0x2b6c43840018002 0x1884402861f0cfa 0x1fa41d783ad0bf6 0x2e6c00088011686)) (q (w 0x2d6450d87ab051e 0x63e08b570e82 0x23fa03bc28f0549 0xef42b440938aaa) (w 0xfce1478854825b 0x1f040008b650fa9 0x1a7e0b9839e8003 0x2d5e25084450945))) (q (q (w 0x2df25acc4ef0ebd 0x18844484b658ff6 0x14645cdc80516fb 0x144c3f44b9f89ea) (w 0x2e9e0bc854a9747 0x2ea624e80470941 0x3ec5d5c3dd093d 0x2ebe2728bad8016)) (q (w 0x2ec627a8b7d15b5 0x53a5d9c5a90ac5 0x15825dac17501ce 0xa242f54bb7877a) (w 0x2eee27e8b7c9773 0x2ef602f82e703fd 0x1334190815d025d 0x2fc3d587230ebe)))) (q (q (q (w 0x217c0a782e3010a 0x34427a837502e6 0xeb41d58b770926 0x20045a1874100c2) (w 0x1f545b888050cf2 0xc6c03a412f822a 0x1eaa03ac391071e 0x1d0406280bf16c6)) (q (w 0x1f04000812f1686 0x2d8e5a08740825f 0x2a5dfc4f51461 0x11fc50e4bc18a46) (w 0x11941dc83e69787 0x28c425d85230016 0x21025e2c7fb07ae 0x17cc15d4bbf977e))) (q (q (w 0x1fa45e28000978f 0xad42fd412f825e 0x2f0c4008621177e 0x28c425d85230016) (w 0x2efe1d783ad0ff6 0x2f1631884bf0249 0x2f025e4c0c50f55 0xf5c5e1849f0976)) (q (w 0x11641f84bc181de 0x18845e088009797 0x1fec06287ab1472 0x1f040008853100a) (w 0x13ac046800a9783 0xdd432a814f096e 0xc8418988010faa 0x28e4152861f0606))))) (q (q (q (q (w 0x2fc3d5875f051e 0x2f3607387fb018a 0xe340d283130f55 0x6dc15b87f103f6) (w 0x171c3fa85750b0e 0x1d412e82670f26 0x19bc3af87230b7a 0x4ec0b481710faa)) (q (w 0xebc5e6815302e6 0x20140308b77022a 0xeac24984f51226 0xa1c5de4075875a) (w 0x4ee5d0800a822b 0x45e080750fd1 0x2bb203ac12f0f82 0x18c17088f10092))) (q (q (w 0x23c402483ee8aeb 0x1c8c0b18537089e 0x15d617080630aea 0x1fa2576cb431501) (w 0x14d42618b43087a 0x26452183a09743 0x21408e827f00ba 0x58c5bf875f0e46)) (q (w 0x1fec0a98b5502b2 0x2bb41de8ba10012 0x33a2bac5750f26 0xef409ac48f026a) (w 0x290e23f858b0fe2 0xfbc31d844f0a65 0xa9409986551002 0x187c14780cf091a)))) (q (q (q (w 0x1fa423f81351472 0x4d63a087ab1686 0x4d231dc5231461 0x290c3c983d700c6) (w 0x1d042ba8b430fd2 0xaea09ac009000a 0x2864402865d177e 0x28e430f88711002)) (q (w 0x127a2bac4f5051e 0x1d7c0ac83d71266 0x13d42ba87ab0196 0x4d63a0813516be) (w 0x20141a786150cd9 0xc5430f8621071a 0x2d0c3f48bb11472 0x2d0c47b87e88aeb))) (q (q (w 0x290e065875e9433 0x1854402862115aa 0x15d43d58b430fd2 0x409a87d502ca) (w 0x1f0409780750e82 0x1fa407d8bb11432 0x4d43ea88011686 0x4bc03a87410002)) (q (w 0xd1c3d545758f82 0x2c5df84f1109a 0x17f43fd84a707ba 0x2407d8bc50c0e) (w 0x18b44028357097e 0x22421a3c1350faa 0x18b4402834709ea 0xd1e09a87d50c3e))))))) (q (q (q (q (q (q (w 0x4ce27781330ca9 0x4cc09285230275 0x4ee00487fb0976 0x194c25b84271759) (w 0x19421eec7fb0caa 0xbe409284b716d2 0x59400483dd0606 0x1f542ba83470276)) (q (w 0x4bc03a8741026a 0xd1c09980010f82 0x1f0409780750002 0x1d43a08b5f0aea) (w 0x2d0c3a040758f82 0xbe411b834b018a 0x13845e286550ca2 0xf641f6412f870e))) (q (q (w 0x24340812e8267 0x1d43f687c10002 0x5ec2e2814e825f 0x4941b8808b0976) (w 0x1a1432a82f913a6 0x1fec270812f0faa 0x245e280750fda 0xeac5b180bf0002)) (q (w 0x151a045c7c1075a 0x4be289868502f6 0x4bc09ac4b7175d 0x4d2097c7fb0a26) (w 0x1a0432a41358a26 0x2f1409282f90277 0x4d63fd81350012 0x4d43af815716d5)))) (q (q (q (w 0x4be3a0812f0faa 0x2ea209ac6810fd9 0x19521a3c5fd0c0e 0x4d427485470262) (w 0x22c3f4812f068e 0x1f0400080750fda 0x1fa403a87ed0a26 0x144c447412f8116)) (q (w 0x22c3f4812f01de 0x22e03a87ed0002 0x11d43918b4f0719 0x5d43af85450636) (w 0x12ec4008357023e 0x19ec2a3412f896e 0x20140ba84b70976 0x55c1c6412f825e))) (q (q (w 0x47c3af831b0263 0x2ea430a880506ae 0x4bc3a08b430fd2 0x47e40084bd0976) (w 0x1fa4097c5131461 0x231400541359686 0xbf45da8043011a 0x1843fd80bf024a)) (q (w 0x4d43a08009173e 0x1fb4045811f1002 0x22e3e0800100ea 0x31459182e71715) (w 0x1d02046c0610302 0x22c3ea808d026a 0x1f0400080750fda 0x1d627185488003))))) (q (q (q (q (w 0xed2045c2870bd9 0x6c1f38483007a 0x1fbc1de8b3511fe 0x2e6c400408d88de) (w 0x1a1c340867b0faa 0x47e2a2854d09ea 0x2cd209ac00b16c9 0x1d02046c08d0c16)) (q (w 0xeb41d58b4102ea 0x2d721eec46f023e 0x11bc1ee87e91592 0xf740318a1a87bb) (w 0x2e043e0808d0fe2 0x1fd2046c08d0fe2 0x138404643dd948e 0x190c12e8aa8897b))) (q (q (w 0x138c3af831b0722 0x54c26184bd1002 0x12f604685410a7e 0x1f5225fc63115c1) (w 0x2e8a25ec4bd02f6 0xe7c17187411686 0xd9c18042ff85fe 0x1a1c25e800105fe)) (q (w 0x2b8414d82751282 0x2dea17fc7c10ff6 0x109c22583678016 0x12cc3fd85ed0bd6) (w 0x1a1c046853b05fe 0xbfe25e8687167a 0x4d2213c5a91595 0x107c09ac45d0ff6)))) (q (q (q (w 0x138c18d875e89e3 0x200440286210c82 0x14ee26186810cf6 0x13843f48bb11001) (w 0x13d41d683ab0926 0x1354278853b0a96 0x2343e082ff0faa 0x1fec1b3408d897a)) (q (w 0xd9e0778baa85ff 0x47a25ec5170a89 0xe2a278c46909ce 0x124c3f4453b86ae) (w 0x187c26084f50a12 0x41d683ab1472 0x138c08f81350902 0x2343d5816f09e2))) (q (q (w 0x110c337411f8f82 0xc0c15241358882 0xa9229fc89309e3 0x223e40085758642) (w 0x195229fc28f0a7e 0x18844008a1989e2 0x187c147853f100a 0x215642a87d48a7f)) (q (w 0x215229fc53f1471 0x1d7c147853f168a 0x2343d58a39023e 0x1384447453f8f82) (w 0xa3c08f875f0a7e 0x23604687ab0f82 0x151208fc3d107cd 0xaea29fc4e702de)))))) (q (q (q (q (q (w 0x223e147885586ae 0x14645d34aa981b6 0x2d1605983a69597 0x220a5a7c3150545) (w 0x30c5a24b55890e 0x11b403e80a096bb 0x109c57085ec96c7 0x1fd42c387f10b52)) (q (w 0x14d422784f5148e 0x13bc3af81590a72 0x2d0c3f487fb0986 0x2d963e0808d0fda) (w 0x17445b4c4590bd5 0xbfc570821716d7 0x18bc31885b10b5e 0x1fec5b286550cb2))) (q (q (w 0x2dee22185e496cb 0xcec5bfc0770f55 0x20045328b650606 0x2b025b2c7d50f82) (w 0x18543fd820d15b6 0x25045bf4b8b900a 0x1f543fd83031716 0x2dfe3e08b430fd2)) (q (w 0x14d430f84f510e1 0x1fa426681590c82 0x1f0404687ed1686 0x1d7c56d8aa090e3) (w 0x18543ea887115b7 0x2d945a187e9100a 0x1f52438cb7f0f82 0x1fa4402861515b6)))) (q (q (q (w 0x2b6e3e08b7f1686 0x344253804310e5 0x1eac27a8a1b020a 0x133419081590a6a) (w 0x1f54000887115b6 0x1fa4402861508fe 0x2d9404687ed1686 0xad408248718f82)) (q (w 0xeb431085fb1082 0x290a439c7c1075e 0x13d44398a4382b2 0x1fb43108a390f56) (w 0x1eaa439c7c1011a 0x21c43108a391486 0x1f0404687ed16ca 0x133434989d69487))) (q (q (w 0x32c082875f056a 0x28e42fd87ab1486 0xebc1d688710c42 0x1f045b2808d0fda) (w 0x1eac5188a1a856b 0x201431088731472 0x2d0c3f482b50cfa 0xad63e087d516ca)) (q (w 0x1a4e3fc877b1489 0x6a44e583d707d9 0x1fb43e0879315da 0x2e523bdca1b011a) (w 0x344026877b034a 0xad40b28b530216 0x1dee23f808d0fda 0x130c27a83470981))))) (q (q (q (q (w 0x116429c853705fe 0x18c46283ef089e 0x2343f6800107ae 0x1fb415a816508fe) (w 0x2ea21a3ca1b011a 0x23fc5d085ff09ea 0xd1c3c98aed077a 0xad40b287c10ef6)) (q (w 0x286c23f808d0fda 0x28c427a8ba0868f 0xad40b287c1077a 0x2ca23bdc08d0fda) (w 0xd1c5af4871877a 0x2d645a443478f82 0x1f0431c85a916ce 0x21ce30f808d0fda))) (q (q (w 0x7e434981b707ed 0x9740c6821b1397 0xe44151834f06aa 0x18843128bb1071a) (w 0x5944398801062a 0x187c080838705d2 0x1fb45a187e91472 0x1eac14782b5011a)) (q (w 0x21ce0ef87c1068e 0x9740c681951395 0xe44151834f06aa 0x18843128bb1071a) (w 0x187c3e0828f062a 0x148c1ee49cb83be 0x2d242d782ff0b0e 0x2d9c3af84ef09ba)))) (q (q (q (w 0x21cc3f889cb1002 0x4041c382e902ca 0x2d0c3f48a390c3e 0x1eac15a808d0fda) (w 0x2e1a15ac7c1068e 0x1e4c2c587f10ef6 0x1f045a187e9056a 0x101c03083ec856b)) (q (w 0xf761de83e6868f 0x17923bdc3cf08b2 0x6c5a248738ba2 0x15a41f383f107a6) (w 0xf441f749cb877a 0x1e4c3fa80731437 0xad43a0858b0b0e 0x11642d489ca9487))) (q (q (w 0x272c52187f09397 0x272e15a874108b2 0x1f54521c15f0719 0xbfa522c34f06ea) (w 0x272e27584d91396 0x2b6e07780e5074d 0x1fa2576cb730fa9 0xeb41d5849310a6)) (q (w 0x2b6a5acc2b50e82 0x11fc30a84a10186 0x1f041ba8aec96bf 0x5a42ba875e95db) (w 0x2ddc0688aed0296 0x2d6427a8b5f0fd2 0xa3c15a87410002 0x1f0451c8621100a))))))))) (q (q (q (q (q (q (q (q (w 0xe9a4e5c9cb1002 0x3143a04b5980c2 0x5c43a04b5f856a 0xadc1fb4b65856a) (w 0xe341c8861f06aa 0xc3c18d8641148a 0x5cc391875f0faa 0x1d040a98b6502d2)) (q (w 0x244c4028b77056a 0xeb41d5808d0fda 0x2d7c3d542b78f82 0xe9a1fbc9cb061f) (w 0xe9a391c05f00ce 0x30c0598adb1192 0x232623f82b50e82 0x272e3fa83bd1725))) (q (q (w 0x11fc4648619091e 0x13343af48c987ee 0x2bb40a582b702d2 0x2ddc24980d109ea) (w 0x1fa451c8621100a 0x20045af87ab1192 0x1fb400083ad0756 0xad43a087c1011a)) (q (w 0xad405f8740856f 0xdd40b9814a9003 0x20043af8b670faa 0x124c40280d109ea) (w 0xeac51c891316ee 0x1d043e08001075a 0x1fb415b8639056a 0x2012187c30f011a)))) (q (q (q (w 0x13043ea851b11f6 0x80424281b705ce 0x17642f082ff0b06 0x1cc1ea8ac908b2) (w 0x1fd40c686190b5e 0x161c2af861f0f26 0xea41d685fb0b16 0xad43a08001075e)) (q (w 0xc3c3f482b707ee 0x62d087c1051e 0xadc1fb8675109d 0xfdc5d28656861f) (w 0x43e0828f056e 0xea610d86928003 0x1f0414784f10001 0xad43a087f11792))) (q (q (w 0x8f40f083a88003 0xd5c48e81670716 0xc0c53282a31692 0x201432b86510c52) (w 0xa3c1878a39174a 0x2343f68b5f0f56 0x16a431c83f70f82 0x10f2000c2b70002)) (q (w 0x26041a3408d877a 0x43fd8a9f05fe 0x1cc088879483c3 0x2d12088c0f11106) (w 0x40f084851576 0x121c08841e19202 0x78403083a7053e 0x121425041118002))))) (q (q (q (q (w 0x446061811083c3 0x8f630e80f111ed 0x158215ac29f059d 0xade30585651712) (w 0x1fd217fc46f07e1 0x6342b285550b12 0x1d7c187c3130552 0x1eac16f8793017e)) (q (w 0x416e87d505b2 0xea606182b6868f 0xa3430689210ac9 0x244c068880510ee) (w 0x41d683ab092e 0xfde08887e9068e 0x427e85d71009 0xeac1fb87ab0926))) (q (q (w 0x1fb408887e9075a 0x10f6189838c87ef 0x1fa41a385c510b5 0x224a088c3f70222) (w 0xc3c3c944f189c6 0x2cc05f87230ebe 0x2d62187cbc90222 0x1f540c0899d0166)) (q (w 0x4441fb8347061e 0x38c03483a6861f 0x4088830f0072 0xc3e0e781fc8223) (w 0xd1e07680610225 0xb4a1d3c6811149 0xb744d143f78c3a 0x16a433a86508b8b)))) (q (q (q (w 0x171c48746938c5a 0x186c27a84fd100a 0xeac3fa84930002 0x4443f88587075a) (w 0x1c8c16f8b808e47 0x1c8e08887f10002 0x11fc0008abb16b9 0xb22391c7230fd2)) (q (w 0x73c3c9479586de 0x42c3858b0fea 0x200603983f08f83 0x1fc42c5879308de) (w 0x44639187ed0222 0xb3a391c4e1091d 0xa34152485b839e 0x240627a85449193))) (q (q (w 0x1e4c30688cd0b01 0x161c2c582cf0fea 0xef41df87f10f82 0x272a3e0c1110002) (w 0x44400087c10c36 0x1e4c2c58b608f83 0x44400087c105be 0x1f041df87f28f83)) (q (w 0x44a088c1110002 0x8c40d747c180e6 0x185c1c082d2921f 0x272e2aa88789243) (w 0x2bd251cc3150719 0x291633d83ff08ba 0x2802532c84b0579 0x24a41988a0186f6)))))) (q (q (q (q (q (w 0x2b6e1418277042e 0xa6e0d2829b0561 0xb2a44ec26d1139 0xf41f14aed8c36) (w 0x2bd61f383f1088e 0xff25a2c6130af5 0x2a1a5a4c41b0956 0x186c34c4a878c32)) (q (w 0x171c30985828d33 0xd6c1ae88aa96b3 0x2d7e01381ae96bb 0x7f25b0c561045e) (w 0x242c1578201049e 0x2c006871496cb 0x4925b3c74f000e 0x118c00542fd85fa))) (q (q (w 0xde45894b7788ae 0x36c42582ba9627 0x8dc17b821696ff 0xb225c0c6550ca2) (w 0x1f0c1524b8781d2 0x2e2631088f28f87 0x190a5c5c4df1111 0x2e4e18f82a30446)) (q (w 0x37c15e8035092d 0x2e6e21683cc972b 0x23ae1ab84fd11d5 0x1bc25cfc0a70de1) (w 0x8a40fb4ba18172 0x2e961b58b069747 0x2e7a458c0ff1161 0x3043784b9f93f2)))) (q (q (q (w 0x3343784ba78162 0xb3c0e680b91757 0x7f25d6c2d70532 0x1bc25d7c1a30032) (w 0xb5c1628baf01f2 0x1145d54bb1814e 0x2eb40538bb10596 0x1e0a5d5c2d70532)) (q (w 0x2ec60d28bad8b0e 0x2ebc378803903fa 0x1e1416b80a7058e 0x14da163cbab0c36) (w 0x1e125d7c4fd02c6 0x2ed65d5861b1762 0xac44a0836b11a1 0xb5c14c8787176a))) (q (q (w 0x1341004bb5858e 0x55c1c8810b04ba 0x1cdc3c383310eaa 0xc0c5da8779018a) (w 0x2ed616b82990562 0xb245dec25103f1 0xb1c16b8bb5038e 0x2eac30d87851762)) (q (w 0x2eae23785e6858f 0x1e0a4c5c1d51315 0x16243c24bb18b16 0x2efe2c48772976b) (w 0x172c4c54bc1858e 0x1e1430d858b0f06 0x2f0616387731782 0x1e0c4dec3d51379))))) (q (q (q (q (w 0x1b3c3834bc58b16 0x21e643c87889793 0xeec243891f0019 0x16a42b1856114fa) (w 0x11dc27a849c923f 0x1e2431085fb0cc2 0x1e2c2de85c9123e 0xf5453a81d70af6)) (q (w 0x62c3c38189178a 0x162c3c185550c36 0x24fa48fc5890f0a 0xef459a85610986) (w 0x1e2c31085fb08ee 0x15540c581890b8e 0x85c31b800c927f 0x6b40d485ab0de2))) (q (q (w 0x1e1c1de88ff0ac2 0xf442be81d71782 0x162c3c185550af6 0x1dcc2c487850c36) (w 0x25643c54a75858e 0x17ec249862109ea 0xf1c53a861108ee 0x62c0c4893f0af6)) (q (w 0x16243c285550c36 0x162c3c1891f0efe 0x21e414c82c70ee6 0x1e142c587830aaa) (w 0xb1e16387730b12 0x42a43cc8850929 0x2e143c1488580ae 0x1dcc2c4858b0f0a)))) (q (q (q (w 0x6942d48b26923f 0x1e143d68ba6927f 0x2d925c2c58714eb 0x16a42b189b500e6) (w 0x26d63c181a50f0e 0x162453a4b65970a 0x85a53acb650ee6 0xaac0d485cb084e)) (q (w 0x15542d485630bc6 0x162c3c2878308de 0xb943b986810b12 0x291a155c78714ea) (w 0x36c3bf4a7589ea 0x18c4ec4b65857a 0x2e43b987850de2 0x3343c1858b0b0e))) (q (q (w 0xaf2378c4e1011a 0x1bc45b2478381b6 0xaac39b8189030e 0x2cfa155c2c70eee) (w 0x6a44a346f1869e 0x18643038a3696cb 0x16242d487850ca6 0xb843b98a81123e)) (q (w 0x1ddc1ab87790676 0x1e043bf8737058e 0xb1c3bb8b3f0556 0x2cfc1a78a0c8557) (w 0x1ddc3bf82ab0f16 0x1ddc39b8783058e 0xaae0c48187058e 0x247e2e38613129d))))))) (q (q (q (q (q (q (w 0x23ec1a7878b176a 0xb8c3b98779167e 0x6240c382ab05ca 0x26d2155c2c70eee) (w 0x1cdc2c487730b0e 0xaac506877f01b6 0x1ddc15e834f0f16 0x26d60c48187058e)) (q (w 0xe744d8828715c5 0x283615587870676 0xb1c3bb89b5167d 0x1e14378891e936b) (w 0xb1c3bb878b136a 0x6240c388fa936b 0x283425f839c95c7 0x1bc419d82ab0f0e))) (q (q (w 0xb1c3bb8ae30ef2 0x155453942ab936a 0x1bc60ce81f8897f 0x1e2c1638ae30eed) (w 0x283634182aa936b 0x28343bc86751369 0x61c3c142ab8556 0x13f433047838312)) (q (w 0x169c31f49b58c42 0x1e0c0628736941b 0x19b239bc2c70eee 0x21bc3bf47838c26) (w 0x61c15e80d10e6e 0x1ddc571878b0312 0x72c566486f858e 0xb1c59f87768397)))) (q (q (q (w 0x11dc06884a694e7 0x14d427a85fb057a 0x5b43c08755099a 0xd3c1cd815302f6) (w 0x171c3c5862114e6 0x1e240c58189030e 0x186443787790556 0x61e1ea82c70eee)) (q (w 0x15ec3068b9f150d 0x22fc0e58941030e 0xf5430c8787050e 0x61e437877905c2) (w 0x16045758045150d 0x61c1ea82c70c32 0x62c2aa8bb08317 0x1dfa0c3c1870ee6))) (q (q (w 0x16ea0c3c1870e6e 0xa6a0c5c67d0b8e 0x42a0e5c2e10656 0x645d0429b82aa) (w 0x227410081f90076 0x1e1c17081a50396 0x1e145df886f0ef2 0xda44c942ab830e)) (q (w 0xb1e59289e31282 0x61c3c282ab1759 0xaae1b788e6830f 0x61c3ba8185054d) (w 0x17345b441858312 0x6260cf8200830f 0x244a253c29d0595 0xb9c34f45bb878e))))) (q (q (q (q (w 0x1cde2e789d28d3f 0x14d2137c26f12f1 0x1054269475589fa 0x13f40b285348ee7) (w 0x10b42f889128eeb 0x186c4c5477794f2 0x1dfe14e89a88ef3 0x2d523c0c44f0a6d)) (q (w 0x4443a040e581ca 0xebe1d785528223 0x279a2a9c675123d 0x184c4f847418cf6) (w 0x1e1e30d89a48f0b 0x22c23c4cb430221 0x16445a4478b8c3a 0x22c62058a4490df))) (q (q (w 0x2b12403c005100d 0x19f416348e78c26 0x247e2fe89f6858f 0x160a2edc6790bb5) (w 0x201a2bfc57f0bfe 0x1014473458380c6 0x16242c58822900f 0x1cac2c3872c91cf)) (q (w 0x25e6053897e8e5b 0x297a4bfc193113d 0x34568498b833a 0x269607e87be9327) (w 0x241a4f3c197054d 0xa0c2f649f18cee 0x1b9438149f78b62 0x109621286588e07)))) (q (q (q (w 0x2932522c4710a99 0xbcc15c4a4d8c2e 0x36c08342f385e2 0x18b433c878294e7) (w 0x2a0e4138a828f07 0x2b1631686170c21 0x2b362d883450cb1 0x7f2568c0d50929)) (q (w 0x1e92571c05f039a 0x1bd42834b258b16 0x133432145078d6a 0x13a627486568deb) (w 0x139e23484e70a91 0x127a582c1611609 0x25f259fc039007a 0x19825a1c61907aa))) (q (q (w 0x198a5a4c6270a02 0x1b4c1e64b55978e 0x140428188aa96d3 0x19dc5264b85830a) (w 0x14dc20a8534973f 0x24c60c28930882b 0x1f5a4c4c1851311 0x61434547d7830a)) (q (w 0xe0c280028d17 0x1a4234bc1850d2d 0x61434a4691830a 0x1ade0c286b68d2b) (w 0x1aca35cc1850d71 0x61434746b3830a 0x1abe0c286ae8d1f 0x2afa105c1850415)))))) (q (q (q (q (q (w 0x6144554abf830a 0x2a9e0c28aa69157 0x1afa194c1850651 0x6144ff46bf830a) (w 0x2bfe0c28afe93ff 0x1f0a5aec18516b9 0x113c2f64185830a 0x2dc37c47c384ba)) (q (w 0x17c0e681fe9743 0x2eb605f8768974f 0x1ab634a86ad0385 0x2ec63e485870f95) (w 0x1dcc36ac6d50ddd 0x2ed634a86b68ddf 0x2efe37082651155 0x2f0610683bd0369))) (q (q (w 0x2f1611982270bcd 0x1a6e02c868b0d35 0x34003800b0e85 0x1a5c1fe4bc7903a) (w 0x2f3e0af8ade979b 0xe825e8c4d916cd 0xd7448b417d82fa 0x3dc2504bd3837e)) (q (w 0x1092243c4870c3a 0x64c15344238846 0x1cde39b8a40884b 0x22fc0ff806b0e29) (w 0x7fc00d81f897ab 0x2f66304865097af 0x1bb635886ed09a1 0x170a5edc2d7126d)))) (q (q (q (w 0x71c48d4bdd8482 0x19ca48dc2c91212 0x186c42d4bdf86f2 0xa3c06d82ba90b7) (w 0x2f8e0e7858497c3 0x2f962c582870f41 0x2ede2ce8599176d 0x15fa4f7c61b13dd)) (q (w 0x1242bd4be7878e 0x2fa62ce859b0afa 0xf3205ec0bd0e9d 0x2a0a367c6d90d9e) (w 0x16243d04beb8326 0x6f60de891697db 0xb325f7c0b30d99 0xb2a5f8c2cb165e))) (q (q (w 0x2cbe14c8a2d165e 0x19aa5f9cbb7104d 0x36c5324bf58c26 0x186440884fd17ef) (w 0x166c2bf857b036e 0x36c24c4bf98b3a 0x2da634b8b6897f7 0x25325fec6210c79)) (q (w 0x2a0a4a6c2d3078e 0x102c2078bb717ca 0x17e45a04405880a 0x1f3c06d840b857a) (w 0x15ec0db81cf078e 0x16745ba88110afa 0x2d7c2b04be58b36 0x11ec2fd4b5f8ac6))))) (q (q (q (q (w 0x300606e849497ff 0x1b32520c6131481 0x3061ec80b10182 0x2462601c4e30a89) (w 0x256248cc0470086 0x25662cd859f09ea 0x30165db858b104d 0x5ac0924c078f42)) (q (w 0x11c021891902a2 0x8541c2840f0012 0x2a41d943858426 0x36c4a24025804a) (w 0x2bc1d9440f89fa 0x2fc3a740af8176 0x1f8c0af81650eda 0x9741c740bb880a))) (q (q (w 0x19cc1a784050fc6 0x2ec2cd859f0c26 0x24543e74919903a 0x204430c857d039e) (w 0x2ec48c883b09fa 0x1f8c12e859d0b36 0x2ee40e8c07080a 0x84c413888d0ac5)) (q (w 0x8562ce8599042a 0x22362ce859b13dd 0x1db42bf8385015d 0x1cbc0b2874f02be) (w 0x1f3c1ab838f02ce 0x9742cd883b111a 0x301c20287e3103a 0xe164a582b8815f)))) (q (q (q (w 0x20ec1ab80af036e 0x301c44687cf0176 0x1db2057c4050fc6 0x57c0b287b9017a) (w 0xd3c0db838f122e 0x2bc30986730afa 0x167c40e888d0f9e 0x1f8c12e859d0b36)) (q (w 0x1b32057cc07080a 0xc6c3b680c7016a 0x19cc41b834f0716 0x166c2cf861313e2) (w 0x2bc20287e304ba 0xac205acc0703a2 0x14ec47d8303051a 0x7c40f680b51076))) (q (q (w 0x1f8c603825d036e 0x28545a040b5880a 0x3043a740bb81b6 0x20ec40883570176) (w 0x15fc3098619078e 0x16742cd80b50afa 0x1db205ac4050fc6 0xc54189883709d2)) (q (w 0x16642cf838b0606 0x2f620287e304ba 0xd5c41d86130ce5 0x3062cd859f069e) (w 0x2bc05a80bd0f71 0x2be20287e30182 0x2d2a05ac47f0e45 0x1f3a05ec4e108fe)))))))) (q (q (q (q (q (q (q (w 0x2be60380af111a 0x184c41d83571179 0x1a9c11086ae8183 0x20ec1ab8384818f) (w 0x166c30d8be283db 0x166c2bf44e98b3a 0x6dc5a281ec8b3f 0x166c27487cf0b3e)) (q (w 0x301c20287e30b3a 0x2fba0f6c0af09ea 0x2f943a784e98186 0x301c0f683d90af2) (w 0x15e4060857c8af3 0xf5444688110f9e 0x2bc27a81ed078e 0x1f8c2ce859b180e))) (q (q (w 0xb7c5c340af880a 0x7b626187748183 0x85641785870429 0x2fca202c2990595) (w 0x92c45545798b0e 0xc1418886b88b3f 0x7e00f81368d9b 0x1c8e1a780d105a5)) (q (w 0xac23b6c165071d 0x7cc0ed488d8c06 0x15e441741db8076 0x1794057c0af03e7) (w 0x18fa45ec59b0b32 0x13f433249198c42 0x262250ac35713df 0x6341544989898a)))) (q (q (q (w 0x2e1e1a78b8697c7 0x17925f7c1930545 0x2bc2cc859b0cfa 0x301e4ff86b297e7) (w 0x11cc4088baf0e5d 0x2fea5d7c44f07aa 0x2ebc5fc4bfb89fa 0x16642cd80af0bce)) (q (w 0x8545d7cbf31076 0x1b6c0698104842b 0x2edc41385510bf6 0x131426584fd15ae) (w 0x1cbc0b185390a6e 0x18843fd858f08e6 0x166c05785e7089e 0x8543dc828f0b32))) (q (q (w 0x2ebc4178bf31076 0x8565d7882f17da 0x13d427e8a4f1021 0x11cc39781630a6e) (w 0x166c05785e7089e 0xb54597458f8b32 0x8542c787ce8db7 0x1a1c40e8bf31076)) (q (w 0x8563f18683106e 0x163e27f85bf0cc1 0x8563a782151179 0x1bfa3dcc4e312dd) (w 0x184c5f247cf8d1e 0x11bc3448579105e 0x2bc2cc859b0bce 0x14da3fdc639070e))))) (q (q (q (q (w 0x179c0ec844f12b2 0x20bc3098be90afa 0x14ac0b286890b12 0x16742cc82130b36) (w 0x1e8431c8387015e 0x2eac40e42138ff6 0x2bc2cc859b0426 0x166c2f282150e9e)) (q (w 0x7ca109c0af0b32 0x20442cd859d16ea 0x179c227853709fa 0x1a0441d881d02ca) (w 0x2bc2cc859b0cea 0x85410985e5106e 0x1d3c05785990b36 0x188c255863c83e7))) (q (q (w 0x85642582a68427 0x1d3e06a80d90d2d 0x1a323fdc1651471 0xb6c1d14827899a) (w 0xbc016840a906f 0x1abc35348bd81b6 0x25be1a7838c92b3 0x1ada4acc9590385)) (q (w 0x20da56bc35906a6 0x6dc15f483786da 0x16642cd8baa965f 0x1cba40ec81d015e) (w 0x113c239853702ce 0x16642cd85e7103a 0x132c2294599815e 0x1cbe06f869088a7)))) (q (q (q (w 0x7ca5d5c44f07d1 0x10c0a444e989d2 0x2ede0db8916975f 0x20ec274861317d1) (w 0x15e4417859909fa 0x13a22ccc811103a 0x15e441780af117e 0x1e842cc87e305ce)) (q (w 0x20bc5ba81f3180a 0x2be2cd859d0af2 0x7ce02880d9020d 0x2bba274c519173d) (w 0x140c2498579886a 0x112404283e28b33 0x15322cdc3eb013e 0xe042a9459d82f2))) (q (q (w 0x1f8e2d2863e8f43 0x1e0a408c6c306c1 0x189431f478386ea 0x20762b982be8c4b) (w 0x20ca417c8770f79 0x20ee167861b0c2e 0xc9e193820b0d81 0xcf6550833d13b9)) (q (w 0x1b0618881950551 0xf9a3f1c3190fc5 0x1843804aa188de 0x2b6656c857e96eb) (w 0x1e5216cc2d911b5 0xdbc166479585ba 0x75c2c048db85ba 0x187c54782cc973f)))))) (q (q (q (q (q (w 0xdac10b4a8f8bfa 0x2f9605782cd06ca 0x17ea16cc29905b1 0xaa22cac5970b2a) (w 0xff25f4c18f0622 0xdb41cf4bed8c4e 0x2bc2e287c897e7 0xa3c0c788448b8b)) (q (w 0x2fe614583a0908b 0x12a422c1931089 0xbc43324c05810a 0x15545a24c098c52) (w 0x13a44154c0b8b8e 0x236a606c7c9102e 0x185c16948db8c2e 0x1d6c1a087be981f))) (q (q (w 0x304e2d485689823 0x18f260ac64f0acd 0x17143a44c178be6 0x1a4c3dd45c58fba) (w 0x279260cc7bd0f66 0x16a4452830317c6 0x1a0434187da9837 0x86010890e983b)) (q (w 0x243e30b836f1449 0x307e0c7831d0551 0x2fd2052c0dd0149 0xdbc3364c218b8e) (w 0x1a043d84c238c2e 0x309e3028560984b 0x27c2614c6810f8d 0x28124f8c6130baa)))) (q (q (q (w 0x16dc0d74a0581ba 0xda605783689857 0x238a10bc0af042d 0x2bc42e48e3815e) (w 0x1d86057876090bb 0x24aa49cc0af1271 0x2bc19a492b815e 0xcc60578330866b)) (q (w 0x260a4a0c0af1281 0x2bc4934983815e 0x26660578998924f 0x231a436c0af10d9) (w 0x2bc1bc48c7815e 0x248e057892286f3 0x274a4e7c0af139d 0x2bc48549d3815e))) (q (q (w 0x242605789089217 0x27ea003c0af000d 0x2bc4d349fb815e 0x25d60578974934f) (w 0x9fa460c0af1181 0x2bc005427f815e 0x36057800c8017 0x299a3ffc0af0ffd)) (q (w 0x2bc5674a67815e 0x2b060578ac0959f 0x2b822edc0af0bb5 0x2bc5794ae1815e) (w 0xb1e05782c695e7 0x268a4e4c0af1391 0x2bc54f49a3815e 0x2e060578b80953f))))) (q (q (q (q (w 0x2272589c0af1625 0x2bc56d489d815e 0x2dde0578b7695b7 0x62a4c9c0af1325) (w 0x2bc5ef418b815e 0x24ee057893a97bf 0x246a39bc0af0e6d 0x1e0c3da40af815e)) (q (w 0x20d23c1c7a90f7a 0x5ec3a3491b946a 0x1c3be4c2d82e6 0x30c607c82c8985f) (w 0xc92619c3550d6d 0x3438843258d1e 0x30de5bb8c35800e 0x9dc4d0c5cb1341))) (q (q (w 0x343804c3983aa 0x3400587129877 0xa1c41b4c3d800e 0x5b40bd8764906f) (w 0x31060e38940987f 0x19bc52d85cf1305 0x310e1ba867d050e 0x30ba622c5ad06d1)) (q (w 0x158a623c00d0016 0x15a2624c1a10b5a 0x1be2625c1a10b5a 0xe8a626c007001a) (w 0xd9444e4c4f913a 0x27ca628c3a5073e 0x314419789d3113a 0x31461c18b5a93e7)))) (q (q (q (w 0xe0c10b4c539216 0xa7409c830098ab 0xa8a057c0af042e 0x2c61d41398be6) (w 0xc4435b4c3b800e 0xc6c3ab4c57860a 0x3e407986fa98b3 0x317609c864098b7)) (q (w 0x1c6262fc1610e31 0x22aa0b8c16902e2 0x314c54e4c618622 0xde45834c538cea) (w 0x13e0278108960f 0x318e138827d042d 0x47410b4c6583f6 0x2f6e0d28bda98cf))) (q (q (w 0x31a61be8377042d 0xe741368279015d 0x1345d540af86de 0x287a5d5c10b0a6e) (w 0x3a635c51f0a4e 0x31b6003800d0016 0x65618881950545 0x1792637c29f10b5)) (q (w 0x3132638c5c704fa 0x2c61a4c4d8016 0x31ce1b28216986b 0x1ff263ac29910b5) (w 0x70a63bc85b0c1a 0x5ec3e34c798486 0x31f60e68c3098f7 0x27ca63fc06311e1))))))) (q (q (q (q (q (q (w 0x2172640c68502f6 0x1a7e34f83a504f2 0x1d0a639c36b18e5 0x302641c0f301f2) (w 0x11742a440c198d2 0x321651e838a8a93 0x309e58d85a9184d 0x7e2643c7510e92)) (q (w 0x31da644cbd7036a 0x2b841d048cd919a 0x322e112832498ef 0x2232646cba51281) (w 0x23425d1c19d1746 0xa646464c8f98e6 0x251e0d08946991b 0x2802648c5cb0af9))) (q (q (w 0x412500c2171252 0x17442f44c9381b6 0x242c3278271192b 0x16e02d8a2a992f) (w 0x85a515c6811635 0x3843884c998b6e 0x327602f87089937 0x16a64fc04903b9)) (q (w 0x46c0a6405b84f6 0x9ee070877c829b 0x198a5d7c047175d 0xeec2b44ca1848e) (w 0xdec6314ca38b56 0x135c2728c46994b 0x32161ac8c8489cb 0xfb41f8843f07c5)))) (q (q (q (w 0x32a62de857e994f 0x32ae0d383c10ad1 0x326a656c5ff0ac9 0x3843844c9b81ce) (w 0x261c1d94caf81ce 0x32c60db82bc930f 0x32ce07980f90e01 0xaf435fc2430d7d)) (q (w 0x169a65bcbe1196b 0xdf416947cf8f9e 0x32e623285ec86fb 0x2f3235fc31f0d7d) (w 0x32a25e6c3cb0792 0x22404f4ca9878e 0x30ce1a88c329977 0x184c2ea8383129d))) (q (q (w 0xcbc42e8c4e929f 0x1a7e0b9869f067e 0x1d3a627c26d1181 0x324410b4cbd80a6) (w 0x31a4169860d053a 0x541544cbf8c36 0x16c4639839c9983 0x2ba661c2db050e)) (q (w 0x2be16d89f30c5a 0x30d22cdc0710b35 0x1952662c51f0a4e 0x31c0e14cc7866a) (w 0x21160c88844818f 0x27f2664c2511181 0x332e316866b0896 0x2212666c163125d))))) (q (q (q (q (w 0x135c61b4ccf82c6 0x265c2a3854b1616 0xc0c1544c3798f6 0xe8c197827e99a3) (w 0x9fe1b68177134e 0x30d24d3cc7b1615 0x269c61b8cd38a1a 0x307c3eb49a7932e)) (q (w 0x30de2e4857e983f 0x32fa66ac5b106d1 0x8c404e4cd783aa 0x9be038826e8463) (w 0xe7466cc5b110b9 0x17242f54cdb8ca6 0x2fce0b98bf299bb 0x159266fc24f0afd))) (q (q (w 0x1792615c5611856 0x27242e3855319aa 0xf040d6856499ab 0x338e022858099c3) (w 0xeec4c984590bd9 0x158c2b0862f15c2 0x339e2c5881699cb 0x18146724ce98f32)) (q (w 0x33962d489b1084e 0x2902675cb251055 0x17542be4a418baa 0x274c57088b499db) (w 0x239c2d489b1065e 0x162c3a448b58c5a 0x33c62c5878c99df 0x162c4154cf38f66)))) (q (q (q (w 0x33543d28ce519eb 0x20cc45a879c99ef 0x33e66728748916b 0x274c19f83691481) (w 0x320616d8c809483 0x31da4c5c98b18e5 0x313c1d04c7790ba 0x33ee06d8c7a989f)) (q (w 0xe7267ecce51055 0x71c6444cff85b6 0x8ec60f4c8985b6 0x340e2138ae09a03) (w 0x179431785c9143d 0x8bc11384231362 0x15542b18b5f0ac2 0x16243ee87df0b52))) (q (q (w 0x30da211c1df0b16 0x16c4638456387a2 0x85c49d8cec986f 0xeec2da4c718c26) (w 0x337622c8cdc8b6b 0x178a676c5af0bd9 0x341e2e58d0588b2 0x109c3178217143e)) (q (w 0x337a684c5a91362 0x172c2f185e507ca 0x15841dd8d091216 0x16243ef855516ca) (w 0x172451143e58b52 0x16c410b4b658b8e 0x18c4557865919bf 0x85a684c6550c0a)))))) (q (q (q (q (q (w 0x8a42f24d0b86f6 0x4842604d0d8b62 0xfee2e483fa8243 0x85a687c24f0bc9) (w 0x11646234d118efe 0xd242e78b129a27 0x95c6874d15866a 0x345e1ab838c9a1f)) (q (w 0x32a268cc1570ec9 0xdec62a4d1b836e 0x115c28b854298ab 0x347e63487609a3b) (w 0x3262690c0e90225 0x31a46884c998c62 0x3132688c6570b6e 0x18145af4d238a3e))) (q (q (w 0x22841514d258ca2 0x349e42282a29143 0x2122028c0510211 0x2c2c2728547132e) (w 0x265e4a7833489cb 0x1952694c51f1879 0xa444554997932e 0x195464c86589a57)) (q (w 0xbdc1a54c99866a 0xdf60ea837c9a5b 0x15922eac5d50ef1 0xdf21e0c3c10046) (w 0x93c0ed437d8c36 0x12fe30c84be83b7 0x326a3bcc2d718e9 0xb7c5714c7581d2)))) (q (q (q (w 0x2e9e16f8ba695c7 0x2aba3dcc16f0f71 0x185c5ef4aaf8c36 0x2b9630c8ae497bf) (w 0x2925b4c3ab16d1 0xb8464640a5852e 0xcc61988a00852f 0x1a7a155c67d0555)) (q (w 0xb6c4f9469f85ce 0x280633a8d1493e7 0x2f32367c3ab0d9d 0x1a0c6614bcd8756) (w 0x2a3e3048a8e991b 0x2e3a19ec3750679 0x19e40574b8f85ce 0xf961f28422815f))) (q (q (w 0x292498ca691261 0xb6c15540a588f6 0x16e0b5805a8557 0x344219ec67d0679) (w 0x27c45c04c9b866a 0x147c5b349f193fa 0xdec56749fd8a4e 0x347466985429987)) (q (w 0x143426b854299a7 0x19643188cde9a23 0x34be19a8d158caa 0x34c60b48c750225) (w 0x6f25d9c1a51765 0x182416941bd869e 0x32943374d338bfa 0xfba652c5cd030e))))) (q (q (q (q (w 0x2f242e14d3580c2 0x253c66185529793 0xc024a7c6750c5a 0x55c08243018246) (w 0x34e616e89a29a6f 0x34ee0af81650e69 0x30ba137c47304dd 0x1ffe28587ff001a)) (q (w 0x2c043cd4c2f8a2a 0x162440c4b0191ce 0x16243a54d3d8f32 0x33bc39c4d3f8e72) (w 0x1e942c488329a83 0xe1468d86669a87 0x2a0a1c2c4fd1226 0x115c25e4d119a22))) (q (q (w 0x351e2c587c89a8b 0xd5c1c24d498f1e 0x17fc30682cc9a97 0x15545b08b269a9b) (w 0x353e1ec83b296c3 0x19d42a98c3706f1 0x318c1088c70986f 0xdec5a2851f1aa3)) (q (w 0x19d42a985c716de 0x161c4194d538c5a 0x161c3da4d559056 0x20626acc7b31aaf) (w 0xd3c3334d5b912a 0x15fc30685bd05a6 0x12541e380d10b02 0x357627e861b1226)))) (q (q (q (w 0x1fce16f87f31199 0x1da2466c56d0925 0x1c226afc8331402 0x161c3a54d6181f2) (w 0x161c3b34d638e92 0x242c50b82169acb 0x35a630286549acf 0x31c26b5c50316d1)) (q (w 0x9ea6b6c60d053a 0x2ef4165427b81ce 0x192c3278d67038e 0xa640d28569195a) (w 0x192e5ed834505ae 0x14dc505842d0dc1 0x29e4432464f882a 0x34ba432c8430cc2))) (q (q (w 0x1ca43b284ef1872 0x30e653c8930977b 0x3540824d6f8be6 0x35ce06c81049ae3) (w 0x1b0415481970309 0x2e6c2568492832f 0x1252368c6d10dae 0x1b5c36884ad01b2)) (q (w 0x2e6e56b838c895b 0x35d607c80f30ef9 0x30aa6bbc62f0ca1 0x15541de88ff0046) (w 0x16a45b083a69af3 0x13642758c4c874f 0x301602e8c049af7 0x35f60eb83d901f2)))))))))) (q (q (q (q (q (q (w 0x1e0a6bfc36f1995 0x25823c1c4f509fa 0x1d4a6c0c4f5121e 0x360e27a84fd121e) (w 0x1c5c1a0815d0e69 0x54c1b6827f073e 0x2e362778b8c84ff 0x17aa6c2ca4110c5)) (q (w 0xa2c4e98d878b96 0xe646c34d8994ce 0x11bc1248d0913a6 0xe6634284e10c36) (w 0x9ce1d082731181 0x13ac5b289251a3d 0x1dd429c844f09b2 0x79c1544d878986))) (q (q (w 0x186c6844d8b8722 0x2a3e27e8a8e9b1b 0x361c6c583031b19 0x361e085810501a2) (w 0x34423989f71a3d 0x361c66781050e3a 0x13bc43487d293ef 0x315c3ad838f06b2)) (q (w 0xc0c1828313154e 0x1546c580d50d2a 0x1f340f9810b020a 0x21a64fb80010f4e) (w 0x14d43d284f51499 0x200c42749f78eea 0x8dc32848038c5a 0x200c3d28a8f0caa)))) (q (q (q (w 0x34468f89f70986 0xbb4434878f020a 0x36243994651870e 0x13d427e844f121e) (w 0x108c66785350a72 0x1ccc2398d88909f 0x2b1a434ca110aa6 0xe5c15285eb0be6)) (q (w 0x19521cbcd8d0606 0xe5c3b08a8f067e 0x1c721cbc4fd06da 0x14dc22783971b12) (w 0x414068886909fa 0x213c2618423199e 0x335c4e943978ca2 0x3442618d8d067e))) (q (q (w 0x1e446c081050a6a 0xe5e3288491072e 0xc0c6088d0113a5 0x7cc38f8923109f) (w 0x1e9c3e682eb199e 0xe5c00087bf0f1e 0x59421143978ca2 0x274c0ea89a08ca3)) (q (w 0x2a6c14583a110d3 0x9ca4fbc36d0c72 0x9d41d04ac78682 0x21a266bc3411a5e) (w 0x335c38c82730516 0x54c32889f706da 0x2b1a139c15902c6 0x1c6c3ab836d09de))))) (q (q (q (q (w 0x5940a982730f22 0x248a139c15902c6 0x1efc175871f1822 0x5940b1815904e6) (w 0x174c3394273872e 0x14d43b884f50702 0x186c3ae8c6d0eea 0xb3442b814a872f)) (q (w 0x41429a80d109ea 0x264c61581b28ca3 0x25c0448239000e 0x35340c1890d012a) (w 0x34430d852b0ca2 0x25629a84f5020a 0xe043f3843d0f79 0x2543b04097869e))) (q (q (w 0x136427e8397012e 0x192429a84eb09de 0xbb4261864d0c8a 0x2e720c1c10501a2) (w 0xb341a486090b62 0x6ce176861b0ec2 0x1db434a8305154d 0x20bc41c8805071a)) (q (w 0xd3c3048a8f1102 0x16c432b42398702 0x2e6a1cbcd1f066a 0x1eac3d487bd0d2a) (w 0x10f633a82a50f6e 0x18242d886570606 0x86430d82cd051a 0x29c42f989ee8c8b)))) (q (q (q (w 0x195c181838d087a 0x19141a782390b62 0x18e40c18d1f0432 0x42c02a81f304e6) (w 0xbb408280d101aa 0x1d5c04b80948307 0x13ac27784d90eea 0x347c261864d0c92)) (q (w 0xbb43c8810501a2 0x8343048396812b 0x2a3c1cb42399a3e 0x8e443b87a5087b) (w 0x257a11ccd1f041a 0x19161c682a5069e 0x25411c87570626 0x1e343c8810501a2))) (q (q (w 0x186c13982ed0306 0x60e3bb8536812b 0x25613986830129 0x25411ccd791a91) (w 0xe0421e87e6812b 0xbb468f81b3041a 0x32437e443d89de 0x252421e80f901e6)) (q (w 0xf64602443d82ca 0xa34169464983ae 0x9cc341843c8c9b 0x1a0c3c8443d812a) (w 0x59421e8a628ca3 0x25631c8273012a 0xaa459381930e91 0x16c432b8303045e)))))) (q (w 0x97c2188abe84e7 0xd3c1c788d30cce 0x105426182730ec2 0x13f454785350a6e) (w 0x2fa43a681110ea6 0x2738e7e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(11,515044718053547161499015979150),(14,13960265861),(15,8117414157133615939717),(16,98967322140813),(18,109414628679814),(32,113260906021007),(39,144128933447737351),(40,184665178586136583),(45,779215654804922503),(58,9445746397715199426717),(59,4026982453),(60,7674638256169058181253),(67,936844940499099788),(69,1153051260939149481),(70,15369732311),(73,15504023716),(74,5132021612429883136213212755050521),(75,58035486821996053745893405),(82,47832447008787),(87,9408978994413086105769),(90,139103322169540),(93,391851654649405465),(94,139103322169477),(96,824253301151547545),(99,2150187976193350061137708989063174),(114,127008022667411),(136,548888),(138,869287647956377735),(143,127007553347780),(144,75566055071195379099197597),(150,15839568036),(151,15101255815),(152,292768064666312729),(153,127006747459719),(154,1153061706366836926),(156,67623992074276),(157,1139548159779504316),(166,8191210140627708829838),(184,88520953921552),(190,77378373754336014173970577),(193,4685909895568966672416),(194,262463237818372264577114095620),(195,140754602811568),(196,6789194547778630516869),(197,77078319199902630703136940),(202,454899300049502253),(203,262473816140708872359621541894),(204,10773132750418941878276),(205,10773348923201055662084),(217,42041521078742813830787621823611863190),(221,247725470047715335),(222,860244157368016937),(225,10847144907794660253702),(226,10847144912193109417990),(229,1031430430090764457),(233,7010591510958125006983),(237,126455716831369),(240,1108007568822427798),(246,8154032891064450818073),(249,47831507476487),(261,1806001728584532012),(264,9445804942310728138925),(265,68726725271643),(266,423386197285699606),(267,12483674284),(280,62870636653088118829883534),(284,9335092932878594801718),(286,122060220588185),(290,30239925592079),(292,140752589652128),(298,1144045712428351662),(311,96218610139281),(313,190088477502246995472985114868463405081345880572035096),(317,810732055700734004),(319,5192923314532166053416879282987032),(331,9076667382909313130665),(333,15944596463624),(341,1148524020133863584),(346,9076626847212990808211),(347,8449559153044570308740),(355,1148524020201070752),(356,855785096552431766),(360,1148524020133961878),(364,9408663735840623763606),(377,33539064520742),(378,441397847553171511),(381,9261292448533922095272),(382,981889732597473426),(383,15101100168),(384,9224358429639392583858),(391,8523224525001905701000),(402,262462633392378466706752110620),(403,307041168638452088749129302044),(404,307041168527758110209454997532),(408,1148517422460141725),(410,139100905914525),(414,1148553159809441949),(417,9224371956933029675165),(419,828762947488784519),(435,999917328669024391),(436,140200686117036),(444,140200551833772),(446,1040432131183337622),(447,9076874545743393079471),(450,69820151992636555179573303),(452,2398355981899418304541),(459,5132068669567098786296319607808150),(460,1139537714418819255),(467,76473081517835373604405416),(468,8449559153044570308761),(471,224307217989731),(472,108311694327940),(473,109411205955716),(474,116008275722372),(475,124804368744580),(480,15369781381),(486,1468229558850871302),(494,15369633990),(497,1035945575865442438),(498,9445872502351981969449),(505,35737819324445),(506,184724061036560),(507,7932955736241568268438),(509,135255434215631),(510,15053020595190753755202),(512,112709740839044),(514,9076653869361651949734),(515,113809252466820),(517,3210048751038498021398),(518,120406322233476),(519,4685909891719199383577),(520,106115154387079),(522,53332622811168),(529,9445872482010211549225),(530,55528894382121),(531,1153060608197230779),(539,38387453479846891496267846),(541,9445602264933595545769),(553,563003284902903825),(574,1751949738842415122),(579,122060220588179),(591,122060220711062),(594,123709488226454),(595,9076653871010986516646),(598,551275048751903001356574278560723528859673),(606,1013430876397756576),(607,130857387729111),(622,139102919516317),(626,9445872500152154193972),(627,9445746397714998100125),(628,140204712927415),(632,1148557008301424797),(643,311992929976338370547801489474),(669,571992890830938160),(671,1013431975909367965),(676,9445746397716005118112),(681,140204712976574),(683,15436906723),(689,15503843494),(698,68723033915421),(700,572025878461669447),(703,130857387475110),(705,8523422683936004055175),(711,572024229798355023),(714,7181320242),(716,572025877991931983),(717,569517103277352646072947966097),(718,1153045214430625937),(719,2251609936497372893390938420232236),(723,1639370194458083372),(730,139103590695117),(733,896286151345365074),(737,1648378493358686254),(738,76472970526553827111780376),(746,1148544913941913775),(747,140200014946457),(749,9408979023550479843512),(786,68726724984891),(789,140203236540623),(797,14430101639),(802,609122116668293274852361936928),(804,1040432129304043655),(805,9335083933376122888361),(806,9076653868810755031091),(807,2576128492272010077792053984731152),(808,1157564203729944616),(823,1153061708313116862),(824,869295895434567815),(837,1751936540138848260),(838,436900847075696665),(839,1751958533056086060),(840,1787965337157812228),(841,140204712960220),(842,1823994134176776196),(843,1842008532686258180),(844,9224412492627606724791),(845,19948751844240868136501252),(847,1153060605781155993),(848,3318043),(850,3252517),(852,3252519),(853,3285287),(854,252559716987521837668862312452),(855,1769972931565568044),(856,14352044320389790793794),(857,1783483730447679532),(858,14499618272979467206722),(859,1819512527466643500),(860,1842030525603495980),(863,311998672742776795077575876647),(864,55529699713069),(869,3350847),(870,15089914069593136472110),(871,32040297760945562395926534),(872,551275048751903001356574278560723528859654),(874,12876304794493026664514),(875,14942340130748496445506),(876,14610298737421724516418),(877,609136019684333933426464112808),(878,1837518131762454546),(879,3219821),(880,32039854998555396720312336),(882,3318097),(883,3252585),(884,3318109),(885,3318111),(886,262472305979671133941301526556),(887,2515281262251981717995589676318748),(888,6789217067426303516838),(890,563009333559263261),(891,80273342496875),(892,756685010740740136),(893,1026900988382969956),(894,864771401797632064),(896,1134987379439861884),(897,2990417),(898,274854729019115366590001463342),(900,1143994578694602878),(903,963850593599782998),(904,819735405523927094),(905,1035908187637710950),(906,684627416702812184),(913,9076622340864583655447),(914,657604719426961424),(918,126459139194896),(919,119989097627488584571437060),(923,9408979023550479843517),(928,140202833838287),(929,1008886589873487968),(935,15089828501747556081668),(938,572010485164728352),(944,8523251547150365327510),(950,436884902143983641),(953,12839492372788973019164),(954,4685909894469454929945),(955,4685909891720273322016),(956,1040432131384615062),(957,15369691343),(958,810728206269186100),(959,9224227824150620070045),(960,114905475432480),(961,626452065303857769845063417908),(962,1148544913740587177),(963,1040432681274720431),(964,5839020087),(965,7932928714643804070023),(970,9408708772936409096342),(976,140204712976567),(982,127008693756039),(988,123709488234653),(992,828755250907390102),(993,140753326710833),(999,32947139744644019507281964),(1003,262463237818372264577114382342),(1009,563017030409134125),(1013,15369633928),(1015,15369773192),(1017,8523283071797061427332),(1019,1040455772025577638),(1021,4612122903329531928601),(1022,1040455772025577641),(1023,77077323039681759478710324),(1024,114362364010649),(1025,1153061709319733421),(1027,140203236368577),(1032,14462814842529937571886),(1038,4095641094161963606038),(1043,563003286043729945),(1051,1153027619761234080),(1053,55617340012335922936791142),(1055,463924093772251215),(1056,69827377741886),(1057,69825297276990),(1058,21103644531929143198848045331077283846),(1059,130857387319462),(1060,1013432525396541492),(1061,51682885394454),(1062,34088551882774),(1063,344397826783214093423803973877841780875270),(1064,1148539965200285846),(1065,17114521753),(1066,571992890495352854),(1068,1067452076055625780),(1069,8523224525002509721750),(1070,12953575596),(1071,869295893421146248),(1072,55616233081574214498517032),(1073,1148557007965921468),(1074,1416263395516091977576176722392774765560995872),(1075,140752589668572),(1077,1148557007965921461),(1078,1153061707843354796),(1079,15053034108739421585474),(1080,15839584485),(1081,1153051260871901359),(1082,9408663724294946341006),(1084,572017632124526614),(1085,833250047998476328),(1086,833201119059836952),(1087,7932955736791659724950),(1089,127008023134358),(1090,22542136057873),(1091,118210855846020),(1092,14765670605),(1093,1153061709319864508),(1094,1112492474403037348),(1095,571992890495377430),(1096,572024229194113079),(1097,1148557008301686972),(1098,125359358795872),(1099,6789090952340602093596),(1100,7010469897823791005838),(1101,10268082204),(1102,106115355779241),(1103,3691421732),(1104,787363113913812902760973451300),(1105,92369244815400),(1106,1153060608197492924),(1107,1153060608666992819),(1108,139648245415988),(1109,262470492037476332793191841836),(1110,140203773083820),(1111,1148557009240989885),(1112,1148556458747240655),(1113,13356146822),(1114,77380587543771592656928870),(1115,9076626847213796114495),(1116,9445881489759491457177),(1117,9408695262688423854230),(1118,391843405828792327),(1119,1040432680804884615),(1120,9445872497403912134830),(1121,833250047327371304),(1122,13758939272),(1123,105015844151461),(1124,12012978229),(1125,572010484829126688),(1126,499956189795901522),(1127,1071983718196240553),(1128,7010591510958125162646),(1129,69825498669118),(1130,950360688727212182),(1131,9445872500154973159629),(1132,1153060608801546416),(1133,9408708772937214402710),(1134,140202833739929),(1135,869294245496037512),(1136,1153052360450875589),(1137,9445746390018014355616),(1138,9445872477612233072813),(1139,15436906537),(1140,1153060606787821737),(1141,4685909891719199383574),(1142,7932928714643804045462),(1143,9371635123209427206198),(1144,869295894495019144),(1145,563017030140600349),(1146,13154000905),(1147,135254830145686),(1148,69827377725500),(1149,571992890495352870),(1150,628941247698974383220416757902),(1151,15369781412),(1152,1013430876397371487),(1153,1679496),(1154,5570527285),(1155,9445881522749001547998),(1156,9408668240540568223894),(1157,139100905971886),(1159,1148557008100139191),(1160,32989040255012),(1161,572010484829143110),(1162,571992890495336480),(1163,34088551882790),(1164,69827377856572),(1165,16912310364),(1166,571992890495377446),(1167,9261305965378909757502),(1168,1148518522240155798),(1170,140753461969069),(1171,9445868003702574022860),(1172,140204578291884),(1173,1153027619828400285),(1174,103912238432348),(1175,184665178586136593),(1176,38387896237737305700835372),(1177,10133700633),(1178,92369245487144),(1179,846777897297813668),(1180,571996610207115187458072174742),(1181,1040433780048076967),(1182,131404458352762),(1183,1139537714687156393),(1184,106115557138606),(1185,1148538865957093533),(1186,572008834085085206),(1187,1139536614974136489),(1188,864776896871931929),(1189,69825297104947),(1190,609126650398519927660924878935),(1191,140204712976565),(1192,30240126844950),(1193,13960323208),(1194,125909249327237),(1195,47833453846550),(1196,262474118076930293647676858374),(1197,68725651243059),(1198,68725651243061),(1200,9371909852130196578344),(1201,1126035161940942995),(1202,1148553160883421371),(1203,8523260544995784310824),(1204,7674606730971398152334),(1205,292766963879641105),(1206,8264789916147530276873),(1207,105007723020320),(1208,562985690770677785),(1209,140753461944496),(1210,77380661164111953577377937),(1211,69521019982603231002017926),(1212,135254360244371),(1213,9076811512392852299974),(1214,1108009218089869510),(1215,55529028624425),(1216,118210789040275),(1217,106115557081245),(1218,8412562077158187901096),(1219,74356280539203979342659716),(1220,21104030009139818081447655068085469228),(1221,9334921801040758481065),(1222,824242854582878340),(1223,810733703222796349),(1224,828754151395762311),(1226,1153045214430601376),(1227,77380661434362019234676893),(1228,1153027620096901280),(1229,9076870067985174544455),(1230,828750302635278469),(1231,63777626210742464689619076),(1232,8523220017554390302865),(1233,1139516820946346144),(1234,968379483134885942),(1235,633901772974109454007328833590),(1236,9224227824150620029085),(1237,1153060608667295932),(1238,9408708773487305965734),(1239,1108012517094375535),(1240,1153060609606852796),(1241,1108012517093875847),(1242,572025879535558743),(1243,140753462108336),(1244,1013430327111630998),(1245,77379960255393895804166304),(1246,127008962699430),(1247,8523224525002509566087),(1248,936845490254913671),(1249,8523251547150365376687),(1250,8523251547150365401238),(1251,1148541614467727510),(1252,140203236270257),(1253,16980435173),(1254,15101116552),(1255,9445746381770670342316),(1256,15369781453),(1257,139101174472878),(1258,9445881518900173586611),(1259,69827377872958),(1260,127008693616775),(1261,9297978754048064987190),(1262,9445881518899099844780),(1263,9298194926832661831741),(1264,1153045214564942031),(1265,9445602261634590810272),(1266,77380587570812985120686244),(1267,55528894382085),(1268,140203236155558),(1269,6752265019837868179496),(1270,6752319063033396625460),(1272,5192928284428645743145361986011356),(1273,9445872482560169549984),(1274,131400163344446),(1276,846777897163571333),(1277,633901773084789919550507647136),(1278,1148540514217426968),(1279,14647012062339038109700),(1280,1148557005885464733),(1281,1026926828717899792),(1282,47832917008403),(1283,34088551653395),(1284,118210453495989),(1285,572010485097168925),(1286,110016861820443817507520556),(1287,9445881522747390746814),(1288,106115690905654),(1289,869298094457921700),(1290,4686022487208918261815),(1291,1153060607593251003),(1292,9445872513898733019186),(1293,127007553347720),(1294,16980263117),(1295,981897982156210240),(1296,69822679752751),(1297,1144034165945630846),(1298,9408979023552426025150),(1299,1148524020469465248),(1300,7121289989799294664864),(1301,1139548160047980764),(1302,9076667383459068944534),(1303,76774722469722402436710526),(1304,14899929223),(1305,16912310332),(1306,8389484636),(1307,135254360342663),(1308,562985691710398496),(1309,68725651243067),(1310,69827176046639),(1311,69825296998447),(1312,1148557008704118973),(1313,436884902144081949),(1314,1153045214430232721),(1315,15503966423),(1316,122060220588182),(1317,1148557009711120606),(1318,1153061709319749815),(1319,14899929271),(1320,1148539963723669685),(1321,9298127387684947132540),(1322,30239858483222),(1323,563000535318634528),(1324,68725651284027),(1325,1148524020469465245),(1326,1153061707843240112),(1327,1139516820879220900),(1328,77380661164111953577566384),(1329,1157525168114368566),(1330,423386197419933718),(1331,139101174464657),(1332,8523702366),(1333,69825297104955),(1334,69825297129531),(1335,141304223744064),(1336,141295700901952),(1337,47832447000584),(1338,15503908959),(1339,108864805675144),(1340,572024229395554336),(1341,572025876515348512),(1342,108312969494662),(1343,1026920229836456036),(1344,8412530502476195242009),(1345,1026940575633997924),(1346,1148555359436914878),(1347,15503909014),(1348,2029367050631890780169),(1349,1135006621698670716),(1350,1148544913002389673),(1352,118210788319255),(1353,9445795929612170174575),(1354,572024229395554366),(1355,69826370846779),(1356,140204712566957),(1357,995374690807808016),(1358,140204712886460),(1359,981902929958592644),(1360,15101116612),(1361,269902968788186869195566759980),(1362,1837529677708247086),(1363,14905446628855839596585),(1364,4685864843627626668057),(1365,8412508017467434606692),(1366,571992890025566240),(1367,127008761110703),(1368,981902380337037398),(1369,9445602263833748349104),(1370,125358687567913),(1371,14757962747159199006766),(1372,9408947493957323702462),(1373,118211594346631),(1374,114362968227976),(1375,21103644601263457654040081686669410348),(1376,1148553159809441964),(1377,1819515279198765102),(1378,9408979012556504359090),(1380,127008023117960),(1381,1153061707440586897),(1382,1153060607593193645),(1383,9445872513896452366510),(1384,423386199231766547),(1385,77380661402830224773333190),(1386,563017030140698653),(1387,14905541226988472623148),(1388,8523287566048020906046),(1389,1148517422661345425),(1390,121502545199136),(1391,563003286043754525),(1392,12953534641),(1393,824251651548455047),(1394,8523395679381877997718),(1395,12147802140),(1396,114362498031751),(1397,74357461319984127709347974),(1398,8523251547150365376678),(1399,69827377872990),(1400,52292129844532700460974216),(1401,9445881518900173734033),(1402,1076486769141743812),(1403,140754603188429),(1404,1153061709118619823),(1405,792726454291169289),(1406,463906499438460975),(1407,144296838723706290810476723457673614475268),(1408,15436906664),(1409,1148547662855405744),(1410,292766964148019217),(1411,631423775762676315618001911977),(1412,563017030878896181),(1413,140752589545632),(1414,1035945575395221638),(1415,1035950524204638342),(1416,121509995135112),(1417,9445881522748464226476),(1418,756688860172288040),(1419,1139548160517742812),(1420,122601385640006),(1421,1153060609606852828),(1422,1153047412648550576),(1423,64985961599428849659052072),(1424,950343643813716100),(1425,828750302635163783),(1426,139649252048997),(1427,129757876101284),(1428,129757876101316),(1429,824251100920053800),(1430,99517077700648),(1431,91813382119446),(1432,140204712665245),(1433,628931877380093160382171701288),(1434,15369732306),(1435,1035925232349929606),(1436,140753327890608),(1437,563003285842878496),(1438,140752589668512),(1439,122060220211335),(1440,391858252256043033),(1441,127008694296791),(1442,1148548762367180998),(1443,9224480049372071608498),(1444,69826371084375),(1445,14765670533),(1446,436899746758762521),(1447,562985691106394148),(1448,53328260309014),(1449,53330676228118),(1450,572017629976780822),(1451,1108003719927685270),(1452,140203236311206),(1453,1153061707239112879),(1454,2576128490155799620174094440783916),(1455,8707894651362471149736),(1456,8707903660211597377704),(1457,7563957791726800871560),(1458,1076487319165960318),(1459,981897982155882520),(1460,3763487110841554223108),(1461,140751381332143),(1462,15301369897),(1463,1153061709118496990),(1464,69825498636355),(1465,68723839262773),(1466,9297848144166145523836),(1467,123709689569415),(1468,1153061707440578750),(1469,1153051261006373040),(1470,572025878461554743),(1471,423386197889835033),(1472,9445872513898734149806),(1473,1040449725517054102),(1474,2576128491667288936085707345477676),(1475,828762947891437631),(1476,572025878662783005),(1477,15101214925),(1478,1153060608667033757),(1479,1153061705292783769),(1480,9445872513898734166173),(1481,563000534513369133),(1482,391858251249369095),(1483,1153061708313141438),(1484,140754602811582),(1486,1139548160517439645),(1487,9076838540037124972679),(1488,756691058054692904),(1489,74657958578269128305721480),(1490,74356059178275094828277929),(1491,824255500174696583),(1492,1108007568553951367),(1493,7305793412048569499673),(1494,126454105686044),(1495,999908529421893767),(1496,126459139506230),(1497,1139536614974202025),(1498,262463237744553761983627837444),(1499,91813382119477),(1500,1153052360450580625),(1501,4686035998007800373303),(1502,633901773195609995025752227856),(1503,17614096561584327188230061121174118446),(1504,887308094383890564),(1505,16980304077),(1506,130855843766437),(1507,1008926177124515936),(1508,1472738107891236910),(1509,13893140616),(1510,262474421489161483201370275844),(1511,563003286044024861),(1512,9335047910078071111704),(1513,572013781216305199),(1514,571983915231563073497886507032),(1515,828759099802173573),(1516,1153060608667254963),(1517,1031427681043259561),(1518,1648378493358686257),(1519,9408965508355497320620),(1520,391847256133115929),(1521,11073454133),(1522,74356059178275094828253334),(1523,130857387212871),(1524,35737685041193),(1525,68916815426303677304217637),(1526,123315119627687931564097602),(1527,454896551270432809),(1528,609136019573626447386241253544),(1529,9445602263833815474329),(1530,9445881521099197178046),(1531,423386197419933721),(1532,9445602264933595349137),(1533,4685909891719534927897),(1534,69827377856604),(1535,549493036447842323),(1536,423386199232012307),(1537,1013431975908999325),(1539,2150098843603716468584700197396484),(1540,69825297096763),(1541,140203236565190),(1542,9335079391288017813558),(1543,9408695262138332397718),(1545,139103590449316),(1546,76473007717346079250292900),(1547,68726725247027),(1548,8117378109642684268596),(1549,9445872502353862098997),(1550,141304223498304),(1551,262463237818372264576912957446),(1552,1153061709118496958),(1553,9445881521098123124919),(1554,1157564204535513140),(1555,1153060608197492932),(1556,1157564204669730870),(1557,76473007717332334281031812),(1558,106113677393944),(1559,9408852910117267865652),(1560,855785096552431751),(1561,14905446628856175190060),(1562,981897982156128310),(1563,1148557008704037033),(1564,314473645979557527896218501152),(1565,1135026966690889852),(1566,1035947774888738918),(1567,106113677393948),(1568,7121294493398921978023),(1569,1148539963723554973),(1570,1148548212476879039),(1571,981897982156111924),(1572,125909249401001),(1573,125907236135081),(1574,981897982156013608),(1575,633901772789642017670159474848),(1576,140754602934447),(1577,1148557008100360373),(1578,17114325164),(1579,14905446628856040955950),(1580,6198808639032118452264),(1581,1026921330488934500),(1582,563000534983155748),(1583,5756032705080064180249),(1584,17614096554156082120668584884350394414),(1585,12483698857),(1586,837762450564874376),(1587,95669055627419),(1588,12819292332),(1589,1148540514217754688),(1590,981897982155915292),(1591,8523224525001905586323),(1592,9408879933363091505321),(1593,106115691372716),(1594,84122774044726),(1595,9445602263833949601952),(1596,10847144917140509089798),(1597,869294794445946934),(1598,855785096552456327),(1599,869295894495019143),(1600,1139534413736370345),(1601,1008906931979452512),(1602,572024227247915055),(1603,77379369905517797554552856),(1604,564558995337248886891071504553),(1605,269902967459890680502558244892),(1606,9335119960524209971369),(1607,58337460022479933414908054),(1608,1108012517094187174),(1609,47832447057945),(1610,9445795929614452129967),(1611,633901772826603069157905178793),(1612,9445872502353861918877),(1613,76473782494107423305220253),(1614,76773025234156882953797758),(1615,1035937327917416615),(1616,572024227046481959),(1617,15369609380),(1618,1153061707239252137),(1619,1035945575193837702),(1620,127004733988935),(1621,129757741392005),(1622,135805055565988),(1623,1143998428126150782),(1624,91812912316438),(1625,1135007721545826428),(1626,2555846072693576652372803670343702),(1627,171519926963825246001728762837231802195990),(1628,140753327726768),(1629,7674777876553801015432),(1630,123615875086315979421130761),(1631,1040432130780610710),(1632,32988905676805),(1633,77380661434362016550002862),(1634,1148540514217672758),(1635,9445872513898734010525),(1636,9445872497404113551537),(1637,9445881522749001294014),(1638,436871705521209361),(1639,53329065615377),(1640,12684009508),(1641,77379554481075717401919542),(1642,1153061709319823553),(1643,77380587498735597859897501),(1644,139104127295679),(1645,77380587633843586546991280),(1646,140752992198832),(1647,139104127238318),(1648,125909249466501),(1649,9076838540037124710535),(1650,1153060608197271740),(1651,125359358738473),(1652,125359359328352),(1653,139653278924926),(1654,1153060606788083888),(1655,125354526449688),(1656,98967321616436),(1657,125356406538292),(1658,139653278580777),(1659,77380587548275193626820734),(1660,77380587377135656591196184),(1661,58337386136381010359820311),(1662,77380624540842532847730788),(1663,77378373754336014643888297),(1665,9445872502352050094257),(1666,140753462198479),(1667,1153051262482768047),(1668,77380587615850080905953463),(1669,140200551760044),(1670,1153060608801218733),(1671,140753327480999),(1672,633901773084934047934401052772),(1673,981899631423553588),(1674,1153060607593250990),(1675,571992890830938144),(1676,8264843959344669401113),(1677,127001042673703),(1678,140752589652175),(1679,1040432681274671254),(1680,828762947488784520),(1681,9408843893572164190248),(1682,633901773380099974107588034728),(1683,172881056005568493751888534610895322628102),(1684,9408875428115539132518),(1685,2150158270771006118239079124811820),(1686,7084410015749225414812),(1687,1153060607593136285),(1688,6789108968388379574326),(1689,1130507972356915350),(1690,114362498097287),(1691,35736074264598),(1692,1139516820879048857),(1693,702645111263600673),(1694,126458870956128),(1695,126455112728600),(1696,125355601100824),(1697,139653413142654),(1698,123709823770784),(1699,125356539822121),(1701,69820151992636555179597879),(1702,1022421581367271574),(1703,127006948868228),(1704,5192928279894472853236560499785897),(1705,1148557008704389289),(1706,139653413634174),(1707,126455917617204),(1708,126459139489844),(1709,126459139850336),(1710,69822218338743176177311826),(1711,76473044444180145037426716),(1712,9371770231199187894398),(1713,126459139260440),(1714,125354795393052),(1715,9445872497403442348204),(1716,1153060608063275196),(1717,314467601092159989074599395332),(1718,9408879909723121746089),(1719,314467601165978487270509215776),(1720,47830903496723),(1721,47830903496711),(1722,824257697989820468),(1723,1153060608667255003),(1724,1139537714687148200),(1725,1139532215585407016),(1726,127005875118215),(1727,77380661434359818600587447),(1729,626455997301391756410382639128),(1730,1148557008704340161),(1733,2398346974699693801481),(1734,9445872503453373661367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727957,get4 s2727957 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727957 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde427a8add1005 0x19d4316855316de 0x9ce39c8273087b 0x2dc06486490e29) (w 0x57c0b387350e2e 0x167a139c73f04e6 0x21e423c8843086a 0x29b420a84950932)) (q (w 0x10f43a9482f89fa 0x10f63a68111105e 0x3cc39a80c90e29 0x34421e815f01f2) (w 0x1cfc1768be904e6 0x1932139c7390e76 0x274c1528c7303aa 0x10f630d8303067e))) (q (q (w 0x14d426186831b19 0x1cec139843d1b06 0x20be1b68bf88c9b 0x13bc39a815d0e2e) (w 0x10f442bc1531b1a 0x13642758b6690d3 0x1934341886890ef 0x1cf4139873b01a2)) (q (w 0x30242cf464d812a 0x36143a988791086 0x105429b84c3085a 0x11e43a681110a6a) (w 0x26bc43c442d892a 0x10b442b86790ea6 0x64c18187490aaa 0xf1c15382a5031e)))) (q (q (q (w 0x360c32684991096 0x1ce439e861b04e6 0x167204ac0950e76 0x208439984e108e2) (w 0x1d941898d8a84e7 0x10b627084ef0fb6 0xb341a781e9071d 0xc0c30d86550c12)) (q (w 0xbb421684231b16 0x26aa0f4c10b01a2 0x2f6445b442d8b62 0x10b41818237071a) (w 0x1e443cc8d1f09c2 0x186c17680d103d2 0x1a0433a882083d3 0x2b5c553838e846f))) (q (q (w 0x2fa46c58695060a 0x1a0460e881b0fda 0x36406a8055046e 0x1e62216c1e90216) (w 0x2540f4842d0d02 0x5e461284e483d3 0x1ec408580570e3a 0x8e404a81e90f1a)) (q (w 0x13bc40141e9820a 0x8e641087651a3e 0x10b6270889304e5 0x7542748c990ee1) (w 0xa340c9883b181a 0x10b418182a50552 0x8e62b5823909c2 0x182416785b11271))))) (q (q (q (q (w 0x26ac6b486550c0e 0x612216c4e10c36 0xcd42c9825f0ebe 0xd3c0ea86630716) (w 0x17cc0c882cd059e 0xc0c15282a9051a 0x55c11c8bbd085a 0x108c30d8be902c2)) (q (w 0x18144d9423985da 0xe5c14187430132 0x83409b80c9028a 0x6cc05b807b0692) (w 0x1ca43b28d1f09de 0x55c340861b05da 0x30740a98161028b 0x7a40f980950472))) (q (q (w 0x26cc04c41b381a2 0x18243068657045a 0x2660eb8085059e 0xd2403d80c90efa) (w 0x347c38e8759016e 0x1ec40b0815709c2 0x25406881b30f52 0x186c0f4815305da)) (q (w 0xe5e0648c828367 0x1e1c66f442d8eca 0x26ac32a86090c62 0x35ac24b459d89c2) (w 0xa942fc82931096 0x13a4139859d0606 0x108a139c42d0ad6 0x25411c827302ae)))) (q (q (q (w 0x15c0f981e905da 0x8e60d9810700aa 0x51602b81530289 0x15140c984f50429) (w 0x13846bc84710fba 0x2faa10ac7db0e42 0x212c09b82a700fa 0x151427a850d0286)) (q (w 0x1c9209bcd4508e2 0x13846bc81370192 0x10cc5b4413780ae 0x17e4149884b092e) (w 0x9ce6bc87668287 0x9cc07c80f3026d 0xa9c15281930606 0x55c0a2842d0286))) (q (q (w 0x54c04a8239042a 0x15402b81f303d2 0x4de2b581b3020e 0x212424a84771439) (w 0x1384238854509ea 0x15c09b87b10e3a 0x54c04a81b3020e 0x26437c413783d2)) (q (w 0x2dc1a4807b0192 0x1ee270861b1a3e 0x1d5c03d80c91655 0x1e640b081570e36) (w 0xbb404a81370f22 0x291203dc1e902a6 0x58438f8c2909c2 0x54c03d87c70f7e)))))) (q (q (q (q (q (w 0x20ba03dc09503d2 0x15c04cc7290d06 0x34421e87990216 0x10f404c41378f62) (w 0x75469940998f62 0x5161d086551182 0x5543b284ef0d06 0x10f41b681370132)) (q (w 0x2543d8807b01a2 0x64c04988168133 0x1540a182a7031a 0x4de0f9856b020e) (w 0x54c0bb896d0215 0x1e643d881370132 0x51204cc09500f6 0x3441b68137887a))) (q (q (w 0x6ce34284e1028b 0x64c5228d790e55 0x15c02a8143054e 0x13842b581b3020e) (w 0x13920a1c1f30d0a 0x50e0a181b38d0a 0x138432a86071695 0xbc5b441e98d0a)) (q (w 0xa4c42584970866 0x7a418182a50bf2 0xdb409b8b2b0022 0x138434281450ad6) (w 0x50c3c68145020e 0x2640bd868509c2 0xe1c427402f80f6 0xe9204cc7cd0002)))) (q (q (q (w 0x41209bc39f1992 0x26409b815319f6 0x1f1c0f984e10d0a 0xbc3c787a705d6) (w 0x1d22017c09500f6 0x1ee1548193074e 0x1ea04cc4e11b19 0x1cec04a874709c2)) (q (w 0x26203dc02f0e72 0x1cf403d83030d02 0xbe01780950e8e 0x85a03dc20b156d) (w 0x11bc474409584a2 0x219a04cc1cf197e 0x353a0a1c249027e 0x183c14f87fd1696))) (q (q (w 0x8cc0fc41458c1a 0x18241ca8c730ca6 0x73c16d885b0592 0xd64630419393e6) (w 0x11e442182a514f2 0x29b420a85f90be2 0x31b20f4c4fd1aba 0x13bc105c4d909d6)) (q (w 0x8e66c68563042b 0x13bc3b287750ee1 0xc4c11c42738986 0x7b46844395839e) (w 0x7b630d87b10f7a 0x55c69b87230719 0xa941468239074f 0x73c30d81ed072a))))) (q (q (q (q (w 0x252429a41ed986e 0x342427e84c309de 0x186c0f687db0fce 0x97457d41ed986e) (w 0x2ef211cc3910216 0xe9c11c816502c2 0xa94154828d031a 0x32fa1cac1cf0c36)) (q (w 0x113c474842d9266 0x1ef40b284fd0a6e 0x30dc0e783950f62 0x1f9c4828d5c872b) (w 0xc0c1ca87a90fb6 0x7b60e78c3703da 0x1d744a480971995 0x13bc26c84eb143e))) (q (q (w 0xf643fe40978cb6 0x195c0cf86050e12 0x2dc13e85b103f6 0xe560e78771197e) (w 0x29a46ae83ad03d1 0x9cc1ca41e989fa 0x13408280d10626 0x73c0b281e90216)) (q (w 0x7a45f1823883d3 0x15f20f4c1cf02ca 0x181430f8d33127a 0x186c65f85b10cae) (w 0x73c1398765072e 0x23241d3439583d2 0xe5411b43978626 0x73c1cb867503d2)))) (q (q (q (w 0xa244d041e98c36 0x5843b28729066a 0xaa40c6823902ca 0x186c1cb81e90606) (w 0x11e443241e9839e 0x13f420a8d5d0be2 0x1eac3d887bd02ca 0x15ac33a81e90f6e)) (q (w 0x69c4aa41e9839e 0x7b21cac5550473 0x25320f4c02f03d2 0xd3c2de857f108e) (w 0x35742f888430cc2 0x29bc1d3c61b09fa 0x7b40f487db039e 0x18145c041e9805e))) (q (q (w 0x1396270824883db 0x13a61db83b30ff9 0xb0c634819f061d 0x167607c80f309d2) (w 0x167e0a9868109c9 0x1a040a186810131 0x2660f4802f09c2 0x12c20f4cc57032d)) (q (w 0x12c628084790c4e 0xc76185831d0d6d 0x414068843d0325 0x64e34189f302a6) (w 0x1ef2057ca41015d 0x73c0c987b1074e 0xbc04c80af1902 0x64e2758cc48133))))))) (q (q (q (q (q (q (w 0x28443098d85144a 0x181c58b443d8fa6 0x334c2d7c5af143a 0x1936270868108de) (w 0x184c33b851913e1 0x9843b646538c5a 0x1a740f48ad700b2 0xe36080030d2a)) (q (w 0x1b040018d6f13cd 0x272c3e4400382ca 0x42b584fd0006 0x36406a810b0f9a) (w 0x7b2001c165020a 0x154c57c8b6f0326 0x18b430986751aa6 0x19343e380030fa6))) (q (q (w 0x2643d381df0f7e 0x14ac4d34003805e 0x4140a980598d0a 0x64c67d80588327) (w 0x336466b40598a56 0x1d6c34184ef171a 0x1643e3815302b2 0x85c4e98a168327)) (q (w 0xa1c2f588e90b96 0x14d422784c314c6 0x10f427e81930a6e 0xc1c380590f8e) (w 0xe01786390132 0xe341a7814305a5 0x1a046848303028a 0x138439e81cf0c36)))) (q (q (q (w 0x16601780030b3e 0x1cfa04ccc370ea5 0xe9a02cc00300b2 0xa441524143839e) (w 0x1cf40a18098828b 0xc01780590e8e 0x16143068aec80b3 0x210c1e385bd069e)) (q (w 0x186c24a849910f2 0xb2c4748c728133 0x2f54465829f089e 0x1d1c341828704fe) (w 0xb6c0e7861b0732 0x124a057c0af0ea6 0x199c42185bd1336 0x1cf405780588327))) (q (q (w 0x31a001c02f0006 0xd741ad87e1117a 0xaf44478a7300ee 0x36c147889f0576) (w 0x16f45f380ba805f 0x36c59780db16aa 0x1ec4270865280b3 0x1ef4057c0db16a6)) (q (w 0xd5c02c40c78f52 0x15ac01787a900b3 0x1340fe402f83be 0x63415e8a73036e) (w 0x31c06d828f113e 0xc15982e9005e 0x11ec2ca86ae805f 0xbc40e186ad0d4e))))) (q (q (q (q (w 0x90c00a88bd0442 0x2f8415e8a7300ee 0xacc000828f113e 0x346c43c40c781b6) (w 0x7b65fd8a6503d3 0x54c0d987b10f06 0xe1c06d856b020a 0x9fe05b877c8367)) (q (w 0x77c06381b3005d 0x332a1ccc56b0006 0x13642758c4706ea 0x1ef433c86131b0a) (w 0x77c01780c70732 0x31a017c0030ad6 0x36c147889f1512 0x11c448089448733))) (q (q (w 0x2bc3d884e10f7a 0x36c082815316a6 0xe640d987a8815f 0x25d20d9c56b14e6) (w 0x6cc3de86791482 0x15c38e80af0f52 0x4140a983990f1a 0x15ac01782eb14e6)) (q (w 0xbe00180db0566 0xc44154821b0721 0x6ce2778996815f 0x7b627e80db03d9) (w 0x22aa1ccc32f15c1 0x140c1238b670826 0x224433183df0a02 0x430f862f123e)))) (q (q (q (w 0x6dc1ab874d0566 0x247406487150276 0xc0c2788753016e 0x1cd42778311060a) (w 0x28543a9413b8626 0x352a1efc61f0c5a 0x10f61ab84fd1086 0x195421e86750ea5)) (q (w 0x1cd4277874707be 0x4ec181873f0626 0x1cec001873f00ee 0x279c356413b805e) (w 0x16dc01882470e92 0x245c15d8a050cc6 0x77c627834f10ba 0x195432c82eb0c3e))) (q (q (w 0x1dc6168303026e 0x1cec14782b30002 0x1a142708d850ea6 0xbc001856b0a56) (w 0x16e45b341378276 0x15ec2be83d11276 0x18c431786610b7a 0x19646b485fd0c3e)) (q (w 0x1c465d43df8caa 0x113c38b828509e3 0x1cd45b3815302ba 0x136427585350a66) (w 0x13f41ef84c309de 0x24c3a442858e8e 0x4ec142873912fe 0x1dc181889f031a)))))) (q (q (q (q (q (w 0xc017873b026e 0x361466588768007 0xc3a9861306ea 0xe12001c02f0276) (w 0x1262017c4fd1086 0x4de06f82bd006a 0xe09d86830005 0x1d7209dc4ef198d)) (q (w 0x341d8428582de 0xe161e283c30016 0xf0e1d381d51a5d 0x124a1e2c0f309d1) (w 0x1421d5c3ab075a 0x11e4370405181b2 0x333424a8879086a 0x2a9a1d6c4fd0932))) (q (q (w 0xf7e1c8838d06a6 0x12520d9c62d0365 0x1656280858588f2 0x244a2cfc47b1801) (w 0x210c33381b71952 0x16de1ab84fd11f6 0x6e61ae81b9122d 0x16e616f80e318dd)) (q (w 0x1d0a326c58b0fb9 0x26a329c0b30186 0x110c005469d810a 0x37c0dd441d883a) (w 0x110e35c8aa48377 0x34e2356cc730ec1 0x16c463b46c182e6 0x196632a86590c62)))) (q (q (q (w 0xb742edc36f0bb5 0x94c4e947238c2e 0x74a129c3a3074a 0x31ca0e9c9d30726) (w 0x1d861ce85ed0b62 0x2fba3c1c6171afd 0x1204247482f8626 0x17342f2483b89b2)) (q (w 0x359434985a90416 0x29942b78498909f 0x215e2c388248adf 0x213a432c0db16a1) (w 0x16243ab8b31050e 0x213e59888650ed2 0x274c5b384d910c5 0x19ba434c5cf0b9a))) (q (q (w 0xdd4427886913fa 0x16243ab484f95ee 0x21de14381f890d3 0x147c43188af0cdd) (w 0x2bdc6268d7b1103 0x2a0a448c3751732 0x18b443189b109b2 0x1364440489395ee)) (q (w 0x1a7c4488589187a 0x213c1ba8b9915ee 0x1954091834a909f 0x180426c84c11006) (w 0x4ec5cc866d143e 0x18b457b8c6b18a2 0x1734686888a8247 0x136410b8a1f0b62))))) (q (q (q (q (w 0x31440918b8106f6 0x18b4150884f18d6 0x23645d8413b95ee 0x314430b8cc49007) (w 0x1cde1ba89d30e6e 0x1c0068723019d 0x1cdc43184d9186a 0xdd45cc8b3115ee)) (q (w 0x48a391c13b0542 0x4ec39187bf0702 0x2bdc63541238542 0x48c3168b6f19aa) (w 0xb9c03988f08277 0x1cde2d48b608e47 0x213e277816d0cb1 0x1c22440c58719f9))) (q (q (w 0x71c46880f317ae 0x324c3e982db0822 0x274c3b8885d02b2 0x33fa457c341067e) (w 0x56464987d31422 0x1d4c457884f0ee2 0x1f22457c69f050e 0xb841ce48b78b0e)) (q (w 0xcec44048c1850e 0x232e2c387dc9103 0x311c10b851f18a1 0x2e6419d833f065e) (w 0x161c61e48d986ea 0x2364431889309b2 0xdd457b8cd51732 0x224e06d8ccc90c7)))) (q (q (q (w 0x2366170819d0561 0x1ef22b3c48d0acd 0x182446c48819102 0xb844608cdb10ba) (w 0x27ea474c33b050e 0x2d92480c17305c6 0x340c2f284d909d6 0x2c9441585a9114a)) (q (w 0x23a419d88811066 0x6c2440c8630f7a 0x2e620d8c8e51a06 0x2b3c50f837b86f6) (w 0x2acc4fc81b091cb 0x23a416a8a5f0532 0x8a42f441b18676 0xc4c3ad49058b62))) (q (q (w 0x1104482490d8f7e 0x247e4328738920b 0xe0c5c049238eae 0x13bc5c843838c5a) (w 0x309c31783849273 0x7cc60f493b9636 0xd044e987670476 0x24f63f888250606)) (q (w 0x32524a2c7371a79 0xcbe19789d315c2 0x185c5898905120d 0x142c5b749058b9a) (w 0xd3c27a8b7e92bf 0x25d62938c5092db 0x1ca24c9c9d31a29 0x4140a9815504de)))))))) (q (q (q (q (q (q (q (w 0x1f1a0aac99301b6 0x83414381551912 0x32446ad41559326 0x35a42fe87430392) (w 0xd0449c80c9016e 0x1a7c3a381550eca 0x356a0aac8e91326 0x11643b041c999ba)) (q (w 0xdd45cc4761850e 0x1cc22c83ee9273 0x2f1a4cbcd5b07a2 0x24ec4cdc4d909d6) (w 0x318c43982169343 0x16a43028631128e 0xa1c43989d28c63 0x8341438c8890e7))) (q (q (w 0x1c1e3548706928f 0x33a318c6311275 0x118c2a1493b814e 0x269e0e389d288c7) (w 0x29824d5c4ef0ec9 0x2b346b349af85b6 0x27be1ad86b69367 0x33541c381230f31)) (q (w 0x2e644ba8d0a93e3 0x27f628f8a8293ef 0x13bc3b44a058a4e 0x2fbc18183130caa) (w 0x20bc626479d8f3a 0x149c28f83830416 0x1e745b785530366 0x2dba1c1caf70c5a)))) (q (q (q (w 0xa3c1c18823140a 0x24321c1caf70c5a 0x19542d884ef1626 0x1e7631683031116) (w 0x30f2417c5271a51 0x314426c8acf06f6 0x18b43da882f18a6 0x147c629437b95ee)) (q (w 0x213e1a0884e921b 0x28161068277002d 0x28563b481590e95 0x1e343c781b10f21) (w 0x28960ac875a942f 0x1e92520c25f071d 0x1da522c7911122 0x5cc32c8a5f8606))) (q (q (w 0xa2c0378cba8cb3 0x14d422c815d0e36 0x5cc32c84c31af6 0x13f442787571246) (w 0x74c05986f89247 0x34e4061839d13d6 0x264c1b5827510f6 0x1a5a0e9c7910f1e)) (q (w 0x35cc1fe86e100a6 0x1054505810b1ae2 0x2c0243dc4fd0a6e 0x14d426181d30006) (w 0x29143c6892309fa 0x213c3ab41d38f22 0x54c69c873902b2 0x1e34491878f03a6))))) (q (q (q (q (w 0x247a0e9ca450f22 0x32c50b87571202 0x162c3c881d30542 0x21ac6358c5283a7) (w 0x3144472486b95ee 0x18b443584d918d6 0x21ae150886315ee 0x13f453480db0759)) (q (w 0x218c66a8122875b 0x1d22472c7dd1056 0x10543f883ad0cb2 0x13f429a84c30a6e) (w 0x1b0636087c8875b 0x24f41d08ccf1405 0x1f241b586c10e92 0x130c4c98275075a))) (q (q (w 0x2a0a1d6c4fd0a6a 0x1364275809f0112 0x1964145847300de 0x5640ae87490e56) (w 0x19660a9884f0ece 0x17140ac884f0ecd 0x1e6c1d681530cb2 0x2fea1d6c8e50fba)) (q (w 0x36c27e8ccd0c9e 0x1fc441289010e92 0x6c43e445c58f36 0x6c606587670b8a) (w 0x5644fd82e30e91 0x32c3b381b102a6 0x1f7447283ad0f66 0xe0a0d8cce903a6)))) (q (q (q (w 0x348a0e9cceb0b0e 0x2bdc1c08a4d1732 0x1d6a1d6c7a50f1e 0x1dc42938771149a) (w 0xeb22e2c4ef0416 0x74e0d881d30b16 0x18b45cc89751985 0x31346bd890c875b)) (q (w 0x1e943c68af7075a 0x74e0e9858b0c9f 0x91c21a8bc90799 0x252c15c89130ae6) (w 0xd5c06f88430cce 0x1be232cc4fd11d6 0x75c323857712c6 0xe9c2f685eb0186))) (q (q (w 0x2c04001861b1b1a 0xa84189839104ba 0x14dc22786590f1e 0xf0c580457789fa) (w 0x1e3c2bb87570787 0x2fc3ab45778cb2 0x57c360c7390c8f 0x1d5a2bbc57702ca)) (q (w 0x130c277853502be 0x15de2c584fd0aee 0x1b8445583171609 0x1ce4475c77711cb) (w 0x130c4d980c50476 0x282c29b8535082a 0x1e34065875702be 0x13f45368a6916e2)))))) (q (q (q (q (q (w 0x6c40e985770b16 0xd3c2a98b0083a7 0x15de0d88313071a 0x28043e485890705) (w 0x15dc3b384ef0caa 0x6c431681d30f36 0x15de05f87668707 0x5940af89018e92)) (q (w 0xeb44fe8c52921b 0x13641d68a82923f 0xe0c3d983ad923e 0x6c40e9890d15ee) (w 0xe4413386e08707 0x1caa48fc3131416 0x1d9a491c39104ce 0x130c3bb891f0786))) (q (q (w 0x14d429b84150f92 0x1e6c3f888250cb2 0x23aa1e1c4fd121a 0x29b429b84151416) (w 0x22cc2bf48eb89fa 0xdf42e581d501f2 0x1f2414c89b31602 0x2b741e187b30cb2)) (q (w 0x24341c1882b09fa 0x29020d8c1b103a6 0x6c467441d386b2 0x1e944f888628363) (w 0xcec69243838f22 0xf0e2d488a5067e 0x1c6c14584610bd9 0x130c6bd853502ba)))) (q (q (q (w 0x1d5c1c184fd0786 0x6c42d48791171a 0x21ac44087e68707 0x1cdc67b491f8542) (w 0x247c2118589116a 0x167c1ad8d268847 0x211245ac28f0376 0x22d415181bb14d6)) (q (w 0x6ee534828f0b3e 0x3416e81590e29 0x82c61a800b000e 0x13bc4e9832f1376) (w 0x6ec0a984eb09b2 0xcbe5b884fd0606 0x19842de8d030bd1 0x16a419789b10c3e))) (q (q (w 0x8d400b432f89fa 0xbe40a34017813a 0xa0c1a58d2d05f3 0x6ec3df80e9002e) (w 0x19822f4c2a10606 0x109c30f82171526 0x28142f488459362 0x57439f87210112)) (q (w 0xcbc3ae8a1f1292 0x13bc5b884fd0b52 0x113c0a984eb09b2 0x130c27e85350a66) (w 0xcec5b087b4865f 0xf0c1978ce50b52 0xe0c211858907ca 0xef460d432f8362))))) (q (q (q (q (w 0xef415789e48707 0x22942d4878d07cb 0x16243da44238706 0x229445ac7370bd3) (w 0x22941f284230706 0x25bc5cc43838b52 0x1e946bd875702be 0x6f45cc442389de)) (q (w 0x1dc410587690b8a 0x1f0c29c41bd89de 0x6f40af87c38722 0x16a418187370846) (w 0x6f61c184c30542 0x1dc40af83130f85 0x13bc2d481bd1116 0xbe20dec3830986))) (q (q (w 0x1d6c1a58d2d01d2 0xc0c00b81bb0506 0x22450288450542 0x1d5c10587351536) (w 0x113c0a9815f02ce 0x1dd45b885330a6a 0x16a431c81bd09fa 0x13ac27784c3070e)) (q (w 0xedc2b041bb8706 0xe140058007001a 0x174448541bd8b52 0x4d42bf8d428507) (w 0x242c128824f087e 0x6f414185e50bc6 0x13ac26c85a9116a 0xa0e1c181bb0c9e)))) (q (q (q (w 0x6a410b8d071a85 0x181451187bd0ace 0xa0c4d884271116 0xe0c27584d90b52) (w 0x9dc00b42838376 0x2a6c485808f08c2 0x57c0b387590416 0x130c31c875502a6)) (q (w 0x85a00bc4eb09de 0x118404481a9140a 0x1d641058a9b0ace 0x1d540a9815f02ce) (w 0x5c4d884270c0a 0x13bc27581bb0506 0x18e419783830986 0x251200bc1b10b52))) (q (q (w 0x23e0d880170542 0x16a404783e50f61 0x3412047c0170362 0x266c4a2890b0ba2) (w 0x5c0d885a9011e 0x34f42e48d04811f 0x5c04788a51336 0x1c5a00bc1b10b52)) (q (w 0x3052047c73502ba 0x1c1c2800d076e 0x6c627584d90016 0x11520ddc1d715d9) (w 0x105456b87770dca 0x98c133838d0a6e 0x5a105c4fd0722 0x1e9213bc52b0ca2))))))) (q (q (q (q (q (q (w 0xa0e29580170cea 0xe3456b82650dc1 0x1b5c45183130722 0x282c20a85370eee) (w 0x1e7c3c9828309fa 0x1db2141c27702be 0x25844758359147e 0x1e4c24886750f4a)) (q (w 0x4aa17cc15f0f3e 0x1ce2009c10b0026 0x14ac00b828305f2 0xa0e323812b84ee) (w 0xcc2c386d11585 0x2d24489849506b2 0x1ddc377847911a6 0x5943ba84150a6e))) (q (q (w 0x1e944b082830e72 0x5c24886390cea 0x1e6c3cf87930a56 0x1be2095c12b04ee) (w 0xa0e0b580791382 0x1932197c6d509a5 0x4ac29580170d06 0x15602a810a8697)) (q (w 0x2b0a1c1ca691071 0x162c0954385895a 0x57c189820a87cb 0x82c06287b28417) (w 0x20ac412834b0256 0xf9429580170cea 0x2392105c3e50aee 0x99c1c7835306b2)))) (q (q (q (w 0x13f450585370dc2 0x13f40c1426782ca 0x594133c2670847 0x2c040658002884f) (w 0x82c3a484270ece 0x1fc4412834b0256 0x14ac00b86751056 0x98c1c8412b87ca)) (q (w 0x57c20a420b862e 0x243420a431789fa 0x19d441584fd0256 0xf941a5852b002e) (w 0x198412585c28257 0xf962f888430697 0x124c24a80330d9d 0x16a443887de8067))) (q (q (w 0x5c13b85890d06 0x1dc213bc12b0a56 0x131c29a4427817e 0x31415b44ad89ee) (w 0x14d426180c3166a 0x75c02544c7877a 0x1d5c0af84c689a7 0x4aa2b3c2770256)) (q (w 0x21c43b444c7898e 0x159c2c484c702be 0x2fc09585a904ee 0x1ce417c8756898f) (w 0x14ac00b84c704ee 0x20b418b826685f3 0x350c3fa874b0ed2 0x16241de85610aaa))))) (q (q (q (q (w 0x131c13b82f91a76 0x16a429580170cea 0xd240d742678256 0x18145ce80c90196) (w 0x99c1de8c130ac2 0x350a133c12b0b52 0x19d42d4827790e2 0x5c095826709fa)) (q (w 0xe1c09140178a56 0x1a0c44041238d06 0x99e09d87e68257 0x19d4538815f084d) (w 0x2fc3ad42f98c72 0xb7c07487c0862f 0x2fc3ae4349862e 0x22e341808a898f))) (q (q (w 0x20022b3c6830d3d 0x116c63645d1877a 0xef42e884671076 0x30c63a464f8e32) (w 0x19460a980730226 0xd260a9815f0691 0x99a06ec0dd0e5d 0x198627e863914e2)) (q (w 0x4a418e80a50d29 0x116c50d40a580ee 0xc7630585b48253 0xb7c30b80e90c89) (w 0x18e4538813a88b7 0x19d4652413b8cb6 0x1b5634188e88b6b 0x23c13789d314cd)))) (q (q (q (w 0x23e0a98683109e 0x1b963f38a71115d 0x31a377c0170c72 0x21e4372472f8ae6) (w 0x5c0ef86390e5e 0x1ef2372c0db0932 0x1dde3b8872f8196 0x242a3e0c3bd07d5)) (q (w 0xa6416b8345160e 0xd642e148018c2e 0x1f322e1c8d31692 0x2302421c7e1121e) (w 0x211619d898b0d06 0x31f2438c0f31ac1 0x48c431488198d2 0xfb412b8c9e90c7))) (q (q (w 0x200c1de807311e2 0xa1c341856b1762 0x1a7c00b425785ce 0x11945e8469f8d06) (w 0xef40458873190e 0x1a7c6b18cf90b52 0x161c2b586390d06 0x20ec005469f802e)) (q (w 0x30c22c84650dfa 0x1f742e880b3077a 0x161c00b869f0e7e 0x19e466a88628d3f) (w 0x218e001874a9007 0xfb2439c0170ace 0x1cc05983bd1a9e 0x1a7c43948a3872a)))))) (q (q (q (q (q (w 0x196c33a826690e7 0xfbc1f285ba84cf 0x113c36880730e16 0x4dc29b8535082a) (w 0x99c3f384fd0306 0x1f843d487bf051e 0x5c34f886310e6 0x1b9453245bb8002)) (q (w 0x16f45a4469f81b6 0x21ec227832f0bd6 0xe0c29b8535082a 0x1bbc1c1c4fd0306) (w 0x5c31c82870d06 0x1b9640185bb0002 0x1bbe3e580c70f69 0x1efc330813b0d3d))) (q (q (w 0x4ee2dd86e50f52 0x1a4c54e8a5f1761 0x16ee2b585350986 0x2a0c330c4d91431) (w 0x2bdc2c3862d0b6a 0xc0c3e145b58cea 0x16a434989b10986 0x16d2372c6750c5a)) (q (w 0x13d43728bb1051e 0x15ac09d80170b76 0x136468985d08b6b 0x18e42da8d591832) (w 0x161c2b5865b002e 0x358a2ddc67515ee 0x15ac09d85bb0dca 0x32943308c3c8b77)))) (q (q (q (w 0x1f2c3da828f105e 0x19d457b862d002e 0x9743c085ea8cc3 0x2dbc1a784f5071e) (w 0x19d433085c70aa6 0x16ee2dd862d0276 0x15ac6aa86591761 0x14dc22785d08cc3)) (q (w 0xfcc2134781802e 0x19843c084fd0fa6 0x19643de47818276 0x1e0609d87810f4e) (w 0x1f0e39e86590ea5 0x1e062dd813b0f02 0x20be3e586591065 0x1acc0fd80dd1961))) (q (q (w 0x9741aa8351031a 0xc4c1c8838d0546 0x654039877113ce 0x16dc41c882b017e) (w 0x1c4206ec017051e 0xfbc06183d90166 0x13f40398537089e 0x5c41780dd0fa6)) (q (w 0x1e0443185bb0002 0x228c41740dd8276 0x16ec09d801701ba 0x1ed206ec78110c6) (w 0x3743d387bd087a 0x3763c085bb0276 0x311c69685ff1995 0x13bc26c8c4b0ac2))))) (q (q (q (q (w 0x216460c89b1077a 0x19d457b85b51ab2 0x5c31c865b0c5a 0x404001813b070e) (w 0x2d4a0cac58701ba 0x15b448942a381b6 0x21ec19784791692 0x13f42118775082a)) (q (w 0x18e415187cd0fa6 0x65406e813b0002 0x37408080030dde 0x21aa06ec01703be) (w 0xef4609413b8cea 0x1b543ee4195834a 0x16d62c38017032a 0xeb633a8af70759))) (q (q (w 0x325c2e68441120d 0x1a4c4d881b10bfe 0x19d431681a51766 0x6c62c38017075a) (w 0x16d400b81950cc1 0x1cfa0cac0dd0362 0x37400b80c50daa 0xeb636a87de8363)) (q (w 0xeb40f6812b0fcd 0x1efa095c2a1002e 0x6c409585b78daa 0x65406e80170276) (w 0x253c33a837a8257 0x10f43a941b18542 0x3740d8882f018a 0x1cf20d8c12b032a)))) (q (q (q (w 0x6c606e81b1018a 0xdee2a9896d16dd 0x6c4649894f0f95 0xca06ec19501ba) (w 0x1b4438583e50b86 0x41429b841501b2 0xce21184fd0eea 0x324c3e680dd0fa6)) (q (w 0x40ca812b0362 0xb9c129872281bb 0x1f7a095c2870d06 0x13f434f41959196) (w 0x48c0958d551ac6 0x48e00b8d59032a 0x287441d8459143d 0x6c61de85d10256))) (q (q (w 0x6c4047c08f0e7d 0x16a41de85610c16 0x6c600b81530246 0x22c5c684730e31) (w 0x11cc2cd42538d06 0xef412987210512 0x16a40d8815902c6 0x54c00b84910246)) (q (w 0x48c2da83ac8247 0x2892091c0dd002e 0x95c2d4873d171a 0x1efc53187cb1762) (w 0x37400b86390246 0x131c4f380a48247 0x13f4017813706ba 0x1f74133828f0fce))))))))) (q (q (q (q (q (q (q (q (w 0xc09587e10f52 0x3740a98001002e 0x31404740a58246 0xc45180a4811f) (w 0x48c00b80dd011e 0x2942b387be814b 0x37400b808f0006 0x7b42db408f8246)) (q (w 0x564150813b0eee 0x48c04781010006 0x2c32047c0dd002e 0x11cc4b483ef0086) (w 0x2966b1872d00e6 0x13bc3498659084d 0x1a4a091c0170c9e 0x48c39a87c309de))) (q (q (w 0x5940b380a502be 0x124400b80dd02a6 0xd2439e40a5811e 0x23c00b80a502ca) (w 0x11cc57940a581ba 0x1dc438c86130b8e 0x57c32c82f9017e 0xc18b800302ce)) (q (w 0x29406e808f02be 0x1d4c21e873c8247 0x29409180c5129e 0x23e06e808f02ca) (w 0xf8c005831d1439 0x174441d83ed087e 0x1792052c3bd00e6 0x274c646876104aa)))) (q (q (q (w 0xa1c3418803038e 0xb7c0ca807311e2 0x1244052808f002e 0xeac1c140dd802e) (w 0x268c6aa815309fa 0xb6c14386831006 0x5c31c81951ac6 0x3392091c0dd011e)) (q (w 0x1a0c63982cb134e 0x25c349412b85b6 0x23345a440978cea 0x21ec197413b88f2) (w 0x13f40c18535082a 0x13bc1378c9a8307 0x54c0b189490e42 0x1f9c27e813b0306))) (q (q (w 0x1f843ef873f012e 0x1814306812b0faa 0x312c32585610bfe 0x37409185a9077a) (w 0x25e04780170c72 0x1c8c2c180c30df9 0x73c16f85b9018a 0x1de407c83c481bb)) (q (w 0x3740018123819a 0x37600b808f012e 0x24fc2b087f30005 0x4ae2d48555072a) (w 0x23c00b809701ba 0x19542e68214812f 0x116c18183130f3a 0xe1c159862d0cea))))) (q (q (q (q (w 0x2b8c13e81b481bb 0xfc405983b1174e 0x13f429b844f0186 0x25c6ac80dd1aaa) (w 0xacc16f865100e6 0x3760628017011e 0x12040d8c0070769 0xb040f88ac5030e)) (q (w 0x185c3168963039a 0x357a129c67515ee 0x95e32d8a011aca 0xacc12b85c50ca9) (w 0x19d4316865b011e 0x94c068864484af 0x95c1898397020a 0x155c04780170c2e))) (q (q (w 0x3746b18d5902ca 0xd641c24253812e 0x60c4698b490276 0x2dc43ba8537082a) (w 0x355427e842314d2 0x358c0b2863904a6 0x19520c1c09701ba 0x19d44008ac50912)) (q (w 0x31a2129c2990c5a 0x1bec63e80631746 0x95e06682d70172 0x99e06681cd14fd) (w 0x99c12b8c5b059d 0x95e14c80cd05ae 0x161c3fa882d0065 0x60c1298d5504ae)))) (q (q (q (w 0x155c06e8d6302ca 0xce04b808f002e 0x179c10d85bd1141 0x97451f8ad70d96) (w 0xe341fe86d7089e 0x108c29b84150722 0x2dc40af8313095a 0xeda06ec4fd14d2)) (q (w 0x1364482800d0016 0x19d4349888b15ee 0xc4c15441838b52 0x7bc16942538f7a) (w 0x7be30685ff1a9a 0x94c06e8c691aea 0x334432b40dd831a 0x9cc39a42538c0a))) (q (q (w 0x95e295825309de 0x2dc0f780f9076d 0x37412b875918d2 0x304c2b0818d0306) (w 0xef40528cab1896 0x16a404b808f0922 0x7e204bc0170066 0xccc4858c63038e)) (q (w 0x25c16b81a517b6 0xce04780170066 0x13a4187819f0181 0xb7c2dc858300e6) (w 0x23c01981cf0006 0x23c0198123002e 0x5c019812b002e 0x1fe43474017811e)))))) (q (q (q (q (q (w 0x3640cd86a30d16 0xaa411f82910526 0xe341528105015e 0x42a019c3130722) (w 0xc4c019808f9982 0x25e00b8d3c8067 0x138458b86071669 0x25e58085a9012e)) (q (w 0x16ba060c17b0f21 0x12044a140dd89c2 0xfc401e83e68257 0x66e45487528307) (w 0x92212bc0f905a5 0x33438a426782f6 0x9ce0598c9c84df 0xb0622c8465000d))) (q (q (w 0x3742378d1d1a21 0x356c2c3868109c2 0xf2c24c42f9802e 0x11ec568430f81b2) (w 0xcbe4408708863b 0x28aa019c1570065 0x23ba199c4e10c62 0x1b40bf81130186)) (q (w 0xcca036c7d305be 0x2943a3417f8d02 0x25c00b849102fe 0x2dec4d040a585f2) (w 0x16a460e82870116 0x13bc129408b8fb6 0x6943d880330eca 0xef42b08c13031a)))) (q (q (q (w 0x77c00b85a90116 0xbe4052817f0ab2 0x143461e408b812e 0x1a0443380dd1a3a) (w 0x22c00b881909c2 0x17742ec8d768117 0x23141f7857f178e 0x266c32983d903a2)) (q (w 0x25e674899700e6 0xa1c0aa81c91335 0x5c67487db183a 0x8dc316837a814b) (w 0x48c3e380591042 0x25c3a38003014a 0x5e045801719d2 0x101204bc1d704ad))) (q (q (w 0x2960e782d70c36 0x2cc08683b31399 0x30c34082490f5a 0x22c00b800309c2) (w 0x15fc1ec88b2821b 0x26cc2e585eb049e 0x434270868108de 0x22a00bc08b002e)) (q (w 0x1aea00bc0171396 0x1c62045c2690d1e 0x1992086c15f02ce 0x203a091c62906b6) (w 0x1f3441c882d151a 0x84410b41558f3e 0x18cc31a8aaf0af6 0x171c4e48bf50c0a))))) (q (q (q (q (w 0x2320bfc36f0cfa 0x12fa0e4c91b0986 0x144452442378b8e 0x20b411b882484a7) (w 0x55211bc80f1072 0x6220aac2370b16 0x3f44e3418980d6 0x1f8211bc7cd08fe)) (q (w 0x1b9212bc8390bb6 0x18740e4825702ca 0x8dc40d88571072 0x55441c880f0f9a) (w 0x161c0e48824846f 0x1f820e4c155101e 0x1e7c41282db0dca 0x20e40e485890b0e))) (q (q (w 0x1d3411b81550f9a 0x594292884284af 0x20e43a681c904ae 0x16243cf41c9901e) (w 0x95a17cc2db04af 0x94c40d425785ae 0x2c243db42538f9a 0x1f842cb859104ae)) (q (w 0x283a12bc7cd05f2 0xb0c12b88350cee 0x72440d851104a6 0x203c3e6874d046e) (w 0x8f20aac1551072 0x1f3441c81550a4a 0x2c243f04155901e 0x293c40741c98f6e)))) (q (q (q (w 0x13d453442378f9a 0x2f120aac155046e 0x8341ff846504aa 0x8f62d08b08846f) (w 0x94e28684d50a89 0x20da12ac3a9091d 0x1240ec42578d0e 0x26a20ecc57d0af6)) (q (w 0x2b82161c5fd0c06 0x278c4cc89cf0656 0xcae26b886685f3 0x23421a4c0170fb1) (w 0x1424195437b85b6 0x1e5c2c4880c8657 0x135c34282668707 0x21144a38992870b))) (q (q (w 0x1e5a1cac4e10d0a 0xf3c24e43a9956a 0x2a7c4c083b08757 0x2d405e8bc31576) (w 0x5c1d4838508fe 0x1a1427083c2816b 0x1a1419940b5816a 0xe5405a40bd816a)) (q (w 0x23444e940b5817a 0xeaa05ec2db0726 0x2a7c55043338a1e 0x2c00680070762) (w 0x4ae26d812a870b 0x25e447b84b3153d 0x3fc07b83b08727 0xeae1908076872b))))))) (q (q (q (q (q (q (w 0x21fa1d6c33f10b9 0x13141fe43c586da 0x13f43ba84150797 0x1b0c1b1862114f2) (w 0xd8e0b286b90d5e 0xe3a130c2610dc1 0x5ec12b43e594aa 0x17cc11e856884af)) (q (w 0xc5415482a5031a 0x2b8c03384e8847b 0x16e416f81cf03fa 0x116e00b87ae880b) (w 0x2d5223dc98f11f1 0x19d44d8448986ae 0x137c4ca44ad8c5a 0x131e1ad8a96897f))) (q (q (w 0x2ff226bc4d50a8d 0x58444245538b42 0x160e2878ba88acf 0x2d122cdc5091751) (w 0x181431986351aa2 0x16be33d8b6f0b8e 0xd322dac5f1092d 0xd3617b820d06e6)) (q (w 0xb5416880451359 0x3b438745b78532 0x17434e45b981c6 0x117c2358a228b77) (w 0x6340968d5488bf 0xc8432185a118ba 0x2c9c415446b899a 0x6342d0846b0aba)))) (q (q (q (w 0x13341908c5d0c86 0x15760ac877688d7 0x15c1f884730e65 0xadc59a45c3809a) (w 0x5ec58545c5877a 0x177628e81e08bb7 0x44a160c2c107e1 0x5d40618caf04e6)) (q (w 0x3d407d870884e7 0x135451184a50c07 0x412318c47f1716 0x19160ac8bab1522) (w 0x227c3848abb0fa5 0x6343a9819b0166 0x20f2325c02308fe 0xe4c3b884eb0642))) (q (q (w 0x2aec38480a7016e 0xaa444f87d30c3a 0xf5c322439388fe 0x32c05c87710e12) (w 0x18c441083930f7a 0x2341de818d0c96 0x3dc51743938046 0x19166718aea8c63)) (q (w 0xf6e30c83db12f5 0xe4c23f88831aa9 0x1c22325c0270c06 0x6c01c864f814e) (w 0x355454383d507da 0xe421c9c3930c96 0x1c22325c225043e 0x3552328c0b9039a))))) (q (q (q (q (w 0x6940ce8c73014a 0x195e05c87088ca7 0x6a40d68c730376 0xb543298ceb1a86) (w 0x15543fb41bb8532 0x350c16d88f08ca7 0x11401c80470ca6 0xa7431b83008cb3)) (q (w 0xfec2d582171446 0x155430d8b29155e 0x69c0d58d4318e6 0x9e32c864f004e) (w 0x73c1438bd710e1 0x9c6758d5505b6 0x6ae19082a8804f 0x6ec3de8cd1004d))) (q (q (w 0x28441cd4027831a 0xb6c159828702da 0x20f43de81ab0ee2 0x6ee0c68815002e) (w 0x6ec1178c8f1305 0x1ef40d5877105b6 0x63440a8017107a 0x63466887bc8377)) (q (w 0xc0601181ae845f 0x208450886870741 0x14a2327c7a5199e 0x27425d844108be) (w 0x2844042814f028e 0x2dc384864f0e66 0x5b418082270046 0x1dc40dd8021045e)))) (q (q (q (w 0x20f40c687bd0356 0x6ee1598815002e 0xacc50889c51a85 0xb22117c1bb05aa) (w 0x6740d18c730ca2 0x9c0dd82d5045e 0x7446aa40278726 0x2e43848c7f034a)) (q (w 0x24420ddc1a305c2 0x20e45f082bd0d7e 0x20f414780db070e 0x6ec3de818d002e) (w 0x9c3e98393102a 0x63444f87bc8377 0x117e2e18a72845f 0x1761ec805d07d5))) (q (q (w 0x1e9467583bd08bd 0x176239805c87d7 0x1ccc6668aa11041 0x1b3a22fc3d900ba) (w 0x6ec1f544bb8866 0xe4c40a80270fa6 0xef422f8656804f 0x36c6a18ceb035a)) (q (w 0xe4c40a81df045e 0x8be35c886e8377 0x12ea1f5c28f169d 0x12bc2da8495172a) (w 0x190c31f84190be2 0x17bc2af445f8ab6 0x22f453944af8c7e 0xaf435786a718f2)))))) (q (q (q (q (q (w 0x36c15d835506a2 0x169422f84ae8977 0x161c06d84bb0632 0xf962ae83e488bf) (w 0x1b5c37688ab1866 0x84c20c83190636 0x20e460b863f0abe 0x1ef40d2882b100a)) (q (w 0x6ec3d2818d07d6 0x10cc14a85f70be6 0x36c42585f9092e 0xe4c40a8017107a) (w 0x1dc2109c0270fce 0x20f418d84af8196 0xf9225dc7bd0fce 0x12ac35c850706aa))) (q (q (w 0x168c25d864110de 0x125c21982130b4a 0x17cc2fc82951096 0x36c402883908be) (w 0xfac3de81a51056 0x5c41e80270fce 0x1e940c68393102a 0x2e419741bb8376)) (q (w 0x21c442d421385ae 0x1ef416b81a31aaa 0x9a2197c559051a 0x1a5435e80d9009e) (w 0xe3411f86b70d5e 0xc54154404f8722 0x6343d2832f07cb 0x1f9c40a8017107a)))) (q (q (q (w 0x1f4c01383930b16 0x77c13b432f8376 0xcbc41585a104ef 0x6941f287bc88bf) (w 0xcbc415845f0f4a 0x205400b883d031a 0xcbe01387e70726 0x2c241f2c31b0eed)) (q (w 0x20f42f9832f0c7e 0x1f9c1c98815002e 0x2d3c1f2432f804e 0x5c41e818d065e) (w 0xe4c40a80270fce 0xe440ab84ae87cb 0xcbc5a787bd07ca 0x1f9c00b883d031a))) (q (q (w 0xf961c98815004e 0x84e0ce81a30425 0x9de3d2827719d5 0x2d3c397445f8b42) (w 0x5c41e818d065e 0x9c3f38393102a 0x1ec22f8624895f 0x8fc41c87a504c6)) (q (w 0x20f418d8157071a 0x12bc3b88213002e 0xcbc5a787bd07ca 0x9c3f381bb0fa6) (w 0x205400b883d031a 0x6ee0cd80278726 0x17cc03d864b0c7d 0x20e40dd8b4f0522))))) (q (q (q (q (w 0xe341c8823f031a 0xe4c40a8017107a 0x205400b883d0636 0xfac0cd42138726) (w 0x5c41e8027031a 0x84e1098393102a 0xcbe17283eb0f79 0x9c3a98213084d)) (q (w 0x9c05f87528427 0x6bc0428af087cb 0x2cc06287090042 0x56c399806f0046) (w 0x9c3a983e50ee2 0x9ca1f2c21302a6 0x1ccc410806d065e 0x6343b8815b02be))) (q (q (w 0xf9405f8017107a 0x1d4c1c988150426 0xb9c139406d804e 0x9c3a9806d0fce) (w 0x84e65a82ba80db 0x3143de846b084d 0x208440a8017107a 0x9c3a9839300da)) (q (w 0x6bc1198276804f 0x9c0dd80230542 0xc6c0ad8390804f 0x6ee28481e080db) (w 0x2a82139c2e110ed 0x2ac1d9427787aa 0xc6c68b432f8046 0xf9633d8a5c8727)))) (q (q (q (w 0x13ca213c5b31971 0x1a1ffc3ff0812 0x311a22fca9f079e 0x11ae2598441083e) (w 0x311a257c4d5188d 0x117c25144bb89be 0x11fc5e188f70a3a 0x11b4676450781fa)) (q (w 0x157600280ce8ab7 0x169622e8469188d 0x24a22dac5890f19 0x17ac62385cf084e) (w 0x18d43198ae1030e 0x11b62368c46884f 0x170e4cc82751305 0x21022f7c92b02da))) (q (q (w 0x119458e45f789fa 0x9d44e98d028c9f 0x195e093889a8ca3 0x9dc5a183b9188d) (w 0x12ba13bc47f07b6 0x3564046877b1716 0x184213bc47f04ee 0x29c05584a10972)) (q (w 0x12be2d58b288157 0x291c1ea846b07cd 0x234261853888d7 0x311c26d875902ba) (w 0x113c23984650e3a 0x42a25cc08d0ef6 0x1c439d871d02c6 0x12e41f885d1009a)))))))) (q (q (q (q (q (q (w 0x1ed42c4878d077a 0x11ae1de808d08d6 0x1cec38e81630211 0x2b24026807300e2) (w 0x12e623f888301a2 0x1194220851d188d 0x35646798a470972 0x9dc3d8444188d6)) (q (w 0x16b418042778882 0xc062aa8b290aca 0x1ef2220c4d50b49 0x14e2235c7850286) (w 0x113c239871d02ba 0x1d6422087b10986 0x110620f8d1309b6 0x12e606d83810f4d))) (q (q (w 0x42a2e8c3570cc5 0x16b4594461180a6 0x198613b845a8cb3 0x2a1a328c6830ca1) (w 0x11c4565467781fa 0x1a2e0348b208d0b 0x2ee2349c6151495 0xa2c0be469d88e6)) (q (w 0x1734290869282fb 0xd2e1a586648a43 0x2642349c67515ed 0x9dc3d7469f85ce) (w 0x4540b9869e8d47 0x152c2208546822b 0xf861f08b828883 0x28322a3c6831325)))) (q (q (q (w 0x1a7e31082031812 0xf8213fc0c904fd 0xc641af40fb81f6 0x2bbc1258c091156) (w 0x1b5c36486210cca 0x1afe34384be8d4f 0x15721a1c4db0685 0x94260455d8012)) (q (w 0x21c4c14025891e 0x1eec341855a810f 0x2722adc28b099a 0x1d6403e827f010a) (w 0x156e14581770ab6 0x241a0f7c1ef0ac1 0x18b43368b8104b2 0x22b45ef42598cea))) (q (q (w 0x12ee26a84ba8c5b 0xe561df8395150d 0x134e03083d909a5 0x25617b82290129) (w 0xbde0858015113d 0x2e7a233c4670b75 0xec22ddc61b07b2 0xecc0d6856512aa)) (q (w 0x15542be857b03ae 0xf9a0d6c61b0172 0xef41d985610bb2 0x15540d685bb19c2) (w 0x186c04b41ad8172 0x25040d48a12812f 0x8421441a998e6 0xef40f7812c8043))))) (q (q (q (q (w 0x10e42558704825b 0xe2c33286630482 0x2c2420d86391466 0x7be18a88f90c42) (w 0x90605980c3080d 0x159626a84df1899 0x2d643cc83a70f49 0x2a1c3cb83d90f5a)) (q (w 0x231a367c739126a 0xb240ff86d1853a 0x101416f807310b6 0x9be05c826e880b) (w 0x134c1a381410591 0x21d4294434783ae 0x2440928aa10292 0x1bc1d9840d0762))) (q (q (w 0x267405980bf0482 0x8341a38a870226 0x1c92048cd1f041e 0x194c491412592d6) (w 0x75c1ec86490b16 0x194c2378816868f 0x75c1ec858b1a6a 0xd1c05f8649021a)) (q (w 0xc6c18a889a821b 0x1962086c10d068f 0x56c39244d3877a 0x162c3b34529801e) (w 0x1bc05985288c93 0x27345e3452980d2 0xecc200840d02be 0x2cc0618241001e)))) (q (q (q (w 0xfb2007c0bf0a52 0x2cc120c3b30762 0x30c09245298186 0x4341a3800f0166) (w 0x1bc294400f81d2 0x3e074810d001e 0x1e92086c1cf0809 0x75c49a412591f2)) (q (w 0x3a4007810d0d9e 0x105c455400f8202 0xe3432181d7847e 0x101652b8a590722) (w 0x1904294c2f11915 0x125412185f10c7a 0x194e06d8b7f17ee 0x1966302863518e1))) (q (q (w 0xf945b782511251 0xaec63c82bc84a3 0x1b5616d8ba48d9f 0xc641c5821f0c7d) (w 0x21041258aee8717 0x1bb633c87828dcb 0x16e2377c67d1271 0xdac1bd45b981e2)) (q (w 0x9be062826e86f7 0x236237ec2dd17e5 0x137c2314711866e 0xf1607e83c488c7) (w 0xd0a242c4850b35 0xdac0d443438902 0xdae3418ce48353 0x5fa2cdc683109d)))))) (q (q (q (q (q (w 0x1644294417f8c2e 0x110e2c984428a53 0xbe21e1c6830785 0x81c13042f98d0e) (w 0x29a43534207977e 0x101651a840484c3 0x1a9e41885871051 0xd94639889d0de1)) (q (w 0xf921b2c1cf014a 0x8465146f188de 0x16440e440218b56 0xeee1dd84ae8393) (w 0x12be33d863312bd 0x2772396c5891061 0xde4253472f86f2 0x4ee280813a894f))) (q (q (w 0x1cce3a9818716cd 0x2c12278c28909e1 0x185c39747618632 0x16b413e8b388e5f) (w 0x20a42c587a28b5b 0x1e0647089268eef 0x1814494824f0af9 0x5841c7424f8c26)) (q (w 0x45e08b84b082c3 0x1c341fe85010695 0x88c48844b197da 0x19023c1c31f1232) (w 0x10a2255c6230956 0xb2a040c0810b66 0x119a214c2d518e6 0x11742a2446780fa)))) (q (q (q (w 0x1e164fa85e68b67 0x27823cec61d0f95 0x10cc2bc47c38a1e 0x10c42178aee8867) (w 0x15e662482168863 0x15e21fbc0ff07ed 0x2e722bcc60d053a 0x5c3d14335866a)) (q (w 0x135e28684d68fe7 0x2cd23fbc8e305fd 0x7e23fcc48109aa 0xb840d281cb113a) (w 0x200e0b187309003 0x19b2034c06916e9 0x2972336c6330a3e 0x2e40d748258cfa))) (q (q (w 0x134c04980650e02 0x20c43bb83bd00ba 0xef41f887a30b12 0x1c0202ec4730eee) (w 0x1a41f683d90046 0x1961de80930166 0x1f42034c0230125 0x1a40d781ad1126)) (q (w 0x134c049846f103e 0x1943a8805d0e62 0x1ddc3d185891062 0x18dc2408b4680d3) (w 0xfec10b8c3b053a 0x134c2aa861b155e 0x224c398482f8776 0x1f44032875100ba))))) (q (q (q (q (w 0x1e8c2c48831105e 0x47c61d405d8eee 0x1a402e881f0ff2 0x20c43bb83bd0776) (w 0x191202ec7a30b12 0xf542aa8a87105e 0x20c402e88130c32 0x1763d187770b12)) (q (w 0x3562032c29911d9 0x1df40e689210af2 0x1d3c3d38011016e 0x8ec5a980d101b6) (w 0x295c3c687b70d72 0x13dc202898f14b2 0x14e43d58535085e 0x13c2034c56b02ca))) (q (q (w 0x114c623871d02d6 0x1814235411f8826 0x1ed41a787a7150a 0x1b5c034876d1866) (w 0x4ac08f83fd040e 0x13dc2278405131e 0x14d429c84f5085e 0x1eac3db8a5714b2)) (q (w 0x9dc3d7878d02ca 0x27a44a68b5880d3 0x248208fc617039e 0x1df40688579039a) (w 0x1a5c3d98011020a 0x47c3da830f0b0e 0xd3c1aa87a7016e 0x81c455876d0476)))) (w 0xc740b287ab0f6e 0x8d7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,1139537711398584407),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,1040432129505206337),(9,2213753419977885687813),(11,2072663),(14,13960265861),(15,8117414157133615939717),(16,69219120677191388044361896),(18,75566055071195379099295878),(19,17047003262),(23,8522967772538641825847),(25,30226355516597670351446041),(32,113260906021007),(39,1182057924753260983506807394971399410128404484),(40,391835709717291015),(42,22542136057861),(44,8522967767039607234585),(45,779215654804922503),(46,16912810108),(50,7932928714644005372054),(52,5172460145127829640679877461213209),(54,562985690770677777),(58,9445746397715199426717),(59,4026982453),(60,7674638256169058181253),(61,38085074311363111413989420),(64,8117504253867792375965),(67,62871263914441470012170380),(69,32038674262801896899411984),(70,15369732311),(71,270245116848054277),(72,8523224525001301631126),(73,15504023716),(74,12819341489),(75,1040435979809603719),(76,571983915489803958286568579094),(82,1040435979809628329),(85,9076816018191838494867),(87,35737685041184),(90,139103321989303),(93,391851654649405465),(94,76471679385118693416771734),(96,1013402285940146216),(99,3763527634444456624153),(110,16980385997),(114,127008022667411),(125,127008023134343),(134,1040432130579177622),(136,548888),(138,106114214731911),(139,698236568946338024480699547666),(143,77077544251979209556869207),(144,75566055071195379099197597),(145,69825297080375),(146,9371702662907501707304),(148,127007485730952),(149,17114554525),(150,8707894631571463151766),(151,15101255815),(152,292768064666312729),(153,127006747459719),(154,1153061706366836926),(155,423386197420032007),(156,67623992074276),(157,69825901322327),(161,8523220013702877814871),(162,4027015221),(166,8191210140627708829838),(170,7181353014),(176,292768063860973585),(184,88520953921552),(190,9445602264933595324561),(191,140203236270263),(193,13960249479),(194,262463237818372264577114095620),(195,140754602811568),(196,828759100070633605),(197,77078319199902630703136940),(201,609136323133165828765366542398),(202,126459139588160),(203,262473816140708872359621541894),(204,10773132750418941878276),(205,139646432870424),(212,1031430430359216309),(213,68723033800733),(214,127008962437301),(216,8043730788922128744582),(217,1153061709319823517),(220,571987392802971689),(221,1108009218089869462),(222,1139536614437535948),(225,10847144907794660253702),(226,10847144912193109417990),(228,864790092891242603),(229,1031430430090764457),(233,571992889958408224),(235,18112881600841156542584303040191668268),(236,74357719596934550942761128),(237,126455716831369),(240,1108007568822427798),(244,69820151979125755559075862),(246,8522967772538641768473),(247,38388006918186353922916405),(249,47831507476487),(259,2150158271677774314969489882955825),(261,292758717542432797),(264,9445804942310728138925),(265,311992928795593608199726792726),(266,139103053660188),(267,12483674284),(279,2211045118801780238390740591689772),(280,62870636653088118829883534),(283,1144040762948034725),(284,125909249368197),(286,1031432075196506165),(288,80273476731012),(290,30239925592079),(292,140752589652128),(295,9408970011955728621740),(296,633902377658524327387961221292),(297,123709756670112),(298,8449599685441216643225),(299,123708011634857),(300,1148557009710989532),(304,2576175533086661015109635825705014),(307,140752589652161),(311,12147802136),(313,869294245227577508),(315,14429880372),(317,810732055700734004),(319,98966583689268),(321,62870636630565721706995752),(322,1013415480079679516),(331,9076667382909313130665),(333,15944596463624),(337,436896996973273113),(341,1148524020133863584),(346,9076626847212990808211),(347,8449559153044570308740),(352,119859921879173),(353,1112493574183149725),(355,1148524020201070752),(356,855785096552431766),(360,1148524020133961878),(364,9408663735840623763606),(377,33539064520742),(378,441397847553171511),(379,247727118711201797),(380,1013416031379955872),(381,9261292448533922095272),(382,981889732597473426),(383,15101100168),(384,1040457421158777000),(391,463922444504342535),(395,100065826226204),(398,51682885181459),(402,262462633392378466706752110620),(403,307041168638452088749129302044),(404,307041168527758110209454997532),(405,1153060607929049303),(407,109413420802182),(408,1148517422460141725),(409,1108009217821393103),(410,1139548160517324957),(414,1148553159809441949),(417,137453853434013),(419,84121028665405),(420,139102583783488),(421,13503588686185123004494),(422,9408974489714014150812),(433,1393940870750392606209846071949543447072178201),(434,8523265057949247512745),(435,999917328669024391),(436,140200686117036),(437,139103590424764),(444,140200551833772),(445,869295345141883030),(446,1040432131183337622),(447,9076874545743393079471),(449,126458199867478),(450,1013429777355882700),(452,2398355981899418304541),(453,563017027993190445),(457,4686035980413466574877),(458,127008023027895),(459,74355690162263947768733721),(460,139101174472881),(467,8523220012053610373207),(468,125358688239702),(469,68723168157725),(470,139101174489277),(471,224307217989731),(472,108311694327940),(473,109411205955716),(474,116008275722372),(475,124804368744580),(477,15504023757),(480,15369781381),(481,1139536614571647144),(482,968380035106267314),(485,1010196854899879905402200621122),(486,1468229558850871302),(493,1040455223410835663),(494,15369633990),(495,122106193731489567527477280),(496,1040449725516660871),(497,1035945575865442438),(498,1148544913673683120),(501,562985691240636452),(505,35737819324445),(506,184724061036560),(507,7932955736241568268423),(509,135255434215631),(510,15053020595190753755202),(511,1135030266232430748),(512,112709740839044),(514,2535529008627506978150144409042976),(515,113809252466820),(517,3210048751038498021398),(518,120406322233476),(519,4685909891719199383577),(520,106115154387079),(522,53332622811168),(526,1076480171736342663),(529,572010484829118496),(530,55528894382121),(531,77380661425331727685287988),(532,74356059173770395689255078),(534,8523220015354761969689),(536,69827377635407),(537,69827377619015),(539,38387453479846891496267846),(541,9445602264933595545769),(542,8522967772538641850423),(544,9445746397713320378420),(545,4095636594410358423596),(553,563003284902903825),(557,139102583685172),(559,119861197504711),(561,140752589668557),(563,923325895078453383),(565,168265647377156771218285300725367782855071327889766842123338219545),(566,8043721781721263382580),(573,6641530497904686104641),(574,1751949738842415122),(578,1108009218089869447),(579,122060220588179),(580,572017630178107414),(591,122060220711062),(594,123709488226454),(595,77078097640791172657283238),(597,68725852823612),(598,140204712960188),(599,140203236532443),(600,1010197459362812227416389943362),(604,77076068467364532108599319),(605,1013431426019131444),(606,1013430876397756576),(607,140752589529248),(611,69826370822199),(617,15504023725),(619,140752589643936),(622,139102919516317),(626,140754468741280),(627,9445746397714998100125),(628,8523220013704153186436),(632,936862533289246865),(643,139104731455671),(656,140204712845519),(660,32945590051500394952376348),(669,571992890830938160),(671,1013431975909367965),(675,139102986444974),(676,9445746397716005118112),(681,130300651741276),(683,15436906723),(685,515045020912227384209156317236),(686,98966516727943),(689,15503843494),(690,1013431426019033128),(691,35736879570961),(695,463922444504588310),(698,68723033915421),(699,125354594041884),(700,1031424931995697321),(703,130857387475110),(705,9076811512392852299911),(706,51683154124822),(711,572024229798355023),(714,69825095983126),(716,572025877991931983),(717,16980123805),(718,8523256050199297187976),(719,51682885427219),(722,1013429776953016372),(723,1639370194458083372),(726,1153047413789139113),(727,1148544913673797801),(729,1013431976714690720),(730,98967321632820),(731,1148524020133961863),(732,824242854582845526),(733,127008761110663),(737,9445602261634322268317),(738,1031445273027870852),(744,572024230267854903),(746,1148544913941913775),(747,140200014946457),(749,140752589545665),(750,135254628819094),(756,126455917215785),(759,140750441873565),(763,572025878663061566),(769,1144032512986611838),(776,17593863905285),(786,68726724984891),(789,140203236540623),(790,9408965499556988379308),(792,9371914363979785339006),(797,14430101639),(803,92369244717084),(804,125354794885148),(805,59927746158624),(806,125357210992681),(807,140752857964720),(808,139103590424753),(809,20771337602317833480711281319243644953),(811,10537345076),(812,1148555909192319145),(816,16980017204),(822,1153061708849963198),(823,1153061708313116862),(824,869295895434567815),(827,15503909047),(834,140754602958993),(837,116008745582729),(838,436900847075696665),(839,1751958533056086060),(840,1787965337157812228),(841,17114833101),(842,1823994134176776196),(843,1842008532686258180),(844,9224412492627606724791),(845,19948751844240868136501252),(846,140753461649553),(847,110016935620930912435929147),(848,3318043),(849,12080300084),(850,3252517),(851,138553902006396),(852,3252519),(853,3285287),(854,8523265057949247438998),(855,1769972931565568044),(856,14352044320389790793794),(857,1783483730447679532),(858,14499618272979467206722),(859,1819512527466643500),(860,1842030525603495980),(863,123708817023136),(864,92361661317144),(869,3350847),(870,15089914069593136472110),(871,88859811125191751070040070),(872,860288146155643045),(874,9076667379610442653865),(875,14942340130748496445506),(876,14610298737421724516418),(877,609136019684333933426464112808),(878,1837518131762454546),(879,3219821),(880,32039854998555396720312336),(882,69827377741871),(883,3252585),(884,3318109),(885,3318111),(886,1148557007093506231),(887,17114456257),(888,140203236532400),(890,563009333559263261),(891,80273342496875),(892,756685010740740136),(893,1026900988382969956),(894,1153027620096893081),(896,1134987379439861884),(897,2990417),(898,274854729019115366590001463342),(899,3006759),(900,1143994578694602878),(903,963850593599782998),(904,869294245831614633),(905,1035908187637710950),(906,684627416702812184),(913,106114214838425),(914,657604719426961424),(918,138553901154345),(919,1153061707239055532),(921,77379296154583495754104856),(923,9335092958717722132648),(928,140202833838287),(929,1008886589873487968),(935,15089828501747556081668),(938,572010485164728352),(944,562985690569318417),(950,436884902143983641),(953,12839492372788973019164),(954,4685909894469454929945),(956,1040432131384615062),(957,15369691343),(958,810728206269186100),(959,9224227824150620070045),(960,9445868003702574022853),(961,572025875844210733),(962,8707800048278948495422),(963,1040432681274720431),(964,5839020087),(965,7932928714643804070023),(970,9408708772936409096342),(974,1112515566226948150),(976,140204712976567),(982,127008693756039),(988,123709488234653),(992,125908041646216),(993,1153045214430683343),(999,32947139744644019507281964),(1003,262463237818372264577114382342),(1009,563017030409134125),(1013,15369633928),(1015,15369773192),(1017,92367298945064),(1019,9445746390018014052488),(1020,15369773275),(1021,4612122903329531928601),(1022,1040455772025577641),(1023,77077323039681759478710324),(1024,1031430429688012966),(1025,9297807599672186118169),(1027,140203236368577),(1032,14462814842529937571886),(1038,4095641094161963606038),(1042,1148544912532709552),(1043,563003286043729945),(1053,16980336836),(1055,463924093772251215),(1056,69827377741886),(1059,130857387319462),(1060,1013432525396541492),(1061,51682885394454),(1062,34088551882774),(1064,1148539965200285846),(1065,17114521753),(1066,571992890495352854),(1067,15301697639),(1070,12953575596),(1071,869295893421146248),(1072,55616233081574214498517032),(1074,436896996301971481),(1075,140752589668572),(1076,92369446559772),(1078,1153061707843354796),(1079,15053034108739421585474),(1080,1144014920800567422),(1084,572017632124526614),(1086,833201119059836952),(1091,118210855846020),(1092,14765670605),(1094,1112492474403037348),(1095,571992890495377430),(1096,9445881522745444204584),(1098,125359358795872),(1099,6789090952340602093596),(1100,7010469897823791005838),(1101,10268082204),(1102,106115355779241),(1103,3691421732),(1107,1153060608666992819),(1109,262470492037476332793191841836),(1112,1148556458747240655),(1113,13356146822),(1115,125356540223542),(1116,9445881489759491457177),(1117,9408695262688423854230),(1119,1040432680804884615),(1120,9445602264933595521193),(1121,833250047327371304),(1122,13758939272),(1123,105015844151461),(1124,12012978229),(1125,125357211312192),(1127,1071983718196240553),(1129,69825498669118),(1130,950360688727212182),(1131,9445872500154973159629),(1133,9408708772937214402710),(1134,140202833739929),(1135,869294245496037512),(1139,15436906537),(1144,869295894495019144),(1145,563017030140600349),(1146,13154000905),(1147,135254830145686),(1148,69827377725500),(1149,571992890495352870),(1150,628941247698974383220416757902),(1151,15369781412),(1152,125351036682264),(1153,1679496),(1156,9408668240540568223894),(1157,139100905971886),(1159,1148557008100139191),(1160,32989040255012),(1161,572010484829143110),(1162,571992890495336480),(1163,34088551882790),(1164,69827377856572),(1166,571992890495377446),(1168,1148518522240155798),(1170,140753461969069),(1172,140204578291884),(1173,1153027619828400285),(1174,103912238432348),(1175,184665178586136593),(1176,38387896237737305700835372),(1177,10133700633),(1178,92369245487144),(1179,846777897297813668),(1181,810733705035440260),(1184,106115557138606),(1188,864776896871931929),(1189,69825297104947),(1192,30240126844950),(1193,13960323208),(1195,47833453846550),(1196,262474118076930293647676858374),(1197,68725651243059),(1198,68725651243061),(1200,9371909852130196578344),(1202,1148553160883421371),(1203,8523260544995784310824),(1208,562985690770677785),(1209,140753461944496),(1211,69521019982603231002017926),(1214,1108009218089869510),(1215,55529028624425),(1216,118210789040275),(1217,106115557081245),(1218,8412562077158187901096),(1219,74356280539203979342659716),(1220,21104030009139818081447655068085469228),(1222,824242854582878340),(1223,810733703222796349),(1228,1153027620096901280),(1231,63777626210742464689619076),(1234,968379483134885942),(1236,9224227824150620029085),(1237,1139533865858891804),(1238,9408708773487305965734),(1239,77380661164111953510400169),(1242,572025879535558743),(1243,140753462108336),(1244,1013430327111630998),(1246,127008962699430),(1247,8523224525002509566087),(1248,936845490254913671),(1249,8523251547150365376687),(1250,8523251547150365401238),(1252,140203236270257),(1254,15101116552),(1256,15369781453),(1257,139101174472878),(1258,9445881518900173586611),(1259,69827377872958),(1260,127008693616775),(1261,9297978754048064987190),(1263,9298194926832661831741),(1267,55528894382085),(1270,6752319063033396625460),(1271,122106193731488467680346156),(1273,9445872482560169549984),(1275,140754602811564),(1276,846777897163571333),(1279,14647012062339038109700),(1283,34088551653395),(1284,118210453495989),(1285,572010485097168925),(1288,106115690905654),(1289,869298094457921700),(1290,8486204919017993150497),(1294,16980263117),(1295,981897982156210240),(1296,69822679752751),(1299,1148524020469465248),(1300,7121289989799294664864),(1302,9076667383459068944534),(1304,14899929223),(1305,16912310332),(1306,8389484636),(1307,135254360342663),(1308,562985691710398496),(1309,68725651243067),(1310,69827176046639),(1313,436884902144081949),(1315,15503966423),(1320,1148539963723669685),(1321,9298127387684947132540),(1323,563000535318634528),(1324,68725651284027),(1325,1148524020469465245),(1327,12684025909),(1330,423386197419933718),(1332,8523702366),(1337,47832447000584),(1338,15503908959),(1339,108864805675144),(1340,572024229395554336),(1341,572025876515348512),(1342,108312969494662),(1344,8412530502476195242009),(1345,1026940575633997924),(1347,15503909014),(1349,1135006621698670716),(1354,572024229395554366),(1356,140204712566957),(1360,15101116612),(1361,269902968788186869195566759980),(1364,4685864843627626668057),(1365,8412508017467434606692),(1366,571992890025566240),(1367,127008761110703),(1368,981902380337037398),(1369,9445602263833748349104),(1370,125358687567913),(1372,9408947493957323702462),(1373,118211594346631),(1374,114362968227976),(1375,21103644601263457654040081686669410348),(1376,1148553159809441964),(1385,77380661402830224773333190),(1386,563017030140698653),(1387,14905541226988472623148),(1388,8523287566048020906046),(1389,1148517422661345425),(1391,563003286043754525),(1392,12953534641),(1394,8523395679381877997718),(1395,12147802140),(1396,114362498031751),(1398,8523251547150365376678),(1399,69827377872990),(1402,1076486769141743812),(1406,463906499438460975),(1407,144296838723706290810476723457673614475268),(1408,15436906664),(1409,1148547662855405744),(1410,292766964148019217),(1412,563017030878896181),(1413,140752589545632),(1415,1035950524204638342),(1416,121509995135112),(1418,756688860172288040),(1420,122601385640006),(1423,64985961599428849659052072),(1425,828750302635163783),(1427,129757876101284),(1429,824251100920053800),(1430,99517077700648),(1432,140204712665245),(1433,628931877380093160382171701288),(1434,15369732306),(1435,1035925232349929606),(1437,563003285842878496),(1438,140752589668512),(1439,122060220211335),(1440,391858252256043033),(1441,127008694296791),(1443,9224480049372071608498),(1444,69826371084375),(1445,14765670533),(1446,436899746758762521),(1448,53328260309014),(1449,53330676228118),(1450,572017629976780822),(1451,1108003719927685270),(1452,140203236311206),(1453,1153061707239112879),(1454,2576128490155799620174094440783916),(1455,8707894651362471149736),(1457,7563957791726800871560),(1459,981897982155882520),(1461,140751381332143),(1462,15301369897),(1464,69825498636355),(1465,68723839262773),(1467,123709689569415),(1468,1153061707440578750),(1470,572025878461554743),(1471,423386197889835033),(1474,2576128491667288936085707345477676),(1475,828762947891437631),(1476,572025878662783005),(1477,15101214925),(1479,1153061705292783769),(1481,563000534513369133),(1483,1153061708313141438),(1488,756691058054692904),(1492,1108007568553951367),(1494,126454105686044),(1495,999908529421893767),(1496,126459139506230),(1498,262463237744553761983627837444),(1499,91813382119477),(1501,4686035998007800373303),(1504,887308094383890564),(1505,16980304077),(1507,1008926177124515936),(1509,13893140616),(1510,262474421489161483201370275844),(1511,563003286044024861),(1513,572013781216305199),(1515,828759099802173573),(1517,1031427681043259561),(1518,1648378493358686257),(1519,9408965508355497320620),(1520,391847256133115929),(1522,74356059178275094828253334),(1527,454896551270432809),(1528,609136019573626447386241253544),(1530,9445881521099197178046),(1531,423386197419933721),(1533,4685909891719534927897),(1534,69827377856604),(1535,549493036447842323),(1537,1013431975908999325),(1539,2150098843603716468584700197396484),(1540,69825297096763),(1541,140203236565190),(1543,9408695262138332397718),(1547,68726725247027),(1552,1153061709118496958),(1553,9445881521098123124919),(1557,76473007717332334281031812),(1558,106113677393944),(1559,9408852910117267865652),(1560,855785096552431751),(1561,14905446628856175190060),(1564,314473645979557527896218501152),(1567,106113677393948),(1568,7121294493398921978023),(1569,1148539963723554973),(1570,1148548212476879039),(1571,981897982156111924),(1573,125907236135081),(1574,981897982156013608),(1577,1148557008100360373),(1578,17114325164),(1579,14905446628856040955950),(1580,6198808639032118452264),(1583,5756032705080064180249),(1585,12483698857),(1586,837762450564874376),(1587,95669055627419),(1588,12819292332),(1590,981897982155915292),(1593,106115691372716),(1597,869294794445946934),(1598,855785096552456327),(1601,1008906931979452512),(1602,572024227247915055),(1608,1108012517094187174),(1609,47832447057945),(1616,572024227046481959),(1617,15369609380),(1619,1035945575193837702),(1622,135805055565988),(1625,1135007721545826428),(1627,171519926963825246001728762837231802195990),(1630,123615875086315979421130761),(1638,436871705521209361),(1639,53329065615377),(1646,140752992198832),(1651,125359358738473),(1652,125359359328352),(1655,125354526449688),(1656,98967321616436),(1657,125356406538292),(1658,139653278580777),(1671,140753327480999),(1676,8264843959344669401113),(1680,828762947488784520),(1685,2150158270771006118239079124811820),(1688,6789108968388379574326),(1689,1130507972356915350),(1691,35736074264598),(1692,1139516820879048857),(1693,702645111263600673),(1694,126458870956128),(1695,126455112728600),(1696,125355601100824),(1697,139653413142654),(1698,123709823770784),(1699,125356539822121),(1706,139653413634174),(1707,126455917617204),(1708,126459139489844),(1709,126459139850336),(1713,126459139260440),(1714,125354795393052),(1716,1153060608063275196),(1718,9408879909723121746089),(1720,47830903496723),(1725,1139532215585407016),(1726,127005875118215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2727957 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16845518b031aad 0xbbc1848c630c4a 0x14b4370876108d6 0x131426687590f1a) (w 0x11ae3db84cb0f56 0x1c7414e805b0c59 0x73430889211a66 0x1eac3a780110efa)) (q (w 0x34c202dc0d10702 0x14b616f80730186 0x14bc27a805b0e76 0x1edc26284fb07fa) (w 0x1e9c05b84cb0f56 0x19843dd84cd0eb2 0x1e9a02dc2770f5e 0x16c082452d8a5a))) (q (q (w 0x1e34296873b0a5e 0x19843dd84cd0eb2 0xe341a3873a80b7 0xd1e33087bb1926) (w 0x284278807d188d 0x1c74038847302d6 0xc641c8825d04ca 0x1eec3db83471866)) (q (w 0x1ea402d87590cc2 0x13ec36b812b1886 0x1eac3db84f50a5e 0x1d6426584c50f1a) (w 0x1ebc33087bb099a 0x11ac1fe405b84ee 0x132c26287ab0f6e 0x9dc3d786610f76)))) (q (q (q (w 0x34409640a1889e 0x311c24c8d590b56 0x1ed4050842b0792 0xe0439d811f0a6e) (w 0x1e9c3c6812b0a5a 0x19843dd84cd0eb2 0x226a050c2770f5e 0x47e33087bb099a)) (q (w 0x295c29c842f03ad 0xe4432184ab071a 0x226c18d815f179e 0x1eec3d587b714b2) (w 0x22e208fc11f0cc2 0x217c3ca809103b6 0x3a433e82dd02e6 0x75e23788dc8123))) (q (q (w 0x1e9c048811f0f51 0x1df2048c1d70f62 0x75e06180610166 0x1b920edc11f0f61) (w 0x30bc220434789fa 0x254a220c67b097e 0x142c28a8c4703ae 0x942235c7b10a7a)) (q (w 0x12bc33785a5124a 0x1fba128c67b0b8e 0x75e1288d5903ae 0x1712278c67b10cd) (w 0x2ba2296c4e30192 0x255c15d453d87b2 0xdfe1bf8bf08b4b 0x24622d5c3571485))))) (q (q (q (q (w 0x131413085c58c96 0x210429a841506c6 0x59453d834714f2 0xd2a1b1c4fd0c42) (w 0x1b5c38584fd0c42 0x15ac3d587b714f2 0x1eec26584c50c42 0x13f429a81010006)) (q (w 0x2ff429486408c4b 0x7ac3c645298c42 0x10443558103038a 0x88436384990052) (w 0xd7c219877d043a 0xbc413080c9064a 0x1ea415987ab0f6e 0xbc63ac80b71082))) (q (q (w 0x88c10f81c503d5 0x1b0c36386af0d56 0x2c9c67941c586be 0x7ae3c681eb031a) (w 0x1af436f858b0b4d 0x7ac0db83a6864b 0x714101832504d6 0x10cc24c80d90206)) (q (w 0x132c17889190b42 0xd1c4208529098a 0x15ac27e815902c6 0x1eac15983630c4a) (w 0x40400187bb0f6e 0x132c38281430f1a 0xd1c4208529098a 0xd8c3128159136a)))) (q (q (q (w 0xacc3d587b709fa 0x40400187bb0ad6 0x1a1c13341038f7a 0x71659a8cf28287) (w 0x7140e7884705a5 0x16f424c847701a2 0x2bbc2198599069e 0xc3dd861b1082)) (q (w 0x10ac25d85030202 0x24641a1898e838b 0x1b5c20985a3188e 0x13d412b87a915ae) (w 0x2d2433182190f66 0x172410b857915de 0xa744238c910b7a 0x1eac3db86090c1a))) (q (q (w 0x73c0e286210c36 0x7ae08080030f76 0xefc101c477091d 0x344079877d092e) (w 0x198c1a782d3012e 0x1ff42be83c70b7a 0x157a133c1cf0c36 0x4431e81990832)) (q (w 0x3cc3be86a50b46 0xb4c04b86b3170a 0x1edc1a7835306b2 0x18843f1861b0f56) (w 0x1d644c78130812f 0x2d2c3be41318f52 0x233c1ec8131016e 0x153c04b86630b7a)))))) (q (q (q (q (q (w 0x73c0ef82670c16 0x1ecc3f1893103d6 0x18842b587a9038a 0x25e08080030f76) (w 0x188404b855504cd 0x7ac08080030f76 0x50c3d8409784ae 0x13d43f189308333)) (q (w 0x5bc29685450f66 0x24c20f5c46f0c42 0x19041a98359045e 0x4c40ab820b1232) (w 0x1ea40f58759131e 0x1edc04b878d0332 0x1eec310856b0f56 0x1ec40e281010006))) (q (q (w 0x15544678cf2812f 0x172430d83fb07a2 0x40c3d880970976 0x33ca04bc6a30f7a) (w 0xb740ef86ad09a6 0x27b2081c0970e76 0x1cec08181998186 0x3c3d44103812e)) (q (w 0x9dc22d87bb0206 0x1cea007c0970e76 0x1e34086809701d2 0x3e04b873b001e) (w 0x3c14f80f31241 0xf645ac4097839e 0x3192081c1cf001e 0x40c3be819f00d6)))) (q (q (q (w 0x25e0e7820f012e 0x126c1e384990f5d 0x19645ef88cf09ea 0x73c6b68c0f01a2) (w 0x171c007809706f2 0x2c643394097801e 0x33c2081c60708ee 0x13345a64097812e)) (q (w 0x85c4948698821b 0x171c1e3810309a6 0x3c30d8c0b0baa 0x1ebc04b87b30aaa) (w 0x3e007838104ee 0x19ec28c85ad0e5d 0x4b42618552812f 0x16246ac878d166a))) (q (q (w 0x116c3dd800f0f6a 0x130c23d410384ee 0x198c1a78102825b 0x9dc22d87bb0c42) (w 0x300c09685448207 0x5bc098873a825b 0x210427a812d02ea 0x9dc22d87bb070e)) (q (w 0x2afc3f187b2825b 0x130c26484cf166a 0x1edc3ac898f11f2 0x116c3dd86210f56) (w 0x2e2c424413184ee 0x197c098816f1806 0x17042df846f025a 0x40e00787b50206))))) (q (q (q (q (w 0xacc1b1889b0e75 0x13f45e787b70f56 0x9dc22d87bb0f5e 0x4c408187b08263) (w 0x1d620ccc1990207 0x3cc3be80c91a6e 0x3440cc873b01f2 0x47c39d41038206)) (q (w 0x162402d8068823f 0x40c3de800f0f6a 0x19843dd87b1023e 0x14d42c480a080b7) (w 0x1ed40b282b300b6 0x1ef400787b1023e 0x101429c405b8206 0x286266831b00d3))) (q (q (w 0x16246ac80970f19 0xf7204bc00f0f6a 0x47e1e38d5908de 0x16c08180970f79) (w 0x25e2c387b280b7 0x1e3446180c3133d 0x162402d84830566 0x40e074800f0f6a)) (q (w 0x1ebc068811f092d 0x3c02d847708fe 0x1ac1768976823f 0xbb446a4199800a) (w 0x6643be80630076 0x16c2418387001e 0xfba0ccc11f0206 0x18041c382ed130e)))) (q (q (q (w 0x2ddc0cc81030c1e 0x16c24084830efa 0xf1c3e08096838b 0x4b43de84b9092e) (w 0x7140e682d3069e 0x183c300877d16ee 0x1cec240848308ee 0x11fc00787b50f5e)) (q (w 0x66408f810300b6 0x141df8ca6812f 0x3c0cc80970207 0x356204bc05b08fe) (w 0x73408fc77d0472 0x16c241860b001e 0x3c07c811e8333 0x47e02d84830c16))) (q (q (w 0x47c09889210f79 0x25c3d8805b0c1e 0x3c3da85b50332 0x14cc20b863c80b7) (w 0x109c61140978996 0x1ebc27e87bd0cfa 0x113c29a84f504ee 0x1eec26681530a72)) (q (w 0x1ea40b687590cc2 0x11cc4e0411f80b6 0x10442da41318516 0x3c3da80110efa) (w 0x1d6405b805b0f52 0x66633087bb099a 0x71638e846704fd 0x4ac3c68c47199e))))))) (q (q (q (q (q (q (w 0x17c42c787bd0556 0x2f341fe84930856 0xc3c18e81990d2e 0x3c3da87ab0f6e) (w 0x132c08f805b0f52 0x226c39d8759098a 0x66633087bb099a 0x13f43de86170679)) (q (w 0x13343ac819909ea 0x19843dd805b0f52 0x187c4968a268333 0x19f45608c230502) (w 0x13d427e87bd0c2e 0x1eec08f805b0f52 0x9820f5c1990cc2 0x188404b86410276))) (q (q (w 0x1ed415987ab0862 0x14cc33087bb001e 0x58c0e287588277 0x311c048873b02b2) (w 0x185c33e86ef0cda 0x7ac29a813b0f7a 0x1ea41b682b30332 0x246351811f00b6)) (q (w 0x1e3402d82570f51 0x1ec400787b50b12 0xef4180400f8122 0x1e342c48cf30f6a) (w 0x1e9c0f6873a80b7 0x8c13d4091801e 0xb9c039885f0402 0x10f43d4805b0122)))) (q (q (q (w 0x9dc3d7800f0f4e 0x10f43d482870f62 0x9dc3d7800f0f4e 0x2f02048c05b0f62) (w 0x80465381dd077e 0xa1c17381150e46 0x15ba08ac073001e 0x1ed408a873b01b6)) (q (w 0x1ea427e805b0122 0x1eec13b87af1776 0x3c3d387b10cc2 0x456230846c8123) (w 0x2e3a08fc4c50e09 0x310c3ac413b8cfa 0x324c39d41998f52 0x194a0e2c00f0f4e))) (q (q (w 0x714298816502b2 0x1e9c3d8873b0f6e 0x124422d87bb001e 0x5940ac8198838b) (w 0x714299853909ea 0x1cec04887bd00b6 0x156c62341998f62 0x1ea438e86ef022a)) (q (w 0x1cec3d8816502c6 0x41404887bd0256 0x36c0cc84cd0eb2 0x1eec00787a70e76) (w 0x4563d8849108b6 0x4520ccc15f0141 0x4ec3d441c583b6 0x2443de805b038a))))) (q (q (q (q (w 0x110402dc6a3022a 0x24423581d68123 0x4b2048c05b0a56 0x1e9c1ab805b08de) (w 0x2443de8115801e 0x4543d440918f52 0x14445bf87ae822b 0x16c00787a709ea)) (q (w 0x24439d805b04a2 0x2e5a096c1150f7a 0x4b409dc05b069e 0x4543de867b0b8e) (w 0x4b63c685e900b6 0x7e4100803b03b9 0x1ffa0e2c27d0342 0x11bc57a88670772))) (q (q (w 0x19ec2e682770976 0x58438e41d780b6 0x1cec4db869d04ba 0x19ec09d812d0122) (w 0x4ee3d481d700b6 0x1eec4eb881d0175 0x1e9c3d7845b01b6 0x1ef41ab8277001e)) (q (w 0x1ea43d387b50276 0x3e048873b001e 0x4543de85190b5d 0x3e02d812d001e) (w 0x246007814300b5 0x3c34385db0975 0x300a007c09100b6 0x2b8202dc51902de)))) (q (q (q (w 0xa1c19d8651130a 0x45617182c68123 0x762096c5150a91 0x4ee30985c70aaa) (w 0x3a0b0c941001d 0xcec00741d78396 0x250403b800e83b3 0x145455841db8606)) (q (w 0x2e438041dd8a16 0x33440082010076 0x5c0d281cb113a 0x2e454541cb85c2) (w 0x1a9c14388bf03d7 0x72e00b81cb05c2 0x2a0f6c0d315fd 0x235a105c4850b06))) (q (q (w 0x5941c8420f8d02 0x143428b8a82845f 0x148c28e8a828473 0xf541ca83ec84a3) (w 0x99e2e1892a84af 0x2fea135c0611645 0x31142f642778ae6 0x9ee14584730742)) (q (w 0x17040df8a210499 0x1da122c35d048a 0x1b241b0824d861a 0x11e41e480970dae) (w 0x2f8424a84990be2 0xa3c06d82bd037e 0x185428d81e084ff 0xb8e1e983e68557)))))) (q (q (q (q (q (w 0x3a178cc411001 0x13344ad4301819a 0x1a6a187c5750642 0x18742834325802a) (w 0x52c22681468687 0x52e1498bfe828f 0xbfa1b1c4df0285 0xf9a1eec3bf0032)) (q (w 0x2c00683b10766 0xef43c0440588de 0x152c22584451542 0x5ec2378687016a) (w 0x13540a140b5880a 0x117a05ac3dd016a 0x187407b89810376 0x101623f8b8a8377))) (q (q (w 0x2d2208ca51001d 0xb6c21d40b586c6 0x1066361835e86c7 0x2464111c2230551) (w 0x4fc1684427863e 0x4fe16a82c714a2 0x202a163c2f117b5 0x13f440682d18b0e)) (q (w 0xb541b282c71412 0x115438185a685e3 0x14e4667843b882e 0x19042ac832317fa) (w 0x13fc1788b331502 0x3c0ac868d09fa 0x1d8a178c6210cb6 0x5b4514443d82da)))) (q (q (q (w 0x35943b444418672 0xd9416384410897 0x3c226c2d5050e 0x2b8416186da88ab) (w 0xdb419c844104ea 0x116c434876888b7 0x117e007845b835a 0xbec4d444679602)) (q (w 0xa6416a844115c2 0x19243ab42fb86da 0x1e1c4a082fb0883 0xbc422a845f08ce) (w 0xbc6007829905aa 0x32c17884cd0881 0x1a7c1af42fb801e 0x11562c487688883))) (q (q (w 0x1334226845b05f5 0x172178c00f05e2 0x7aa0e5c8130396 0xb540e582990f16) (w 0x17600782f100ba 0x358a0f5c0c50ea1 0xbc616a8d4106ca 0x3c0d682c71a7d)) (q (w 0x3c062800f05e2 0x29c3a1405d80ba 0xa64214804505e3 0x18c17840cd819a) (w 0x62614088df0312 0x11416581a919d1 0x27e414c82d50e86 0x33419b8189014e))))) (q (q (q (q (w 0x356a066c29905aa 0x186c0078d3d058e 0x34f2066c00f019a 0xcdc4a086ad06f6) (w 0x19c469e418985aa 0xb5430d80b90e86 0xb543888be48503 0x28b40d48ce90532)) (q (w 0x3340c489f90502 0xa6416a80b500ba 0x272459b405d801e 0x350a066c39d1182) (w 0x31cc4e181c7027e 0xcdc14c82d51282 0x350c0d18272827f 0xa6416a89ad10e2))) (q (q (w 0x250463989c30592 0xa6416a8337027e 0x4fc0138a12827f 0x16dc06689ac8313) (w 0x4fc0c4836f0cfa 0x3c14c82d500ba 0xcec0488ab280bb 0x3c16a805d0d06)) (q (w 0x24600c840680bb 0x1a0c1b683631601 0x5c40640cd86d6 0x62600b8808827f) (w 0xea20d1c6830df9 0x1a0c1b1836b0686 0x33415081a30006 0xb4a066c36d00ba)))) (q (q (q (w 0x754306825b027a 0x4f630d8aaf0b96 0x34e41ea80030751 0x172c0ea813d0afe) (w 0x202a09ec2750542 0x4f458041a3802e 0x17406689d306da 0x15e02b829a827b)) (q (w 0x1d143cb87270ec6 0x136400341a9802e 0x6a41fb80f7076e 0x11cc1bf82d305ba) (w 0x17b42f285ff0c1a 0x2dac1e18b5f1a1e 0x4f42d487370c9e 0xdb4341805d0542))) (q (q (w 0x274c13a8341067e 0x2f5c49d40f7819a 0x27cc05e81c70e46 0x274c13a80f705b6) (w 0x17415080cd0682 0x132c4c440bd8d06 0x3de3578418819b 0x4f60e98c5707bd)) (q (w 0x2c220d4c51d16cd 0xa40cb41d58be6 0x65e18c86b88053 0x14f20eac1d50549) (w 0x2a04007425b88e2 0x9d61b68c3084e7 0x1fda140c15d15bd 0x2f3c3ad42c788de)))))))) (q (q (q (q (q (q (q (w 0x28625580a085ab 0x1bd216ec4f70b09 0x10741f742f18642 0x2b9217dc3ed0afe) (w 0x223c48e80d1036e 0xcfe062800e8677 0x1e8a1a0c03b0afd 0x11417d436398b2)) (q (w 0xd8c3c840458072 0x26c115808285f7 0x32c0074083813e 0x6c600581b08137) (w 0x2d2c26080a90761 0x27fc426422b891e 0xd96190863e86c7 0x317a1b5c3571471))) (q (q (w 0x1364012437b82ae 0xce4007437f8c5e 0x1afc5858c4c8787 0xf7e1c380c109ae) (w 0x22421fbcbaf07c5 0x14943d244198cf2 0x113618787a2883b 0x10642268b2d001d)) (q (w 0x107423f86151752 0x5cc08a441d8f4a 0xeac432800f0e72 0x10743cb84190f46) (w 0x185419e41158f4a 0x1e9408a85250eae 0xce405f82ea883b 0x19f41338ae114b6)))) (q (q (q (w 0xacc177826782da 0x1aac1e486ce85df 0xd8436186c70d6a 0x90c2f8809705de) (w 0x29944258495006a 0x1e7c3c982dd0932 0x1e8c20e8797070e 0x1e9408a87571662)) (q (w 0x90e05f8738806b 0xd415d42ef81b6 0x10743cb82ef1096 0xb0a01ac1150eae) (w 0xdd4133833d065a 0x1d5c3d284f50566 0x1e5a01ac035022a 0x2f0c6264115802e))) (q (q (w 0x1bb448781150a36 0xee40108b00822b 0x4ac6268465100e 0x13343ab80cb0dde) (w 0x1e3c26181150f46 0x4560648ba08043 0x2322133c9f9001d 0x3c46d82c38642)) (q (w 0x10642eb80e90f46 0x1042177c78f0e72 0x106427a87a3061e 0x1e3c17781590a6a) (w 0xcb636082ef8042 0x21a19ccae114b5 0x113c38d817d00fa 0x313429a853302c6))))) (q (q (q (q (w 0x19f419e86ef09ea 0x1d5c196812b02da 0x185c1b7802105de 0x863d280350f1e) (w 0x152c2a685150ac9 0x1e6433f80c108de 0x861c387a50042 0x2c0201ac68707bd)) (q (w 0x21e3bd807d948e 0x1b0c37f8bfb0881 0x1ad435885870ada 0x14d420a84c50e0a) (w 0x3064208347136a 0xa2c044814d0505 0x1d5c0a981630e36 0x21041a788270182))) (q (q (w 0x21c3cb89610fe6 0xe1c3cf87930e72 0x8401a87990cb6 0x720a6c4590856) (w 0x34458a8499078e 0x1d5c0ae871a82fb 0x5f40a780bf0112 0x15b4382414f82a6)) (q (w 0x1d5a0bec49905ba 0x53c05f8535099a 0x11643f98841069e 0x1e5c32d8961029a) (w 0x53e01a87990042 0xd9c24f801d163d 0x11640a6814f079e 0xa0a0a7c523029b)))) (q (q (q (w 0x1c6c0a3828b0236 0x1d5c0a9816301a2 0x209c060817d069e 0x26d41a380971082) (w 0x1e7c3c987f30c42 0x13d422c842b070e 0x840a78797029a 0x1d5a060c0350f32)) (q (w 0x1bc05f871b0502 0x30439c87f307de 0x13d4222814f0f2e 0x116401a8799029a) (w 0xe8c1cc839e80df 0x25c60488aa8183 0x1e4c3cb8961068e 0x1904112865b0f3e))) (q (q (w 0x46e01086210c7a 0x5364208b5d04c1 0x15640a684f500f9 0x843cf87931546) (w 0x24ec47b407d844a 0x24d459685ff0046 0x2342b0856909b6 0x13d43cd8a31077a)) (q (w 0x104c04b85a3189a 0x1904037811b00fa 0xd43cc863d0b42 0x1b0203ec0210c42) (w 0x1b8c1fa816302ba 0x14cc604824b0d5e 0x13e44698aef0a6a 0x18f432082250f3e)))))) (q (q (q (q (q (w 0x8431080350f32 0x10c427f85328237 0xd43cc811b00fa 0xa2c141407d8042) (w 0x2fc39c81630e36 0x46e01a879908ca 0x1be40b181310e35 0x2dc05f80c90e72)) (q (w 0x29e40b680350f32 0x13343ab80210c42 0x53e01a879900fa 0x1d3c3c78abb0f2d) (w 0x42c082805313fe 0x1be4098871b02c6 0xff436c8481016e 0x132c3c984c5029e))) (q (q (w 0x5b405f87390f3e 0xd43cc84cd0eae 0xf5c47e415d80fa 0x42c02683e90086) (w 0x20408d86f910ba 0x313423283b9016e 0x1ce4010865b02ba 0x13343ab816d017e)) (q (w 0x1f426180350f32 0x53403b411b80de 0x414007852f084e 0x1e3c26584c50196) (w 0x1e4c08d80d11656 0x1ce40a780210f3e 0x1e642668757017e 0x1d5c064807d006a)))) (q (q (q (w 0xd43cc807d099a 0x1474518822a80fb 0x11fc5e18c4d0c5e 0x1e8c3f98d7b0f2e) (w 0x1be037807d0197 0x2c0203ec5c515ad 0x18412a88c507b2 0x3161dc8935018a)) (q (w 0x2dc00783f30ead 0x46e4c0878f165a 0x18e417d83150135 0x11a4107414f8f22) (w 0x5f62918c4c82bb 0x8fc0578d2b0549 0x14d2107c38d0722 0xe04336424b898a))) (q (q (w 0x98600b883484ab 0x4e2140c157015d 0x192c1c88b090436 0x3bc54341398622) (w 0x7ec15681fe8507 0x6760ce800e85df 0x3a158c2b1001d 0xa84067432d866e)) (q (w 0x2c6058800e819f 0x3a05cc0b9001d 0xb8400742ad855a 0xb96172800e85c3) (w 0x3a16bc2d7001d 0x69400742998532 0xbb615082ec834b 0xba2175c2a105d5))))) (q (q (q (q (w 0xa840d742e98542 0x6d615081b4835f 0x3a157c2af001d 0x24dc0074337868a) (w 0xd16485800e867b 0x3a1b3ca99001d 0xa8415b439995ce 0xf7e56d800e856f)) (q (w 0x3a1fac8b3001d 0xb640074411911a 0x10664e2800e85b3 0x3a20ecc53001d) (w 0x1de40074297852e 0xcc6198800e8883 0x3a226c2a11855 0xbe400740a5814a))) (q (q (w 0xe150800285f3 0x3a22dc2a11275 0xa840e441ad835a 0x9be137800e8393) (w 0x3a150c2a10ab9 0x19400744298852 0x7ae0f5800e80cb 0x3a0e5c1cb001d)) (q (w 0x2c44124400f85de 0xbbe0c0846f0d0e 0x41a09dc13b1019 0x3cc387445f93fe) (w 0xdc40ed446781f2 0x1a1c0bd83a3074a 0xdc614380b50f8a 0x1adc25486eb0a09)))) (q (q (q (w 0xa9422e830d1562 0x13d421c84e700ea 0x275c4208763048e 0x217440982190aea) (w 0xdd415c881509ca 0x1a1c407852b069e 0x1f141b882e1051e 0x297c1d04075816a)) (q (w 0xb84143868700ea 0x2d43e2879706e2 0x6e4603407582f6 0x245c1ad828f057a) (w 0x65a0c7c191031e 0x144427841918612 0x32405b8400832f 0xae623f88888433))) (q (q (w 0x6ea15ec5870ed1 0x161c38941bb8572 0x2aec04683dd0df6 0xe120ddc1bb08fe) (w 0xccc15c81bb1686 0x1f7a0ddc47f0c3a 0x20cc343815306d6 0x11bc0cb88670a8a)) (q (w 0x6ec5a187cb0a12 0x25f41fa837f1062 0x2d0c284847f0416 0x2cfc1eb89cc832f) (w 0x14240cb85fd0456 0x2cfc1f7419788fe 0xf3c00e80a70e26 0x129422b850f07b6))))))) (q (q (q (q (q (q (w 0x65c1c2401d88fe 0x3200ec405003a 0x33c252849f004a 0x11fc2fe8b4b08b6) (w 0x161c37d4025880a 0x12944dc800a832f 0x940f041bb87ae 0x29c252800d0a12)) (q (w 0x9620280090172 0x23423f8b4b032d 0x76012812f003a 0x123c1d880ef0375) (w 0x101423f80c30166 0x7423787b8804b 0x3d4252401d804a 0x7426f84d5001a))) (q (q (w 0xfa459f8090804b 0x11bc28783cf091a 0x137c1c2801d004a 0x139a00ec01d09aa) (w 0x7a424c402582de 0x64274409194ca 0x29407980f90b3a 0x146c33440a58882)) (q (w 0x287a097c6150c66 0x26ba0cbc4df09aa 0x9a20ddc2870cfa 0x29e445541e18c22) (w 0x82e0d2856883d3 0x1a0c06083ad1331 0x162409d83a88183 0x4d4558413b8f2e)))) (q (q (q (w 0x2fd4319882512e6 0x162440689c90b8e 0x4ea115c7970cfa 0x203209dc22b06e6) (w 0x10f2115c5c70b0e 0xe8425688130aea 0xa3c33e837503b6 0x71410b41db8f8a)) (q (w 0x202c0ed82e103ae 0xa1c2e385cf0456 0x147c55841c58fb2 0x19bc2f58973026a) (w 0x19f414381c506ea 0x4ee3ec813b0fb2 0x716409830f0ec5 0xe0a0ebc9d31306))) (q (q (w 0x76e09d87d902fe 0x75c2e789d50da9 0x20240ed81bb052e 0x4ec05a836f0c2e) (w 0xbe209dc7d90cfa 0x13ec05041bb82f6 0x1e6417d87570a6a 0x17cc31f40a18f2e)) (q (w 0x2cc34587ea83af 0x8ae20f84f283b7 0xfb4210843f0361 0x120430583bd0ac2) (w 0x6c60ed80b30d16 0xfc41f380610765 0x1d8c1c487d883b7 0x1d941c48860852f))))) (q (q (q (q (w 0x97401382970eaa 0x54c08781ff03fa 0x5441fb834f18aa 0xcfc625872303be) (w 0x12cc23784c3017e 0x116420f800b096e 0x2cd405980c303b6 0x10c02480470362)) (q (w 0x18409983ed07ae 0x54c1fb4043877a 0x10c023cd3d0a72 0xfb425984b707ae) (w 0x130c030800b0266 0x11bc59a841f089e 0x2cc06181db08b2 0x1132021c3bd0362))) (q (q (w 0xedc1f684f300e6 0x11bc02183b3081a 0x2cd406181db083e 0x2cc0d8833f017e) (w 0x6f42794043877a 0x1c640b1853880c3 0xa6c3a8410f8e6a 0xa6c3a341518e62)) (q (w 0x5420d8c7650e52 0x43c0268043061e 0x116403084d90362 0x113c20f846f08e6) (w 0xef41f683e7009a 0x1d6a087c4c30086 0x227c3e88151861e 0x12d41978b470c36)))) (q (q (q (w 0xeec0c684f30902 0x5c1ff83e30126 0x6c6295810f0922 0x9c5fe889f0fa1) (w 0x33c22d82ab090e 0x13cc01181c50966 0x27440c685a10b52 0xef42ff8cad0ac2)) (q (w 0x6f629584c30086 0x13cc16d8237035d 0x116c3ad85dd078a 0x18340c68023113e) (w 0x2ff42d085610ad2 0x1d7429584c30cb6 0x8543b78043047a 0x42a0e2c3bd0ef6))) (q (q (w 0x1c620edc53911ea 0x76c0a9816304f6 0xc0c0e287710cfa 0x1dbc11e895d0eba) (w 0x10c1de8735042a 0x1820e2c77b0986 0x1dec1de8bc31076 0x8de0ac81da842b)) (q (w 0x71418782150ea2 0x130c02183bd07aa 0x8dc3a241c58a56 0x6c40de81c50ec6) (w 0x43c2618043077a 0x6f627081888363 0x24c0e2c18d0355 0x207c3b283ff07c6)))))) (q (q (q (q (q (w 0x8de0d881bd021e 0x17ac11ec5410291 0x7d42228449088e 0x116c0d780a9001a) (w 0x158400d8233019e 0x10c1de85ff195a 0x1fbc26f87f908de 0x6c00683b2835f)) (q (w 0x6e2aa809307f6 0x8f42a581530215 0x2a4053804d08de 0xf8c2248b0f0766) (w 0x1fe426f81af0036 0x6e08782370fde 0x1d4439a832112b9 0x8dc3f780190036))) (q (q (w 0x6c42618043037a 0x18842d083648037 0x21442ff88210ac2 0x7423f83bd11ee) (w 0x13cc0e28ca28153 0x6422d80a90966 0x10c3b28215103e 0x43e0d8801b003a)) (q (w 0xd92054c0a70151 0x177c09788210c42 0x8c2b485a10bb2 0x8ac25980a9081a) (w 0x207c3b2810f07e2 0x6c400d801d042a 0x6e02182a1077a 0x182c24183c1019d)))) (q (q (q (w 0x10c1de801b091e 0x18c5e5800a8037 0x120415b83b513a2 0x123c06480b70c16) (w 0xb8a054c01b077a 0x76a087c00b08b2 0xf9c239872502c6 0x2dc1d987150e86)) (q (w 0x43c27184c30086 0x6c05484ed09b6 0x64160412f877a 0x6c05484db025e) (w 0x6e04d8019877a 0xf9c247846f00c1 0xecc2008407076a 0x6c1de80190172))) (q (q (w 0x43c232818280c3 0x6418083bd00c2 0x1024227804680c3 0x60c25b84c30ff2) (w 0x10342ff8ba90aaa 0x123c25980b90602 0x18424083bd0032 0x82c2f0800e808f)) (q (w 0x60c01e8049008e 0x18405c8301081a 0x522007c3bd0032 0xdc69f810b02a6) (w 0xfb402680630072 0x12cc0218555001e 0x1034240848f096e 0x6405c830100c2))))) (q (q (q (q (w 0xd04099400f877a 0xe944a4403787b2 0x34fc69e853902a6 0x17842ec85df006e) (w 0x15840d282ad055e 0x60c227800f11fe 0x1204206848f0986 0x6c18080610ff2)) (q (w 0x10c1de80190172 0x6e4018750801f 0x5c3a281630e4d 0x17fc55c401b8036) (w 0x21e201ec527006f 0x2843d1404789fa 0x1e443ab815f0f26 0x49c3d184cd0f32))) (q (q (w 0xa3445d40498a56 0x1e441768315054a 0x1e42030c65b0042 0x11bc60140a180de) (w 0x43e0078b008153 0x1f41c6412f8ad6 0x4ce33d8b7880fb 0x138c28b816f0b65)) (q (w 0x133c26486d68307 0x1e7c0a9864100fa 0x12f43f986210f26 0x1e94037879105f6) (w 0x1e5c00b845d0e82 0x60c3ab842b003a 0xbec4588124834b 0x1fcc00b806f001e)))) (q (q (q (w 0x130c0c1801d0f2e 0xa404d4125834a 0x3243cd86f9029e 0x13d437280b7001e) (w 0x1e7c62684690a7e 0x1e5c3f981250f26 0xa601a8791003a 0x5bc014850d0151)) (q (w 0x13c08c80128053 0xe44350826514f6 0x1ce438d8d7100fa 0x12a4129817502f2) (w 0x1d5c3f987930f3e 0x743cb801705f6 0x4e01a87910052 0x132436b82030b31))) (q (q (w 0xee4310864100fa 0x1e7c0098c4d0826 0x4942b287f30f26 0x1e5c00b82fb0eae) (w 0xd43c88029003a 0x314626401388de 0x54c0ab82530e72 0xa43ab81250aca)) (q (w 0x4c23780350f22 0x3134257810e8027 0x4c3d2812508d2 0xa428c85428053) (w 0x1e9433d81250aca 0x146427840138026 0x125406d835e8053 0x1c1425884790d96))))))))) (q (q (q (q (q (q (q (q (w 0x1dd4097811e806b 0x1e7c219806f0f22 0x25c1a389b50f26 0x1884009879909fa) (w 0x108c382404f8fe6 0x1e4c3cf8165025e 0x13f404b8347136a 0x11e405087f30c42)) (q (w 0x4c3cc804f1226 0xe04030809a809f 0x40406880db0f1e 0x5943d287f3020a) (w 0x8402487570f22 0x4c3cc8491009e 0xcfc39c404f802e 0x13c1214061809e))) (q (q (w 0x1144134404f8eae 0x1245c48020818b 0x1fcc00b8061009e 0x12600987990922) (w 0x13e009830f0f31 0x18602488530f2d 0x1e3c29280fd0941 0x43e3c8861506a2)) (q (w 0x1e5c23f8ba90229 0x31410341158092 0x13d41258537082a 0x43c34786bb022a) (w 0x1fec1c8823f0272 0x1d5c030873902ca 0x18543c88315009e 0x1e4c3cf87a50042)))) (q (q (q (w 0x1e5c23f80130f32 0x29ec0f440218092 0xe4426584c5043e 0x23e45848165190a) (w 0x92a027c621062a 0x13c050406189f2 0x1e4c00987990042 0x14740be40a18f3e)) (q (w 0x845c48646818b 0x28439c80130f32 0x26a050c33f0043 0x10bc5e740218042) (w 0x190431185390332 0x1d5c17d810f899a 0x1bc3c881650042 0x1e643c980a10e72))) (q (q (w 0x21a009c6390026 0x35ec23f8a1d018a 0x1243cb80130f46 0xf3c08d86f88043) (w 0x2d2c06280cb1462 0x1bc50e87910042 0x1e5c23f80130f46 0xc140a240138092)) (q (w 0x12610d89108043 0xc648b80311099 0x4a037c4e10285 0xc44ac408785ce) (w 0xd7465089168063 0x15434a813c8143 0x6b40528d4080ab 0x3160078d62814b))))) (q (q (q (q (w 0x10c42df8503086d 0x29605280c48197 0x292062c56b0189 0xd3c08880c503de) (w 0x1d4a08ac36d0e7e 0x7ba08ac1150702 0x1e0c4f7411986ae 0x10444c411b86ba)) (q (w 0x13c2020c169028e 0x47e270869303ba 0x1f641ab83030719 0xfec09f412580de) (w 0x17f43178ab10b0e 0x54c0928d690caa 0x1384405824901ba 0x1f1408f88150d02))) (q (q (w 0x28f455640dd801e 0x1b5c1fe807d0322 0x18840b3845300c2 0x47e100801280fb) (w 0x4a092c17304d5 0x10c5d8405f80be 0x50e0fe8012825f 0x9020a3c8f10025)) (q (w 0x4d45e340e581ca 0x18cc4e48973104a 0x171c30983750cd6 0xf1c5ac41358cfa) (w 0x2fdc24c814f836e 0xd541a88c0682d3 0xf1c0db840a82fb 0x60e06d857b0afa)))) (q (q (q (w 0xd3c05d814f057d 0x171c06d8183006e 0x14745e340378c26 0x98c35c414f8a46) (w 0x1b341c6839106a6 0x10e4221418383a6 0x17cc4a585d10323 0xa0411f81848333)) (q (w 0x4141c8802b071a 0x1d1a0c2c3130216 0xcf20d2cd3b1a32 0x31b403f809d118e) (w 0x2417e81490a2e 0x2141bb8c6901f2 0x104411382308013 0x100c041803b059e))) (q (q (w 0x3e400282990012 0x272002c08518d2 0x11d40028229046a 0x54c0ab837b010a) (w 0xcfc04d8c69034a 0x1152002c33f014a 0x31f400980a502ae 0xa6407c89bf000a)) (q (w 0x1922002c33f0136 0x141cc4009835a 0x5c3b1400582ae 0xcfc00280a48077) (w 0x4c0048768800b 0x1624002815705ae 0x29400282d70026 0x1f12002c09b067e)))))) (q (q (q (q (q (w 0x18455f4009802e 0x134085406194f2 0x20e07e846680ff 0x53a042c61704a9) (w 0x165c0e4409d8a26 0x4c60bb8130814b 0x10a2096c67b0259 0x16443e741498532)) (q (w 0x6be05b8aaa829f 0x752055c0ad0155 0x188464240ad862a 0x32e1e480ca8363) (w 0x4a0dec2790025 0x67c00941c584fa 0x6760ce8012833f 0x4a0e4c26d0025))) (q (q (w 0xb6c00941d3850e 0x76e170801283ab 0x4a0eec2890025 0x7c400941e984e2) (w 0x1c6038801283e3 0x4a039c0730025 0x18c009406780ce 0x7d616f801280c7)) (q (w 0x4a0fec2d70025 0x74400941c7838e 0x73e0e7801283a3 0x4a0d0c1a10025) (w 0x1ac00941a7834e 0x7360e6801280d7 0x4a100c2e50025 0x7dc00941f983f2)))) (q (q (q (w 0x7fe0ff801283ef 0xbaa009c1fb0025 0x29a40a641df83be 0x7ee03983ec829b) (w 0xfb2101c07114ed 0x80c392816300fe 0x2a845e381fb0e2a 0x103420083b30762)) (q (w 0x10c3ee407f880e 0xec41d981fa8407 0x162c00786fa840f 0x15ea103c2070417) (w 0x1c241db85c70766 0x1fe105807e842b 0xdb40e781d50591 0xe6c0e389828417))) (q (q (w 0x75407e836d0592 0x89e18a895c843f 0x8a60e981d50745 0x1f5a115c42701ed) (w 0x852028c31500a2 0x28f404542158c26 0xa5412381988117 0x1c220ccc2bb057e)) (q (w 0x10d401a4215842a 0x26d45fd80970246 0x13f45dd85f7068e 0x1f8c0cc40358c42) (w 0x66631083570ba2 0x47a118c0b70ecd 0x162c414423583a6 0x541534237801e))))) (q (q (q (q (w 0x73c0094107820e 0x13d40a080a8847b 0xd3c1d38667103e 0xfc54382d31026) (w 0x1604306857f0b7a 0xf645ac883d0c36 0x2a61cb876e807f 0x1d4407c804b007e)) (q (w 0x7540fa81fd0fca 0x73c1ec80630c36 0xfc07c89be807f 0x73c1ec85810c1a) (w 0x20a4353858b0c36 0x7540a3403f801e 0x7f465982ce8097 0x186c03f81b5053e))) (q (q (w 0xe5c064876e81f3 0x2dc05441418c36 0x6c08440a98fca 0x207c026807101a2) (w 0x75405a804b059e 0xa7c30d81010152 0x1cc0ff401b833a 0x71400d875103ea)) (q (w 0x1a9c011807f01f2 0x6e00788290b16 0x7f43a880a900fd 0x7e4039806b03aa) (w 0x186c414858b0026 0x8e00d800f0d4e 0x3e630d80a7059d 0x186c07c80a903f9)))) (q (q (q (w 0x7a410b829d03a6 0x1cc0a140a9838a 0x5040fe40f983ea 0x2a4380806b0286) (w 0x74c3f280f90ea2 0x162c353801b0046 0x294a00dc00f1052 0xe5454383ed00d6)) (q (w 0x162c353801b07aa 0x31ca00dc00f1052 0x7540a18aed033e 0xc4c04781848047) (w 0x73c01f801a811f 0xfe0ab808e8037 0xe72054c61911ed 0x7a410b40f983b6))) (q (q (w 0x73c0ff4141838a 0x73c0ea89ac830b 0x2d042b8895083f3 0x1d42120c5f501b6) (w 0x18340c94243802e 0x34416482cf069e 0x26630d81cf0132 0x1abc0a2c30d0289)) (q (w 0x92605b807e8327 0xa4c153424b8192 0xc0405c874284ab 0x9ae071807e84cb) (w 0x38607380e100fd 0x15fa073c0431ab5 0x2182136c3d903a2 0x12a138c08700e6))))))) (q (q (q (q (q (q (w 0x205c2c58d5b039e 0x85c14e802284f3 0x50c0de81c9036a 0x992011c1cf03fe) (w 0x7fa0dac47f1576 0x99616482cf0da2 0xa7416481c7042d 0x47a13dc90906f2)) (q (w 0x15ac073427d838a 0x9e40d381428503 0x7d407680e30e86 0x3b61408819039e) (w 0x7d43f68b8703dd 0x7fa0f7c819039e 0x7d407686ad037a 0x7bc3ed8819039e))) (q (q (w 0x62440f8281067e 0x38c15a40ed8922 0x7be02f806700fe 0x186c0fa81cf01da) (w 0x205a076c2811032 0x3b413cc58b0086 0x1b3c068827081db 0xd2a138c7db0b16)) (q (w 0x1c3431085a3170a 0x2fc3b242878d72 0x206c14389190642 0x2843c18043102e) (w 0x207c14087ed0c42 0x3b43e384910312 0x126406f8270850f 0x1aa414385030866)))) (q (q (q (w 0x10c40b881b0d66 0x1884050828f0f06 0x3b43e387ed0232 0xa042488189103e) (w 0x37c18682a481bf 0x207c07687c7051e 0x37e19f84910312 0x37c410813501cd)) (q (w 0x3b6357881081cf 0x6840d3826b04f5 0x7346ad8073023e 0x7fa09ac1f5039e) (w 0x185c0fa813503de 0x1fa09ac0df1042 0x2c602f80670162 0x47c0c683eb067d))) (q (q (w 0x1f6c2488189103e 0x2dcc05841a181ce 0x12440c4881f0342 0x802058c0e70fb6) (w 0x4d43e380b116e6 0x62440f80e70fb6 0x34402040b18922 0x195c08e8c5512a2)) (q (w 0x37c410806d0eca 0x62440f80e70fb6 0x1060db87290922 0x1043e380e904f5) (w 0x97406f882103e2 0x3a630b84a68083 0x1b43b28b730661 0x37c41080e90f8e))))) (q (q (q (q (w 0x62440f80e70fb6 0x104394825d0922 0x7140a081dd03d2 0x3c40b40418162) (w 0xc5403b87c680db 0x1f6c020820103ea 0x12440c4881f01ce 0x9940a1404184f2)) (q (w 0x37e0e680630163 0x39e1ac85c113ad 0x522074c00f1ab5 0x4761968161038e) (w 0x12a09ac19f0025 0x9b2025c063039a 0x3c35341498b8e 0x5642cd87708313))) (q (q (w 0xf94492824e833f 0x69e0de82168343 0x1c006800b00fd 0x2e26b8517000f) (w 0x2cf428a850b000d 0x2c2a5400d897e 0x19c03f41e98d7e 0x8cc08f405f80be)) (q (w 0x67419e4067845a 0x73407f806483df 0xcdc0f7406583fa 0x10440440ff83fa) (w 0x7c6052883483df 0x1a057c0af03d9 0x53c05640898112 0x9a422980ad828a)))) (q (q (q (w 0xe3411f81930d7a 0xc540b28139045e 0x8060ce827c8327 0x256162809503ed) (w 0x7de0828cbd0215 0x1cc0c082c705dd 0x25cc28f8006845b 0x5841a685cf16b6)) (q (w 0xf0c0ec867d030e 0x61e0f7874682c3 0x852079c0f305a5 0x2b4a10ac06300d6) (w 0x50410842338c26 0x14644b2886d0466 0x19ec25785c70c26 0x78e0f1889e8423))) (q (q (w 0x162c40c81ad102d 0xcfc39e41ad8b12 0x171c0d08c208467 0x18f20d0c46f0cf6) (w 0x1d22112c641044a 0xc3451d424f867e 0x9a622f86b284cb 0x98e13183190721)) (q (w 0x8bc09c825f00a1 0x2bc5a9405182ca 0x2be0b2828f15fa 0x30c25180b3110d) (w 0x1a078c47f01e2 0x148412c825f89b2 0x43a12cc6150d26 0xc14057410f8636)))))) (q (q (q (q (q (w 0x2be0b282f700ee 0x1efa0a8c1510f8d 0x23e000875b011e 0x23a087c15f021d) (w 0x221a047c75b02ae 0x1cfa0afc0c9016e 0x27fc4a8426b96e6 0x2ea41fa849c84e3)) (q (w 0x112a13cc47f0c2a 0x3c24e815f061e 0x9640c4847f0c2a 0x74523827901d2) (w 0x1cfc087873482bf 0x30c10342598222 0x57e292815e840f 0x33ba13cc0731205))) (q (q (w 0x86422d427b801e 0x2a1c1f6804500d6 0x22a022c3b907aa 0x27a045ca7b00fa) (w 0x2260b58b630112 0x27e04381730181 0x2d8c0448461000d 0x17440aa408983ba)) (q (w 0x222060c5970b26 0x155c055408982d6 0x2d5c5e1808d000e 0x2ae23f845b019e) (w 0x31a410b829d0599 0x5ae28e8006819f 0x4b433d8025000d 0x1f0c003402582de)))) (q (q (q (w 0x4b6340815d0656 0x123c5a583950155 0x87a055c61d08fe 0x724067415d82da) (w 0x18740ae80fd037a 0x136c00340cf83aa 0x1ac09a415d89da 0xc3418f86b2826b)) (q (w 0x2aec064807e82e7 0xbfa0eec47f016e 0x1fc035811f14fa 0x1384289812c842f) (w 0x3ac039885e825b 0x6f442e839e81d7 0x101a10cc92b02da 0x137c003421f8c76))) (q (q (w 0xa0618985aa84fb 0xa1e06d828f196d 0xa7c0ea82150045 0x16a011c65b03f2) (w 0x52c57f41f988de 0x5b44c1839a842b 0x1a1c23781e88513 0x138c095802483d3)) (q (w 0x8640e48982804b 0x19c2f242199256 0x19f40e985c70316 0x2ce059820680cf) (w 0x1cc69040df81be 0x17a0c5c1f502ea 0x1a1c116405f81c6 0x81e2de89d681c7))))) (q (q (q (q (w 0x20a20adc15b0725 0x208a116c7510086 0x1cf2146c74b0086 0x9d214bc7530726) (w 0x9d605b807f039a 0x2fec08382dd1799 0x13f418e828f01b6 0x1ac031807e8537)) (q (w 0xaae12980068543 0x13f4023827714c9 0x9de007882a808f 0x9c2156c1b10fad) (w 0xacc00086b312b2 0x2454510803084e3 0x2aa41ab891d0182 0x3f410542af82ca))) (q (q (w 0x4fe09f883081fb 0xd8a01dc03b0edd 0x9945c986b301da 0x18643ce40ed851e) (w 0x99603787d88417 0x9a2067c0cf0f95 0x9944094269828a 0xa740e481a684cb)) (q (w 0x7541b682cb0736 0x7260eb82a4834f 0x2052047c08f0f7d 0x57c3e9413b8276) (w 0x57c40641d78f8a 0x57c409429d9066 0x73c1d342b5907a 0x1da406787de856f)))) (q (q (q (w 0x64442040cf901a 0x109c0a280f713ae 0x1f6c4b383a681ef 0x2bb20c8c2b30fbe) (w 0x20643b281cf0586 0x75411d83470512 0x26d440d42b986da 0x13c3e342bb8b26)) (q (w 0xb061c380a50002 0x1f62161cb710fd9 0x2052162c7e702be 0x208207ec17f01fa) (w 0x1da20bfc80902be 0x1fd401f8519004a 0x2bf40f640259066 0x57c41c41ed851e))) (q (q (w 0x5c40f42c7901e 0x2600487d0859b 0x722169c3490fc9 0x14ea0e4c31f0446) (w 0x97a024c3110092 0xc2c152422389d6 0x994404425f8522 0x57c037882084cb)) (q (w 0x2472148c2b504ca 0x202a018c3570062 0x1f1216bc82b02be 0x22216dc7d9017a) (w 0x2f0c04e408980e2 0x2f43e542dd948e 0x16ea16fc8310fbe 0x4d419a807f0c0a)))))))) (q (q (q (q (q (q (w 0x73c10681c50b62 0x26041508256826b 0x43fa87e907aa 0x4c1ae8bb6838b) (w 0x27fc026818d0d66 0x279c0858105113e 0x208c3b48a1504be 0x1bc40c800f0b36)) (q (w 0x1f7c16f828f03a6 0x1a037c831038a 0x2f0c06480b7043e 0x1bc01f876909ba) (w 0x942037c1c51062 0x8364a881b7137a 0x148c28e8045000d 0x1be0378045948e))) (q (q (w 0x87e157830500ed 0x594128c933150d 0x6dc27a8ad8855f 0x6de1ab891d0676) (w 0x1bc4168a7514d1 0x1bc022829c80df 0x151c11d827080df 0x2d444f3822301ae)) (q (w 0x74c3b18cdd04be 0x3c40586830b36 0x1f64406880f051e 0x8ee037881305b6) (w 0x73c05b81350859 0x87c01f87c50ec6 0x203c0e2823b02ca 0x4d60378813101a)))) (q (q (q (w 0x2dc03f82a113b1 0x71401f87630192 0x994404880d101e 0x6ca09ac06f026a) (w 0x203c01f87630cea 0x204c09a813b102a 0x1be0e2806f101a 0xf631585d30079)) (q (w 0x124400dc01b0011 0x6ce0a4824a826b 0x5c09f80c70269 0x1da037c06f0922) (w 0x20c209ac89f0442 0x11409a87cb0686 0x1ac318421f80de 0x1ba035ca8704ae))) (q (q (w 0x35f41254221826a 0xfc58287630e4e 0x1f1416d8311040a 0xc0e282210006) (w 0x1be10f813f00de 0x1bc00d80c71025 0x63a00dc21f027e 0x20b414e889f03ca)) (q (w 0x1be15980010922 0x29a4091832717dd 0x34427a8b51041a 0x2a1c5238bc305ba) (w 0x6c03781b9051e 0x63c1ea81b6831f 0x9420c7c01b00de 0xa440af87e7033e))))) (q (q (q (q (w 0x67e248815f0fce 0x1dc454380c90c05 0x63c163819f007e 0x57c248801b00de) (w 0x1be09a82b30002 0x63e03783430f95 0x1d6c0648a3700fd 0x269405380bd08fe)) (q (w 0x29e54380d116a2 0xb720cfc9ab091d 0xe540cf40a7814e 0xabc3f687c7007e) (w 0x12440aa847f003a 0x14dc3b98534833f 0x1db42fd86270cba 0x28c21281e7075e))) (q (q (w 0xac02a829304aa 0x60c01f81050216 0xae0b2813d0dd2 0x82c0c7819f014d) (w 0x2f43ee405580de 0x2d443b7406f8f92 0x3d440f807f0192 0x2a1c00e80fb01a2)) (q (w 0x15602a883108fe 0x227c405818d0125 0x6c049c00312fe 0xb6a051c055027e) (w 0x28c02a813f0006 0x1fa4407802a8147 0x159c12d87268057 0x1d8c06480b700fe)))) (q (q (q (w 0x20243f4880f007e 0xc00d80a30056 0x1f12015c055027e 0xc40a80930f42) (w 0x15409f801b0056 0xac11b801a8057 0x25440f18a728037 0xbdc5da402b81b6)) (q (w 0x97c09a80d701a6 0xacc0008b5102b2 0x1f742cd876680ab 0xa3c12280550b0e) (w 0x3c42b856b1aaa 0xd0c3ad405582be 0x3c2c3806e8127 0x88a02ac01b00aa))) (q (q (w 0x2d4405580d116ae 0x1be30e847f024e 0x161c051c00f1015 0x5c02a801b014f) (w 0x2ae130815480ab 0x1241c6830503d9 0x40608357111e 0xb1c05740bd8566)) (q (w 0xacc17b8001017a 0x1f22057c49102ca 0x2dc046807f1576 0x11fc04984ef0192) (w 0x236057803f0b0e 0x1bc55d824b0125 0x2ac23f808d0002 0x15600d8055015e)))))) (q (q (q (q (q (w 0x15400d8017014d 0x15ac09680e880ab 0x68a02ac01b00aa 0x6c2c38055001e) (w 0x1be00e87e880ab 0x15400d856b0311 0xa840e381fe8037 0x7541b680b70512)) (q (w 0x1e603c807e80ab 0x2a046c1d504e9 0x1e2005cb3d097e 0x1e60bb828b0262) (w 0x24e3b480450ec5 0x29e4168045101d 0x9a44ff802d12a1 0x1dc0b9814504e2))) (q (q (w 0x1b9c4f3858c805b 0x7140538173005a 0x28403b828f084e 0x152016c01b0c42) (w 0x1f643e2805583a6 0xb40678093008a 0x5aa016c01b061e 0x51411540938a46)) (q (w 0x13f41a388410143 0x14ac01682bb018e 0x2dc40e2402d8036 0xb41c380a5009e) (w 0x57c3b1402d8036 0x11409d40a78ee2 0x8a055c02d053a 0x5f408440af801e)))) (q (q (q (w 0x47c02687fb05ee 0x8bc0c6825d0436 0xe1c15983eb05d2 0x2f60b2801b062a) (w 0x1aa067c1b31029 0x2f40eb80cf02be 0xa7416380a70156 0xb400d830f038a)) (q (w 0x75433e821880d7 0x1da43ef87cb1066 0x1d72055c0c7061e 0x2f63b88151015e) (w 0x4ac01e8807000d 0x33e3e987bf06ea 0x1f9c01381d50285 0x73c05b82a10366))) (q (q (w 0xc3c06380bd019e 0xb403580ab0a56 0x4ac00340ab8036 0x51403d40bd807a) (w 0x8bc09c823f018e 0xc540b287fb014a 0xb403580ab070e 0x27fc082402d8036)) (q (w 0x1ae159800105ee 0x1cac3b3847300f1 0x3c03cc7dd0462 0x2ae0b1858700f7) (w 0x91418786b300d6 0x1ae1268783051e 0x32405b8a310ded 0x203c534876b09ea))))) (q (q (q (q (w 0x9da035c30f00d6 0x1ac09d815f0b0e 0x77402a87d880d7 0xc3c0078d65116e) (w 0x1ae00d802d00d6 0x13c3af81dd0fd1 0x294187852b0582 0x161c16b40cf870e)) (q (w 0x2942c3819281a7 0x6c03580f5870e 0xa6c050406b805a 0x13f40278841012e) (w 0x18845b882bb068e 0x1a44362404f8a56 0x165c104814b06c2 0x3b42978c928143))) (q (q (w 0x2f843c480a104fe 0x70414781070482 0x13c06d8951037e 0x3b626583ca8143) (w 0x5421d8c17054d 0x114c1fe401580a6 0x5600a874f0d36 0xc3c07681f700f5)) (q (w 0x114419282a680a7 0x13ec41f85370bf2 0x14e427b801480f7 0x1ec2c380530a6a) (w 0x42c08280d901aa 0x5618781c90156 0x43ea80550ebd 0x1ac00d830f002a)))) (q (q (w 0x6f46334015805a 0x2341cd81c7003e 0xc0c30b816d034e 0x1dac50881d50986) (w 0x28d451987cd1072 0xc3c31c8015014a 0xb403580a1009e 0x6c01680f50036)) (w 0x2e0bd800a802b 0x7e40480750fb1 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,1139537709519003701),(2,100609676443681),(3,14631420108),(4,117659959001142),(5,17181712577),(6,140754602959008),(7,229),(9,792724804889280552),(10,684600473231360025),(11,2072663),(12,1876021),(13,83571205644313),(14,1843415),(15,963823102587306024),(16,4362559541),(17,77077544423121493894275112),(18,569520424797685193559438172185),(19,17047003262),(20,17114603740),(21,391843407708102681),(23,8522967772538641825847),(24,21103644621062941758269228964055973928),(25,30226355516597670351446041),(26,2576175536713881281385732613005337),(27,9408879931157423513625),(29,117658214170652),(30,140203236384958),(31,3911007016939516305433),(32,123155570753623),(33,1876121),(34,1040449721623552040),(35,38387195238940656766492694),(36,571992890495377453),(37,106115154108456),(39,38388006922706997456838681),(40,20771337609743961784390299934842495001),(43,22541934731281),(44,8522967767039607234585),(45,140202833739933),(46,12953509940),(47,824242854582886440),(48,1416267481563032150045984118791972550156320800),(49,9195020328),(50,968374534258720808),(51,631425590885602350720634388520),(52,2535541388632694783153534759567392),(54,15033204832),(55,15100198979),(56,9731907624),(57,10268778536),(59,4026982453),(60,1026875694917058576),(62,314474552821496182661750202385),(63,9798992004),(64,8117504253867792375965),(65,100615448461398),(66,140754602909879),(67,106115288473640),(68,119857304707112),(69,1416267481563032150041148046574120163411820576),(71,58035154658964850273067033),(72,8522967770889374326806),(73,14967038156),(74,472950223541218124266982146088),(75,563017030140936269),(76,69822255308792517060386856),(77,1286196),(78,122609976574048),(79,139101174177832),(81,14362116182),(82,105561505751093),(83,85770363387932),(84,127008492937366),(86,37782621554081212985098284),(87,9408879915220947345448),(88,74355727132368820700774440),(89,1253510),(90,15101075639),(92,1204276),(93,391851654649405465),(94,1148544912264249501),(96,69826169716801),(98,10201391128),(99,3763527634444456624153),(101,572025879065714767),(102,2576175538225075449395465035399212),(103,314474552489405242591446212633),(105,125352782127190),(110,1139534415145648214),(111,9076626847212118392872),(112,10268893316),(113,123708011388968),(114,8523364120095464931460),(115,572025879065534511),(116,15436873824),(117,968380035106021416),(120,135254360121497),(121,9076653868811560468627),(123,314474552821518692962500255790),(124,77378373754336014173110312),(125,127008023134343),(126,8523265057395665715240),(127,1139511322648936488),(129,126458199605381),(131,238718269719232517),(134,563003285104205849),(135,563003284164976669),(136,548888),(138,860288144343277592),(139,698236568946338024480699547666),(140,38388006918186353922859061),(141,122106193817080500637327413),(142,9076667382909312073768),(143,828759099466383400),(144,75566055071195379099197597),(145,69825297080375),(146,106115221364871),(148,127007485730952),(149,17114554525),(151,126456052260918),(153,140202833731774),(155,423386197420032007),(157,117656200593472),(159,126458199507046),(160,12483698728),(163,869295894293446696),(164,140203235794984),(166,2576175533086661015109635825705004),(167,4021840609816753848364),(170,7181353014),(173,4686035980413466550289),(174,14832746653),(175,2089175),(176,1148524020536574004),(180,77077543819580861120192534),(184,88520953921552),(191,123153758814294),(194,8523224525002375233576),(195,123159664394264),(196,16913318012),(197,123707340300328),(200,554655172791272209566497505320),(202,126459139588160),(203,1013431426019229760),(204,38388006918205595376345110),(205,139646432870424),(206,95118829191208),(208,140203236532414),(209,139103523487844),(210,1008892088639037473),(212,8228216244057733791768),(213,68723033800733),(214,1008906928287809577),(215,1026917482600996964),(216,572025876515356719),(217,140203235975208),(218,1008924526312685620),(221,123708011642932),(225,10847144907794660253702),(227,100617059360808),(228,8389042221),(229,1135024766794563636),(230,100616522227752),(231,127005875298344),(232,127004801294376),(233,12953460776),(235,100064014549046),(236,139101174472756),(237,106115287646248),(238,14429905053),(239,833265996822650921),(240,752682354924100121503320973317),(244,15101075616),(245,138546787024920),(247,123159664861280),(248,138551350878261),(249,47831507476487),(250,101717107744808),(251,15089828501748025860113),(252,17114603677),(253,108864805740584),(254,101717106917416),(256,828757448319205416),(257,105563384741952),(259,131400163369022),(263,2150158270771006118245676798615584),(264,140203236532264),(265,311992928795593608199726792726),(266,91300921871206619983361405282044152583069686500106244),(267,8301863592267556634664),(273,16980353230),(274,68727664771117),(275,68725651284021),(276,9445602264933259804712),(278,138546787418136),(281,100059182432280),(282,869295894159228968),(283,16912449577),(284,1026944425065545828),(286,8523220017553651859496),(288,3800475183379724541977),(289,83571205922840),(292,10537189508),(295,125351036878872),(297,123709756670112),(300,7084252369417610731544),(305,562985690569449504),(307,846777896961876020),(309,7084234340170996293656),(310,130857386958888),(311,8993013784),(313,8412152194057900466201),(316,13758570536),(317,10200883224),(318,123709890969806),(320,4685909879623900373021),(321,127008022667399),(322,1013415480079679516),(323,2555846079644937008645069045334041),(326,126450683117592),(331,628928551690138829373604864024),(332,12282388532),(334,126452293746774),(336,9799016488),(337,436896996973273113),(341,1013424279193747616),(342,21104029996749233944022164848253411334),(344,846777896962129972),(346,138546921832534),(347,8523219990611120283688),(348,304925072098675925108708512241203047424040),(349,1008876143908839511),(350,126454307004444),(352,554652148410678809195656421401),(353,123153825849411),(354,105561572687936),(356,855785096552431766),(358,123153624596567),(360,125358687707222),(361,117660630089792),(362,55011880739619910873260086),(363,125352782102614),(364,9408663727593414115380),(376,563009333559205917),(377,33539064520742),(378,441397847553171511),(383,15101100168),(384,1089588),(391,68725986730013),(395,100065826226204),(404,307041168527758110209454997532),(408,1148513574035103796),(412,1148524020469547165),(414,846777897297674292),(415,1253428),(418,139100905914420),(419,572025878663061551),(435,140204712501300),(436,140200686117036),(444,140200551833772),(446,1040432131183337622),(453,563017027993190445),(460,8993013788),(469,68723168157725),(486,1468229558850871302),(495,1148515222295814196),(496,1040449725516660871),(505,35737819324445),(519,4685909891719199383577),(524,8523251547150365147188),(526,1148557008100360244),(545,4095636594410358423596),(561,140752589668557),(574,1751949738842415122),(580,572017630178107414),(599,140203236532443),(611,69826370822199),(632,140202833854684),(689,15503843494),(699,125354594041884),(711,572024229798355023),(714,69825095983126),(719,51682885427219),(722,391851654649405462),(732,824242854582845526),(744,572024230267854903),(759,140750441873565),(769,1144032512986611838),(797,14430101639),(804,125354794885148),(805,59927746158624),(806,125357210992681),(822,1153061708849963198),(827,15503909047),(834,140754602958993),(839,1751958533056086060),(841,17114833101),(842,1823994134176776196),(843,1842008532686258180),(848,3318043),(857,1783483730447679532),(860,1842030525603495980),(878,1837518131762454546),(880,32039854998555396720312336),(882,69827377741871),(887,17114456257),(888,140203236532400),(899,3006759),(918,138553901154345),(921,77379296154583495754104856),(938,572010485164728352),(950,436884902143983641),(954,4685909894469454929945),(959,9224227824150620070045),(961,572025875844210733),(962,8707800048278948495422),(964,5839020087),(982,127008693756039),(1009,563017030409134125),(1027,140203236368577),(1038,4095641094161963606038),(1062,34088551882774),(1066,571992890495352854),(1070,12953575596),(1079,15053034108739421585474),(1086,833201119059836952),(1091,118210855846020),(1098,125359358795872),(1099,6789090952340602093596),(1107,1153060608666992819),(1109,262470492037476332793191841836),(1112,1148556458747240655),(1125,125357211312192),(1129,69825498669118),(1139,15436906537),(1145,563017030140600349),(1148,69827377725500),(1149,571992890495352870),(1152,125351036682264),(1153,1679496),(1162,571992890495336480),(1164,69827377856572),(1175,184665178586136593),(1177,10133700633),(1188,864776896871931929),(1198,68725651243061),(1203,8523260544995784310824),(1208,562985690770677785),(1215,55529028624425),(1222,824242854582878340),(1242,572025879535558743),(1254,15101116552),(1259,69827377872958),(1260,127008693616775),(1261,9297978754048064987190),(1263,9298194926832661831741),(1275,140754602811564),(1279,14647012062339038109700),(1283,34088551653395),(1285,572010485097168925),(1288,106115690905654),(1296,69822679752751),(1304,14899929223),(1305,16912310332),(1315,15503966423),(1340,572024229395554336),(1341,572025876515348512),(1347,15503909014),(1354,572024229395554366),(1364,4685864843627626668057),(1370,125358687567913),(1374,114362968227976),(1386,563017030140698653),(1412,563017030878896181),(1437,563003285842878496),(1438,140752589668512),(1450,572017629976780822),(1454,2576128490155799620174094440783916),(1462,15301369897),(1465,68723839262773),(1470,572025878461554743),(1476,572025878662783005),(1494,126454105686044),(1496,126459139506230),(1501,4686035998007800373303),(1505,16980304077),(1511,563003286044024861),(1513,572013781216305199),(1518,1648378493358686257),(1520,391847256133115929),(1534,69827377856604),(1552,1153061709118496958),(1558,106113677393944),(1560,855785096552431751),(1564,314473645979557527896218501152),(1567,106113677393948),(1588,12819292332),(1597,869294794445946934),(1601,1008906931979452512),(1609,47832447057945),(1638,436871705521209361),(1639,53329065615377),(1651,125359358738473),(1658,139653278580777),(1680,828762947488784520),(1691,35736074264598),(1698,123709823770784),(1699,125356539822121),(1706,139653413634174),(1713,126459139260440),(1714,125354795393052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2727957 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x7440c80451011 0x3a2016c015003e 0xb42b5801f003a 0x2bc3e3401f802a) (w 0xb640c87db1042 0x1f6c3e381d30571 0x1a1c63d8b3c80a7 0x7dc4374055816a)) (q (w 0xc8439088f91232 0x15140a9828502f2 0x1f544b38563032e 0x14c23780550fbe) (w 0x3dc37284f50a06 0x31ec0f44053818e 0x8443f34055816a 0x14c01680550fbe))) (q (q (w 0x7c00a801b018e 0xd6c0838214805b 0x36c1208bd30f06 0x1884147878917c2) (w 0x1ae2b580e880a7 0x15ac00780550329 0x1da029c05300d6 0x1d6a035c1c9050e)) (q (w 0x1f9a03ac7d303f2 0x130c07480550052 0x8a203dc32112ba 0x1f1c5088c3f0cfa) (w 0x1d72046c7db1042 0x15423787e700b6 0x1ac2b5807b011a 0x6c00f802d00a6)))) (q (q (q (w 0x5ec0f4401f802a 0x7c3f0881b005b 0x3641e6401f802a 0x140423c85950926) (w 0x1b4c37984d107f2 0x29401081c90d72 0x246420d81b1070e 0x8f2029c31511f2)) (q (w 0x1fd40c6810b009a 0x6ac0ab808f04ba 0x14c0938971007e 0x14e1c380a51552) (w 0x1da202ac6f11009 0x68202dc7710422 0x2764012406b869e 0x32405b82a100fe))) (q (q (w 0x1543fa402580b6 0x944b8803f04ba 0x1d92012c387014a 0x1fb4410803f0366) (w 0x29402980251032 0x6c00a801f070e 0x7242c3814e804b 0x246420d80e70042)) (q (w 0x13c2010c31511f2 0x482029c00709aa 0x1c0a084f50c6e 0xf1c1e980130926) (w 0xbfc1f781cd0916 0x11bc150807f1206 0x1dc2009c0c9016e 0x4e03a80130052))))) (q (q (q (q (w 0x63400985870065 0xa9415484c30bf2 0x3a418a8b73044e 0x54012856b0042) (w 0xaaa009c01b003e 0x3514150846f1206 0x1d8c271816f016e 0x135413e4021803a)) (q (w 0x1dc0aa803e804b 0x4c0378021062a 0x1f1a010c01b003e 0xfc3b28b7303ba) (w 0x8440d87ed1012 0x4c00d801f002a 0x13c445880248027 0x162c0514015801e))) (q (q (w 0x1d9200fc013003a 0x1fb4404803f03ba 0x3045b982c1019e 0x239c33b87c88043) (w 0x960078ab50b16 0x25fc03c8ccf102d 0x84012800f0756 0x7e00d801f0026)) (q (w 0x1f72010c3150559 0x9600787c9016a 0x6c420d81c90159 0x9418a88f91612) (w 0x9601586210b16 0x860f981c90041 0x6c0098025003d 0xd1c02780f6804b)))) (q (q (q (w 0xac010858b00da 0x7c01282c30576 0x1a00fc0130036 0x2141c084630266) (w 0xb5a010c67b0a32 0x7c009800f0b16 0x1d9c02b872a804b 0x20ac33d81f90d0a)) (q (w 0x4a014c58b001e 0xa4009402b8b16 0x1fc40284029803e 0x162c0078315102e) (w 0xa401280130036 0xce431a877e804b 0xc3c66780788067 0x94007802b102e))) (q (q (w 0x9601480130036 0x1dac2f7803303bd 0xbc41ba867d0606 0x206c0528a331072) (w 0x6c31c80250b22 0x4e014801f0026 0x4c00780451ac5 0x3ca00dc0130e8a)) (q (w 0xefc03f401f853e 0x9615082ff13b2 0x186c0e78115003d 0x4a44818006803f) (w 0x54c38b825300e2 0x11bc32d829702b6 0x1d44012801f0e7a 0x7e009801b0006)))))) (q (q (q (q (q (w 0x1cd2014cc2d03d1 0xa439f801f016e 0x7e0098747004a 0x46c34a80110491) (w 0x1cf4147859f026e 0x19942de826d056e 0x13f44798735136a 0x1d340888621003e)) (q (w 0x4c00d80030ea2 0x8c0d982588023 0x8443a3800f0ea2 0x7e00d80130006) (w 0x1cca011c01304d5 0xdd44038c210c66 0x1cf4011867d03a6 0x1d440088753003e))) (q (q (w 0xe009801b0006 0xc3a580130189 0xe009827b0026 0x1cc05880c30b71) (w 0x460e7861b03ea 0x7440640138006 0x4e009801b9032 0x1c25781191029)) (q (w 0x38c4e687d907a2 0x40408881ef0f8a 0xc13c80730026 0x8e04e8a46803f) (w 0x7bc06e801f1025 0xc00982790046 0x1eb405940138036 0xc02080030037)))) (q (q (q (w 0x1cc089401f8026 0xeac3ae40238006 0x102014c003017e 0xae00180130316) (w 0x1f2c2488b73027d 0xae0158013003e 0x21c06180e10045 0x7c01587df0302)) (q (w 0x4e00180130082 0x4600180110f89 0xa0c0fd83bf01c9 0x4400fc07307aa) (w 0x59c38f40118006 0x4ac1a78089071a 0x43c3ad8279017a 0x4443e98009062a))) (q (q (w 0x15ac00984910202 0x2632015c0030022 0x186c019c0b10186 0x1cc01581f5039e) (w 0x2e2418b402b8006 0x124401582b70012 0x15ac00980030022 0xc05f803a8023)) (q (w 0x91c33384f50152 0x30415283050062 0x344140804911f6 0xa3c2b58013109a) (w 0x44408c801106ae 0x442b580030202 0x20540a480b28057 0x42018c003003e))))) (q (q (q (q (w 0x2fc3b7403b87e6 0xc400b8b730076 0xac01dc0030022 0x4401d8357005e) (w 0x47a008c56b0026 0xae0e98067004e 0xc10980d1112d 0x2fc3b5402f851e)) (q (w 0xc7c0148087005e 0xc03983ab00ee 0x1f94043802a805f 0x5c0218073005e) (w 0xc600880030062 0x259c3df86130065 0x1cc080887d0fce 0x21f402180730056))) (q (q (w 0xc08080110062 0x3f4162402b802e 0x44018802b03ae 0x5c01487e48057) (w 0xc609280b28053 0xc014803b810e 0x1cc01940298022 0x21f44b387bf0c36)) (q (w 0xc08080110052 0xa443e80308067 0xcc00181010022 0xc00f87d88053) (w 0xa008c0290022 0x3ac3b1401f817e 0x440438029003e 0x15ac00988f30006)))) (q (q (q (w 0x204a00fc02b0c42 0x3aa015c003013e 0x440158003010e 0x1f7a008c029003e) (w 0x7e008883116e6 0xc014c0430329 0x440c4801116e6 0xbc418402b802e)) (q (w 0x3592017c0170022 0x2fc01781890756 0x4400b802b070e 0xa72015c0030086) (w 0xc021802b01a6 0x17c011402b8022 0x83a011c0031a42 0x40408880690996))) (q (q (w 0x5c2017c3150006 0xbc27d853708a2 0x4440878b3b03e2 0x8c0a980170202) (w 0x37a011c00303ea 0x7d40398103131a 0xc60978002805f 0xc46aa8617005d)) (q (w 0xc021802b0022 0x53435081168057 0x48c08d858f019a 0x7c3c1859f00ee) (w 0x26d400181010222 0x2ec427e86210cca 0x13f447981f1012e 0x7e31080170022))))))) (q (q (q (q (q (q (w 0x8e40ba848d0a89 0x161c17f827908de 0x7c0f7801300e6 0xec001802b0086) (w 0x5c00881890006 0x7e0c581ee8027 0x10c00880230329 0xc009801f0006)) (q (w 0x7c02580b2803f 0x5c0c480030026 0x10c16840138022 0x44009880d0006) (w 0xc02185768027 0xa045d682810b0e 0x3a200fc0110006 0x7c009801d0022))) (q (q (w 0xc008812e803f 0x44014401f803e 0x355200fc01f0006 0x44001801f0086) (w 0x4a008c01302be 0x44001808701d6 0x187407880028023 0xa32008c0110026)) (q (w 0x162c080847f07c2 0xc07780110b12 0x20aa009c0030166 0x10c0d1401f8086) (w 0x442c580130006 0x8b45c485768047 0x6400181010046 0x2402014c0110b16)))) (q (q (q (w 0x8c1168111021e 0x162c00180190202 0x19b400340238022 0x19f440383750dde) (w 0x7c30980230406 0x239c001858b0052 0x239a00fc0110032 0x7bc00880190036)) (q (w 0xe0018013003e 0x6ea008cbbb0e7d 0x22c3b640138006 0xd5c0b2838b152a) (w 0x6631082b30002 0xd200dc0030135 0x36c1598001008e 0x8e00180b8803f))) (q (q (w 0x7e29582bb003d 0xa6001809b0ed1 0x53a015c003067d 0x6d2017c4cf0c96) (w 0x1d12018c003003a 0xac2019c003067e 0xc18040358006 0xfe00182988077)) (q (w 0xcf2021c00303b1 0xc1a240458006 0x1260018366808f 0x9ca025c0030651) (w 0xc133404f8006 0x15600183de80a3 0x106202bc00305b1 0xc20e405b8006))))) (q (q (q (q (w 0x19e001833080bf 0x9ba034c0030335 0xc0f5406d8006 0x1c600181ca80df) (w 0xe6202ec00300b9 0xc0ed40738006 0x16001800480eb 0x67203bc00303f9)) (q (w 0xc07c40798006 0x216001816080f7 0x802043c00301fd 0xc03240898006) (w 0x22e001811c80cb 0x8ca046c003049d 0xc0d6408f8006 0x1d1c020817e8007))) (q (q (w 0xec518807e8083 0x26c31d81a88137 0xac5e1802300da 0x2b5400d8734813f) (w 0xac04f806f0c42 0xac39f409f8066 0x62204fc09f0143 0x6408280d1150e)) (q (w 0x3c0b2804f0182 0x8c049809a8147 0x28e05180939786 0x1a3c4ff86bb03c1) (w 0x87418381050d66 0x24541c68a210182 0x43c3e840a586ae 0x400d80930eb6)))) (q (q (q (w 0x1a5a051c09f0146 0x11f436e86bb03c2 0x2a60078165009e 0x15440e1870717b9) (w 0x131c53c80a905ea 0x874025862905e6 0x281c51088d301ae 0x1db40528105071a)) (q (w 0x202c40783570032 0x13c0b280a30f8a 0x66007809f0002 0x178a025c01b0eb9) (w 0x168c5ae89d70b7a 0x8945fe844f0b42 0x12c2668a0b021a 0x1a243f2862114f2))) (q (q (w 0x196c3ee87e10126 0x6c4a4404b801e 0x643df87d90096 0x207a00cc001013e) (w 0x161c221404b8126 0x29ec5be89d70872 0xe34510821d0096 0x3c40b8357071e)) (q (w 0x12c00d81a48097 0x1f1c40487db0056 0x14403f40198032 0x194036404b8046) (w 0x3c01587490b16 0x8c01d807e80a3 0x13c051c065013f 0x14600c800f00a2)))))) (q (q (q (q (q (w 0x71c0e680470095 0xfc0438c690592 0x6c3b1404780ee 0x20c0238813021e) (w 0xac3a2804f0076 0x3c00c80510fd2 0x146011807e808f 0x6402380311011)) (q (w 0x28c027873e8063 0xc43ed87d90056 0x51a00cc00f0032 0x1a0c03d403180ea) (w 0x358a023c04303a6 0x22c025407f81f6 0x1d401f861d00ca 0x11fc03f806c8097))) (q (q (w 0x2af2032c02b001e 0x147429b8007089e 0x221c04d84f50a46 0x564011803b0542) (w 0x194049801b0ede 0x1d9c07d82bc80ff 0x11fc00d8073001e 0x2d740e9878480e7)) (q (w 0x1684086844f082e 0x13e427f83230b22 0x188429a88f917fa 0x13340ac804b0002) (w 0x3c07d8bb08107 0x20c23f803b00a2 0x19403f804b00e6 0x240c04e404b8032)))) (q (q (q (w 0xec02880631462 0x162c046404b8096 0x12c007804f00a3 0x12e007804b19ce) (w 0xc603181d10061 0x1e42d888a70069 0x1d4341804710ba 0x2d7410340358086)) (q (w 0x74c2d085a30bce 0x282c227863d044a 0x56408684cd14f2 0x204c00d86210ec6) (w 0x2024027880f0fd2 0x6402580331016 0x20240278035001e 0x3c00c804b0066))) (q (q (w 0x10c02e87c48087 0x1ba00cc0190096 0x42021c019002e 0x4600c80430056) (w 0x7c248840f05a5 0x1d9a008c0190022 0x2f3c2c380478036 0xb2a025c00f09fa)) (q (w 0x186c01f8077022a 0xac3a5873d039e 0x6402180a10096 0x5c0c440438022) (w 0x734618404b8ad6 0x26409f406580ee 0x124400480770096 0x73404f404b89fa))))) (q (q (q (q (w 0x64008804a80e7 0x161c3f18c388097 0x13f43df87c902ca 0x1b8203fc00f0c42) (w 0x1dd429b807d098a 0x25c16182bb14f2 0x188400c84fd02ca 0x64400788ca80fb)) (q (w 0x4403f807d0032 0x4602580190086 0x4400c8017046d 0xd1c13180608087) (w 0x12e27e8621012e 0x12c002801b05a9 0x6427e8bbb0576 0x10c008864d0222))) (q (q (w 0xaec0254061801e 0x19340b280190586 0x3c021801100c2 0x124401a80708023) (w 0x5c39640358032 0x90c27e80db0122 0x17400440438056 0x4424880350086)) (q (w 0xc403640358032 0x7c007802b1ac6 0x10e00880350032 0x1d52025c05d011d) (w 0x1743ad8159099a 0x44021804b0036 0x144021c0350032 0xd400c801f001e)))) (q (q (q (w 0x3c02e8d46803f 0x46008801f0086 0x7e00781a31051 0xd600882cd0031) (w 0x12242d2881d0331 0x205c021c0db06ae 0x443ed8491030e 0x2062025c00f0032)) (q (w 0xd3c455805b0196 0xe340d884cf0992 0x6c3b2831b11f2 0x1fb403b803b1906) (w 0x205c31087e31036 0x1f6c01a800514f6 0xc00780190022 0x4401a804b0f8e))) (q (q (w 0x3c00888948033 0x2064018809e806b 0x162c0088019006a 0x460078011102e) (w 0x3c4058019803a 0xc4248801e8063 0x12e007808c806b 0x91c2b982950885)) (q (w 0xe2c15f88550a06 0x36c5be80bb0ba2 0xc4025862106ae 0xbc48c4031806a) (w 0x1453d831b11f2 0x3c01a80310f92 0x11c01a831b0362 0xb43ee402f801e)))))))) (q (q (q (q (q (w 0xb60078011005e 0x2034012c0230049 0xb400885870b16 0x9740c240198032) (w 0x14084838f009a 0xb2c1a782cf01a2 0xfc03b861b039e 0x3c0128d62805f)) (q (w 0x4fa018c0110056 0xafc05d857300b2 0x2406d835716aa 0x10c00c40358922) (w 0x945d84043805a 0x6400880350086 0x940ca4043801e 0x1dc03a8043004b))) (q (q (w 0x11e00780310022 0xbc09f85870059 0x6600c8491006a 0x9740118065042d) (w 0x277c1c68391069e 0x10c002802f0036 0x18e401680110b0e 0x4c01240198032)) (q (w 0x11c00780190022 0x46016858b0062 0x4400782a305ad 0x205c28c80148027) (w 0xb5c00b882b0026 0x1f240258011001e 0x57c3a94013801e 0x4a00ac0110e8a)))) (q (q (q (w 0x147c02f40138b0e 0x1244fb8223000e 0x15a003c6930cea 0x1cc01d88150b72) (w 0x5c00a80110146 0x734036401580de 0x4543a986170596 0xac008803f00ee)) (q (w 0x660098015802a 0x9600780111aa9 0x27c0e68933059d 0xfc2b580250c2e) (w 0x64009800500ee 0x1e404a8044800b 0xb3c165803906f2 0x1dc01f809f039a))) (q (q (w 0x180c54340138c2e 0x205400288330076 0x4403440198022 0x4400d8770804b) (w 0x6401280db1a6e 0xca00cc0110fa6 0x1cd2012c01902be 0x102016c01b0056)) (q (w 0x143a5810f0422 0x4400b806f005a 0x6401280010056 0x4400d80a6804b) (w 0x43c00382b4805b 0x5fa003c011005a 0x6400080070422 0x1e0088005053a))))) (q (q (q (q (w 0x36c01b84f502d1 0x36c69b8029005b 0xe3403587c68053 0x1d6c4ed8157021e) (w 0xa43e580090036 0x5c0af8001000a 0x60128019000e 0xbc00880131065)) (q (w 0x60008005002a 0x8c15080750469 0x4400087e7004e 0x1cfc0168194800b) (w 0x1400087bf0056 0x2241b44007801e 0x21404f807b00c6 0x1c0e9867d00ea))) (q (q (w 0x4002815f0276 0x600280130022 0x3c000801119e9 0x1e2c58000800b) (w 0xb447340098096 0x351c0078001009e 0x2009c00f0002 0x4c00240158c92)) (q (w 0x3c0008ce70012 0x57c2c5801e8027 0x119404040198002 0x2f4033815d0772) (w 0xe0401f837d007a 0x400280d111ce 0x1540d7401f801e 0x7c66680070e56)))) (q (q (q (w 0x40078009000a 0x6600c8004800f 0x1c00c810f0029 0x45b6800f0026) (w 0x4c02e864d001e 0x4c001800f0002 0x7455a40038002 0x1f42003c00f0002)) (q (w 0x324c3ad400f9926 0x146423180528027 0xc6c1c6834f0266 0x1c00b800f0026) (w 0x6c33d800d02a6 0x1e00180050012 0x1efc39080db125d 0x340a9800b02f2))) (w 0x1c09d80010cf6 0xc00e80050012 0xc00280210022 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2727957 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4099,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1041 u116 116),(R u101 Z1890 101),(R u121 Z2937 121)⟩,⟨Z293,(R u120 Z1223 120),(R u121 (R u106 Z2096 106) 121),(R u120 Z3304 120)⟩,⟨Z565,Z1496,Z2394,Z3811⟩,⟨Z822,(R u79 Z1598 79),(R Z2644 u116 116),Z3999⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4140,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),(R u101 Z1934 101),(R u57 Z3106 57)⟩,⟨Z405,Z1288,(R Z2219 u108 108),Z3447⟩,⟨Z654,Z1519,Z2425,Z3903⟩,⟨Z922,Z1656,Z2753,Z4029⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1133 21),(R u101 Z1986 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u74 Z499 74),Z1369,Z2325,Z3602⟩,⟨(R u79 Z758 79),Z1542,Z2477,Z3926⟩,⟨Z956,(R u100 Z1754 100),Z2824,Z4051⟩⟩,⟨⟨(R u100 Z176 100),Z1190,(R u120 Z2047 120),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z539 79),Z1431,(R u106 Z2367 106),Z3689⟩,⟨Z794,(R Z1577 u15 15),(R (R Z2588 u116 116) u122 122),Z3948⟩,⟨Z990,Z1811,(R u120 Z2901 120),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1057 21),(R u101 Z1895 101),(R u121 Z2941 121)⟩,⟨(R u79 Z335 79),(R u120 Z1227 120),(R u106 (R u74 Z2150 74) 106),(R Z3313 u124 124)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1504,Z2409,Z3823⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1627 u28 28) u160 160),(R u60 (R u52 Z2656 52) 60),Z4013⟩⟩,⟨⟨⟨Z88,Z4146,Z88,Z88⟩,(R u85 Z1104 85),Z1957,(R u57 Z3118 57)⟩,⟨(R u74 (R u65 Z437 65) 74),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2276,Z3501⟩,⟨Z674,Z1525,Z2429,Z3909⟩,⟨Z927,(R u37 (R u1 Z1666 1) 37),(R u120 Z2790 120),Z4035⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1143 21),(R u101 Z1997 101),Z3198⟩,⟨(R u106 (R u74 Z503 74) 106),Z1388,Z2339,Z3611⟩,⟨(R u79 Z772 79),Z1546,Z2485,Z3932⟩,⟨Z968,Z1782,(R u120 Z2838 120),Z4057⟩⟩,⟨⟨(R u100 Z182 100),(R Z1205 u56 56),(R u120 Z2051 120),Z3258⟩,⟨(R u79 Z544 79),(R Z1443 u124 124),Z2371,Z3701⟩,⟨(R u79 Z804 79),Z1583,(R (R Z2593 u116 116) u122 122),Z3954⟩,⟨(R u52 Z1008 52),(R (R u100 Z1866 100) u108 108),(R u120 Z2909 120),Z4083⟩⟩⟩,⟨⟨⟨⟨Z35,Z4128,Z35,Z35⟩,(R u85 Z1064 85),(R u101 (R Z1904 u69 69) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z349 u69 69),(R u57 Z1242 57),Z2170,Z3321⟩,⟨(R u74 Z605 74),Z1511,Z2414,Z3866⟩,⟨Z897,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),Z4019⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4152,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1108 85),(R u37 Z1961 37),(R u121 Z3138 121)⟩,⟨(R u74 Z488 74),(R Z1336 u122 122),(R Z2299 u173 173),Z3519⟩,⟨Z700,Z1532,Z2444,Z3916⟩,⟨(R Z932 u81 81),(R u101 (R u65 Z1692 65) 101),(R u120 Z2794 120),Z4041⟩⟩,⟨⟨Z149,(R u85 Z1157 85),Z2020,(R Z3205 u122 122)⟩,⟨Z512,Z1392,(R Z2351 u42 42),Z3649⟩,⟨(R u79 Z776 79),Z1554,(R u57 Z2490 57),Z3938⟩,⟨Z972,(R u100 Z1797 100),(R u120 Z2842 120),Z4063⟩⟩,⟨⟨(R u100 Z186 100),(R u120 Z1215 120),(R u100 Z2055 100),Z3262⟩,⟨Z548,(R u21 Z1449 21),Z2375,Z3747⟩,⟨(R u79 Z808 79),(R u79 Z1587 79),Z2610,Z3960⟩,⟨Z1020,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u57 Z2924 57),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4134,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1076,(R u37 Z1910 37),(R u121 Z3039 121)⟩,⟨Z400,(R u121 Z1265 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨(R (R Z644 u5 5) u15 15),Z1515,(R u79 Z2418 79),Z3896⟩,⟨Z904,Z1646,(R u101 (R u85 Z2736 85) 101),Z4025⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4160,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1128,(R u37 Z1972 37),Z3158⟩,⟨(R u106 (R u74 Z495 74) 106),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2316 101),Z3525⟩,⟨(R u79 Z751 79),Z1538,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3922⟩,⟨Z941,(R u106 (R u100 Z1749 100) 106),Z2799,Z4045⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1170 85),(R u120 (R u100 Z2043 100) 120),(R Z3210 u122 122)⟩,⟨Z521,Z1423,(R u106 Z2361 106),Z3665⟩,⟨Z790,Z1562,Z2541,Z3944⟩,⟨(R Z983 u81 81),(R u100 Z1801 100),(R u120 Z2888 120),Z4069⟩⟩,⟨⟨Z284,Z1219,(R u57 Z2076 57),Z3294⟩,⟨(R u79 Z555 79),(R u85 Z1481 85),Z2385,Z3756⟩,⟨(R u79 Z812 79),Z1592,Z2640,Z3987⟩,⟨(R Z1037 u116 116),(R u37 Z1879 37),(R u57 Z2928 57),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4100,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u101 Z1891 101),(R u121 Z2938 121)⟩,⟨(R Z298 u69 69),(R u120 Z1224 120),(R u121 (R u106 Z2100 106) 121),(R u120 Z3305 120)⟩,⟨Z570,Z1500,Z2399,Z3816⟩,⟨Z829,(R u79 Z1599 79),(R Z2645 u116 116),Z4001⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4141,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u21 Z1083 21),(R u101 Z1936 101),(R u57 Z3111 57)⟩,⟨(R u1 Z421 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2220 u108 108),Z3488⟩,⟨(R u79 Z660 79),Z1520,(R u79 Z2426 79),Z3904⟩,⟨Z923,Z1657,Z2770,Z4032⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1140 21),(R u101 Z1987 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u106 (R u74 Z500 74) 106),Z1373,Z2329,Z3608⟩,⟨(R u79 Z763 79),Z1543,(R Z2482 u108 108),Z3927⟩,⟨Z959,(R u106 Z1755 106),(R Z2829 u56 56),Z4052⟩⟩,⟨⟨(R u100 Z177 100),Z1193,(R u100 Z2048 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z541,Z1432,(R u106 Z2368 106),Z3690⟩,⟨Z795,(R Z1579 u15 15),(R (R Z2589 u116 116) u122 122),Z3951⟩,⟨Z992,Z1817,(R u120 (R Z2906 u116 116) 120),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4125,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1896 101),(R u121 Z2942 121)⟩,⟨(R u79 Z343 79),(R u120 Z1228 120),(R u106 (R u74 Z2152 74) 106),Z3317⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1506,Z2411,Z3824⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 (R u52 Z2662 52) 60),Z4015⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4147,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1105 85),Z1958,Z3129⟩,⟨(R u74 (R u65 Z440 65) 74),Z1325,(R u37 Z2278 37),Z3503⟩,⟨(R (R Z692 u10 10) u142 142),Z1527,Z2435,Z3910⟩,⟨Z928,(R u37 (R u1 Z1672 1) 37),(R u120 Z2791 120),Z4036⟩⟩,⟨⟨Z139,(R u21 Z1144 21),(R u101 Z1998 101),Z3199⟩,⟨(R u106 (R u74 Z504 74) 106),Z1389,Z2343,Z3612⟩,⟨(R u79 Z773 79),Z1547,(R Z2486 u108 108),Z3933⟩,⟨Z969,Z1785,(R u120 Z2839 120),Z4058⟩⟩,⟨⟨(R u100 Z183 100),(R Z1206 u56 56),Z2052,Z3259⟩,⟨(R u79 Z545 79),(R Z1444 u124 124),(R u106 Z2372 106),Z3706⟩,⟨(R u79 Z805 79),Z1584,Z2594,Z3955⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R u100 Z1867 100) u116 116),(R u120 (R Z2910 u116 116) 120),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4131,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1068 85),Z1905,(R u121 Z3036 121)⟩,⟨Z366,(R u57 Z1245 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3322⟩,⟨(R Z616 u108 108),Z1512,(R u79 Z2415 79),Z3868⟩,⟨Z898,Z1635,(R u37 (R u21 Z2716 21) 37),Z4020⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4153,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1109 85),(R u37 Z1969 37),(R u121 Z3143 121)⟩,⟨(R u106 (R u74 Z489 74) 106),Z1341,(R u101 Z2304 101),Z3521⟩,⟨(R u74 Z703 74),Z1533,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3917⟩,⟨(R Z933 u81 81),(R u101 (R u65 Z1698 65) 101),(R u120 Z2795 120),Z4042⟩⟩,⟨⟨Z152,(R u85 Z1166 85),Z2026,(R Z3206 u122 122)⟩,⟨Z515,Z1393,(R Z2354 u42 42),Z3651⟩,⟨Z777,Z1557,Z2511,Z3939⟩,⟨Z979,(R u100 Z1798 100),Z2849,Z4064⟩⟩,⟨⟨(R u100 Z187 100),Z1216,(R u120 (R u100 Z2056 100) 120),Z3263⟩,⟨(R u79 Z550 79),(R u21 Z1452 21),Z2379,Z3749⟩,⟨(R u79 Z809 79),Z1588,Z2613,Z3981⟩,⟨Z1021,(R u37 Z1874 37),(R u57 Z2925 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4135,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),(R u37 Z1913 37),(R u121 Z3040 121)⟩,⟨Z401,(R u121 Z1268 121),Z2214,Z3351⟩,⟨(R u79 Z645 79),Z1516,Z2420,Z3900⟩,⟨Z906,Z1653,(R u101 (R u85 Z2742 85) 101),Z4026⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4161,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,(R u37 Z1974 37),Z3168⟩,⟨(R u74 Z496 74),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3545⟩,⟨(R u79 Z753 79),Z1539,Z2463,Z3923⟩,⟨Z944,(R u100 Z1750 100),Z2804,Z4048⟩⟩,⟨⟨Z173,Z1180,(R u100 Z2044 100),Z3211⟩,⟨Z522,Z1425,(R u106 Z2362 106),Z3666⟩,⟨Z791,Z1566,(R u52 Z2553 52),Z3945⟩,⟨(R Z985 u81 81),Z1808,(R u120 Z2889 120),Z4070⟩⟩,⟨⟨Z287,Z1220,(R u57 Z2080 57),(R u120 Z3298 120)⟩,⟨(R u79 Z556 79),(R u85 Z1482 85),Z2387,Z3774⟩,⟨(R u79 Z813 79),(R u79 Z1595 79),(R Z2641 u116 116),Z3989⟩,⟨(R Z1038 u116 116),(R u37 Z1882 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4101,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1048 21),(R u101 Z1892 101),(R u121 Z2939 121)⟩,⟨(R u79 Z331 79),Z1225,(R u121 Z2102 121),Z3306⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1501,(R Z2404 u15 15),Z3820⟩,⟨(R u21 (R u1 Z836 1) 21),Z1601,Z2646,Z4003⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4142,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u21 Z1085 21),(R u101 Z1937 101),(R u57 Z3112 57)⟩,⟨(R (R Z429 u10 10) u137 137),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R Z2221 u108 108),Z3491⟩,⟨(R Z669 u69 69),Z1521,(R u79 Z2427 79),Z3905⟩,⟨Z924,Z1658,Z2771,Z4033⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1141 21),(R u101 Z1995 101),Z3187⟩,⟨(R u106 (R u74 Z501 74) 106),Z1384,Z2332,Z3609⟩,⟨(R u79 Z764 79),Z1544,(R Z2483 u108 108),Z3930⟩,⟨Z962,(R u106 Z1758 106),(R Z2830 u56 56),Z4055⟩⟩,⟨⟨(R u100 Z180 100),Z1196,(R u120 (R u100 Z2049 100) 120),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z542,Z1434,Z2369,Z3694⟩,⟨Z796,Z1580,(R (R Z2591 u116 116) u122 122),Z3952⟩,⟨(R u52 Z993 52),(R u100 Z1845 100),(R u120 (R Z2907 u116 116) 120),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4126,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),(R u101 Z1898 101),(R u121 Z2943 121)⟩,⟨(R u79 Z344 79),Z1235,(R u106 (R u74 Z2161 74) 106),Z3318⟩,⟨(R u74 Z602 74),Z1507,(R u79 Z2412 79),Z3825⟩,⟨Z883,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R u52 (R Z2670 u36 36) 52) u56 56),Z4017⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4148,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1106 85),(R u37 Z1959 37),(R u121 Z3132 121)⟩,⟨(R u74 (R u65 Z441 65) 74),(R u74 Z1328 74),(R u37 Z2281 37),Z3505⟩,⟨(R (R Z693 u10 10) u142 142),Z1529,Z2437,Z3911⟩,⟨Z929,(R u37 (R u1 Z1677 1) 37),(R u120 Z2792 120),Z4037⟩⟩,⟨⟨Z141,(R Z1154 u151 151),(R u101 Z1999 101),Z3200⟩,⟨(R u106 (R u74 Z505 74) 106),Z1390,Z2345,Z3613⟩,⟨(R u79 Z774 79),Z1550,(R Z2487 u108 108),Z3934⟩,⟨Z970,(R Z1788 u36 36),(R u120 Z2840 120),Z4059⟩⟩,⟨⟨Z184,Z1213,(R u120 Z2053 120),Z3260⟩,⟨Z546,(R Z1446 u124 124),(R u106 Z2373 106),Z3742⟩,⟨(R u79 Z806 79),(R u79 Z1585 79),(R u52 Z2600 52),Z3956⟩,⟨Z1016,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 (R Z2911 u116 116) 120),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4132,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1073 85),(R u37 Z1907 37),(R u121 Z3037 121)⟩,⟨Z381,(R u57 Z1248 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325⟩,⟨Z618,Z1513,Z2416,Z3870⟩,⟨Z901,Z1640,(R u37 (R u21 Z2719 21) 37),Z4021⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4158,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1110 85),(R u37 Z1970 37),(R u121 Z3144 121)⟩,⟨(R u74 Z491 74),Z1353,(R u101 Z2310 101),Z3522⟩,⟨(R u74 Z704 74),Z1536,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3918⟩,⟨(R Z934 u81 81),(R u101 (R u65 Z1703 65) 101),Z2796,Z4043⟩⟩,⟨⟨Z155,(R u85 Z1167 85),(R (R Z2034 u36 36) u56 56),(R Z3207 u122 122)⟩,⟨Z516,Z1421,(R u106 Z2356 106),Z3661⟩,⟨Z788,Z1558,(R u121 Z2516 121),Z3941⟩,⟨Z980,(R u100 Z1799 100),Z2850,Z4065⟩⟩,⟨⟨Z261,(R u120 Z1217 120),(R u120 Z2057 120),(R u120 Z3292 120)⟩,⟨(R u79 Z551 79),(R u21 Z1456 21),Z2382,Z3752⟩,⟨(R u79 Z810 79),(R u79 Z1589 79),(R (R Z2620 u59 59) u179 179),Z3983⟩,⟨Z1027,(R u37 Z1875 37),(R u57 Z2926 57),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4136,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),(R u101 Z1932 101),(R u121 Z3041 121)⟩,⟨Z403,(R u121 Z1274 121),(R Z2217 u108 108),Z3352⟩,⟨(R u79 Z647 79),Z1517,(R u79 Z2421 79),Z3901⟩,⟨Z920,Z1654,(R u101 (R u85 Z2745 85) 101),Z4027⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4167,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1130 21),(R Z1983 u167 167),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u74 Z497 74),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2320 101),Z3546⟩,⟨(R u79 Z755 79),Z1540,Z2470,Z3924⟩,⟨Z945,(R u106 (R u100 Z1752 100) 106),Z2806,Z4049⟩⟩,⟨⟨(R u100 Z174 100),Z1182,(R u120 Z2045 120),Z3227⟩,⟨Z528,Z1426,Z2365,Z3668⟩,⟨Z792,Z1571,(R u52 Z2554 52),Z3946⟩,⟨(R Z988 u81 81),Z1809,(R u120 Z2893 120),Z4071⟩⟩,⟨⟨Z288,(R u120 Z1221 120),(R Z2086 u42 42),(R u120 Z3299 120)⟩,⟨(R u79 Z557 79),(R u85 Z1487 85),Z2388,Z3795⟩,⟨Z817,(R u79 Z1596 79),(R Z2642 u116 116),Z3990⟩,⟨(R Z1039 u116 116),(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4102,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1052 21),(R u101 Z1894 101),(R u121 Z2940 121)⟩,⟨(R u79 Z334 79),(R u120 Z1226 120),(R u121 Z2106 121),(R u120 Z3310 120)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1503,(R Z2406 u15 15),Z3821⟩,⟨(R u21 (R u1 Z842 1) 21),Z1606,(R u60 (R u52 Z2649 52) 60),Z4006⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4143,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),(R u101 Z1939 101),(R u57 Z3117 57)⟩,⟨(R u74 (R u65 Z434 65) 74),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2222,Z3500⟩,⟨Z671,Z1524,(R u79 Z2428 79),Z3908⟩,⟨Z925,Z1659,(R Z2776 u56 56),Z4034⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1142 21),(R u101 Z1996 101),Z3193⟩,⟨(R u74 Z502 74),Z1387,Z2333,Z3610⟩,⟨(R u79 Z771 79),Z1545,(R Z2484 u108 108),Z3931⟩,⟨Z967,Z1765,(R u120 Z2837 120),Z4056⟩⟩,⟨⟨Z181,Z1199,(R u100 Z2050 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z543 79),Z1437,Z2370,Z3697⟩,⟨Z797,(R u79 Z1582 79),(R Z2592 u122 122),Z3953⟩,⟨Z1001,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u120 (R Z2908 u116 116) 120),Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4127,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1062 85),(R u101 Z1901 101),(R u121 Z2944 121)⟩,⟨(R u79 Z346 79),(R u57 Z1239 57),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3319⟩,⟨(R u74 Z603 74),Z1510,Z2413,Z3854⟩,⟨Z894,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2700,Z4018⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4149,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1107 85),(R u37 Z1960 37),(R u121 Z3137 121)⟩,⟨(R u74 Z486 74),(R u74 Z1331 74),(R u37 Z2284 37),Z3517⟩,⟨(R (R Z694 u10 10) u142 142),Z1530,Z2439,Z3913⟩,⟨(R Z930 u81 81),(R u37 (R u1 Z1678 1) 37),(R u120 Z2793 120),Z4040⟩⟩,⟨⟨Z146,(R u85 Z1156 85),Z2011,Z3204⟩,⟨(R u74 Z506 74),Z1391,Z2349,Z3645⟩,⟨(R u79 Z775 79),Z1553,Z2488,Z3935⟩,⟨Z971,(R u100 Z1796 100),(R u120 Z2841 120),Z4060⟩⟩,⟨⟨(R u100 Z185 100),Z1214,(R u120 (R u100 Z2054 100) 120),Z3261⟩,⟨Z547,Z1447,(R u106 Z2374 106),Z3746⟩,⟨(R u79 Z807 79),Z1586,(R u52 Z2604 52),Z3959⟩,⟨Z1017,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u57 Z2923 57),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4133,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1908 37),(R u121 Z3038 121)⟩,⟨Z387,(R u57 Z1251 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨(R (R Z639 u5 5) u15 15),Z1514,(R u79 Z2417 79),Z3895⟩,⟨Z903,Z1643,(R u37 (R u21 Z2720 21) 37),Z4024⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4159,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1111 85),(R u37 Z1971 37),(R u121 Z3150 121)⟩,⟨(R u106 (R u74 Z492 74) 106),Z1358,(R u101 Z2311 101),Z3524⟩,⟨Z721,Z1537,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3920⟩,⟨Z936,(R u101 (R u65 Z1704 65) 101),Z2797,Z4044⟩⟩,⟨⟨Z158,(R u85 Z1168 85),(R u100 Z2042 100),(R Z3209 u122 122)⟩,⟨Z520,Z1422,Z2358,Z3663⟩,⟨Z789,Z1560,(R Z2537 u81 81),Z3943⟩,⟨Z982,(R u100 Z1800 100),Z2858,Z4066⟩⟩,⟨⟨(R Z270 u5 5),(R u120 Z1218 120),Z2064,Z3293⟩,⟨Z554,(R u85 Z1475 85),Z2383,Z3755⟩,⟨(R u79 Z811 79),(R u79 Z1591 79),Z2633,Z3985⟩,⟨Z1036,(R u37 Z1878 37),(R u57 Z2927 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4139,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u21 Z1080 21),(R u101 Z1933 101),Z3105⟩,⟨Z404,(R u121 Z1277 121),(R Z2218 u108 108),Z3375⟩,⟨(R u79 Z648 79),Z1518,(R u79 Z2424 79),Z3902⟩,⟨Z921,Z1655,(R u101 (R u85 Z2746 85) 101),Z4028⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1131 21),(R u101 Z1985 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u106 (R u74 Z498 74) 106),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2322 101),Z3598⟩,⟨(R u79 Z757 79),Z1541,Z2476,Z3925⟩,⟨Z954,(R u106 (R u100 Z1753 100) 106),Z2823,Z4050⟩⟩,⟨⟨Z175,Z1187,Z2046,Z3231⟩,⟨Z532,Z1428,(R u106 Z2366 106),Z3670⟩,⟨Z793,(R Z1574 u15 15),(R (R Z2566 u58 58) u178 178),Z3947⟩,⟨Z989,Z1810,(R u120 Z2899 120),Z4072⟩⟩,⟨⟨Z289,Z1222,(R u121 (R u106 Z2093 106) 121),Z3300⟩,⟨Z558,(R u85 Z1488 85),Z2390,Z3810⟩,⟨Z821,Z1597,(R Z2643 u116 116),Z3997⟩,⟨(R Z1040 u116 116),(R u101 Z1889 101),(R u121 Z2936 121),Z4094⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
