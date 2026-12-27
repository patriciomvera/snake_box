import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2714885 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094124085) (lf 1117020816129425576) (lf 57349)) (node (lf 46732801122309) (lf 127008023109831) (lf 8523833435) (lf 46732801122309)) (node (lf 99517145063557) (lf 5839167571) (lf 3227943) (lf 99517145063557)) (node (lf 16040452239) (lf 69825364451415) (lf 1966192) (lf 16040452239))) (node (node (lf 13221666949) (lf 1564735) (lf 62129856897103) (lf 13221666949)) (node (lf 12282159239) (lf 5436448837) (lf 140754603065566) (lf 12282159239)) (node (lf 100616656707719) (lf 51682885648406) (lf 3350935) (lf 100616656707719)) (node (lf 97318390276241) (lf 17114587355) (lf 126458065109076) (lf 97318390276241))) (node (node (lf 2751602697) (lf 4228358193) (lf 1080995317645164718) (lf 2751602697)) (node (lf 8117414157133615939732) (lf 7449747535) (lf 3252619) (lf 8117414157133615939732)) (node (lf 101716168335525) (lf 6376087635) (lf 3277151) (lf 101716168335525)) (node (lf 29140413874196) (lf 9445746397716005126304) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 7674566190327676371080) (lf 55531042021381) (lf 1007667) (lf 7674566190327676371080)) (node (lf 15100813469) (lf 62128917192783) (lf 3326231) (lf 15100813469)) (node (lf 11611185293) (lf 6510321693) (lf 3252619) (lf 11611185293)) (node (lf 101717107974313) (lf 60480052543558) (lf 101717107974313) (lf 101717107974313)))) (node (node (node (lf 1106053) (lf 4094124061) (lf 62129722662989) (lf 1106053)) (node (lf 117108525670547) (lf 5436399685) (lf 7315628093) (lf 117108525670547)) (node (lf 25841275035655) (lf 5839151123) (lf 3162411) (lf 25841275035655)) (node (lf 7583703087) (lf 12913288357932668993614) (lf 117658213859356) (lf 7583703087))) (node (node (lf 2617434119) (lf 8523341879) (lf 69826438291535) (lf 2617434119)) (node (lf 1270046982634954770) (lf 7315497029) (lf 140203706269886) (lf 1270046982634954770)) (node (lf 819750800968704134) (lf 122060287959238) (lf 3342661) (lf 819750800968704134)) (node (lf 3691421747) (lf 1843297) (lf 125358687682646) (lf 3691421747))) (node (node (lf 92368171745412) (lf 4161241136) (lf 62129722499121) (lf 92368171745412)) (node (lf 14966546583) (lf 7449862223) (lf 3326211) (lf 14966546583)) (node (lf 483375) (lf 1810525) (lf 3228003) (lf 483375)) (node (lf 34638307680295) (lf 1876069) (lf 34638307680295) (lf 34638307680295))) (node (node (lf 1543675923) (lf 116561924366468) (lf 67076786634802) (lf 1543675923)) (node (lf 29140078370853) (lf 7584096337) (lf 3178785) (lf 29140078370853)) (node (lf 8707709976289488437388) (lf 6241755165) (lf 116557896908816) (lf 8707709976289488437388)) (node (lf 136351858475176) (lf 131407143297191) (lf 136351858475176) (lf 136351858475176)))) (node (node (node (lf 4630585349) (lf 4094009373) (lf 7315693645) (lf 4630585349)) (node (lf 1237015) (lf 4698177544) (lf 7248511036) (lf 1237015)) (node (lf 56627600613383) (lf 50583239802948) (lf 3309867) (lf 56627600613383)) (node (lf 7583703085) (lf 15101321435) (lf 123157516910646) (lf 7583703085))) (node (node (lf 11208351879) (lf 11732696719070832541742) (lf 13503584176538181550126) (lf 11208351879)) (node (lf 14698127515) (lf 14027432077) (lf 141303956250849) (lf 14698127515)) (node (lf 26940786663461) (lf 122060220711062) (lf 3244363) (lf 26940786663461)) (node (lf 3691405331) (lf 53332622934096) (lf 125359358771296) (lf 3691405331))) (node (node (lf 112710479093893) (lf 1613893) (lf 62129655382064) (lf 112710479093893)) (node (lf 999903581619568782) (lf 16040730831) (lf 3227925) (lf 999903581619568782)) (node (lf 3288703013) (lf 6241869909) (lf 3195245) (lf 3288703013)) (node (lf 34088551858198) (lf 59380406698052) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 1812127763) (lf 5302181895) (lf 1876181) (lf 1812127763)) (node (lf 55528088969221) (lf 132506252353743) (lf 3326241) (lf 55528088969221)) (node (lf 4228243495) (lf 123709890863261) (lf 1376296) (lf 4228243495)) (node (lf 4228341811) (lf 130857387475110) (lf 4228341811) (lf 4228341811)))) (node (node (node (lf 9463472261) (lf 4094074909) (lf 131957301805228) (lf 9463472261)) (node (lf 1252047976952643590) (lf 181425459019852) (lf 69827176546366) (lf 1252047976952643590)) (node (lf 10847144907794660253702) (lf 990910679573102740) (lf 3227955) (lf 10847144907794660253702)) (node (lf 7583703057) (lf 140202833862863) (lf 136351656640566) (lf 7583703057))) (node (node (lf 13356032135) (lf 12819292335) (lf 140203907735759) (lf 13356032135)) (node (lf 51129505521685) (lf 15906480269) (lf 3187075) (lf 51129505521685)) (node (lf 26391030841380) (lf 136354476007638) (lf 3211601) (lf 26391030841380)) (node (lf 29140480991253) (lf 141302345490649) (lf 139653278580836) (lf 29140480991253))) (node (node (lf 927837190414786694) (lf 5704818693) (lf 9445818464106941382832) (lf 927837190414786694)) (node (lf 6509830173) (lf 16040714383) (lf 3211543) (lf 6509830173)) (node (lf 7315234853) (lf 6510321749) (lf 3211631) (lf 7315234853)) (node (lf 104465954168998) (lf 1062977070777794724) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 46731190509587) (lf 56630687948871) (lf 1153058409375531192) (lf 46731190509587)) (node (lf 10773132750418941878276) (lf 123709085556881) (lf 3260709) (lf 10773132750418941878276)) (node (lf 11745419407) (lf 69825498701915) (lf 1753174) (lf 11745419407)) (node (lf 12685107355) (lf 132506789404841) (lf 12685107355) (lf 12685107355))))) (node (node (node (node (lf 155653) (lf 4094124061) (lf 1117024664621465768) (lf 155653)) (node (lf 10182836931262867980292) (lf 127008023044231) (lf 8523833403) (lf 10182836931262867980292)) (node (lf 99517413499013) (lf 6107603027) (lf 3260711) (lf 99517413499013)) (node (lf 8781505959783715618958) (lf 69825364418639) (lf 2031736) (lf 8781505959783715618958))) (node (node (lf 7231862348606289805445) (lf 4228341815) (lf 62129856897071) (lf 7231862348606289805445)) (node (lf 14429642887) (lf 6241787981) (lf 140754603065534) (lf 14429642887)) (node (lf 127005875314855) (lf 47834259308566) (lf 3178821) (lf 127005875314855)) (node (lf 132503030833321) (lf 14967038159) (lf 136353669906516) (lf 132503030833321))) (node (node (lf 9740061023700435124228) (lf 4228358177) (lf 1144046262788145326) (lf 9740061023700435124228)) (node (lf 8117414157133615939724) (lf 6375989319) (lf 3260675) (lf 8117414157133615939724)) (node (lf 8560081976655523119240) (lf 8255168603) (lf 3293535) (lf 8560081976655523119240)) (node (lf 32988905898004) (lf 9445746396616225063072) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 7674638256168252850316) (lf 11953940565911115702276) (lf 811091) (lf 7674638256168252850316)) (node (lf 15100813457) (lf 6510223437) (lf 3195163) (lf 15100813457)) (node (lf 12684992653) (lf 6241820749) (lf 3187075) (lf 12684992653)) (node (lf 136901614297269) (lf 60480052543526) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 9798992004) (lf 4094074925) (lf 62129722662957) (lf 9798992004)) (node (lf 99516339626117) (lf 4765294601) (lf 8188166236) (lf 99516339626117)) (node (lf 56628003282983) (lf 1744981) (lf 3195179) (lf 56628003282983)) (node (lf 3288703017) (lf 12913288357382577635406) (lf 136349911810076) (lf 3288703017))) (node (node (lf 4764917767) (lf 8523341871) (lf 69826438291503) (lf 4764917767)) (node (lf 1270064574820999186) (lf 7315628109) (lf 141304358969585) (lf 1270064574820999186)) (node (lf 1035923583082487942) (lf 999917878962077846) (lf 3211591) (lf 1035923583082487942)) (node (lf 3959857203) (lf 53332690051105) (lf 126458199326806) (lf 3959857203))) (node (node (lf 95118293082253) (lf 4161241120) (lf 62129789829200) (lf 95118293082253)) (node (lf 12819062927) (lf 7449731087) (lf 3350935) (lf 12819062927)) (node (lf 163831125229612) (lf 53332555817045) (lf 3309923) (lf 163831125229612)) (node (lf 30239992635415) (lf 59930162520101) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 1812111379) (lf 1630279) (lf 2040037) (lf 1812111379)) (node (lf 55528357437477) (lf 6510223377) (lf 3211553) (lf 55528357437477)) (node (lf 3288719399) (lf 105180088500219139439820828) (lf 117657408552976) (lf 3288719399)) (node (lf 136351858458792) (lf 130857454854342) (lf 136351858458792) (lf 136351858458792)))) (node (node (node (lf 2483200005) (lf 499757) (lf 7315693613) (lf 2483200005)) (node (lf 47832446984211) (lf 5369282568) (lf 2089087) (lf 47832446984211)) (node (lf 56628540203047) (lf 50583239802900) (lf 3326251) (lf 56628540203047)) (node (lf 3288670225) (lf 123710025162959) (lf 125356540198966) (lf 3288670225))) (node (node (lf 13355835527) (lf 12819325111) (lf 140203907735783) (lf 13355835527)) (node (lf 1286173) (lf 14832738501) (lf 141304291852528) (lf 1286173)) (node (lf 22542605918217) (lf 123709622509781) (lf 3293515) (lf 22542605918217)) (node (lf 3959840787) (lf 53332622934048) (lf 126458870415456) (lf 3959840787))) (node (node (lf 9731956871) (lf 5704884293) (lf 9445818464107210014928) (lf 9731956871)) (node (lf 999903581619536014) (lf 14966972615) (lf 3277077) (lf 999903581619536014)) (node (lf 4094042157) (lf 51133398294557) (lf 3244397) (lf 4094042157)) (node (lf 30239925518358) (lf 59380406698020) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 3422740499) (lf 6912925767) (lf 1876149) (lf 3422740499)) (node (lf 29140078338053) (lf 123709085573265) (lf 3178789) (lf 29140078338053)) (node (lf 7449468967) (lf 121510330736797) (lf 1474612) (lf 7449468967)) (node (lf 8254906427) (lf 132506789404901) (lf 8254906427) (lf 8254906427)))) (node (node (node (lf 13221568645) (lf 103916399665309) (lf 130307430383788) (lf 13221568645)) (node (lf 12282159251) (lf 1695949) (lf 69827176415294) (lf 12282159251)) (node (lf 10847144912193109417990) (lf 1761367) (lf 3277107) (lf 10847144912193109417990)) (node (lf 91882494582086001678942224) (lf 15101321423) (lf 117661971955796) (lf 91882494582086001678942224))) (node (node (lf 1122313) (lf 140200551833775) (lf 140203907735727) (lf 1122313)) (node (lf 51131384569877) (lf 8707854109071898083468) (lf 3195139) (lf 51131384569877)) (node (lf 22542538801160) (lf 136354476007636) (lf 3293521) (lf 22542538801160)) (node (lf 33538661720085) (lf 9445746397716005191888) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 26940249612297) (lf 6778560517) (lf 9445818463007429755056) (lf 26940249612297)) (node (lf 6509830161) (lf 1712209) (lf 3227927) (lf 6509830161)) (node (lf 7315365933) (lf 53332555767837) (lf 3285391) (lf 7315365933)) (node (lf 104465954168982) (lf 1892455) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 46732801122323) (lf 56630151012359) (lf 1040507) (lf 46732801122323)) (node (lf 10773348923201055662084) (lf 132505178579089) (lf 3309861) (lf 10773348923201055662084)) (node (lf 16040452263) (lf 53332690001999) (lf 1835104) (lf 16040452263)) (node (lf 12819325083) (lf 136904835915945) (lf 12819325083) (lf 12819325083))))) (node (node (node (node (lf 155655) (lf 499771) (lf 1941613) (lf 155655)) (node (lf 10182981046450943836164) (lf 117661570228358) (lf 8255283293) (lf 10182981046450943836164)) (node (lf 1368103) (lf 5704933395) (lf 3309863) (lf 1368103)) (node (lf 1450033) (lf 12913153249393756520526) (lf 2080894) (lf 1450033))) (node (node (lf 1543577607) (lf 8523341883) (lf 69826572574799) (lf 1543577607)) (node (lf 14429905047) (lf 7315529805) (lf 140754602934462) (lf 14429905047)) (node (lf 127005875364007) (lf 51682885550102) (lf 3227973) (lf 127005875364007)) (node (lf 132503030833297) (lf 17114587351) (lf 139652204838996) (lf 132503030833297))) (node (node (lf 92918464454791) (lf 4228259873) (lf 1974385) (lf 92918464454791)) (node (lf 8117414157133615890572) (lf 7449731143) (lf 3293443) (lf 8117414157133615890572)) (node (lf 385069) (lf 4501428942933745877018) (lf 3318163) (lf 385069)) (node (lf 846777897163456660) (lf 6913040483) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 7674638256168252850312) (lf 125908377247941) (lf 811059) (lf 7674638256168252850312)) (node (lf 123705863938193) (lf 7583965261) (lf 3293467) (lf 123705863938193)) (node (lf 15906349229) (lf 51132995575837) (lf 3219847) (lf 15906349229)) (node (lf 136901614297257) (lf 56631426072614) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 1409359877) (lf 4094074909) (lf 7584194637) (lf 1409359877)) (node (lf 117108525670533) (lf 5436383241) (lf 8188166204) (lf 117108525670533)) (node (lf 30239321546759) (lf 51132995624981) (lf 3244331) (lf 30239321546759)) (node (lf 26941055115281) (lf 123710025195735) (lf 116560447045686) (lf 26941055115281))) (node (node (lf 4765048839) (lf 69823216705591) (lf 13503521126143398363182) (lf 4765048839)) (node (lf 10537361555) (lf 14027432133) (lf 141304358969569) (lf 10537361555)) (node (lf 1035927981531652230) (lf 122060287959190) (lf 3162443) (lf 1035927981531652230)) (node (lf 3557187603) (lf 53332689952801) (lf 131955757547606) (lf 3557187603))) (node (node (lf 112710479126669) (lf 4161142816) (lf 62129789829168) (lf 112710479126669)) (node (lf 999887088542466190) (lf 4058707078566841466894) (lf 3211529) (lf 999887088542466190)) (node (lf 12483674284) (lf 6510321755) (lf 3342691) (lf 12483674284)) (node (lf 34638307581975) (lf 55531981545509) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 3422724115) (lf 5839118407) (lf 2040021) (lf 3422724115)) (node (lf 29139809902597) (lf 7583965201) (lf 3244321) (lf 29139809902597)) (node (lf 4228259887) (lf 123709890977949) (lf 136349106503696) (lf 4228259887)) (node (lf 4228358203) (lf 130857454854310) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 4630683653) (lf 499741) (lf 13429734148748914294828) (lf 4630683653)) (node (lf 47832446984199) (lf 5369266184) (lf 69827243532351) (lf 47832446984199)) (node (lf 56628540137479) (lf 46734747664404) (lf 3244337) (lf 56628540137479)) (node (lf 7583703081) (lf 140202833862871) (lf 126456051843126) (lf 7583703081))) (node (node (lf 11208417415) (lf 140200551866551) (lf 132507192058063) (lf 11208417415)) (node (lf 33537051025429) (lf 13758931085) (lf 141303889133792) (lf 33537051025429)) (node (lf 26940786663433) (lf 136904298930391) (lf 3342667) (lf 26940786663433)) (node (lf 11289668611578937106450) (lf 53332622835744) (lf 136354475212896) (lf 11289668611578937106450))) (node (node (lf 11745239183) (lf 6778626117) (lf 9445818464107210014896) (lf 11745239183)) (node (lf 1318945) (lf 16040714439) (lf 3293461) (lf 1318945)) (node (lf 7315267629) (lf 6241869853) (lf 3309933) (lf 7315267629)) (node (lf 34088551759894) (lf 55531914428452) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 84672462880915) (lf 5839052807) (lf 1745077) (lf 84672462880915)) (node (lf 55528894341157) (lf 132505178595473) (lf 3195173) (lf 55528894341157)) (node (lf 7449600047) (lf 1826911) (lf 1490998) (lf 7449600047)) (node (lf 4501284810151336230938) (lf 128108608659625) (lf 4501284810151336230938) (lf 4501284810151336230938)))) (node (node (node (lf 10000375941) (lf 103915996946589) (lf 1957999) (lf 10000375941)) (node (lf 14429642899) (lf 1794255) (lf 69826371108926) (lf 14429642899)) (node (lf 100617059377319) (lf 52232641372183) (lf 3277119) (lf 100617059377319)) (node (lf 132503030849705) (lf 17114603743) (lf 123159530176596) (lf 132503030849705))) (node (node (lf 1140924423) (lf 17114325175) (lf 140203773452495) (lf 1140924423)) (node (lf 6936696433977169445004) (lf 5436465223) (lf 3219847) (lf 6936696433977169445004)) (node (lf 26391030841352) (lf 6376104027) (lf 3178845) (lf 26391030841352)) (node (lf 32988906012708) (lf 8302034753247350751392) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 97316511015049) (lf 55531042086981) (lf 1007715) (lf 97316511015049)) (node (lf 1297089471455658000) (lf 6510223439) (lf 3277079) (lf 1297089471455658000)) (node (lf 15906250925) (lf 6510321741) (lf 3309935) (lf 15906250925)) (node (lf 101167352037526) (lf 56631493189671) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 46731190509573) (lf 56630687883271) (lf 1007707) (lf 46731190509573)) (node (lf 10773348927599370608644) (lf 132506252353681) (lf 3326245) (lf 10773348927599370608644)) (node (lf 12819226767) (lf 69825498701911) (lf 1867876) (lf 12819226767)) (node (lf 104466222637210) (lf 132506789388457) (lf 104466222637210) (lf 104466222637210))))) (node (node (node (node (lf 141838207991812) (lf 4094124085) (lf 7584194661) (lf 141838207991812)) (node (lf 99516339626131) (lf 126457663250566) (lf 8255152189) (lf 99516339626131)) (node (lf 30239724216359) (lf 6107619411) (lf 3326247) (lf 30239724216359)) (node (lf 3288719401) (lf 12913288357932669026382) (lf 116558702215196) (lf 3288719401))) (node (node (lf 4764803079) (lf 4228309039) (lf 69826572574767) (lf 4764803079)) (node (lf 118209782145159) (lf 6241755205) (lf 1153061708313116862) (lf 118209782145159)) (node (lf 127005875298439) (lf 119311441649815) (lf 3293509) (lf 127005875298439)) (node (lf 132503030800529) (lf 17114587343) (lf 123159664394326) (lf 132503030800529))) (node (node (lf 92918464454789) (lf 4094042145) (lf 62129856946225) (lf 92918464454789)) (node (lf 14966595735) (lf 5302181903) (lf 3318163) (lf 14966595735)) (node (lf 483373) (lf 122060556427418) (lf 3162467) (lf 483373)) (node (lf 1499191) (lf 194620404039779) (lf 1499191) (lf 1499191))) (node (node (lf 7674638256168252833928) (lf 117111747289221) (lf 679987) (lf 7674638256168252833928)) (node (lf 1351717) (lf 62128917192781) (lf 3326235) (lf 1351717)) (node (lf 15906218125) (lf 6241820701) (lf 1179664) (lf 15906218125)) (node (lf 101717040857256) (lf 60480052314150) (lf 101717040857256) (lf 101717040857256)))) (node (node (node (lf 2483101701) (lf 499765) (lf 7584194605) (lf 2483101701)) (node (lf 117110136348821) (lf 5369282628) (lf 8188035132) (lf 117110136348821)) (node (lf 56628540153895) (lf 51132995510293) (lf 3260715) (lf 56628540153895)) (node (lf 62125695672361) (lf 140202833862875) (lf 117659958689846) (lf 62125695672361))) (node (node (lf 9597689991) (lf 69823216672815) (lf 13503584177088541343790) (lf 9597689991)) (node (lf 12550643867) (lf 15906513101) (lf 141304358904033) (lf 12550643867)) (node (lf 1384489) (lf 118761685827734) (lf 3195211) (lf 1384489)) (node (lf 3959873587) (lf 53332555735073) (lf 139652339056726) (lf 3959873587))) (node (node (lf 95118293049477) (lf 4026925088) (lf 62129789599792) (lf 95118293049477)) (node (lf 999903581619568790) (lf 14027448519) (lf 3178773) (lf 999903581619568790)) (node (lf 1417261) (lf 53332555816989) (lf 3178861) (lf 1417261)) (node (lf 34088551858214) (lf 59930162274341) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 5570207763) (lf 6912860231) (lf 2039989) (lf 5570207763)) (node (lf 55528894308389) (lf 101553901350691461298487312) (lf 3293473) (lf 55528894308389)) (node (lf 7449485359) (lf 121510733455517) (lf 1277980) (lf 7449485359)) (node (lf 4094124083) (lf 127558852591782) (lf 4094124083) (lf 4094124083)))) (node (node (node (lf 4630814725) (lf 4094074925) (lf 132507057823917) (lf 4630814725)) (node (lf 1252030384766599174) (lf 647245) (lf 69827176546398) (lf 1252030384766599174)) (node (lf 10846928735012546469894) (lf 50583239688212) (lf 3326257) (lf 10846928735012546469894)) (node (lf 62125695639569) (lf 15101321431) (lf 131953610063926) (lf 62125695639569))) (node (node (lf 13355901063) (lf 17114325179) (lf 132507192058031) (lf 13355901063)) (node (lf 33537319477269) (lf 15906611405) (lf 3162371) (lf 33537319477269)) (node (lf 26940786647049) (lf 136354006221012) (lf 3178833) (lf 26940786647049)) (node (lf 1482805) (lf 53332488618016) (lf 136354743648356) (lf 1482805))) (node (node (lf 13892722831) (lf 6778691653) (lf 9445818464107209818288) (lf 13892722831)) (node (lf 2214830097) (lf 13893165199) (lf 3326229) (lf 2214830097)) (node (lf 4094009381) (lf 53332555767885) (lf 3342701) (lf 4094009381)) (node (lf 101717107859607) (lf 59380406452260) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 1220629) (lf 6912794631) (lf 2039929) (lf 1220629)) (node (lf 55528894275589) (lf 132506252353741) (lf 3227941) (lf 55528894275589)) (node (lf 12819226791) (lf 53332690034775) (lf 1736788) (lf 12819226791)) (node (lf 12819341499) (lf 136905372803303) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 13221601413) (lf 103916332548268) (lf 69826572574823) (lf 13221601413)) (node (lf 118209782145171) (lf 14631420108) (lf 141304358887615) (lf 118209782145171)) (node (lf 127005338443943) (lf 51682885648454) (lf 3309887) (lf 127005338443943)) (node (lf 132503030849681) (lf 14967070935) (lf 125358553464916) (lf 132503030849681))) (node (node (lf 2751537159) (lf 17114325167) (lf 140203773452463) (lf 2751537159)) (node (lf 8117288054694580748428) (lf 6376005711) (lf 3227907) (lf 8117288054694580748428)) (node (lf 26391030824968) (lf 8255152219) (lf 3211615) (lf 26391030824968)) (node (lf 32988906012692) (lf 9445746397716005191840) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 6493974569610265067656) (lf 46734412128261) (lf 1007699) (lf 6493974569610265067656)) (node (lf 10805813393) (lf 7583965263) (lf 3293463) (lf 10805813393)) (node (lf 12684992677) (lf 53332555702301) (lf 3342703) (lf 12684992677)) (node (lf 104465886920854) (lf 61029808136231) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 46732801187861) (lf 12027736550504854511622) (lf 1007675) (lf 46732801187861)) (node (lf 125905692598437) (lf 1080987069898670284) (lf 3211559) (lf 125905692598437)) (node (lf 16040583343) (lf 69825498701903) (lf 1884262) (lf 16040583343)) (node (lf 1548349) (lf 136905372803241) (lf 1548349) (lf 1548349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc7a2ddc273063d 0x7122dec27906f6 0x16fe0458103043a 0x40604581010389) (w 0xc822e0c47b0935 0x58405e45c38602 0x117c188415f82be 0xd741d941618916)) (q (w 0x8bc08381ce8b8b 0x13cc28680fb0296 0x12dc25f84b90982 0x107c24c45c7800e) (w 0x172e23081d08b93 0xe6e1cd8391053d 0xc4a2e6c1a903a1 0x156c28145cf8602))) (q (q (w 0x17461e283e08a07 0x14ba0c1c43b0305 0x8fc0a645d38aca 0x175e1d2832c8bab) (w 0x76a2ecc46307a9 0xe5c19645db847a 0xc7c22f84968bbb 0x1786114849a8bbf)) (q (w 0x25a271c56509c5 0x6a40e045e389b2 0xcae1d2832a8bcb 0x14ca263c4c709bd) (w 0x52c14c85110a8a 0xb1c16585de89bf 0x52c2658512858f 0x144e23283d48597)))) (q (q (q (w 0x138226dc56109b5 0x8d40a644e18996 0x177e203857c846b 0x126a2f3c3010629) (w 0x119c18a45e98902 0x1446288814a8bd7 0x6a42f6c20f0379 0x17c623d848e8bdf)) (q (w 0x17c22f9c229039d 0x3bc0de45f5841e 0xa642e985588bef 0x12fa2fdc42d0bf3) (w 0x1c28685fd8ac2 0x1c2fe85308bff 0x12f42f145fd8532 0x6f225ec0070976))) (q (q (w 0x158429845e38352 0x180e22e83d28c03 0xc42302c37d063d 0x11940e7460784ae) (w 0x182e0d481ce8c13 0x1322306c0ef07a9 0x17d42c244c98996 0xf42255c4ab0997)) (q (w 0xa3a307c31108c6 0x11ac2be861184ae 0x15ca309c57704d6 0x1604255861588de) (w 0x15dc1ac861305d2 0x3bc09c44ab88da 0x185e180831e8c27 0x1ae189806b0151))))) (q (q (q (q (w 0x182a054c47b0915 0x118c18a46198452 0x187617483b48c37 0x17d230fc20f091d) (w 0x1614237857306b2 0x1282310c46d0aee 0xc04311c579074a 0x9ac18f86228c4b)) (q (w 0xdd423685770c4a 0xfa425586210942 0x188610781be8957 0x188e2c984070b2d) (w 0x114a312c2e9076d 0x106c0aec45902ba 0x83c127462788a6 0x18ae207848c8c53))) (q (q (w 0x654314462d841e 0x18c6202848c8c5f 0x1a319c257062d 0x33a25fc4c1097e) (w 0x95c14844c1815e 0x18de165855e8c6b 0x122a31cc2570b25 0x17fc0a5463b8552)) (q (w 0x18f623081be8bff 0xf42286c50d0295 0x14c414c463f88ba 0x87410d814c8a63) (w 0x190622f848e8437 0x2c41a346438622 0x12c0b446458742 0x7f605781fc8c8f)))) (q (q (q (w 0x17cc324c4610935 0x19361ab83108c97 0x12de25c84b7000d 0xa7a25cc3590765) (w 0x89431b464f8162 0x125c24d8175085a 0x1946107848c8c6f 0x123a318c20f0c61)) (q (w 0x19560df865388c2 0x195e04480ad00e9 0x186232cc2370951 0x1fc0df4619820a) (w 0xd64247465b8432 0x197e203848a8cbb 0x14fa330c193049d 0xe2c2e9c2990ba6))) (q (q (w 0x7e60fc821e8717 0x178210fc17900b1 0x19961be866388f6 0x1282333c1a90bed) (w 0x12ac2bd83e9073a 0xb5c32746698b0a 0xe6e1cd80d3019e 0xc62327c3010645)) (q (w 0x12b42bd466b84a2 0x12ae25586690b0a 0x864334c367091d 0x70423283d28cdb) (w 0x19c61b385ce8cdf 0xabe22c82af08a9 0xc4a339c46307c1 0x12c062467586ce)))))) (q (q (q (q (q (w 0x19e61ce84a48cef 0x19a233dc3c507c5 0xe40ee466988f6 0x39c0e2467d806e) (w 0x19fe16a8442838b 0x1a06214842b09bd 0x125a341c46307c9 0xdc41e1468588f6)) (q (w 0x1a1e203848c8787 0xf5a344c41d0941 0xd2418c468b880e 0x12c41fb84788d1b) (w 0x1a4617682948d1f 0x1a4e12b83670621 0xc92341c6830645 0xccc196469584e6))) (q (q (w 0x71603b81c48d2f 0x100a34cc2730645 0x1324003440387e2 0x1a6e09381dc8993) (w 0x8d234ec05501a5 0xd9c24842358476 0x1a7e20e84a88477 0x19a350c2ed08a1)) (q (w 0xf141f246a385fa 0x1fc33a46a584e6 0x1a9e23d84988ceb 0x1492354c2210949) (w 0x1292300c2990c02 0x1aae21986590baa 0x1ab60a682370949 0xe6a10fc031043d)))) (q (q (q (w 0xe0c163439b81c2 0x13162628006858f 0x1a25dc4bb000d 0x14240a540078986) (w 0x1426285814a8987 0x6d20a5c50f0295 0x146c0da450b8a32 0x143e2968298836b)) (q (w 0xa6228cc52f0531 0x14d414c451b8a66 0x14b62a483c68533 0xf1a297c54d078d) (w 0x151c1e345338a96 0x130e2b184c2878f 0xf1a287c5630a1d 0x159427a43c78ac6))) (q (q (w 0x14d62b2855089eb 0x142225dc5650975 0x159428c45098aca 0x13462b084d08a33) (w 0x140227bc56109ed 0x158429245018ac2 0x142e2b0850a8a4b 0x13e2296c5610a59)) (q (w 0x156c00344f98ab6 0x52e2ad814a800f 0x139226ac54509a9 0x151427744e58a8a) (w 0x149e2a2852689df 0x150a29dc5450a75 0x151426245438a8a 0x146e2a2851a898b))))) (q (q (q (q (w 0x139a27ec52109f9 0x148428344e78a42 0x135e29084d68a0f 0x145a278c52109e1) (w 0x3bc33745178a42 0x151607783d68a43 0x144e07785130379 0x151e0d681ab0bfd)) (q (w 0x15260e181bf01da 0x6fa2a5c12307dd 0x11842fb454d8352 0x120c2f045518d0e) (w 0x15860ca824e8ab7 0x158e1e9845d0915 0x159618283030bf9 0x6fa337c2e90529))) (q (q (w 0x4442ff46af8bd6 0x2940ed46b18216 0x1ad608783e28d67 0xa6235bc3790bd1) (w 0x19ea170c2e105ce 0x27403a42e7821e 0x74203ac087015a 0xd2c18846b98362)) (q (w 0x1af61bc83b28d77 0xe9425246bf8696 0x1af61a786bc8d83 0x73a361c10f07c9) (w 0x4340e946c588c2 0x1b26025805e8d8f 0xf42365c2c90895 0x11ec34346cd880e)))) (q (q (q (w 0x1b460d784688d9f 0x824369c47f091d 0x5b40b784988413 0x5b40b7849c8dab) (w 0x1b6612b860e8daf 0x5b40b586c50da9 0x1b6e00a83d68d8b 0x129229bc50f0a6d)) (q (w 0x142c28646dd847a 0x11941f241f183e2 0x5b40b581d48dbf 0x1b8e0a984908dc3) (w 0x183e208825d0c1d 0xf92372c2050da5 0x5ac33d46e78056 0xb241f0467b82de))) (q (q (w 0xa437346e98586 0x1b0611e86c08dcf 0xf4222cc43308b1 0x3c436d46eb878a) (w 0x894241849a8db7 0x1bbe15583d08ddb 0xf5a378c3c50dcd 0xb0424b46f38826)) (q (w 0x123237ac37f076a 0x92a37bc41302a6 0xf2c23446f9844a 0x18fc24646fb890a) (w 0x1bfe24483d68dfb 0x1bde20986030ded 0x1b8a380c0130275 0x10cc25a46e382aa))))))) (q (q (q (q (q (q (w 0x77a381c4a50952 0xdfc24d4705814a 0x1c2624184988e0f 0x1c2e15082a502c1) (w 0x1c3628d85550829 0x116a387c55f0859 0x81437c445b880a 0x61c0c585108df3)) (q (w 0x1c4e115824c8e23 0x123a38ac2310495 0x1474118471788fa 0x1c6e11a84a48e33) (w 0xd1238ec6ed09bd 0xc0c18840b5816a 0x1bce07586f28e3f 0x4f22ecc5d90621))) (q (q (w 0x10cc25047218212 0xd8410a848e8e47 0xdfc1bc851a8e4b 0x1aee18186ba8e4f) (w 0x1132394c0a50bb5 0xd841d944318862 0xbae17583b48e57 0x1cb6048826b0661)) (q (w 0x93a397c47d0915 0x5ec09447318426 0x189a0bdc3ef07d6 0x8fc25147338872) (w 0xb0c1da47358876 0x1ba239bc2dd051e 0x4b40a14739878a 0x89c08981ce825b)))) (q (q (q (w 0x1cf608a81d28e77 0x1cfe16082bd07c1 0x18a3a0c559085d 0x76200cc0650032) (w 0x2740054063823a 0x1d160ac80f88e87 0x1174254841d07c5 0x12ac1f64747891e)) (q (w 0x112a255c49307d6 0x5f402c4749883e 0xa741c880cf019a 0x5f620f868480b3) (w 0x1a823a5c4070899 0x101c37e474d8332 0x1d4620384908e9f 0x1d4e210826f07c1))) (q (q (w 0x1d5616e84d70531 0xb323abc1050d49 0x109413682c7858e 0x3e427b8530859b) (w 0x1d6e12b83d48eb3 0x31e06380c9017d 0x93a064c35d0c49 0xc4a312c2130dc6)) (q (w 0x15423aec33d0682 0x8543344551841e 0x1d7e0d484688cd3 0x34a21dc43b094d) (w 0xf023b0c4a70302 0x11ec234476385fa 0xe661cc84a68ecb 0x8542f847678872))))) (q (q (q (q (w 0x1dae1ce84a68ed3 0x92a2eec3350bb9 0x64c126476d841e 0x1dc610786868edf) (w 0xcb23b9c2290931 0x1722196c329006e 0xcd419747758452 0xa0e14183ef006a)) (q (w 0x742197c0e1077d 0x1dd23bbc1a90452 0x59c20c477588f6 0x1de611482488833) (w 0x113a315c2130c55 0x113a3bdc19905da 0x83c248477d832a 0xbec02680668eff))) (q (q (w 0xbee097840080cf 0xca2200c0d90495 0xd641884781850e 0x1e1611e81de8f07) (w 0x7723c3c20f0491 0x140408d47898246 0xbbc29d85048f17 0xa6c17887328a77)) (q (w 0x8dc0fe4733895e 0x67c0fec14d0436 0x1a42ff478d834a 0x73c39d81d30446) (w 0xaac19e82988f1f 0x8b411784de8f23 0xf940b981168f27 0xa9c147479587c2)))) (q (q (q (w 0x1e5e20682e50916 0x1e6603d80810991 0x6fa3cdc3590c85 0x85c24745478a8e) (w 0xa2614483b08f3b 0x6a40d680170979 0x1e7e18781bf0386 0x13dc04a86c701f5)) (q (w 0x1e86288850d098a 0x11023d1c1590921 0x6f2220c18105b2 0xc8a3d2c2170f46) (w 0x1e9e04a81d3005a 0xf4a3d4c3010d31 0xd242f847ab880e 0x7a609781e88f5b))) (q (q (w 0xa3a3d7c4330945 0xba422747b18552 0x11ec1be84968f67 0x1ede1ac85ce8f6b) (w 0x12923dcc4150919 0xe9438147bb895e 0xfb416a82848f7b 0x12ae21984aa8f7f)) (q (w 0x12aa335c0770cd5 0xae420c44ab87ee 0x183e1b1860e8833 0xb3237bc1510ded) (w 0xd8c38542cd8706 0xb3616f82cc8e17 0x1f061a583570531 0x702306c3c50c19)))))) (q (q (q (q (q (w 0xc0430347c381ee 0x1d8e25787628f8b 0xefa3e3c10f03a5 0x18241f143bf866e) (w 0x1f260b7816d0c13 0xf143e5c27307c1 0x146429f83868f9b 0x24c0d881d28f9f)) (q (w 0xd8c31d83108fa3 0x12dc26780828c77 0x185c15f82928fa7 0x54407e461784da) (w 0x63c0c682ee8fab 0x1f5e27980fc831b 0x1a1a21fc43f0951 0x1f4a301c4070c06))) (q (q (w 0xcc23ecc093012a 0xdc41e047db872a 0x5cc22747dd85ee 0x84c24747df82d6) (w 0x73c01480988fc3 0x172c24c47e383a2 0xe041c184de8b97 0x1f9e16e84de8fcb)) (q (w 0x1fa626285050231 0xa623f5c27707c9 0x131427d47ed8f32 0x140408b47ef81f6) (w 0xdf41d941178a1a 0x93c11187108fe3 0x36439547f38496 0x59c0b280c48e57)))) (q (q (q (w 0x143c29e836a82cb 0x6fc00987ee86d7 0xafc225453d837a 0xf5a3f7c425092e) (w 0x1fd612b83150376 0x6f238cc14b0e31 0x1a43e947f781ea 0xdec1bb85308ff3)) (q (w 0x1ff60b7842c8ff7 0x1ffe1b3807f0ca9 0x1e4400c2530bf9 0xc04338831100fa) (w 0xfb2401c27504da 0x43c305480587e6 0x172623d85c8900f 0x4f2404c40f09bd))) (q (q (w 0xcf426f480b821e 0x203e139828e901b 0x11a2408c10503b1 0x24c19048138a5a) (w 0x205e25e8322902b 0x206611081850499 0x1f2a40dc3350509 0x1cfc14747cb88ba)) (q (w 0x7840ec481d84de 0x208618e81d4903f 0x208e0ab815b07a5 0x1ac60d581ad0d61) (w 0x17ca412c32d0f01 0x137a2f9c10f0dbe 0x209e10286df8426 0x1a0a414c2570c19))))) (q (q (q (q (w 0x1432341c27d012a 0xd44245482b89ee 0x8f433c482d88fa 0x20be05283308cf3) (w 0x192a418c07b0979 0x43c11485f31042 0x208607381bc8be7 0x1f12419c42309bd)) (q (w 0x11ec246483586b2 0x179e12b85e6906f 0x20e6174837d0761 0x1eaa019c033050d) (w 0xc52143c3c501de 0x1d141e847ab84ae 0x6ac0de483b87aa 0x20fe2148496907b))) (q (q (w 0x884254484186fe 0x95c1a8871e9087 0xc1c1c0831e8e3f 0x130c2a7484584e6) (w 0xbbe29b82ee908f 0xf5229bc09b0cad 0x1c2232bc0f104c2 0x43425f4849844a)) (q (w 0xcf4245484b8a1a 0x81c246484d88fa 0x54c26f484f88fe 0x214600684be82a7) (w 0x1b32429c0370509 0x92242ac3c504ae 0x55422548578322 0x2ac0fa4859889e)))) (q (q (q (w 0x217628484fe90b7 0x103424582a30895 0x217642e811890bf 0x1442430c0a50d2d) (w 0x18ea431c22b044a 0xb1414c463b8602 0x219e12b851290cb 0x1f42434c45d07c5)) (q (w 0x104149486b821e 0x1f9e1a687e690db 0x21be1ae82e3076d 0x12fa438c22309bd) (w 0x88c2864873812a 0x1a0e08a868290eb 0x21de0b8817507c5 0x6f23f5c1110fd5))) (q (q (w 0x6a4124860b0262 0x1f8c00384dc90f3 0x21f612c831690f7 0x12fa3b7c0db0edd) (w 0xafc227487f8102 0xac3fc48818592 0xc042e1831f1107 0x34078813e910b)) (q (w 0x93405b8248910f 0x222e16183229113 0x193a446c27d0645 0x44413e813d004a) (w 0x974377831084fb 0x1bbe19f84688c9f 0x129a447c39d0ec5 0x1c22448c23d095e)))))))) (q (q (q (q (q (q (q (w 0x224e43183830ffa 0x117424c48958a1a 0x157c14c87fd0c9e 0x11943278518912f) (w 0x120c21681f50ab2 0x139c16580ab0e12 0xd4438b40ab912e 0x2ae05587ce89cf)) (q (w 0x46a327c4130919 0x1c2609d813f02d6 0x4ea44bc2210d4d 0x11fc3dc4899805a) (w 0x143c26f854f0f73 0x11fc246489b86a2 0x4f40a2811a913b 0x227e38487d501fa))) (q (q (w 0xc423dcc2050f71 0x13ec44f48a18552 0x228e25d84c509fe 0xe04452c2530531) (w 0x229e18083230586 0x22a609d87d50279 0x836077820d0385 0x22ae34282c509bd)) (q (w 0xe0c23d863b0531 0x3d40e148ad8702 0xcfc43248af8416 0x1314431849b093a) (w 0x17040ba88aa90cb 0x84c32748ab8d0a 0x13cc280889e8c9f 0x22a2458c50f0a62)))) (q (q (q (w 0x227a459c4690396 0xf1c29784f30a0e 0x11a419f88b0916b 0x22c64518073116a) (w 0x14bc27d833f1165 0x24c26484c50532 0x9b414582731162 0xcfe01582a70602)) (q (w 0xcfa458c4c7012d 0xc0418f85c304b2 0x137c102889a867f 0x81444e48b386a2) (w 0x14d43dc8508916f 0x9e438484ff0a6b 0x5ac0c581951166 0x4400b813f0276))) (q (q (w 0x9b42fe47b9854e 0xcfc18a48b984b2 0xcfe2f383010626 0x137a2f3c4c910c9) (w 0x1432432c2790216 0xd942fe478b8f16 0x1c021a9c07d06a6 0x4c09f4365801a)) (q (w 0x22c438845fd801a 0x9b417782948e03 0x22ee03e84bc9163 0x159c2c080e5111d) (w 0x223e2bd85850ade 0x6541b183511161 0x221400685fd0326 0xd9c180831f061e))))) (q (q (q (q (w 0xb1422548b1867e 0x6dc45848bd857a 0x22fe01584bc9163 0x1c4444448c1863e) (w 0x131446086ed0452 0xc4400a87f900d2 0xc0418f802b1162 0x1bb60db833f0b86)) (q (w 0x22a445c81cd0bd1 0x131427d825704a6 0x170c180831f0056 0x3a410581c29163) (w 0x4fc12086489187 0x4400b81c10386 0x20c60408830918b 0x230c15388c50bcd))) (q (q (w 0x120414c45e7862a 0x231624e849b058a 0x17a2463c155027d 0x3a42e388b9045a) (w 0x6a404985e501de 0xa9c2e1831f0056 0x17a61808313062a 0x228e00a82571145)) (q (w 0xc0418f828b1161 0x179407685e89163 0x170c18088c08bd3 0xa2c13987089183) (w 0x6a407485c69193 0x1bb42b945c781de 0xd4410388aa8ddb 0x3a446081ad037e)))) (q (q (q (w 0xc54153831f01da 0x179a455c3010626 0x22ac2f3c1c1035a 0xc4c2e1831f0056) (w 0xac41848ab8602 0xc0418f88ab1197 0x8bc28648ab8b86 0x171c0de85c1042e)) (q (w 0x17a404084bf0ab6 0x1bb445581a90126 0xc042e1831f0056 0x171e03488ba8ab7) (w 0x146428185bd0e11 0xd5c04b84d909ba 0x5400983110d76 0xac2e38885001a))) (q (q (w 0x170c0348301063e 0xd6c45883108b7b 0xc0418f802b0ff2 0xd6e2de85c300d2) (w 0x146c0c7855d0ff9 0x231416284830596 0x43c1ab849d0936 0xc4435d86d7039a)) (q (w 0x5400985fd0276 0xcfc2de835b001a 0x156c180831f0b86 0x120c0f6849a86b7) (w 0x218c0b9849c8907 0x137c14586d7027a 0x120c1ab834b0a36 0x23040d681bf04da)))))) (q (q (q (q (q (w 0xc5418f80ed01d2 0xc4c2f383010626 0x170c180831f0056 0xc0418f802b1062) (w 0xd5c41c45bd8b86 0x231408382c5085a 0x8a4403860b093a 0x16f42f487990abe)) (q (w 0xc0418f802b06b6 0xfaa1adc55b0b86 0x16f61f9855b8866 0x171e01580ed0979) (w 0x22fc0088701027d 0xac2e381c10356 0x170c180831f062a 0x9cc28d85328b8f))) (q (q (w 0x121c23485e784da 0x6b431045e9854e 0x14c22e3c33f0b8e 0x20f2310c36306a2) (w 0xa2c45146d7840e 0x232c2e346ed84e6 0x1c062e18301063e 0x64c0ca82a30a75)) (q (w 0x4c2fe82950e12 0xc441a98885001a 0xc0413682730dda 0x201e03484bc8a77) (w 0xac2e380690a75 0x1c042e18301063e 0xa64283811a8a77 0x1bba08dc26d04e6)))) (q (q (q (w 0x3bc15388b90a66 0x6a42f28313062a 0x14322e3c2730602 0x1e3a377c139020e) (w 0x3b42f24701821e 0x13142e348318102 0x1c4437745c79062 0x6a40de820b0402)) (q (w 0x124445082988ddf 0x1bbc0dd84e70c42 0x131425f84c90602 0x24c04a85c71062) (w 0x229418845c784da 0x7cc113850c9073 0x14cc0c984690492 0x3a43f9870101ba))) (q (q (w 0x13b40d486ef041e 0x1bbe154849083e7 0xc04273847d0169 0xd9c05ac80306ce) (w 0xc7c2e3833f110a 0x1c0629d85c30602 0x14e423f818d0595 0x14b414c851908d2)) (q (w 0xa54151862106a2 0x5418885fd04da 0x4ec0e5810f020e 0xcfc3808013001a) (w 0x14ec2e1831f0b8e 0x64c447418d8602 0x63436d84070692 0x542fe807d0622))))) (q (q (q (q (w 0xc7c2e3833f0e02 0xd6c180853b0b86 0xd641448310831b 0x634144c301063e) (w 0xc7c00a8882831b 0xcfe18085c30622 0x22e21adc0250525 0x12a229cc25304ea)) (q (w 0x1b7216cc0d305b2 0x9c44c453b895e 0xa4012813a8b8f 0x13222e3c5c70646) (w 0x7041308791035a 0x3bc18983150a42 0x200e16188168e03 0x7043808261035a))) (q (q (w 0x1c060778301062a 0x105240bc0930645 0x153c41ec2991102 0x152425b84c9030e) (w 0x6b40e180ed1186 0x1c443904549837e 0x1c8628d84df007e 0x4f42a781870985)) (q (w 0x1df40128029082a 0xb0c15f82c90646 0x12342a487218e42 0x230c0df84610356) (w 0x1a041f34549841e 0x14b429f810b070e 0x220e298851909be 0x14bc1f381330525)))) (q (q (q (w 0x1d741b18548910b 0xc8a2a4c3010626 0x12ec27f84bd1192 0x20418081b90b8e) (w 0x200c310488f80f6 0x20418085c7097e 0x223c188880380f6 0x223e2a483010372)) (q (w 0x1e9424882a91079 0x83c372871109ce 0xd0c234483d8aae 0x201621988049133) (w 0x2043cc84c51079 0x1524187888f00f6 0x124415487209143 0x1c8618086e509ce))) (q (q (w 0x22842e380e90376 0x6342a48301061e 0xb0c04b83229143 0x1c14c84dd1147) (w 0x1ec04083010f32 0x9d401f8290800f 0x61c0ca889a914b 0x218c1c3489b86c6)) (q (w 0x146429f889b0492 0xd8c19e83590a36 0x147406e87149137 0x1c56288814b09de) (w 0x22ae20a852d0aa5 0x1c5423f889d08d2 0x4f41f38193030e 0xc8c3be80250052))))))) (q (q (q (q (q (q (w 0xb0c15f82c90706 0xd8c1ac83011136 0x11a4455848c913b 0x6ec44e80069157) (w 0xcf41b1880301d2 0x152444788a10622 0x15261808675031a 0x171c38088030c0d)) (q (w 0x634180854901de 0xb2426488848a93 0xc8c4418093057e 0x81c24385e908d2) (w 0x6fc1ac836301d2 0xc4c18a85e50eba 0xc040d487a71062 0x1c0608783e68bd3))) (q (q (w 0x131433a835903e5 0x1e9c2f4807b097e 0x7ce41883010352 0x13140f9883d0621) (w 0x6342f4807b0f32 0xc040d487a71062 0x5b430541f38a92 0x131428881070c26)) (q (w 0x6f403d8207042e 0x1e9c0f980ef0bca 0xc042a481a91062 0x1a64145889e83e7) (w 0x132403985498646 0xefe1df857a8bd3 0xc8a281c5030e11 0x184e16182bf06b6)))) (q (q (q (w 0xfc45480290645 0x146c27d82751007 0x1522418c0010c26 0x152603484fb0a0a) (w 0xc0425e86ed0645 0x146c2a486ed802a 0xc0400a82531062 0xd4e03c83528a93)) (q (w 0x1ae241ec49508d1 0x6c441e86b98126 0x20f412c84c8907b 0x4ea442c3010a66) (w 0x1f4426480170022 0x17f444487d2911f 0x3414a489d832a 0xc8c01388a8913f))) (q (q (w 0x13d425d8095021a 0x22a615f828e9143 0x229c0ea810d0991 0x2252453c2290d72) (w 0x131444481870316 0x2543ec889d097e 0x544508559114e 0x17cc11486b90602)) (q (w 0x2ec05c824a8ab3 0x1f441b280828177 0xa6415083b6912b 0x543e984c901b2) (w 0x134c27c80fc913b 0x22c60ac80fc914f 0xf1c23481ef0369 0x139c45884f309f2))))) (q (q (q (q (w 0x542a48343109a 0x7cc30985c7000a 0x22d20dac301031a 0x1b419184690516) (w 0x7cc18086ed00d2 0x6342a48343002a 0x222a0f7c1b503e6 0x6340da81ef100e)) (q (w 0x200a0dac301002a 0x134c28784f90586 0x140008083099e 0x179c3b287ce83df) (w 0x1f4c191806d0586 0x131c45143c7900e 0x1c2427f85050a32 0xf1c001800d0026))) (q (q (w 0x63c3fe43c783de 0x7242fe87e50932 0x20f423487d3035e 0x14b408681070aba) (w 0x188426b88950a36 0x22b423d836706c6 0x63419e81f30602 0x184e402857e8a0b)) (q (w 0x20a368c47f0da1 0xa6426b869900d2 0x13e43ea4765802a 0x1f4c26985c704fa) (w 0x9f60f983010106 0x20c4447810f1109 0x7cc18088ad0a36 0xd8c0c683830702)))) (q (q (q (w 0xdec0f9854889a7 0xc043c1818d06ee 0x2274312872089f3 0x7cc03c80d9042a) (w 0xd640c6837706f6 0x9f2390c3010f06 0x43444e47d590d6 0x1242086c6b903aa)) (q (w 0xa2c109813f1162 0x146c26f84f70e22 0x1b941bb837b0ff6 0xedc12184908517) (w 0x89c14582a10552 0x1c843ec8323021a 0xd643c1801509f2 0x634180837b06ee))) (q (q (w 0x20c4376410d83e6 0xc4427384910552 0xc0403c8367042a 0x20a145c1f3031a) (w 0xa8600285c7114e 0x6d413e80690d31 0xc0418880150516 0xc8c16187ce836b)) (q (w 0x7cc18087f904fb 0xd8c0c6833d021a 0x25c29a84d889f3 0x22cc161832309b3) (w 0x17f40c3818b032a 0xd8c0f784f90006 0x63418081b5067a 0x4e20dac28b03e6)))))) (q (q (q (q (q (w 0x1c444588889039a 0x12dc262832309e6 0x11841c387a70586 0x139c24784910a7e) (w 0xd9c10482151142 0x634180807900fa 0x8260da810d03e6 0x15042968899070d)) (q (w 0x1f44083814b0a1a 0xb0c15087d300da 0x1f3a150c7d90646 0x84c27384910552) (w 0x1f54372810d0542 0x543ec83230586 0x6d410481f30622 0x9f2150c18d0602))) (q (q (w 0x4340f983010fb2 0x63419e8209036a 0x14321c3c2a106c6 0x13e610284871026) (w 0x11fc06e84ef0e21 0x73427c88ab0496 0xb0c19181cb8396 0x64c0ca810f1166)) (q (w 0x17f41b281870316 0x8241508363070e 0x6d4086818d0602 0x7bc3fc8698836b) (w 0xa2c23d863b078e 0xc040f98381021a 0x22ca086c18d036a 0x17f40c3818b032a)))) (q (q (q (w 0xc042a48311021a 0x6341c1838103e6 0x4360da847b0c76 0x15642f985050621) (w 0xc040da8383021a 0x932086c1f3031a 0x1040b881b581ba 0x13f427880fd0272)) (q (w 0x22d427c852f030e 0x7be24384690426 0xa4c02081350369 0x52c277851d0462) (w 0x7bc1f3810b0a22 0xb2419184bd00e6 0x20c43e782c3057e 0x1c520a5c213040a))) (q (q (w 0x3720dac1870326 0x13ec27781ef8082 0x3f609c813d01fa 0x93c07e81710f15) (w 0x22ac23f81b50492 0x4d406e824e81fb 0x155c27882930082 0xf9c22e848d082a)) (q (w 0x37207ec0fd07c2 0x8c428f84ef10da 0x5140c58249049e 0x12f403980fd028e) (w 0xafc16483230efa 0x52c41887cf0586 0x1edc0c6875d03e6 0x43418983630ce2))))) (q (q (q (q (w 0x65426c40738602 0x4fc19181870316 0xc00b80110f72 0xc4c1b183151062) (w 0x6340f9810d0eba 0x84c44140fd8602 0x7bc09f4145840a 0x12340c58159049e)) (q (w 0x11a42f381451136 0x13f428384f10bd2 0x1cc1c1847b115a 0xc540f9883101fa) (w 0x19c43db818d0eba 0xc04086831306c6 0x3f6113851080e7 0x1c443f9824d0426))) (q (q (w 0x14cc02086d101ba 0x2284262861709d6 0x1c040f988310ce2 0xb0c19180930592) (w 0x1d7418a84d30f9e 0x43418983630f6e 0x5160398301031a 0x61c0c581930395)) (q (w 0x5c008813f0276 0xc8c380877d028a 0x1f3c16182bf0592 0x1edc3ae831509a6) (w 0xc0418983630ce2 0x1ce0c6810d00e6 0x43609e80250645 0x516432867b0271)))) (q (q (q (w 0x1a9a0a5c7c500e5 0x1b5409c817302e2 0xf1438441b588f6 0x400680130cae) (w 0x51428841cb8106 0x121420984690366 0x1ca0a2c3c507a6 0x1a413e41b3906a)) (q (w 0xb0c084810c8413 0x135428784c30e22 0x42604187d3099e 0x16142c084af077d) (w 0x8c612b8072821b 0xf140a286fb07a1 0x9240b8811a828b 0xcf4104411b8272))) (q (q (w 0x134428081ca8413 0x3428184dc8397 0x25e2e387d3012e 0x1bec06e81f10495) (w 0x81409e86fd0326 0x42401480250292 0x25c00980eb0fa6 0xb0c16483230ba2)) (q (w 0x8240e584ed0c42 0x7cc1808231062a 0xcf40d980730c1e 0x46a04bc18d0296) (w 0x101c24487e51126 0x15741eb81b50826 0x46e19e83830a36 0x5cc09e81ef0499))))))))) (q (q (q (q (q (q (q (q (w 0x126410284df0e22 0x3ac37d88630dfa 0x1b419181450236 0x14118831500d2) (w 0x146c23d81b30602 0xcf4039860f0706 0x25c45684f10296 0x814285411b831a)) (q (w 0xf341e78469091a 0xc5413084bf0b8e 0x11ec298811b0396 0x52c19e80970706) (w 0x183c0f9818d0602 0x1cc180869300e6 0x46e3c987ce812f 0xc8c16182570de6))) (q (q (w 0x183c18080930d72 0xcf41ac8073012e 0x46c0554145831a 0x25c307818d0602) (w 0x216c28440ab80e6 0x92c06e84eb09c6 0x2ac1618323039a 0x221c1b281870326)) (q (w 0x171c23283c50fa6 0xcf41ac81f307aa 0xc540a28367031a 0x121404b83010462) (w 0x122403984070826 0x6bc08440ab8296 0x104c05580130df6 0x63419e860f03e6)))) (q (q (q (w 0xc540a5814506ce 0x1cc04b83010462 0x8141098108812f 0xc5404b86fd0db6) (w 0xcf41b381450462 0x7cc0c683010296 0x1ab2039c0730c1e 0x15c204bc4a5047e)) (q (w 0x9ac19140ab80e6 0x9743d387ec8213 0x15cc3c187b70352 0x6a43d3411b8602) (w 0x1f3c15f86ca828b 0x22a20a5c407109a 0xf4149418d8586 0x6ce3d2853c807b))) (q (q (w 0xff407f841707b1 0x72e39a86ac836b 0x1b820f8c23f0875 0x1ae412684bf012a) (w 0x189428841f3844e 0x8c6303857c8413 0x6ca13ec30108e6 0x83c0a2807b0352)) (q (w 0x1cc2ba811b0ae6 0xc042e7837706f6 0x7cc37282088237 0x118441083d88367) (w 0x7ce248848f080a 0x8c42b983fd041e 0xc4412880ab04fa 0xea423b84b50602))))) (q (q (q (q (w 0x8c637387948413 0x1f4411387650231 0x140404180050d72 0xddc1bd87fb09a2) (w 0x3ea145c0d9002a 0xa2c0d942a1879e 0xdec3fd851b0aea 0xc04188801506ee)) (q (w 0xa2e239857c8367 0x1b740d9436584ba 0xc441ba807306ca 0x6dc10485cf0602) (w 0xd9623081bc8367 0xdd436e81b30235 0x784055411b8412 0x82630f85728367))) (q (q (w 0x92208dc11b0b09 0xe1e0de853d02a2 0x14421dfc3dd0231 0x15fa1e3c2010416) (w 0x39c1f083d907ea 0x10140de82c30592 0x11743bf820f0f9e 0x8242b9857d08c2)) (q (w 0xc0418882510236 0x46e3e280ab04fa 0x46c154877f0ae5 0x46e13e83010622) (w 0x9f408d83430411 0x8261b2848e8237 0x15ca13ec23f0ec1 0x10fa03fc56f00fe)))) (q (q (q (w 0x10742534343847e 0xf761ac811a879b 0x384086814b0515 0xc6c185856f0af6) (w 0xd8c1a4837508ee 0xf7408d83670236 0x52e27b8620821b 0x15ca145c0e100fd)) (q (w 0xd642bd410d821a 0x68c0a643dd8236 0x1e6418a443b833a 0x121e27980fa887f) (w 0x1e7a268c30f0319 0xc8c268831506b6 0xc043e782c3057e 0xd8c1ee83a9067a))) (q (q (w 0x436086820f0236 0x53208dc3bf08d1 0x1e521dfc2390466 0x43414443dd878a) (w 0x134616a84a08513 0x170c04885db0ae9 0x22c00544d3821a 0x13762b784d9810e)) (q (w 0x15d2271c8b90629 0x134e26985730366 0xc7c18980b5067d 0xb6c14a40b58602) (w 0x1fe40068337077a 0xd9c2b780e1061e 0x138c1858349073a 0xc6c05a836306a2)))))) (q (q (q (q (q (w 0x170c04a809308ee 0x134c18f82890af6 0x14e205ac10d0602 0xc040df8315035a) (w 0x82c3fb428989ce 0x14e4310831085b7 0x20425f830104da 0x83c273828900f6)) (q (w 0x68c22a42898056 0xc7a19bc3f90866 0xc0405a85c30512 0x93205ac585021a) (w 0x462086c2270312 0x8bc08d428982e2 0x46e0e881d3092a 0x1e41a984c91071))) (q (q (w 0x141c456407980fa 0xf7c0b9802d0232 0xc0419185cb03aa 0xc54006829080fb) (w 0x964400422f84b2 0xc54172889e867f 0x12ec2af825f085a 0x46427f85070a32)) (q (w 0x120416283df02e6 0x1784049849d0c96 0xc7c01580730452 0x97e05a85c30602) (w 0x16fc10d83bf00c5 0x18e005856f0202 0x19c4031407980f2 0xe04055827500f2)))) (q (q (q (w 0x2d418083230706 0x6cc2ba80a10136 0x4c3a240638aea 0x15fc1e283d507a2) (w 0x1a642bf40798afa 0x18c2ba81b30f12 0x2a031c3010156 0xcfc18a409b8136)) (q (w 0x15fc37883dc8203 0x1cc45685070afa 0x1e24239831d016a 0x15d40d980630122) (w 0x1cc03e40638156 0x1de203ec0b50452 0x1a2c1ed84890ffa 0x11cc2be807907ae))) (q (q (w 0xc0400a80130622 0x132427e86a700e6 0x25411486b9115a 0x18ec28d855d00fa) (w 0x18c1c1838108f6 0xe041808101016a 0x2d411486b90706 0x18e031807d012a)) (q (w 0xa4203cc2a3051d 0x1f613a8323004a 0x15d42bf81b30f11 0xc7c04880ab04e6) (w 0x97c03185c30602 0x1a031c57300c6 0xc0403e831506c6 0xc4405a838100c6))))) (q (q (q (q (w 0x5640de40078602 0x12643fe824880fb 0x12340ac80fa8157 0x532080c20f0386) (w 0x4020d9c3bf0982 0x18c05a807308f6 0x13f412b8259061e 0xe0c1c082a70532)) (q (w 0x922003c007016a 0x17d405a41018daa 0xa82003c00700c6 0x12340e18159002e) (w 0x109c2264259841e 0x20425f862084eb 0xa8618a831100f6 0xc3c31084f704b1))) (q (q (w 0x1a1416282a108f6 0x966180831f0056 0x120c03d80810bfd 0x9642f883130f3a) (w 0xc7c342802b02ea 0xc0423d85c10b86 0x1c03180b500e6 0x6fc0ab80fa800f)) (q (w 0x1fd43fb402b8382 0x14243c884690a5e 0x141c0b88495045a 0x46c0e981d109fe) (w 0x6a4180831d04e6 0x1e414c411b8706 0x8bc04984c9067e 0x514039811b0646)))) (q (q (q (w 0xe0403180070602 0x1c12f80b50706 0xe041c1833e80e7 0x1ec0a28311016a) (w 0x1c18080730626 0x1e003825f00c6 0x18e1fd87bf07dd 0x160a039c67f07d9)) (q (w 0x19f41f740b588de 0x2d208dc3fb00c6 0x1c2c140b5800e 0x2d605a857282af) (w 0xfb2116c3590fe1 0xd24248422f886e 0xbcc17c829e84b3 0xa8631f865e84bf))) (q (q (w 0xc4a151c22b0b81 0x103440442e586b2 0xdb41b8829e85e7 0xc540dc83d485f3) (w 0x2d418083c508d2 0x10fc14c431d84ae 0x198a19fc35106c6 0x25419f83538706)) (q (w 0x40219fc2570602 0x18fc34341018456 0x83c1c0c40704ae 0xf463b880b4877b) (w 0xf56107863d0ca1 0x160213ac18904e9 0x11ec2c243d78962 0x55c25683d707a2))))))) (q (q (q (q (q (q (w 0x18e050806287a3 0x15f208dc1230235 0x10f414243d187a2 0x34c22084a887af) (w 0x254049838687bb 0x6a410782290eee 0x10b600b86ae87bf 0xf4221bc20f0a99)) (q (w 0x1e6a1e8c15708d6 0x1156107843f84ae 0x15ea19fc33f091d 0x20d42be43d187a2) (w 0xf460ab846b07a2 0x12061b1835109bd 0xf7a24ac8470829 0x1ddc23d820f067e))) (q (q (w 0xf7e11b84c0867f 0x18a11cc23903bd 0x46c2bf40638246 0x15f42c2847b063a) (w 0x55c23581e50636 0x4bc19f85748237 0x46e2c2811b016a 0x1dc0608163017d)) (q (w 0xdb405883150396 0x1ccc2be829f04ae 0x156a060c39d0fba 0x1a64191857f04d6) (w 0x2400d812c82c7 0x3fc20b8269066e 0xf7c356843b036a 0x2440b1401b84fa)))) (q (q (q (w 0xffc18580c10036 0x19e433a856f0fba 0xf440ab8301016a 0x15ba00dc11b073a) (w 0xc0433a80c181c2 0x15f200dc01b016a 0x46e1de80ff88d6 0x6c05a858102ae)) (q (w 0x2d61ce832e8037 0x55c07f88350af5 0xd9c2b7401b8036 0x55e06d82ea825b) (w 0x13320b1c82b01f5 0x88c07e41b589ea 0x72e0d4865a81fb 0xf8213ec0951119))) (q (q (w 0xd41f742eb88ca 0x1ce03983ee806b 0x1a0218ec2290495 0xcbe24d8497044a) (w 0x8e211bc2370ba9 0x6241e34125824a 0xcde21088328473 0x4f219fc0e90379)) (q (w 0x7843c443d1807e 0x44e08987c8882f 0xfaa10cc2190ffd 0x1a740d942cf859e) (w 0x2c4067443b877e 0x130606c856e893b 0x13260c881890595 0x134e0a382010a79))))) (q (q (q (q (w 0x22bc0e180f70a8d 0x13b60c3871289c7 0x8e612582390499 0x138a277c05701a5) (w 0x84428844e3878e 0x6ac0df42038406 0x13c6105854c8423 0x2540e9802d0649)) (q (w 0x996132829e805b 0x1e8227cc52304c5 0x14060d480ef01d2 0xf606e82ed0079) (w 0x140e25b84cf0109 0x141628180130379 0xc8228ec3091029 0xc8628188070612))) (q (q (w 0x1b1a029c05300c1 0x19ac0e14061812a 0xb2c38745138a26 0x60e02a81828a3f) (w 0x1512291c1a90f8d 0xe3c391452f84a2 0x14d608786a48a67 0xd7e171835f076d)) (q (w 0x140a0cfc19f0299 0x107425145398a3a 0x15060ba87188a7f 0x93c125819101f9) (w 0x152616e83b48a8b 0xd3e1bb834f0765 0x15322acc0130a05 0x43410145058a0a)))) (q (q (q (w 0x21ca086c51b0a8a 0x5cc3a045458126 0x156e3e686a50a32 0xa4c147801104c5) (w 0x170e11185088abb 0x133425d8309102d 0xa3c14980110086 0x14122e3c2730d06)) (q (w 0x1a7c1f045058352 0x28605081de87c3 0x143426285450e79 0x134a2a2c22301fa) (w 0x49c05044d38356 0x172e091881e8143 0x137a2eac0690a05 0x8040de45db844a))) (q (q (w 0x1fa427f80f70a12 0x74404a82db0232 0x3de0d4860b0d72 0x76a08cc3330651) (w 0x36c33045e1912e 0x177605285dc8bcf 0x140a083c1071095 0x12fc298862106aa)) (q (w 0x17ce15484148bd3 0x1cfc15f8463063d 0x17fe12b86ea8beb 0x100e135841d0805) (w 0xfaa30bc36f0c89 0x14f230fc43d0502 0x1cc231ec40f080e 0xe4402463f8316)))))) (q (q (q (q (q (w 0x85c19f40398b7a 0xc8629c8320867f 0xbca29cc34d0531 0x772322c47f08fa) (w 0x18c41ec464b8eae 0x70c0df80e708c2 0x1ba42dd465f841e 0xc1c19e831e8cc3)) (q (w 0x1e615380788cc7 0xa9e20384490ab9 0xe12335c2ab06d5 0x174e38f83858ba6) (w 0x9441e782590631 0xf3e214838484b3 0x6a403d808110f5 0xb0e16184de8ce3))) (q (q (w 0x21fa28ac5150335 0x10340b0467580f6 0xd34397467984a6 0x19fe1ca86968cfb) (w 0x1242349c0a50f09 0x118c3664697861e 0x10ea34ec2570f56 0xd8c33c443b814a)) (q (w 0x1a3603b868c8cf3 0x18b410b80f506c9 0x2d625680b48d8f 0x12b6183884d063d) (w 0x1b2e17483770761 0xc8a366c4af0e45 0x20407d432388be 0x8040d581bd037e)))) (q (q (q (w 0x194e32985f68da3 0x1a1a36dc1950f0d 0xd40bd46e188c2 0xdcc1b7829e806b) (w 0x56c0aa824e82f7 0x2fc0fc80c482b7 0xbc425883ba83f3 0xc7610a831c86df)) (q (w 0xeda1ddc4af08b1 0x37222cc3590e16 0x6543a540dd89d6 0x1ba621284808dcf) (w 0x41a1e0c7ad0781 0x63c22846eb835e 0x16f401c8284831f 0x1bb6292855c850b))) (q (q (w 0xa3a129c2530c99 0xdfc16e8497058a 0x10ee06f843a8c9b 0xdfc379c2dd0761) (w 0x5d424186de8e13 0x120e23d849b0d0a 0x110a36fc155106d 0xad4134417f82fe)) (q (w 0xb7c26f401f803e 0xad615e85f484d3 0xc9418f84630461 0x110e003859c8463) (w 0x8a2cec45909bd 0x49c3c240238116 0x1c3e2ab85f28beb 0x128a2fac0370be9))))) (q (q (q (q (w 0x17ea1dcc4a90772 0x5bc22382c9067a 0xaac124849b0932 0x83c2f8847b0ca2) (w 0x5b415284de888f 0x1b94127824b0922 0xaac2fc47118c4a 0x11ec2f8848d0156)) (q (w 0xb2423d848f067a 0x1232055c6a70b82 0x117c20984631046 0x1c4e07287628bf3) (w 0x17141d987e70769 0x74414481d2876b 0x171622e83e08513 0x84c12481550919))) (q (q (w 0x105412d828e8e2b 0xb3628d82cd0582 0x1e405482a50f61 0xb041ad84be8e43) (w 0xc1c18484df059a 0x155c3428325063e 0x1444165850d0fca 0xc1e1cb8860859b)) (q (w 0x176216cc3a705b1 0xc3c0f9432584ae 0x7e20f9c20f04a2 0x14ca0b2c41902ca) (w 0xe74366435b895e 0x20dc0ac85e28833 0xcf42474533842e 0x101c36c45d988fa)))) (q (q (q (w 0xcb61ca832c8d9b 0x2de05b80b90be1 0xb0616082bf0d09 0xf9e0b8817507cd) (w 0xd1e058836d068d 0x12922a2c73b0a89 0xaac2b2472f8742 0x159612b83170f56)) (q (w 0xa643c984e10fc5 0x13862338303060a 0x59e0b382b90835 0xc62151c37d0545) (w 0x6940cf426784ce 0x69607083c2833f 0x1b0a15cc4810915 0xb2c38743c388ca))) (q (q (w 0x1c3e1bd85488d87 0x155c14c84151059 0x17c433588368e63 0xcc41f484a88cd7) (w 0x1cd620e87b287d3 0xeda39ec2b50531 0xa9424547118e22 0xf92152c35d0762)) (q (w 0x119c23181d30e5a 0x1cfe11384c28e5b 0x1d060088017027d 0xca0c7c40f031d) (w 0x10cc448403385ae 0x167e003859e85af 0x21435c822710e9 0x3ec27d84f709aa)))))))) (q (q (q (q (q (q (q (w 0xb419044d58026 0x13ee0d886ea805b 0x22604680890015 0xc621a3c391068d) (w 0xe461a484890a5e 0x161a20dc2b70835 0x1682297c589000e 0x70a2c3c5ab000e)) (q (w 0x168610b883702b2 0x127217fc2d105fd 0xb5440d43a18742 0xc9c24f8478893b) (w 0x1e2416a806302fe 0xfec0ec854b07da 0x18e2ba812303ca 0x158c29080770721))) (q (q (w 0xac417f417f81de 0x11bc2a8857283b3 0x18c2a885708563 0xbfe10982ca80c7) (w 0x11ac2be80630c29 0x15f4158857080c7 0xc9e07785128563 0xc9e19383490ca5)) (q (w 0x15da031c0630b01 0x83c433439188da 0xa6c178862688f3 0x11ac1f5829b9036) (w 0x18c34784b107ee 0x127e336856e87d7 0x1f741b88051018d 0x1461a380e1053e)))) (q (q (q (w 0x31e2b9847b093d 0xbdc1b886310575 0x14414f801d0042 0x10d42bb80c7068e) (w 0x11ec004846d07d6 0x18c258846f0ae6 0x12c424e829a8013 0xc0408483ee803b)) (q (w 0x75c04885770af2 0x18c1fb846d0012 0x1612004c575014a 0x2603180090956) (w 0x79a00ec0370039 0x11b42c6846f0036 0x7400d80348043 0x163423580210d1e))) (q (q (w 0x163c03183f708da 0xa0c3a140218af6 0x18c1fb80090042 0x27c00540218af6) (w 0xfb401b843510a6 0x18c1fb800907de 0x49c04d403583ae 0xd4347801d07de)) (q (w 0xfdc23580090042 0x1782004c57b00c6 0x161434d83eb083a 0x18c2bd80090956) (w 0x15cc23c85768013 0x11b42b8846b0afa 0x15d400481e508de 0x15dc1ac84ca8013))))) (q (q (q (q (w 0x11b423785730012 0xb32004c0630956 0xa8200ec63704da 0x5ec1334021880e) (w 0x5ac07b4035853e 0x25400984c4806f 0x6f40df82db01fa 0x6a430581d30fa2)) (q (w 0x15e400d839080a3 0x18e2f885848037 0xe4204ac0290ce1 0x10743b9409b86b2) (w 0xfec23d861907da 0x27e004846f0ae6 0x27c05ac0b50b09 0x15ec19a865b0ade))) (q (q (w 0x6a400d83910136 0xd24004846f0ae6 0x16043a8857c8037 0x83c00d84ab08d6) (w 0x83c031846f0ae6 0x6e00d846f0ae6 0x6a40e88095039d 0x25610a80c080c7)) (q (w 0x75204dc3810b01 0xe6204fc1d109f6 0x83c43c40c1887a 0x3de23a8572818f) (w 0x101c37e82590c05 0x11ac00d82b08213 0x8a40638614824f 0x6c2b884ab0b0a)))) (q (q (q (w 0x2609385810012 0x34200dc229018d 0x7f202ac055047e 0x2f602a80bd0096) (w 0xe12063c2150b11 0x7fc0e240d18592 0x95c1c0869d0d16 0x71621282f2824f)) (q (w 0x12320f3c50f09f1 0x209203ec21700fa 0x8fe1ca832909a2 0xc742f880b9037d) (w 0x6fa12cc2150352 0x197a133c6fd0d2e 0x99a136c6af04a2 0x1cfa133c4070dc2))) (q (q (w 0x67c00c42838446 0x101c206855c8537 0xac61d384ee8543 0x15ca118c2730461) (w 0xe4c1b7408f811e 0x25e1d280968577 0xeca16dc20f0ca9 0x119c03e42f3869a)) (q (w 0x109c36a844e863b 0x19440a883648653 0x546105815b049e 0x15ca0adc4730ae5) (w 0x40c2b9421d843a 0xd962df85728207 0x15ca0f1c1e30ae5 0x21c2b9408b8116)))))) (q (q (q (q (q (w 0x7860f08572810f 0x15ca0f5c1b703d5 0x1d42b9421b8436 0xdbe3c6857280eb) (w 0x15ca03fc1b700fd 0x105c2b9438589ba 0x7f60fe85728733 0x7e21f5c5cb0ae5)) (q (w 0x8c2b941f9836e 0xa2e0db828a8047 0x5921fbc4d90ae5 0x2f42b94165836e) (w 0x49e0938572817b 0x6de13085eb0f85 0x170209fc197027d 0x34623d849901a2))) (q (q (w 0x70e040842d0385 0xa4c082840307b1 0x9440738405089e 0x4fc35082ed027a) (w 0x11dc0cb80410d22 0x54a09fc12f088a 0x113442681ed0daa 0x1a1435388370fde)) (q (w 0x16020a9c47b10be 0x820f6c57d0e9e 0x20b424084df04ba 0x19dc0fe4021880e) (w 0x81417f42518436 0x2f402a821a84bb 0x41c1e884c480ab 0xe3c1b68712817b)))) (q (q (q (w 0x17041aa83ce820f 0x17c2176c5f10d4e 0xbb610a82ed06d2 0x73a17fc0e10fb9) (w 0x1b7c09c43558786 0xd521b4c0e9042e 0xf343804355821e 0x162a1aac3550442)) (q (w 0x3a4463436d8a5e 0x95c37f8324871f 0xc5c15484e08787 0xaac20a42a98626) (w 0x83c2478651079b 0xfee1ac877e879f 0x178c201c283090d 0x10b60408063082f))) (q (q (w 0xb6c10781f30f35 0x101c0b141f386b2 0x123c3d2849108fe 0x213c07783cc82c7) (w 0x120a1e6c1470dae 0x19cc18f443d854a 0xc7e1bd842104f2 0x3da237c39d0a75)) (q (w 0xe344124473841e 0x11d62578766871b 0xbca00ec47b0039 0x804108448386f2) (w 0x137c2408716890f 0x127e15f8730893b 0x18a255c2df0895 0x111c0ad44c58442))))) (q (q (q (q (w 0xe3619a838c8997 0x107c19487df10d1 0x10ac11586a68653 0xa5413b885089a3) (w 0xc443858721060a 0x2a42f98415062e 0x1254164884889b3 0x5ac43444dd8e1a)) (q (w 0xa741c6416b8daa 0xa42e6429d8012 0x1e94216438d8c16 0x10b610782db0352) (w 0x10541d881891101 0x130c287855705ba 0x1dfc07d84f309fa 0x11f423f820904a6))) (q (q (w 0x83c1e4865d08be 0x1e92129c2db0102 0x83c32e825308c2 0x80e362820284a7) (w 0x22dc13a87ef0041 0x86203847b0c56 0x13340c681570085 0x1ec33a84bb0a62)) (q (w 0x1cdc123844e82af 0xa3c2b286af058a 0x102435d815705d2 0x55e174828f004e) (w 0x1bca0dbc081036d 0x83c357418d831a 0xb6e186864084eb 0xb6e16d86fb0621)))) (q (q (q (w 0x6e613a81bb0372 0x4007827f0c69 0x146427e852b1076 0x118c3ad83030532) (w 0xa5415e86348003 0x9d616882ce8377 0x9fe18b82570af9 0x170a05ec0bd0a21)) (q (w 0xa242e684ff044e 0x160d4800500d2 0x15140e683090d31 0x89c11180bc839b) (w 0xa263178580817b 0x217c424822b0fc9 0x18ac20f85c902fa 0x3dc2bb422b88f6))) (q (q (w 0x72167c007057b 0x1374197401d8fca 0x14c417786ec85a3 0x10a41c182c685bb) (w 0x10442e942c18582 0x1c35380a90592 0x39c0cf8646858f 0x5cc3b781390ace)) (q (w 0xe6428f85710daa 0x83c10280a5080a 0x2a4353856f03fe 0x1c9432e837f0af2) (w 0x160423d82c706fa 0x8cc2e0814f07b6 0xc4a119c221077e 0xd04234850b00da))))))) (q (q (q (q (q (q (w 0x83c102850d0d02 0x17c421584110826 0xf142e086a70152 0x71c11082330afe) (w 0x1c068406d88f6 0x1b41ac836306a2 0xf6c265406d8442 0xae645b82b88467)) (q (w 0x974286855709b1 0x1c3212ec2050912 0x9742f885d906c6 0x1264214842b0572) (w 0x15fc23d87150936 0x884036857d0466 0x11ec239848e80db 0xb3a119c06d0aee))) (q (q (w 0x2ec176819b041a 0xeac28b836b01ae 0x92415587910e1a 0xcf4239824b106e) (w 0x10ac38a84290466 0x11ec11085c10d4e 0x3da0cdc06d0aee 0x1b42bb819b088e)) (q (w 0x8415e406d8442 0x107c223815b0afa 0x86110806d0d4e 0x1134225818904d1) (w 0xc3c108406d866e 0x6f20cdc2050dca 0x19d407d827b05d6 0x16120dec4f70102)))) (q (q (q (w 0x1f4a010c021047a 0xa54147800d004e 0x7fc0e18416841b 0x8a422341ff829e) (w 0x8ce1ac858c8423 0x163212ec84f0a21 0xf5c1f74269800e 0x1c2c7427b87da)) (q (w 0x9f429642b98b1a 0x139c29883cb0bd2 0x1d7c2f186510be2 0xc04107847b0c76) (w 0x15341a9807b0102 0x1c24270427d841e 0x16e430385a4857b 0x10c2163c5f10c82))) (q (q (w 0x4c4234847b0c8a 0xb2c3e8852d0abe 0x3b40d485010a1a 0xdc305413181de) (w 0x128c40c82ae806f 0x1dcc164851e85d7 0x1d22164c4610c92 0x4c2ea42ed881a)) (q (w 0xc062e6838d05df 0xf82167c2cf0af1 0x15e41d2882f04d6 0x15dc2be8007078a) (w 0x160c11e80f702b6 0x160a186c57f0c2a 0x1c2b443138c2a 0x1b9a18bc56b0ada))))) (q (q (q (q (w 0x3ac12488b70a82 0x101c10a81950c06 0x71c2be85810ade 0xe7416b815b0926) (w 0xc3411e83eb0ae2 0x294167858281d7 0x15ea16bc30d0012 0x3ae075833d8982)) (q (w 0x13c06282d905f1 0x86c1fb80ad0016 0x4941ce80cf0366 0x3541a0c23d0142) (w 0xd4e075830d05ae 0x15dc00387bd0af1 0xac4128829f06e6 0x15ec1c280db0ace))) (q (q (w 0xe8405980090b06 0x8f4050812501aa 0xc3416b80eb06a6 0x36e06d857a81d7) (w 0x496052802103b5 0x1702128c313059e 0x19a42bb42b18486 0x1614167856f060e)) (q (w 0x78c075833d0b06 0xe6c41742d784a2 0x6cc02780c506e2 0x5e41c2800b0436) (w 0x2cc1cb80d30062 0xc3605281df00ea 0xacc0b4805d0045 0xa7c0628103056e)))) (q (q (q (w 0x87402583850016 0x10ec01880570162 0x1d405980d3019e 0x1972011c0a503be) (w 0x3dc23d85770562 0x15ec2b3802306ea 0x354010830d01b6 0x78c2c182cf0b0a)) (q (w 0x8e16b80eb04a2 0xa0419881d707e1 0x1b42025c393086a 0x137c27e879909c6) (w 0x9c45e87c10a36 0xd2c1ab866f051e 0x11440c8844b02de 0x1764179405d85d2))) (q (q (w 0x1bd4241871c8167 0x36e06d856681d7 0x1c0a01ac08d0069 0x5bc0b5408d8012) (w 0x5a621381c48207 0x152080c47b0201 0x9e4160405581be 0x5be20682a682d7)) (q (w 0x15c20bfc17f064d 0x6842b8419187fe 0x68e0d185708343 0x15c20e2c3fd0ae1) (w 0xfe42b841d787ea 0x78e0f2857083bf 0x15c20d3c1a70ae1 0x11c2b8419d833a)))))) (q (q (q (q (q (w 0x1160228570808f 0x15c20f0c1e10ae1 0x47c2b8411d823a 0x48e0918570823f) (w 0x15c20a0c1410ae1 0x50c2b841218242 0x4a609781288287 0x122095c12f0255)) (q (w 0x4bc0f54049825e 0x85c1c78836825f 0x7ae107832683cb 0x1bc32083610a05) (w 0x4a60bb8128843b 0x85404187550419 0x181c3cd80f100de 0x95c192871f0c66))) (q (q (w 0x8fa037c60f06b2 0xb22078c333095e 0x7440ea81af02e6 0xafc2ec871082e7) (w 0x193c0b94177876e 0x5ce23d82290ee6 0xfa2106c0e50d45 0x53211fc785047a)) (q (w 0x3ea0cec1a3033a 0x130c04c84f30006 0xf1c100820b098e 0x74408a81bf0382) (w 0xe0d481cf00c6 0x12aa04cc3350575 0x20dc2d741158842 0x6fc00980fa8347)))) (q (q (q (w 0x142410381ab0dae 0x101c0bf41c189ea 0x73e105885682ff 0x8062a680770211) (w 0x1ae439d8037070d 0x6a443c838d0492 0x542f24037844e 0x7240e64015802e)) (q (w 0x43c40285b2802f 0x75c1f741c9820a 0x21dc16141cd8246 0x1a0424c85d10d0a) (w 0xf4a128c47b078a 0x8ba13cc41301ea 0x182208fc1df023e 0xcb43c0422f821e))) (q (q (w 0xe542524281872a 0x9ac04887da854f 0xe54087835503aa 0x1940ec805e83ab) (w 0x1074220844f030a 0xe9411e83dc80bf 0x29c0ee41d9814a 0x12d2053c1e10242)) (q (w 0x1194015412188ee 0x14343a981bd09ee 0x16a2015c33709be 0x1c1ac845504a6) (w 0x77609086c0837b 0xa620dec1bd0b35 0x78439442b18992 0xade1ac842c8567))))) (q (q (q (q (w 0x56c2be42bb88aa 0x94c22a85928583 0x13dc2a942538466 0xe8414f40fb81f6) (w 0x2942eb42c385b2 0xb3e00382ba8593 0xb3c12982c90379 0x6f600384770676)) (q (w 0x1d62129c0230ae9 0x104c40e82c98026 0x1b641e2875b0c66 0x15f412b860f0e3e) (w 0x6f41ac857f02b6 0xed439c84de837b 0x21bc05982230806 0x1cec107876d02a2))) (q (q (w 0x10dc2f780130352 0x15ec0de85768167 0xa3c0138042837b 0x22dc0cd8449052a) (w 0x6640e0802b099a 0x70c31481510312 0x19e4107826709ce 0x119443b802a84cf)) (q (w 0x121c1ea81bf081e 0x17a2167c20f09ce 0x1714248811504ee 0xf208ac62d081e) (w 0x70426984eb04ee 0x18f2015c20f0056 0xf9c036846504ee 0x454015814910ee)))) (q (q (q (w 0x139c10c82cf00f6 0x372015c679041e 0x73c0cc81890382 0x99c010802b0f0e) (w 0x70c10c85810aea 0xf6107809b041e 0x215400182210055 0x6a439d858104ce)) (q (w 0xe5410781c3007a 0x15fc2bc80070752 0x21c2001c1bd000e 0x92420781750842) (w 0xae0cc874d0ef6 0x16042bf88550581 0x17a2001c5770006 0x171c15a87cf0a3a))) (q (q (w 0x58c33180790056 0x15342f180370026 0x12bc01082a68057 0x1b607d83ce807b) (w 0xf60de803d0005 0x15d42a684c5054d 0x1c00184af007a 0x15e201ec1bd041e)) (q (w 0xf42bc409b800e 0x1cbc14f403d800e 0xa7a06ec4af08ea 0xe543dd40fb80ae) (w 0xf41598574822b 0x25e25780968293 0x7d40e880710fc5 0x188424e84db035e)))))))))) (q (q (q (w 0x44c321881d090a 0x95c30783c50bfe 0x56c110857d0492 0x25c0a78007022a) (w 0x1224164827e80e3 0xf142ff83c3103a 0x15f412b860f0e3e 0x15fc038821302b6)) (q (w 0x52401e81bd0006 0xe2bb80070af2 0x19bc007800d0bc9 0x7cc2c9400d802a) (w 0xa2c21b401588aa 0x5441d587a4807b 0x4c0d484d5005a 0x8ea016c4370bde))) (q (q (w 0x1c623b836d018e 0x15ba04bc0d9069d 0x17436c40c78432 0x6dc337805d82ae) (w 0x165c2c885930c72 0x95c02e82948227 0x15f4006c00d05d2 0x75c08985810af6)) (w 0xbb 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16949705682579025691499415636292304936),(1,1148544363044741160),(2,30829637780736124196659219),(3,8120885333),(4,2040039),(6,34155881083312060305416232),(10,8560108958665432023093),(11,31133049872302542757879812),(12,7674638256168252850309),(13,69822679785513),(14,2576143351179554181167512992202796),(15,14228693133),(16,12819292281),(17,12281348129),(21,1405100772253035294577703371853060579411689478),(22,247617327518313511171599433756),(25,15436669071),(26,8043753310768690602117),(27,391846156621488175),(28,1148550411634647175),(30,1013398432549101621),(34,79723788034088),(35,79723788017704),(36,75325540171817),(37,72846304040971589140291767),(40,3726634149045950914598),(41,7674566190327542120583),(42,77077212061951150754242612),(44,68010157747887788702957702),(46,594281647309379752532612915240),(47,4868370109736678803360605614776400),(48,391843407506776071),(49,3173222820734921252885),(51,72845344589573134576918664),(53,85232664866591971570057243),(54,302091223198169526406379511812),(55,454916894383046697),(56,64685353471497983268405333),(57,9372026980913873535142),(58,118208037281844),(60,6241755206),(62,67073766473773),(63,85767611654165),(67,86321663205428),(68,117108525670534),(69,86321663090740),(70,1148544913606688958),(71,117108525670452),(74,15100813373),(75,53332421566493),(76,9187564039927376830671),(77,14362288213),(79,2287643987311497232388),(80,127006345191559),(83,968374534258720808),(84,8523710556),(85,572018732172820540),(89,3800466158588149432352),(90,9187491979584290922622),(91,69821203193877),(93,51131451678741),(94,19042611016975491673505796),(96,9445881510652964102334),(99,10469679157),(100,62128917159968),(104,4685905389770248912958),(109,15033565217),(110,1148550411231789246),(117,314473645795076566463361155104),(120,9408924971561006063829),(123,1744948),(125,119860458823823),(126,222105577119788),(127,2039908),(128,8523317295),(129,69825900978223),(131,9408924968811823866001),(132,7969952787934600798268),(134,34155475169369097972744221),(138,1148550411231879358),(139,17531416839961858464342022),(140,1013431976379195590),(141,136896781656117),(142,100617059360808),(143,132506654728232),(144,141303352131705),(145,127005875298344),(146,118209849516153),(147,828724460621832244),(148,860287595594170409),(149,1035923583015108649),(150,10469744725),(151,136351857418281),(152,1260130953379701755274498276332429228990865445),(159,1031390842704961553),(160,101716034101288),(161,8560081975006121230376),(162,391858251249393671),(165,161084695289934),(168,3557138464),(169,69826572566636),(173,1876020),(174,9445818464106941382829),(175,6383316631413488566420),(176,59379802611780),(178,72544293924448578298871861),(179,15906668685),(180,4685981962510329921594),(181,69825901289551),(183,11953999126450703745073),(185,4685977453962363068438),(187,436901396831764512),(189,121510330744989),(190,69826572509278),(191,7969952768692341612585),(193,77077913186856835860447377),(198,53332488609860),(199,62127776047145),(200,136905372803112),(205,46733875175477),(206,132503634845736),(207,132503634845841),(208,97318390079528),(209,1144031960344739900),(210,9445746394416664912029),(211,132503030603816),(217,67102135280663800793243798),(218,2400521),(220,4021845118364854689829),(221,454910296910757896),(225,46733271146501),(226,132506789388328),(228,631422266265793366462084489255),(229,46732935602205),(230,1040457421293019176),(234,633902377437118297076432035881),(235,128108608659496),(236,9408920467960707342496),(238,9408920464662172459129),(239,132506789404712),(240,101717106917416),(241,136901614297128),(242,571986292754423816),(243,30226466282644251840389124),(244,136351858475049),(245,972894624278814761),(246,131956696711228),(247,10625756954563132489737),(248,1153061708514443439),(249,1044961014141591605),(252,66497266479428222669914165),(254,1148513574035103796),(255,467993624581303731972219510824),(256,65289853081127662960173109),(257,14905541202248789794845),(260,50581561843748),(262,72846082459334432886194312),(264,69825833918517),(269,103915527053364),(270,29319550552490896521216004),(271,113260906021007),(277,69826572509271),(278,572010484829167648),(279,495452588020785193),(280,10847149437785720930344),(281,954863183070994486),(282,140200551833772),(283,17114325164),(284,1819516376025833504),(287,9408879931166014496918),(296,38387195256956705952972844),(297,3624304673),(300,69822679785501),(302,1819513626642726956),(303,123709689569425),(306,1031444175731146949),(308,954863184681558070),(310,8560320621249170939924),(314,127558852681935),(316,55531914305581),(317,9408884439713376944262),(318,572004987136565301),(320,9408875429215721939150),(321,213859239911468),(322,9408924972111030304974),(323,508963389520125993),(324,131944952438816),(325,1013398432549085205),(332,224306412503116),(333,72845455315073572302602373),(334,136904298946775),(336,11953999126450703827014),(337,69825498636335),(338,67076719624269),(340,2576135918400793430707230954848276),(343,9445818464106941358256),(344,4169369527510876241969),(346,56630687965263),(347,30226724546072329910132776),(348,963886880704634934),(349,3579055706600542478376),(350,2576106207839850581583383564312620),(353,9408758316380198248598),(355,1144039663905505340),(357,224854020571180),(358,314469716417146869353330098220),(360,21103969164388700815129027499050516524),(365,269901457077410939608659959829),(366,2271877492634384626566694634569744),(368,1837530776884428881),(370,53332018872340),(371,495452590638030889),(373,77380661380312226703450144),(374,572019281995890765),(375,3099219652964123844614),(380,123709890871453),(381,1117020816129425449),(383,9445818456959444689053),(384,25389729855899471700000789),(387,123709488275639),(395,1117010369560313872),(398,67075779764269),(399,508963389251969103),(400,28412966872730374338822148),(401,67625804152854),(404,572019281995890735),(405,1148536666665304214),(407,38387896242240906133602348),(414,15033663521),(415,29140413947945),(416,631419243803485764905967206452),(417,140203236507823),(419,15101288605),(426,77380661294669605875671081),(429,1148550411634614491),(431,53331481591837),(434,828757449729155124),(436,571986292754423846),(439,9408924942419383951412),(448,62129185660988),(453,4649007398023202455628),(454,34088551882759),(456,2039892),(476,1148548761964454078),(477,77077913376038260135559344),(478,62129185660981),(479,12819292332),(480,77379554490082913703419964),(481,55531041955876),(486,13429734139950069620777),(487,13429779186394455253036),(488,26391030841351),(490,7248191508),(495,9408839379524223475862),(496,9408839381169665228870),(499,56629546967087),(509,59380138156085),(512,53330475188253),(524,140203907670241),(525,130307430523052),(539,3691421716),(542,38387896215219308369395773),(543,55531847458876),(545,1008922872884494423),(547,69825833975861),(554,55531847458869),(556,53332018831392),(557,9445818460806795624557),(567,140203907621047),(570,1148550411231813822),(572,55531041890345),(576,3431477246563149266988),(579,3959857172),(586,33853944789819433645621292),(590,25692551701192929574240300),(591,1010192925669596217375768281132),(598,59379735519302),(603,213856219611140),(604,53332622876704),(606,243207025469734916),(607,218254266122244),(609,213858904293420),(610,7047043592457938182165),(616,8523669551),(619,3350805),(622,2576143351179480430227712962314284),(623,3320765255823988736044),(626,3318043),(627,6107603004),(630,69822142816288),(632,30240126902292),(642,25389656068923176257732614),(643,3350823),(646,217707194990636),(648,222105241501740),(650,119687788433222472697184272),(653,222657145061452),(657,463901001746030614),(658,3252549),(659,3318085),(664,217709342736460),(665,69822679785517),(666,463926292795285545),(667,117110270566547),(668,1837521980522872908),(670,247606143699950350403966746630),(671,140754602672239),(672,4649079440771954163756),(673,3318111),(675,18135842856281024290144260),(676,53332622827552),(678,32989040254996),(680,62129185398825),(684,3099219652963989602310),(685,311994743623349231121865490508),(686,11953940565911384195142),(688,62126433837088),(707,1035945576267456614),(718,240187571588602907677344235552),(719,1026937271394009175),(720,69822545502228),(733,56631157776466),(734,1148550411634647238),(736,8523595838),(738,9408839381171007447110),(739,3800421136335905292304),(742,34088551882774),(743,50583374045204),(749,38386715538020300621201452),(750,136904298913975),(751,15301746797),(753,32989040255012),(755,53330340814865),(756,28110403340400744762228740),(758,3557179428),(759,3691421732),(760,8523579452),(761,13429734148748914237484),(762,1148544911928647815),(763,454896551270432809),(764,6778675245),(765,33854018585810625662386222),(766,26391030702085),(767,59380540940373),(768,178676679950412),(770,572010484829143110),(771,55531511914578),(774,463926291520200745),(775,6778691661),(776,55531042111558),(777,1148550411499913318),(778,2039860),(779,140202431127709),(781,54431530385428),(782,62128917299232),(783,1148545463832207567),(784,217709544120398),(785,1080989267109191734),(786,6174384160),(789,8188207149),(790,67077793030189),(796,1026920776303419446),(799,3020234784),(800,6174695484),(801,50583239688252),(805,6789226060327208919127),(806,572024229395554372),(807,8188108845),(808,8188166197),(810,50581561843732),(811,454917444138770437),(812,140203706269883),(816,463924643528065103),(817,51133398310982),(818,69825498636343),(819,454896551404675113),(821,38386936952996779717525532),(826,1787975784867209222),(829,56631627227183),(830,7248552027),(831,1148541614467752086),(832,38387490413869084560539692),(833,56630687752199),(835,67077793423420),(836,140754602934383),(837,62129185521700),(838,972894630654484501),(841,140202162446502),(842,56631157776406),(844,56630687973398),(846,62129185660948),(847,140202632265839),(848,62129655119889),(850,56631627538470),(851,8523726910),(852,140754602934335),(853,9445881516150925017260),(854,1153061707238981804),(856,31131795439656287464644612),(857,118210252177591),(858,495452590436704297),(859,69825498669118),(860,47832917008403),(861,53332421550148),(862,572010485097168925),(863,572010485097603104),(865,33853944789815585354924076),(867,62129185398829),(868,53199119357155448965939336),(869,508960090381574231),(870,62129185718357),(871,69826572492860),(873,6174507067),(875,3959857188),(877,62126568153129),(878,140754602934455),(881,6174416941),(882,753723),(883,62129789771817),(884,314470926228486768960565788716),(887,50582702825532),(888,56631627014151),(891,6778396717),(892,8523309088),(894,59380406452284),(898,118210252169382),(899,572024229395554366),(902,33853944789827131569438764),(903,53332153065504),(908,4648863265240792809516),(909,1153061707239055532),(910,38386863166017186210103340),(911,6778740821),(912,8523456582),(913,1153061708514517214),(915,1824027674583752780),(916,140202162454711),(917,6510329885),(918,8191322699277344890918),(921,9408924972660719100111),(922,131399223615536),(925,56628540227631),(926,15053007084392475664460),(928,37936372719621),(931,77077212210541897152167974),(941,55531914567716),(948,8523579421),(949,1153061708313141438),(950,4161183776),(954,69826572509239),(955,69822679785494),(957,7584202769),(958,62129789599785),(967,255032272667680624427061526532),(971,67077793226822),(973,53332018757692),(977,50581561778213),(978,50581092057133),(980,56630687997974),(983,1153061708514517182),(985,62129789739056),(986,69826371133527),(997,67627347927127),(998,60480052568151),(1003,14315123789751604518916),(1006,77380144799411770892746909),(1008,8188035117),(1013,56631425835015),(1015,572024230469533775),(1020,1918587497101152796676),(1026,1148550411634647206),(1029,463901001410486280),(1030,28715419661567709145317420),(1031,56630687957060),(1032,104465954168871),(1043,405366852517601326),(1044,463926292661051433),(1046,7248502869),(1047,122060220711095),(1051,8523710524),(1055,572024229798330447),(1056,572024229798355023),(1057,140203706269759),(1058,69825901322327),(1060,8523726907),(1063,7248240693),(1066,62129320009813),(1068,62129789599789),(1070,30829748429675369062522886),(1073,222109872152620),(1079,6510190624),(1086,50583239294981),(1106,47833319546887),(1115,884795),(1118,62129655373895),(1121,29140078370836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714885,get4 s2714885 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714885 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x10da00ac0150b21 0xe9425a84a5098a 0x17400a831b08ee 0x75c0f940158006) (w 0x16a2089c00300bb 0x44c00385ad001a 0x3600a857b0572 0x184413580a50655)) (q (w 0xcec2c0857d05d2 0x15ec001847700ba 0x14f2006c09b001a 0x3140a781ff071a) (w 0x5941ec801f03f2 0x83c03b807b01ce 0xbe401e84370bde 0x15d40d481cb0ade))) (q (q (w 0xc0eb83c9001a 0x5600181d70c3e 0x542c083bd0af9 0xef42d440158136) (w 0xc052823e807b 0x360068395002a 0x75c1f785f504f5 0x16b401e80030246)) (q (w 0x360038015001a 0x48c2bd82b70ae9 0x3400183c9100a 0x8cc32140158636) (w 0x1bf201ec5910c72 0xaec2d8825705b6 0x83c0d485ef086e 0x39e09183ec80bb)))) (q (q (q (w 0x54107805d007a 0xc00681df0866 0x48c34940158636 0x5600a809a807b) (w 0x17625783950e45 0x39e0ef843301cd 0x3400a805d0135 0x6d4021400d8006)) (q (w 0xb14205877b01f2 0x3c30888bd04e2 0x5612b81bb05be 0x181c12b818d0001) (w 0xf6c1ac857d0c1e 0xc006815b0636 0x15f2000c09b0af6 0x3e2021c581024e))) (q (q (w 0x84c00a80130296 0x101c34e868b02c2 0x16042be82570702 0x1c200ac00d02b6) (w 0x1c17580d50186 0x12bc17b8453080a 0x1ebc0b381fb03ee 0x574229819d0836)) (q (w 0x1ccc14f82f7055e 0xd6c257805d02b6 0xc00a843303be 0x133a000c001001a) (w 0x4c04283010506 0x432006c0050007 0x36404b835f0e1e 0x60008576802b))))) (q (q (q (q (w 0x213c22f814510b9 0x101c363868700a2 0x1aa436d4051841e 0x25e25a86a8810b) (w 0x2f2061c6750a8d 0xcfc36d807b0102 0x3e60ca81a9086e 0x43623b812f0e51)) (q (w 0x11dc09787290ae9 0x160400080f90002 0x1fe417240f98136 0x65434487b28227) (w 0xe940008477096a 0x16c420e86e6828b 0x11dc25a815b0942 0xe94000814501f2))) (q (q (w 0xd9c366857c828b 0x164a0a4c56f02b6 0x165442a814b82b6 0x52a0abc1d901f2) (w 0x3e423b81e9024e 0x2941a041278002 0x3e40a28157024e 0x49c07c8148824f)) (q (w 0x3e40ad8042824f 0x409381c703d2 0x4fc2ef404388ee 0x158207cc1970d42) (w 0x51402180d5012a 0x10e04d85810002 0x15da04ac5fd10f9 0x148c09840438086)))) (q (q (q (w 0xbbc01b822306f6 0x1b6c0098321043a 0x10dc2f78015041e 0x560d4833f00c2) (w 0x153c0b883d1096d 0xfec07485f30e32 0xc4410484550336 0x1954040807b0c82)) (q (w 0x1114249820f06b2 0x1862bd80010086 0xe2c09e828d0d75 0xecc38c82bf02e2) (w 0x8c1db862508b2 0x424986e50aea 0x26c030831b06b2 0xcfc36140618af6))) (q (q (w 0x6a422a83fb0f36 0xa0c3eb407b841e 0x20410987a28103 0x202c0878139001e) (w 0x1e6c2f984908137 0x127c1db412786b2 0x90c098c4590766 0xa0c165854f024e)) (q (w 0x4fe1ac82270446 0x26c2bf83a50119 0x89c03d83590442 0x10c22280610446) (w 0x89c03d806f0002 0x10c22280610446 0x1bc09f409b8002 0x4fe111822700f6)))))) (q (q (q (q (q (w 0x4e40fe81050305 0x15ac0ac858906de 0x18942f3849101b2 0x1c09f814f0426) (w 0x1ec1ac809b0442 0x11140308223044e 0x74a03dc0010086 0x16ca04dc1b100d2)) (q (w 0x12a4046841d0d6a 0xd8c24a413f88ba 0x2020a2c48f091a 0x72409e8139001e) (w 0x10c22285b1079e 0x526141854f0002 0xd9c12b81ef0375 0x88c127848f093a))) (q (q (w 0x183c14184e9044e 0x1ec1d2813f0292 0x52e03080010442 0xc540dd81330135) (w 0x2f412b83c3060a 0x8841d2813f0292 0x52c030800100f6 0xc0c0358344817b)) (q (w 0x2f41c4848109be 0x88c249814b042a 0x3f42a184e5044e 0xe9409f81490c1e) (w 0x4110807b0b4e 0x17f430d406b80c2 0x52403587410cae 0xe941108001027e)))) (q (q (q (w 0x1c03d80610b4e 0x5640e4813880d7 0x4fc327848d0b62 0x10c00385a7074a) (w 0x1ec03582130002 0x10a030c22100c2 0x184110806b822a 0x184237804280f7)) (q (w 0x1c03d858f017b 0x1e3c21b808080f7 0x4e40138465001e 0x43c1aa83e305ce) (w 0x107421985871016 0x884035839d0ed6 0x1ec0008043095e 0x7f4038400f80c2))) (q (q (w 0x43c09c80e902b2 0xe740f886ab0b0e 0x53c08a80bd0572 0x18400384af001e) (w 0x3e02180010442 0x934124820f04a5 0x1cb40894027801e 0x254405810f004a)) (q (w 0x2342bf402586b2 0xd6404a809f004a 0x41248215041e 0x8ba030c027001e) (w 0x2342d9406b8d3e 0x3c000806100d6 0x4a2030c3a5004e 0x15f2035c8050072))))) (q (q (q (q (w 0x942bf806b00de 0x83c06c81c70086 0x3c000824d0492 0xd6404a809f074a) (w 0x9c007800100c2 0x9600385790af6 0x9400782130491 0x1860d4833e804b)) (q (w 0x12bc0ea805d0afd 0x401280270086 0x8bc2c3407b801e 0x4021841d0866) (w 0x10c25784a08103 0x94013807b0102 0x3e012839d001e 0x1c3409b826f0521))) (q (q (w 0x1b940cd86d70556 0x83c273818b116e 0x30c22e87ea804b 0x61c012850d028a) (w 0x9610781c30316 0x153c09382470261 0xd6437284c30596 0x1ee10386d2804f)) (q (w 0x61c013845500dd 0x10c22280010316 0x116a013c57b001e 0x1be1e485ff05f6) (w 0x12bc2ba83950db9 0x1d1a040c0270086 0x88c120826f0902 0x43c0ea83550442)))) (q (q (q (w 0xe540c581870afe 0x40408043095e 0x10c02e8027001e 0x940ad4081804e) (w 0x111423b806f0b52 0xbf42578007030a 0x40c98477062e 0x2042c38043001e)) (q (w 0xec0dd4025804e 0x834307825709be 0x16a4038882d116e 0x115c1f9840502ce) (w 0x61401284330776 0x1c0c58187095e 0x11dc040831705fa 0x9c00780010326))) (q (q (w 0x17ba000c5770086 0x3dc000400f8602 0x405980f6804b 0x91439a84a6804f) (w 0x3c21b406f8442 0x114023800a801f 0x32c0d086c880e3 0x1c402f84a7046e)) (q (w 0x3c047807500aa 0x36419e80db00de 0xba41d2802701aa 0xc2c2c0857f0aea) (w 0x1572013c1210002 0x9c2bd40558a4e 0x2b4005402783ba 0x1340228047017e))))))) (q (q (q (q (q (q (w 0x1160d3806706e6 0x28c04e80190015 0xa7c16182f500ae 0x185c0d38221008a) (w 0x36419e80db001e 0x10dc059807701aa 0x9c18585750afe 0xd840bb400f8002)) (q (w 0x3da00cc2150e56 0x3e2bd8001001e 0x2442ba88430b99 0x408c82d50cfe) (w 0x11401084a8808b 0xa04000811905aa 0x9c01280010666 0x6606c8018804f))) (q (q (w 0x1ab40a780050006 0x17bc107854d0686 0x4185857b0aea 0x9c23b84b507b6) (w 0x1162388000800b 0x83c02282010af9 0x400283330b02 0xf401340058aea)) (q (w 0x1600080f7000a 0x17bc00c800d086d 0xf6c1858575001b 0x19640a6814f0002) (w 0x3c002811f0866 0x213a007c0250af6 0x15fa012c1470e1a 0x4c03683cb07c2)))) (q (q (q (w 0x1b5c243847f109e 0x92c0b681510e32 0x71c249820f049e 0x1422280d5047a) (w 0x20bc01980d304d6 0xf400780a5047a 0x3e00080f7001e 0x14007805d01e1)) (q (w 0x2142c040058002 0x3e0028477096a 0x26c082810f0c25 0x6433380030afa) (w 0xc2c10785ef086e 0x142ba80610002 0x4340024003801e 0x642b740038006))) (q (q (w 0x3dc001857a801f 0x11c42be40038002 0xccc00281eb004f 0x407b80010006) (w 0x162c28003874a 0x37c03380fb00c9 0xf417a829e807b 0x1b6a022c1a700ce)) (q (w 0x4ea023c77d0a82 0x193201fc03f0222 0x3b4386852704c6 0xf3436b85f70aaa) (w 0x51c0d5884f040e 0x1761a6835d08f6 0x11202fc1230e09 0xe442c1404581be))))) (q (q (q (q (w 0x692033c35900cb 0x12c414e829f05ee 0x15ea036c3350132 0x1dd42ba406780ce) (w 0x15fc2ee806d0b02 0xcd405a406d8012 0x19e1a4806700da 0x160c033812d0721)) (q (w 0x1b61ac857680cf 0x15da040c4270dd1 0xcc4174085825a 0x8a4031403381a6) (w 0xce052803280c7 0x23e08581030279 0xde439382e105d9 0x83c12b8642812b))) (q (q (w 0x11b42bb846b0afa 0xfb2033c58300ce 0x37204cc12303ae 0x26e257823d05fe) (w 0x113c15084210c01 0x9ac0e6409d88a2 0x26e1ce809a813f 0x16042c1811b00c9)) (q (w 0x2b61c1883e8147 0x8d2059c46b0b05 0x2d623a843902ba 0x15e42c1853501fd) (w 0xdec2ad40bd80ce 0x3fc2c140bf86ee 0x30e032820f087e 0x57c10f802f0285)))) (q (q (q (w 0x2c408380cd00b2 0xf7c14f86ad033a 0xe7439987dd03e2 0x161403b828b00fe) (w 0x644258827d086e 0x15e405987a90122 0x19c061857b0afe 0x1942c180090146)) (q (w 0x15d40f1864a805f 0x15f43d48091005e 0x194004857f0166 0xbe2c180670af2) (w 0x160c00480bd0afd 0x230c1e74059805e 0x28c017844508f6 0x2b41a8851b0aaa))) (q (q (w 0x11ec2c180090afe 0x194033857906c6 0xc3c45286748123 0x2b401786210122) (w 0x11ec2c180090afe 0x17c4033857900ca 0x83c1364009841e 0xc2c04d80848123)) (q (w 0x194061857b0146 0x192056c0590aea 0x19e03385790b9e 0x2b4033809b00fd) (w 0x15ec05180090b0a 0x1642ba80650186 0x26017806508f2 0x125a017c09502f9)))))) (q (q (q (q (q (w 0x18b42ed842506fe 0x111c1ae834d0202 0x160410785f108f6 0xba02cc5850af6) (w 0x216442485110596 0xba402c841f0652 0xbe2c0857b0b0a 0x166243868d00f5)) (q (w 0x19618c80a10111 0x19400582ad00a5 0x25c11c404d809a 0x1c3c1ba83770a36) (w 0x160423b886f0c3a 0x2400185790af6 0x8040164053805e 0xa7a016c20f0616))) (q (q (w 0xe9c0bd8035009a 0x8429b8071011a 0x36c30b802d0aea 0x14c06a8019067a) (w 0x15ec2c084770672 0xbc00185790086 0x1b2a016c57f0012 0x99402c4035869a)) (q (w 0x1bc0238617074e 0x5425a800f0512 0x5fc0c7857d0db6 0x11dc19c8493005a) (w 0xc2c2bd858105d2 0xbc00185790086 0x1bdc12e40158012 0x79c292867b02de)))) (q (q (q (w 0x44298851b013a 0x171c08b40118526 0x16c1f28029026a 0x117419184230dc6) (w 0x1e5c03d844b08a2 0x441ae840d0192 0xc7c139880f0526 0x15e41748035002a)) (q (w 0xc18585810af6 0x46004802f0086 0x1a0426f83e70d4d 0x5ac42287210b42) (w 0x24200ac48704e6 0x6042bb80d30516 0x2641cb830700e6 0x15f4052812303ae))) (q (q (w 0x84436782210aea 0xc2c2820f088e 0x16042bf80110af2 0x27c16640298012) (w 0x18ac2ba857d081a 0x1b3c41b8101044a 0x15fc223847b0422 0xb6014820f0b02)) (q (w 0x160401b8051004d 0x101c013402f841e 0xb7c158403587aa 0xee201bc44b089a) (w 0x22dc23e8037083a 0x101c343810904aa 0x1dc238857d03da 0xbc2ba8021006a))))) (q (q (q (q (w 0x15dc107802d0b0a 0x240088029000e 0x1dd42c240298b02 0x160400485790006) (w 0xf0412f8566805b 0x12cc1a3877b041e 0xc1c2bb80c701c2 0x5f41ba802d0aea)) (q (w 0x161420f801108ee 0x160400485790006 0x8ac2c0402f8052 0xaa01ac02f0052) (w 0xea40d48683041e 0xa42c082730022 0x9a015c035005e 0x83c1ce85c50d0e))) (q (q (w 0x4401585750042 0x1604003857704e6 0x161401780090052 0x8442c24029806a) (w 0xae2bc80090006 0x1604199817f004d 0x83c12f83c0805f 0xe5c06784b30162)) (q (w 0x15dc06380e5014a 0xac2ba8021005e 0xc2c280f90ace 0x160400884770af2) (w 0x9a015c0290012 0x15dc01485810aa2 0xae004802b000e 0xdd42b380e30065)))) (q (q (q (w 0x1614010817d01f2 0x15e401680030aea 0xf6c01485810022 0x15da008c0090056) (w 0xb62be800708e2 0xa40158011050e 0x16f2008c0090b02 0x20da014c28505a6)) (q (w 0x146a015c2170826 0xd7c35e87270a92 0x84382402f81b2 0x88402f85748067) (w 0x16142bf84470422 0xd600485790006 0x15dc00e802b004d 0x40411282ab000e))) (q (q (w 0x111422385f1106e 0x2401a820f0022 0x3420c857a804f 0x4185857f0022) (w 0x3600480270b0a 0x15f411b80290119 0x3407a814f0832 0x161407385750bde)) (q (w 0x15fc01a831b004e 0x18c177400d8022 0x96421b85e3071a 0x9e10782290eee) (w 0x1c7426f83ab0df1 0xa623d8841069a 0x1d6a01ac3070af5 0x13741e282570372)))))))) (q (q (q (q (q (q (w 0xd42bb84e7065e 0xaac01385750052 0x11ec10785f10ca2 0x34008844509a2) (w 0x242bc80030b0a 0x10e1e28278806f 0xe8c1cf8265003d 0x5040fc81b307b2)) (q (w 0x1c140ed856f023a 0x71405280d50172 0x55403b857d049e 0xac0108349080a) (w 0x15d42f888370b42 0xdc0a7820b0a66 0x442bc80030b0a 0x19842f4401f8012))) (q (q (w 0x3cc03c845d08be 0x178c04987a500fa 0x9cc0d4868309e2 0x35c28a402b842e) (w 0x1db41248505097e 0x4c3c780170d72 0x1a0c39d84370bde 0x83c00480070352)) (q (w 0x218c05d866a8027 0x134400a851b0052 0x5ac39088450be2 0x83c004800704e6) (w 0xd74377828e802f 0xb400f403785c6 0x15640df402d8012 0x119c18486f10bda)))) (q (q (q (w 0xb405f85bb0d2a 0x83c1398019006e 0x7c0048007002e 0x660088445001a) (w 0x11c42be853f0f99 0x161400c857b095e 0x4c2ba8021002e 0x1c2bb8011088a)) (q (w 0x4e004800d003e 0x5e23d831d0c09 0xeb41d786410b75 0x185c022803b0526) (w 0x3c06d80170b0a 0x15dc13980110752 0x1c0098151041e 0x66004801f001a))) (q (q (w 0x211400a80b70cd5 0x83c004800702d6 0xac191807c802b 0x15f2015c2730352) (w 0xdd423885bb0bf2 0x12bc01585750e36 0x642bd80150b0a 0x15dc009814f02a2)) (q (w 0x24006801f000e 0x1acc2ba400d8022 0x83c055801b0442 0x442228477025e) (w 0x240018585001a 0x5602e807a8027 0x15dc41484e705a1 0x15d41558029006a))))) (q (q (q (q (w 0x134401386510be2 0x340088445041e 0xc2c2847b0026 0xca009c0090af2) (w 0x1841b48575020a 0x15e400185850026 0x72001c009001a 0x17c408082250556)) (q (w 0xf2009c0ab106e 0x196414d819f0092 0xfcc1d3827500ae 0x37c2be82850072) (w 0xce430b856703d6 0x11dc1d4800f0bce 0x1c10785770636 0x10cc0018009001a))) (q (q (w 0x1aa007c57f0022 0xfcc17880c1016a 0x1eba00cc4af050a 0x15f433385750042) (w 0x3c2bd84af0032 0x83c2bf831b0022 0x3e0018009001a 0x8842ba881106d1)) (q (w 0x1614055801b0026 0x11dc107812f001e 0x340018011088a 0x54288400f8012) (w 0x4e00480070546 0x94020808f09bd 0x94200ac72105ba 0x4c00a80ef0dae)))) (q (q (q (w 0x21140b587210a36 0x4e1398009000e 0x12542ae84ad0e79 0x14a41398009000e) (w 0xad402a40158596 0x198c1e6870d0aaa 0x1c03d884f00f2 0xb7200cc2730012)) (q (w 0x10c0f280170082 0x21140b587210026 0x261398009000e 0x4e0c383e70491) (w 0x157c247842f0f95 0x54165829700f2 0x2600482730032 0x1a942fb825b0d61))) (q (q (w 0x1a62004c0090c1a 0x119c0d685fd097a 0x18419f818b007e 0x4c00480e91186) (w 0xc0078273041e 0xe0088445001a 0x14e2000c0010b49 0xc07b400986ba)) (q (w 0x3e0018614801b 0x17ea008c00302b5 0x241a685070462 0xa941d9870f0546) (w 0x2623d837d0f6a 0x2a435386e502d1 0xc1b2401386b2 0x5e0018082802b)))))) (q (q (q (q (q (w 0x1d200cc0030435 0xc043401b8006 0x7e001808a803b 0x782011c0030045) (w 0xc05340258006 0x7e00f800a8007 0x932000c0010b45 0x36401784010406)) (q (w 0x342bb40278452 0x98403480168053 0xa64188817309ae 0x1c1c15482bd0d02) (w 0x122c37286a70c1e 0xc2c036847b0fc2 0x15f401382290d6e 0x5e2ba80290022))) (q (q (w 0x8a438f860f01a1 0x164400885b1004f 0x5e01480170057 0x5c11486b70025) (w 0xa401585750052 0x5e01281248027 0x1672015c0230971 0xd6431f82c7040a)) (q (w 0xac1bf80110616 0x8c35f84ed0926 0x541df4017802e 0x29400d81db0016) (w 0xa2001c003004a 0x160c2bd8013002e 0x7400f40138af2 0x4e0078012802b)))) (q (q (q (w 0x8c00440178cca 0x168a004c00d04d2 0x1664011800d045a 0x3c00b80130012) (w 0x5e3b4856e8013 0xa94151863f01d5 0x76009837d08f6 0x199400e80230571)) (q (w 0x342c180130636 0x10f2004c00f0012 0xdf43f786cf0cfa 0x16da00ec40708f6) (w 0x3400e80110b3e 0x2600780090026 0x110a00ec00f0b69 0x740048013001a))) (q (q (w 0x442be40098012 0x7618380088027 0x9a00bc085002d 0x4c2bb80090752) (w 0xc2ba4013801a 0x15e400680170026 0x31402582f88007 0x4ac00a800b009e)) (q (w 0x5e4018814d0032 0x1c1406981db015e 0xe5c070801b019e 0x4c2ba8021014a) (w 0x15e42c08003002e 0x160a001c009001a 0xa2001c003001e 0x2620880a906c6))))) (q (q (q (w 0xc005c0070051 0x1632001c00f0b06 0x109410282130902 0x54c41b800d084e) (w 0xc22286230152 0x84c40640138022 0x17042138425040a 0x2a40a988370012)) (q (w 0x4c114857d080e 0x202009c0110006 0x2a40a982050426 0x34203859b0346) (w 0x4400184930b52 0x109c2128826802b 0x54c41b857706a2 0x101c004801d0152))) (q (w 0xc00980150afa 0x3c2c1800b0022 0xc00285788007 0x60068000800b) (w 0x2002c0050b05 0x160c0018005000e 0x1e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  intro h12 h28 h32 h36 h44 h52 h58 h59 h62 h64 h76 h79 h100 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2714885 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1501 32),(R Z2697 u100 100),(R u1 Z3 1)⟩,⟨Z479,Z1808,(R u57 Z3117 57),Z479⟩,⟨Z923,(R u57 Z2067 57),Z3501,Z923⟩,⟨(R u85 Z1171 85),Z2394,(R (R Z3936 u12 12) u76 76),(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1553,Z2812,(R u65 Z70 65)⟩,⟨(R u79 Z555 79),(R u37 Z1906 37),(R (R Z3258 u123 123) u125 125),(R u79 Z555 79)⟩,⟨Z970,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3613,Z970⟩,⟨Z1220,(R u79 Z2424 79),Z4117,Z1220⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1608 32),(R Z2855 u117 117),(R u36 Z160 36)⟩,⟨Z720,(R u37 Z1961 37),Z3322,Z720⟩,⟨Z1017,(R u37 Z2287 37),Z3754,Z1017⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2485,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z401,Z1732,(R u57 Z2925 57),Z401⟩,⟨(R u79 Z807 79),Z2019,Z3430,(R u79 Z807 79)⟩,⟨(R u85 Z1108 85),(R u62 Z2345 62),Z3854,(R u85 Z1108 85)⟩,⟨Z1422,(R (R (R Z2615 u52 52) u59 59) u179 179),Z1422,Z1422⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u62 Z1510 62),Z2765,(R u65 Z19 65)⟩,⟨Z492,(R u36 Z1819 36),(R u62 Z3178 62),Z492⟩,⟨Z942,(R u57 Z2080 57),Z3517,Z942⟩,⟨(R u32 Z1191 32),(R Z2407 u15 15),Z3951,(R u32 Z1191 32)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1560 32),Z2823,(R u1 Z102 1)⟩,⟨(R (R Z639 u5 5) u15 15),(R u37 Z1911 37),(R (R Z3263 u123 123) u125 125),(R (R Z639 u5 5) u15 15)⟩,⟨(R Z983 u81 81),(R (R Z2217 u105 105) u123 123),Z3641,(R Z983 u81 81)⟩,⟨(R u57 Z1239 57),Z2435,Z4125,(R u57 Z1239 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2875,(R (R Z191 u76 76) u100 100)⟩,⟨(R u79 Z763 79),(R u37 Z1972 37),Z3327,(R u79 Z763 79)⟩,⟨(R u21 Z1050 21),Z2329,Z3769,(R u21 Z1050 21)⟩,⟨Z1352,Z2541,Z1352,Z1352⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1760 u97 97) u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z408 1)⟩,⟨Z894,(R u36 Z2028 36),Z3469,Z894⟩,⟨Z1128,(R u62 Z2349 62),Z3907,Z1128⟩,⟨(R (R Z1445 u76 76) u96 96),Z2639,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1514 32),(R u62 Z2770 62),(R u1 Z39 1)⟩,⟨Z512,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z512⟩,⟨Z946,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3524,Z946⟩,⟨(R u32 Z1197 32),(R u79 Z2412 79),Z4056,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1579 u15 15),(R Z2832 u53 53),(R u65 Z126 65)⟩,⟨(R u79 Z648 79),(R u101 Z1935 101),Z3307,(R u79 Z648 79)⟩,⟨Z990,(R (R Z2222 u105 105) u123 123),Z3665,Z990⟩,⟨(R u57 Z1251 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4133,(R u57 Z1251 57)⟩⟩,⟨⟨Z291,Z1712,(R (R (R Z2885 u52 52) u64 64) u184 184),Z291⟩,⟨(R u79 Z774 79),(R u101 Z1987 101),Z3415,(R u79 Z774 79)⟩,⟨(R u21 Z1077 21),(R u62 Z2335 62),Z3811,(R u21 Z1077 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z417 1),(R u36 Z1772 36),(R u122 (R u121 Z2980 121) 122),(R u1 Z417 1)⟩,⟨Z899,Z2045,Z3475,Z899⟩,⟨(R u21 Z1140 21),Z2370,(R (R Z3922 u12 12) u76 76),(R u21 Z1140 21)⟩,⟨(R u21 Z1458 21),(R (R Z2646 u113 113) u123 123),(R u21 Z1458 21),(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u62 Z1519 62),(R (R Z2803 u117 117) u126 126),(R u65 Z62 65)⟩,⟨(R (R Z534 u12 12) u15 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z534 u12 12) u15 15)⟩,⟨(R Z959 u17 17),(R Z2165 u105 105),Z3557,(R Z959 u17 17)⟩,⟨(R u32 Z1202 32),Z2416,Z4062,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z130 65),(R u79 Z1596 79),Z2840,(R u65 Z130 65)⟩,⟨Z684,(R u101 Z1941 101),Z3318,Z684⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R Z2274 u76 76) u100 100),Z3690,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1296,Z2467,Z4147,Z1296⟩⟩,⟨⟨(R Z349 u69 69),(R u36 Z1727 36),Z2910,(R Z349 u69 69)⟩,⟨(R u32 Z793 32),(R u101 Z2000 101),Z3424,(R u32 Z793 32)⟩,⟨(R u21 Z1083 21),(R u62 Z2341 62),Z3820,(R u21 Z1083 21)⟩,⟨(R (R Z1389 u89 89) u123 123),(R Z2590 u113 113),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨Z466,Z1782,(R Z3103 u123 123),Z466⟩,⟨(R Z904 u17 17),Z2052,Z3493,(R Z904 u17 17)⟩,⟨(R u85 Z1167 85),Z2385,(R (R Z3930 u12 12) u76 76),(R u85 Z1167 85)⟩,⟨(R u85 Z1481 85),Z2680,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1503 32),(R Z2698 u100 100),(R u1 Z5 1)⟩,⟨(R Z480 u12 12),Z1811,(R u57 Z3118 57),(R Z480 u12 12)⟩,⟨Z926,(R u57 Z2070 57),Z3503,Z926⟩,⟨Z1180,Z2399,(R (R Z3937 u12 12) u76 76),Z1180⟩⟩,⟨⟨Z87,(R u32 Z1554 32),Z2813,Z87⟩,⟨(R u79 Z556 79),(R u37 Z1907 37),(R (R Z3259 u123 123) u125 125),(R u79 Z556 79)⟩,⟨Z971,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3632,Z971⟩,⟨Z1221,(R u79 Z2426 79),Z4121,Z1221⟩⟩,⟨⟨(R Z162 u12 12),(R u32 Z1609 32),(R Z2856 u117 117),(R Z162 u12 12)⟩,⟨Z721,(R u37 Z1969 37),Z3323,Z721⟩,⟨Z1038,(R u37 Z2290 37),Z3755,Z1038⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2487,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z403,(R Z1737 u33 33),(R u57 Z2926 57),Z403⟩,⟨(R u79 Z812 79),(R u36 Z2022 36),Z3443,(R u79 Z812 79)⟩,⟨(R u85 Z1110 85),(R u62 Z2346 62),Z3866,(R u85 Z1110 85)⟩,⟨Z1424,(R (R (R Z2616 u52 52) u59 59) u179 179),Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 Z1511 32),Z2766,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z502,(R u36 Z1822 36),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z502⟩,⟨Z943,Z2117,Z3519,Z943⟩,⟨(R u32 Z1193 32),(R Z2408 u15 15),Z3958,(R u32 Z1193 32)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1562 32),Z2824,(R u1 Z103 1)⟩,⟨(R (R Z640 u5 5) u15 15),(R u37 Z1913 37),Z3295,(R (R Z640 u5 5) u15 15)⟩,⟨(R Z985 u81 81),(R Z2218 u105 105),Z3644,(R Z985 u81 81)⟩,⟨(R u57 Z1242 57),Z2439,Z4126,(R u57 Z1242 57)⟩⟩,⟨⟨Z287,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R Z2880 u52 52) u64 64) u184 184),Z287⟩,⟨(R u79 Z764 79),(R u37 Z1974 37),Z3328,(R u79 Z764 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2330,Z3773,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1355,Z2548,Z1355,Z1355⟩⟩,⟨⟨(R u1 Z411 1),Z1765,(R u122 (R u121 Z2974 121) 122),(R u1 Z411 1)⟩,⟨Z896,(R u36 Z2029 36),Z3470,Z896⟩,⟨(R u21 Z1130 21),Z2351,Z3908,(R u21 Z1130 21)⟩,⟨(R (R Z1446 u76 76) u96 96),(R (R Z2641 u113 113) u123 123),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u62 (R u32 Z1515 32) 62),(R u62 Z2771 62),(R u1 Z43 1)⟩,⟨Z528,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3211,Z528⟩,⟨Z954,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3525,Z954⟩,⟨(R u32 Z1199 32),Z2413,Z4057,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z127 65),(R u79 Z1591 79),Z2837,(R u65 Z127 65)⟩,⟨Z671,(R u101 Z1936 101),(R (R Z3312 u96 96) u126 126),Z671⟩,⟨Z992,Z2250,Z3668,Z992⟩,⟨(R u57 Z1254 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4134,(R u57 Z1254 57)⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z1723 36),Z2906,(R u79 Z331 79)⟩,⟨(R u79 Z775 79),(R u101 Z1995 101),Z3417,(R u79 Z775 79)⟩,⟨(R u21 Z1078 21),Z2336,Z3813,(R u21 Z1078 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2563 u52 52) u58 58) u178 178),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z420 1),(R u36 Z1773 36),(R u122 (R u121 Z2981 121) 122),(R u1 Z420 1)⟩,⟨Z900,Z2046,Z3488,Z900⟩,⟨(R u21 Z1142 21),Z2373,(R (R Z3923 u12 12) u76 76),(R u21 Z1142 21)⟩,⟨(R u21 Z1462 21),Z2674,(R u21 Z1462 21),(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1532,(R (R Z2804 u117 117) u126 126),(R u65 Z65 65)⟩,⟨(R u79 Z550 79),(R u101 Z1889 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 Z550 79)⟩,⟨(R Z962 u17 17),Z2170,Z3559,(R Z962 u17 17)⟩,⟨Z1205,(R u79 Z2417 79),Z4114,Z1205⟩⟩,⟨⟨Z141,Z1597,Z2841,Z141⟩,⟨Z690,Z1957,Z3319,Z690⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R Z2275 u76 76) u100 100),Z3694,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1305,Z2482,Z1305,Z1305⟩⟩,⟨⟨Z370,(R u36 Z1728 36),Z2911,Z370⟩,⟨(R u32 Z797 32),Z2011,Z3425,(R u32 Z797 32)⟩,⟨(R u21 Z1085 21),Z2342,Z3823,(R u21 Z1085 21)⟩,⟨(R (R Z1390 u89 89) u123 123),Z2594,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨Z469,Z1784,(R u62 (R u57 Z3106 57) 62),Z469⟩,⟨(R Z906 u17 17),Z2053,Z3495,(R Z906 u17 17)⟩,⟨(R u85 Z1168 85),Z2387,(R (R Z3931 u12 12) u76 76),(R u85 Z1168 85)⟩,⟨(R u85 Z1487 85),Z2682,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u62 (R u32 Z1504 32) 62),Z2753,(R u1 Z9 1)⟩,⟨(R Z481 u12 12),(R (R Z1813 u97 97) u100 100),(R u62 Z3166 62),(R Z481 u12 12)⟩,⟨Z936,(R u57 Z2074 57),Z3505,Z936⟩,⟨Z1182,(R Z2404 u15 15),(R (R Z3939 u12 12) u76 76),Z1182⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1557 32),Z2814,(R u1 Z90 1)⟩,⟨(R u79 Z557 79),(R u37 Z1908 37),(R (R Z3260 u123 123) u125 125),(R u79 Z557 79)⟩,⟨Z980,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3635,Z980⟩,⟨Z1224,(R u79 Z2427 79),Z4123,Z1224⟩⟩,⟨⟨Z173,(R u32 Z1614 32),Z2859,Z173⟩,⟨Z723,(R u37 Z1970 37),Z3325,Z723⟩,⟨(R u21 Z1044 21),(R Z2299 u173 173),Z3756,(R u21 Z1044 21)⟩,⟨(R Z1335 u89 89),(R u57 Z2490 57),(R Z1335 u89 89),(R Z1335 u89 89)⟩⟩,⟨⟨Z404,Z1755,(R u57 Z2927 57),Z404⟩,⟨Z818,(R u36 Z2023 36),Z3447,Z818⟩,⟨(R u85 Z1111 85),Z2347,Z3868,(R u85 Z1111 85)⟩,⟨Z1429,(R (R (R Z2618 u52 52) u59 59) u179 179),Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1512 32),(R u62 Z2767 62),(R u1 Z37 1)⟩,⟨Z503,(R u36 Z1831 36),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z503⟩,⟨Z944,Z2124,Z3521,Z944⟩,⟨Z1194,Z2409,Z4054,Z1194⟩⟩,⟨⟨(R u1 Z104 1),Z1566,(R Z2829 u53 53),(R u1 Z104 1)⟩,⟨(R u79 Z645 79),(R u101 Z1932 101),Z3296,(R u79 Z645 79)⟩,⟨(R Z988 u81 81),(R (R Z2219 u105 105) u123 123),Z3661,(R Z988 u81 81)⟩,⟨(R u57 Z1245 57),Z2444,Z4129,(R u57 Z1245 57)⟩⟩,⟨⟨Z288,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R Z2881 u52 52) u64 64) u184 184),Z288⟩,⟨(R u79 Z772 79),(R Z1983 u167 167),Z3352,(R u79 Z772 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u62 Z2332 62),Z3774,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1358,Z2551,Z1358,Z1358⟩⟩,⟨⟨(R u1 Z414 1),(R u36 Z1770 36),(R u122 (R u121 Z2975 121) 122),(R u1 Z414 1)⟩,⟨Z897,(R u36 Z2030 36),Z3471,Z897⟩,⟨(R u21 Z1131 21),Z2359,Z3915,(R u21 Z1131 21)⟩,⟨(R u21 Z1449 21),(R (R Z2642 u113 113) u123 123),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u62 (R u32 Z1516 32) 62),(R Z2776 u53 53),(R u1 Z44 1)⟩,⟨Z532,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3227,Z532⟩,⟨Z956,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3547,Z956⟩,⟨(R u32 Z1200 32),Z2414,Z4058,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z128 65),Z1592,Z2838,(R u65 Z128 65)⟩,⟨Z677,(R u101 Z1938 101),(R (R Z3316 u96 96) u126 126),Z677⟩,⟨Z995,Z2255,Z3670,Z995⟩,⟨(R Z1256 u17 17),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4138,(R Z1256 u17 17)⟩⟩,⟨⟨(R u79 Z334 79),(R u36 Z1724 36),Z2907,(R u79 Z334 79)⟩,⟨Z777,(R u101 Z1996 101),Z3418,Z777⟩,⟨(R u21 Z1080 21),(R u62 Z2339 62),Z3816,(R u21 Z1080 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u36 Z1774 36),(R u122 (R u121 Z2982 121) 122),(R (R Z455 u89 89) u105 105)⟩,⟨Z901,Z2047,Z3489,Z901⟩,⟨(R u21 Z1144 21),Z2382,(R (R Z3924 u12 12) u76 76),(R u21 Z1144 21)⟩,⟨(R Z1470 u157 157),Z2677,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1543,Z2806,(R u65 Z66 65)⟩,⟨(R u79 Z551 79),(R u101 Z1895 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z551 79)⟩,⟨Z967,Z2188,Z3610,Z967⟩,⟨Z1215,(R u79 Z2418 79),Z4115,Z1215⟩⟩,⟨⟨(R u36 Z148 36),(R u79 Z1598 79),Z2849,(R u36 Z148 36)⟩,⟨Z718,(R u37 Z1959 37),Z3320,Z718⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z2278 37),Z3742,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2483,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z385,Z1729,(R u57 Z2923 57),Z385⟩,⟨(R (R Z799 u12 12) u15 15),(R u36 Z2016 36),Z3427,(R (R Z799 u12 12) u15 15)⟩,⟨(R u85 Z1106 85),(R u62 Z2343 62),Z3824,(R u85 Z1106 85)⟩,⟨(R (R Z1391 u89 89) u123 123),Z2610,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨Z477,Z1785,(R u62 (R u57 Z3111 57) 62),Z477⟩,⟨(R Z908 u17 17),Z2057,Z3496,(R Z908 u17 17)⟩,⟨(R u85 Z1169 85),Z2388,(R (R Z3932 u12 12) u76 76),(R u85 Z1169 85)⟩,⟨(R (R Z1496 u89 89) u125 125),Z2686,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u62 Z1507 62),(R u62 Z2764 62),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z491,(R (R Z1814 u97 97) u100 100),(R u62 Z3168 62),Z491⟩,⟨Z941,(R u57 Z2076 57),Z3506,Z941⟩,⟨(R u32 Z1187 32),(R Z2406 u15 15),Z3950,(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1558 32),Z2815,(R u1 Z92 1)⟩,⟨Z558,(R u37 Z1910 37),(R Z3261 u125 125),Z558⟩,⟨Z982,Z2205,Z3639,Z982⟩,⟨Z1227,(R u79 Z2428 79),Z4124,Z1227⟩⟩,⟨⟨Z179,(R u32 Z1620 32),Z2863,Z179⟩,⟨(R u79 Z757 79),(R u37 Z1971 37),Z3326,(R u79 Z757 79)⟩,⟨(R u21 Z1046 21),(R (R Z2325 u105 105) u125 125),Z3765,(R u21 Z1046 21)⟩,⟨Z1341,(R (R (R Z2511 u17 17) u33 33) u53 53),Z1341,Z1341⟩⟩,⟨⟨Z405,Z1756,(R u57 Z2928 57),Z405⟩,⟨Z883,Z2025,Z3449,Z883⟩,⟨(R u85 Z1112 85),(R u62 Z2348 62),(R (R Z3895 u12 12) u76 76),(R u85 Z1112 85)⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u62 (R u32 Z1513 32) 62),(R u62 Z2768 62),(R u1 Z38 1)⟩,⟨Z504,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z504⟩,⟨Z945,Z2135,Z3522,Z945⟩,⟨Z1195,Z2411,Z4055,Z1195⟩⟩,⟨⟨(R u65 Z115 65),Z1571,(R Z2830 u53 53),(R u65 Z115 65)⟩,⟨(R u79 Z647 79),(R u101 Z1934 101),Z3298,(R u79 Z647 79)⟩,⟨Z989,(R (R Z2220 u105 105) u123 123),Z3663,Z989⟩,⟨(R u57 Z1248 57),Z2450,Z4132,(R u57 Z1248 57)⟩⟩,⟨⟨Z290,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2884 u52 52) u64 64) u184 184),Z290⟩,⟨(R u79 Z773 79),(R u101 Z1985 101),Z3412,(R u79 Z773 79)⟩,⟨Z1076,Z2333,Z3810,Z1076⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2560,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u1 Z415 1),(R u36 Z1771 36),(R u122 (R u121 Z2976 121) 122),(R u1 Z415 1)⟩,⟨Z898,Z2035,Z3473,Z898⟩,⟨(R u21 Z1133 21),Z2362,(R (R Z3918 u12 12) u76 76),(R u21 Z1133 21)⟩,⟨(R u21 Z1452 21),(R (R Z2644 u113 113) u123 123),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u62 Z1518 62),Z2792,(R u1 Z45 1)⟩,⟨(R (R Z533 u12 12) u15 15),(R u37 Z1873 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z533 u12 12) u15 15)⟩,⟨(R Z957 u17 17),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3551,(R Z957 u17 17)⟩,⟨Z1201,(R u79 Z2415 79),Z4061,Z1201⟩⟩,⟨⟨(R u65 Z129 65),(R u79 Z1595 79),Z2839,(R u65 Z129 65)⟩,⟨Z683,(R u101 Z1939 101),Z3317,Z683⟩,⟨Z1001,(R (R Z2273 u76 76) u100 100),Z3689,Z1001⟩,⟨Z1288,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4145,Z1288⟩⟩,⟨⟨(R u79 Z335 79),(R u36 Z1726 36),Z2909,(R u79 Z335 79)⟩,⟨(R u32 Z791 32),(R u101 Z1997 101),Z3420,(R u32 Z791 32)⟩,⟨(R u21 Z1081 21),Z2340,Z3817,(R u21 Z1081 21)⟩,⟨Z1375,(R (R (R Z2567 u52 52) u58 58) u178 178),Z1375,Z1375⟩⟩,⟨⟨Z459,(R u36 Z1775 36),Z3052,Z459⟩,⟨Z903,Z2051,Z3491,Z903⟩,⟨(R u85 Z1166 85),Z2383,(R (R Z3929 u12 12) u76 76),(R u85 Z1166 85)⟩,⟨(R u85 Z1475 85),Z2678,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1548 u96 96) u126 126),Z2811,(R u65 Z68 65)⟩,⟨Z554,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3246,Z554⟩,⟨Z969,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3611,Z969⟩,⟨Z1218,(R u79 Z2421 79),Z4116,Z1218⟩⟩,⟨⟨(R u36 Z151 36),(R u79 Z1599 79),Z2850,(R u36 Z151 36)⟩,⟨Z719,(R u37 Z1960 37),Z3321,Z719⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z2284 37),Z3752,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2484,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z400,Z1730,(R u57 Z2924 57),Z400⟩,⟨(R u79 Z805 79),(R u36 Z2017 36),Z3428,(R u79 Z805 79)⟩,⟨(R u85 Z1107 85),Z2344,Z3825,(R u85 Z1107 85)⟩,⟨(R (R Z1393 u89 89) u123 123),Z2613,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z478,(R Z1791 u33 33),(R u62 (R u57 Z3112 57) 62),Z478⟩,⟨Z922,(R Z2058 u100 100),Z3500,Z922⟩,⟨(R u85 Z1170 85),Z2390,(R (R Z3933 u12 12) u76 76),(R u85 Z1170 85)⟩,⟨Z1500,Z2691,Z1500,Z1500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
