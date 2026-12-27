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
private def s2751072 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040452239) (lf 69825364451415) (lf 3342703)) (node (lf 112711552966797) (lf 401441) (lf 128108608413863) (lf 136350717116456)) (node (lf 14564139169) (lf 5436448837) (lf 141303419314353) (lf 15033262176)) (node (lf 30239321546759) (lf 50583239802900) (lf 3195157) (lf 30239321546759))) (node (node (lf 1409359877) (lf 797232803100295312) (lf 14967070935) (lf 15771762704)) (node (lf 1204243) (lf 55531042086981) (lf 1080992019110461608) (lf 13087719478)) (node (lf 8117288054694580748428) (lf 7449747535) (lf 2039989) (lf 16644923512)) (node (lf 1384489) (lf 118761685827734) (lf 3195173) (lf 1384489))) (node (node (lf 2617434119) (lf 855785096552431766) (lf 123710025179297) (lf 16644276344)) (node (lf 10537312389) (lf 98531217821735768159698950) (lf 13429734148749317144652) (lf 15033983072)) (node (lf 10805813393) (lf 8781650092566125265038) (lf 8188166236) (lf 10805813393)) (node (lf 128104447385737) (lf 4501428942933745877018) (lf 3277107) (lf 128104447385737))) (node (node (lf 2751537157) (lf 4228309039) (lf 59930162520133) (lf 1925283)) (node (lf 14429642899) (lf 630851) (lf 132507192058063) (lf 126458065109076)) (node (lf 55528088969221) (lf 132505178595473) (lf 141303956250849) (lf 55528088969221)) (node (lf 11879686309) (lf 121510733455517) (lf 3211615) (lf 11879686309)))) (node (node (node (lf 548883) (lf 62125695688721) (lf 12913288357932668993614) (lf 10470162448)) (node (lf 13892706439) (lf 581699) (lf 1071984270166769830) (lf 1597620)) (node (lf 972878685320429716) (lf 7315497029) (lf 9445818464107209818288) (lf 139653010145376)) (node (lf 88859811084653856798556166) (lf 990910679573102740) (lf 3326229) (lf 88859811084653856798556166))) (node (node (lf 4630683653) (lf 1378131176212152338) (lf 17114587351) (lf 1474716)) (node (lf 5570207763) (lf 125908377182341) (lf 1925227) (lf 125356540198966)) (node (lf 12819062927) (lf 7449862223) (lf 2039929) (lf 139654083887216)) (node (lf 26940786647049) (lf 136904298930391) (lf 3326245) (lf 26940786647049))) (node (node (lf 10134560903) (lf 104465886920854) (lf 123709890896033) (lf 1474723)) (node (lf 14295408773) (lf 963883583311200390) (lf 1957999) (lf 1925187)) (node (lf 15100813457) (lf 62128917192783) (lf 69827176546398) (lf 15100813457)) (node (lf 6789194545579406164104) (lf 122060556427418) (lf 3293509) (lf 6789194545579406164104))) (node (node (lf 92918464454791) (lf 1432213954964668462) (lf 55531914428452) (lf 12080971816)) (node (lf 12282159239) (lf 12175328519692063703106) (lf 140203773452463) (lf 136353669906516)) (node (lf 95119098552453) (lf 132506252353681) (lf 3162371) (lf 95119098552453)) (node (lf 1433647) (lf 121510330736797) (lf 3318163) (lf 1433647)))) (node (node (node (lf 1597573) (lf 7583703057) (lf 15101321435) (lf 100065222246416)) (node (lf 97316511015049) (lf 1630403) (lf 132506789404901) (lf 15302295652)) (node (lf 10537361555) (lf 15906513101) (lf 1007699) (lf 131956697071716)) (node (lf 100616656707719) (lf 51682885648406) (lf 3293463) (lf 100616656707719))) (node (node (lf 11074084997) (lf 34638307680279) (lf 53332690051105) (lf 14228357204)) (node (lf 84672462880915) (lf 1630279) (lf 1007723) (lf 131953610063926)) (node (lf 999903581619568790) (lf 14966989007) (lf 1153058409375531192) (lf 999903581619568790)) (node (lf 26391030824968) (lf 16711885013) (lf 3309863) (lf 26391030824968))) (node (node (lf 13355835527) (lf 16711622839) (lf 8302034753247350751392) (lf 14227767331)) (node (lf 7822230220957683957892) (lf 5436399625) (lf 69826572574799) (lf 16107724912)) (node (lf 15100813457) (lf 53331750395921) (lf 140754603065566) (lf 15100813457)) (node (lf 163834346455074) (lf 6241869909) (lf 3195211) (lf 163834346455074))) (node (node (lf 11342520453) (lf 12819292335) (lf 56631493189671) (lf 116559507521576)) (node (lf 14429642899) (lf 1925325) (lf 1974385) (lf 126458199326806)) (node (lf 99517413499013) (lf 5839167571) (lf 3252619) (lf 99517413499013)) (node (lf 4228243495) (lf 995415378645057692) (lf 3342691) (lf 4228243495)))) (node (node (node (lf 1335443) (lf 97318390276241) (lf 140202833862863) (lf 117657408552976)) (node (lf 7674566190327676371080) (lf 5167947781) (lf 136904835915945) (lf 16107602032)) (node (lf 981886983818403986) (lf 15906480269) (lf 679987) (lf 136354877866086)) (node (lf 6715398561535624495238) (lf 122609976533143) (lf 3244321) (lf 6715398561535624495238))) (node (node (lf 1105927) (lf 34088551858198) (lf 53332622934048) (lf 15436316774)) (node (lf 12147925139) (lf 5839052807) (lf 7584194661) (lf 14228676692)) (node (lf 1318945) (lf 16040714439) (lf 8255283293) (lf 1318945)) (node (lf 128104984289447) (lf 6376104027) (lf 3244331) (lf 128104984289447))) (node (node (lf 7305658333200028598407) (lf 1116994424628740264) (lf 9445746396616225063072) (lf 15301640227)) (node (lf 1252030384766599174) (lf 4698177544) (lf 110620845065368920025317422) (lf 17047249022)) (node (lf 811043) (lf 62128917192721) (lf 140203706269886) (lf 811043)) (node (lf 1433763) (lf 6241820749) (lf 3178833) (lf 1433763))) (node (node (lf 95118293082253) (lf 1144019321196298414) (lf 56631426072614) (lf 126455112319016)) (node (lf 118209782145159) (lf 1794243) (lf 62129789829168) (lf 136353804124246)) (node (lf 1368103) (lf 5839151123) (lf 3350935) (lf 1368103)) (node (lf 12819243183) (lf 69825498701915) (lf 3211631) (lf 12819243183))))) (node (node (node (node (lf 155653) (lf 1450033) (lf 69825364418639) (lf 3252619)) (node (lf 9731956871) (lf 4161142816) (lf 131407143297191) (lf 139649252048936)) (node (lf 14564139145) (lf 6241787981) (lf 9445818464107210014928) (lf 15772418144)) (node (lf 56628540153895) (lf 46734747664404) (lf 3227925) (lf 56628540153895))) (node (node (lf 2483101701) (lf 1080961229026328744) (lf 17114587355) (lf 136349106503696)) (node (lf 1543675923) (lf 46734412128261) (lf 1117020816129425576) (lf 116560447045686)) (node (lf 990879889489084564) (lf 6375989319) (lf 1876181) (lf 17046683755)) (node (lf 26940786663461) (lf 122060220711062) (lf 3227941) (lf 26940786663461))) (node (node (lf 4764917767) (lf 104465954168998) (lf 123709890961617) (lf 17046929534)) (node (lf 12147990677) (lf 127008023109831) (lf 132507057823917) (lf 15301640259)) (node (lf 15100813469) (lf 1712209) (lf 2089087) (lf 15100813469)) (node (lf 101716705222793) (lf 14967087323) (lf 3277119) (lf 101716705222793))) (node (node (lf 2751602697) (lf 8523341879) (lf 59930162520101) (lf 16107462768)) (node (lf 1237127) (lf 745549) (lf 132507192058031) (lf 14227955796)) (node (lf 1315073083908046852) (lf 132506252353741) (lf 141304291852528) (lf 1315073083908046852)) (node (lf 15906250925) (lf 123709890928845) (lf 3244383) (lf 15906250925)))) (node (node (node (lf 9518817198302440767492) (lf 3288670225) (lf 12913288357382577635406) (lf 10939924496)) (node (lf 927837190414786694) (lf 680003) (lf 127558852591782) (lf 14228553812)) (node (lf 972878685320429704) (lf 7315628109) (lf 9445818464106941382832) (lf 126459138850916)) (node (lf 88859811120685952352403462) (lf 1761367) (lf 3211543) (lf 88859811120685952352403462))) (node (node (lf 4630814725) (lf 12416622757) (lf 17114587343) (lf 12215091254)) (node (lf 3422740499) (lf 1026937276964839618) (lf 893035) (lf 126456051843126)) (node (lf 14966546575) (lf 7449731087) (lf 17249018041) (lf 139654620758136)) (node (lf 26391030841380) (lf 15101272279) (lf 3211559) (lf 26391030841380))) (node (node (lf 11208302727) (lf 101717107974313) (lf 141302345441489) (lf 12215148598)) (node (lf 14295670933) (lf 1035941177349128326) (lf 69826572574823) (lf 1597547)) (node (lf 10805813393) (lf 53331750412305) (lf 69827176546366) (lf 10805813393)) (node (lf 8560118005452542083208) (lf 1810525) (lf 3211591) (lf 8560118005452542083208))) (node (node (lf 11342520455) (lf 12819325111) (lf 59380406452260) (lf 100066832859176)) (node (lf 14429642887) (lf 1695949) (lf 8855513644349823500462) (lf 139652204838996)) (node (lf 125905692598437) (lf 1080987069898670284) (lf 3187075) (lf 125905692598437)) (node (lf 3288719399) (lf 1008927827197329612) (lf 3162467) (lf 3288719399)))) (node (node (node (lf 1204359) (lf 97318524493969) (lf 123710025162959) (lf 9664225296)) (node (lf 114908697059465) (lf 1613893) (lf 136904835916005) (lf 15436513382)) (node (lf 12550643867) (lf 14027432077) (lf 1007667) (lf 136354743648356)) (node (lf 127005875314855) (lf 47834259308566) (lf 3326231) (lf 127005875314855))) (node (node (lf 13221568645) (lf 30239992635415) (lf 53332689952801) (lf 14362574934)) (node (lf 1220629) (lf 5839118407) (lf 1941739) (lf 136351656640566)) (node (lf 999903581619568782) (lf 16040730831) (lf 1040507) (lf 999903581619568782)) (node (lf 97318121824421) (lf 16711950553) (lf 3326247) (lf 97318121824421))) (node (node (lf 11208417415) (lf 12416622761) (lf 9445746397716005191840) (lf 14228414548)) (node (lf 1237015) (lf 5436383241) (lf 69826572574767) (lf 16643981379)) (node (lf 303139) (lf 7584096337) (lf 140754603065534) (lf 303139)) (node (lf 1433773) (lf 53332555767885) (lf 3244363) (lf 1433773))) (node (node (lf 11342585993) (lf 140200551833775) (lf 61029808136231) (lf 117659019165736)) (node (lf 118209782145171) (lf 1695939) (lf 62129856946257) (lf 14362173526)) (node (lf 6641602578041397330052) (lf 6107603027) (lf 3293443) (lf 6641602578041397330052)) (node (lf 7449468967) (lf 1008927826794610844) (lf 3178861) (lf 7449468967)))) (node (node (node (lf 1597587) (lf 132503030833321) (lf 15101321423) (lf 123154966773776)) (node (lf 7674638256168252850316) (lf 6778691653) (lf 136905372803301) (lf 16644472952)) (node (lf 86322065875085) (lf 1695823) (lf 67076786634802) (lf 16107044971)) (node (lf 8486322024707362447522) (lf 122060287959238) (lf 3293473) (lf 8486322024707362447522))) (node (node (lf 1543577607) (lf 30239925518358) (lf 53332622835744) (lf 1278059)) (node (lf 14295408787) (lf 6912794631) (lf 62129722662989) (lf 14362001475)) (node (lf 6509830161) (lf 13893165199) (lf 1007725) (lf 6509830161)) (node (lf 101716705222821) (lf 8255152219) (lf 3260715) (lf 101716705222821))) (node (node (lf 1122313) (lf 12819325083) (lf 6913040483) (lf 15302156388)) (node (lf 1252047976952643590) (lf 5369282568) (lf 110621361578709332567638062) (lf 117661971955796)) (node (lf 1351843) (lf 101553901350691461298487312) (lf 141304358969585) (lf 1351843)) (node (lf 1925295) (lf 12839366271999406669900) (lf 3211601) (lf 1925295))) (node (node (lf 112710479126669) (lf 516145) (lf 60480052314150) (lf 11275165736)) (node (lf 12416360585) (lf 1925339) (lf 62129789599792) (lf 139652339056726)) (node (lf 30239724216359) (lf 1744981) (lf 3178761) (lf 30239724216359)) (node (lf 12819226791) (lf 53332690001999) (lf 3244399) (lf 12819226791))))) (node (node (node (node (lf 548869) (lf 3288719401) (lf 12913153249393756520526) (lf 3187075)) (node (lf 11745239183) (lf 1597507) (lf 130857454854342) (lf 12215287862)) (node (lf 828750302433935496) (lf 7315529805) (lf 9445818464107210014896) (lf 131956428636256)) (node (lf 56628540203047) (lf 50583239688212) (lf 3277077) (lf 56628540203047))) (node (node (lf 4630585349) (lf 1080961229026328720) (lf 140202699579599) (lf 1335452)) (node (lf 1812111379) (lf 55531042021381) (lf 1117024664621465768) (lf 117659958689846)) (node (lf 990879889489084556) (lf 7449731143) (lf 1876149) (lf 17047576702)) (node (lf 22542605918217) (lf 123709622509781) (lf 3260709) (lf 22542605918217))) (node (node (lf 4765048839) (lf 104465954168982) (lf 141302345474265) (lf 11275624488)) (node (lf 14295474325) (lf 127007486173319) (lf 1080994218401956012) (lf 15302418532)) (node (lf 1319057) (lf 6510223439) (lf 69827243532351) (lf 1319057)) (node (lf 128105521225897) (lf 14832853147) (lf 3350935) (lf 128105521225897))) (node (node (lf 9740061023700435124228) (lf 8523341871) (lf 59380406698052) (lf 16644333688)) (node (lf 1499287) (lf 647235) (lf 140203907735759) (lf 15772319828)) (node (lf 1315106069256880132) (lf 123709085556881) (lf 141304291852512) (lf 1315106069256880132)) (node (lf 11611185293) (lf 123709890928797) (lf 3277151) (lf 11611185293)))) (node (node (node (lf 1106053) (lf 7583703081) (lf 123710025195735) (lf 92368640737296)) (node (lf 1187857) (lf 811075) (lf 1071984270166769830) (lf 14362771542)) (node (lf 972878685320413320) (lf 14027432133) (lf 9445818463007429755056) (lf 15301697636)) (node (lf 100617059377319) (lf 52232641372183) (lf 3227927) (lf 100617059377319))) (node (node (lf 9463472261) (lf 101167217803412) (lf 1843297) (lf 1278019)) (node (lf 10134659219) (lf 954875284410613892) (lf 909419) (lf 12214689846)) (node (lf 14966841487) (lf 4058707078566841466894) (lf 141303956185305) (lf 14966841487)) (node (lf 22542538801160) (lf 16711885015) (lf 3227943) (lf 22542538801160))) (node (node (lf 13355786375) (lf 12416639157) (lf 141302345441441) (lf 1335363)) (node (lf 99516339626117) (lf 5436399685) (lf 62129856897103) (lf 1925315)) (node (lf 15100813469) (lf 6510223437) (lf 69827176415294) (lf 15100813469)) (node (lf 8560118009301034123400) (lf 53332555817045) (lf 3227975) (lf 8560118009301034123400))) (node (node (lf 9731907717) (lf 140200551866551) (lf 1062977070777794724) (lf 11274838056)) (node (lf 14429905047) (lf 1679555) (lf 9372026984762365821102) (lf 123159664394326)) (node (lf 99517145063557) (lf 1008921229322190992) (lf 3195139) (lf 99517145063557)) (node (lf 4228259887) (lf 1008927827197329564) (lf 3228003) (lf 4228259887)))) (node (node (node (lf 1335431) (lf 132503030849705) (lf 140202833862871) (lf 13087408144)) (node (lf 114909770817673) (lf 5704884293) (lf 128108608659625) (lf 1474667)) (node (lf 14698127515) (lf 15906480325) (lf 811091) (lf 139653278580836)) (node (lf 127004935774343) (lf 51682885550102) (lf 3293467) (lf 127004935774343))) (node (node (lf 11074117765) (lf 34638307581975) (lf 53332555735073) (lf 15033663584)) (node (lf 151734014066692) (lf 6912860231) (lf 1958123) (lf 139650191573046)) (node (lf 999903581619536014) (lf 14027448463) (lf 1007707) (lf 999903581619536014)) (node (lf 101716705222823) (lf 1117015867454570708) (lf 3162411) (lf 101716705222823))) (node (node (lf 13355901063) (lf 16711622837) (lf 9445746397716005126304) (lf 14362632278)) (node (lf 47832446984211) (lf 5369282628) (lf 69826438291535) (lf 16644595832)) (node (lf 319523) (lf 6510223377) (lf 140754602934462) (lf 319523)) (node (lf 1417379) (lf 6510321749) (lf 3293515) (lf 1417379))) (node (node (lf 756683911430455428) (lf 17114325175) (lf 60480052543558) (lf 123156577386536)) (node (lf 12282159239) (lf 1794255) (lf 62129856946225) (lf 15772336214)) (node (lf 8412526040113757855906) (lf 5704933395) (lf 3318163) (lf 8412526040113757855906)) (node (lf 7449600047) (lf 1826911) (lf 3309933) (lf 7449600047)))) (node (node (node (lf 873787397950718084) (lf 132503030833297) (lf 17114603743) (lf 125353990062096)) (node (lf 7674638256168252850312) (lf 5704818693) (lf 132506789388457) (lf 17047126142)) (node (lf 121506572230797) (lf 5436465223) (lf 2040037) (lf 16108052592)) (node (lf 8486285992611741450374) (lf 999917878962077846) (lf 3326241) (lf 8486285992611741450374))) (node (node (lf 2617319431) (lf 34088551759894) (lf 53332488618016) (lf 1925276)) (node (lf 99516339626131) (lf 56630687948871) (lf 7584194637) (lf 14362894422)) (node (lf 158336117121040) (lf 16040845519) (lf 1007709) (lf 158336117121040)) (node (lf 97318121808009) (lf 6376087635) (lf 3309867) (lf 97318121808009))) (node (node (lf 2751537159) (lf 12752216218) (lf 106993846205060452603936802) (lf 15436374118)) (node (lf 1237139) (lf 5369266184) (lf 110621361574202983892762670) (lf 123159530176596)) (node (lf 1368227) (lf 132506252353743) (lf 141304358969569) (lf 1368227)) (node (lf 1925307) (lf 123709890978005) (lf 3260753) (lf 1925307))) (node (node (lf 95118293049477) (lf 516129) (lf 131407277777095) (lf 15771959336)) (node (lf 14563844233) (lf 1053962173398220994) (lf 62129655382064) (lf 125359358771296)) (node (lf 25841275035655) (lf 51132995510293) (lf 3211529) (lf 25841275035655)) (node (lf 11745419407) (lf 69825498701911) (lf 3285391) (lf 11745419407))))) (node (node (node (node (lf 155655) (lf 7583703087) (lf 12913288357932669026382) (lf 3219847)) (node (lf 13892722831) (lf 565315) (lf 130857454854310) (lf 1474627)) (node (lf 972865490509791368) (lf 6241755205) (lf 8892402629997261095088) (lf 136354475212896)) (node (lf 56628540137479) (lf 121510599237829) (lf 3293461) (lf 56628540137479))) (node (node (lf 2483200005) (lf 3691405331) (lf 14967038159) (lf 11275567144)) (node (lf 3422724115) (lf 97926681115943859833552900) (lf 1117024664621449384) (lf 123157516910646)) (node (lf 990879889489035404) (lf 5302181903) (lf 1745077) (lf 136355548954736)) (node (lf 26940786663433) (lf 14564384981) (lf 3309861) (lf 26940786663433))) (node (node (lf 9597689991) (lf 101167352037526) (lf 141302345474257) (lf 1474595)) (node (lf 12147925125) (lf 127008023044231) (lf 1067481769849749676) (lf 15436636262)) (node (lf 1843361) (lf 7583965263) (lf 69826438225983) (lf 1843361)) (node (lf 128104984289417) (lf 14967070875) (lf 3178821) (lf 128104984289417))) (node (node (lf 9731907719) (lf 69823216672815) (lf 59380406698020) (lf 17046986878)) (node (lf 1761431) (lf 745539) (lf 140203907735727) (lf 131955623329876)) (node (lf 99517413531813) (lf 132505178579089) (lf 141303889133792) (lf 99517413531813)) (node (lf 15906218125) (lf 123709890863261) (lf 3293535) (lf 15906218125)))) (node (node (node (lf 1335429) (lf 62125695639569) (lf 140202833862875) (lf 12080775184)) (node (lf 114908697059469) (lf 1614019) (lf 130857387475110) (lf 15033860192)) (node (lf 18924920850) (lf 14832771277) (lf 1007715) (lf 15772450916)) (node (lf 127005338443943) (lf 51682885648454) (lf 3277079) (lf 127005338443943))) (node (node (lf 10000343173) (lf 1499191) (lf 53332690051153) (lf 1597596)) (node (lf 10403094675) (lf 1026932878448541828) (lf 876643) (lf 15772074038)) (node (lf 999887088542466190) (lf 14027448519) (lf 141303956185273) (lf 999887088542466190)) (node (lf 26391030841352) (lf 15101272277) (lf 3260711) (lf 26391030841352))) (node (node (lf 11208351879) (lf 12416639145) (lf 9445746397716005191888) (lf 1597603)) (node (lf 117110136348821) (lf 4765294601) (lf 62129856897071) (lf 16107044931)) (node (lf 123705863938193) (lf 7583965261) (lf 69826371108926) (lf 123705863938193)) (node (lf 8560118009301034107016) (lf 6510321755) (lf 3162443) (lf 8560118009301034107016))) (node (node (lf 92918464454789) (lf 17114325179) (lf 1892455) (lf 13087604776)) (node (lf 12282159251) (lf 1794253) (lf 9372022478413690945710) (lf 125358687682646)) (node (lf 125906229469349) (lf 1080978823360118928) (lf 3227907) (lf 125906229469349)) (node (lf 7449485359) (lf 1008927827197264028) (lf 3309923) (lf 7449485359)))) (node (node (node (lf 1597575) (lf 132503030849681) (lf 15101321431) (lf 116557896908816)) (node (lf 6493974569610265067656) (lf 6778626117) (lf 132506789404841) (lf 1925300)) (node (lf 14698111123) (lf 15906611405) (lf 811059) (lf 15772467302)) (node (lf 127005875298439) (lf 122610110881991) (lf 3211553) (lf 127005875298439))) (node (node (lf 7231862348606289805445) (lf 34088551858214) (lf 53332622934096) (lf 15302099044)) (node (lf 10537312403) (lf 6912925767) (lf 1941613) (lf 14227767363)) (node (lf 999903581216882830) (lf 14966972615) (lf 8523833435) (lf 999903581216882830)) (node (lf 97318121824393) (lf 1794139) (lf 3195179) (lf 97318121824393))) (node (node (lf 13356032135) (lf 16711622825) (lf 9445746397715736690848) (lf 15033720928)) (node (lf 47832446984199) (lf 43985163288584) (lf 69826438291503) (lf 17046683715)) (node (lf 417827) (lf 7583965201) (lf 1153061708313116862) (lf 417827)) (node (lf 1925293) (lf 6510321741) (lf 3342667) (lf 1925293))) (node (node (lf 86321394720901) (lf 17114325167) (lf 60480052543526) (lf 125355600674856)) (node (lf 14429905047) (lf 1925327) (lf 62129789829200) (lf 131955757547606)) (node (lf 8412490009117514285188) (lf 6107619411) (lf 3326211) (lf 8412490009117514285188)) (node (lf 11879702695) (lf 53332690034775) (lf 3342701) (lf 11879702695)))) (node (node (node (lf 1089541) (lf 132503030800529) (lf 140202699612375) (lf 126453501706256)) (node (lf 7674638256168252833928) (lf 6778560517) (lf 1117024664621465828) (lf 12214362166)) (node (lf 720662262378037388) (lf 6376005711) (lf 2040021) (lf 16643981419)) (node (lf 8486322024707295297670) (lf 122060287959190) (lf 3178789) (lf 8486322024707295297670))) (node (node (lf 4764803079) (lf 105015642742935) (lf 141302345490649) (lf 16107405424)) (node (lf 117108525670547) (lf 56630687883271) (lf 7315693645) (lf 15033172035)) (node (lf 1319069) (lf 16040714383) (lf 893021) (lf 1319069)) (node (lf 128104984289445) (lf 8255168603) (lf 3326251) (lf 128104984289445))) (node (node (lf 22541129293829) (lf 1564735) (lf 1876069) (lf 1335403)) (node (lf 12282159251) (lf 647245) (lf 140203907735783) (lf 125358553464916)) (node (lf 1351717) (lf 123709085573265) (lf 141304358904033) (lf 1351717)) (node (lf 1053944579064430754) (lf 123709890977949) (lf 3178845) (lf 1053944579064430754))) (node (node (lf 112710479093893) (lf 4228259873) (lf 131407277777063) (lf 131952670539816)) (node (lf 14564139157) (lf 1679437) (lf 132507057660081) (lf 126458870415456)) (node (lf 56628003282983) (lf 50583239802948) (lf 3178773) (lf 56628003282983)) (node (lf 12819226767) (lf 69825498701903) (lf 3309935) (lf 12819226767))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3a396c2b7071d 0x8b2397c2bd07f6 0x8b20b8c0cd02e2 0x1532066c0cd02da) (w 0xdc41c847318a66 0x1504288837e8e67 0x1cde288854c8e6b 0x10e2212c4250735)) (q (w 0x132c2a5473987ae 0x1cf628982388e77 0x1cfe20d841105f9 0xe023a0c5190721) (w 0x39c1cf474386e2 0x374071801c8e8b 0x16be2fe85ae8e8f 0x17423a4c45b08e9))) (q (q (w 0x954340474b8c0e 0x51c083474d84a6 0x1d4613b81de8e9f 0x11a23a9c2750481) (w 0x9d412247558a2a 0x1d6620b839e8eaf 0x1d6e1c785110a91 0x1d3433482570d35)) (q (w 0x5bc38781de8e9b 0x15323aec15b02ce 0x162c06c475f84c6 0x18a406586308ec3) (w 0x1d962c580da8ec7 0x4123b3c0c30209 0x4fc0974769827e 0x15d62ba85908ed7)))) (q (q (q (w 0xba42de85e90ba9 0x644123459183a2 0xc9c195875a8edb 0xcae0b3822c864f) (w 0x16fa3adc25f0489 0x9022dfc1d10af2 0x97c141476f8322 0x1dce21487448ee3)) (q (w 0x1dd633982530d19 0x16323bbc13f020d 0x314345458d8c06 0x1a123b1c7630186) (w 0x19aa3bcc669049e 0x1de63bc8253049a 0x77a2c9c5790b25 0x1b5400e41e183c2))) (q (q (w 0x9b40ef46d58cca 0x1df61b883828ef7 0x15323bfc14d020d 0x16f40e847818a6e) (w 0x51c20e84568b7b 0x1e16265854e8f07 0x13ba3c3c3c508a5 0x1af43a347898672)) (q (w 0x1d1a3c5c0e70caa 0x192a3c6c6b90ca6 0x1a2a3c7c15d048e 0x954342479184aa) (w 0x98c11b479384a2 0x30405b801c8f2b 0x1e66060810c8f2f 0x17e208dc11b012d))))) (q (q (q (q (w 0x13643cdc2e90e96 0x1e54289875e8f3b 0x180c2b7479f87fa 0x1e8e00585b90f43) (w 0xba400587a10ba5 0x1e961fe838e8f43 0xf543d3c29b06fd 0x1eae28b82368f53)) (q (w 0x4d4097825b04f1 0x15de2bc85768f5b 0x15e61bf851508c9 0xe3a3d7c29b05a9) (w 0x29408747b186e2 0x14cc2a040a58702 0x1ece28a8382821f 0x15423dac3530875))) (q (q (w 0x12e435847b78852 0xd4c21e47b98d52 0x142c0f185028f77 0x14c41cb855083c7) (w 0x140c0f184c68f7b 0x1f0619b82c88f7f 0x6d40cc47c38aa2 0xd4c16d47c583ee)) (q (w 0x1f26210839e8f8f 0x1a423e5c29b0709 0x15bc00547cd8a3a 0xc44263456f8ae2) (w 0x4c22b8c5050a16 0xa6c16c47cf8226 0x1f4e1fe87b08fa3 0x18023eac29b0d21)))) (q (q (q (w 0xa6c35447d78b7e 0x1f6e18485408fb3 0x152a3eec3550c1d 0x1e8c0e847df84be) (w 0x1f861a982d48f47 0x15022dcc5b903a1 0x11923f1c3810a22 0x174c17447e58a1e)) (q (w 0x108c08a83c88ba7 0x1fa6069839e8fcf 0x9723f5c077024d 0x144c2a6425d8226) (w 0xdfa3f7c7950fdb 0x15a400547f187a6 0x9d42ac45698ad6 0x1fce1ea84388ad7))) (q (q (w 0xb223e2c15d0f89 0x1f5c26c47f58522 0x1f5e2a4854d03ea 0x48a3fbc5190475) (w 0xe2c16447f98222 0x87404d47fb8522 0x1ffe08880b08ffb 0x9bc2ac40bf817e)) (q (w 0x200e0a2809c9003 0x1f1a402c06d0131 0x1cc04e480780c6 0x202e08a81229013) (w 0x422406c3f50e89 0x1e7a3cbc797027e 0x16c16d480f82f2 0x204e25c85409023)))))) (q (q (q (q (q (w 0x1f0614883990f81 0x2056069805b0209 0x1d2e174874b0bc1 0x1dc402440b8816) (w 0x1d1c088812e900b 0xcbc19d8805003a 0x1d1e1648291066e 0x10f23ddc3d50f75)) (q (w 0xcec164481786aa 0x1d5a40cc0570522 0x1e5c314481b81ca 0xa440ae852b01ce) (w 0x1e5e1d6852100ae 0x200a40ec51f0d15 0x201c3e3860f00b6 0xa4415882c9065e))) (q (q (w 0x1a742ad86991007 0x1a340cc81fd0f3e 0x95412b874d0f8a 0x5740bc82510f26) (w 0x9563cb80570a52 0x7f40c788030cd1 0x156c34c805703ee 0x147c34587d30d3a)) (q (w 0x1e7e15887970d1a 0x4ec31487470c1d 0x15c148815d0272 0x1f4c2ac869c8e8f) (w 0x1a2c3a387f307ea 0x1f1634682b10a3e 0x25a401c3590879 0x86403981cf03ca)))) (q (q (q (w 0x2064401860f028a 0x200413a81df0332 0x1d1c3f983f50f8a 0x1a742ad86990f3e) (w 0x15c158815d0fa6 0x1a2c1ea86970906 0x1a3424082550a3e 0x87c40442558f2e)) (q (w 0x95629082548e8f 0x1e5e15887d30d19 0xcdc2a8868b0d3a 0x147c29883ad0592) (w 0x5740cc82570a42 0x120c24080570522 0xeb43cb479f84aa 0x39412247978d3a))) (q (q (w 0x14cc2a6825f0f8b 0x1e5c36d86eb07fa 0xeb416483370aa2 0x94428f85310a42) (w 0x120c24080570522 0x14cc3af42c984aa 0x1a8a3e9c3fd0f2f 0x14c2403c51f101e)) (q (w 0x201c36d83ad0f22 0x1e4628f86eb0a3e 0xf5434c88130d21 0x148428e85710a66) (w 0x7dc0fd85530f22 0xb243cf81d303b6 0x1e46240848304aa 0x1e44403c5210d39))))) (q (q (q (q (w 0xb243cf81fb0aa6 0x1f0a12ac48304aa 0x662164c2910f7a 0x7ec164825104ae) (w 0x15c0ae88070aa6 0x1e4620e85508593 0xb2624184810591 0xe22241c3710725)) (q (w 0x1484347479f8526 0x95416488070aba 0x1ef612887c48593 0xc4628583110a09) (w 0x1f0e1c9851508e9 0x15223e2c0850139 0x1e409348078996 0x203e27481de9013))) (q (q (w 0x11fe284847f0a19 0x91a40cc45b08ed 0x8b240fc05500ae 0xce4276482182be) (w 0x135426b859089db 0x209628a84789047 0x91440f81fb0339 0x209e07683a1048e)) (q (w 0x1522414c50f08e9 0x1a5c39f482b8a66 0x1f541c1473f8d12 0x105c22b482d86e2) (w 0x1e3e076878e905f 0x104c22b4827904e 0xac4247483186ba 0x20d626485509067)))) (q (q (q (w 0x91a41bc4b908d5 0x120607683a10902 0x20e6085802f0211 0xb7241dc0c30459) (w 0x20fe031883d86ae 0xe52420c8250725 0xc41164843856e 0x2cc410402f805e)) (q (w 0x8fc0298198908b 0xadc1c9484783f6 0x7860fc81e09093 0x2a0fcc48f0949) (w 0x10541ce44a58aee 0x212e03182dc8aef 0x4d2426c04b048d 0x9cc3bd484f810a))) (q (q (w 0x9140fd824684e7 0x214620a839e8ef7 0x97c429c4c90ab1 0x9040fe813490ab) (w 0xd5c27e41fd84e2 0x2166139824490af 0x11e242dc369013d 0x217e15b885d88b6)) (q (w 0x152a3c7c22f0f1d 0x97c2aa48618a66 0x2196289823910c7 0x219e0ef826f0aa9) (w 0x5de01a81e502ed 0x5da423c15d108d 0x5740cd417782b6 0x13be25a84ee8337))))))) (q (q (q (q (q (q (w 0xb2a275c4b509d5 0xa3c15542cb8522 0xab614782ac8557 0x662147c28f055d) (w 0x5740cf419982ba 0x6760ae819c833f 0x131a157c4b30989 0x56c0b944c58966)) (q (w 0x5d60ad817482e7 0x206a263c4b50f11 0x56c0f04789849a 0x13b625a84ec83c3) (w 0x62a260c4ab0981 0x5540c4418b82aa 0x55e0ab822882ab 0xb020c4c287054d))) (q (q (w 0x54c0b142298512 0xa9e25684da82c7 0x1362160c4ad09b9 0x12bc22e44d9895a) (w 0x5960a9816488bb 0xc9a26dc14b1009 0x12b441143278806 0x2016117882689bb)) (q (w 0x2a2b9c5730015 0x16d40e8400b8ada 0x16d62db81d08adb 0x55a0e8c5bb03a1) (w 0x173c17441578b82 0x16ee2e882e88b6f 0xba22e0c5d505d1 0x17b422e42e98bae)))) (q (q (q (w 0x17462f8845c8b9f 0x11722eac5ef08b9 0x18142b6445d8bd6 0x16de30285b68adb) (w 0x160222ec60508b9 0x181c2d045818c0e 0x2e303800a8b43 0x16ea2dac6070b69)) (q (w 0x180c2c145bb8c0e 0x168e30185a28b07 0x17322d6c6030b59 0x180c2e745cd8c06) (w 0x16962fe85a48b9f 0x7422ebc5fd0bb9 0x17a42c341d18bfa 0x16562f485948b0f))) (q (q (w 0x17222cdc5e90b35 0x17a42f345c98bd2 0x15ce2f485728bbb 0x16a22e0c5e90b81) (w 0x17142d945a98b8a 0x16262e285888b67 0x722cec5c50b39 0xbcc00e45c58d9a)) (q (w 0x179e365801c85e7 0x72142c2850039 0xbb400e42918522 0xbe617c801c85db) (w 0x722f4c66f0039 0x1ae400e45eb8d8a 0x17be36c801c8bdb 0x722f8c6d10039))))) (q (q (q (q (w 0x1a8400e45fd8d7a 0x1816363801c8c07 0x72303c6c10039 0x185400e466f8d12) (w 0x76317801c8c2b 0xbf200dc01b05f9 0x4417e462f8c9e 0x5e00b82fc8023)) (q (w 0x171217ec6610c5d 0x197c2f345c58cc2 0xa1632682848bcf 0x17522e8c1590ba1) (w 0x56422e45d582b2 0x173e0ac85ce88bb 0x17aa2f4c6450bd1 0x194c2f645eb8cb6))) (q (q (w 0x17be33385ee8bdb 0x17f22f8c6630be1 0x192c30145fd8caa 0x181632e86048c07) (w 0x19ba303c6570c0d 0x182c30a462f8c92 0x76312801c8c17 0x4400b801b0da9)) (q (w 0x64c24546158e42 0x103c20c80168c97 0x19be25c88568c9f 0xadc34946898422) (w 0x1a6426586928d43 0x1af614d87148d73 0x782360c2110505 0x7340e5824304da)))) (q (q (q (w 0x49a0f0c193092e 0x15020bbc22d02ee 0x1e82136c4670a1e 0xb72362c37506e6) (w 0x57c23446c786a6 0x2cc28a86cb845a 0x11da366c38506fe 0xfe43c046d18306)) (q (w 0x1e060c188188db3 0x13e23d0c3f50aa1 0x2c2411c4ab095a 0x209e05e811101e2) (w 0xe0a434c2270471 0xf341bf486b8166 0xf341fc843890db 0x21c6214855490df))) (q (q (w 0x1562439c5190471 0x20c09a48758852 0x21e60c1847890ef 0x21ee22d84cb08e9) (w 0x25a43ec077013d 0x2206041887f80f2 0x1192441c32909ed 0xa3436188858972)) (q (w 0x12c42a04887850e 0x222e213839c9113 0x22360f681ef0a95 0x223e145828706fd) (w 0x22460f681ef0a9d 0x15e2449c0f70741 0xa423548958536 0x17662db85d8912f)))))) (q (q (q (q (q (w 0x119a44cc2750aa9 0x145c23c489b895e 0x7b40f5823c913b 0x22262558888913f) (w 0x228625f82a10af1 0x12fc18087e50a81 0x229602184789147 0x229e0f781eb1031)) (q (w 0x11d2454c45b08cd 0x2292455c3230652 0x137c28548a58082 0x22be22d8464915b) (w 0x11aa44bc161112d 0x1522185c3070616 0x1522458c4b1095a 0x22ce1ff843b0642))) (q (q (w 0x146a44dc4ab1135 0x1ad2231c53908c6 0x149c37145398852 0x22de29f846a916b) (w 0x159a45cc0270359 0x22ee2aa855909be 0x92245ec4df0ab1 0xfd41ce48bf81ee)) (q (w 0xc0418285789183 0x230615888c09187 0x1192462c3ff0a99 0x1542463c4ab095e) (w 0xd8404d48c989ca 0x13243ef48cb810e 0x138416183408fbf 0x2336213808706c2)))) (q (q (q (w 0x233e18083050e69 0x23462e085f50981 0x174a469c60109b1 0x8fc1d145cd8b9a) (w 0x12dc28648d58ab2 0x235e10285bc8a1b 0x17f246cc2650505 0x1bd400d8011002e)) (q (w 0x23762e1826891b7 0x6b246fc29b0d99 0xdcc1bf48e182f2 0x239614f82d891c7) (w 0x11e2470c15f11c1 0x60c22d8781064a 0x34c158839c91cf 0x1d563aa837e91d3))) (q (q (w 0x156c475c4df0aa1 0xffc1fc85c08ab7 0xffc1fc85d291db 0x21b61b9886c91df) (w 0x1baa478c3d5111d 0x116c43c48f38852 0x23de19c855891eb 0x10f247cc32f06d5)) (q (w 0xd5421d435186a2 0x12d42a8872491f7 0x34c15883a291fb 0xf5425c857891ff) (w 0x240e29a85409203 0x49a3dfc4e50f7d 0x21404d490580f6 0xc8c21d4907842e))))) (q (q (q (q (w 0xa0a484c34505aa 0x12fc23248a7914e 0x223c35b490b852e 0xa2414382d4921b) (w 0x22ae455843a921f 0x24461308185046d 0x244e190831d08e9 0xac416a48ab9156)) (q (w 0xa1c1468464922b 0x246620f839a922f 0x150c24282c9090d 0x11f419c82ca8593) (w 0x1f0602a87c088fb 0xbbe1f982ef07d9 0x4c409781ff0115 0xfb6265882a83ff))) (q (q (w 0x215a1f9c4b909f1 0x11f42a8491b8422 0xeac0738758923b 0x247e25b846c8eb3) (w 0x432490c0ed073d 0xcdc165492380da 0x42a492c3a1073e 0x249e033814501c6)) (q (w 0x24a626682b508e9 0x24ae08480490219 0x1cb2496c079013d 0x9542434825904a) (w 0x16241744255890a 0x1b4082492f868a 0x5e442f49318182 0x12dc1a185089267)))) (q (q (q (w 0xc9e193832c926b 0x672196c29b08d1 0x3e41d0493783ee 0xee41de83809273) (w 0x24ee2908686877b 0x1d123ccc0710f31 0xe0c35b493d875a 0x2be0578284927f)) (q (w 0x4d2273c4e70aad 0x2ba4a0c5570402 0xda422a40af8192 0x2516299851a9287) (w 0x251e129816f0459 0x1e9614582890f49 0x1a1c4a4c5270d6d 0xe9c3b9494b91e2))) (q (q (w 0x253e4a586be929b 0x254614582890725 0x2cc083805b05ad 0xb5e14382890efa) (w 0x2bc1c48033020d 0x11441a182d70d6e 0xb5e02d82d8815f 0x1a1a4a9c2870512)) (q (w 0x2d24aac66d04a6 0xb9420385e10b02 0x10b41738009000a 0x16142eb835a85cf) (w 0xb942b180b509e2 0x161708009000a 0x255403182e70a86 0xa1c14482d9121e)))))))) (q (q (q (q (q (q (q (w 0xb52004c42d0a52 0x41400484550686 0xa1c144877d12a6 0x1df405986b707ea) (w 0xfd405783af0d6e 0xa1c1458289071e 0x1aec0a3895101a6 0x18b2004c94f0eb2)) (q (w 0x2600482850222 0x2be1e583af1219 0x1a1a170c1b3090d 0xf2c44742e58a4e) (w 0x2600482e50d6e 0x412172c41d0aad 0x1afa173c14500e6 0x82c141458191e2))) (q (q (w 0x253e3cb86d68baf 0x26004893b0da5 0xe7a4abc2630a95 0x11924acc39b00aa) (w 0x98c39d495b8a76 0x257e02983a092bb 0x8e24b0c14d08a5 0x14cc4ae496384c6)) (q (w 0x1e43a8813492bb 0x1d46364864d0106 0xa1c145886b020d 0x259e1a1843692cb) (w 0x34c07589510d75 0x1adc065868692d3 0x25a44a9810712ca 0x25ae1b1845092cb)))) (q (q (q (w 0x124b2c14712c9 0x18c30980990ea2 0xb641a1845512aa 0xe3c1fa80af121e) (w 0x18b4089828b0512 0x1df40598147020a 0x1aec14383af0d6e 0x1afc4b489650756)) (q (w 0x16004893b1296 0x20c309806312a9 0x51c08282d9000a 0xa1c3be80b312d2) (w 0x1aec14483af0d6e 0x1afc00489650756 0x1e1a002c9531296 0xf944864009878e))) (q (q (w 0x107422a43c78796 0x51c091862c8c27 0xa1c14583830166 0x2bc1d786b7000a) (w 0xfd42af894e800b 0x2c2057c45108b2 0x2ba058c0e10172 0x1a7c4878343028e)) (q (w 0xf1c3164005800a 0x14944434005800a 0x7fa002c0050d9e 0x41c02383350126) (w 0x143434047825e 0x2be0a18450800b 0xd5c27d41ff87ce 0x83427d43c78422))))) (q (q (q (q (w 0x1d4603d809e8d3f 0x142c0478786ce 0x68425140059292 0x160607381068947) (w 0xdfa486c2cb0735 0x14343490f87aa 0x24ee0bc81ae800b 0xa2c05980cb127d)) (q (w 0x534084493f850e 0x252e13a82489293 0x91a4a7c5250d0d 0x24fc36549538326) (w 0x253c361828d050e 0x1b0e0028687049a 0x412365c1470211 0x7940b9493f829a))) (q (q (w 0xbac1ae87be82e7 0x1d0411d41e58abe 0x4400d85ec8f7f 0x9724a7c6e5002e) (w 0x85c0ef825d84de 0x31c2f64955843a 0x137c24649658172 0x99e1338590891b)) (q (w 0x1dda4b4c25b0231 0x25a4097496d81c6 0x25be1da810892d3 0xe724b8c2cd086d) (w 0x192a4b9c0ed0756 0xcfc2754975892a 0x16ec3b042018402 0x25e61b8884892ef)))) (q (q (q (w 0x20123dec25f0f79 0xa6c32844818902 0x149432c84690a4e 0x1db20a9c15902a6) (w 0x3dc123415981f2 0x63413882408ca3 0x15641fa8390831b 0x1db626f85528cb3)) (q (w 0x13ea402c30905a9 0xfd4403497b86a6 0x14cc1fe8548900f 0x25fe1ea874292fb) (w 0x15524c0c25305cd 0x132443a49838abe 0x121c19c87f4930b 0x3a403581048673))) (q (q (w 0x26260728952930f 0x13da0a9c1530c8d 0x84c3e246478992 0x263619884589317) (w 0x91a4c7c30309f9 0x115a4c8c193049e 0x17524c9c15106d2 0xa342e745d5851a)) (q (w 0x174614685d08b9f 0x2592146c28d08b9 0x93c4c3445d8196 0x22861ec88a092cb) (w 0x230a0f2c2f703c9 0xc0c45148c38606 0x233e1ec88ce9147 0xf361e683d305d1)))))) (q (q (q (q (q (w 0x8c425285d10a35 0x1cc415c82b701aa 0x8bc002838f0722 0xdc414d829d02a6) (w 0x1e9a118c37106fe 0x157c4a1498786e2 0x1eae3d584769287 0x11d20f6c1ef03da)) (q (w 0x265e22d8995856e 0x264e20a83ab1325 0x266603581910395 0x266e07580e10bdd) (w 0x346009800d01a1 0x26762dd85e1080d 0x145414b84bb08c9 0x4dc09f8118933f))) (q (q (w 0x89c11d4137826a 0x1f6c1bf49a181aa 0xa43d149a387b2 0x1e8e0a9838106fe) (w 0x54c2b4857f0169 0x269e129896e934b 0xacc3d8831f05b5 0x26ae2cf81649353)) (q (w 0x422491c0c71245 0x15624d6c0e10172 0x12d440744e989d2 0x2634229480f891e) (w 0x26be1ea8436931b 0x26c606a80d71349 0x11524d9c4150745 0x13ea4dac36307ce)))) (q (q (q (w 0x36a4dbc1eb03e6 0x26e611c82370082 0x26ee02980570739 0x4ba078c0f1073d) (w 0x1cf42a549bd8292 0x10042018590937f 0x54c3eb49c182a6 0x13760a984dc8faf)) (q (w 0x2a2b4c1530ad1 0x54c362400b82a6 0x12960a984a48d8b 0x15ca2b7c1530add) (w 0x54c2de457382a6 0x16fe0a985be8b7b 0x15b22dcc1530b71 0x54c2da456d82a6))) (q (q (w 0x7460a981d08b6b 0x235a2c8c1530b21 0x54c13348d782a6 0x99e1a2859082a7) (w 0x270e2c8829708c9 0x141a4e2c0730c21 0x15a42bd44ef89de 0x271e039810a8af7)) (q (w 0x6c00880170c0d 0x129417449c98e06 0x8ec28b84769397 0x1dee126877a939b) (w 0xf6e2db85df07b5 0x13442a4831f09ed 0x100c159838e8bbf 0x1d860058760939f))))) (q (q (q (q (w 0x269246ec1d111b9 0xfdc2e949d18146 0x7bc26c49d387f6 0x275e14a89ca93ab) (w 0x123a419c1791065 0x5e424749d98326 0x277602687f493b7 0x121a4efc46d0e1d)) (q (w 0x6fc17049e18922 0x15c24241bf896a 0x278e25a82e1890e 0x12d40cb881f091d) (w 0x2796061863c903f 0x8c629983fd0461 0x2b608580ad0219 0x279e06f80e90b89))) (q (q (w 0x132c21b87a10e49 0x1cea3d0c4b512f6 0x60c0d749e98a66 0x27b615b82d493d7) (w 0x1b924f7c4b50909 0x146a4f8c0d30906 0x30408249f38b9e 0x27de06a839093eb)) (q (w 0x27e605c80c70b89 0x27ee06180b90231 0x140a4fec29b0e1d 0x954381856106d2) (w 0x1b9212ac4b3096a 0x28061b889ff8a4e 0x1a5a3fdc2f70ff5 0x278c0cc8a03849a)))) (q (q (q (w 0x281625a848703b6 0x16c0a880ed0215 0x66450287f5035e 0xbdc24389e302f2) (w 0x88425a867d0406 0x1eb2502c1db03ae 0x1bd2503c05500a2 0x278c3fd8a098756)) (q (w 0x277a502c9ef140a 0x277e25982930536 0x277a505c2f70fe9 0x6ac16a86e502be) (w 0x15942818343074e 0x19f410184b31416 0x8841118255140a 0x278c0bc82b103ae))) (q (q (w 0x95625a848703b6 0x12d43fa83970ad5 0x278c0cc825505ee 0x9560ed84b5090e) (w 0xa421cbc9e30ff5 0x52c08380c1016e 0x16c076863d0ff7 0x6641cb86f5035e)) (q (w 0x95424389e302f2 0x80c33084b513de 0x76c0eb82210cfa 0x954501848084ab) (w 0xd14362890e872f 0xb5402e8061069a 0xe9c372829b05b2 0xac41cb83ab0e06))))))) (q (q (q (q (q (q (w 0x1c3c33e86c90952 0x75c11182550922 0xf54366439783b6 0x1b94366c29b0903) (w 0x1a5c12689df8a4e 0x105c4b949e38e1e 0x12441cb89e30e06 0x9540ed81d70446)) (q (w 0x278e4ff8696872f 0x27be38782d90536 0xc0c1dc831f1395 0xe3c1c982d50146) (w 0xdc414d838306fe 0x278c502c6c90952 0x1fd401c89ef00c2 0x1c3c33e82f70562))) (q (q (w 0x29c23149ef8dea 0xe0c059822c88c7 0x93429386e50536 0x6ac0af86971402) (w 0x1bd44f7848f02f2 0x19f410184b5072e 0x88c12a84910e1e 0x26921cbc1db03ae)) (q (w 0x98c39249ef8d92 0x89c0bc8239101e 0x19840eb89a101aa 0xdc41c189ef03ba) (w 0x27be030805d0536 0x41c1d583d50e05 0x88431e814b0186 0x154a505c1db03ae)))) (q (q (q (w 0x1e5411b872504be 0x1a5c50587a70a32 0x123c0bc819900a6 0x12d402d89ef0dea) (w 0x1c3c1cb86af0a02 0x75c11182550922 0x6ba4f7c67d03b6 0x12d44f78a0d93b6)) (q (w 0x23f24f7c67d0406 0x27443e0822712c6 0xe0c1bf8a0b134a 0x1bd402d85010d92) (w 0xb6402e8061140a 0xe5c357867d0536 0x124438789ef0562 0x9540ed81d70446))) (q (q (w 0x264c39249638d2e 0xd140d287030f2a 0x146428a86c508d2 0x17414d86c90952) (w 0x281437a896300c2 0xb5402e80611186 0xa6c4f782b105b2 0xe5c35785010442)) (q (w 0x88c12a84910e1e 0x278c33e81db03ae 0xe5e1d3874484ab 0x97c4b1c2030505) (w 0x27be25c84fc93c7 0x6d40ca89f90459 0x12d424382550366 0x98c2ac8724940b))))) (q (q (q (q (w 0x1a5a505c4b504be 0x27941164a05940a 0x7140df8697141f 0x16aa0dfc255140a) (w 0x28160aa82558b6a 0x26524ecc4b513b1 0x1c74265873b0a1e 0x6fc38b8621043e)) (q (w 0x93c0728240932b 0xad448982d49423 0x98c43a8724856b 0x284e0b685c49227) (w 0x279a50ac5250e1d 0x279e1258247019a 0x1d7c43084d71381 0x14cc4f386af04c6))) (q (q (w 0x6fc38b86c90952 0x28661c6823c942f 0xf442034a1b90ba 0xe4c3d182bd07aa) (w 0x12a428d82270466 0x1c5c0c381850d92 0xa940b14a1d837e 0x14ec29e857908ce)) (q (w 0x16d42d185e1143a 0x12a450d81850b72 0x1cb40df871708b6 0x15e60df87170342) (w 0xfd420e87f30e05 0x15e412f827d0ab2 0x279c3578725096a 0x1b94450863d142e)))) (q (q (q (w 0x15e634b85271402 0x279e34b8a150dea 0x244e25a825f1225 0x30c50bc0e70209) (w 0x4e434b863d04a6 0x286e10189130506 0x92c0ac8a130395 0x1abc125824701e6)) (q (w 0x5664f386971436 0x5640e181bd141d 0x148434b41598d2e 0x25ea390c7210387) (w 0xf2c4b349e78996 0x283e292869692cf 0xb5414d8a138e1e 0x10042dd85db06b6))) (q (q (w 0xdc44e7838f1346 0x12a415b83af0dca 0x1c5c29987030d92 0x176e3818a09037e) (w 0xbdc20b89591219 0x280c120490d837e 0x1e5c504c25f0d5e 0x2443d64a1b8e62)) (q (w 0x30c0848107049a 0x286c1fa86970c7a 0x75c11081450a86 0x60c3ca409183b6) (w 0x39442486af0a32 0x243437a809101a6 0x1c0c2ed81bf0e2e 0x884046822309e2)))))) (q (q (q (q (q (w 0x56433e81db03ae 0x60c44e87948123 0x39c50182468443 0x227600587648bb7) (w 0x1740308a03844e 0x98c4f5823d0f2a 0xe2c2ed86af0306 0x6fc38b867d0d92)) (q (w 0x282250dc20302b2 0xe54110873701a6 0x1bd41fe82b70e5a 0x6fc38b80911436) (w 0x922048c1590cfa 0x244392827501ca 0x2c15b87648493 0x8dc28b822708f2))) (q (q (w 0x1c5c364825f047a 0x209239bc6af037e 0x10a437a4765856e 0x1cdc2ac83f50eca) (w 0x60c0d7805d00c2 0x80c25a82490d5e 0x1c940df87170cfa 0x2102048c1590122)) (q (w 0x1cda0acc2bf01ae 0x60c4f5805d00c2 0x1c5c10182750d5e 0x12d42a94249837e) (w 0x1e82124c249057f 0x1c741a984fd0a7e 0xa0c09d8621043e 0x1c5c10182bf04be)))) (q (q (q (w 0x926124867d037e 0x2b449387990b89 0xafc2968566857f 0xafe21681390c7a) (w 0x12d42ac83f50f69 0xafc4b1825f0e3a 0x89411181c7038a 0x92428081d703b6)) (q (w 0x168c2dc41c78122 0x14d41e885408493 0x4141d789f0857f 0x283c24f452d821a) (w 0x2440df855d0a02 0x1c0c3c881c70e06 0xe8a0e3c4b5038e 0x4e4141450181ee))) (q (q (w 0xbdc0ed82cb140e 0x98c11781bf0406 0x1cde1d181c70e4a 0x71c392826312c5) (w 0x87c3c2871c8f43 0x1c0c3d0813b0c42 0x6fc38b83f5082e 0x1cdc0e3872504c6)) (q (w 0x1cdc1fa87ee8f0b 0x1c5c3c2867d0306 0x71c3928263037e 0x176c357473781ce) (w 0x280442445db8e6e 0x6fc38b824701a6 0x1a5c12685db0dea 0x176c4ca86f48e6f))))) (q (q (q (q (w 0x76c112808d0446 0x98c0e3872503ae 0x71c39287370d5e 0x12742bc870e844b) (w 0x8942ed86f50122 0x88450c87ee8123 0x19f4112c18304c6 0x1c5c39b86af0122)) (q (w 0x1bd40e38725037e 0x6dc0ce40918bb6 0x15c49c41c78096 0x257a2bcc19d0336) (w 0x10a446a45db80ae 0x12d42ed819f0596 0x6fc04882f703b6 0x148c3874737874e))) (q (q (w 0x1c5c048817910be 0x1cdc37a8785837e 0x1e8620b839a8e6f 0x15e417b81910596) (w 0x76c0df8091074a 0x20942ed819e904b 0x6fc04881db074a 0x140a2edc7850dea)) (q (w 0x1c7410f836d0aca 0x148c38788190996 0xbdc17884b50372 0x14a404881790966) (w 0x1c940df87170bb6 0xe9c2bc41b98e6e 0x76c3c286f50372 0x18020dcc091037e)))) (q (q (q (w 0x243437a42f18b7e 0x6fc38b8a1310be 0x1bd22bcc09102f2 0x284a2edc3ab056e) (w 0x5e42bc85db10ba 0x1c0c0df87170122 0x1cde26785908af3 0x8b405983d50f95)) (q (w 0x283c38781b90dca 0x6cc0da86970af2 0x9343b341b38122 0x2440e381390c7a) (w 0x10e20dac1db037e 0x18041e682a70a8e 0x6d414181f50b7e 0x6740cd84f100a6))) (q (q (w 0x75c34b81b30446 0x80c36484a903b6 0x206419281b90dca 0x283c387857910ba) (w 0x2440bc81bf0e2e 0x2461ea898680a7 0x1e42029c0530e41 0xa6c3be419b896a)) (q (w 0x6d61fe84368367 0xdc41bf41b986a6 0x71e02882ca837f 0x11a2111c29b0705) (w 0xf4447143cd82c6 0xe3a390c29b0af3 0x1d9e15b83770802 0x2fa1adc5d906b5))))))))) (q (q (q (q (q (q (q (q (w 0xa9423440bf81de 0xee439842a582c2 0x9f426988a30b22 0x13e427e85df0a82) (w 0x14cc36484a90972 0x1e1627988608bb3 0x1e462dc81810add 0x8f2412c20d09f9)) (q (w 0x60c38b4841936e 0x14d41dc854091ab 0x92e125824491c7 0x243622d829b1109) (w 0x276438b4939942a 0x150418184f692bf 0x159c2a84963897a 0x26de13285bc932b))) (q (q (w 0x912414c8290e75 0x176414149d9849a 0x149433e870f041a 0x97c4f487171322) (w 0x1d6a2ecc0e513b2 0x3944ec4991849a 0x268c3cd89d493b3 0xebc02d86e5035e)) (q (w 0x27e40bc8109020a 0x11bc40f8a01048e 0x1e6e12686c90952 0x4bc08280c30231) (w 0x674009804f0096 0x91c17d81dd03b6 0x394126867d0f36 0x217450a404f828e)))) (q (q (q (w 0xadc123811982f2 0x93402789530e2e 0xfd4299854b0bb2 0x264439884010806) (w 0x1d6437a404f81ca 0x263c2a0404f809e 0x1b2425489c1097a 0x1766299854b09a6)) (q (w 0x114c1ec83af0dc9 0x13d42a083cb1382 0x13c426985630bb2 0x152c2a186c90952) (w 0x70e1fa81c30a66 0x6bc06b80230add 0x8f427ac9a10356 0x13644ea81f30bb3))) (q (q (w 0x12a42e985bb0bf2 0xdc44d144a98d92 0x89425489ff0bf3 0x1004299854b0652) (w 0x98c3cb81470386 0x22a0e1c04f0d5e 0x76c4c0810500d6 0x4c44fd825305ee)) (q (w 0x77413c82fb0f5a 0x5b40e4408b83b6 0x8f42e2817900e2 0x22c06980dd01c6) (w 0x51c0e1867d04a6 0xfd4131854300a6 0x22e02786af0f2e 0x13c357880d0f2d))))) (q (q (q (q (w 0x13e04586f50756 0x1a5a045c0330711 0x25b2027c703009e 0x176c4af41c380ce) (w 0xda423f42798562 0x82c38e86210abe 0x12c0d7819d041a 0x14c25981db00b6)) (q (w 0x23f20edc67d02f2 0x1c5a17dc44d0882 0x76c13c89530232 0x4661268247020a) (w 0x1fd438b823f101d 0x34c07488490cb2 0x75c4f282fb0232 0xbdc0ee8661096a))) (q (q (w 0x1b941b8838b0e4a 0x24e438b4119875e 0x285211fc71d0dca 0x4a404e86210d12) (w 0x1c742ac863d0246 0x157c225843f088a 0x40c0808053096a 0x76c4ee848e8203)) (q (w 0x1134080823f020a 0xbdc25a819b0abe 0x4064f283af0716 0x1c741a1855f0a11) (w 0x1c3c14d868905ba 0x16c03986210a4a 0x9e602984b3096a 0x282c40781790479)))) (q (q (q (w 0xe4c11f82b105f7 0x66c069855f087e 0x77433081d70202 0x1abc1d786e506e2) (w 0x1c5c1fa82fa8203 0x34c15885db0e66 0x94c13c81050a5a 0x1abc4f281470202)) (q (w 0x75c1d786e50232 0x40639281dd0cc2 0x157c11f89dd101d 0x77433081d70336) (w 0x76c1bd838b05ee 0x4664ff89e50e9e 0x211c11e848f11a9 0x19f425a855904be))) (q (q (w 0x120c1fa82b101a6 0x34c02787250e66 0x1e24357811913fe 0x1c0c02787250202) (w 0x43413c89fe8233 0x27940a3811904a6 0x13c39287030202 0xeac3b941018d2e)) (q (w 0x1c9408086f50233 0x269a027c703009e 0x143c23b41018186 0x75e0c189a08337) (w 0x206a0edc06305b5 0x1c44fa41dd849e 0x99e1e78266847f 0x280437287a90e1d)))))) (q (q (q (q (q (w 0x9e602785270a4a 0x10f217bc1830ec9 0x1a5a17dc3d7069a 0xf5c1a8427984f2) (w 0x10fe0fa84fa86a3 0x562220c0d70add 0x7d423b4159830e 0x209c2e2418783e2)) (q (w 0x18f4310804b00da 0x4e409d89e5020a 0x1244387404b809e 0xb643e3829b0e3a) (w 0x1c5c24784870562 0x13c25a81790306 0x14944fe82dc889b 0x16c039862106aa))) (q (q (w 0x12c3f9447f809e 0x149c12686e5048e 0x13a025c04f01da 0x259c04f44a98fe6) (w 0x209c2e28077024e 0x188416381390c7a 0x69c031848f0506 0x60c226871700b6)) (q (w 0x13c02984b502f2 0x12c35789130cfa 0x14e4f282790dea 0x6bc02e80611139) (w 0x8dc11384a90502 0x19f43648053047a 0x1a5c02586af1226 0x1a5c4ff82790dea)))) (q (q (q (w 0x1c3c4ef804e8097 0x12c12989e5128e 0xa741c2404b8d2e 0x1494366870e80a7) (w 0x2692254c04f049a 0x1f2c16c837500ba 0x1c3c158829b0f4e 0x1bd436485250746)) (q (w 0x1a5c02583f504f2 0x58422681ac8967 0x1494259870f00c2 0x12a435783d50d2e) (w 0x13e027867d0d2e 0xe7a226c13b0bad 0x13c254c6e5074e 0x12c1fa82790dea))) (q (q (w 0x30c23f8768809f 0x18f434b804f04a6 0xfd413c86f50952 0x9e437a80e70096) (w 0xca418f84fa8097 0x9e602189d0809f 0x1b0c1b88733071e 0x12a60b081b088ff)) (q (w 0x1292259c3230725 0xc9441544b581ae 0x171620e89428a5b 0x62a2ebc8c30879) (w 0x176e0d681b103d6 0x176a310c0450359 0x13dc38d463d82ca 0x16ac2d3863c8cb3))))) (q (q (q (q (w 0xba2330c00b0ae6 0x98c4df84ad052a 0xe4c19189510802 0x5940d6467d86e2) (w 0x1abe29286768d2f 0x100c29985f905d1 0x68c40c46c98802 0x167c2d6863c8347)) (q (w 0x1a5a372c5b70ba6 0x18f237ac51b0466 0xa342e8859f0b66 0x1c3e3c486a68e07) (w 0x1c0c28d83bb0dc9 0x1bd2372c6610156 0xba42e885a70776 0x1b9406a84a50ae6))) (q (q (w 0xdc415982cf056e 0xeee02183070d86 0x362372c24d048d 0xa741dd46f58aea) (w 0xeee1b8838f0e66 0x176a38bc3d10b21 0x7ac38b82bd04aa 0x9401581b1035a)) (q (w 0xacc4e54255860e 0xeec1c1471d853a 0xeee0d983710702 0x1c32392c20d1045) (w 0x1d3e34a870d8a4a 0x22e20d9c1b30776 0x9c0d843bb8042 0xbc44ea47658042)))) (q (q (q (w 0x7cc23f8765041a 0x98c2a787ef064a 0x22c41b8838f044a 0x1bd637a88d68ed3) (w 0x1d8402180a30eca 0x1e6e0bc86e48ee7 0x1ea6159835b05b9 0xf641e8879b0d5a)) (q (w 0x1d940d6820b041a 0x1b0c23f8021004e 0xe3c39980d306fa 0x51c2e2479b86e2) (w 0x12c4257851a8b8b 0x8cc1ec83d10f52 0x1d940d6820b041a 0x1b0c23f8021004e))) (q (q (w 0xdc41c7873306fa 0x1e6e0d984b18f36 0x1e6c1bf802913a1 0xdc41c780430d86) (w 0x1dca3cdc1b30e66 0x1da405180430d86 0xe3c3cd81b30d2a 0xba23b4c73306e2)) (q (w 0x153c2a683250a6e 0xa414d86608ee7 0x1e6e36187608cc3 0x16ec2d7872f0bb5) (w 0xf4c06c858b0b1e 0xa4013837f10da 0x22c4361847f0042 0x28c1b8838f0086))))))) (q (q (q (q (q (q (w 0x1b0c4e8472f8e66 0xf4c2df87728f5b 0x6b41bf8891046a 0x8401480270eca) (w 0x1b0c0d9872f08fe 0x22c41b8838f0e66 0x137c242472f8ed2 0x17523b9c4910ed3)) (q (w 0x1f1e15982b70b82 0x1fce1ec83d10ba5 0x198615b82cf0cc1 0x6ca406c0a30f35) (w 0x171434c447f88fe 0x12c4307869d0d1e 0xdfc1e5820b041a 0x6cc23f80290eca))) (q (q (w 0xdfa0d9c72f06e2 0xdc41c783d512e2 0x9e20d9c1b308ff 0x1ccc1bf838f0052) (w 0xb6a13cc6c306e2 0xae438e44b18076 0xcfc2ac472f852a 0x157c44c433f826a)) (q (w 0x188601f8620901f 0xe4c020803b0359 0xd40b946218c42 0x5ce06a8392806b) (w 0x5fc20384dd08f5 0x16ec2c885cf0bc2 0xefc28d45e18ba6 0x208e26f89e0903f)))) (q (q (q (w 0x211e19180d90725 0x18f2448c18308f5 0x18f61c98849059e 0x176a44ec4a50156) (w 0x12c41c945af8b5e 0xe4a258c323063e 0x10602e86970082 0x12c42e085a70572)) (q (w 0x16c431e48b98002 0xe4a31ec0a30b4e 0x1b0c1b887610cc2 0x170431e86618052) (w 0xdc401482951172 0x151428d463d8d86 0x21a606a88688a8b 0x12922a2c2270a8a))) (q (q (w 0xdc42ea8545053a 0xac01281ac8a8b 0x1a622eac9a1094a 0x1a4434e86931046) (w 0x235601082dc9187 0x6041c9803f0d2d 0x1a5e2d0800b01ae 0x129247ec31f05a9)) (q (w 0x21a433e823d0302 0x1b0c01489b104c6 0x77e02581de8cfb 0x9ca2b8c04b0ae1) (w 0x12c43342738096 0x2166025885890cf 0x420f0c04b03c1 0x12c00b40118096))))) (q (q (q (q (w 0x6e025801a802f 0x2552327c04b0c9d 0xeec05a404b8096 0x1b0c4d249139342) (w 0x5924a1c0291273 0x25562c289518b4a 0x169414681570a35 0x18f41df81650b3e)) (q (w 0x1c014837d1112 0xdc40d984b10c42 0x146c167870282af 0x198405180a70726) (w 0x18f41df802906e2 0x12ca146c1570366 0x6cc0ab828d101a 0x55e1b880290e9e))) (q (q (w 0x199c33188230cb9 0x102146c15d0cb6 0x16142db85a50646 0x405a874f0afe) (w 0x2672020c6c3000e 0x29c19187c7128a 0x1b0c40689a50726 0x16ec2ba88468963)) (q (w 0x9c2ed85ab0b62 0x1b0c25880030042 0x5940d544b18082 0x244c0bd89c08967) (w 0x1b0c36483d90b12 0x28c05a45758366 0x1b0c17485891092 0x254431045a58052)))) (q (q (q (w 0xdc405a89a50b0a 0x60c2a245858d86 0x1c3c38445458baa 0x4431745d58d1e) (w 0x170445c85448cc3 0x100436183710d92 0x15161ec81b30806 0x6cc1fb83fb0c79)) (q (w 0xdc448783d51112 0x75e0eb8584901b 0x21a411e81811285 0x211e2fc85908303) (w 0x244e1fb83fb0b21 0x244c180827d0879 0x20344d8818104c2 0xf5448788890052))) (q (q (w 0x60636181b306e2 0x1c31089550169 0x16140518848901b 0xdc41bf802902ae) (w 0xe4c191899c82af 0x1b0c1b889d10b0b 0xf640d983b90302 0x3642da858a921f)) (q (w 0x81438b83230726 0x10448780030eca 0xdc40ab83b907b2 0x55e3a786c30366) (w 0x17942e7881f080d 0x26840bd81d10b72 0xc8c40689a5014e 0x60436189b10726)))))) (q (q (q (q (q (w 0x55c1bf802903ae 0x16120ebc1b306e2 0x60436183711362 0xf640d983b902ae) (w 0x27cc2dc458b83ae 0x8ce11985cf8a7a 0x60c38b83230726 0x162c3b283bb040a)) (q (w 0x6cc1b881d707b2 0x55e3a781570d86 0x12c402089d11091 0x10040c085330bf2) (w 0x6cc361815706e2 0x1d9410287168083 0xdc431e837f0082 0x6cc20184010d86))) (q (q (w 0x1d3c0ab85330bf2 0xdfc25685748083 0x104131867d0a96 0x6cc1b881570a66) (w 0x55e09e82828083 0x5940d5806303e2 0x174410285a90b3a 0x14f428d87030b9e)) (q (w 0x18c0d381568303 0x166c2e1826905b6 0x11ec0bf85bd03a2 0xe4c3b080ab0302) (w 0x2674191831f0652 0x4f2055c6c31172 0xef4055415780c6 0xe041ec897f0366)))) (q (q (q (w 0xe4a055c3710082 0x9412a81b10dea 0xe0c45c80030056 0x1041de838107b2) (w 0xe1b886c30366 0x227428d87c70bc1 0x14cc36485a90b66 0x22e400180ab0806)) (q (w 0x6cc1de83830d86 0x1041c083d912fe 0x16f2001c74f06e2 0x235c14180ab84c2) (w 0x165c031813d02ff 0x22e434b85731352 0x2674191839301aa 0x25fc1de83830a8a))) (q (q (w 0x1b0c020838107b2 0x60600183710366 0x6c40d682050465 0x22440c0802b004a) (w 0x267419183290726 0x25fc1de83830a8a 0xc1b8838107b2 0x1d3c36181b30082)) (q (w 0x6bc01d83928007 0x606410826c8083 0x176a0e8c9870005 0x8401382a508b6) (w 0xa0ebc0b50002 0x28c2c242338122 0xc8c0be804084ab 0x161c2db856d11ae))))) (q (q (q (q (w 0x1b0c05a89a50afe 0x5f614d80028083 0x75a12ac3b904a9 0x163a0ebc5830b5a) (w 0x269406c80210b5e 0x102134c6c30c42 0xe4c3a48269004e 0x75c3f983230652)) (q (w 0xdc40be838304aa 0x8cc00188a10d86 0x75e0d981d10772 0x7cc0d781570505) (w 0x26dc2a5859111ae 0x100c2e085330466 0x7441dc80031142 0x1b0c0eb86c90b3a))) (q (q (w 0x20ec31d41578366 0x1ab444d824d02be 0x55e00181570d2a 0xe4c19181531339) (w 0x1b0c1b880d510d2 0xf5400181571142 0x7420abc1b30772 0x225c02041d78a7e)) (q (w 0x55c0be838303ae 0x6cc1b881d10772 0x231a020c0031142 0xe00180410536) (w 0x220a020c4b90301 0x12e4471899d063e 0x5f619188fc82af 0x6c0c0c0170cc1)))) (q (q (q (w 0x6ec48f84f88367 0x11b20ddc203038a 0x71624e816b0986 0x7461568071039d) (w 0x77a0ebc27709cd 0x25a409a423384ee 0x227a12ac0e30112 0x21a4141856f01ae)) (q (w 0x552134c5bd04c2 0x21a44d082610b4a 0x160c2d680b5000e 0xa41fb83fb13a6) (w 0x12c603b803684db 0xa5413687890fb1 0xdfc44780030a4a 0x1a12261c74306e2))) (q (q (w 0xdfc014888f04d2 0x170440d874306e2 0xfec180843313a6 0xdc41bf888f07ee) (w 0x1cc1da810c8603 0x9b4059837b0c22 0x223c21685290716 0x4ec09c837106fe)) (q (w 0x17e413e873c89cf 0x19a414a84e68a7b 0x10f440d837106fe 0x1d0c00184c30602) (w 0x1d0c13687788603 0xc1b8837f111e 0xdc41bf8301052a 0x130e29286a88603)))))))) (q (q (q (q (q (q (q (w 0x9b415085250e29 0x1a741b8837f111e 0x1d0c00183010d6a 0x269c09f864284db) (w 0xdec180868301ca 0x10b400185290716 0x9b613687430166 0x9b613683010d39)) (q (w 0xdfc180c29b0985 0x16c4d444c386e2 0x51c2a2c10509cf 0xe4a2bac0030cea) (w 0x8f22c5c3231362 0x15fc022856d04c2 0x17422bfc0b5134a 0x98423084710b7e))) (q (q (w 0x29c43489a10a36 0x238c4d883930afe 0x9a21dfc99d077e 0x101c29e85e30bba) (w 0xb8c16f80291362 0x162a134c37106fe 0x1d0c1b8837f0052 0x9b426182df877e)) (q (w 0xdc41bf8029000a 0xdc41bf82950e86 0x9b416f868505c7 0xe041bf8029000a) (w 0x9a4342402986e2 0xe04002826d0052 0x1c52014c37105c6 0xa429289870f12)))) (q (q (q (w 0x9b6001866904d3 0x93c134881b0d39 0xe4a014c02904da 0x11a2134c0d70572) (w 0x80409a426d88b6 0xb8e13b894085bf 0x1921dfc27709d1 0xc02789a90422)) (q (w 0x11862648556880f 0x18d2234c2e310cd 0x1822238c13f028e 0x25ba261c13f028a) (w 0x14f607284e9827e 0xb6a2bfc3d50051 0xc8c18f8393102a 0x18ac06183d9133a))) (q (q (w 0x1401483b906e2 0x1c3c0a380030ef2 0xf644ce458b8afe 0x15fc00280290772) (w 0x166e4d386748b1f 0x17a22d2c37d05a9 0x157c4da80170022 0x2c2be84070cfe)) (q (w 0x4542d2877d053a 0xfd400181230222 0x35c18f831b0796 0x1696191848301aa) (w 0x166c2d282530a89 0x14a41c5837b0186 0x120c06984710006 0x13fc236459b8646))))) (q (q (q (q (w 0x157c24e8455039e 0x15f40b784070c7e 0xa7414d800b0c6e 0x1df400e829300d6) (w 0x151405980b9018e 0x166c313863504a6 0x120c06980d701aa 0x11c41e583f50006)) (q (w 0x15fc014858f0646 0x1bfa27fc58b000a 0x90c0bc819308f6 0x267413a83230652) (w 0xa41dc83d90d7e 0xc33a84ff049a 0x14940bb45458afe 0x189c0618177829a))) (q (q (w 0x163e12680030b17 0x166e4ce83230905 0x34c07780cd050a 0xf641dc875701ea) (w 0x93401483cb0b1e 0xc8c069848281eb 0x3d4316899d0eae 0xa41ec824d0772)) (q (w 0xcae195827281eb 0x13fc2a2857f01e9 0x33415b860481eb 0x34c06f81930726) (w 0x30c195824b0486 0x92c0ad822c8497 0xdc4061814d12ca 0x644372424b849a)))) (q (q (q (w 0xf541dc859a8657 0x2672241c02907b2 0x120c069810509ce 0xf6434383b909cf) (w 0xf543478629029a 0x38c31744ff8052 0x151631480c1016e 0x1a642af81c508d1)) (q (w 0x2c4ce857d080e 0x1f54241829d01aa 0x18bc14980390a8a 0x2cc05b80c10706) (w 0xee41fa837109fe 0x192400186690d0e 0x1a3c314814d07b2 0x13fe07a802907aa))) (q (q (w 0xee41b880d30b09 0xa41ea83d90d0e 0x71417181de8a8b 0x15f420386990abe) (w 0xa4c01287d50016 0x48c4d4817d0226 0x120c13480d5133a 0xee41e583f506e2)) (q (w 0xf6432486690d0e 0xf543478629029a 0x3d42a280030052 0x20c08d89bc880f) (w 0x1a440dd82110c1e 0x26740ab8329009e 0x1a64347868707ea 0x18bc22982930abe)))))) (q (q (q (q (q (w 0x30407f80fb0706 0x151420380b3016e 0x1a3c314814d09fe 0xfd41b883d507b2) (w 0x19a401483b90796 0x1a8207dc00301ea 0x19a207fc2b112ea 0x3ec342800303ba)) (q (w 0x3a43b740f581ea 0x85410d81de81f7 0x9c413581de8237 0x94c06184e682af) (w 0xf6400186830772 0x1c2432186d7029a 0x1a7407a802907aa 0x3d623f802981ea))) (q (q (w 0x10e40ddc13912dd 0xe2c1bd87430166 0x1ccc069842d0a52 0x40609f810083bb) (w 0x9c634785250df9 0xe02203c71d0705 0x18d213cc37104f2 0xe2c1bd86750202)) (q (w 0x6dc28541018a52 0x41424b84df091a 0xb740a686ab0686 0x157c158862b056e) (w 0x254c15b8638836f 0xd5c4e2424b8496 0xb740a686b1020a 0x6de125862b036e)))) (q (q (q (w 0x840db81770c4d 0x1b0c059837d13a2 0xc3bc83cb0086 0x1254242417781a6) (w 0x92c4a387d8836f 0x72125c0030b16 0x2e4063862b0656 0xe0c2c5824b0186)) (q (w 0xc1b8877902ee 0x19fa0bbc3cb01a6 0x19c2af860d06ae 0x7c1a185e908aa) (w 0x1fcc2b7872f05ba 0x4142ba811100b6 0x189c061841d0246 0xf441e586c30006))) (q (q (w 0x1fe42f8424b88e2 0xb741a186128657 0x16c195847f8abe 0x34c082806b00e2) (w 0xcac23f863e8657 0xcae069810500b6 0x20f403985250c39 0x2744013832b106e)) (q (w 0xf2c02186c306fa 0x101c069810500b6 0xf6402186c306e2 0xcae0bb80d507a2) (w 0xcac203c0b3080d 0x34c36183710496 0x3541e883d90086 0x4da125c17708e2))))) (q (q (q (q (w 0x1834041809d13c6 0x157c33f883d027a 0xd0c22884550206 0x7c01085e905ba) (w 0xba43be856f0b3a 0x454159872f0fe6 0x107409181130222 0x92c12986270186)) (q (w 0x4040bb80d508e2 0x10c06986c30006 0xf2c3998371071e 0x40613c83d107b2) (w 0x1de434289530d41 0x44431741378cd2 0x48c038806b02ef 0x20f434c424b820a))) (q (q (w 0x1154041855f0c1e 0x1ac0ca834300b2 0x7c010862f05ba 0x1cbc3f9877d0ade) (w 0x48c35081110566 0xf441e582b10d86 0x18a40a680030cd2 0x4dc06a8407083a)) (q (w 0xf641e881010d1e 0x34c1c7804304f2 0x1b0c00183710e66 0x77202cc0f50052) (w 0x1fe432140f587aa 0x149438a87a70796 0x414038806b0bde 0x1ccc38480d3028e)))) (q (q (q (w 0x94c014837101ea 0x2cc00180590d06 0xe0c29286bc8053 0xa6014805906e2) (w 0x3d613082070505 0xa602c80290d39 0x21a402cc1f102a9 0x38c08241019342)) (q (w 0x7c252413780d6 0x37433585e90202 0x16cc33680e301ca 0x23441b87a883bb) (w 0x65c33b80750536 0x17e420082470a4a 0x19e4116815f0a66 0x774082802f00b6))) (q (q (w 0xdc442483930572 0x19d40a3866d0d92 0xbe001802907fa 0x26fc11e81f302a9) (w 0xae4017866b04c6 0x16cc1b883931092 0xa4001866d0d92 0xb6414d86ae805f)) (q (w 0x34c1c6810500b6 0xff433a8147005e 0x189a017c0030052 0xbe001802f0186) (w 0x1140aa85b30d91 0x26fc11e847303e6 0x19b4022c3710726 0x1d6001802904c6))))))) (q (q (q (q (q (q (w 0xa741c1802105b1 0xdc436484a503bb 0x81e00180290cda 0x81a13cc29d13ad) (w 0x21a403a838d01ae 0xa4017877904c6 0x1d6c398402f8006 0x81e3bc866b00eb)) (q (w 0x13641c1834f11a9 0x16ec00586010546 0x7cc0aa85ab0b66 0x1fbc29b832508e6) (w 0x98c3af80d50a9e 0xdc41c780430006 0x81c151c0290e66 0x19b4017873301a6))) (q (q (w 0x1d72017c0290006 0x7f4091822d0226 0x7f629286370286 0x112103c28704f1) (w 0xa413186c30006 0xa1e26b8716808b 0x152a195c30305a9 0x26dc260840789a6)) (q (w 0xdf4423810f0536 0x14cc2fc85c10bea 0x1fe4066860286fb 0x11c4129862b026e) (w 0x18e4066860488e7 0x90c3ef848e88ff 0x11fe050847f0326 0x262431c87f90c09)))) (q (q (q (w 0x259423f80b5003e 0xe4c158884908e6 0xff4238853304a6 0x36400080b488e7) (w 0xdfc1e584730146 0x1004017837106fa 0x1b242c985890806 0x7f2239c0290d86)) (q (w 0xc04129827101ca 0x1d0c1c183cb0536 0xff41fa837108e6 0x152a0fec02f0052) (w 0x254c12f8639050e 0x18ac00e80e501f6 0xc1c36182530a66 0xa43a183710706))) (q (q (w 0x65424a81ca850f 0x2e40638286832b 0x100c0fe80b30186 0xe0a0fec02f0052) (w 0xdc413c81dd1362 0x35c014826310d2 0x7f4022c045071a 0xa420084030d86)) (q (w 0x16343f987a283bb 0xa2439880d904ca 0x1ccc1b8838f0086 0x1ccc06cc0a30052) (w 0x7740148371139e 0x1c429285ea83fb 0x51c1298105026e 0x9c406987610142))))) (q (q (q (q (w 0x10ea050c0430512 0xb34050842d0376 0x7f41c1829d0536 0xe3c294838b06f6) (w 0x77439980d306e2 0xa1a050c02f04a6 0x31c05c80c3139e 0x28401483710166)) (q (w 0x3641c1402f805e 0xdc44e7873306e2 0xa8c01740a18052 0xdc40ee838f0512) (w 0x1de4072824a805f 0x18a40a186850cd2 0xbc1fe868f0006 0xdfc1e583830166))) (q (q (w 0xdf206cc3710052 0xa420184010d0e 0x1ae20ddc0d9005e 0x152c0b581c5032a) (w 0x1ac07d825f02ae 0x92c06080b70c5e 0x39432485330c52 0x1f540dd87430796)) (q (w 0xc3348779028e 0xa41fe868f0d0a 0x36606c8293005e 0x3fc3ea40a18142) (w 0x1a1406c838f0142 0xc017866906e2 0x100420180448007 0xbc34380030546)))) (q (q (q (w 0xd7422a40038052 0x55c3e781de8053 0x11626984f8805f 0x286001829b0e19) (w 0x1a5405088c70e19 0x1ffc36a40038006 0x39436540a180e2 0x3ee0ab824481b3)) (q (w 0x1d2207fc3390915 0x4220cac6930d42 0x1b520ddc14d0766 0x33606e80e3019a) (w 0x19020eec3cb130d 0x1b52066c003019a 0x121a0fec0dd01c6 0x284082424b89c6))) (q (q (w 0x1852050c0c3026e 0xf2c3d3427987be 0xc0a180a0850f 0x28406184e88143) (w 0x1904066838b06f6 0x9740ef40a18006 0x97609d8816819b 0x2202151c30505a9)) (q (w 0x1f94409406980d2 0x8c61ea82308603 0x112050c5210141 0x9943984339911a) (w 0x1a610c806886fb 0x1642239c3d50701 0x374317447f897a 0x1e640dd81370907)))))) (q (q (q (q (w 0x18a4238886b0766 0xc34d83710d1e 0x28434880910faa 0xf7c1f3801a826f) (w 0x1a6c28e813688e3 0x183a050c0a10006 0x6843a641378276 0x13e2050c0030142)) (q (w 0x1f32246c4fd0642 0x2452271c3710f4e 0xf9c13c44e78686 0xf7c238818084f3) (w 0x13a620187968303 0x247a27fc4cb132d 0x4ec21e450b8526 0x151609f823e8a6f))) (q (q (w 0x1c5a2bac8110209 0x2dc3ff457f87b2 0x162613787ce8b0b 0x274a2c5c36308b1) (w 0x4ec47d458f8b5a 0x167609d86c08b37 0x84e10c821303bd 0x212a2d2c3b308ad)) (q (w 0xcf42aa45ab86aa 0x85c3e2433d8aa6 0x45404086148aab 0x8ca2d7c123024e) (w 0x13ac2a9423384de 0xd2e1a5843a84df 0x94612880e50215 0x1cda137c33d04dd)))) (q (q (q (w 0xb7c2b5433d899a 0x1faa16fc27501ca 0x9f421c44eb8182 0x170e02e81ae8b67) (w 0xe8a2e7c0670da9 0x93c4cc45db883e 0x178e2af89928bc3 0x9522f2c28b0d89)) (q (w 0x12ac23f40138026 0xcf6256833c84ab 0x4020c2c18503d9 0x22c43eb4007800e) (w 0x1a60a080688203 0x1fe2009c2f50025 0x213c01741ed816e 0xbc4160402f82ae))) (w 0xbc608a81308583 0x115223fc06d020d 0x66c39d45f586be 0x337)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(2,1491011),(3,10847144930335655264275),(4,9445746396066468855963),(5,1769950938648330244),(8,119860593524869),(9,999912927468421255),(11,119860593524871),(13,119860593524883),(14,85771705958532),(20,77380144799411771899764896),(23,549700692145365843807141281937),(26,98967322140813),(32,6789217052029113639004),(34,572019282331172911),(35,67103352923392055109140628),(37,9408924942419719594129),(39,62128782958640),(41,50583239294981),(44,10847144917140509089798),(52,779215654804922503),(58,828762946817482846),(69,8117540287059636330629),(72,55531847475285),(80,11342110805),(82,1270065678158282779),(85,222108462866487),(86,972878685320405128),(87,8302034753247350751389),(88,118209647952019),(95,117110270566547),(102,1148513574035144861),(104,954862087519248519),(108,1013428675763691668),(120,122060287959187),(122,62126098341920),(125,828762948294164630),(127,1044962121505620102),(128,4686022495456262340686),(135,8523710556),(140,17114603735),(141,1085469776657326242),(155,98965710970913),(169,314468809833471633322033012791),(170,10847144907794660253702),(171,105015642783906),(172,56630687752199),(177,160531382312964),(178,160535408844804),(184,828761848849604741),(185,391858252256043027),(186,1026919682631073957),(187,810734254992441476),(190,6375989316),(191,1819512527265275936),(192,8302030241950336450717),(194,56628540219439),(195,56631426015279),(196,11953940565911115702276),(197,10847144912193109417990),(198,828762948495548566),(202,1035926877724516439),(204,819750800968704134),(205,4685981961960171225126),(206,1035923583082487942),(207,1035927981531652230),(209,4058747622506346389541),(217,119860593524916),(218,572010485164728400),(219,1071983720276738217),(220,572019281593335895),(221,9187491959789122142356),(223,50583374045252),(225,972863841108107399),(226,1085493417432424617),(227,126457663250575),(232,574468258824014915266424414372),(235,1153061708514443439),(237,43985163067409),(238,121502813577301),(239,102266259734690),(240,77077913371508819166044296),(241,9445818464106941382829),(242,9408924972660719100111),(246,120957017759891),(252,74962256325247207124304038),(254,136349576364152),(255,8302034751047790600349),(256,131957436235919),(259,32039855016569794759639046),(265,837766848812695697),(272,572013782222954537),(273,55531042127892),(274,572013783363805225),(276,12027736550504854511622),(280,572010484829167671),(281,140200551743650),(287,6789163015433608151173),(292,19663765550),(293,1085495069048692902),(296,1121515066753286280),(298,4169455102501000331310),(302,6510313489),(307,32040113307017273449922606),(308,47834259185671),(310,56631627382820),(311,9445881515601101832366),(312,15033204832),(313,1148522920622260386),(316,9150598491985956544632),(322,80273342496835),(323,121502813560914),(326,734156016010969188),(327,125358017388676),(328,896305396087570564),(337,59928551669828),(338,454917444138770437),(339,13503584177088541343790),(341,125358554316997),(342,116561924366468),(343,131957301805228),(346,56631426146372),(351,7248502869),(352,4649079464414407147566),(356,1148554810150944999),(357,126457663250566),(363,9194487876),(367,9408920467961177104544),(368,130857454854279),(369,9445881505701805949078),(370,1153061708313141438),(371,828755250236260497),(372,15053020595190753755202),(374,923326993851793540),(375,123160135106716),(376,8191340761509778399382),(377,932334193106534532),(379,463922444504588329),(380,986377388634980484),(381,6510190624),(382,119860593524899),(384,508966138299514948),(389,55531578957860),(392,9445818464106941358256),(403,38387453479846891496267846),(405,51132458647620),(406,55531914567716),(412,572024230469533743),(414,4169464116847886041154),(415,9408839390521353044118),(421,436900846203306001),(424,53331481591825),(429,2271892347914856037619194541916176),(446,8523595823),(459,14899929301),(477,22542538678277),(478,52232909922324),(479,140203236507823),(483,7584202769),(486,10773353456489376055300),(493,262472305979671137239970709570),(502,69826572509278),(505,62129789771824),(515,572024230469156911),(517,311992929939422362203222278210),(530,1148536666665377990),(543,508950742586228783),(544,119989097627488584571437060),(550,53330475032593),(558,99515802632276),(560,1153061707239112815),(561,32946955245681382145564691),(564,77380661294707545201705110),(568,1013431426018943123),(569,53332018872340),(574,131407277514886),(575,7969714098256210960517),(576,6789217026189516513348),(577,98966181036164),(582,62129655373872),(593,1117020816129425449),(594,1842008532686258180),(596,454889953395015685),(600,59243416400319521383055493),(601,10773348925400146034692),(602,123615875086332472095555588),(608,1639371844329701452),(609,1318928),(610,130307430383788),(611,1144045712428294318),(620,13503521126143398363182),(621,936835043887792261),(622,4685972950911753486402),(625,1121495269436481621),(627,14027382852),(628,69824827482167),(629,990879889489010821),(630,1144046262788087982),(631,5152328797761643523430703074508974),(634,982950687764386498554651525143),(639,572019281996062807),(640,122060220711095),(645,1044961018638082117),(646,9445818460806795624557),(662,69825297244231),(667,53332488618001),(668,1004420926618452022),(670,614085967227608363419791761556),(674,828755250706038917),(682,8892267488468502978696),(685,1148554810352263390),(692,1751936540138848260),(693,140203706269879),(694,26106216494),(695,1787965337157812228),(696,77380144857964065150337196),(697,1823994134176776196),(698,6789122477538799124550),(699,9408852906269715513494),(700,6107603012),(701,1193490186344906756),(703,3911128625126249611310),(704,972895727750643848),(705,3252501),(706,10537320595),(707,3318037),(708,9408839379524223475862),(709,77380144799410672119685280),(710,3252503),(711,89162190343223924555874370),(712,3911115110478942584878),(713,3350807),(714,3318043),(717,6510329873),(718,62128917037073),(720,3219749),(721,3252517),(722,9445854485756463677600),(724,3350821),(725,53330877685777),(726,3252519),(727,614084758006465190029912342648),(729,53332622934079),(730,26374651950),(731,14352044320389790793794),(732,26575978542),(733,14499618272979467206722),(734,27112849454),(735,27448393774),(736,14942340130748496445506),(737,26391030841351),(738,1148550411231920273),(740,3318085),(742,12064648055249806393410),(743,9150242665829321703544),(744,224307217989731),(745,14610298737421724516418),(746,123153758814262),(747,3726679202636424126496),(748,982950687764418027600803602470),(749,1148538315932745878),(750,3318111),(751,572024230469533775),(752,1044935730206638215),(753,1148550411231879313),(754,32039670540121858879045636),(755,80273342496875),(756,756685010740740136),(757,1026900988382969956),(758,954843394345042004),(759,1143994578694602878),(760,1080944183911415920),(762,77379554490089513927573649),(766,963850593599782998),(769,819735405523927094),(771,1008886589873487968),(773,657604719426961424),(778,1117012568181407864),(791,98965845491844),(803,131399223705680),(805,1044962120432017577),(807,1148541615004549255),(808,118209849516198),(812,1080924390957080656),(816,8043708269822869651590),(823,62129185357841),(836,7584129041),(847,62129789599785),(848,126455917502535),(860,1080990366486749295),(862,1144039658134085701),(865,67),(867,62128917086216),(870,828761844017274965),(872,495452590436704297),(874,1116972980930379896),(876,69825498669118),(902,12147581028),(912,6778740821),(914,7584178217),(918,56631157776466),(920,8523595838),(922,59379802611780),(924,53332622811168),(927,123710025072820),(928,51682885394454),(930,14899937495),(931,8892267485169968095374),(932,60480052568134),(933,12950091770787864870978),(934,12416122920),(936,62871706577752443885592712),(937,1148519072331514006),(938,454914145604108324),(940,1843415),(941,101167351906367),(943,69827176415287),(945,1220692),(946,26391030702085),(947,69825901322327),(948,1148550411701772486),(949,999885439275024526),(950,1153061708514517182),(952,12818186272),(953,1148550411634647238),(954,117660160016424),(955,972863841242349704),(956,12415582248),(957,100617462079638),(959,8302007697010540576904),(960,495452590638030889),(961,1153061707440652496),(962,572019282398552126),(963,72845344589573134576918664),(964,17114259637),(965,10134519894),(966,116558367064148),(967,118209849516195),(968,262463237633873295893512470532),(969,16711622710),(970,69822679760934),(971,8523595831),(973,243207025469734916),(974,2271904730338006202848682145497134),(975,990910679572709445),(976,123709555400902),(978,69825498636355),(979,55531511914578),(981,495452588020785190),(982,12645793054724),(983,55531042111558),(984,51682885673030),(985,54431530385428),(986,62128917299232),(987,140754603065559),(988,1080989267109191734),(989,62128917225504),(990,16711606335),(991,423386197419933718),(992,14966907031),(993,495452589698629654),(996,120411020517526),(997,55531511914516),(998,16711581796),(1000,55531042029576),(1001,69825498636343),(1002,125356405858373),(1004,1026920776303419446),(1005,67076383940677),(1006,98965710970961),(1008,62128917102660),(1009,59379802611732),(1011,140202498285725),(1012,122060287959063),(1014,69825297104947),(1016,436895898602676292),(1018,117661570228358),(1019,45633423851542),(1021,534850247008262334054359171206),(1022,72845455256526777146785932),(1023,86321730322579),(1024,140203706269883),(1025,508960090381090833),(1026,59928753053766),(1027,1004372544080191591),(1028,8117346603139205333137),(1029,990912325283455124),(1031,1148550411231936695),(1033,67077793423452),(1036,60480052568102),(1038,16711581780),(1041,1148550411634647206),(1042,62129655382057),(1043,118209647976595),(1044,4685981961960171290686),(1045,8523726942),(1046,1026919676926140436),(1047,9445746394417134698656),(1048,77380144799408473029337248),(1049,130857386434599),(1050,140754602934383),(1051,62129185521700),(1052,972878685320429701),(1053,101167217803421),(1054,62126970511368),(1055,62126970707985),(1056,4169324482717100138518),(1057,56631157776406),(1058,101167216762901),(1060,56630687973398),(1061,43985028849681),(1062,828762946817564807),(1064,1148541614534877334),(1065,140202632265839),(1066,140202631618623),(1067,62129655119889),(1068,9408668240540165488790),(1069,72846082459336082153635976),(1070,56631627399206),(1071,56631627538470),(1072,8523726910),(1073,140754602934335),(1074,9445881505698315427862),(1076,47832917008403),(1078,53332421550148),(1079,572010485097603104),(1080,140754602877118),(1081,45633893752854),(1082,140203706212542),(1083,8191210140627239051399),(1084,463924642386993193),(1085,572019281996062790),(1086,62870636594536924620849285),(1087,53199119357155448965939336),(1090,62129185767492),(1091,15301746755),(1092,876636),(1093,972895730905170070),(1094,69827176046639),(1096,495452588557656105),(1097,118761685827767),(1098,59380406648917),(1100,140754602934455),(1101,7181475876),(1103,30239858483222),(1104,6778691661),(1105,6778658893),(1106,56631425687559),(1107,463926291117498400),(1108,59380540940324),(1109,463924644199129120),(1110,77380661380308928101482672),(1111,59380540940356),(1112,8523702366),(1113,572024229395554336),(1114,12147581012),(1115,55531578884132),(1117,9408956497308086419646),(1118,1148550411634589886),(1119,118210252169382),(1120,972895727079120967),(1121,6641575533350331662436),(1122,572024229395554366),(1123,7181475908),(1124,1153061708514443471),(1125,8892262985418631422092),(1126,1085494518219399313),(1127,5704917069),(1128,277331515939669833294834925634),(1129,15053047628335000698926),(1131,222108462751785),(1132,69822209974304),(1133,981902380337037398),(1134,567511831393255470),(1135,828761844017234005),(1136,91820294217736),(1137,7248535643),(1138,55530034888709),(1139,463926292258414633),(1140,999917878961037335),(1141,1153061708514517214),(1142,122408425186410819356295234),(1143,119688342092277903713206338),(1144,6510256195),(1145,1004420928631717972),(1146,463926291654434857),(1147,1148539964663324862),(1148,1080987069898653895),(1151,122060219670551),(1152,508962289740324932),(1153,7248511067),(1154,8117490718327281189009),(1155,8892267488468502978700),(1156,53331616104480),(1157,6778798157),(1158,62129320009813),(1160,56628540227631),(1163,7248584771),(1164,1148538315999994054),(1165,7584186385),(1166,9445881511752274337926),(1168,122060287959223),(1169,7969822201690503389317),(1170,1035946675980648582),(1171,118759605018759),(1172,62129319985231),(1173,972878685320413319),(1174,62870636653085369849487496),(1175,83722024154955344087973954),(1176,6789122481387224572037),(1177,91816133959767),(1178,9445818464103182475345),(1179,1035925232349929606),(1180,11546080100356),(1181,91812442480648),(1182,16711925975),(1183,8301863581822464721032),(1188,8302007711854417330324),(1189,140200014823574),(1190,17114521813),(1191,981901280825409620),(1193,1040432681274646678),(1195,69827176546359),(1196,122060287959175),(1197,67626743906372),(1198,69826572509239),(1200,9445746397716005191837),(1201,67077793497165),(1202,824251651279978631),(1205,72846082666534655126773920),(1207,614085967227608363418248200340),(1209,1013431976379072695),(1211,2150158270771006118239627001348102),(1212,56630687997974),(1213,62129789739056),(1214,69826371133527),(1217,1148550411231936702),(1218,140202162503791),(1219,55531511930965),(1221,7674633757517434462344),(1222,9445746396616225054880),(1226,9408956502256828285150),(1227,60480052568151),(1229,1144032512986611838),(1231,62129185644621),(1232,47832447107091),(1237,213311966978052),(1238,7969961814929628725395),(1239,53332622876752),(1241,1148541614467629206),(1242,77380144799411770892746909),(1243,222109872504895),(1244,10256777048639016419346),(1245,999917878961823879),(1248,38387305910397901178683438),(1249,267427088746545632187410563118),(1251,7969822195093433663633),(1252,1008926177124515936),(1254,495452587550883862),(1257,119687567288493311217205314),(1260,12752183477),(1261,130857387474983),(1265,12819243040),(1267,572019281996030000),(1268,69826572509246),(1269,463901001410486280),(1270,56630687957060),(1271,62129185620016),(1275,423386199232012307),(1281,25994340339658275512434692),(1282,3911169136079868846086),(1286,8781690619454541864968),(1288,104465886945446),(1291,968375085693042824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19822fcc42b0365 0x1064207864f0036 0xab618682ac8c0b 0x57433384df090d) (w 0x64c13982428c1b 0x120e071848284e7 0x18ba2e4c5c90155 0xf40c5461381de)) (q (w 0x18860ae82468317 0x3ea316c20511b1 0x21c09a46218c42 0x4d4198809c8c7b) (w 0xa44325464f810e 0x19861af894e8c97 0xd0c225879f05b9 0xa24145838e8897))) (q (q (w 0xa2e1bb83908513 0x254a1c8c37913ed 0x6ba06fc24f01be 0x20c04c466780c6) (w 0x19ae2df88d28133 0x1d4a120c19d0481 0x103c475467981ca 0x19f60c1885e881f)) (q (w 0x77a0d1c1a31151 0x62c0d5467f842e 0x1a0e0c189cc8317 0x168c34bc02302c9) (w 0x60c4f585b90356 0x19c08246ab899e 0xa241c884b48d5b 0x133415e87488513)))) (q (q (q (w 0x1abe1bc8392896b 0x13662a481f509b1 0x18ac30480e505cd 0x110606a844085cf) (w 0x196625584ad0cb1 0xb6c16a80250311 0x15bc22086ae8313 0xb5414f829713a6)) (q (w 0x1fda357c2b702b2 0x5ca134c269007a 0x1942be800b06f2 0x56416a82db004a) (w 0x1e6a005c6c3056e 0x21cc424417386f2 0x1f0c11a847a8afb 0x182609d86088d83))) (q (q (w 0xfaa362c29b1201 0x47c1878443078a 0x22d2364c09f024e 0x1a5438688c70536) (w 0x1c6c1a986588d97 0x1b961d2839a8cb3 0x12be25784ad08ed 0x1e4237ac4e10909)) (q (w 0x1c3611b870382f6 0x662387c3090981 0x1216243848500ae 0x22ba38bc9590595) (w 0x13240fc471d8536 0x5c16541f98562 0x13442a7472f865e 0xf843f3454f87fe))))) (q (q (q (q (w 0x1dcc02b88228e67 0x1cde44f828280af 0x13ba39dc90b0b21 0x192a277c2eb061a) (w 0x64c0e585e100e2 0xbf206fc0df049e 0x57424742fd87be 0x192e290862e8bc3)) (q (w 0x199400a800f0032 0x1cf6126878e8ccb 0x25ec1ea827f0879 0xd940ff474386a6) (w 0x1d263ac865683ff 0x198c4a686530e86 0x180c13185ef0c1a 0x3c00c825f117e))) (q (q (w 0x57424384c9002a 0x741f382fc8e87 0xbf600a800f0032 0x1ebc157846d0cb5) (w 0x11441a18365055a 0x10541d5815105fa 0xb0c158815b03aa 0x182c24581d909da)) (q (w 0x13243318653078e 0x3c00c815d090e 0x142c32d4151802a 0xd4c36284f705aa) (w 0xac40a8865702b6 0x218430686630916 0x121c26486530e86 0x149c324415182ba)))) (q (q (q (w 0x54632e815103ab 0x5440ae801501fd 0x7542f640ff8cba 0x54600a8019001e) (w 0x5420eac3070655 0xab632a81d98006 0x1cc41fa878b073d 0x3c2f683a70716)) (q (w 0x17ba157c0150032 0x17b415782fd929a 0xabe00a8019001e 0x22fc301826305f9) (w 0x5742f682af04be 0xabe00a800f0032 0x180c13188750bdd 0xab40ae825f117e))) (q (q (w 0xbf600c8015001e 0x18402e83450bc9 0x22843e887a705aa 0x125c14685e90536) (w 0xf542a8856709e2 0xac4294865f085a 0x19742f082af0bde 0x6400a800f055a)) (q (w 0x17bc214874901fe 0x6400a800f055a 0xcae3a58404851b 0x1e9c030805d0bc9) (w 0x14942f588a10fa2 0x30c11682530bd2 0x1d241ea86250c92 0xa3443087310652)))))) (q (q (q (q (q (w 0xabc158865f02b6 0x3c156865d0bc2 0x56e17e8019002a 0xe2c007878b0aed) (w 0x22fc301428d8756 0x64430825f04c6 0x5760ae8015001e 0x191425c84950cb5)) (q (w 0x195c1a9869f09ee 0x17bc26f828d0cc6 0x54007801902ba 0x1e2c1d1415d8992) (w 0x5423e815c851b 0xab432e80ff02b6 0x56e0ec866481ff 0x8da0aec6cd0e91))) (q (q (w 0x15bc0558223014e 0xaec2e985c10bca 0x197c32687211216 0xa94473885d08b6) (w 0x57412985e90306 0x180c29285eb08b6 0x5400780190bfa 0x3fc324815b02a2)) (q (w 0x17f4324873d0cca 0x5400c800f02b6 0x29e19782ca802b 0x3fe14a84bd0e69) (w 0xe220a8c3cf1205 0x1454442415b87ca 0xe6a0aec29b0446 0xeac3d041d98752)))) (q (q (q (w 0x10a439885ee855b 0x5414883a307ea 0x26ba157c38b0f16 0xe9c2f682fd86a6) (w 0xe841fa84171392 0x98c30180f70746 0xbcc14882f90bde 0xabe157801505da)) (q (w 0x1e2c1d4c4290745 0x5414882af0716 0x3fe1ec80fe855f 0xa361c582910519) (w 0x47a0ecc41503b1 0x238c1c7440580f2 0x149c317447d86ee 0xabc46d80030bda))) (q (q (w 0x5417c82ed05e6 0x56a245c64b0daa 0x157c475415b875e 0x13c268882a89db) (w 0x13441a3869e89ef 0x2e406385fc868f 0x15de061893e8a17 0x178603680670bf9)) (q (w 0x17a603580710bf9 0x229a306c0a30471 0xe420c3c45b030e 0x1bd2003c0070b1e) (w 0x8344bd458f8586 0x191610681aa8c4b 0x192e16a88c1086d 0x162a326c40d073d))))) (q (q (q (q (w 0x444090458b87c6 0x196e09f81ec8cab 0x126e2b0849b0a61 0x56a32ec50f12b5) (w 0x157c456415b818a 0xf54467843c8cbf 0x18b447685bc8cc7 0xcc418781b28ccb)) (q (w 0x1ef434243c38786 0x1bd6299875f0a9a 0xd7439ac3dd0365 0x162c39f85a508a6) (w 0x1cf62b081470766 0x114c22c83630e7d 0x1d0e1ef86288e7f 0x1d261b1835d0366))) (q (q (w 0x1d2e1d981470e7e 0x1a423a7c7970f25 0x1a743a7849b130e 0x20bc3c183f50d1a) (w 0x1a2c1e5874b0b4a 0x51c1d9873d0e7e 0x28428e84a08937 0x124c3d386908943)) (q (w 0x14c41b8849b0942 0x20743ac868d0766 0x128625c810e8927 0x1a743c183431049) (w 0x147434884b90942 0x1d3424d86990766 0x6ca249c5290926 0x4f22d2c36506be)))) (q (q (q (w 0x6ca2dac5b50b2e 0x434295898d0012 0x49c091802d00fe 0x26060814d0766) (w 0x18a400483cb0a81 0x147434885330972 0xb63ac868c8013 0x1d3439ec20d07e5)) (q (w 0x157416485310992 0xecc29480090d3a 0x126a004c51d0d22 0x1cfe34c82c98ac2) (w 0x243434940098012 0x1d2c24d86988e97 0x1a442ae851f0d16 0x1ae224dc0090a3a))) (q (q (w 0x1d343c987810592 0x1a4c28e86910a52 0xb2624d869d0012 0x14c42b0873d0d31) (w 0x1d2e28e86910766 0x1c40e5815f1151 0x20640bc874b0cd2 0x158434c86b90972)) (q (w 0x126c34e82c90a62 0x1a4c28e86910766 0x157424940098012 0x1a4425c810f0d3a) (w 0x72e39f851d0796 0x1b4307820f10ad 0x1fc1b742c98972 0x11644c684eb024e))))))) (q (q (q (q (q (q (w 0xecc164810d0a5e 0x72c004851d0d22 0x18a4060814d09e2 0x105448e81d880ff) (w 0x147c34580a10d1a 0x36004800d0aba 0x1a34372871d0d15 0x12e443d84ff0562)) (q (w 0x1264349851d0d22 0x19a4006869d0012 0x1a74299880700fe 0x19a424c8693001a) (w 0x2639f800900fe 0xfd437a841d0d39 0x1fe268857e801b 0xecc229814d0c51))) (q (q (w 0xf2c24940a1801a 0x38431740a18142 0x7661cf81cb81d6 0x2072164c0090905) (w 0x51c08480b3105a 0x2400681d90d1a 0x14ac16483b30a3a 0x191c24740098142)) (q (w 0x2861b081b2801b 0x1892164c30d0365 0x6ca249c6990d72 0x114a24cc35d06c6) (w 0x60641889b50302 0x114c22c840d0931 0x20c42c58734881b 0x6ca1d2c3a5081a)))) (q (q (q (w 0x148c345440d86ce 0x1c5c48c44598006 0x1a34001868a8937 0xfba27fc3ab075e) (w 0x120c09781170222 0x1b404a80670c5e 0x24e18783c30126 0xe6a04ac361026d)) (q (w 0xc0164117874e 0xc3c0d983dd0d16 0x83c0318a0c805b 0x1cea09bc6990cd2) (w 0x13f428785350412 0x1a42104c4b91026 0x1a543438209036e 0xcbc199831b0686))) (q (q (w 0x183c09b835f0c1e 0xb4199832f06be 0x4ba016c6990796 0x52c03b811d0906) (w 0x6e44ca869c823b 0xccc34785290796 0xf0c187802d06d6 0x45c34641378d32)) (q (w 0x23e417a83eb026e 0xc3c1e1802d06d6 0xbe209bc749005b 0x23c08f80b70182) (w 0x39c1d1812f058e 0xf0c0a583c50c92 0xc3c1f582f506da 0xf0c1cb813705de))))) (q (q (q (q (w 0x6e61f08628836f 0x10f40dc80950365 0x6dc34680030d16 0xb418783cb0686) (w 0x4ba016c1370d1e 0x15605380550106 0x25605982950709 0xe9c07380550739)) (q (w 0x10b401683c305de 0x2542c8412f8272 0x21841ff84d7023e 0x176c047825f0d3a) (w 0x39c02a876b0262 0xf1409783e10d16 0x1a1c1b081b3076e 0x10dc18783c30d2a))) (q (q (w 0xb4349843d0272 0xfaa02ac3cb0686 0xdb417a832f022e 0xc3c1e1842d00aa) (w 0x29c068804680ab 0x12641e282ad01ce 0xf0c2218181074a 0x15434784470892)) (q (w 0x1ae41e34047805a 0x1cbc30784250d3a 0xc3c3a181b30b4a 0x15601680470d32) (w 0xf0c02a88f90735 0xfaa02ac047061e 0x110c1b582f5074e 0x11e187804700aa)))) (q (q (q (w 0xf2c21e813905bd 0x1aac34f405589e2 0x25c00586af0406 0x24c0d98335023a) (w 0x4e430786290e66 0x10b421e84370a6e 0xf0c1a186950d0e 0x1a34001868b061e)) (q (w 0xf2c0168693008e 0xf94314408f8d0a 0x1a2c04780938d1e 0x23e023868d0006) (w 0xf740d983330aa1 0x1a2c18783c3088e 0x256023868d0006 0x23c04a80550d1d))) (q (q (w 0xb601683c30686 0x183c31487330141 0xf2c1a1843d0276 0x1a34001868b061e) (w 0x1560168699008e 0x1a3a047c3dd0931 0xb434c808f00aa 0x11c34680030d16)) (q (w 0x1a740da8092805b 0x1a34001868b005a 0xb61e58343008e 0x1a6c023c0090d1d) (w 0x156c0534055805a 0xf0c4ac891906d6 0xbd402a842d061e 0x1a32047c02d0d36)))))) (q (q (q (q (q (w 0x1a6c40e808f03ba 0x1a6c28e8691005a 0x138c346408f805a 0x1a6c1e58093875a) (w 0x23c28f868b005a 0x1a32047c02d0d36 0x23c34e893d036a 0x1541e183cb0686)) (q (w 0xfaa047c02d0d36 0x10b4187808f0a3e 0xb6016869b00aa 0x20a202ac5230d21) (w 0x1ccc345408f8996 0x942bd8064812b 0x18a2032c2d505b6 0x109c0d94095812a))) (q (q (w 0x21c0d940a18842 0x77c13588be814f 0x3463248217043a 0x163a08bc2950fe1) (w 0x13642a6411d8922 0x152419282d4825f 0x26209bc3ff068a 0xfc114418180ce)) (q (w 0x10da0dac2d505ba 0x6e61ff81b7868a 0x114a037c06f10f9 0x91a0eec457005a) (w 0x32404540f381e6 0xe9c050839e8117 0x8241f486288413 0xac416c420981ce)))) (q (q (q (w 0x85e1c482930742 0x2ec317804d0741 0xe9c104808b042e 0x1dfa045c0e700b6) (w 0x1d8c3bb40bb818a 0x22c1bd82098c52 0x772045c3a701ce 0x7d42c84217828e)) (q (w 0xbbe299854d1056 0xda026c04d0131 0x21431781df02d2 0x27c04b830d0106) (w 0x50409081130426 0x1a6204cc07b0c92 0x26a186c69313d2 0x9fc11e432f8106))) (q (q (w 0x23da13fc9eb0306 0x16421afc7f5066e 0x122c2f8436d8cc6 0xe6e2fb870e872f) (w 0x1a321d2c4ff0d35 0xe9e345869b0006 0x28121d6c5130f29 0xe3401f823d034e)) (q (w 0xc0c18382dd03aa 0x38e07186ac834f 0xe4c15882cd0019 0x3623584670a2a) (w 0x1ce421c82670875 0x8e402c823a84cf 0x43c0d384fc80b3 0x134c4e08255069e))))) (q (q (q (q (w 0x1d7c194840104c6 0x16c22541a78a66 0x2ec06281dd08a2 0x7cc11e80d3074a) (w 0x18a41f281430cd6 0xe9c3438695034e 0xca41fa82630a52 0x1f4c34785330ebe)) (q (w 0xa8a062c68d0d0a 0x7542b9810f0532 0x69e26b84dd0b7a 0x12b439888690802) (w 0x56415b822f000a 0x1cb41bb81a68533 0x56414c85470722 0x8bc00284ad056e))) (q (q (w 0xa6614f82d4834f 0x75408783051009 0x51c1d9825083ab 0xa7e210893c84a3) (w 0x2ea151c14b09d5 0x241d240bb875e 0xcfe215833e8607 0x11a21a7c4ad0cd5)) (q (w 0x5040174393802a 0xc5618a84ee805f 0x1cda1d2c29b0ea9 0xfd414643c384c2) (w 0xbbe45882ee851b 0x7460b581d10389 0x49a1e2c4070b79 0x7dc2424035806a)))) (q (q (q (w 0x103a0fbc507090e 0x107427643dd8abe 0x101e1ae834087df 0x180a207c011072d) (w 0x49a210c2911126 0xf7c4b04425861e 0x110e15882ac884f 0x14b2223c2270e05)) (q (w 0xc7c41544498646 0x7d423d444b8642 0x4fc17841f583e2 0xc3c22b44698846) (w 0xf7c1e4446b88a6 0x60c32243c9822a 0x122e03c81de890f 0x38a134c03b04d1))) (q (q (w 0xdd410340e3828a 0x81e1c2838106e6 0x12661d580e110a1 0x145448582a50bc9) (w 0x54c2c989b889b3 0x14641b9837505d2 0x79c18c84c482a7 0xc661fe837c83cf)) (q (w 0x75426a875f12ed 0xde41bb8511056e 0x162c30281dc86ef 0x24ec244437d8abe) (w 0x6ba168c2b105a2 0x204c0f9865d05a6 0xb4423e83db0b22 0xc844518353094e)))))))) (q (q (q (q (q (q (q (w 0x1a341f988250992 0x1a1c34a868b0116 0x12e427881a108be 0xc86294820d0d26) (w 0xa8c20a830303b1 0xf2c1ea860f0d1e 0x12e414d8895107e 0x18a4294837b074e)) (q (w 0x129c16842a38642 0x1a2c045868d08fa 0x132445185910afe 0x12841f98825008a) (w 0xa8c34e85330bbe 0x117c34386950a52 0x1a4c25c84f10342 0xd4c0234045841a))) (q (q (w 0x11434d820d13de 0x11e166838e808b 0x68e25c81a307e5 0x544345815b0d1d) (w 0x68c451833d057e 0x22bc1498629104a 0x11602284b90d0e 0x5461ea808b0d15)) (q (w 0x68e25f83d90a81 0x65626484df0329 0xa5e14b88a305b9 0x6b60b089db0359) (w 0x1512151c21d0cfd 0xb46314825701ce 0x54600481510d1d 0x271a0ecc2d103b1)))) (q (q (q (w 0x4e409d860f04ae 0x1a3c0a883990872 0x7660ec83f50012 0xb440ec81cb0741) (w 0x10a43cb869c83b3 0x224c342425787ea 0x10e4347425784ae 0x5461fa81510012)) (q (w 0xac432482d70ff5 0xd9c03d87d5009a 0x4ec0d9860f0c52 0x1a640a88139053e) (w 0x24347845f008a 0xe6419b81d90cd2 0x1f34045868b04ae 0x10cc332404d8e8a))) (q (q (w 0x147c048868a82a3 0x13434680090d1e 0x6fa026c51d0d22 0x145c43c409187aa) (w 0x1a2c1ea8092837f 0x24347804d0762 0x1362df839a8013 0x17dc17484c1057d)) (q (w 0x76603c87fc8127 0x95e161841312e5 0x1a3c1d584171241 0x2422c869a853f) (w 0xa7e14f82d18d1a 0xcc0adc15b0c51 0x402019c0c9020e 0xd8c159845107ea))))) (q (q (q (q (w 0xa4c14782d907c6 0x14cc083805b02b6 0x3940a380330ec6 0x11bc1bd808b0d1a) (w 0x1a4402286990606 0xce34e868f053e 0x1c84031844b06b5 0xbfc3ea87d105aa)) (q (w 0x19341ce81b30562 0xe9c0768257082e 0x11418180330d16 0x1a54347829f0d22) (w 0xce004869d0d0e 0x4dc32581510201 0x11434386950faa 0x11bc34888a10d22))) (q (q (w 0xcc29983d501ca 0x9942b640c98d3a 0x13041fa85f30e62 0x4740d982ff1242) (w 0x117c34e86950d32 0x4762d987308203 0x47447689b70789 0x1f240648101097a)) (q (w 0x43c3438695074e 0x2434583d501ca 0x326019869d0a66 0x5e4080c5a10965) (w 0xac4114848f0b96 0x1b1c16a806100ba 0x95209bc35308de 0xd4c34f815189a6)))) (q (q (q (w 0x140415881d482b7 0xfd41fc815b11a2 0x1a541da81b9023a 0xf54087842d0d0e) (w 0x1a7422f80090d16 0x2d2064c0c90066 0xe943d3802706ea 0x47447785830f96)) (q (w 0xf5406486911142 0xcc34e86870d2a 0x9f413340c98d16 0x1cc418c86870d2a) (w 0x324045868d07fa 0x254a019c69d0066 0xcc334822f0ef2 0x5ac06f403381ca))) (q (q (w 0x1d4c01940c9892a 0x32413940df8326 0x864337860e8193 0x7840e486990406) (w 0xcc06486910326 0x1c4309411d8c92 0x47606f811d0092 0x32024c0490c25)) (q (w 0xaba006c68d0972 0x34c00680f301f2 0x5a402481e10d32 0x1a440c9811d02be) (w 0x192401980df0192 0x36019864904e6 0x8bc00681a10ef1 0x12603088e4801b)))))) (q (q (q (q (q (w 0x12403082b10359 0x27c16480368093 0x18bc03680770c9e 0x1d8c05f813f0e66) (w 0xd2064c0e50c52 0xcc064809f005a 0x1b409f8763001a 0x18a405f862f00ee)) (q (w 0x49c1c38036806b 0x82401a821d02ea 0x394006806d00ee 0x2fc317813f0ec6) (w 0x82c33340358c52 0x5e40cb80350c1e 0xe3a01ac00d0cd2 0xfd401c839502e6))) (q (q (w 0x123c2ac835f0562 0x117c1178049006a 0x1a6426f868d0006 0x3433483a7008a) (w 0xd601980090d36 0xd601a82d10d21 0xcc1a989850d3d 0x3433480350d32)) (q (w 0x1a3c1818850801b 0xd401980ed001a 0xcc2148033117a 0x360198275006a) (w 0x5e450884930cd1 0x13c435c869308f6 0xfd41f64033801a 0xe9a01ac00d0d26)))) (q (q (q (w 0xd4004837b0a02 0x23c12f8032806b 0x1d6434780350562 0xdec0068693074e) (w 0xf1c30740338012 0xb7c2b581450992 0xe9c019869d0852 0xdec006800909e2)) (q (w 0x5143ee843c8067 0xb2c28040358272 0x20c2ac842909ca 0xd409a825d0c1e) (w 0xcc34c80e507aa 0x3434e842904ea 0x157c1d58216806b 0xd434740378852))) (q (q (w 0xcc34c869d006e 0xb542b28934806b 0x150c34887d50e3a 0xc540e840378012) (w 0x46c01b849d038a 0x1a4c324826b02ae 0x150c26382b106f6 0x34072824f031a)) (q (w 0x1404072824f048a 0xde004837b074e 0xb2c0338051012d 0xbc03c821d1196) (w 0x76a017c13f01ca 0xac4017860f06aa 0xdc33486290746 0x39400686490d1e))))) (q (q (q (q (w 0xe9c01a80330d32 0xe9c3ac800906f6 0x11fa017c00906f6 0x24dc06840358182) (w 0x90201bc00d043e 0x27c096810300e6 0x60449280370136 0x183c1b3807b120e)) (q (w 0x1a3c314813f0b36 0xbc1fa84170142 0x241bd800d074e 0xbe019869901ca) (w 0x99435081d51381 0x1a1c34a882b0a96 0x1a2c04585330d1a 0xdda019c00d005e))) (q (q (w 0x210c3968515114a 0x7544e086870d2a 0x1a3434386950d42 0x135c017868b0116) (w 0xce019800d0d26 0x148c4a589330d21 0xcc34e800d0d26 0xbc345808b0d1a)) (q (w 0x7bc23d400d81ca 0xbe0fa828303d6 0xf5c21b83050a81 0x23440a987a68067) (w 0x18449c8384806f 0x7541ba82dd007e 0xdc08b834d052a 0x98c46286d90d0e)))) (q (q (q (w 0x1a2c1ea85410d2a 0xde00686850a66 0x11e2028c009074d 0x146428a823b11fe) (w 0x10f43d6827e811f 0x1a1415d82cd059e 0x1502050c3d5001a 0x145c2878911009a)) (q (w 0xdfc1dd80a108f2 0x60c04783810f4e 0x1a1434583d50d2a 0x7ec2ac404d801a) (w 0x1a444618491090a 0x34278868b0f4e 0x28634e869309be 0x8dc05fc2610ad9))) (q (q (w 0xa6c38787030be6 0x139c0fb40c9853a 0x34626f84910ee6 0x98413e89090b21) (w 0x22840248703046e 0x12dc06480d10d22 0x14441b983750a82 0x1a4c26f80a10a32)) (q (w 0x1a5434e8429009a 0xf5402884f10d0e 0x3433486850d16 0xe2c33484f1006e) (w 0x15d201bc68f00a2 0xef41d180b30562 0x4e4194840b01ce 0x3fc4bd843d086e))))))) (q (q (q (q (q (q (w 0xc343869506a6 0x1a7421483d5041a 0x1a3c34c80090d36 0x4dc14a8590809b) (w 0x124c4bd84c909a6 0x134131854f0db2 0x1a1c34a8259041a 0x1a2c00183a70d0a)) (q (w 0x1a3c01b8699008a 0x2434d800d0cd2 0x9401581b0806f 0x1361c887028057) (w 0x4144e9805b052d 0x22ea028c0d30882 0xfd4028823904be 0x1360248447009a))) (q (q (w 0x8ec13085170e75 0xfec1fb8051047a 0x16c46b81ae80a3 0x34c06b81050ae6) (w 0x1344d080510f7e 0x18a4024813f0ec6 0x1a5433e81950d26 0x96434e837b0d0e)) (q (w 0x1a3c01b808b0d1a 0x3434280090cd2 0x152024c03700aa 0x19a40248699008a) (w 0x1f4c3464045806e 0x1a14022808b0093 0xde01b800d0d1e 0x1a4c34888a109b9)))) (q (q (q (w 0x87c2828497093a 0x1a1c12e85650c1e 0x1a2c3478543006e 0x1324004810f096e) (w 0x54434c40458116 0x1a1c0878861008a 0x98c34786d90372 0x1032022c00d0d0a)) (q (w 0xf54022404d86c2 0x124347808b0d16 0x116347800d0d0a 0x1a641a483fb086d) (w 0x195404c40498d1e 0x183c0d9807300f6 0x1a2c3b1813b0e66 0xd241e583d50876))) (q (q (w 0x1a7401b86990092 0x18a409f831b008a 0x1d42024c68f07f6 0x183c10f8073009a) (w 0xd140d9843b0276 0xdc347868b0e66 0x4fc18d80450d3a 0xf5418e843680a3)) (q (w 0x18a402480510f62 0x1a024c68f07f6 0x110425283791092 0xadc360857c800f) (w 0x8f2028c00d0d0a 0xa9c02881550156 0xdc0d086950786 0x17fc2d88049008a))))) (q (q (q (q (w 0x146006868509e2 0x1441c682990311 0x174c17485c1000e 0x1a1c1eb85b70b8e) (w 0x10bc02483cf0d2a 0x1a141ea80370342 0xb6a003c68f001a 0x10bc00382b904d2)) (q (w 0x1e347800d0d0a 0x27c04e807b014d 0x14609f821f00e6 0x1a3c1a183550c1e) (w 0x1ccc003843b006e 0xf5434580450d3a 0x1642003c68f0c52 0x1a641e783d701ea))) (q (q (w 0x1a1c0068685000e 0x1e024868f0d2a 0xdc0d0874100b1 0x3434285c10b62) (w 0xf3c1eb80070862 0x1a1c02486950d1e 0xe4c03d85f880ab 0x5dc0904059824e)) (q (w 0x183c02c807900d2 0x34c399813b0ace 0xf2c022869d006e 0xf543b186290d16) (w 0x1c09c80090d1e 0xadc252801f00aa 0xf3c1eb82e90572 0xe4434a80490d0e)))) (q (q (q (w 0x1c218800d0d0a 0x9414440558d1e 0x1541ca82d505b6 0xf5c174800d0d0a) (w 0x1243438695079e 0x1a3c00384350862 0x1360268050804b 0x4ec30780518e66)) (q (w 0x1a2c3148007004a 0x1a7401b868f07aa 0x14401b4007808a 0x183c31480450d3a) (w 0xe9c003868f04ba 0x952012c0090716 0x21942a0827d1082 0x3541c6806480a3))) (q (q (w 0xfd41fb805101ae 0xd4c12e8437087a 0x3434286870ace 0x11434e80370342) (w 0x1c024868f0012 0x122a003c0250d32 0x10dc1a1809f1316 0x39c2c4821307aa)) (q (w 0x11434e86490852 0x183c0a5803700e6 0x22c34586290b36 0x9634780070d1a) (w 0x1a3404587bb0d15 0x12634c868f000e 0x941fa833b0745 0x146003868d0396)))))) (q (q (q (q (q (w 0x1440d983b70815 0x1d1c037809f00f6 0x183c039814b043e 0x10f41a1831f06aa) (w 0x18a402483d50cc6 0xdc34786870d2a 0x22c3458025008a 0x1092024c0070d1a)) (q (w 0x196c1b5862f0182 0x27c04b802d066a 0x159c1c9807900d2 0x162410980730012) (w 0xfd4003868d01ce 0x1a7409c8629004a 0x1a3c09d860f008a 0x9601b86490092))) (q (q (w 0x1f9c119802d1259 0x87c02680e708d2 0x4ec307862900e6 0x1a340248139004a) (w 0xdc022869d000e 0xdf2003c6490d1e 0x772012c007075e 0xc34684150756)) (q (w 0x2434d80250d16 0x1c0a380070abe 0xde1818006804b 0x1a34022c759000d) (w 0x2434d868b0006 0x255c0d380c48093 0x124045868d0a66 0x3434280250d3a)))) (q (q (q (w 0x8f2012c0090d36 0x98c0c1822111d2 0x1a3400180948093 0x2ea026c0090d36) (w 0x1a4415486290906 0xb7442b805b0972 0x1342d2860f0422 0xc34583890526)) (q (w 0x9434c80070d1a 0xb41a180090d36 0x1a6c34680030ec6 0x1074057402d8012) (w 0xc345862907ca 0x2434d80070d1a 0xebc345402d805a 0xb434680070006))) (q (q (w 0x114004869b0d3a 0x1c01b87a0805b 0x98c012830c808b 0x136016800d0d0a) (w 0x11bc43080450189 0x343428263009a 0x116004869b005a 0x1a6c016800d0189)) (q (w 0x1602004c46f0012 0xb6c02d8037028e 0xafc1de84f30166 0x10b434386950656) (w 0x9434c84d1000e 0x1a2c0ea838b0e62 0x114158802d0116 0x3434282630012))))) (q (q (q (q (w 0x98c4304007805a 0xb40068685000e 0x11d42878956800f 0xac400386930d72) (w 0x1a14012802d008a 0xcec0e34007801a 0xdac19880128013 0x19c04e80970626)) (q (w 0x1064014400d8106 0x9618387da8027 0x98c0c183ad0a95 0xb61f0880a8053) (w 0xde08880b7023d 0x67a022c0dd072d 0x10441e4404d83f6 0x1562d383cc80a3))) (q (q (w 0x1baa02cc3170989 0x18c2032c6fb0006 0x253a034c6330006 0x1b82037c8db0006) (w 0x18c2045c6f10006 0xccc1b5409587aa 0x27e21182f08133 0x262050c521000d)) (q (w 0x17426c40998626 0x164202ec29b05ba 0xfdc14540a7919e 0x2de25c8300815f) (w 0xe5a022c0450211 0x98416040bb81d6 0x111c11e40c584c6 0x32611780050472)))) (q (q (q (w 0x1a05dc0bb073d 0x3c405d40d18a4e 0x356073888a8177 0x51449389230089) (w 0x35616180d4808b 0x4ca06bc29b0ce1 0x332042c08504ee 0x444042c085080a)) (q (w 0x5c20740bd817a 0x37e1f3847107be 0x20da078c3290655 0x3e614d815d108a) (w 0x1e52081c4d104a9 0xffc103411b940a 0x115c0a683f0823b 0x48617a82eb089e))) (q (q (w 0x622096c0d312f1 0x10fa099c4b9097a 0x10ac31e4137913e 0x33e067800682a3) (w 0x126a061c0c3000d 0x10e20aac2f5083e 0x223427d415b879e 0xd94330416989a6)) (q (w 0x5ce292800682d7 0x1a0b3c167000d 0x32c003417182e2 0x5d611680068197) (w 0x1a05cc0b9000d 0x8ac00340c7818e 0x606129800682ef 0x1a0b6c16d000d))))))))) (q (q (q (q (q (q (q (q (w 0x5bc0034189849a 0x6363c4800682df 0x1a0cac827000d 0x117400340b18162) (w 0x67e4d68006832f 0x1a0d6c923000d 0x1dec00341b391be 0x71636680068373)) (q (w 0x1a020c041000d 0x276400341c79076 0x7462bb80068397 0x1a0edc50b000d) (w 0x12040034045808a 0x2f605e800683bb 0x1ba2003c0f9000d 0xeac0aa40f98142))) (q (q (w 0x78610781b082ab 0x14cc2a580f10e61 0x112c22482da81e3 0x5e40fc846c83d7) (w 0x57c25b84fb05b6 0x215c1ab81af0526 0x83c031883d03c2 0x7860d084f10a52)) (q (w 0x7d60d7883305b5 0x1642060c0c10961 0x177c27c88e3111a 0x7de29989631056) (w 0x2da0fcc15f02e9 0xafc2bf85910542 0x202406640b78972 0x1c0c2e18572840f)))) (q (q (q (w 0x12e412481648413 0x83e0c4824482cb 0x26d2109c0150841 0x6fc11b42178286) (w 0x8760c182b7037f 0x22420dfc183037d 0x8860df825f08c2 0xe92115c0690c81)) (q (w 0x184254422d916e 0x8b614d822c846f 0xe041c2830902a5 0x906476826682a7) (w 0x1642124c20d13cd 0x28437c424d9166 0x95e108897a84a7 0x36a12cc0c30219))) (q (q (w 0x1e5411e8043044e 0xd3c2c68183037e 0x203a021c2630b72 0x1dc46540db883a) (w 0xfe40ad40778096 0x99e1f4890482b7 0x6d2134c31f0125 0x284340426b8b96)) (q (w 0x9ce06886710006 0x9aa13fc2b10fa1 0x5f40db426b8b76 0x58c2cf85b702fb) (w 0x22841c283a5004e 0x19b433d886d07aa 0x19c40b9867701ae 0x228433841b781a2))))) (q (q (q (q (w 0xa260b9867701a2 0xf3401184430fa1 0xad42bc82e90b52 0x19b433d845b04da) (w 0x19dc06880d70ce2 0xa240db867502e6 0x8c11487d08517 0x16a42e583cd0002)) (q (w 0xcb41b982e90b76 0xc743e842298a2a 0x1de4086428f85ba 0x5341d580c30476) (w 0x167c2b4803b007a 0xa3c02d802302c6 0x14541ba832d0452 0x19c4336867b0a32))) (q (q (w 0x19dc06880d70716 0xa240db867502e6 0x118c05a403d8516 0x11941e685a70b0e) (w 0x88c01380d706fe 0x34433881730cee 0x98430680b481af 0x5d42b685870ef2)) (q (w 0x145c0b1859f0b4e 0x57c013867b01ae 0x19dc01e82230166 0x8b4068867102e6) (w 0x5cc33b80d10ce2 0x9c1398672804f 0x106c2fa40278c4e 0x1410485bc807b)))) (q (q (q (w 0xa3a06bc261045e 0x51400641b78352 0x258c13289c0801b 0x14cc26589e907da) (w 0x135420183268413 0x132c0cd42238896 0x8401f89388337 0x1f8a010c2dd05aa)) (q (w 0xf54351403f87aa 0x1a8c00186a484e7 0x16fc44688d88513 0x4ec1a8815b05d2) (w 0x73c013428b8a66 0x5be0b78026839f 0x1b520dcc0ed0371 0x332070c0e101d6))) (q (q (w 0x3ae2aa804b125a 0x9a14ac0030bd9 0x278c188406b80d6 0x62442c42998aa6) (w 0xca41a7429d81da 0x1fb4150c957053f 0x62c0d842a78a26 0x6c606886dc8317)) (q (w 0xabe38382a98006 0x186431180030c2d 0x624072884c8567 0xae60b986de856b) (w 0x41412880cb0455 0x62409c8759056a 0xc0ed42b581ca 0x2e40cb83ab0daa)))))) (q (q (q (q (q (w 0x4140858251018e 0x1852128c0e50312 0xbe405081db0006 0x65c17682f30426) (w 0x8bc06380b901fa 0xeac1154213802a 0x84c06c83af0766 0x62409c82b504a2)) (q (w 0x91c47081c68427 0x744013805b0312 0x17b2128c18901ca 0x17a411f800312ca) (w 0xebc0e8813904a2 0x1ffc0c480d90756 0x36610980e50186 0x213436a817101f5))) (q (q (w 0x6ec0e887ff01b2 0x30c00a818901ca 0x182431a40d98426 0x4140368031038e) (w 0x3640c48139018e 0x1ffc303403181ca 0x6240618105109a 0x4e407280310c6a)) (q (w 0x47439840fb81b2 0x18ec059824504be 0x1d8c06181890072 0x2e4321801d012a) (w 0x3940c680c30196 0xa040d740398062 0x16c4b780f302f2 0x364018884d003a)))) (q (q (q (w 0x39401c81050142 0x9c06881890272 0xe409d822f05ce 0x1cc200ec18901f6) (w 0x97c3ff85ef051a 0x54033896f048a 0x3ce0c480a1020a 0x3cc42687ff0c15)) (q (w 0xe4082801d01a2 0x63409c80fb0276 0xc407280d90312 0x9f43c2810e803b) (w 0x4e41a184550796 0xe614882ac8063 0x366459815b0b21 0xd2079c0e70751))) (q (q (w 0x52c49840358296 0x4e2af801281f7 0x302077c0ef0ffd 0x52401e40c180da) (w 0x47625682c0807b 0x1e720a4c0a11175 0x12b4062415b895a 0x6600c80bc818b)) (q (w 0x59205ec4d30205 0x50404241038956 0x3e0078076810b 0x88a03bc141040d) (w 0x8640134165857a 0x6ee10d802682e3 0x9a0b3c167004d 0x125c0134207893a))))) (q (q (q (q (w 0x86610f80268427 0x9a10ac215004d 0x1cc01341bd837a 0x1c6038802680e7) (w 0x9a0b6c16d004d 0x63c013421b849e 0x64e0c98026831f 0x9a0e0c1c1004d)) (q (w 0x60401341918322 0x7260e480268303 0x662013c1cd004d 0x6840ce41998342) (w 0x2c1a180ea833b 0x6620d0c4c300e6 0x6cc2f6419983f6 0x5cc2f5818101a2))) (q (q (w 0x181c156806e839b 0x3442f681cd07aa 0xbcc17c82ed0522 0x5401c406f802a) (w 0xe606882950bfa 0x2a405a892f0041 0x1c843e587a702c2 0x22841ea829b074a)) (q (w 0xa1401c86070043 0x1bc06885ed0bce 0xe40b985ea8073 0xe405086d48073) (w 0x8f40f982a68073 0x14cc13189570472 0x2a60a7885a80df 0x1c7a05ac21b0ca1)))) (q (q (q (w 0x5a42c841cd8142 0x14cc1eb83ff085e 0x6ec10a81de82d3 0x42c074803883f7) (w 0x1ac01c40ad815a 0x87e0c980b4842b 0x5d20cec9bb0339 0x73a063c0c702da)) (q (w 0x284157416d8376 0x88e4e0812e8377 0x20401c80891391 0x45408981df00fa) (w 0x195c0f681270246 0x60c41186fe83db 0xfd417b423982f2 0x93e15b8221047f))) (q (q (w 0x63e109818f0495 0x27aa125c1830f55 0x482128c0630416 0x5bc236412186ba) (w 0x34c4d94285840e 0x60c110823d0562 0x4401c428d882a 0xd74008c01b002e)) (q (w 0x27404c8096802f 0x132410084fb0406 0x1ac03880388037 0x2662948566812f) (w 0x167430880730035 0x21c43db813f04be 0x26435883530c56 0x74c13a826e813b))))))) (q (q (q (q (q (q (w 0x80610d80ed10b2 0x27604c8015013a 0x5404e82010d4d 0x6ec37640998132) (w 0x8060c68288813b 0x5bc24f40998132 0x132013c1c9004e 0x5c42ab8027001a)) (q (w 0x71c30480730036 0x4e4073839302ce 0xd4c17e843d07ea 0x361ea81810a52) (w 0x1c440b781c70c7d 0x14a40e28567001a 0x152006c181045e 0x21b436385c10046))) (q (q (w 0xa6c19684bb1252 0x5cc377845b0e3a 0x1400686f10dee 0x360018659045e) (w 0x15d200dc167038d 0x102c3b1813f0646 0x10f417d83b9012a 0x18c2013c3530f6a)) (q (w 0x4e41c9804d8036 0x23cc0738567004e 0x142a185290716 0x1b9c32c8181045e) (w 0xcf2013c099001a 0x246c1e3830907ee 0x1b6c00589ed0b36 0x1b843738353004e)))) (q (q (q (w 0x2641178005001a 0x1c1400382708017 0x2e0c0800b0dba 0x5bc10c8073039d) (w 0x363548611040e 0x5cc0b381c70c6d 0x60400a800d053a 0xf540c0825d038a)) (q (w 0x1cc0a580ac801b 0x18641da82890c66 0xf54063825d001a 0xc00585290302) (w 0x9e3c38010801b 0x18e4385816f038d 0x16fc1308283030a 0x7140c086c30126))) (q (q (w 0x10f421c8889063e 0x13c40c083d50cc6 0x42006c00d0016 0x285a02ac33f013e) (w 0x5cc30e809380e6 0xa4c14240958302 0xfc1c28637096e 0xf5404a80b30186)) (q (w 0x1bba01fc181038a 0xfc0b980958366 0x4e409d818107aa 0x360058003001a) (w 0xe201fc78700a9 0xfd406380e30032 0x97421c86170986 0x61c4558591079e))))) (q (q (q (q (w 0x30c0b986df08b6 0x1adc37182fb0c62 0x1d8c04940998302 0x26409c813b0c2e) (w 0x24e00686e10302 0x4ec30b81a10c61 0x1b6c0c686a30132 0x1b84329800b0126)) (q (w 0x57c0e3400b801a 0x116c1968635001b 0x1bfc0c081730dfa 0x1d64005c00b0dba) (w 0x2660b986ee8127 0x22c00186f7121a 0x1724099409f8126 0x270a056c3571236))) (q (q (w 0x116c25c84cf08fa 0xae415b8997096a 0x1b8437380930db6 0x27e04f86e30d6e) (w 0x4840a6846b0021 0x10542af83ab02aa 0x4ce20a89828243 0x14602888c90021)) (q (w 0xa6c136800d00d1 0xc0c081730dde 0x332006c0930116 0x8ac00dc1810036) (w 0x157c294841d03ae 0x27c00680930ca6 0x544008400b8016 0x5b2006c14508d2)))) (q (q (q (w 0x4ec401409382ce 0x123405384fc813f 0x53412c40a7857e 0x64c10d8678819b) (w 0x157c20a88ea82a3 0x43406e809682ab 0x1a9c0e286a8812f 0x2c0c0821f02e6)) (q (w 0x1cc0a58a1681bb 0x60406180410c3a 0x1040e286368083 0x1061ea809f0302) (w 0x1e9c14d817d0451 0xe2c02087111142 0xf54444822f000a 0x374005846f02e6))) (q (q (w 0x1ce0c080068083 0x10438281730dfa 0xe7c07e81748083 0x63c0ef81670126) (w 0x60407384291002 0x10400a84df0426 0x84c3b440418016 0xc3ba80948127)) (q (w 0x27402083d502e6 0x2563ac80418082 0x5cc3778775000d 0x1e00180950dee) (w 0xa6409c812500d1 0x1db40f3825b0abe 0x78c28181fb00b2 0x79400883630622)))))) (q (q (q (q (q (w 0xf742af815502e6 0x5400384df0426 0x2a003c0410016 0x13c062404182a2) (w 0xd642ce82570876 0x6a02cc13b0422 0x18c44798095877e 0x1c00580150a86)) (q (w 0x6043b18044813b 0x14a41da80590c2e 0x2c23786dd0dce 0x1c02086a3013a) (w 0x107404a86308083 0x1c020800b002a 0x24c3e081088083 0x6040618095027e))) (q (q (w 0x27429483b50c62 0x1c00a800b0082 0x1e005804107de 0x472005c0030ded) (w 0x25ec02781ab03e6 0x1163b882448083 0x60c11e88550d05 0x1663d68472809f)) (q (w 0x834049c83512f5 0x27608180a6812b 0x121c4f584cf0046 0x25204fc20d0496) (w 0x10a400385290ace 0x8f401d87ac812b 0x3f61dd80dd835e 0x12f4205817b077a)))) (q (q (q (w 0x209421b8329023a 0x83436183d50d3e 0x49600e8538823b 0x27610680f50139) (w 0x132439e4151890e 0x159c0b985510dfa 0x10a400380950a52 0x1fa402740958eb2)) (q (w 0x840b98710809f 0x254382871b0d9e 0x1a9204ac119000e 0x46604a8003031a) (w 0x8c04e827d013d 0x1aec243820d13d6 0x46400180950de6 0xc04a86f1000e))) (q (q (w 0xfd4431811c813b 0xc2a1835305fa 0x11bc37985290ace 0x25408c86ed013a) (w 0x6aa04ec0070006 0x3a40bc81db03f2 0x97c0c482450486 0x1a9400e820d0506)) (q (w 0x27e04a80070006 0x121c4f5802302a1 0x1d9402940e9841a 0x89c1ba851a80a7) (w 0x47602980d68233 0x14ec07485d10232 0x16fc05384b90a7e 0x1bcc35d80f50506))))) (q (q (q (q (w 0x1c04f8003041a 0x1a5c0d540e9812a 0x174c0bd85a3035e 0x3d615f848d014e) (w 0x5ec11b80dd02b9 0x29e07f80a701ea 0x4f40bd81010b2d 0x1bbc02981e10b6a)) (q (w 0x9f405384b90a7e 0x83400186f30d76 0x27404f842d01d2 0x2540058007012a) (w 0x23cc04986e68017 0x2c3738543041a 0x1b742948567000e 0xe42049c7590016))) (q (q (w 0x4dc06b81030082 0x18408380d30192 0x1b8426481f500b6 0x93c4bd83b5104a) (w 0x1b6c371854306a6 0x4fc06185290ace 0x18c4106818d0d46 0x2c36e80070dce)) (q (w 0x45404240418126 0xc9406240958846 0x1b8c1e380ad04a2 0x1c373818d0d46) (w 0xac41f409d8016 0x27c3818666813f 0x27443486b70dc6 0x1b6c106818d0d46)))) (q (q (q (w 0x2c00386e70126 0x27e11a84f4813b 0x29e3c688770071 0x136c275808701bd) (w 0x6404a816b014e 0x107400a86310ec6 0x2740208617028e 0x1662043c00b04be)) (q (w 0x16d409e817b0bb2 0x1a8c04e80870506 0x1adc371820d031a 0x24c36d8041085a) (w 0x2e003800b0dce 0x3ca020c01d0505 0x18440a281350012 0x14e412f80e704ba))) (q (q (w 0xf5412f81490a86 0x21b2004c5430a72 0x7c420581af05a6 0x198c21c88dd063e) (w 0x23c4004801d087a 0x1b2c1ea80070a86 0x150c2ea82010716 0x21e076820e8013)) (q (w 0x6ac01180bf1355 0x10e4134843c8127 0x16fc13e809d8cc6 0x2224130822f000a) (w 0x12c01f40ad87aa 0xfe30f863901ce 0x2c27880ad0011 0xf544448020815b)))))))) (q (q (q (q (q (q (w 0x24056822f000a 0x28c11d40ad800e 0x1b4437f40a3844e 0x143c2ac81490992) (w 0x8e404981ae817f 0x1c04003800b0dfa 0xa3c0d280a2818b 0xa6c11683750706)) (q (w 0x2b4062870101ae 0xf02051c009000e 0x15fc2c88373014a 0x142a180a30812) (w 0x17742ca8261045e 0x31445087010156 0x2b43768429017e 0x28e004800704be))) (q (q (w 0xac15287650f65 0x2400380c50146 0x2a004c003015a 0x2412f802b8266) (w 0x2406d800a8147 0x28e00180a30d4a 0x27ac0c187810125 0xb9426484df0116)) (q (w 0x157c12f802b0de6 0xc05180070016 0x1b401c40098012 0x4d400687870106) (w 0x1844073804b0032 0x18ac353844d024a 0x150c1418139003a 0x240058007002a)))) (q (q (q (w 0xec04780588057 0xf5402989eb0306 0x20e033803880b3 0x187c01f819500da) (w 0x1b43c3403f8c72 0x1640a4803e811f 0xf5444480530192 0x4e40058015089a)) (q (w 0xac00480070506 0x24e429824a807f 0xfc04981490dfd 0x10a40158009000e) (w 0x4a418781d88057 0x74c03b803f87d6 0x8cc0618095010a 0x1a9c22681250c22))) (q (q (w 0xa0c09c801d0c56 0x2c00380150a86 0xfa049c02b0012 0x49c08f803f812a) (w 0x18e411980790186 0x662051c0150c3e 0x1da02bc82300ae 0x18740618085007e)) (q (w 0x5411982770c6e 0x16405180570042 0x4e411780050016 0xa0c1ea8889089a) (w 0x3242148009000e 0xac1ea888900a6 0xfe0498009000e 0x60c0df88ff0479))))) (q (q (q (q (w 0xd0c163834080b3 0x45442580390022 0x7b430d808100fa 0x65403b81270246) (w 0x14641ba870c8103 0x8dc04083cb06fe 0x4e400280c30536 0x5411982770e02)) (q (w 0x1bfc02b86fd09be 0x24141863500b2 0x2c0158093045e 0xae214803f000e) (w 0xfe141801d0d49 0x1e1c03d80370bc1 0x3413b8076806f 0x254069803707d6))) (q (q (w 0x14c02580c30192 0x1864319803f07aa 0x1bcc141844d0272 0x1c00a802b0dda) (w 0x3600180090016 0x7431589b500a1 0x2c2af82830272 0xae004800d082a)) (q (w 0x2401580410511 0x55409086388057 0xac005855f051a 0xde0048007001a) (w 0x132426f824b0115 0x154201fc0070016 0xdc01f800b0abe 0x1074004800d0056)))) (q (q (q (w 0xa0404e4009801a 0x8447883d50b7e 0x81436588f1001b 0xae13a80868043) (w 0x8bc00282050019 0x1a006c3d51112 0x2400584f10042 0x1c840db85908043)) (q (w 0x2284102829b074a 0x235c14785c0806f 0x1afc116829b0352 0x241e888a10e02) (w 0x8400381730dfa 0x1c040b986fd006e 0x2400380210d7e 0x1c74251850c8043))) (q (q (w 0x178c308403788be 0xfc20a8898807f 0x2c004855f0416 0x187a01fc0070042) (w 0x2c2f183ab009e 0x82c01f8415000e 0x5540108009000e 0x26201fc0210016)) (q (w 0xc1018529006e 0x14a415983690abe 0x2c00480070416 0xde010803f0116) (w 0xa6c2c8805b051d 0x1a415f80a91142 0x124425b81e70dde 0xdc26f865f0a12)))))) (q (q (q (q (q (w 0x1bcc102855f0406 0xacc1b480030d76 0x1c1058529007e 0x2600580210012) (w 0x86004802b0d45 0x185c151808f014d 0x4c402a811104a2 0x97c09f80e70b12)) (q (w 0x1c004800b002a 0x24003863100b2 0x84004854311e6 0xae00486e10043) (w 0xde004818d0d45 0x185c105805f13d5 0x1e340988111014e 0x87200fc01f027e))) (q (q (w 0x5fc2b9801f04be 0x60c4d086b70dc6 0x7e004800702b2 0x3e007806d004d) (w 0x8cc094806710fd 0x25400780a70072 0x12c00c80c3010a 0x7c09c813b0c2e)) (q (w 0x1b8400580150c62 0xac36d86dd006e 0x1b6c01b823f0012 0x2400386e10056) (w 0xc3c025809a803f 0x1dc03c80110252 0x185c04a88cd010a 0x97c13b8233089a)))) (q (q (q (w 0x18c4061813f0292 0x5400f800b0db6 0x23cc00480070dba 0x7e00485430db6) (w 0x2bc2e083fb0695 0x98405585b9013e 0x9e105844d06a2 0x70c03380790d91)) (q (w 0x3c05380390466 0x5404a804b0032 0x9a007c13f0186 0x4ac08f40198276) (w 0x1ec197809b032e 0x108c215801106ce 0x185c0a0804b001e 0x5400f86310032))) (q (q (w 0x1c35b86e30016 0x3e01b80090dba 0x88401082b70db5 0x3c2af8009083a) (w 0x1e01b80070016 0x2400383ef0dc1 0x2534003c00b001e 0x2e1b080108013)) (q (w 0xd3a007c1910169 0x3ec01c401983de 0x85c008401f81c6 0x4e0a180130abe) (w 0x1fa010c3d50dcd 0x540ef402789a6 0xde00a804a8057 0x1da01fc01502ad))))) (q (q (q (w 0x54075404b802a 0x6e00a801a809f 0x173a00ac0150129 0x1c40fe405180da) (w 0x27ac38c40558212 0x188c1ee80630416 0x4e20e85c50026 0x1ad202bc05b04fd)) (q (w 0x4ba02cc6a50012 0x1c0202fc5fb11de 0x1afa031c4ad12fa 0x2438440678f4a) (w 0xb8401c406d8dda 0x5e1b1801680ef 0x1b6405e8169021d 0x18ca03cc8610e62))) (q (q (w 0x1baa004c6430012 0x112c16a407b800e 0x99c008407f8892 0xfd4024402d805a) (w 0x135426b80428093 0xa843cb40298052 0x2092021c5330c5a 0x7542c8408184aa)) (w 0xadc01781650ece 0x5f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,1491011),(3,17114497145),(4,85770363674710),(5,1085487370991141009),(6,4132507568407730069545),(7,118209782013992),(8,14631420108),(9,5172628540036744164215713855627305),(10,1148538312040022161),(11,132506252427473),(12,504464188006580273),(13,140199410769960),(14,1499169),(15,6789108966739917553809),(16,1080980466318450781),(18,8187912261),(19,38387564236882973651804226),(20,38387527320875178358399017),(21,12483674284),(22,7859240804894974836881),(23,4685950432913415225376),(24,77379554490038380328001569),(25,67076719624269),(26,972863841242325125),(27,1148550408010178705),(28,9798992004),(30,1153045214430617745),(31,12819292332),(32,12281430064),(33,4685977453959275946016),(34,828762946816835616),(35,423386199232225349),(36,65289926931155454442004521),(37,9408830365177941754001),(38,954864287682822184),(39,77077913267912831851962504),(40,1116972981668618360),(41,414377898183827461),(42,614083548268930282763949375528),(43,109410601705557),(44,819724409534857270),(46,32040260844942165887533097),(47,65799361959464222890633451597034258498),(49,123153826013271),(50,1144031967324389497),(51,123153825849411),(52,117661972529273),(53,9195020328),(54,1008875593884500054),(55,572018732172763158),(56,9195003944),(57,62129185660968),(58,828762946817482846),(59,1071984270166343812),(60,4685981959760745349182),(61,116556689252436),(63,8523472964),(64,34155475178377397477425193),(65,80274080735364),(67,14429962423),(69,1035945576267456614),(72,53332153114692),(75,7969822190145027342376),(80,249),(88,14429667475),(91,34156065568767197454024750),(92,1220755),(93,1080985970856878212),(94,4685981962510329921602),(96,882795697455374469),(97,1286293),(99,12349120552),(101,1745045),(102,1013428675763478664),(103,14295474325),(104,213),(106,127008090284239),(108,314473646127131470590357389344),(112,1117010915222388856),(119,100615851245715),(120,314468810054886610900305330238),(124,14228062292),(126,2287643989510520619029),(135,8523710556),(139,53332018872397),(141,314468810276089894004639203334),(142,262471096758582004296572018706),(150,83020040822869),(169,21103705478203434309998731613725712404),(173,277332120254960645426268094510),(177,160531382312964),(179,11611185192),(185,229),(186,12349374612),(187,1515685),(192,1515560),(196,1515703),(197,88859811120687052333850660),(198,2089143),(202,14429692051),(205,572019281995743270),(206,69521425955105633276846121),(207,972895729361354899),(209,67076987985997),(211,572018182484320311),(214,972878685320388741),(216,15033172052),(217,101161848504405),(218,12027736550504988786756),(220,14429905071),(221,15033172055),(222,97317853143080),(224,128104178720808),(226,101161848545365),(227,12349374621),(229,1556663),(230,983147),(232,1013411081765437576),(234,8523456582),(238,828717863283630148),(245,8523472904),(251,4685981961960507129922),(254,136349576364152),(255,8302034751047588880529),(260,4685981959761148174402),(265,132506789404712),(266,80273543823400),(269,12416639016),(271,127008022913064),(273,498194489141418298304464237555096186535982),(274,572013783363805225),(277,136353804877980),(280,572010484829167671),(288,1002769819127077421720738840608),(292,572019281996029993),(294,2576168109073461070132101417123872),(297,14362280022),(302,6510313489),(309,2150187984959095424155178775380034),(313,954863183070994486),(316,9150598491985956544632),(323,121502813560914),(324,963886880704634934),(325,4685950429614276362257),(331,6778626056),(335,504464188006719534),(340,123153423269975),(341,125358554316997),(342,15101255878),(345,1117010369560313872),(369,9445881505701805949078),(372,15053020595190753755202),(375,4685896382570457301058),(381,6510190624),(389,55531578957860),(396,69825498636335),(412,572024230469533743),(414,4169464116847886041154),(419,69826572312617),(438,262472608100423055157529788448),(479,140203236507823),(503,140203907670241),(505,62129789771824),(515,72846562295392469364818062),(531,9445746397715938082973),(544,14647106643980540108804),(565,9445746397715736666272),(588,140202833797267),(592,69826572492892),(599,7181492262),(609,1318928),(628,69824827482167),(635,69826572312624),(670,614085967227608363419791761556),(694,26106216494),(695,1787965337157812228),(696,77380144857964065150337196),(700,6107603012),(703,3911128625126249611310),(706,10537320595),(712,3911115110478942584878),(725,53330877685777),(726,3252519),(727,614084758006465190029912342648),(730,477434340146683920),(732,26575978542),(734,27112849454),(735,27448393774),(737,26391030841351),(742,12064648055249806393410),(745,14610298737421724516418),(747,3726679202636424126496),(784,101167352086678),(790,69822142816288),(806,1013430327178879126),(813,14765236371),(836,7584129041),(862,1144039658134085701),(865,67),(866,62129185759317),(869,107),(876,69825498669118),(902,262463237892168250270029070340),(912,6778740821),(914,7584178217),(920,8523595838),(940,1843415),(941,101167351906367),(945,1220692),(963,72845344589573134576918664),(970,69822679760934),(971,8523595831),(979,55531511914578),(988,1080989267109191734),(1001,69825498636343),(1004,1026920776303419446),(1008,62128917102660),(1042,62129655382057),(1051,62129185521700),(1052,972878685320429701),(1055,62126970707985),(1072,8523726910),(1078,53332421550148),(1079,572010485097603104),(1091,15301746755),(1101,7181475876),(1104,6778691661),(1122,572024229395554366),(1124,1153061708514443471),(1146,463926291654434857),(1163,7248584771),(1173,972878685320413319),(1188,8302007711854417330324),(1195,69827176546359),(1198,69826572509239),(1205,72846082666534655126773920),(1212,56630687997974),(1213,62129789739056),(1229,1144032512986611838),(1231,62129185644621),(1248,38387305910397901178683438),(1281,25994340339658275512434692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x12613180490e61 0x7a042c6cb0051 0x1844047c1950186 0x39c139825d0c56) (w 0x43c05e88608127 0x504027409587aa 0x24ac0d68038809f 0x20a04cc0c30296)) (q (w 0xd60618107006a 0x12bc001802900c9 0x2182014c183000e 0x101a032c731053e) (w 0x106c2708089058a 0x1ee03d86e88107 0x1bea044c06d0e0d 0x22204dc6f9000e))) (q (q (w 0x30c320409d8376 0x12fc2b7805e813f 0x1e540878061044e 0x7cc21881af0b86) (w 0x1944628043040a 0x214299879710c2 0x98c37186df000a 0xa2a021c1730d46)) (q (w 0x41430b805b03d6 0x1d8c0ca813f003e 0x39c02181810c62 0x7e00280d10dc6) (w 0x7c021c0d10db5 0xbec12085bc803f 0x7e00f81b080bf 0x17a026c1890099)))) (q (q (q (w 0x21c01f804d0c5a 0x1b2c06886b7003a 0x7e0d88043003e 0x1a8c131800500f1) (w 0x6c400f80d10dc6 0x1b84106821e807f 0x97c00e819b0506 0x3b41238179010e)) (q (w 0x7c068804d8312 0x15c200fc043007e 0x4140b381bd0382 0xa2c05984c302ea) (w 0x159446281530992 0x14cc1ea854110c2 0x98c00286cb0a86 0x5cc0c0801f01ce))) (q (q (w 0x1c4401081b2807f 0x7c1bd8181007e 0x604049402182e6 0x7c1bd8021007f) (w 0x54c0bd80fc8043 0x15040068065118a 0x98c365853307aa 0x7c0028043810a)) (q (w 0x10cc02e405f8042 0x16443d382ef0c5a 0x21b413988a100fe 0x1aa4002837b0fb2) (w 0x1b2c010805f02e6 0x22840784021803e 0x1c04131805d8e42 0x17e35381730dfa))))) (q (q (q (q (w 0x8600f80050042 0x8413186d90129 0x1732030c01f000a 0x92441281b50976) (w 0x1f644368353068e 0xdec03086a9007e 0x7c3658021000a 0x7c002805f02e6)) (q (w 0xfe1e985d68043 0xaa02fc0f700e9 0x2c40ba825b02ce 0x6e406380390172) (w 0x3e10d800f010e 0xdb202fc18900bd 0x18b4361805f07fe 0x1b2c007801d10de))) (q (q (w 0x23a02fc021003e 0x186c31a80ed0312 0x97c00782830416 0x8402f801d010e) (w 0x6040e286ee801f 0x17e376802182e6 0x17c1ea84a10085 0x1bb400f86ef0d76)) (q (w 0x932021c173001e 0x18b401f886f0a66 0x1bcc37786bb0042 0x1a940b986ed003a) (w 0x3e00f800f0086 0x3a00fc99f022d 0xc6406c400f8142 0x18c1fe85330066)))) (q (q (q (w 0xa22010c00f00ce 0xe2c3e98021003a 0x62429e4021801e 0x8c404f86b30c82) (w 0x3c1c580210dd2 0x1c1a010c0a101a2 0xaa400740338142 0x3e01080330042)) (q (w 0x860b986ef0eb2 0x1c4a019c0d10dbd 0x25c084403f8142 0xebc0c081470087) (w 0xca02fc0cb001e 0x860b980210006 0x852019c173007e 0x39c0cf810b1072))) (q (q (w 0xfe1d58181028e 0x10b402e4061801e 0x1bcc019805d801e 0x172031c2630db6) (w 0xcc072875b0de6 0x18c14486db0302 0x18e06886c300c2 0x1e54011803b1405)) (q (w 0x8140bd81af0356 0x124011c06500de 0x17201dc6c304c6 0x15e417440498d96) (w 0x16fc3ec88a100fe 0x1b2c351804904ca 0x11bc0ce405d82e6 0x97c398806507ea)))))) (q (q (q (q (q (w 0x18b404381b9048e 0xeac00e80ed0312 0xeac01d805d001e 0x18c06886c3001e) (w 0xa4011403b8066 0x1b6c03186c304c6 0x72a011c0d10076 0xa24024802984be)) (q (w 0x1b0c01d86db0046 0x42011c0d10066 0x1c6406a827912d6 0x2841d5864d11ea) (w 0xac40738147082e 0x3c0508641055a 0x1c9a008c0610066 0x2522008c0110142))) (q (q (w 0x624320803b8186 0x3c1d586b301da 0x8c12980110142 0x31c2c280768023) (w 0x22c037821301a6 0x98c43081a70992 0x440c080d10716 0x71c0b386208047)) (q (w 0x344011828901ca 0x8e00881810716 0x51c1d780cb0085 0xe2c01180690087) (w 0x8e0088181001e 0x7f40e885850429 0x8c0078181018e 0x174a011c0230c82)))) (q (q (q (w 0x6ac0b0844103aa 0x100400c838d02f6 0x255c03780650806 0x14cc11282630f2e) (w 0x88a00cc0330022 0x16c14b81eb005e 0x16fc300800f03a2 0x1a400880330a66)) (q (w 0x62400e80e50c5a 0x34437180190512 0x8c001838b0d86 0x20c01c40198022) (w 0x44c015807d0b5e 0x51c32d8123024e 0x56c0f482870186 0x3c2a689570802))) (q (q (w 0x68c274864104c6 0x1c6401983710a66 0x1acc06886e9044a 0x6436980110046) (w 0xacc10580448057 0x1902017c01d0716 0x414017805101de 0x3440a380e5013e)) (q (w 0x44007802b0312 0x6605080190046 0x1b9a011c0550219 0x44393800301a2) (w 0x2ea008c0a10032 0x442788181018e 0xdba00cc00f0756 0x12e4046870b01aa))))) (q (q (q (q (w 0x115c23588250b6a 0x83414181390062 0x12b426983f50032 0x10b44ae88610e62) (w 0xeac131801109e2 0x13c42b18173001e 0x114a00cc5430022 0x15fc0a686db075e)) (q (w 0x13441fa86330796 0x2184398810f09a6 0x6437786f30972 0x158c361800f04c6) (w 0x5cc2a1801109e2 0x13442bf86a28033 0x43c0fb80d109a6 0x4427886cb0f72))) (q (q (w 0x6600c81730d86 0x134c26880b70c6d 0xec12f804d10c2 0xeac06880ed010e) (w 0x5cc0c48011001e 0x43c01381f68057 0x1bbc06884b90db6 0x5cc36586c30022)) (q (w 0x1b0c00c86cb0056 0x167c0b140198142 0x17c36f40278ada 0xae0b980190006) (w 0x9c28b80010235 0x2704012830b08ca 0x218439884ad09a6 0x14cc00c84b9021e)))) (q (q (q (w 0xac131801112ba 0xa0c01880808003 0x13dc26983f50802 0x410688610e62) (w 0x158c00c800f04c6 0x150c294801109e2 0x184401e802c8003 0x18ac06781430d12)) (q (w 0x1ee4144810f0796 0x3c00280010d52 0x13c42b180190716 0x5cc2a185290022) (w 0x3e3b181748003 0x1cc413d804709f9 0x119c18585151382 0x14cc19c88371136))) (q (q (w 0x9600880190972 0x245c012815f001d 0x86c01084b9021e 0x400c80030022) (w 0x57c0c4800e8043 0x8242dc85ad0316 0x83431688870e4a 0x4117801d0042)) (q (w 0x5cc00c80030022 0x1c4c03986e88003 0x5cc06880110002 0x2da00cc0a1001f) (w 0xfcc0e684d309a2 0x64106803301f2 0x14000801101a2 0x3c10680410003))))))) (q (q (q (q (q (w 0x28400080290022 0x1c5406880068003 0x1600081730e26 0x714007c0d100f5) (w 0x1600080050302 0x33401d80711335 0x1c04d83ab0012 0x604002806d0086)) (q (w 0xfc04440118002 0x400886f9000a 0x44001800e8023 0x4b403d400f8002) (w 0x40c080d10076 0x8c06883b48033 0x6041c5842d027e 0x7600780c30022))) (q (q (w 0xe417184450cb5 0x1c4035841d0036 0x1ec4bc80d303a2 0x274068814d0032) (w 0x6043958011003a 0x3c3208001001e 0x441f787188023 0x3c00287070e56)) (q (w 0x1cc39340058002 0x34407c8713000a 0x160508173001e 0xdc02787870015) (w 0x28403d400b8282 0x1c32007c0d10002 0x14c28c8375023a 0x141ea800d0f4e)))) (q (q (q (w 0xc02c84f1001e 0x439186d70e2a 0x9aa006c00f02e6 0x1f844bd8325067a) (w 0x1ca41068353003e 0xc36b8723001a 0x1438a86bd10da 0x360b98001001e)) (q (w 0x1af4006818903b9 0x1cac38a80030112 0x360b98001001e 0x39c1568057020d) (w 0x1c541d580c3029a 0x240b98001001e 0x26c000800f0006 0x3c000872b0006))) (q (q (w 0x12001c00d01a2 0x14400540098b56 0x3440618007002a 0x2c00486228017) (w 0x1c389829b032a 0x5cc068800f0006 0x34400180070c82 0x1c9c362800e8013)) (q (w 0x1c37c87130012 0x1c1c0b980d10006 0x2440688003000e 0x1c38387130536) (w 0x5cc068800f0006 0x133c26680b68013 0x1422d818308ee 0x5c22b400b801e))))) (q (q (q (w 0x10541d5814d084e 0x190400180090abe 0x360688003000e 0xaac07081770181) (w 0xeac04c81ff006a 0x53c00384150932 0x188a008c0d102e6 0x1c9c38980110d12)) (q (w 0x240b980d1000e 0x1c3208003001a 0x9e2006c0d10006 0x1acc20e80131192) (w 0x24001855f000e 0x12a008c0d1000a 0xf2c061841d077e 0x2c38c83710f4e))) (q (w 0x20fc159871f0da6 0x26c00387130536 0x14000800f01a2 0x1acc008872702e6) (w 0x3400180070012 0x8ac001818d01a2 0x5080d1001a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h28 h30 h32 h36 h44 h52 h58 h59 h62 h64 h76 h79 h100 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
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
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1171 85),Z2394,Z3825⟩,⟨Z293,(R u32 (R u30 Z1620 30) 32),Z2630,Z4031⟩,⟨(R u76 Z610 76),(R u37 Z1906 37),Z2903,Z4135⟩,⟨Z944,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3413,Z944⟩⟩,⟨⟨(R u1 Z37 1),(R Z1229 u96 96),(R u79 Z2421 79),Z3913⟩,⟨Z406,Z1729,(R Z2696 u100 100),Z4052⟩,⟨Z719,(R u37 Z1961 37),(R u122 (R u121 Z2976 121) 122),Z4157⟩,⟨Z989,(R (R Z2220 u105 105) u123 123),Z3489,Z989⟩⟩,⟨⟨(R u1 Z102 1),(R Z1388 u89 89),Z2468,(R Z3958 u14 14)⟩,⟨(R u76 Z496 76),Z1791,(R Z2776 u22 22),Z4086⟩,⟨(R u79 Z805 79),Z2009,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u79 Z805 79)⟩,⟨Z1031,(R Z2299 u173 173),Z3559,Z1031⟩⟩,⟨⟨(R u36 Z157 36),(R u32 Z1558 32),Z2547,Z4008⟩,⟨(R u76 Z542 76),(R u37 Z1874 37),Z2838,Z4117⟩,⟨Z899,Z2047,Z3307,Z899⟩,⟨(R u85 Z1103 85),Z2362,Z3752,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1192,(R Z2407 u15 15),(R Z3896 u14 14)⟩,⟨(R u79 Z344 79),(R u37 (R u1 Z1672 1) 37),(R Z2643 u113 113),(R Z4037 u26 26)⟩,⟨(R u76 Z614 76),(R u37 Z1911 37),Z2909,Z4140⟩,⟨Z959,(R Z2165 u105 105),Z3420,Z959⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1256 u26 26) u29 29),(R u79 Z2427 79),(R (R Z3944 u14 14) u26 26)⟩,⟨(R u1 Z415 1),Z1758,Z2700,Z4057⟩,⟨(R u79 Z764 79),(R u37 Z1972 37),Z3052,Z4164⟩,⟨Z1001,Z2255,Z3496,Z1001⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1393 u89 89) u123 123),Z2476,(R Z3984 u26 26)⟩,⟨(R u76 Z500 76),(R Z1813 u100 100),Z2806,Z4092⟩,⟨(R u79 Z812 79),Z2019,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 Z812 79)⟩,⟨Z1036,(R (R Z2325 u105 105) u125 125),Z3639,Z1036⟩⟩,⟨⟨Z173,(R (R Z1579 u15 15) u29 29),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z4017 u26 26)⟩,⟨(R u76 Z546 76),(R u37 (R Z1888 u5 5) 37),Z2850,Z4121⟩,⟨Z921,Z2057,Z3317,Z921⟩,⟨Z1129,Z2373,Z3756,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1202 32),(R u79 Z2412 79),Z3902⟩,⟨Z385,(R u101 (R u65 Z1698 65) 101),Z2674,(R Z4042 u26 26)⟩,⟨(R u79 Z645 79),(R u101 Z1934 101),(R u57 Z2924 57),Z4144⟩,⟨Z970,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3428,Z970⟩⟩,⟨⟨(R u65 Z64 65),Z1353,Z2439,(R Z3950 u14 14)⟩,⟨(R (R Z455 u89 89) u105 105),Z1765,(R u37 (R u21 Z2720 21) 37),Z4061⟩,⟨(R u79 Z773 79),(R u101 Z1986 101),(R Z3103 u123 123),(R u79 Z773 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u76 Z2265 76),Z3505,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),(R u76 Z1430 76),Z2483,Z3995⟩,⟨Z510,(R u36 Z1825 36),Z2814,Z4096⟩,⟨(R u76 Z821 76),Z2026,(R (R Z3258 u123 123) u125 125),(R u76 Z821 76)⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29),(R u62 Z2335 62),Z3663,(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u29 29)⟩⟩,⟨⟨(R u76 Z181 76),(R u79 Z1596 79),Z2610,Z4023⟩,⟨(R u79 Z551 79),(R u101 Z1892 101),Z2859,Z4126⟩,⟨Z926,(R u57 Z2067 57),Z3322,Z926⟩,⟨(R u21 Z1140 21),(R Z2380 u126 126),Z3774,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1220,Z2416,Z3908⟩,⟨Z401,(R u36 Z1725 36),Z2682,(R Z4046 u26 26)⟩,⟨(R Z669 u69 69),(R u101 Z1941 101),(R u57 Z2928 57),Z4151⟩,⟨Z983,Z2214,Z3471,Z983⟩⟩,⟨⟨Z88,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3954 u14 14)⟩,⟨(R u76 Z488 76),(R u36 Z1774 36),(R u62 Z2764 62),Z4082⟩,⟨Z777,(R u101 Z1996 101),(R u62 Z3166 62),Z777⟩,⟨Z1022,(R u37 Z2278 37),Z3521,Z1022⟩⟩,⟨⟨Z139,(R Z1442 u96 96),Z2487,Z4001⟩,⟨(R (R Z533 u12 12) u15 15),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2829,Z4102⟩,⟨(R u21 (R u1 Z849 1) 21),Z2031,(R (R Z3263 u123 123) u125 125),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1065 85),(R u62 Z2346 62),Z3689,(R u85 Z1065 85)⟩⟩,⟨⟨Z287,(R Z1601 u96 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4027⟩,⟨Z558,(R u101 Z1898 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4130⟩,⟨Z936,(R u57 Z2080 57),Z3328,Z936⟩,⟨(R u85 Z1157 85),Z2385,Z3820,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1182,Z2399,Z3854⟩,⟨(R u79 Z331 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2639,Z4033⟩,⟨(R u76 Z611 76),(R u37 Z1907 37),Z2906,Z4136⟩,⟨Z945,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3415,Z945⟩⟩,⟨⟨(R u1 Z38 1),(R Z1230 u96 96),(R u79 Z2424 79),Z3915⟩,⟨(R u1 Z408 1),Z1730,(R Z2697 u100 100),Z4054⟩,⟨(R Z720 u94 94),(R u37 Z1969 37),(R u122 (R u121 Z2980 121) 122),Z4160⟩,⟨Z990,(R (R Z2222 u105 105) u123 123),Z3491,Z990⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1389 u89 89) u123 123),Z2472,(R Z3960 u14 14)⟩,⟨(R u76 Z497 76),Z1808,Z2792,Z4087⟩,⟨(R u79 Z807 79),Z2011,Z3211,(R u79 Z807 79)⟩,⟨Z1032,(R u101 Z2304 101),Z3610,Z1032⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1560 32),Z2548,Z4010⟩,⟨(R u79 (R u76 Z543 76) 79),(R u37 Z1875 37),Z2839,Z4118⟩,⟨(R (R Z904 u22 22) u26 26),Z2051,(R (R Z3312 u96 96) u126 126),(R (R Z904 u22 22) u26 26)⟩,⟨(R u85 Z1106 85),Z2366,Z3753,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1199 32),(R Z2408 u15 15),Z3899⟩,⟨(R Z349 u69 69),(R u37 (R u1 Z1677 1) 37),(R (R Z2644 u113 113) u123 123),(R Z4039 u26 26)⟩,⟨(R u76 Z616 76),(R u37 Z1913 37),Z2910,Z4141⟩,⟨Z962,Z2170,Z3424,Z962⟩⟩,⟨⟨(R u1 Z45 1),(R u122 Z1329 122),(R u79 Z2428 79),(R Z3945 u14 14)⟩,⟨(R u1 Z420 1),(R Z1759 u100 100),(R u37 (R u21 Z2710 21) 37),Z4058⟩,⟨(R u79 Z765 79),(R u37 Z1974 37),(R u122 Z3091 122),Z4166⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u76 Z2256 76),Z3500,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z117 65),Z1422,Z2478,Z3986⟩,⟨(R u76 Z501 76),(R Z1814 u100 100),Z2811,Z4093⟩,⟨(R u76 Z814 76),Z2020,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u76 Z814 76)⟩,⟨Z1039,Z2329,Z3644,Z1039⟩⟩,⟨⟨(R u76 Z175 76),(R u79 Z1591 79),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4018⟩,⟨(R u76 Z547 76),(R u101 Z1889 101),Z2855,Z4123⟩,⟨Z922,(R Z2058 u100 100),Z3318,Z922⟩,⟨(R u21 Z1130 21),(R Z2376 u126 126),Z3765,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1214,Z2413,Z3904⟩,⟨Z386,Z1712,Z2675,(R Z4043 u26 26)⟩,⟨(R u79 Z647 79),(R u101 Z1935 101),(R u57 Z2925 57),Z4145⟩,⟨Z971,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3430,Z971⟩⟩,⟨⟨(R u65 Z65 65),Z1355,Z2444,(R Z3951 u14 14)⟩,⟨Z459,(R u36 Z1770 36),(R u101 (R u85 Z2736 85) 101),Z4062⟩,⟨(R u79 Z774 79),(R u101 Z1987 101),(R u62 (R u57 Z3106 57) 62),(R u79 Z774 79)⟩,⟨Z1016,(R u76 Z2268 76),Z3506,Z1016⟩⟩,⟨⟨(R u65 Z128 65),(R u76 Z1434 76),Z2484,Z3996⟩,⟨Z512,(R u36 Z1831 36),Z2815,Z4097⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2028 36),(R (R Z3259 u123 123) u125 125),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1060 85),Z2340,Z3665,(R u85 Z1060 85)⟩⟩,⟨⟨(R u76 Z184 76),Z1597,Z2613,Z4024⟩,⟨Z554,(R u101 Z1894 101),Z2862,Z4127⟩,⟨Z930,(R u57 Z2070 57),Z3325,Z930⟩,⟨(R u21 Z1142 21),(R Z2381 u126 126),Z3810,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1221,(R u79 Z2417 79),Z3909⟩,⟨Z403,(R u36 Z1726 36),Z2684,(R Z4047 u26 26)⟩,⟨Z702,Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4154⟩,⟨Z984,(R (R Z2217 u105 105) u123 123),Z3473,Z984⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3955 u14 14)⟩,⟨(R u76 Z489 76),(R u36 Z1775 36),Z2765,Z4083⟩,⟨(R u32 Z797 32),(R u101 Z1997 101),(R u62 (R u30 Z3167 30) 62),(R u32 Z797 32)⟩,⟨Z1026,(R u37 Z2284 37),Z3522,Z1026⟩⟩,⟨⟨Z141,(R u85 Z1487 85),(R u57 Z2490 57),Z4002⟩,⟨(R (R Z534 u12 12) u15 15),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2830,Z4114⟩,⟨(R u85 (R u65 Z862 65) 85),Z2035,Z3295,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1068 85),(R Z2351 u14 14),Z3690,(R u85 Z1068 85)⟩⟩,⟨⟨Z288,(R u32 (R u30 Z1608 30) 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4028⟩,⟨(R u76 Z605 76),(R u101 Z1901 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4132⟩,⟨Z941,Z2117,Z3351,Z941⟩,⟨(R u85 Z1166 85),Z2387,Z3821,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u32 Z1187 32),(R Z2404 u15 15),Z3866⟩,⟨(R u79 Z334 79),Z1659,(R (R Z2641 u113 113) u123 123),(R Z4034 u26 26)⟩,⟨(R u76 Z612 76),(R u37 Z1908 37),Z2907,Z4137⟩,⟨Z954,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3417,Z954⟩⟩,⟨⟨(R u1 Z39 1),(R Z1232 u96 96),Z2425,(R Z3942 u14 14)⟩,⟨(R u1 Z411 1),Z1732,(R Z2698 u100 100),Z4055⟩,⟨(R Z721 u94 94),(R u37 Z1970 37),(R u122 (R u121 Z2981 121) 122),Z4161⟩,⟨Z992,Z2250,Z3493,Z992⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1390 u89 89) u123 123),Z2473,Z3982⟩,⟨(R u76 Z498 76),Z1810,(R Z2803 u126 126),Z4088⟩,⟨(R u79 (R u76 Z808 76) 79),(R u36 Z2016 36),Z3227,(R u79 (R u76 Z808 76) 79)⟩,⟨Z1033,(R u101 Z2311 101),Z3613,Z1033⟩⟩,⟨⟨(R Z162 u12 12),(R u32 Z1562 32),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4012⟩,⟨(R u79 (R u76 Z544 76) 79),(R u37 Z1878 37),Z2840,Z4119⟩,⟨(R (R Z908 u22 22) u26 26),Z2052,(R (R Z3313 u96 96) u126 126),(R (R Z908 u22 22) u26 26)⟩,⟨(R u85 Z1108 85),Z2368,Z3754,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1200 32),Z2409,Z3900⟩,⟨Z353,(R u37 (R u1 Z1678 1) 37),(R Z2645 u123 123),(R Z4040 u26 26)⟩,⟨(R u76 Z617 76),(R u101 Z1932 101),Z2911,Z4142⟩,⟨Z967,Z2188,Z3425,Z967⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1335 u89 89) u94 94),Z2435,(R Z3947 u14 14)⟩,⟨(R u65 Z434 65),(R Z1760 u100 100),(R u37 (R u21 Z2716 21) 37),Z4059⟩,⟨(R u79 Z770 79),(R Z1983 u167 167),Z3095,(R u79 Z770 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u76 Z2259 76),Z3501,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R u76 Z1423 76),Z2480,Z3991⟩,⟨Z502,(R u36 Z1819 36),Z2812,Z4094⟩,⟨(R u76 Z816 76),(R u36 Z2022 36),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u76 Z816 76)⟩,⟨Z1040,Z2330,Z3645,Z1040⟩⟩,⟨⟨(R u76 Z178 76),Z1592,(R Z2590 u113 113),Z4020⟩,⟨(R u76 Z548 76),(R u101 Z1890 101),Z2856,Z4124⟩,⟨Z923,(R Z2059 u100 100),Z3319,Z923⟩,⟨(R u21 Z1131 21),(R Z2378 u126 126),Z3769,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1215,Z2414,Z3905⟩,⟨Z397,(R u36 Z1723 36),Z2677,(R Z4044 u26 26)⟩,⟨(R u79 Z648 79),(R u101 Z1937 101),(R u57 Z2926 57),Z4147⟩,⟨Z972,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3447,Z972⟩⟩,⟨⟨(R u65 Z67 65),Z1358,Z2450,(R Z3952 u14 14)⟩,⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R u36 Z1771 36),(R u101 (R u85 Z2742 85) 101),Z4064⟩,⟨(R u79 Z775 79),(R u101 Z1988 101),(R u62 (R u57 Z3111 57) 62),(R u79 Z775 79)⟩,⟨Z1020,(R Z2270 u100 100),Z3517,Z1020⟩⟩,⟨⟨(R u65 Z129 65),(R u76 Z1436 76),Z2485,Z3998⟩,⟨Z528,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2823,Z4098⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2029 36),(R (R Z3260 u123 123) u125 125),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1061 85),(R u62 Z2341 62),Z3668,(R u85 Z1061 85)⟩⟩,⟨⟨(R Z190 u100 100),(R u79 Z1598 79),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4025⟩,⟨(R u79 Z555 79),(R u101 Z1895 101),Z2863,Z4128⟩,⟨Z931,(R u57 Z2074 57),Z3326,Z931⟩,⟨(R u21 Z1144 21),Z2382,Z3816,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1224,(R u79 Z2418 79),Z3910⟩,⟨Z404,(R u36 Z1727 36),Z2686,(R Z4049 u26 26)⟩,⟨Z706,(R u37 Z1959 37),(R u122 (R u121 Z2974 121) 122),Z4155⟩,⟨Z985,(R Z2218 u105 105),Z3475,Z985⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3956 u14 14)⟩,⟨Z491,Z1782,(R u62 Z2767 62),Z4084⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u101 Z1998 101),(R u62 (R u30 Z3168 30) 62),(R (R (R Z799 u12 12) u14 14) u15 15)⟩,⟨Z1027,(R u37 Z2287 37),Z3524,Z1027⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2511,Z4004⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2832,Z4115⟩,⟨(R u85 (R u65 Z868 65) 85),Z2045,Z3296,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1073 85),Z2356,Z3692,(R u85 Z1073 85)⟩⟩,⟨⟨Z290,(R u32 (R u30 Z1609 30) 32),Z2626,Z4029⟩,⟨(R u76 Z606 76),(R u101 (R Z1904 u69 69) 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4133⟩,⟨Z942,Z2135,Z3352,Z942⟩,⟨(R u85 Z1167 85),Z2388,Z3823,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1191 32),(R Z2406 u15 15),Z3868⟩,⟨(R u79 Z335 79),(R u37 (R u1 Z1666 1) 37),(R (R Z2642 u113 113) u123 123),(R Z4036 u26 26)⟩,⟨(R u76 Z613 76),(R u37 Z1910 37),Z2908,Z4138⟩,⟨Z956,Z2154,Z3418,Z956⟩⟩,⟨⟨(R u1 Z43 1),(R u57 Z1251 57),(R u79 Z2426 79),(R Z3943 u14 14)⟩,⟨(R u1 Z414 1),Z1737,(R Z2699 u100 100),Z4056⟩,⟨(R Z723 u94 94),(R u37 Z1971 37),(R u122 (R u121 Z2982 121) 122),Z4162⟩,⟨Z995,(R u76 Z2253 76),Z3495,Z995⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1391 u89 89) u123 123),Z2475,(R Z3983 u26 26)⟩,⟨(R u76 Z499 76),Z1811,(R Z2804 u126 126),Z4090⟩,⟨(R u79 (R u76 Z810 76) 79),(R u36 Z2017 36),Z3231,(R u79 (R u76 Z810 76) 79)⟩,⟨Z1034,(R u101 Z2317 101),Z3632,Z1034⟩⟩,⟨⟨(R u76 Z172 76),Z1571,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4016⟩,⟨(R u79 (R u76 Z545 76) 79),(R u37 Z1882 37),Z2841,Z4120⟩,⟨Z920,Z2053,(R (R Z3316 u96 96) u126 126),Z920⟩,⟨(R u85 Z1112 85),Z2370,Z3755,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1201,Z2411,(R Z3901 u26 26)⟩,⟨Z383,(R u101 (R u65 Z1692 65) 101),(R (R Z2646 u113 113) u123 123),(R Z4041 u26 26)⟩,⟨(R (R (R (R Z639 u5 5) u14 14) u15 15) u29 29),(R u101 Z1933 101),(R u57 Z2923 57),Z4143⟩,⟨Z969,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3427,Z969⟩⟩,⟨⟨(R u65 Z63 65),Z1341,Z2437,(R Z3948 u14 14)⟩,⟨(R u65 Z437 65),(R Z1761 u100 100),(R u37 (R u21 Z2719 21) 37),Z4060⟩,⟨(R u79 Z772 79),(R u101 Z1985 101),Z3096,(R u79 Z772 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u76 Z2262 76),Z3503,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),(R u76 Z1428 76),Z2482,Z3992⟩,⟨Z504,(R u36 Z1822 36),Z2813,Z4095⟩,⟨Z818,(R u36 Z2023 36),(R (R (R Z3236 u59 59) u64 64) u191 191),Z818⟩,⟨Z1041,(R u62 Z2332 62),Z3661,Z1041⟩⟩,⟨⟨Z179,(R u79 Z1595 79),Z2594,Z4021⟩,⟨(R u79 Z550 79),(R u101 Z1891 101),Z2858,Z4125⟩,⟨Z924,(R Z2060 u100 100),Z3321,Z924⟩,⟨(R u21 Z1133 21),(R Z2379 u126 126),Z3773,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1218,(R u79 Z2415 79),Z3907⟩,⟨Z400,(R u36 Z1724 36),Z2680,(R Z4045 u26 26)⟩,⟨(R u79 Z657 79),(R u101 Z1939 101),(R u57 Z2927 57),Z4149⟩,⟨Z982,Z2201,Z3470,Z982⟩⟩,⟨⟨Z87,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3953 u14 14)⟩,⟨(R u76 Z486 76),(R u36 Z1773 36),Z2753,Z4081⟩,⟨(R u79 Z776 79),(R u101 Z1995 101),(R u57 Z3117 57),(R u79 Z776 79)⟩,⟨Z1021,Z2276,Z3519,Z1021⟩⟩,⟨⟨(R u65 Z130 65),(R u76 Z1440 76),Z2486,Z4000⟩,⟨Z532,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2824,Z4101⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z2030 36),(R Z3261 u125 125),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1064 85),(R u62 Z2343 62),Z3670,(R u85 Z1064 85)⟩⟩,⟨⟨Z284,(R u79 Z1599 79),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4026⟩,⟨(R u79 Z557 79),(R u101 Z1896 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4129⟩,⟨Z932,(R u57 Z2076 57),Z3327,Z932⟩,⟨(R u85 Z1156 85),Z2383,Z3817,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨Z35,Z1227,Z2420,Z3911⟩,⟨Z405,(R u36 Z1728 36),(R Z2694 u100 100),Z4051⟩,⟨(R Z718 u94 94),(R u37 Z1960 37),(R u122 (R u121 Z2975 121) 122),Z4156⟩,⟨Z988,(R (R Z2219 u105 105) u123 123),Z3488,Z988⟩⟩,⟨⟨(R u1 Z92 1),Z1384,Z2467,(R Z3957 u14 14)⟩,⟨Z492,Z1785,(R u62 Z2770 62),Z4085⟩,⟨(R u79 (R u76 Z804 76) 79),(R u101 Z2000 101),(R u62 (R u30 Z3178 30) 62),(R u79 (R u76 Z804 76) 79)⟩,⟨Z1028,(R u37 Z2290 37),Z3525,Z1028⟩⟩,⟨⟨Z153,Z1553,Z2541,Z4007⟩,⟨(R u76 Z541 76),(R u37 Z1873 37),Z2837,Z4116⟩,⟨Z883,Z2046,Z3298,Z883⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2359,Z3742,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z291,(R u32 Z1614 32),Z2627,Z4030⟩,⟨(R u76 Z607 76),Z1905,Z2901,Z4134⟩,⟨Z943,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3412,Z943⟩,⟨(R u85 Z1169 85),Z2390,Z3824,(R u85 Z1169 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
