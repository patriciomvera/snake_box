import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2755667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553901154406) (lf 57349) (lf 57349)) (lf 12953460881) (lf 981902380739747986) (lf 16712114393)) (node (lf 7674566190327676371080) (lf 8254906427) (lf 53332555816989) (lf 3227927)) (node (lf 51131384569883) (lf 864796144299327662) (lf 468429893160960036) (lf 3293521)) (node (lf 3288653833) (lf 1794253) (lf 1648386740299874350) (lf 126454307012636))) (node (node (lf 13221568645) (lf 1482805) (lf 51682885648406) (lf 2072701)) (node (lf 7748434236364146507923) (lf 35738221977629) (lf 69825498701915) (lf 3227943)) (node (lf 35736342700049) (lf 1613893) (lf 61029808136231) (lf 3178861)) (node (lf 1417261) (lf 5436465223) (lf 130857723101360) (lf 105565196386356))) (node (node (lf 13355786375) (lf 34088551858214) (lf 119311441764505) (lf 69826438225983)) (node (lf 1237015) (lf 139100906021021) (lf 1008928926708973774) (lf 3277107)) (node (lf 864779649611399312) (lf 56630687948871) (lf 7047274597) (lf 1179664)) (node (lf 1433647) (lf 8781650092566125265038) (lf 2023651) (lf 139650191573046))) (node (node (lf 1155085) (lf 12953493657) (lf 16711884953) (lf 3227907)) (node (lf 819738705199775878) (lf 69823350956079) (lf 123709958062240) (lf 3260741)) (node (lf 3691307015) (lf 14564253893) (lf 1639370194458083372) (lf 116558433779736)) (node (lf 16040452263) (lf 15101206673) (lf 16980549813) (lf 123159664394326)))) (node (node (node (node (lf 1106053) (lf 139654889193596) (lf 1106053) (lf 1106053)) (lf 3959857203) (lf 5704925252) (lf 8389615707)) (node (lf 1812127763) (lf 12685107355) (lf 68725987057749) (lf 3162395)) (node (lf 414348759850500108) (lf 35738356162593) (lf 130307497435301) (lf 3195229)) (node (lf 57177826181156) (lf 5436448837) (lf 17114718415) (lf 1474612))) (node (node (lf 13221666949) (lf 3557179428) (lf 122610110881991) (lf 68727664902236)) (node (lf 117108525670547) (lf 68723839311901) (lf 69825364451415) (lf 3162411)) (node (lf 10625612834976674545680) (lf 1459221259950268420) (lf 495453140528185382) (lf 3342701)) (node (lf 4094009381) (lf 7449731143) (lf 1007699) (lf 125356405981236))) (node (node (lf 13355901063) (lf 12282388647) (lf 16711885015) (lf 69826371108926)) (node (lf 47830433718279) (lf 139101174472861) (lf 1144036915530088654) (lf 3244349)) (node (lf 3557072901) (lf 14430101703) (lf 136904835916005) (lf 116557896908816)) (node (lf 4228243495) (lf 1513254010252525584) (lf 2056403) (lf 125357211287616))) (node (node (lf 95118293082253) (lf 105565331554456) (lf 8255152219) (lf 3318163)) (node (lf 2147688470) (lf 96114251527134608856891438) (lf 1859683) (lf 3211591)) (node (lf 56628540137479) (lf 14564335813) (lf 15906676909) (lf 126454038577176)) (node (lf 1450033) (lf 5839167571) (lf 9298276040562678857908) (lf 138552827412566)))) (node (node (node (lf 1089541) (lf 3959840787) (lf 972894631594852500) (lf 13946306041455445753914)) (node (lf 10134659219) (lf 1548349) (lf 68725987057693) (lf 3244321)) (node (lf 846764701413179532) (lf 35738289143840) (lf 9003056068993060733092) (lf 3342685)) (node (lf 385069) (lf 7315497029) (lf 140203773452463) (lf 1753174))) (node (node (lf 2617319431) (lf 12685058197) (lf 8191327264458147414166) (lf 139105000128748)) (node (lf 117108525703317) (lf 68723570745373) (lf 12913288357382577635406) (lf 3309867)) (node (lf 106113677893785) (lf 15369674949) (lf 9076870068535266394310) (lf 3342703)) (node (lf 11879686309) (lf 7449731087) (lf 679987) (lf 139650057355316))) (node (node (lf 1677795333) (lf 105015642742935) (lf 136904298930389) (lf 1148555360443547838)) (node (lf 10256632912558071889926) (lf 139100905906333) (lf 53332689952801) (lf 3162431)) (node (lf 10773348927599370608644) (lf 14430036103) (lf 16712016103) (lf 126453501706256)) (node (lf 7449600047) (lf 123709085573265) (lf 1728691) (lf 139650862661696))) (node (node (lf 95667176464518) (lf 136352328237208) (lf 14967070931) (lf 3293449)) (node (lf 10805780629) (lf 11732696719070832541742) (lf 15436906723) (lf 3162443)) (node (lf 127005338427527) (lf 1044953874094915720) (lf 139104127590605) (lf 1277980)) (node (lf 3288702993) (lf 5839151123) (lf 16712130743) (lf 136354475212896)))) (node (node (node (lf 306264566675865605) (lf 12148170899) (lf 1098997070629994644) (lf 17114816731)) (node (lf 10403111059) (lf 33539064504349) (lf 105181121531399715726917660) (lf 3309861)) (node (lf 53328528777241) (lf 12953575585) (lf 61029942616103) (lf 3162467)) (node (lf 1433773) (lf 14027432077) (lf 15638077617) (lf 2031736))) (node (node (lf 4765048839) (lf 1499191) (lf 9076798001593970114710) (lf 1139548161054703804)) (node (lf 117110136348821) (lf 95509714830349899516968988) (lf 140202833862871) (lf 3244337)) (node (lf 123708011454621) (lf 117111747289221) (lf 9076870068535266164902) (lf 3219847)) (node (lf 11611185293) (lf 16040730831) (lf 2007267) (lf 123157516910646))) (node (node (lf 10268778631) (lf 16711606453) (lf 136903762026649) (lf 3162371)) (node (lf 118207768879239) (lf 35738356244535) (lf 53332622835744) (lf 3350935)) (node (lf 125355869642884) (lf 127007486173319) (lf 2040041) (lf 1245208)) (node (lf 11879702671) (lf 14027432081) (lf 16712114389) (lf 126458065109076))) (node (node (lf 2951623176328392572936) (lf 4094124083) (lf 16846119067) (lf 3244301)) (node (lf 120407060603027) (lf 140200686117047) (lf 55531981545509) (lf 3293515)) (node (lf 126455515504774) (lf 745549) (lf 1957999) (lf 116558702215196)) (node (lf 12953460911) (lf 14295916691) (lf 16577781975) (lf 136354743648356))))) (node (node (node (node (node (lf 155653) (lf 139653412798566) (lf 155653) (lf 155653)) (lf 864788446912544912) (lf 1744981) (lf 1121531563521933528)) (node (lf 7674638256168252850316) (lf 4501284810151336230938) (lf 68725718605909) (lf 3277079)) (node (lf 51131384602653) (lf 1581121) (lf 486445941139210276) (lf 3162451)) (node (lf 7046832167) (lf 1794255) (lf 17114718439) (lf 136349911810076))) (node (node (lf 10000375941) (lf 33538661834789) (lf 47834259308566) (lf 68727732019293)) (node (lf 86321931657363) (lf 68723839311925) (lf 53332690001999) (lf 3260711)) (node (lf 53328528744465) (lf 55531042086981) (lf 495453140528414790) (lf 3195245)) (node (lf 3288703013) (lf 6376005711) (lf 130857454665904) (lf 116560312827956))) (node (node (lf 10134610055) (lf 34088551858198) (lf 15101272279) (lf 69827176546398)) (node (lf 30238247673875) (lf 106115557138589) (lf 1144037465621479638) (lf 3309875)) (node (lf 1351717) (lf 56630687883271) (lf 8121032807) (lf 98965710602256)) (node (lf 3288719399) (lf 1712209) (lf 2023635) (lf 116561118134336))) (node (node (lf 9887797121270329483268) (lf 16711688373) (lf 9150593986187843240088) (lf 3252619)) (node (lf 963853893275631750) (lf 69823216705591) (lf 123709957996704) (lf 3293509)) (node (lf 6912663591) (lf 15637995717) (lf 1639378441399271468) (lf 117657945423896)) (node (lf 12819226767) (lf 1712273) (lf 16443547861) (lf 125358687682646)))) (node (node (node (lf 1204357) (lf 3557187603) (lf 6174711876) (lf 8389615675)) (node (lf 3422740499) (lf 12550824091) (lf 53332555767837) (lf 3244315)) (node (lf 720662262378037388) (lf 35738221944865) (lf 9003074085041039229124) (lf 3244381)) (node (lf 57177155076104) (lf 6241787981) (lf 17114718383) (lf 1490998))) (node (node (lf 13221798021) (lf 4026966052) (lf 122609976533143) (lf 68727664902204)) (node (lf 117110136283283) (lf 33538661785629) (lf 69825364418639) (lf 3195179)) (node (lf 10625756950164750401552) (lf 14295867589) (lf 128108608413863) (lf 3211631)) (node (lf 7315234853) (lf 5302181903) (lf 1007667) (lf 126455917625396))) (node (node (lf 13356032135) (lf 12819292327) (lf 14564384921) (lf 140203773386943)) (node (lf 47832447000599) (lf 103915996946589) (lf 1843297) (lf 3277117)) (node (lf 6778429477) (lf 15503843527) (lf 15638257893) (lf 117657408552976)) (node (lf 3154436111) (lf 15101206735) (lf 2056371) (lf 126456722931776))) (node (node (lf 112710479126669) (lf 136352328237236) (lf 6376087635) (lf 3326211)) (node (lf 1677901832) (lf 11732696719620923932726) (lf 6913040483) (lf 3227975)) (node (lf 10847144912193109417990) (lf 1044953874766020804) (lf 16980484301) (lf 136349643374616)) (node (lf 4362477615) (lf 6107603027) (lf 17114800375) (lf 139652339056726)))) (node (node (node (lf 2483101701) (lf 11289668611578937106450) (lf 1098997070630109332) (lf 17114833147)) (node (lf 10403094675) (lf 35738222026805) (lf 68725718556749) (lf 3293473)) (node (lf 1318945) (lf 35738289045536) (lf 9003074083391570215076) (lf 3162463)) (node (lf 483373) (lf 7315628109) (lf 131407143362735) (lf 1835104))) (node (node (lf 4764803079) (lf 12148056213) (lf 9076798002144061571222) (lf 1139548161054703804)) (node (lf 117108257235077) (lf 95507501207548606221221916) (lf 123710025195735) (lf 3326251)) (node (lf 123705863938201) (lf 14295801989) (lf 9076870068535266394278) (lf 3252619)) (node (lf 12685025453) (lf 4058707078566841466894) (lf 67076786634802) (lf 105565330604086))) (node (node (lf 1677860873) (lf 9076653868811560468630) (lf 123709622493337) (lf 1148555359906676926)) (node (lf 10256777027746147745798) (lf 7084401006900703232156) (lf 53332622934096) (lf 3211583)) (node (lf 125906229502117) (lf 15503777927) (lf 16712016101) (lf 138548129792016)) (node (lf 4058562945784431820814) (lf 14027448465) (lf 9224480056518695862450) (lf 117661971955796))) (node (node (lf 113259362508934) (lf 136352328220824) (lf 16846151899) (lf 3326217)) (node (lf 7969714099905612644488) (lf 106115691405495) (lf 1876069) (lf 3195211)) (node (lf 127005875298439) (lf 1044953874766020744) (lf 139104127590573) (lf 98966515908636)) (node (lf 4362477585) (lf 12470404365078758055954) (lf 17114783975) (lf 138553498501216)))) (node (node (node (lf 9463472261) (lf 12550856883) (lf 1761367) (lf 17114816699)) (node (lf 14161207443) (lf 68723570860085) (lf 105181121517887267174711324) (lf 3326245)) (node (lf 35736342732817) (lf 12953559201) (lf 61029808365639) (lf 3228003)) (node (lf 1532077) (lf 15906480325) (lf 130857723298000) (lf 2064508))) (node (node (lf 9597689991) (lf 34638307680279) (lf 123709622509781) (lf 139104597409980)) (node (lf 117110136283269) (lf 139101174472891) (lf 140202833862863) (lf 3309873)) (node (lf 123705863905425) (lf 125908377182341) (lf 9076870067985174806694) (lf 3277179)) (node (lf 15906218149) (lf 14966972615) (lf 2007251) (lf 125356540198966))) (node (node (lf 10268778629) (lf 12953510041) (lf 16711950553) (lf 3187075)) (node (lf 118209782161559) (lf 69823350956091) (lf 53332488618016) (lf 3178821)) (node (lf 1368103) (lf 127008023044231) (lf 1941613) (lf 98966247473176)) (node (lf 16040468655) (lf 15101206733) (lf 16712114357) (lf 136353669906516))) (node (node (lf 2951695242168969052172) (lf 8254890043) (lf 1126021967331868826) (lf 3293453)) (node (lf 119859250946194) (lf 140200686117039) (lf 59930162274341) (lf 3342667)) (node (lf 3288653861) (lf 745551) (lf 69826438291535) (lf 117658213859356)) (node (lf 11879702673) (lf 14698602707) (lf 16577781943) (lf 138553766936676))))) (node (node (node (node (node (lf 155655) (lf 138555109113976) (lf 155655) (lf 155655)) (lf 1466419) (lf 50583239802948) (lf 2056315)) (node (lf 7674638256168252850312) (lf 12819341499) (lf 51133398294557) (lf 3293463)) (node (lf 51131384569869) (lf 35738356260913) (lf 130307497681061) (lf 3342675)) (node (lf 3288637449) (lf 14631420108) (lf 16040911055) (lf 138548935098396))) (node (node (lf 11074117765) (lf 32988906012708) (lf 51682885550102) (lf 68727731888189)) (node (lf 99516071190675) (lf 35738221912093) (lf 69825498701911) (lf 3309863)) (node (lf 53330676293657) (lf 55531042021381) (lf 495453140528414758) (lf 3244397)) (node (lf 4094042157) (lf 7449747535) (lf 129757943038128) (lf 117659824472116))) (node (node (lf 11208351879) (lf 30239925518358) (lf 136904298930391) (lf 69827176546366)) (node (lf 47830433718291) (lf 139101174472885) (lf 1144037465621479630) (lf 3178813)) (node (lf 3557138469) (lf 1468220762757849094) (lf 8121032805) (lf 100065222246416)) (node (lf 4228259887) (lf 53331750412305) (lf 2023603) (lf 117660629778496))) (node (node (lf 9887797121271134814221) (lf 16711590041) (lf 1794139) (lf 3260675)) (node (lf 1253401) (lf 69823216672815) (lf 1013431976446263456) (lf 3342661)) (node (lf 6912532487) (lf 14564335815) (lf 16980484325) (lf 123155503644696)) (node (lf 16040583343) (lf 15101206673) (lf 16443547829) (lf 126458199326806)))) (node (node (node (lf 1204359) (lf 3959873587) (lf 119311307530389) (lf 8523833435)) (node (lf 5570224147) (lf 16845856923) (lf 68725987057741) (lf 3277083)) (node (lf 846764701413228692) (lf 292768064666468384) (lf 9003074085041039229092) (lf 3277149)) (node (lf 57177826181128) (lf 7315529805) (lf 16040714415) (lf 1572928))) (node (node (lf 1105927) (lf 12685058227) (lf 135804653068439) (lf 68727664771132)) (node (lf 86321931657349) (lf 68723570810925) (lf 12913153249393756520526) (lf 3244331)) (node (lf 10625756967207516209176) (lf 15369609413) (lf 127008828350631) (lf 3285391)) (node (lf 4094009357) (lf 7449862223) (lf 811091) (lf 136351522422836))) (node (node (lf 1122313) (lf 12819292311) (lf 136903762043033) (lf 1148555360443678942)) (node (lf 47832446984211) (lf 139100905971885) (lf 53332690051153) (lf 3309885)) (node (lf 6778298373) (lf 13893165191) (lf 16712016103) (lf 123154966773776)) (node (lf 7449468967) (lf 1712335) (lf 1859795) (lf 136352327729216))) (node (node (lf 112710479093893) (lf 1116998272919437464) (lf 6376087579) (lf 3350935)) (node (lf 17593863946248) (lf 11732696719620923932718) (lf 194620404039779) (lf 3293511)) (node (lf 100617059360903) (lf 972891882010476680) (lf 16980484269) (lf 138548666662936)) (node (lf 3288719377) (lf 5704933395) (lf 16712130791) (lf 125359358771296)))) (node (node (node (lf 4630585349) (lf 12282405043) (lf 9002984002601856041108) (lf 16980599003)) (node (lf 12013707411) (lf 35738222026781) (lf 68725718556701) (lf 3178789)) (node (lf 18143888220177) (lf 35738154827808) (lf 9003074085041038983332) (lf 3211615)) (node (lf 483375) (lf 14027432133) (lf 1144045712428351662) (lf 1867876))) (node (node (lf 2617434119) (lf 103915996881045) (lf 9076770979996205891734) (lf 139105000128700)) (node (lf 117110136316053) (lf 95509714830349899919622172) (lf 140202833862875) (lf 3178801)) (node (lf 106113677893777) (lf 15369543813) (lf 8781695141208057757862) (lf 3162491)) (node (lf 15906250925) (lf 14027448519) (lf 2023669) (lf 116560447045686))) (node (node (lf 9739988966106397196292) (lf 12953510069) (lf 16711885013) (lf 1148553160883421374)) (node (lf 10256777044238822162438) (lf 9298010295745849426076) (lf 53332622934048) (lf 3277119)) (node (lf 125906229436549) (lf 127008023109831) (lf 1908965) (lf 139647641436176)) (node (lf 11879702695) (lf 15101206733) (lf 16980582645) (lf 123159530176596))) (node (node (lf 1187857) (lf 1531963) (lf 14967070875) (lf 3178765)) (node (lf 1270046982634954770) (lf 140200686117051) (lf 59930162520133) (lf 3244363)) (node (lf 100067236438150) (lf 1044953874766004360) (lf 139104127393965) (lf 100066027552796)) (node (lf 11215908654132681342992) (lf 14430150867) (lf 17114783959) (lf 139653010145376)))) (node (node (node (lf 10000343173) (lf 12282388627) (lf 52232641372183) (lf 16846119099)) (node (lf 12013756563) (lf 68723570860061) (lf 1826911) (lf 3162407)) (node (lf 53328528777233) (lf 12953460897) (lf 61029808365607) (lf 3309923)) (node (lf 1532079) (lf 1062963875027648652) (lf 130857723297968) (lf 2080894))) (node (node (lf 10134560903) (lf 30239992635415) (lf 14564384981) (lf 2089087)) (node (lf 6641530511650192507012) (lf 103916399665309) (lf 140202699612375) (lf 3326257)) (node (lf 123708011454617) (lf 1026937276964839556) (lf 1908841) (lf 3309947)) (node (lf 15906349229) (lf 16040714439) (lf 2007219) (lf 126456051843126))) (node (node (lf 10268844169) (lf 16711688375) (lf 15101272217) (lf 3195139)) (node (lf 118209782145171) (lf 35738356211759) (lf 123709958062288) (lf 3195205)) (node (lf 3691372583) (lf 1035945575865442438) (lf 68726792429645) (lf 100065759117336)) (node (lf 12819226791) (lf 123709085556881) (lf 16980549861) (lf 138552693194836))) (node (node (lf 114910844559501) (lf 4228341811) (lf 53332555817045) (lf 3162391)) (node (lf 1286173) (lf 140200551866551) (lf 486445941139456068) (lf 3211601)) (node (lf 2617548809) (lf 181425459019852) (lf 69826438291503) (lf 123155772080156)) (node (lf 12953460909) (lf 14430134419) (lf 16577650871) (lf 139653278580836))))) (node (node (node (node (node (lf 141838207991812) (lf 139654620758136) (lf 141838207991812) (lf 141838207991812)) (lf 3691421747) (lf 6174711890) (lf 8523849851)) (node (lf 1204243) (lf 12685107379) (lf 53332555767885) (lf 3326231)) (node (lf 270233571774644236) (lf 35738356260897) (lf 130307766132933) (lf 3178845)) (node (lf 26390829498376) (lf 1679437) (lf 16040911023) (lf 139648446742556))) (node (node (lf 11074183301) (lf 4026966066) (lf 119311441748167) (lf 68726792364093)) (node (lf 117108257235091) (lf 68723839311917) (lf 69825498701903) (lf 3326247)) (node (lf 53330676293649) (lf 1459212463857246212) (lf 468430992672604198) (lf 3309933)) (node (lf 7315267629) (lf 6375989319) (lf 1007715) (lf 123157382692916))) (node (node (lf 11208417415) (lf 34088551759894) (lf 123709622509721) (lf 69827176415294)) (node (lf 30238247673863) (lf 139101174472877) (lf 1144037465621446862) (lf 3195197)) (node (lf 6778363941) (lf 1468229558850871302) (lf 15638257893) (lf 105562780467216)) (node (lf 7449485359) (lf 53331750395921) (lf 2056419) (lf 123158187999296))) (node (node (lf 9887797121271134789636) (lf 16711688345) (lf 6376104027) (lf 3293443)) (node (lf 18143619768329) (lf 11732417495893935570990) (lf 123709555343520) (lf 3162439)) (node (lf 56628540203047) (lf 15637995657) (lf 15906676941) (lf 125354526933016)) (node (lf 8781505959783715618958) (lf 1728595) (lf 16443416757) (lf 136353804124246)))) (node (node (node (lf 9798992004) (lf 3691405331) (lf 1098997070630109380) (lf 8523833403)) (node (lf 369322658980085779) (lf 9224227824150620029082) (lf 53332555702301) (lf 3178785)) (node (lf 846764701413228684) (lf 35738289143856) (lf 8707908163813707907236) (lf 3293533)) (node (lf 57177826164744) (lf 6241755205) (lf 140203773452495) (lf 1736788))) (node (node (lf 1543577607) (lf 12685058213) (lf 9076798002144061571270) (lf 68726725247036)) (node (lf 99516339658901) (lf 68723570810909) (lf 12913288357932669026382) (lf 3260715)) (node (lf 88521223381137) (lf 13758931077) (lf 131407143297191) (lf 3309935)) (node (lf 7315365933) (lf 6375989263) (lf 811059) (lf 138550545711156))) (node (node (lf 1677795335) (lf 12282290327) (lf 15101272277) (lf 1148555360443678910)) (node (lf 47832446984199) (lf 139100905971869) (lf 53332690051105) (lf 3326269)) (node (lf 55528894275589) (lf 15503909063) (lf 1908967) (lf 125353990062096)) (node (lf 4228243471) (lf 15101206735) (lf 1859763) (lf 138551351017536))) (node (node (lf 918828891648401540) (lf 136351657132184) (lf 4501428942933745877018) (lf 3178761)) (node (lf 2147688456) (lf 11732696719620923899950) (lf 15504023779) (lf 3342663)) (node (lf 127005875364007) (lf 1044949476048404616) (lf 15906480301) (lf 139648178307096)) (node (lf 4362477613) (lf 6107619411) (lf 16712130775) (lf 126458870415456)))) (node (node (node (lf 4630814725) (lf 12550840499) (lf 1098995421161226388) (lf 16980598971)) (node (lf 14161191059) (lf 68723839311931) (lf 105180088500219139439820828) (lf 3227941)) (node (lf 35736342732825) (lf 12953575601) (lf 1892455) (lf 3318163)) (node (lf 163831125229612) (lf 15906513101) (lf 15906709713) (lf 1884262))) (node (node (lf 4764917767) (lf 9002857884217955877012) (lf 9076798002144061472918) (lf 139105000063164)) (node (lf 117108525670533) (lf 95509714816837451367415836) (lf 123710025162959) (lf 3211569)) (node (lf 123705863938193) (lf 125908377247941) (lf 9076843046387410583718) (lf 3187075)) (node (lf 12684992677) (lf 14966989007) (lf 2056437) (lf 117659958689846))) (node (node (lf 9731907719) (lf 12282405017) (lf 14564368537) (lf 9408965512754617893054)) (node (lf 118207768879251) (lf 1564735) (lf 436900847076114464) (lf 3326271)) (node (lf 98967590576260) (lf 118211393151111) (lf 16712016101) (lf 85772107743256)) (node (lf 12819243183) (lf 1712333) (lf 16712114405) (lf 125358553464916))) (node (node (lf 26940249612297) (lf 4228358203) (lf 14698569883) (lf 3195149)) (node (lf 1270064574820999186) (lf 106115691372719) (lf 59930162520101) (lf 3260747)) (node (lf 126456052433063) (lf 647245) (lf 1135037413527748780) (lf 105563585773596)) (node (lf 106114751783057) (lf 14698586323) (lf 17114783927) (lf 126459138850916)))) (node (node (node (lf 11074084997) (lf 837769598330101906) (lf 51682885648454) (lf 1144052860663316666)) (node (lf 14161240211) (lf 35738221977645) (lf 53332690034775) (lf 3211559)) (node (lf 53330676293661) (lf 869299194305052832) (lf 56631493189671) (lf 3342691)) (node (lf 12483674284) (lf 1695823) (lf 1071986469257216176) (lf 100067638165556))) (node (node (lf 11208302727) (lf 34638307581975) (lf 136903762043093) (lf 69827243532351)) (node (lf 7822230220957683957892) (lf 139100906021045) (lf 140202699579599) (lf 3227955)) (node (lf 123708011454609) (lf 1630279) (lf 66527500755045) (lf 85771570872336)) (node (lf 8707709976289488437388) (lf 16040845519) (lf 2056439) (lf 138550679928886))) (node (node (lf 684626317392527492) (lf 16711606425) (lf 136904298930329) (lf 3219847)) (node (lf 118209782145159) (lf 69823350956087) (lf 1013431976446263456) (lf 3227973)) (node (lf 6912598055) (lf 14027382981) (lf 68726792429613) (lf 105563317338136)) (node (lf 11745419407) (lf 1843409) (lf 16980549845) (lf 139652204838996))) (node (node (lf 97317584773257) (lf 4228341787) (lf 68725987057755) (lf 3211543)) (node (lf 33537319477275) (lf 140200551833775) (lf 486445941139456036) (lf 3260753)) (node (lf 7046750245) (lf 1695949) (lf 1648378493358686254) (lf 125354795368476)) (node (lf 11879686289) (lf 14698569875) (lf 2039929) (lf 136354877866086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202e1a084a3083d 0x1082406c6070c8d 0x16a4202480f87d2 0xbec0cf48118c52) (w 0x16a432342f585ea 0x16402d800e85f7 0x18ec2db86369027 0x18ee10382268c6f)) (q (w 0x20562fa84bf085d 0x205e0278051000d 0x143e28785b90a29 0x65c172815d0481) (w 0x1c33086630d5a 0x17142e785328a2b 0x206e06580e89033 0x20762e185c90c99))) (q (q (w 0x42c088828901f5 0x20862d58242903f 0x3a411c5b10841 0x16ec20848258152) (w 0x172420944118832 0x90a20cc5df0c62 0x184c3184827840e 0x101a415c5df1053)) (q (w 0x17d4219482d87d2 0x10c42e18436905f 0x10de25b83490863 0x20c605d83330829) (w 0x1a8a419c2a1044d 0x175441446a38e5a 0x1ebc2b287a89053 0x1f742b287d6906b)))) (q (q (q (w 0x20e62df8630906f 0x1e8a41dc4eb0a45 0x1f0a41ec7ad08aa 0x1f6a41fc7cd08aa) (w 0x1d82420c46108ae 0x2106420876b08aa 0x104a421c6130c69 0x1ce43794845816a)) (q (w 0x212609e8792908f 0x210a425c3df09b9 0x213e162884d8bc2 0x214622e84570fa9) (w 0x193a429c13d0f19 0x17ec30982f90b06 0x1e2c3cb879b0f3a 0x215e1a7843490ab))) (q (q (w 0x107c42cc5a90c85 0x2176195840e90b7 0x18ca42fc45d0f8d 0x179c42248618c26) (w 0x218e1a88430908b 0x191a432c4570f69 0x12e4431486785be 0x21ae33f80d090d3)) (q (w 0x34a436c0af0f11 0x72c120486f8cfe 0xcac20841cb839e 0x21c61ef84e6839f) (w 0x18da439c2070451 0x19a434248758aca 0x17542ef87da8cd3 0x18dc2ef88368d0b))))) (q (q (q (q (w 0x1c5c37c48378c6a 0x21de0cb837d0d62 0x216a43cc0ab001d 0x3a1d5c3ab0762) (w 0xb1431a43b186a2 0xa4431a485b8bc2 0x19b4359487b820e 0x16ec21a46b3832e)) (q (w 0x21fe1fa841290fb 0x220616785e10c69 0x1a02441c617033d 0x177c20946818e66) (w 0xdc41ca8372910b 0x1a1e3368686910f 0x1042444c56b0c6d 0x2202445c32b0152))) (q (q (w 0xbf40cf488d8c26 0x1e9c09e87a0911f 0x224e09987929123 0x102244ac55b0c6d) (w 0x12cc431489787d2 0x226e30686469133 0x167244ec5650b35 0x16c4204489f8aca)) (q (w 0x1ac635881969143 0x166a451c3bd0b29 0x3e423d48a58736 0x16fc31a40f987fe) (w 0x22a617d8420914f 0x22ae24882af0c59 0x8aa456c0bb10f1 0x73c1c248af8296)))) (q (q (q (w 0x22ce053800e9163 0x17407948b58166 0x22e60f98740916f 0x1e8a45dc6070c59) (w 0xc4a45ec76104ca 0xb7c12048bf85be 0x230e19885109183 0xdd2462c61d0ba5)) (q (w 0x24400748c787ae 0xdf4423872a9193 0x219a466c57f1197 0x129446088cf8b56) (w 0x234e309864c91a3 0x23560ba81d50b45 0x67a46bc7330cc1 0x52c0c448d9859a))) (q (q (w 0x236615f88d891b7 0xdf400388d70de9 0x237600b818a91af 0x1c32e865f10d5) (w 0x21ae10382248cbf 0x13fa46fc7330de9 0x129420f48e18b4e 0x23962b8850c91c7)) (q (w 0x202473c2070481 0xb440cf48e980d6 0x52c28042c18582 0x19ae336866a91d7) (w 0x13f2336c2190141 0x174a476c4050b5a 0x15fc32248ef8436 0xb5c302864691e3)))))) (q (q (q (q (q (w 0x23d630a85d291e7 0xe1247bc48b080d 0xd942d148f98ad6 0x23f609284d491f7) (w 0x90247fc5db0f11 0x1e2c480c4070b62 0x240e16b848902b6 0x1302482c291063d)) (q (w 0x16dc30c86030852 0x17b41dd89030c9e 0x240e297852b0996 0x16741da856f0709) (w 0x7740ba43b58b46 0x17b44818655120f 0x166a481c52f0096 0x180c0cf83650ade))) (q (q (w 0x16dc30c861b070a 0x92c32a864f0776 0x168c0da859a9213 0x24260b789089217) (w 0x14bc29585ed1206 0x10a42db86029207 0x180a486c6550c9e 0x1302487c5d9087e)) (q (w 0x195432783bb0c32 0x166c48585769223 0x245602589069227 0x5d248bc3b5033d) (w 0x246e47d891983aa 0x245432785b70c06 0x92c48849158096 0x132c2f6841b122a)))) (q (q (q (w 0x1e3a488c52f0a56 0x92c0ba491d8bb2 0x2436025890d03ba 0x1f4a48fc61b033d) (w 0x180c486892188aa 0x17b44818911123a 0x1092481c52f0a56 0x246a486c4a50196)) (q (w 0x246a488c04b04ba 0x7a418a49238096 0x17fc41e82a311f6 0x168a47dc52f0a56) (w 0x49447d492583d2 0x244449182590f1a 0x14ac29785ed0c06 0x18a247dc759123a))) (q (q (w 0x156c31449118c0e 0x16a4203491d8a1a 0x24a6151863a924f 0x65a495c2a30c59) (w 0x198433186ad8d5a 0x1984003492d800e 0x175c48e492f8cc6 0x50c0a587fd1263)) (q (w 0x24d62d884069267 0x8a249bc5d70a15 0x14ac49389351266 0x23ec48184890a5a) (w 0x24e624489349267 0x50c0a589310fc5 0x14ac1a789390452 0x1224303882d0a5a))))) (q (q (q (q (w 0x8a2498c8fb1266 0x4940774933926a 0x168c1cb8576926b 0x9643c449398b3a) (w 0x24f61f488e29277 0x176c3d8834f0f4a 0xa44316493f867e 0x250e02980ec9283)) (q (w 0x180c3c482591235 0x240c47d8931127e 0x14bc295804b0bda 0x240e015815691f7) (w 0x3a248dc6b30e61 0xe4431449318182 0x25160f48312927f 0x89a4a3c6050c51))) (q (q (w 0x24ac15189498b56 0x252e2d782409257 0x253620385a90c51 0xdf24a7c5a709f9) (w 0xaf40cf46f58dea 0x16a431642bd8596 0x23ba4a9c40512a3 0x7540cf81750c2e)) (q (w 0xc024aac5a31216 0x122c205419b8336 0x25662b2850c92af 0x87a4adc8a10451) (w 0x198440b409d813a 0x15cc286421f8cc6 0xed40d986368cc3 0x185c1c2819f0aea)))) (q (q (q (w 0x175412485d30c2a 0x14b4297852b0bda 0x180a124c16f06aa 0x9242ea83b5884e) (w 0x11ea124c52b0bda 0x5d40ce8263013a 0x1dda04ec6150096 0x18d2213c1250232)) (q (w 0x174c04e8269045a 0x16742b583850c2a 0xd5429785ed0852 0x12c0ba81d50baa) (w 0x276295852d0492 0x180a116c5ab0c8d 0x175429585ed013a 0x14ac2f685d5076a))) (q (q (w 0x196c32c8006813b 0x23ec04e879a8493 0xed624584d4813b 0x193a214c0cb0845) (w 0x1224416457585f2 0x196e06084248cb3 0x3b2331c3e90851 0x23ec3cd4817818e)) (q (w 0x257610d828e91f7 0xc524afc6130c9d 0x25542e486350522 0x14bc02585a303d2) (w 0x175430183650a5a 0x49429585ed11f6 0x8e446a49618eb2 0x1fac483895e91ab))))))) (q (q (q (q (q (q (w 0x1eda4b1c2390cc6 0x257a4b2c7c504ba 0x9740ba87c103ba 0x1ecc125895e92cf) (w 0x258e4b189670fa2 0x25924b3c25d0f15 0x12c2978963127a 0x258446a833f0bda)) (q (w 0x23ec2ea860306ca 0x14ac02585ed013a 0x248a04ec7590a5e 0x17b4301852f02de) (w 0x246a46ac5d50a56 0x191c0e8857f05b6 0xf9c47149238c86 0x11541b287df12aa))) (q (q (w 0x180c04e852d067e 0x23540ba824b12be 0x14bc2ea852b0096 0xd3c49043658bda) (w 0x17b4301809d06ca 0x91204ec5d50a56 0x1340764365840e 0x235619d85108a5b)) (q (w 0x89c490c5ab0c59 0x1a2639b8688927b 0x1dfa4aac33b0821 0x27447d4961915e) (w 0x23ee245882c813b 0x1e6a4b1c7210ac5 0x97c04e49698baa 0x17b4230860292d7)))) (q (q (q (w 0x25a64b4809d0a56 0x1e724b6c2af044d 0x1e424b7c2a31176 0x246c2bf4971889a) (w 0x25d61d281d112e7 0x174a4bbc3f50865 0x1c52145c28d0516 0x12c4146c37d108e)) (q (w 0x25e60f98314908f 0x24e24bdc04b02e9 0x188423086030bae 0x25ac4bd819903aa) (w 0x17b4295852f013a 0x17b448a409d92d2 0x17b4484852f0a56 0x14ae3ce852f0a56))) (q (q (w 0x242615481170629 0x8a448ac5af09fd 0x25a624a882c9273 0xe5e2d183970b39) (w 0x25ae21185ad0a45 0xdb24bec495080d 0xf7c1b6497f87c2 0x13bc29b49818886)) (q (w 0x67a4c1c5ed0a92 0x38a4c2c2f305ee 0x10ba4c3c00b0012 0x10d24c4c3fb0966) (w 0x17f406e898b87fa 0x263e06e800e931b 0x21da36ec7390db9 0xdd24c8c57b0afa))))) (q (q (q (q (w 0x13bc299499387be 0x265e1ea84e6932b 0x13924ccc55b0c65 0x13824cdc3cf096e) (w 0x15e4298499d8966 0x9440238174933f 0x159431941dd83ba 0x268605a841484a3)) (q (w 0x19324d1c5c70c9d 0x19ac00349a58b06 0x269e25984308cd7 0x151c4d4c5f90a6d) (w 0x16d42ba49ab89de 0xbfc44745758b6e 0x26b62758524911f 0x149a417c4b9105d))) (q (q (w 0x181431c49af89d6 0x26ce48f864e9363 0xdca4dac33102b1 0x142a4dbc3df0a9e) (w 0x67a4dcc567065a 0x267a4ddc2c70576 0x67416a499f867e 0x13bc29842d58332)) (q (w 0x26fe3038644937b 0x247a4e0c353136d 0x270e32a86510b16 0xca41be88df0dbd) (w 0x18c42e3851291bf 0x194c2df86548a27 0x940dc81588ca7 0x10de22184368cab)))) (q (q (q (w 0x21a2487c5ef121d 0x177447248698886 0x230e2f188c291cb 0x2352330c5dd0cc1) (w 0x179c4d048d58bc6 0x144e2ee85129343 0xeaa41bc621106d 0x199c00343ab8956)) (q (w 0x197632e80068ccf 0x65a003c665000d 0x1aac0cb46658d52 0x65e35781968d53) (w 0x84a355c6bf0425 0x1b0c10946af8d82 0x1afe378837c8427 0xdf2360c6f306f9))) (q (q (w 0x1be41be46c38dee 0xdf637d837c8de3 0xfca379c70507e5 0x1c6c27643f38e06) (w 0x1be638f84ec8def 0x13b237dc71d09d9 0x1cec30844ed8e32 0x1c1639e86108e07)) (q (w 0x1b42308c7350c21 0x1cdc33e46d18e6e 0x1a7639b869c8cfb 0x1c4a373c7370dcd) (w 0x1cdc33247138e6e 0x1afe39b86be8ccb 0x13b21f9c73707e5 0x1cdc30844ed8e6e)))))) (q (q (q (q (q (w 0x19de39c86768c23 0x1c22363c7390d8d 0x1ce439147098e72 0x197639c865c8e33) (w 0x1b02354c7390d51 0x1ccc34b46c18e72 0x1a8639986a08d2f 0x1baa36fc7330dbd)) (q (w 0x1ccc35546eb8e66 0x1bde39986f68d57 0x1bfa370c72d0dc1 0x1cb400346ff8e5a) (w 0x65e3968196800f 0x19c2361c72d0d85 0x1c5c33d46718e2e 0x1a4e38b86928cf7))) (q (q (w 0x1bb2371c7170dc5 0x1c5c38046ed8e2e 0x1c3e38b870e8e03 0x1bc2333c7170ccd) (w 0x1b6436b46f18e2e 0x1a6e36c869a8daf 0x19ca353c6d90d4d 0x1b6436746738db2)) (q (w 0x1af636c86bc8d9f 0xe1236cc14b1271 0xe1238bc81d0b12 0x15ac38b871b8976) (w 0x177c209841907ee 0x1c5e02c89c08833 0xfe438ec333001d 0x1c7e2ef84130822)))) (q (q (q (w 0x1c8e15082a30f09 0x1cb610582091259 0x1cce11582270292 0x15541ef833506e9) (w 0x1cde2fd85368e6b 0x18d239cc4b50e35 0xa8418a473b837a 0x24e61c888768e7b)) (q (w 0x271627f8501034e 0x234c32881e50601 0xf3c26e43018c26 0x19124e4c4bb138f) (w 0x169c31449cb8af2 0xfac46b49cd89fe 0x127421c49cf87da 0x18d40da888293a3))) (q (q (w 0x184c32841b58c6e 0x2756061892e93a7 0xb8c0c481470d61 0x226a4ebc2e5047e) (w 0x8fc075489b8942 0x22407b49d9831a 0x27762e4843493b7 0x277e0758181048d)) (q (w 0x6324f0c1631359 0x235a4f1c0ed047e 0x181431a49e58186 0x30c33389d693cf) (w 0x278c0748051009e 0x354003868293af 0x1d1409a87748d07 0x27ae1c8840a93d3))))) (q (q (q (q (w 0x11f44f6c3eb080d 0xae4307828301ee 0x1c36686b10d1a 0x3ac061823d0cce) (w 0x51c0a6816102ba 0x1884110818f031a 0x30c07440f78232 0x27be10782428573)) (q (w 0x57435649f18186 0x27d6089893093e7 0x1e2a4fbc47d0809 0x128426a49f984aa) (w 0x6224fec47d13f7 0x17d44e949ff82d6 0xbac0ca82ee9403 0x1e2c17c879c85d7))) (q (q (w 0x280e25e838485df 0x16ca502c5b10485 0x185c31a4a0789ea 0x282e0cb86ca9413) (w 0x12044fd4a0d856e 0x21e61a8887893f7 0x13f427f814d064d 0x104a508c5a7141f)) (q (w 0x285605c8a13887a 0x3a50bc3f50bc2 0x87c3564a198176 0xc4c16c82dd13c6) (w 0x286e15c8315054a 0x104a50ec1630a4d 0xd2440a4a1f8172 0x28862d58240902b)))) (q (q (q (w 0x1dc2511c31f0f19 0x27e43c64a258232 0x275606389d4944f 0x8ec0754a29848a) (w 0x28ae0c5814d1452 0x174a516c34f0f01 0x38430984f10432 0x10cc1a783511006)) (q (w 0xfd42f0843d085e 0x199436282b2945f 0x28c2519c27b1463 0x277c493862d04ee) (w 0x1ab4515824093bf 0x182c27f818502f6 0x1b52515c5ab0b4e 0xbb61768a35832e))) (q (q (w 0x20ec4004a3784ee 0x18a251cc33f069e 0x211a519c62f1466 0x28ee45d862d0c12) (w 0x63c2818051064d 0x28fe305862c947b 0x17d432b4a41853a 0x20c62f388309487)) (q (w 0x19124c7c0df131d 0x102a522c1c5038e 0x7d435b86c10646 0x48c09281a7148a) (w 0xb3c2f089b0948f 0x129c2508a469363 0x26c62ad84d31362 0x291e0e281c70c91)))))))) (q (q (q (q (q (q (q (w 0x158c39486bd03ea 0x69c4d8838d09a2 0x1e72268c123024a 0x17842ad84d110c2) (w 0x1afa268ca25059e 0xe8c2b1872113da 0x26c626d84d5071a 0x69c4d884d10f35)) (q (w 0x1e5c0b1890089a3 0x19142bc85a30a9e 0xf8c18f82d7124e 0xb3c0898a270e82) (w 0x2182480c123024a 0x1e7417a89b18ada 0x44c2f089011446 0x4943c682cf024a))) (q (q (w 0x1b0437e4901944a 0x292602980ee9447 0x9c2525ca230792 0x62a526c237042a) (w 0x293e02780ed006a 0x23b419189ed1495 0x136c26a83a309a2 0xf22268c1e91202)) (q (w 0x13443cd49ed9446 0x158c38c86b689a3 0x69c1c68a2383ea 0x258e35f89629497) (w 0x1e3a528c1a7071a 0x285e3cd8a25142e 0x2912529c1a712c5 0x28860e281c31442)))) (q (q (q (w 0x169c275857f0c85 0x7d40c981a3138a 0x295636086b70e56 0x295e0fa86650d69) (w 0x10ba50bc4d1142d 0x1e5c52cc5f9069e 0x27b41c484fd09d6 0x1e3c1fa843d14a2)) (q (w 0x29461d1849d0942 0x28ba52dc1a70ac5 0x13ac3c7879d0bea 0x1b7438c8a5b141e) (w 0xe8c24e83c90dfa 0x3ba517c0e504aa 0xe342818a5d830a 0x29445178a5f8712))) (q (q (w 0x29461a48384945f 0x136c26a8a49145d 0xfd421e8432945f 0x27b2531c78f14c3) (w 0xe8c2508a4914be 0x29962c188d294bf 0x299e3de87c10bf2 0x17f43ce8a650f2d)) (q (w 0x296c50784eb14ce 0xf2437e86dd0e32 0x298a532c3a3093a 0x299c07685fd0182) (w 0x13f428184eb030a 0x12745328389071a 0x3b40c0824494c7 0x29a602880ee94cb))))) (q (q (q (q (w 0x299406180c70cba 0x1c6452d8a0f0b5e 0x283e1e486fd0dba 0x31c32e87150961) (w 0x16bc0a68a650186 0xe241c684fd0a06 0xe8c5318a0f06f2 0x3042fa8a60941f)) (q (w 0x7cc07687c30fa2 0x28bc52f8a0f00a6 0x135424e84db09a2 0x19ac37744d1942e) (w 0x285e0b788d8941f 0x28be13e86ab0d59 0x236250bca171005 0x16bc2934a5f83c2))) (q (q (w 0x1346268879a94c7 0x15740fa86bd06f9 0x129c3148a45034a 0x29ae30388bb0942) (w 0x91a536c125144d 0x277e4ef81c50386 0x62c35b81c303e9 0x102c19284fb0cba)) (q (w 0x277c07380c3018e 0x884536894d034e 0x277e09181250232 0x39c0638019125d) (w 0x90c03284f509ee 0x1ae413c86770b66 0x7d452b89f10d6e 0x62a00cc1a7146e)))) (q (q (q (w 0x39c0638007029a 0xacc4f882470d96 0x640ca81c50386 0x211c51d860908d6) (w 0x902032c1a70aba 0x28ac0bd84f7838a 0x18a44e681a50b56 0x27c41f949cd8c5e)) (q (w 0x182c3168019146e 0x69c0fa8a570d6a 0x24bc36440198aba 0x62c316814d0566) (w 0x90407380c70b56 0x7140e189f1048e 0xdec00c83f3832a 0x29b44e681a700ca))) (q (q (w 0x49409189df14d6 0x21da032c2210232 0x6945228a6b052e 0x128426d83a31176) (w 0x292430386290aba 0x273627585b28d6b 0x157c515c1a50c5d 0x157419188ec94d7)) (q (w 0x29be14b8a3e91db 0x1c04314855d0791 0x7d452b86bb0c16 0x29c626d83a314d6) (w 0x1b1c03181090565 0x1441e486fd0cee 0x211c51d846d01de 0x42626d83a30442)))))) (q (q (q (q (q (w 0x15741c4894f0c51 0x29c40ca810888db 0x19426d846d14d6 0x1ac438083c88213) (w 0x29bc26d846d0746 0x194535810903d6 0x134403286b51492 0x291c13b8a5680cb)) (q (w 0x62084c8bb101a 0x1aec38083c906f6 0x6653581f51466 0x46400c8a6b07e5) (w 0x29b42368123024a 0x494091810913be 0x29ac03284d509a6 0x1efa00cc22109a2))) (q (q (w 0xdc293406594ce 0x71c0e189ac8213 0x11b627584fe87e7 0x101c2058323139d) (w 0x19de1d6852289a3 0xb0c3c246b5874e 0xd408442c3858a 0x1aee1c483268213)) (q (w 0x26a24a7c2d70481 0x26a6401854f069e 0x13f24efc5830b45 0xde41e44a3b89d6) (w 0x213c3e0437986f6 0x140a533c7bf0f66 0x1912535c38f0726 0x7d42bf819305ce)))) (q (q (q (w 0x1b5435e872f148a 0x1b0c1be86f10b4e 0x29ac529846d09fe 0x129c23384cf14ba) (w 0x1e3235ec4cf1492 0x69c5114a7184aa 0x11f436e86ba9447 0xe942bf8a550e56)) (q (w 0x140c2d38a690c86 0x292c52e846d09fe 0x291e26c838b148e 0x1972509c3f51425) (w 0x2992525c0c70186 0x13fc2d78a6913ca 0x29745278a6b14a6 0x27962678467094e))) (q (q (w 0x1adc525818501d5 0x1ade0d1814d03ea 0x292e122818101d5 0x292c073823f0315) (w 0x13fc2d785a70c8e 0x48c35b8a6b1446 0x642678a271442 0x1af64f286bc8d6f)) (q (w 0x279611b85cb0c69 0x6435e8a49148d 0xe4c52946b78d6e 0x288e0928a5c8d7b) (w 0x1b0416d872b11e1 0x13fc23685a710ee 0x129c35e8a2314d6 0x7bc0f5801908ce))))) (q (q (q (q (w 0x1acc39448f18d6e 0xb6c44d4a4794b6 0x248a35eca470d7a 0x1af427f846d0b4e) (w 0x169c52384fe8d7b 0xe94324864305b6 0x1364511838b0d7a 0x7ac092801911e2)) (q (w 0x191a35bc6b703de 0x211a35ec2db0c1e 0xe4c27e48f188ce 0x27962f089e489fb) (w 0x1f72523c5830ca5 0x179c5094a4b8bce 0x2976421879c94ab 0x1e343cd85e1058a))) (q (q (w 0xd3c2984a658d6e 0x29d62c1854f14e7 0x1dc253bc4eb0211 0xfd420b4a79859e) (w 0x288e5118a6494f7 0x1b02478ca6b11e1 0x296c28186bb08fa 0xf2437e86dd0e32)) (q (w 0x11b40b546bb94d6 0x23c435d84d88dfb 0xd3c1f1836e8d77 0x23c640187550a9e) (w 0x171c3098a171351 0x26a62f086370c62 0x18d416b82910621 0xc8447886131402)))) (q (q (q (w 0x17844d4855b0a06 0xe9c4d780650f36 0x297c1294065893a 0xa4418882d712be) (w 0xc8447886130c6a 0x17844d4855b0a06 0x1e2c2fe82150f36 0x19426c83a1135e)) (q (w 0x3bc02681810d76 0x4940f980e90182 0x1adc00c8a2314d2 0x9c2032ca65024a) (w 0xc0c07280650472 0xe94321406594ca 0x18aa281c4a709b2 0xc4235bc55f034a))) (q (q (w 0xfd450a46bb85b6 0xac00749a98bce 0x1e3c4d48770942b 0x122450bc4911353) (w 0x295652a87b49447 0x6600c8a2300c9 0x1962af88e10d6d 0x10d441888790825)) (q (w 0x205e02788168d6f 0x1e5243cc6050a05 0x14433340198032 0x288e0d38a2a91c3) (w 0x195a515c50305e1 0x293c37e4a5f8b06 0x1a8c0a381af0312 0x1bf636986d50d52))))))) (q (q (q (q (q (q (w 0x1bc42b18a110a05 0x1c8415b8481091e 0x199435886c50db6 0xc5413b86fd05e2) (w 0x1a9c3724a118626 0x293c2368a3d02d6 0x51c0d7818914d6 0x63a508c3151422)) (q (w 0x1362532c14d00a2 0x13621bcc46706f2 0x126c1bb838b0962 0x1c4c37f870f06f2) (w 0xadc36286cb0d9a 0x12c6309887a86f3 0x1bfe1fa843d10ad 0x178425887df1006))) (q (q (w 0x24c43c585fd0f36 0xde408289ad0202 0xb840e4818d00a6 0x9dc110819103a2) (w 0x285c50883150626 0x5f412241058442 0x28f410780c30963 0x199435886db0cce)) (q (w 0x123431382a714ca 0x62411f80e88e27 0x286c1bc487b828e 0xb7c029871310f6) (w 0x41440b89e305ba 0xc5418982770442 0x1a7c51586c0820b 0x13fc2d38a4f02d6)))) (q (q (q (w 0x51c0d7818908da 0x122413b86fd141a 0x88423e848b090e 0xf8c2a7836e86f3) (w 0x1d4c4008a390dfb 0x102419088f1109a 0x13c029824907da 0x3bc4d686c5009a)) (q (w 0x74417081c9056e 0xa4411083790322 0x299418a831304ee 0x64082848b0912) (w 0x1b2c43d82b686f3 0xde415c8817000e 0x299408284890916 0x88418a831304ee))) (q (q (w 0x178452540078032 0x10f42fe86b6820b 0xde63e187b307ea 0x3c3e1833314f5) (w 0x295406f80dd04aa 0x28643e146b7820a 0xde406f80dd0d6e 0x95450b81050f66)) (q (w 0x14e21bcc0070f16 0x140a35bc5f50b06 0xe12389c6f513ce 0x185421a8a610776) (w 0x18d421e83f50b7e 0xfd421e840f0656 0x3a406081050f36 0x21ec162879a90f7))))) (q (q (q (q (w 0x18d443c87de90f7 0x1f7437a82c51086 0x205c497887b020a 0x120424782b90f1a) (w 0xde45328a171352 0x1f42082c0070032 0x67a1bcc7cf111a 0x15b4042831f03c6)) (q (w 0x18dc1f182010c2e 0x1dd43a289e91102 0x9540f1c2c30f7e 0x1e34077804d00a6) (w 0x4142458489000e 0xe944eb86488903 0xde437a84a709b2 0xde640b8777125e))) (q (q (w 0x123e3ce85030de9 0x123a43cc1f9033d 0x1e6c42188810c0a 0x29a415c8817125e) (w 0x1c4c3c3448f8586 0xb0c3cd8843091e 0x29a415c8817125e 0x123c2f0879a891f)) (q (w 0x120453482b906f2 0x1224243848b08fa 0x1e00c8007020a 0x1e3a082c1191351) (w 0x41400342b98bce 0x1206092878c86f3 0x1e7418f82d70c8d 0x185c43c848f8586)))) (q (q (q (w 0x18dc440856d0c0a 0x123a389c1130586 0x1cfc10086350c0a 0xb0c3cd88430e26) (w 0x123e08981230232 0x1224240879b0bc2 0x1e00384cf06f2 0x304007843d10c5)) (q (w 0x284c05d80ab01d2 0x1c3c784d5093a 0x13c26842b98572 0x13541d18a6901de) (w 0xae4003837989b6 0x1c4e10087448573 0x191a082c1050571 0x90c5364863894e))) (q (q (w 0x6bc36482b304ee 0xfb4314862d125e 0x39c20385b10b52 0x49408c8221009e) (w 0x13ec205487b94ca 0x6340ae8a331263 0x21ec536818f028e 0x21ee09281190442)) (q (w 0x58c47884a709a1 0x16c419081e3048a 0x13c07384070816 0x1e6c2f08843009a) (w 0x78e09181190586 0x3da478c2010ea9 0x78c4fc88f113b2 0x2404421848f04aa)))))) (q (q (q (q (q (w 0x21ec161879b0bc2 0x48c092811914ca 0x6415c81050902 0x183c3224007800e) (w 0x3de27485008033 0x26c2082c58911a5 0x67a0f1c5e1059a 0x1c3ca42b983f6)) (q (w 0xe241c68810800f 0x1bc439385608587 0x1a42b681be891f 0x23c62a2879490f7) (w 0x1a480c38d10ed 0x160c299400791e2 0xa5c35d49a98a9e 0x7ac0f786b08d77))) (q (q (w 0x161c0b785329363 0x1e64003879093af 0x27661788310800f 0x14c24f1c6d505e1) (w 0xd3c2c184390b9a 0x171c32b49e98a9e 0x27a429881dd141b 0xd3c2fc85830d6e)) (q (w 0x17f44c7843283bb 0xd4406f84348d6f 0xcac1b64a118bfa 0x12f401e838507ae) (w 0x17d440a842f086a 0x194250bc35107ea 0x286630981e3111e 0xb8450dc2a50d61)))) (q (q (q (w 0x1af443b4a2b85b6 0x28e61f584049467 0x90a51ec6170c71 0xbd44d948cf919e) (w 0x14024d9c1fd03f2 0x1cbc2bf4a4b89d6 0x7762a781dc949f 0x15044f083a90a4d)) (q (w 0xe5a52ac16309d6 0x26cc1cbc54f0b06 0xfd452c4a6d8b06 0xcfc2184a59887a) (w 0x16141c24a7b8182 0x153c1a7837294fb 0x2a061eb838494ff 0x2ac2094a83879a))) (q (q (w 0x2a1e16f880c950b 0x14ca544c5791249 0x15342c1864d0b8e 0x19342e385309517) (w 0x15345458583013a 0x129c25086f09517 0x129c25086f4951b 0x2a460d28876951f)) (q (w 0x27da549c5790c91 0x83412049f787d6 0x2a5e2d588c0952b 0x2a661fa843f0825) (w 0x136a54dc2cf1111 0x124426a43c7878e 0x21e60fe8878953b 0x2a7e060833f0871))))) (q (q (q (q (w 0x20c2550c4890f7d 0xd3c2184aa387ea 0x221c19e8370954b 0x233e16f88ce954f) (w 0x14dc29881e102e9 0x15c1f183729553 0xdcc010836a9557 0x2ab619e836a8043)) (q (w 0xdb2557c0ab0829 0xa444cc4ab1807a 0x2ace2ac86029333 0x1c22485ef0bb6) (w 0xd4406f8430800f 0x2ade1fe800e956b 0x244a55cc6070c85 0x162c3274abb8b12))) (q (q (w 0x2afe2b5882a957b 0xe12003c0070f21 0x17ac3014ac1873e 0x2b1610c82369587) (w 0xc4a4a0c6051281 0x1ad426c4ac787e6 0x2b2601c83448d6b 0x158419486e30e4d)) (q (w 0x157419188109597 0x5a60b482449023 0x1ac4356866713aa 0xe941d08522959b) (w 0x12f421746b58d6a 0x29d62fa8a74959f 0x14ca568c3250815 0x17ac31e85310a56)))) (q (q (q (w 0x2b4e151862a8a57 0x2b5633287210ac1 0xc4256bc11f0769 0xeec1ae4ad985be) (w 0x2b762fb895e95b7 0x177456fc5650c61 0x17cc2c189b295c3 0x2b961ed838495c7)) (q (w 0x10ca573c5670b49 0x15b431b4ae981b6 0x784297817895d7 0xccc4da452f8096) (w 0x92436d8328936b 0x2bbe1d4834695db 0x2bc62b481530a19 0x14ca4e8c3e713a1))) (q (q (w 0x1432579c531013a 0x13bc49b4af589de 0xfd421a4af78a92 0x26d64da841095f3) (w 0x2bca4c1c1731305 0x2bee2f6854909de 0x2bf606280c90cd5 0x103a1d5c3ab0765)) (q (w 0xcc420743b387ea 0x113c4da4aff889e 0x21fe21d887e936b 0x1692580c1d502f1) (w 0x288c18a4b0387be 0x12dc4e34b05854e 0x2c261ef84e4960f 0x2c2e233846b080d))))))))) (q (q (q (q (q (q (q (q (w 0x2c3620780290825 0x4640744b0f8bb2 0x2c4e09280e89623 0x211258ac4a515ad) (w 0x110c26e484588a6 0xccc2084b1787be 0xf942714b19816e 0x2c7602d87349637)) (q (w 0x14c252fc5f314bd 0x17cc2c78b1f8696 0x26962f989a49643 0x2c8e2c484bb0ca5) (w 0x55a128c5dd04a1 0xb2431b4b258376 0x215e2fc8856964f 0x1052284c509082d))) (q (q (w 0xf7c01044158662 0x845564b29869e 0xf7c221856b155b 0x13bc4614b2b9606) (w 0x44400d80f2965b 0xf442724b2f815a 0x10cc1dd84349663 0x17bc21f84329667)) (q (w 0x2cde2ac8ac2966b 0x104a59cc5ed0c05 0xc4a59dc5d508a2 0x15343014b3d83e6) (w 0x152459c4b3f8bda 0x2d062a986029673 0x2d0e21780490865 0x2d0a1abc3570861)))) (q (q (q (w 0x2d162f783f5087e 0x2d1e2ea85ef0c05 0x10c41db83fb0709 0x11241b98887086a) (w 0x2d2601f80470bde 0x2d2e2f784450c05 0x2a2a023c0470869 0x160c2954a8b8bda)) (q (w 0x2d36117850c8a57 0x58c4684b4f8c66 0x2d462528a8691a3 0x217220ac5e30829) (w 0x2d4e1fa843d0bbe 0x2d562ef80b10825 0x18d2443c351110d 0x81c4b64b578b92))) (q (q (w 0x3cc13080be96b3 0xf54196836c817f 0x2d4198841096b7 0x10dc44c838496bb) (w 0x2d7e25c84dc9133 0xd5a5b0c5651479 0x2d6c44c435781b2 0x226602c80d906a2)) (q (w 0xc3a5adc04d01e5 0x186423d4b6385be 0xee43294b65896a 0x17243184b67876e) (w 0x17e41a7853896d3 0x2db61fe885696d7 0x17bc5548b490a6d 0x21d25a4c551069e))))) (q (q (q (q (w 0xb3c1284b6f859e 0xd2c1b94b718c26 0x2dd608f831096e7 0x10c402c83b706d9) (w 0x115c5ae4b7781b2 0xece19883b296bb 0x142a5bcc3fb0865 0x16ec2e68511164a)) (q (w 0x2df6093831496f7 0x2b7a5bfc5fd04a5 0x103a56fc5dd0c26 0xe042624b818bbe) (w 0x25de2fe89769707 0x4121cac3950b3d 0x1a840b541058976 0x2e1e0dc8156970b))) (q (q (w 0x2aea5c4c5690a19 0x91255dc37f079e 0xd6c55b4b8b9046 0x2ade2fc84310866) (w 0x108a5c6c06b0215 0x1041ae4b8f87d2 0x2e461b58375077a 0xdf25c9c5f30a61)) (q (w 0x1bfa5cac39308ce 0x17ec47746ff8bf2 0x160c2f9853891df 0xb8c1728876972f) (w 0x24dc0db89029733 0x21d431885c70a1a 0xb3c3bb4b9b8aca 0x2e7e07384d8973b)))) (q (q (q (w 0x1d625d0c1270e81 0xb0451e4ba3824a 0x12244a94a3d833e 0x2b764478adc92a7) (w 0x2e9606588230485 0x18c40de8285033d 0x1cb41134ba78c6a 0xece2f183b28e5b)) (q (w 0x2b3e2fa83fb159d 0x18ba455c6071155 0xab41128ba98356 0x91401c84229757) (w 0xe841a34bad819e 0xb7c25288a8975f 0x1c1637887049153 0x2652551c43d1545))) (q (q (w 0xd3c4d5499582de 0x216642c84209357 0x15fc1e487010e5d 0x13541c586430a06) (w 0x2ec6252812509b2 0x62a5d9c4ef14e9 0x54c3304bb580a6 0x2ede2f9895e8cc3)) (q (w 0x19cc02a4bb98b06 0x29ce2778a729777 0x2ef632b85c90871 0x2efe30384a50c85) (w 0x3ba5e0c5610c55 0xcc420b4bc3822a 0x4e42734bc58bc6 0x2f261ef844f178f)))))) (q (q (q (q (q (w 0x2f2e2ec84551585 0x180a09ac135063d 0x11744384bcd88b6 0x2f461488894979f) (w 0xad419486e10d95 0x2f4e19f88e28d97 0x104a5eac58b1375 0x2d5e2ef845316ae)) (q (w 0x126a5ebc3b709cd 0x113c273449b8716 0x238a5edc3df17b3 0x2f7628183a10b52) (w 0x13624cac5fb1329 0x15342954bdf8786 0x2f86244893c8a57 0x2b7206bc0d716d9))) (q (q (w 0xf6c2d24b6d8b06 0x112c42b4be38ad6 0x2f9e1f284e497cb 0x176454c4be98276) (w 0x2cd61fa8b349533 0x35a1d9c43d0765 0x117438b40d78896 0x26be29f89ae8e2f)) (q (w 0x29da5f5c53f1359 0x17b45794a778a7e 0x2bfe2f18afe95e7 0x2c725b0c5dd16c1) (w 0x4dc5c64b1d88ba 0x1c7e227871e971b 0x11b24f4c5f513d1 0x179c5424bed8a7e)))) (q (q (q (w 0x20462498810950b 0x2c1a44cc44b1131 0x17dc50c4bef8886 0x29b62f98a6c9433) (w 0x2e6a50bc43d142d 0x68c0324b9b8bae 0x130c1c184c680cb 0x14d42e085388707)) (q (w 0x131e2a089e08987 0x23b229ac3f91509 0x154c5cd45398926 0xb0e24982c291db) (w 0x27862a185450fed 0x21ca4c5c0911315 0x121c1be4a858296 0x13ac4754b9b88fa))) (q (q (w 0x27942e4850891d7 0xb3c284c6350c6e 0xac0ac4bf18172 0x18dc2e481bb082e) (w 0x2e4167888113ca 0xfcc0c441598bbe 0x2fd60a7822897e7 0x2fde0b2804f0315)) (q (w 0x2fe62b681ff0b49 0x203a5fdc1630489 0x18544404bfd8196 0x30061cd863697ff) (w 0x108a601c3e109cd 0x138a602c3f1018a 0x9e41204c0787be 0x252c2924c0984ee))))) (q (q (q (q (w 0x302e0e381c51297 0x18da606c0cb01d5 0x270a607c56d059a 0x234c2c581bd174e) (w 0x18c42b58385096a 0x41630981051086 0x30461ef844f09b9 0x235a609c0c50841)) (q (w 0x107c0628c158682 0x1c542574c17901e 0xd842094c198d82 0x10e21b0c8ad082e) (w 0x91260dc5f507f6 0x101260ec0cd041e 0x54260fc493127e 0x1a540a84c218346))) (q (q (w 0x308e0658b8a8d2b 0x30963c884a50f39 0x309e3a0811d0ee1 0x26225ebcbd709c1) (w 0x190a4c4c5f9069e 0x1912614c60d0952 0x1bbc1a34c2b9042 0x12a42558876985b)) (q (w 0x30c61048226985f 0x30ce2dc85cd082d 0xe2e26c838b09a9 0x126c61ac6c30e19) (w 0x1f8c59687e4986f 0x29ce2a58a72965b 0x158a61cc14b0fc5 0x13ac47584ff0722)))) (q (q (q (w 0x6c42cf4c3b8296 0x92433741bb8376 0x30f625586488cdf 0x16cc26884690e09) (w 0x1c0c25286488e0b 0x47c54e47038b66 0x9142d78524953b 0x59c17288e6987f)) (q (w 0x17f406e84329883 0x15942d24c4387fa 0x311e0a58228988b 0x139a5eacbd512bd) (w 0x25da624c13d088e 0x1c1c24b497781b6 0x6741694c4b8d7e 0x65c4f14c4d8332))) (q (q (w 0x313e22588b693c7 0x3146251849f0de9 0x24f2629c1c70afd 0x223c32b4c55892a) (w 0x2cc22b84108caf 0x741b64c578666 0x90a62cc3330822 0x24ca62dc2070196)) (q (w 0x30944064c5d8296 0x317e2a38532984b 0x318637a86eb068d 0x235a631c16311cd) (w 0x58c0c64c65819e 0x31a6320824698cf 0x130a635c5f30c9d 0x19ac6164c6d867e))))))) (q (q (q (q (q (q (w 0x94c19f865a985b 0x9142d884288cb7 0x1434481850a98df 0x31c637b85b29207) (w 0x24e0148093001d 0x233e25280cb119d 0x235a639c65f0845 0x8b41204c758746)) (q (w 0x32c502842898ef 0x177c1fa8b0c940b 0x31ee20e824698f3 0x6bc27f4c7d935e) (w 0xa7c3594c7f8352 0x58c46d4c818526 0x1741b94c838a82 0x321e244892a990b))) (q (q (w 0x2302644c1250625 0xd12645c16314c6 0xa9c43b4a0f941e 0x112c6424c8d852e) (w 0x21be32e886e990b 0x5240c74c8f841e 0x324e06082529923 0x18a2337c66f00a9)) (q (w 0x90264ac6090906 0x31da531c16314c6 0x58c1234c97893a 0x322c63d8c769933) (w 0x11a63dc16305be 0x181c31540478096 0x327623f89909937 0x101264fc1430455)))) (q (q (q (w 0x52c1124ca187d2 0x32964ea86ac9947 0x892379c66b0de5 0x15ec3214ca78412) (w 0x14840c54ca9894e 0x51c0f7818e9957 0x32be06280ea995b 0x32c60a683250a01)) (q (w 0x5960b28343135d 0x16ca509c5df1425 0xa6c6184cb38d56 0x238647080ee9863) (w 0x32d63568161125d 0x32de305829b0c55 0x225a65cc2d70ca5 0xc46374cbb8642))) (q (q (w 0xc4265ec0cb0066 0xb6c3584cbf85ae 0xfa460f4cc185c2 0x33162fd82529987) (w 0x2552663c3a906f9 0x56c1234955816e 0x1cf60f9873c9993 0xf1a665c5a70a49)) (q (w 0x33c49743c7891a 0xc3c0bd88e6999b 0x7240e88524999f 0x334e1e1836c99a3) (w 0x23da59ec1271679 0x3aa66ac8330b62 0x63266bc04f0192 0x33661a380330072))))) (q (q (q (q (w 0x108a515ca2b0629 0x5c0c74cdb98c2 0x19ac1a1842299bb 0x119c51c4cdf95fa) (w 0x1b8c6608c3c9473 0xc3a670c32911be 0x338e109827d04f2 0x1012672c2cf0c69)) (q (w 0x160227ec32309fa 0x26b4673c9af0752 0x1cc452d8bed02f6 0x1af21f9c3f30e52) (w 0x15ec358837d0952 0x296c5f6817b135a 0x337c333872907e6 0x296e0b281eb03de))) (q (q (w 0x338c24c84690b65 0x33a666f86670e22 0xe9c61acc350931 0x31440784231616) (w 0x101c1c7822119d2 0x13ac1f48409064a 0xd0433b4ce982ca 0x337c33bc37d182e)) (q (w 0x157c5f64cdf87d2 0x33ae0af817d10ee 0x26b40c481471321 0x16cc1088ceb19db) (w 0xe9c60c84eb0c0e 0x314657880f0846 0x13ac1f4848319be 0x2bf433b4ceb82ca)))) (q (q (q (w 0x33a408b848501d2 0xe3c275816519d6 0xfa42048325080e 0x33a61d48ab88cef) (w 0x2fb2675c4ab083e 0x61458583a714a6 0x314657880f0846 0xc94203838f14b6)) (q (w 0x16ca529c3e90812 0x2fb44e286230422 0x203c2118185074e 0x120c66f80c5195e) (w 0xe3c275816514a6 0xfa42048325080e 0x19dc3cb4a5383d6 0x19dc52987968cef))) (q (q (w 0x2c2c38884988cef 0xe3c211841f15fa 0x296e1f484070812 0xdc41b783df08c5) (w 0x160c2f988d299bf 0x33045dc879c99df 0xc5416b82a50f36 0x32408b86670626)) (q (w 0xcfc2118a5b018a 0x106c20185ff19be 0xfa4204832101ca 0xdec24c42a58a9e) (w 0x1c4452d8cd919e3 0x3bc57e81170dde 0xe3c152804d01d6 0x145c1f484070812)))))) (q (q (q (q (q (w 0x724312830e854b 0x1a7c671816b0b66 0x32427c865d0cce 0x32bc075818d031e) (w 0x62266cc32507d2 0x16cc27c86b10392 0x338c13b8625054e 0x39c3338313062a)) (q (w 0x337c19f8423018a 0xa9466c804d009e 0x106c20185ff0a9e 0xc94190840701ca) (w 0x88428b83e90812 0x12641bd8346854b 0x2bf408b86ef0e22 0x13407580ef0192))) (q (q (w 0x39420d833f19be 0xc4413f810699b3 0x19d403186b1052a 0x32408b86670492) (w 0x33642118a5b018a 0xe3c19084030bfe 0xfa42048325080e 0x7ac0f781f30a2e)) (q (w 0x13ec31540638a9e 0x1ac40b5860b0316 0xc2c32e86670d3e 0x32bc07580ef0192) (w 0x9260f581ef064a 0xc4427a827d0b65 0x1ac430582970c56 0x108c06280e70cce)))) (q (q (q (w 0x1340278cdf067e 0x17fc2a780630492 0xc84072841b0806 0x145c1f48409064a) (w 0x19dc15281eb03de 0x169c2758bb080c7 0xadc0c88c7f05e2 0x494644831504ee)) (q (w 0x13645d7841e81cf 0xe3c0738a5318a2 0x14c203848b0912 0x2bf4377892f01de) (w 0x199c366865d0da6 0x49407480c9018a 0x18c1f48409064a 0x314c00c40638442))) (q (q (w 0x18b2073ccc10956 0x9fe24182498c12 0x13541d0847d0de9 0xfa426c841f0716) (w 0x19d62af862a854b 0x31840b18c1d11ad 0x2c2c1c78325197a 0xe9c2038409181a)) (q (w 0x32c40783e90852 0x18e51380630cef 0x1f4246bc2c51739 0x9f41094a53909a) (w 0x63c0e1816a84fb 0x2c6c3e34a5b8316 0x2bf45cd4b9d8e8e 0x133c25180e9175f))))) (q (q (q (q (w 0x3aa5d8c3e9080e 0x2bf43358c51809e 0xe601c818a995f 0x1262031c67700c5) (w 0x31457646778e0e 0xe3c66cc0c9197b 0x210c5b787fc99bf 0x1f02679c5e10ee2)) (q (w 0x33d63dd877516e2 0x1924679ca7919e5 0x63c08b85210612 0x5400b8a690316) (w 0x45c24c4cf795da 0x1c24376834706f6 0x296c092869f0d4a 0x337c00a801714d2))) (q (q (w 0xfa420f862119ee 0xe3c06480c50196 0x33e63058bc099ef 0x120c35f88770e42) (w 0x57c0f7879b19f7 0x29a40c5818f0616 0xd045768015002e 0x182c3154cfd871e)) (q (w 0x1aa41bd849919ff 0x1c643768561068e 0x1a7c35281ef0e12 0x49408b830b0386) (w 0x29a40c58a5b031e 0x33f466f8015002e 0x10241c7878d19ee 0x32c1f4841f080e)))) (q (q (q (w 0x1c2640780c9018a 0x5440c6819102d5 0xc3267bca5b1842 0x64c0c881a905e2) (w 0x1c2267ecc2102a2 0x32c4fc470980c6 0x1afa384c709101e 0x12643838cf30956)) (q (w 0x19da680c4cf0c42 0xa0a67dc6bf19f6 0x1c84344866513b6 0x16bc2d3862b0ac2) (w 0x33ec1d685230f36 0x1e3418581ef0612 0x70c267841d1a02 0x45c08a8b9c8d13))) (q (q (w 0x63c0c5849d0d12 0x133c0898015002e 0x335c1c78cbd14d2 0x101c03184091616) (w 0x1e6a08ac70907d2 0x1aa467f811719e6 0x1e3418581ef0ac2 0x1a7c38c86c10956)) (q (w 0x29a4065811514b6 0x5c0c7818b0386 0x101c1c78cbd002a 0x18c3848b0b19ae) (w 0x32c4fc83e90812 0xe9c02888de822b 0x454344c42301d6 0x101c2048b0b071e)))))))) (q (q (q (q (q (q (q (w 0x18e384806307d2 0x1e4a08ac29719f1 0xb7c32247098272 0xb3c3098786973b) (w 0x30b267cc87515c2 0xb7c63d824702c2 0x34061f48423074e 0x632681c4a906f9)) (q (w 0x1efa610c18b1842 0x545764d0599ea 0x133c00a80ee9a0f 0xfa420484071762) (w 0x82463f82b49763 0x34263d0814b0456 0x52c115829f1875 0x13ac2d98d090f12))) (q (q (w 0x12641bd8469185a 0x8aa61dc6670d9a 0x342636c814b0c4e 0x32461d8d0b8f12) (w 0x1c442038409071e 0xfa420f8caf0e52 0x2bb407e880f018a 0xe3c40780c9018a)) (q (w 0x34361f484070812 0x28ae4d88a2b0625 0xa841154d0f8d7a 0x30ec3c687890296) (w 0x1c440648407071e 0x31420f8caf0e52 0x1c461f48409101e 0x1c444b48d090ee5)))) (q (q (q (w 0x2bb468683e9080e 0xe3c40780c9018a 0x1c461f484070812 0x694505ca0b0569) (w 0xc2c11587889877 0x5c534818f0f1a 0xfa42048711002a 0x6bc2b1471180c6)) (q (w 0x342636c814b0456 0x203c57e87290f12 0xfa42038409071e 0x101c204880f19be) (w 0x342c5764cdf87d2 0x101c204838f19be 0xfa440780c9018a 0x8240818c3a99bf))) (q (q (w 0xc0c3c482290456 0x2ae41d488769877 0x34461a088769a1b 0x94c2fd85f71006) (w 0xab468682ef04de 0x8a411582050412 0x70c61d84830f12 0x5c0c5818f02b6)) (q (w 0x29a42038409071e 0x32c3888cdf00a2 0xfa4407841f0182 0x1c462ff80e500c6) (w 0x2c2c66b8cbd0d11 0xfa42038409071e 0x32bc39485628d13 0x8a4115820b18fe))))) (q (q (q (q (w 0x1e2436c814b09ea 0xfa42038409071e 0x101c3448d0b0d12 0x1a26388806307d2) (w 0xdf2109c6670425 0x12a425586071986 0x32be03187889877 0xeb434f852314b5)) (q (w 0x63c0e188770d52 0x8240d28cbd8316 0x32bc114822b0b5e 0xe3c00b841d031e) (w 0x10245858c0d01d6 0x1a240008051080e 0x296a344c3e90e22 0x1a7c60b83a1173e))) (q (q (w 0x52c57e865d1736 0x32406280cb064a 0x11f4204841f101e 0x19761f48407090e) (w 0x8240d281c31415 0x8a4115818b031e 0x3bc0928cd9002e 0x121c244865d1a0e)) (q (w 0x1e2447b84070812 0xfa440780c50192 0x18e03186891762 0x191c3248469198d) (w 0x1a26333865d9982 0x2ae440681d11a19 0x1954562800e8e23 0x2cbc079811100b2)))) (q (q (q (w 0x4cc05785e111ae 0x1f1c3bb87cf10be 0xd1c3768a4e8cab 0x22c2d984eb10bf) (w 0x30a443382e10cbe 0xdec20f80370c8e 0x293c32a87a0949f 0x11a424284830eb2)) (q (w 0x203c060806307d2 0x3392527c32509e6 0x1afc1d486430c0a 0xe3c3ab84990e0e) (w 0x2b163b685e1083e 0x1541878cad1981 0x26c4687811b0206 0x1af41be86f10ce6))) (q (q (w 0x279e4f386428207 0x1d740b782151989 0xb5c4f382df11b2 0xea41a08c3d0ed2) (w 0x1db42f08ac50206 0xdc203838f0182 0x1024192880f083e 0xa9c33a49e787d2)) (q (w 0x279c30387110ceb 0x107c3ad875f0d7a 0xfa42038409071e 0x1afc081867693cf) (w 0x19de0a381888207 0x1a9432e89b102d6 0x95c3c5465d8d7a 0x40c1d48c3d05be)))))) (q (q (q (q (q (w 0xdc1c780630f1a 0xc9440783e9083e 0x22c4e683468207 0xdf437a866b0dd6) (w 0xdc55c86070752 0x27340818788939b 0xe3c0318a4f13ce 0xc94407841f080e)) (q (w 0x1db2081c3e90812 0x1d6c3b78757111a 0x19ac1f98ce2911b 0x13ac2d9808b0cce) (w 0xade15b830e87e7 0x5ac0ca81910392 0x296c02a81f30312 0x1b1c353867309f2))) (q (q (w 0x22c37486ef0b66 0xdc1f98c2d068e 0xada1f9c38f083e 0x8344d88189028e) (w 0x13ac0b185b30476 0x3343338c2d0d9a 0xdc060865507e6 0xade44684f3083e)) (q (w 0x4cc5eb89970709 0xadc3d3877308ba 0x11a42428483111a 0x18c1f4837b08ca) (w 0x1d6215bc325101e 0x5ec18643f380c6 0x2f3c4d68bed0226 0xa043c985810ac6)))) (q (q (q (w 0x1c140c98195052a 0x1264275878d0b66 0x1c84395808b068e 0x1b0433586eb0e0e) (w 0xe3c1be86f50d7e 0x10241928037080e 0xf7c1b5430d87d2 0x95c3ba46558a9e)) (q (w 0x1a9e3ce86131102 0xf7c1b5854f0f2d 0xcfc19086bf88ba 0xadc1f9830d0682) (w 0x203c08184070812 0xc363c983e9083e 0x26b2363c54f06d5 0xc3c178815f03a2))) (q (q (w 0x1e3430586251362 0x1b5c335808b0b66 0x13ac1a0837d0de2 0x4cc3c046cd806e) (w 0x1b3422e8bcf0caa 0xcfc1c7832107d2 0xd0435f46cd864a 0x1b34066866b06fa)) (q (w 0xdc19f838f0642 0xc9440783e9083e 0xc344b48793056e 0x1024203810307e6) (w 0x9843c4410387d2 0x40c186c759056f 0x146c2d9410380c6 0xdec2348c29068e))))) (q (q (q (q (w 0x33dc08d805488d3 0x237c24c83411a1e 0x1a6c339870b08d2 0x1b8c36f869d0dce) (w 0xca404586db0dca 0x107c01b838f15da 0x15942aa85a48d9b 0x5c6558c608e0b)) (q (w 0x2ae41d488df002a 0x33436647078906 0x107c01b838f15da 0x1b361f4880f0f1a) (w 0x1f2c2a58a930985 0x95c3d9823f02c6 0x107c19f87a10f92 0x3442385c15b07d2))) (q (q (w 0x1ab4355816b08d2 0x1922234c6a90d3e 0x11a416f8c7b15de 0x1af40f789b10dda) (w 0x63c0c581c30e16 0x1b340018015002e 0xfa420f8037071e 0xdc1c78707101e)) (q (w 0x11a640783e9083e 0x12143ce8a791085 0x17841c7834111be 0x33f40ca89fe8d9b) (w 0x1a9c0f9811b0c22 0x1bec1bd80550b66 0xfa4366834719ee 0x1e6c3c486e30116)))) (q (q (q (w 0x1b4401b8aed019a 0x1a6c36d86e70d3a 0xe3c19486e50ce6 0x95c68246cd8f1a) (w 0x1ec456f87a88dcf 0x121437346ed8f5e 0x1bd434080d08e0f 0x19a633480d08e17)) (q (w 0x1c2c1a08a5b0d4a 0x2e5a383c0370e0e 0x1fd43f7870b8a96 0x58c35fc6bf0fda) (w 0x62c0ad86ed0e0e 0x1b340018015002e 0xcfc1c78321101e 0x1b3623483e9083e))) (q (q (w 0x1e84376c2570f65 0x7240a881888e0f 0x26c418782f10322 0x1a6c2d9860b0c4a) (w 0x1b9437186d109da 0xca41a0808b0db6 0xdc1c788df15da 0x21dc14b8cfa8da3)) (q (w 0x45435447a78906 0x296c34f81158e32 0x70c0f787a70682 0x5400b818f0316) (w 0x1c1c368869f871e 0x1b46241803707d2 0x341c0b188dd15d9 0x62c0ad86be8f4f))))))) (q (q (q (q (q (q (w 0x341c3d38aed002e 0x1b344b486d1019a 0x10241c7832108d2 0x107c01b833f080e) (w 0x40c3ac880f07d2 0x1a6c67b410380c6 0xca436d86e50d3a 0x98412d879e88d3)) (q (w 0x1d6415b81028d3b 0x19ac344410380c6 0x122c44087568d13 0x33b235fc4890eda) (w 0x1bc463089b10a42 0x1afc30286430752 0x1b363af847d0d7a 0xb3c366884d0edd))) (q (q (w 0x18c3ad876d0eae 0x203c1f4841f006e 0x30f2366c48b0912 0xe841d484d90612) (w 0x1b4635e81eb10ee 0x22361a0815f10ed 0xb8446ecb850d59 0x223463083a9187a)) (q (w 0x1af465686d1031a 0x51c0c549ad8dda 0xb94171823f0d62 0x199c5cd83a9187a) (w 0xdc4d680cd0cd6 0x11f440783e9083e 0x1b460f786d0935b 0x19cc63f8b7d00a9)))) (q (q (q (w 0xd046768b9b111a 0x19724e6c47d09d6 0xb8402a86730ce2 0xea426c8c3d024e) (w 0x1b444e68c610742 0x107c01b86ed0d7a 0x26b423e880f07d2 0x8fc33b86ac8cbb)) (q (w 0x30f403b82e505c6 0x2e6c1d083a909b2 0x334337866b125e 0x107c01b89ad0cba) (w 0x94a32ec80f07d2 0x30f429b82d70b9e 0x1e7c1d485fb0a9e 0x22340668c610f56))) (q (q (w 0x32b40c6868902b6 0xdc19f838f0182 0x1d0a339c6bd083e 0xe8426c81270dfa) (w 0x1344e68c610f56 0x1e8435e86d10ce6 0xcfc1c783210cba 0x203c1f4841f006e)) (q (w 0x1e6a32ec32508fa 0x235c52946738d4e 0x5ec27f46778f9e 0x83414182410b4e) (w 0xa0e4d883090616 0xc3c353c27b0b65 0x8fc11e84f90d62 0xa0c0c6818f02ba))))) (q (q (q (q (w 0x49c3378cad0ac6 0x1a2c4ed8677054a 0x19ac49786670e52 0xdc1c78673019a) (w 0x11f440783e9083e 0x1974192848b0912 0xe3c03186cd0f12 0x1a1c00180d08507)) (q (w 0xea4152cb9b11be 0x1afc302864310ce 0x1d7c23e8037071e 0x19745b8876e8cbb) (w 0x1d6c3b3876d0eae 0xfa420f848b0912 0x8fc61e465d901e 0x318400b83a90316))) (q (q (w 0x3343d38d0715da 0xe3c1524673806e 0x2eec37242a588fa 0x3372234c32908d2) (w 0x49c2348677802a 0xa9440583a109b2 0x11f433980370da2 0x203c1f4841f071e)) (q (w 0x11f41c786730e0e 0x197440783e9083e 0x1ddc5b887d088d3 0x19ce3d087c90f9e) (w 0x1a2e24584890dcd 0x1741f1854b06dd 0x1afe3fe87551006 0x184c56f88810efd)))) (q (q (q (w 0x1fec38588008d9b 0x7cc0ad86bf0d9a 0x2bb400b818f0316 0x1a2c06687a71a0e) (w 0xdc19f838f0642 0x142a345c48b0912 0x1eac277854b106a 0x1ebc3d485dd1016)) (q (w 0xa9400187a68d7f 0x1a2c35f88df18c2 0xa0c32e84690ce6 0xdc1c7832100c6) (w 0x11f440783e9083e 0x3182141c48b0912 0x213c3b744698752 0xadc32ec75b0eda))) (q (q (w 0x98613087588ce7 0x40c031830d0505 0x40e1f484070812 0x26c2141c1730a6d) (w 0x153c5cb46698cd2 0x1afe09d87408d17 0x107c366c0370cbd 0x1ab2368c80f07d2)) (q (w 0xa7c11546e783da 0xc1411646ed828a 0x5c114822b031e 0x1bb41c78689002a) (w 0x69411546898812 0x18341be46fd828a 0x1c2e43a87c88e0f 0x192430683a91869)))))) (q (q (q (q (q (w 0x1b8c19447438c8e 0x1d0e41987431982 0x52c0a282910e16 0x1b441058229044e) (w 0x10241c78621083e 0x2bb2385c3e9080e 0x33443987a78296 0xe3c407841f006e)) (q (w 0x1ea61f484070812 0xa4443a470b8e16 0xc94344822b0f92 0x102438580030292) (w 0xfa420f8037080e 0x1c2e0318103101e 0x1ea643981490f51 0x21d43d7c25b0f75))) (q (q (w 0x89c0a588358522 0x219e368820b0452 0x52419288350455 0x1ea41f4840910ce) (w 0x219e03d866e906b 0x6940d689ad831e 0x81c0a28514835b 0x18c41a83f2939b)) (q (w 0x1b421f9c1030e16 0x52c19282290416 0x1f3a385c3e90812 0x10241c7841f0e86) (w 0x1c423a1c3e9080e 0x1d0c41ac4830536 0x514368820b044e 0xe3c20f81490296)))) (q (q (q (w 0x1d0e1f484070812 0x1f3c24182ad0e21 0x8ac10582090d12 0x107c01b87430452) (w 0x101c204838f101e 0x20d43cd471187d2 0xe3c20f820b044e 0x1d0e1f484070812)) (q (w 0x223455c84850569 0x1a843628a5b0a42 0x70c37e86ad0cca 0x8ac0c5818f0412) (w 0xdc0a480150452 0x10241c7880f083e 0x1d0a41ac3e9080e 0x1b441058229028a))) (q (q (w 0x1ea43888303106a 0xfce03183f30206 0x2234350c6a114b5 0x237a388c18b0d5a) (w 0x9dc32347439016 0x11f463049db8c1e 0x338436549e7890e 0x1d0c4ed89e70752)) (q (w 0x514368820b044e 0x203c20f80370292 0x121c23e840911ee 0xfa420384890e16) (w 0x1a2441a86d08d97 0x101c36582290416 0x203c1f4841f006e 0xfcc03181030f52))))) (q (q (q (w 0x160c2778b9287e7 0x52432f46898a8e 0x19a40c746cb806e 0x8a410486cd002a) (w 0x1e9a334c0370d96 0x158a365c38f0292 0x2bb436c8c7f0c4e 0x10241c7866b0e52)) (q (w 0xfa420f8037080e 0x8a42d7822b101e 0x121424182b48d9b 0x70c33287110d8a) (w 0x540c5818f0dfa 0x8a411582090d9a 0x10241c786690d96 0xfa420f8037080e))) (q (w 0x1b8419446c5901e 0x1b2e1c784990e1a 0x237c36d834109d9 0x1b2c31285b30652) (w 0x6cd871e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1026920227353051161),(12,69826370846779),(16,1044953874766020741),(28,468413396325302279),(35,9076770979996205637767),(49,544992735355641881),(50,563007134804353069),(73,108312298430598),(78,1121523314164293729),(95,35893456234921920675547322936431018116),(107,127008022667411),(115,67133437463520789185177407016944410668),(123,1022374296796299300),(124,1126021967331434643),(129,4464580491881843695668),(130,1148557009711169761),(132,468430992672219143),(138,118781573913557492344143916),(154,7121298999746992775313),(172,1139536064345972893),(178,544992186539368455),(180,463901001544548359),(203,220455974060076),(205,864796144030826669),(214,141570758156406661267293531096409213812740),(218,1139544858761240750),(221,1071984268623061157),(229,30239925592079),(231,118761551667348),(238,140203236507863),(241,140204712566957),(265,17531416866987303042596868),(271,218254735982601),(278,69825297104947),(292,68725651497020),(296,139105000005820),(304,12953493528),(318,14905252968024146075666),(319,68725584339004),(321,74357498236005667501957255),(325,9076897086833086128283),(326,192970331111500),(338,16617317571325542482079106699482030086),(347,12953264180),(348,102266461061265),(350,103915996954781),(352,139100905914525),(353,68725181653069),(362,1135011022027219100),(373,1432213955031851062),(374,4648867771589467684908),(375,106115690905654),(378,140200686117036),(381,69825297276990),(384,77078356160941473930887350),(390,12952436760),(427,8191327264457945718919),(432,9002970490152968167558),(434,30240126844950),(444,3726679202636423757849),(446,224306412503116),(449,139653010940118),(453,53332622811168),(458,8781713156154913759408),(459,140203236368560),(469,38387453479846891496267846),(472,118210855846020),(473,15369691349),(474,436900846605959197),(483,563003284902903825),(505,4686017987458051530837),(520,118761551593620),(522,1031443076219551892),(524,9408979012007151444116),(531,864776896871931929),(532,391858252256043033),(536,999917878962077846),(539,123709488226454),(564,4095636601008636354566),(566,486445941273698340),(576,105559626096665),(583,4021840617514677665836),(589,105181121517887267174752284),(600,247725469779279881),(609,1071984270166769830),(611,60480052568119),(616,3726656680789526233092),(630,213861857525859),(635,247725470584791078),(638,3837377684775725842509),(641,572024229395554336),(644,76473561133174690835505300),(647,1062977070777794724),(649,1139540463466348708),(650,314454301432238054227293814788),(661,140204444541154),(662,75318694191126),(663,16040648871),(666,118761551470739),(668,563007134804648013),(698,1148552611127369911),(776,14352134411077055889466),(795,16980476092),(797,4026982453),(809,140203706269886),(810,1040455223477846212),(811,77078245480485829779841196),(812,68725987008597),(813,609126650398519927660924878935),(814,7121127828872801714200),(815,1992356458997280194564),(816,9335097462319832539309),(817,391859901523484697),(818,213858904293420),(819,222652312633348),(820,2109546407121720956395003861721106),(821,224851335888900),(822,7748447747163028619411),(823,885524789128048197636),(824,3318025),(825,869264005636980760),(826,563017030409134125),(827,57179235549189),(829,3318029),(830,3186967),(832,3252503),(833,3173083187703512612868),(834,139104663568468),(835,3350807),(836,140203236565190),(837,140203236311206),(841,3318049),(842,14315123789751604518916),(843,3252517),(845,3350821),(846,106113140178996),(847,93545605664988381443473181798442994169172044317507589),(848,119989724978916128398049286),(849,3285287),(851,441397847553171506),(852,216057927548972),(853,14646976032994075500562),(854,217707194990636),(855,14757656497436332810258),(856,222105241501740),(857,224854020571180),(858,3837386691975785865248),(859,8191327264458147291268),(861,572025876515348512),(862,69825297129531),(863,123705863905296),(864,216060075294796),(865,220458121805900),(866,257519941138236345448782823442),(867,1040450275138650308),(869,307039356430458420304583819268),(870,1115167943809529880737083957033292312701272068),(871,3350845),(875,3350847),(876,59380608049205),(878,3219781),(879,3252549),(880,3285317),(881,3318085),(883,1783457341564616721),(885,3252551),(886,4362510381),(888,222657145061452),(889,27204004159657834113449988),(890,217709342736460),(891,218259904036963),(892,224307217989731),(893,222108194734179),(894,3557171245),(895,127008023158934),(896,3318097),(897,544472392338743929706584993514618278592562),(898,139103590547632),(899,1837538475210555468),(900,106113677893728),(903,3318109),(904,1159761266432580034302558805181472900384882694),(905,869294795519344656),(907,127008693756039),(908,3219821),(909,1148541615004664012),(910,117111210000518),(911,1139534415078260870),(913,1134992872366907445),(918,2213848004917117108228),(921,270245117787734022),(922,1031448024222597253),(923,8560329705973257527462),(924,140202833862860),(925,1139548161054711981),(926,292763114984939537),(929,2089335806503751061167824572030980),(983,1026926828181028918),(1029,463924093772251215),(1030,69827377741886),(1031,51682885672982),(1032,68726255427661),(1033,10268852361),(1034,1148536666665402575),(1035,30238717452295),(1036,1071984270166614182),(1037,47832447057945),(1038,140203706269907),(1039,8043501078399339872396),(1040,67624126308374),(1041,51682885394454),(1042,959353042293014660),(1043,34088551882774),(1044,140204713124076),(1045,140204713017557),(1046,6174728277),(1047,9408852906269715611798),(1048,972894631594729605),(1049,35737685082141),(1051,1139548157295493204),(1052,139104798802156),(1053,495453140528439366),(1054,977380083239649332),(1055,977386680309416000),(1056,119305065365528),(1057,140204713083068),(1058,1013427028241064089),(1059,4649007398023202455628),(1060,106113677860960),(1061,15101313240),(1062,140204712624309),(1063,140204712665269),(1064,119307280056404),(1065,123705863905344),(1066,869264005637390390),(1067,1040450275608510614),(1068,572017632124526614),(1069,139104999710901),(1070,1098997070630109389),(1071,4095636594411230838790),(1072,1148557009576886460),(1073,572024229395554366),(1074,977381184965869622),(1075,13293253592745550742546289085458202628),(1076,1148541614467235975),(1077,32989040255012),(1078,86321931657268),(1079,3172948079714691497988),(1080,15101264032),(1081,3691421732),(1082,16980418748),(1083,3320765255823988736044),(1084,12953534641),(1085,76471494859125663271723153),(1086,9076901584935490994326),(1087,1099002018566676628),(1088,139104999612573),(1089,139105066664108),(1090,1139529467276443796),(1091,8560262145932002394247),(1092,16980222140),(1093,972894631258988691),(1094,255042852133805447219348078631),(1095,140200551833772),(1096,6641553030194527731764),(1097,88521223381088),(1098,16980082797),(1099,5839167556),(1100,1031448024155627655),(1101,69825498669118),(1102,1139541563179573456),(1103,1139541563179573424),(1104,5704810547),(1105,1144045712428294318),(1106,1071984268623323333),(1107,139104798802108),(1108,4685909891719199383574),(1109,572025878662783005),(1110,117110136283270),(1111,6778486837),(1112,981903480318443668),(1113,959350843269759108),(1114,117108257235078),(1115,7969714099905612644497),(1116,9664208945),(1117,69827377725500),(1118,1121512861085368344),(1119,571992890495336480),(1120,571992890495352870),(1121,1044961022799683748),(1122,74357940935341590908985522),(1123,1044953874564677768),(1124,83023128215684),(1125,201766424133708),(1126,4095636601008770613294),(1127,4685909891719199383577),(1128,4685936918815998222391),(1129,1148557009711120606),(1130,8560320698775009263749),(1131,1139514621720789020),(1132,139100905971886),(1133,468429890140897318),(1134,30829748465705265861550086),(1135,3689754181594427990020),(1136,1823975442948964358),(1137,572010484829143110),(1138,9335097462319832735908),(1139,34088551882790),(1140,62871706505693199774892168),(1141,468430992873914421),(1142,139104932896948),(1143,75566866777478066511241399),(1144,15301812329),(1145,138001528119390),(1146,76473634987712128990462130),(1147,53332018872349),(1148,139104127500494),(1149,53332153114653),(1150,436900847075991577),(1151,16712114228),(1152,32946549363266367393218604),(1153,73753182904656193364852908),(1154,869299193499615293),(1155,105015575634054),(1156,562985690770677785),(1157,130857454665901),(1158,4685909891719534927897),(1159,136904768676053),(1160,69827377856604),(1161,9298230997419579539660),(1162,486445941139071012),(1163,71939646538214769784389806),(1164,100067437764742),(1165,201764276387884),(1166,604184865318429912086009036892),(1167,140204578291884),(1168,68725651243059),(1169,38387896237737305700835372),(1170,130857454665777),(1171,8255144021),(1172,68723839262773),(1173,68725651284021),(1174,2140029502323630850052),(1175,218254266122244),(1176,490947890895298597),(1177,50583239565348),(1178,53330676228104),(1179,9187541525778134745284),(1180,32946549349750620708782124),(1181,16711606324),(1182,68725651243061),(1183,563017029805252677),(1184,138001393885276),(1185,17593863946257),(1186,97311141642272),(1187,137997098778716),(1188,8254881845),(1189,4058752127206357917734),(1190,68726725247061),(1191,105007051849766),(1192,68725651431484),(1193,563003285440069692),(1194,1031443076219117701),(1195,53332018757661),(1196,9335151507164830122148),(1197,46733808017444),(1198,9224227824150620070042),(1199,1148557009711120574),(1200,1026906480974405660),(1201,4575283472122610548780),(1202,1121513960731312182),(1203,16711688246),(1204,68725315903517),(1205,4058752127208035762198),(1206,68723033915421),(1207,1143983031003390005),(1208,136903761535062),(1209,4095636594410358423596),(1210,4095636596059961507884),(1211,8191327264458348617881),(1212,35738154696721),(1213,109413622202535),(1214,68725181661213),(1215,8302007719553615929480),(1216,1013428126947508360),(1217,9187519006128649724039),(1218,106115691372716),(1219,117657945956485),(1220,1040455223679320279),(1221,9076770979995400183955),(1222,972895730301067411),(1223,118209782145156),(1224,38387490413869084560539692),(1225,1044958823105200264),(1226,8781695141208258961583),(1227,123709555318944),(1228,1139548161053663293),(1229,1013428677844263072),(1230,1013430327178879136),(1231,9076843046387409870919),(1232,7969952822025031950489),(1233,1148553160883462334),(1234,140204511650014),(1235,8302021240249378193558),(1236,1148553160413692070),(1237,127008962699430),(1238,141570757892713052289893684196541313630212),(1239,544992186539229222),(1240,222105711362097),(1241,1148553160883183793),(1242,1013427025690796180),(1243,1040455223477846152),(1244,1099005867797004493),(1245,139101174472878),(1246,9076870068535266418886),(1247,69827377872958),(1248,1040455223477338247),(1249,1148553159809417388),(1250,2109620692289712716710386317246500),(1251,123709958062287),(1252,140202833805519),(1253,131400163344446),(1254,314454301432251561177885229060),(1255,3136320334185749331972),(1256,9076766467046702309459),(1257,1148557009710989502),(1258,1787959290313760772),(1259,9076843046387410460847),(1260,787367948547166693104191651872),(1261,69825297096763),(1262,9261373529272213880982),(1263,1148545463832150192),(1264,126459139006569),(1265,4648863265240792809516),(1266,1139514071965794452),(1267,30831187487404843432730630),(1268,1148544913472413846),(1269,59929558425677),(1270,405368501919383568),(1271,34088551628819),(1272,34088551653395),(1273,1783457341967269927),(1274,10805764121),(1275,53332421550148),(1276,12953493558),(1277,572010485097168925),(1278,572010485097603104),(1280,1148557008100319422),(1281,1148540514956067020),(1282,391851654649405465),(1283,4501496501875354673202),(1284,139104597016763),(1285,37479061866046405432672284),(1286,9408947493957323702462),(1287,3173191300482848571396),(1288,972895731106373767),(1289,139102651064468),(1290,108312969494662),(1291,140202162692231),(1292,1148557008100057269),(1293,14905261979072094126109),(1294,468430992672604215),(1295,9002984002601855918237),(1296,69822679752751),(1297,68725651152941),(1298,85768416796697),(1299,12147228726),(1300,14646962519995230396420),(1301,14905541204448014237725),(1302,968383331761438748),(1303,19042574141505591390339090),(1304,19345063877848428137775132),(1305,314465183056012789434441646124),(1306,175375997321260),(1307,4648867771589669011500),(1308,52232909922372),(1309,486445941273698372),(1310,9335151509360161947805),(1311,68725651243067),(1312,68725651234845),(1313,9408965508355497582782),(1314,69827176046639),(1315,140203236507838),(1316,2147688465),(1317,468430992873914404),(1318,614092011044941609280845578388),(1320,119861197504711),(1322,56631627472951),(1323,2361444477154332344336),(1324,127008492937429),(1325,88859885123839427149365254),(1326,139104597016702),(1327,1148555359436914878),(1328,1108007568553975958),(1329,468430990793490487),(1330,468429889805164549),(1331,6715430063640385421366),(1332,2147688453),(1333,468429892825489444),(1334,140203236368577),(1335,68725651284027),(1336,12282404928),(1337,1108016365720871127),(1338,140203236540631),(1339,544992186538844167),(1341,999917878961037335),(1342,131407143452876),(1343,1040450275608494216),(1344,14631444686),(1345,1786065),(1346,6778445877),(1347,572025878461554743),(1348,127557308375089),(1349,1148554809681100897),(1350,1824027674583752780),(1351,1783495277937418316),(1352,27203708975711765798461486),(1354,34088820334630),(1355,572024777003687974),(1356,136903627808916),(1357,139101979713693),(1358,563003286044024861),(1359,9076798001593969074199),(1360,9297978721614351212598),(1361,118211795656837),(1362,1040453574210543766),(1363,70126110225840184721735812),(1364,74357498236005667501949062),(1365,1044953874094497927),(1366,70126110225840185393381574),(1367,73752444949314404689027219),(1368,7969930297429825085575),(1369,136905708437720),(1370,999917878961954951),(1371,8523395679932774531204),(1372,69827377872990),(1373,9408974512256620175567),(1374,1148555360443285679),(1375,140204712829133),(1376,14631403599),(1377,1148554810553598168),(1379,31435871794158843363450912),(1380,1468220762757849127),(1381,4021840609817492029444),(1382,2089231806845254059076751080964100),(1383,1148538315999994054),(1384,55531511914501),(1385,563017030878896181),(1386,4021840609816753848364),(1387,436900846606229533),(1388,571992890830938144),(1389,1035950524204638342),(1390,1148557009173799084),(1391,17114833125),(1392,16980590821),(1393,140203236270257),(1394,123709689569486),(1395,1044961021591658672),(1396,74357129233564152391721113),(1397,16980082861),(1398,3689691126247949647876),(1400,9003056068993060610221),(1401,9187550532977523703905),(1402,9003074085041173471396),(1403,1121526065091354820),(1404,9076770979996407218326),(1405,1121527164602982497),(1406,1842020078028251140),(1407,125909182619858),(1408,126455716831366),(1409,129757943177392),(1410,563000535318634528),(1411,123709555400911),(1412,123709958062240),(1413,6376087637),(1414,1098997070630109317),(1415,1121515068766961797),(1416,53328260309014),(1417,53330676228118),(1418,4685909891720541642781),(1419,15101313239),(1420,118761551274117),(1421,123709957603473),(1422,125909182128261),(1423,9076870068535266394319),(1424,1148545463832297679),(1425,140202833731774),(1426,130304208838788),(1427,139104060186781),(1428,8560329705424709935237),(1429,626467785988668793330532401328),(1430,70125593703468927250366550),(1432,8302034751047723122833),(1433,9076770979996205965462),(1434,1121518367436087446),(1435,140204444647640),(1436,1121530463137865944),(1437,9335174021313602404500),(1438,53330676531217),(1439,136905574113496),(1440,1121531563521908952),(1441,9076798002144061571207),(1442,1121518367436087431),(1443,1139547610493419735),(1444,1121523315976626358),(1445,1121530463204942039),(1446,73753182904656193364926645),(1447,626473226745202418463415222453),(1448,4686035998007800373303),(1449,139102651064525),(1450,9335025395928627650713),(1451,9335065928323797557396),(1452,68723168157725),(1453,7969714099905612644361),(1454,125908377051289),(1455,1148541614534877392),(1456,139103590383803),(1457,571992890830938160),(1458,1148541614736162970),(1459,140201759989950),(1460,139104597410003),(1461,1071984270166909094),(1462,1148557008704037036),(1463,139103590326429),(1464,1148557008569802909),(1465,8560329700476370673800),(1466,436884902144081949),(1467,65289927291495658212761735),(1468,9076798003793396162710),(1469,8560320690527531335812),(1471,7932955736241568268438),(1472,1139529467276443844),(1473,1144037465621381325),(1475,98967120617604),(1476,9003056068993060544676),(1477,423386197419933718),(1478,8301958157414907936913),(1479,47834460635158),(1480,72241878047170970334658756),(1481,9408911461862038323398),(1482,1837528577726980174),(1483,1148545463832068262),(1484,38386715538020300621275180),(1485,1837521980522930254),(1486,572024230267854903),(1488,79171347292193),(1489,83569393803297),(1490,423386197889835033),(1491,1139548161054335150),(1492,563000534983090213),(1493,563000534513369133),(1494,391858251249369095),(1495,240188478356786131135161884676),(1497,140203236565207),(1498,468395254383583249),(1499,1148557009174192318),(1500,140204712976574),(1502,631423777755100336306609701014),(1503,572025879535558743),(1504,110016861820443817507520556),(1505,15944596463624),(1506,125908377288852),(1507,1013428677374386333),(1508,123709353894045),(1509,140204444549333),(1510,1121531563521933537),(1511,15100805273),(1512,16979435581),(1513,896286151345365074),(1514,9408979023550479843517),(1515,123709555335328),(1516,123709354016928),(1517,15101239456),(1518,4685909891720273322016),(1519,114905475432480),(1520,563003285440004149),(1521,1139538264174731440),(1522,1040449725516685462),(1523,1013431976445870225),(1524,1013431976445812881),(1525,544996034964398118),(1526,544994935452770340),(1527,15101255887),(1528,9335151505514488570013),(1529,3837386693621697527844),(1530,55528894382085),(1531,468430988511485959),(1532,1139538263033618577),(1533,56628540227606),(1534,423386199433338905),(1535,139102919237789),(1536,139101979844796),(1537,123709554950289),(1538,47833453633555),(1539,15101313184),(1540,33539064520742),(1541,3837386668333064380454),(1542,47832447000584),(1543,16980025517),(1544,15101313237),(1545,423386199231766547),(1546,255042852133805447216663412740),(1548,4649011904371877331020),(1549,9408839397120100843670),(1550,47832447107091),(1551,563017029335531597),(1552,88255422205023813929861124),(1553,423386197419933721),(1554,9371909829592087273534),(1555,85771571437601),(1556,69826371084375),(1557,572017629976780822),(1558,3763487110841554223108),(1559,38386900045993434027507756),(1560,8389091381),(1561,124808865546388),(1563,307037240588872628475169177628),(1564,1026938368556441637),(1565,15053115190025522962517),(1567,4058752127205888016406),(1568,572013781216305199),(1569,999917878961954963),(1570,1139538264443191472),(1571,6778429490),(1572,1013428127618572441),(1573,29017651170518961356374044),(1574,864795044384989340),(1575,7932820611758193541265),(1576,1677901831),(1577,1648378493358686257),(1578,562996686692458525),(1579,14295441541),(1580,972894631460651141),(1581,391847256133115929),(1582,55531511914549),(1583,9076870067985376362662),(1584,3763541157889266212870),(1585,56629010030645),(1586,222855504085979446974875844612),(1587,468430989786742792),(1588,4685972946511357853718),(1589,1148555359906750654),(1590,1071984270166507591),(1591,3210048751038498021398),(1592,14647264289761727758386),(1593,215426352397745645625091866628),(1594,28715308994614063085436932),(1595,572008833883758630),(1596,1139529467410686085),(1597,4685941425714160476215),(1598,299612623073587295913683378214),(1599,468429893160902701),(1600,1842007985816510510),(1601,463926290647785520),(1602,8560257638483614703761),(1603,563003285440045109),(1604,436884902143983641),(1605,4685941425713019625527),(1606,37782252628212986168188974),(1607,25993934493259411985842180),(1608,468403501525958661),(1609,9076653868811560468503),(1610,68726725238869),(1611,1004372540053184550),(1612,56629010030614),(1613,69827377856572),(1614,2576175538225075449395465706487852),(1615,11073454133),(1616,50583374045252),(1617,55529364168754),(1618,17531453733450004876681220),(1619,32989308690468),(1620,572024229798355023),(1622,468429890946179080),(1624,468429893161099269),(1625,982961267046021349965711179794),(1626,17531453733450005816164356),(1627,68726724976693),(1628,140203706269759),(1629,13221158997),(1630,1159772156797833466235783947381281061976735750),(1631,105007723020320),(1632,1819524072808636460),(1633,563017029469773901),(1636,91813382119446),(1637,554003234286264358),(1638,14647106637931078631428),(1639,2398355985748178935845),(1640,468430992672546863),(1641,972886384317628497),(1642,436895897461628957),(1643,5838675975),(1645,252566972055261712116812529670),(1651,906210194384828244073138995238),(1652,572025878461669447),(1653,572025877991931983),(1655,140204712976606),(1656,105181121531399714988720156),(1657,1139510219983585308),(1658,76471273520688934074892316),(1660,1139536611953852444),(1663,68726724984891),(1664,21103604038919223993110154755916840964),(1665,15053115173532311601228),(1667,3689691126247949672454),(1668,13429788189195730780213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755667,get4 s2755667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6c3ca85dd14b9 0xa441f486cd0906 0x184437d85b28da3 0x237c36d86e30682) (w 0x25f424282990652 0x8a4113814b0da2 0xe3c36280030416 0xfa420f84070812)) (q (w 0xfce1f980630206 0x94a242c133179d 0x120c37a46118bee 0x7c437346c58926) (w 0x15942aa850e83e3 0x70c337818a8da3 0x7c649786ad03e2 0x33c2337c29b194d))) (q (q (w 0x1e40fa437786ee 0x7d6433818c80f3 0x1a763c6869d0eb1 0x2bb2373c9f30311) (w 0x1c2e2038409071e 0x1c2a3d3c14910e5 0x1ea63d383e9150a 0x30244d6818100f1)) (q (w 0x3343d44079832a 0x74c3564195819e 0x1ea6106823b047a 0xa0612082810b65) (w 0x1e3241ac5ab0c51 0xc343c64867856e 0x203c0ca8102935b 0x13b438143f387e6)))) (q (q (q (w 0x1b6c3708293060e 0xea4194822709b2 0xc105880b0742 0x107c01b8669054a) (w 0x121c23e880f07d2 0x32420cac80f032a 0x1bea152caed1a0e 0xad413d85b30e86)) (q (w 0x1b9437181450d9e 0x82c19482270452 0x70c38842b58006 0x1bf4114818b0412) (w 0x341c15281490f4e 0x23dc0ca82b515da 0x203c1f4841f006e 0xfa4204848708fa))) (q (q (w 0x1f243d78766832b 0xfa40ca8406854b 0x101a0cac06307e6 0xfa40ca82b58912) (w 0x34220cac10307e6 0xc94105866b0e52 0x8a4243848908fb 0xdc0a584070812)) (q (w 0xfcc1f4880f083e 0x1e52081c103032a 0x8244d8419595be 0x19a60ca879a87e7) (w 0x21d41488c9f0a25 0x20243fe86cf8aca 0xfa420483210cd2 0x1bf622e8b088dc3))))) (q (q (q (q (w 0x1c9c251870f06ed 0x29ac2b189630542 0x1b6458586ed0456 0xdde0a583e9080e) (w 0x62a01cc0330071 0xe42118035005e 0x40c1bb86e08073 0x20cc1f9830e86ef)) (q (w 0x330438684990542 0x1bb41c786f10d86 0x12a425584070812 0xfa41bb8103094a) (w 0x1e6c36782a486ef 0xa961f484090642 0x10241148a6b08f9 0x52c01c814b080e))) (q (q (w 0x18c1f48377054a 0x960128b86854b 0xaae0a282ab0455 0xc945ca820b0cd5) (w 0x101c20486d90452 0xe9c63943778296 0x8a41bb83250416 0xdde0a583e90812)) (q (w 0x40438580cd011d 0x81c1138bad0f4e 0x237a047c3e9080e 0xe3c04786cb0946) (w 0x1e9c20384091616 0x160c635408f87d2 0xa9404781028203 0x2bb2047c2a5150a)))) (q (q (q (w 0x264429442a58416 0x1bdc38a815f095e 0xfce37a86c110ee 0x14a223ec6e50651) (w 0x1b6c276849982be 0xeb423e86b30652 0x189436685b307e6 0x8a411381450536)) (q (w 0x124c244897d054a 0xfa42048b0b080e 0x1b8c3938bc0854b 0x16ac11183f38652) (w 0x1bea111c039028a 0x14a4257c3290dc6 0x16cc21183ad006a 0x89c31286cd11be))) (q (q (w 0x12244be82a50446 0x102458584070926 0x1c4465e422387d2 0x16bc10482ad0386) (w 0x8a4115818b031e 0x88c0008149002a 0x101c2048b0b0926 0xe442b0422387d2)) (q (w 0x317a276c62f054b 0x1b2e2f984ef0b06 0x1b862fb82f90ca1 0x1a4c36a812b13b1) (w 0x1c92381c6b1032e 0x16cc31585610dee 0x23c11181028e1b 0x52c01c83768447)))))) (q (q (q (q (q (w 0x40c03183e90446 0x108c0668aec8447 0x89c24484930d9a 0x25f420384091616) (w 0xfa41038bad0f4e 0x1b360b1852886ef 0x88c04783770205 0x1d92047c223150a)) (q (w 0x1b8c34c4223980e 0xd461083778652 0x41d38423005e 0x142a34cc00111be) (w 0x95c3ac47118b8e 0x23c03187890f16 0x1c9631f85b28e2b 0x15943a1c5470a15))) (q (q (w 0x6543fe880309de 0xe9c1d686cd0bc2 0x3344f741959832 0x7bc07389b08f5f) (w 0x19ac00b8015031e 0x1a64378837d0e5e 0xb7c63d87af0956 0x1eba073c321032a)) (q (w 0x1f22392c20f0e4a 0x178442d86310aca 0xd1c11e84229067 0x19ac00b80150316) (w 0xfa437d87250b66 0x540c546fb8956 0x19ae60e866b002e 0x58c37d86051065)))) (q (q (q (w 0x1b041be86e90cd6 0x12ac1f486990de2 0x2c2c3c480e7032a 0x101c204838f0642) (w 0x2002073c79b07d2 0x6560ad81630d96 0x1c52392c57302ad 0x39e081808f01ce)) (q (w 0x20ce16f87af1a01 0x16ca3a1c4ef0e85 0x18840734963841a 0xa06106828093b3) (w 0x101c2458cf30f11 0x2764252808f07d2 0x83435349d98206 0x18c04789ac8d4f))) (q (q (w 0x258e3058962935b 0x1e22424c8490eb1 0x27ce04789ef944e 0x19ac37581630df5) (w 0x27e64fc87888df7 0x1b1437886990df5 0x12a404783e91876 0x124c30381030956)) (q (w 0x108c1d38c188df7 0x34408a867e93ff 0x189463886ac81a3 0x1a4c4d84115852e) (w 0x1c34188860b0256 0x45611e823f022a 0x4ae31284af0b65 0x14a40af86b308f9))))) (q (q (q (q (w 0x108c32f808b0256 0x1a6460c83a7075a 0x1c0a095c2a7052e 0x54211ec1eb03e6) (w 0x23721bbc18906ee 0x8f418783770392 0xfca1bbc70d0c16 0xdde1bb85230b4e)) (q (w 0xbc436986dd0651 0x64c0c881ef061e 0x108c32f808b06ee 0x1a6460c83a7075a) (w 0x1024031808f0256 0x25a432c81031616 0x26b41f484070926 0x7ac0f780d08257))) (q (q (w 0x5434f818f0846 0x25a432c8003002e 0x101c24984090d32 0x40c04789ad1616) (w 0x237a068c3e900c6 0x1024068812b0956 0x101c24981031616 0xb7435840d187d2)) (q (w 0x23c34c870a8257 0x30641d38423019a 0x196458584090df6 0xfa408184070926) (w 0x7cc08a419181a2 0x63c0c581eb03de 0x1b340c88017002a 0x30641d383ad0846)))) (q (q (q (w 0x196458584090df6 0xfa4203849312d2 0x18c08189ad01a2 0x20240ca87fa81a3) (w 0x102434c866a822b 0x20b42438b9b022a 0x39c25184a5093e 0xfa44ec80d10e2a)) (q (w 0xaca068c08f0206 0x22345f940e798fe 0x6462338c18822b 0x64e0e681c9137d) (w 0x6563038a450312 0x16cc10881150d61 0x13ac27f86230abe 0xbc63118a06822b))) (q (q (w 0x1dc4057845d01e5 0x2be08987890eb2 0x62402681c90626 0x1a944d886b114b6) (w 0x154057807a86ef 0x1a8203dc18f009a 0x7ac0f986ad00aa 0x19c433d806700f6)) (q (w 0x18ac14b82a706ee 0x15619284ff0b4e 0x1e2203dc6fd0eb9 0x1ec11180af84ae) (w 0x189411e83150226 0x51c27c85b30c16 0x22c178883b00aa 0xeb421187930182))))))) (q (q (q (q (q (q (w 0x6441d383a3075e 0x23c03183e9000a 0x196429c8103093a 0x15606889f3105a) (w 0x1ab203dccff0479 0x1ec14b86251966 0x63427c84fb03d6 0xd40178039195a)) (q (w 0x30641d384230cbe 0x23c1f4832500aa 0x1964068853900c6 0x40c4f9882d08ce) (w 0x318202ac3e90812 0x1ee00286f1022a 0x22c1788c8d0c55 0x181c0ca807b0846))) (q (q (w 0x22c4c88cda80f7 0x33042d986450422 0xfa403d814709f2 0x14e425586f10c0e) (w 0x14081846701a2 0x15441683e90812 0xa5c355407b93e6 0x13e427d85b30c56)) (q (w 0x1024192892f0072 0x12ac30386f500f6 0xfa4416846700aa 0x34429c808f0206) (w 0x306202ac96913e6 0xe9c630407b9732 0x30742118163022b 0x14e41f48005019a)))) (q (q (q (w 0x40c23380d100aa 0x258c0f887a88323 0x24bc27a855f05e2 0xacc0338078832b) (w 0x1ae433c862b035a 0x13fc2d3892f0d92 0xeb4211812d032a 0x1b141d383a3075e)) (q (w 0xfa401c892f0d22 0x122402a85390206 0x20b40c88063011e 0x18aa03cc0d1064a) (w 0x7d40e282410b56 0xe8c1d7815d025a 0x1b14356806701ce 0x24bc33c86910d92))) (q (q (w 0x23c24485390206 0xc94416819100c6 0x13e44b184fb028e 0xfa402a80d100f2) (w 0x91c1d3807a80cf 0x19c06781610846 0x14e41f48079028e 0x119c24480d100aa)) (q (w 0xfa42048103105a 0x1e60f886e680cf 0x24bc27a855f12c6 0x1e6497807880f7) (w 0x19e1f4897d00cd 0x1ee27d803900f5 0x18ac14b82a700f1 0xe601c84ff0b4e))))) (q (q (q (q (w 0xeb40ae82dd03a5 0x1b1435689b1075e 0x27fa03cc92f0cce 0x258c03c80cf1066) (w 0x1ec01c814709f2 0x14e403183e9064a 0x122403380d100aa 0x20b40c8810308ce)) (q (w 0xe63cd83e90812 0x58c2bc8cb918f9 0x1e5a02ac49d098e 0x1e7424e805519de) (w 0x34401c87150206 0xc8c63288328073 0x12ac25480d1064a 0xe416f87af0206))) (q (q (w 0xfa42048715135a 0x15638487708073 0x270a031c56905e9 0xc02033c5f7111e) (w 0x18ba03cc5c5042e 0xa8c317407b8abe 0x3462d58224811f 0x39e149829f0d61)) (q (w 0x194a081c0d10c59 0x224c3b8412d8af2 0x1dc409787408323 0x6b609c878c832b) (w 0x334a0f8c65d0ebd 0x7d607784d9009a 0x274c4af83bf0981 0x85e244879a8423)))) (q (q (q (w 0x242c4474223905a 0xa4e304846e847b 0x13f2178c1d10afd 0x314c187430189d6) (w 0x291418743238c8a 0xebe1e6859486ef 0x1e621f9c879063d 0xcbc1b6447d8072)) (q (w 0x6bc51844af87aa 0x129440744f983a2 0x14a62c3853289fb 0x272a2bfc0cb09f9) (w 0x45c40d45c585be 0x1896252880c8c47 0x19763b982c90f41 0x2c6a32fc1cd0c89))) (q (q (w 0xcb4287466b826e 0xb841bb46718ace 0x19e62bc84c286ef 0xf2233dc2df104d) (w 0x120c43b467f824e 0x72451b46918926 0x1a6662d82450d27 0x21c234fc3d70b49)) (q (w 0x116c58446a188b6 0x13419f836e8d4b 0x1b1664387928d73 0x19e236ec3431829) (w 0xc945d74679867e 0x1b9e1f48409080e 0x67a0fac33f03e9 0x1bf631b86fb8ada)))))) (q (q (q (q (q (w 0x67a095c2d90255 0x4c11547038a52 0x1c3616b89048e13 0x9dc38ac1a91415) (w 0x1ebe16086348f53 0x1d62407c1491399 0x164c1c2483384ce 0x20cc3c64871833e)) (q (w 0x1d7c12f87b2911b 0x13ac0a584fe9127 0x250e091894291bb 0x25a6446857f0f15) (w 0x16924d6c1231491 0x9744b449c387c6 0x21cc0be80ea92d3 0x272e0658207048a))) (q (q (w 0x1ee24e6c5511799 0x116c55949d39396 0x8aa4e9c9d30baa 0x9744e949d98522) (w 0x27ce131878893a7 0x25a6446896913a6 0x25a42f889cb0f15 0x1ff24b4c9f3111a)) (q (w 0x51451b49d3950a 0x90c31d887302ba 0x27fe0658207048a 0x1e22155c2ab0e65) (w 0x25a44ff4a07858a 0x259e4f98967111a 0x1e324b4c0cb06c9 0x162c56e496792ce)))) (q (q (q (w 0x289e16082d113ff 0x293e1158bd10db1 0x130a2abc5571799 0xcf41b74a538b0a) (w 0x21ca52dc009007e 0x16142d1417f82fe 0x259e4b3879894bb 0x177428587250a21)) (q (w 0xcd40aa85108e4b 0x167430a8a7c82ab 0xf342d24a6b84a2 0x185443c832d070a) (w 0x161c44f4a798a16 0x14f42a289bb0efe 0x15143f6489f8592 0x16741ef856514fb))) (q (q (w 0x2562549c53d0b46 0x171c53c49598bba 0x15942ee825116c2 0x2c0c47b87ee94f3) (w 0xaec16488790f02 0x14f44f0856514f2 0x2b162c88bb69567 0x1e5256ec5450ecd)) (q (w 0x1b62576c53d14f2 0xd2c2614895912a 0xb1c17a8ac495df 0x58c4b44ac59376) (w 0x29e62aa8a7892d3 0x2bb2382c3df0e09 0x227a576c0390a8a 0xb2415d878110f2))))) (q (q (q (q (w 0x21e42c38a92913f 0x150c47d83e91566 0xaec4dd889f0072 0xaee01c854315da) (w 0x1e5244fcb030f25 0x32c3c548fb94f2 0xaee15d89669527 0x6dc0d88c0114d5)) (q (w 0x13bc28689030a16 0x1f2c2ee89678aca 0x14f42a285430f92 0xaee15d878c94d7) (w 0x2972529c34b14a5 0x161c0cf4a5d879a 0x15b42e3861715e6 0x27343c986370c6a))) (q (q (w 0x1bf2559c7990bda 0x18d42e3861713ae 0x2ace2a78ab295db 0x2c2614888af0f11) (w 0x161c0b78bd30985 0x6cc2ce4b1b8582 0x2c243ca4b2f8ada 0x171c4eb4ab39566)) (q (w 0x28f62fd8639147a 0x1e62584c585163d 0x7542ce4b1f8baa 0x2ace58f8ab296fb) (w 0x237244ac5411129 0x116c3fa48dd8a82 0x225644a8796963f 0x1e52236c54108d9)))) (q (q (q (w 0x318a44acab3112a 0x22543c44ab385be 0x1e540a589d8912b 0x7845be4895912a) (w 0x2e1612f875896fb 0x169244ac8950f11 0x14341b481b18362 0xda62a989371206)) (q (w 0x22563cc88ed1129 0x19e25c3c6150c71 0xb6c4c8467982b6 0x67a5cac6470c86) (w 0x2e662e3861713ae 0x4125cfc19109cd 0x26c2082c5d50bd6 0x2bd213ac19f04ea))) (q (q (w 0x17b44e64af58a8e 0x2ebe1e284d8939b 0x240a5d8c66701cd 0x206a5dbc6310b8e) (w 0x13c0764bbb824a 0x117c09984e69783 0x2f4614282d2979b 0xe722c8c5911329)) (q (w 0x15c419683d900d6 0x2fce0a2822497a7 0x100207dc47501f5 0x23bc147809f08ee) (w 0x110c4c4409f8436 0x100625e8c1a851f 0x25da23bc5f914e5 0x10ec63c49778882)))))))) (q (q (q (q (q (q (q (w 0x19c62aa86709313 0x2ce2529c54f14a5 0x15044754a738bae 0x2ce62f28bf091d7) (w 0x5522abc5d70aad 0x17ec4eb41558bca 0x2c262a78b0893af 0x195a5f8c54318cd)) (q (w 0x179c1b046578bee 0x1e610a807886c3 0x302a595c7051655 0x175c1b44c0782ce) (w 0x56659c815886d3 0x315259cc0331a0d 0x96444a4c0b855e 0x27362ea89cc982b))) (q (q (w 0x1dba52dca5b1231 0x188c3c34c1784ca 0x156430185bf1102 0x2eec58f82bb0baa) (w 0x2c7e3e08c170576 0x1df260bcbbb0575 0x184c15d88810c46 0x116c59b4c17982e)) (q (w 0x1e2c0828c169833 0x225460a8b1f0eb2 0x1d62082c89504ca 0x15945a74b1f84ca) (w 0x294c52d8a5c969f 0x2a6c1c283cd0696 0x188c3be855117fe 0x32c27e89cd0806)))) (q (q (q (w 0xcb41c24a5b8576 0x2c2457b86151537 0x17b42ea8565169e 0x1e2c52d84ef0aa2) (w 0xb7c64c87ee94b7 0x1e0227ec0cb09fa 0x16fc4408c990c46 0xb7c2ea85590c06)) (q (w 0x13f422d80cb0576 0x2c7c3c58a5b0576 0x41644a8105182a 0x18d431b86170df5) (w 0x168a311c2c109fb 0x166a37dc3cd0b1a 0x172c12948959722 0x171c31c45cb8b7e))) (q (q (w 0x416082879894b7 0x1c4619087110c71 0x19825ffc05906e5 0x2d84128819f0b8e) (w 0x30562cd81db11b2 0x1c1260bc1490451 0x14b41b74c15982a 0x14c09080ec8a5b)) (q (w 0x142c19084089837 0x200c3fe856509de 0x14f41f485430a8a 0xc0c13985e10072) (w 0x308608285ff0576 0x41461ac8f10071 0x15940a98a3c9877 0x293401c853d1876))))) (q (q (q (q (w 0x178415d8303059e 0x225a51ec1050bfe 0x41401c853d0e22 0x29362a187ee8e23) (w 0x1c4261ec5430ed1 0x28f44f08c558aca 0x4142f08039059e 0x238c09281f4947b)) (q (w 0x15143bf41f5894a 0x316e01c8a7d162a 0x19841178b990c71 0x17842fd84ef15ea) (w 0x150c3c04c5f8aca 0x316c62f8a4d162a 0x9c4139853d147a 0xe42ff82bb0606))) (q (q (w 0x2b7c4f04a3d820a 0x316e0f1888f1772 0x315453e81f515b9 0x28f411888970642) (w 0xe41f48c5b1842 0xc0c13985e104e2 0x17fc20d84630576 0x2db20fac403020a)) (q (w 0x324c5c7446383c6 0x130c2d1833f03ae 0xe429e816f0b0e 0x2bb446c83df0bf6) (w 0x178429e89e10bf6 0x28f60828039042a 0x305253ec5431005 0x28f42b28add87be)))) (q (q (q (w 0x9c413980390a7a 0x4142ff82bb0606 0xc1c4a441f583ea 0xea426c86430c92) (w 0xfa425288e30742 0xdc4f3882c9293 0x238c4a483e90842 0x19224a4c3e9094a)) (q (w 0x12944718c770cf2 0x240c0db887493cf 0x13bc57a81f504ae 0x14f461d85650bba) (w 0xe120dbc1050072 0xd7c2cf4a3d9612 0x14a429881711232 0x16fc30b819f0b0e))) (q (q (w 0x9ac330822f04a2 0x13bc57a850b036e 0xaec181853d0bfe 0x15942ee81050072) (w 0x2b7c61d41b79876 0x166c65d8b9096db 0x252452683df08ba 0xe429e841b0f56)) (q (w 0x29f42a181050576 0x15940fa825716da 0x41401c81b71876 0x1e04167871083eb) (w 0xaec58a85650bba 0x1c4608280390a86 0x29f43888add1499 0x6dc0fa826b15be)))))) (q (q (q (q (q (w 0x14f42ff8c3b0aca 0x41401c82bb0606 0x6de2df8528820b 0x15e412982d70c91) (w 0x30429b84c30b9e 0x17ec4718421067e 0xe8437341f5894a 0x3bc47184d91672)) (q (w 0x3a426a80c5090e 0x12941f48125112e 0x2364504819e8577 0x16e431a43a18bc2) (w 0x115430145298b8e 0x1c4640387df0dcf 0x1de24a4c5fb15d9 0x1f52504c7830dce))) (q (q (w 0x1fe2526c7f10dce 0x1f5a3d6c7ad188e 0x180c41e8455188e 0x223c597884294fb) (w 0x252256ecbb90b06 0x17ec56e87111636 0x27343cc4711820a 0x22bc3eb4949949a)) (q (w 0x180c41e84550542 0x1a143888a090f32 0x1c46082854f0bf6 0x1c442d88a7d0f59) (w 0x4142a785fb0d0a 0x153c2fd86851292 0x52c5274711820a 0xc0c38882688f5b)))) (q (q (q (w 0x20f610582288e23 0x5aa4a4c0c501d1 0x9c208416b8062 0x230c22787251413) (w 0x1c96277854b0662 0x1a144b3c54712cd 0x1f0a388c711020a 0x41437387b504ba)) (q (w 0x41434285ed0aa2 0x161c2d146858e22 0x282446a47119376 0x1a143cc433b8676) (w 0xc7c0fb81b48d0b 0x2356082878e83ef 0x28262fd854f15d9 0x177c309873b1055))) (q (q (w 0x17fc18182728e77 0x188442a4a4d8d0a 0x1c4457648558a2e 0x1d042a785df0402) (w 0xf0c2fd81050f1e 0x26b442a84a509b2 0x2b142ef88428e23 0x1e3242ac78f0f3a)) (q (w 0x1c463c58a4d0e22 0xb240fb88f30c69 0x1d043b885df094a 0x414240878f10aa) (w 0x1c4408c81230226 0x1206102825283ef 0x1202388c3a91859 0x26ec113898502de))))) (q (q (q (q (w 0x12062fd8291058e 0x9ca0fbc1f70eb1 0x1b6242ac6850bfe 0x113c60148f38a8a) (w 0x108c1d38c2c949b 0x293e2d8820b1046 0x152e277854b1185 0x18d40da816f0b95)) (q (w 0x7dc3c941b5863e 0x6d624081b483ef 0x156c2b988f30f29 0xbcc4dd819f0c6e) (w 0x177c06081b505ee 0x2934392874e836b 0x14452782290296 0x145c0da80eb00a6))) (q (q (w 0x1d020dac78919ae 0x4fc240c0ef00a6 0x7dc0da85cb8226 0x9bc42a868511aa) (w 0x1d9a0dac6850bfe 0x7de115814b12ce 0x4143b085df1411 0x1d842ef81f684df)) (q (w 0x7de0da875b020a 0x1d740fb829104dd 0x75c0cf41b5836a 0x130c40c865a83af) (w 0xbec32182d70af2 0x17ec25281f50b52 0x7de14a8a1a83eb 0x12a41f7860d08dd)))) (q (q (q (w 0xa5600a850084df 0x2812237c21b04a5 0x32c615857918da 0x21622d4c0cb1992) (w 0x24345c5865b8cf2 0x81c25888728cf3 0x6d460687890196 0x8ac0d18314836b)) (q (w 0x32c33c44b1853e 0x15443734679894a 0x6d43ac46858bda 0x129417d89e6836b) (w 0x1ebe2ef87ae8e4b 0xe120d6c1ad0eed 0x5bc3114337866e 0x216402787108c47))) (q (q (w 0x2f02388c0ed084a 0xfbc4f648558192 0x250c21088590752 0x26c24a1c4a5084a) (w 0x279e18a831105b6 0x1302504ca271111 0xb4a260c37f0702 0xfbc21042898512)) (q (w 0xb940ae88e69437 0x29f61508190949f 0x44c53e88b90629 0x22e60da8bcf0276) (w 0x259c3e48a6b0f59 0x6d445c825b0bbe 0x1e741508ad89173 0x22e43c588530ee2))))))) (q (q (q (q (q (q (w 0x6d45e781330226 0x245465148538f32 0x1e2442987929173 0x214c22c8b3e90a7) (w 0x2bd2429c1b50bbe 0x117c59f49158bba 0x81c65149678baa 0x99c13287a094d7)) (q (w 0x2b161038bfa94fb 0x944576ca850f29 0x2bd6309863b0522 0x1e2c2fb8bd51085) (w 0x2c5631e85df05de 0x2c5258dc14b17d9 0x168257ac78d15ea 0x210a58ac75507a6))) (q (q (w 0x2f52597c5df140e 0x174a59cc2c705ea 0x23743ca4b6d87ee 0x2e466318796971f) (w 0x13c416982870ba5 0x8441fb8adf0e76 0xa1e30985df1772 0xb4e2b681b30b41)) (q (w 0x162c31a87af050d 0xa1e30985df12be 0xe120cdc1990335 0x156437347af8ae2) (w 0x257e0e18a568dcf 0x1fba5e0c2910c65 0x2f3a5eac7ed1636 0x15143d64c15827a)))) (q (q (q (w 0x17dc44782869843 0x30ae25a89a4850f 0x32c5ed811301d1 0x98461dc78b185b) (w 0x10643ce426184aa 0x8e413880b508a6 0x27fe4ff83a098ab 0x27fa62dc0e504e1)) (q (w 0x27fe3ce8c5b181e 0xa2227ec9bb09f9 0xfdc5b2884516aa 0xa2622985df1086) (w 0x2d9c40e884517a1 0x2f5c26e81330772 0x14ea099c4bb08a6 0x5c62c9817106b2))) (q (q (w 0x28144b582d70259 0x24405e412d8196 0x113c1ea84dc86b3 0x23b42e38b4c8773) (w 0x154c2b28ae110ea 0x25ae2ca85a08b27 0xcdc3d78b691701 0x127421247af8bbe)) (q (w 0xe8660783a0969b 0x4b60658b4d0259 0x28aa5a6c1eb0625 0x1dc2515c9fb0de2) (w 0x7dc18a4b55823e 0xa442ad88b883ef 0x52c2ef86351056 0x2cbc3d048b98c26))))) (q (q (q (q (w 0x1e325b3cc210f3a 0x2cbe3ce8221165e 0x32c4a14b6796ce 0x12941c584d9061a) (w 0xc340ac8a249287 0x30843c689430f12 0x250c61089f89287 0x1e4c3ca8b670f1a)) (q (w 0x151445c879c9287 0x131c52a85809173 0x1aa43cb8a258e56 0xb5c16c81ef1772) (w 0xa440e08311062a 0x47c3ce884d0742 0x2d9e3c481590ee2 0x8425b4c45717fd))) (q (q (w 0xa1c3cf421196da 0x17dc10a8210850f 0x223c27886130bbe 0x1cec143878b08c6) (w 0x2d9c3ce83030836 0x2faa108c9431172 0xea442f417b82f6 0x9044718521039a)) (q (w 0x33c17d8649045a 0x33e25288a905be 0x7d62a7862303e9 0x84c0a382951959) (w 0x13ac2d9808b145e 0x5643cf81f50f56 0x108417080370ee2 0xfbc306889b11c6)))) (q (q (q (w 0xe2c5ee8a2b186e 0x41431084d909aa 0x151425286bd0bbe 0x1d5a0fac0cf1842) (w 0x84e3b9877504ae 0x47c10981590f11 0x33c61081f5024a 0x1e4c3ca89430422)) (q (w 0x7d64a488e0819f 0x1c420fbc9b103ed 0x1400081650192 0x635e81f703ea) (w 0xb6c320817b1389 0x1627583150622 0x2fb420e817d135d 0x18dc2ad80e901de))) (q (q (w 0x12a425580050522 0x153c52e40018002 0x5ee1708b4c800b 0x2cbc3c48af50f39) (w 0x7de19886ce83eb 0xb141638555176d 0x84643a85650bbe 0x105c2d083d3066d)) (q (w 0x1d7c3a380b503f6 0x166a0fdc427023a 0x7ec26c83c30aaa 0x1e840ac83a111ae) (w 0x190c2bc81f70422 0x21d42e486050c2a 0x12942b285df15c2 0x16820fac0cf03ea)))))) (q (q (q (q (q (w 0x136418a83c303d2 0x144c11a841683f7 0x7cc58a42118bbe 0xcdc2c6831503d2) (w 0xe8467c811f0422 0x172456f85650f62 0x21d41488ae10c2a 0x84e5ef85a08423)) (q (w 0x7ea143c1f70f11 0x1294321857916aa 0x7dc108828702b2 0x2b8443a86050522) (w 0x1e4c06781f50aca 0x7d646b865c819f 0x14220fbc163187d 0x14457e41fb8bbe))) (q (q (w 0x12945ee84d88423 0xa564eb88d8850f 0x3182178c2f10c85 0xbee20f8421006e) (w 0xf4e19f841d0a59 0x333220bc4cb019d 0x28643c440cd819a 0xb5c24e8ba4883b)) (q (w 0x118e1fb8384884f 0x171c2ef89d90c71 0x144e38480ee8a13 0x305444887ad0f91) (w 0x1eb43ad452d979e 0x1e32296c52d0ece 0x9843af458d982a 0x33c296858d0c73)))) (q (q (q (w 0x30ec2964649882e 0x1322296c417019e 0x213c0fc86150df6 0x1eb43ca465d90b6) (w 0x1bee4f086cf8f12 0x1eca2c6c58d019d 0x18e4616826184c2 0x33c4f0852d0b1a)) (q (w 0x17fc56c8c548a5b 0x2d5c148878b0606 0x9c42c6c113016a 0x14b437d830317b6) (w 0xc42296c0cf0bfe 0x172457f46398226 0x14b42b280cf0c62 0x1eb43a7452d8bbe))) (q (q (w 0xcc42aa88948e13 0x29c437d47118aca 0x113c1ef87110a5a 0x1dc237dc41b019e) (w 0x5ec3cb87950002 0x56412b875913fe 0x278437d83030d9e 0xf7c5ed81130e22)) (q (w 0x106c29680cf089e 0x2cc5bd40018bfe 0xdd4020836a8167 0x3241a184248083) (w 0x5661f88c128193 0xe121a1c13717cd 0x177c42181330512 0x4ce41585730ae2))))) (q (q (q (q (w 0x2572144c1e916c5 0xb7c2d4452d85e6 0x192607286488b53 0x1b3c12b858d179d) (w 0x98212bc649019e 0x17fc138426194e2 0x192612b87588b1b 0x9820b8c1710709)) (q (w 0x1b3c12b8759185a 0xa544f24261819e 0x22144da85cd04e2 0xa56607854f089e) (w 0x3bc02689c11159 0x2f6c0898649052a 0x95c36780010bfe 0x98418180cf089e))) (q (q (w 0x986148863884af 0x315c38b88b30e3d 0x406781b50c73 0x130c1a988ac8c93) (w 0x161c14a85a303aa 0x30441ef83a10cba 0x192429e85ff0c72 0x4067841b04ae)) (q (w 0x7ec162878c84af 0x3a0fdc2570c92 0x15c42b9819f02e2 0x18dc2df86170c2a) (w 0x1e3427782c510b6 0x19240fd80ab0176 0x214a055c00104ae 0x420b81b50266)))) (q (q (q (w 0x2df40db40bb84ae 0x13bc57085470aca 0x2ec12b800111b2 0x21d406780ab0606) (w 0x2ae3cc800184ae 0x191a05dca850fed 0x2f92067c60f05c6 0x245c298413381b6)) (q (w 0x171c30c861b13ae 0xbe42c18ae318d6 0x12e4126865082e3 0x111456141b78bfa) (w 0x9365678a8283f7 0x18da12bc4890c59 0x26f214ac56b0636 0x8400742c58b0a))) (q (q (w 0xf5c2ca81ba8743 0x62220bc19906fe 0x57465a45738026 0x18e62ad8ad28c37) (w 0x2ce20880b3081d 0x1926299897b0a61 0x1cf232ec0010f1d 0x14c5e1411b8236)) (q (w 0x1bee09087408d9f 0x2c5a388c04b04a5 0x41432e47178966 0x1c7e38b87908cbb) (w 0x197439dc25d0f31 0x439d471f8e3e 0xd24217473b8f1e 0x1d1e4c6800e8e7b))))))))) (q (q (q (q (q (q (q (q (w 0x26245a98a1114a2 0x1d3e38f83f50876 0x1e943f18c210fcd 0x1f5a3a7c25d0e9e) (w 0x1d3c3d187db1842 0x1d3e39d825504ba 0x262435b84b70f5d 0x1c7c3c883f50876)) (q (w 0x10ee39d874f0f1e 0x1e4235bcccb0c89 0x10ee21d873b820a 0x1cf625b84430e79) (w 0x1ba3a7c8890709 0x1be087810d0046 0x266a086c2550f11 0xa544cb47738886))) (q (q (w 0xe1214ac43b0886 0x110c14a879f960e 0x1f8a14ac71f0876 0x14ea21dc7e70a8a) (w 0x14ee2fc842f0b9a 0x312238fc5f511a5 0x13842598bd715ca 0x2cc2270c447027a)) (q (w 0x269c1c247a1896e 0x1e962da88388f47 0xcf23d5c4b31095 0x1e7a3d7c3730aaa) (w 0x1d623cfc4430f56 0x1384060811301d2 0x27723d8c443132e 0x21f4318482b8b7e)))) (q (q (q (w 0x1ec42b5882b0f4a 0x1e7c007844306a2 0x1dcc4fa84368f3f 0x1ec600480e08ee7) (w 0x10c421a84710989 0x163c1aa8b9288e3 0x7bc15383149073 0xa9c14b8c2e9087)) (q (w 0x213e09f80849097 0x1b2a02ec05d0e81 0x2fca429c6890096 0x6a40c4485b855a) (w 0x21f623f837c90bf 0x3b401880330a4d 0x2e443f403194ee 0x374050487f8bce))) (q (q (w 0x1ed2050c3fd043a 0x1f12448c7b7020a 0x24407148958072 0x22a6090897881c7) (w 0x50c2d586390a1d 0x18e6151822b044e 0x22ce08280010fa9 0xe82112c2a30449)) (q (w 0x17e406b844b008e 0x2c9449b4047869e 0xe862a985d70a22 0x273c37482810d51) (w 0x69c0c44281868a 0x1aa20a3c14708da 0x4243958245041a 0xa0601c82810b02))))) (q (q (q (q (w 0x904019808b141d 0x301c6688bf1048e 0x2452019c28102c6 0xe4c625408b8aca) (w 0xa3614684ac9173 0x21da128c61304a1 0xfb420344ad874e 0x2386171801891af)) (q (w 0x148e2928ac90a45 0x103a090c1211491 0x115420749158bce 0x250e25b8b42922f) (w 0x2b1a4a4c4b31685 0x328a4aec4eb19a2 0x49c4bc497b9242 0x13ac2a086b492f3))) (q (q (w 0x262624488088d6b 0x1b9a4d3c3550589 0x2a0c1ba49b58bb2 0x26f621b838486eb) (w 0xe124e0c5e7155d 0x266e4cd8997133a 0x26760d781a70629 0x27024ecc2af0455)) (q (w 0xe8c1e449c187f2 0x2de21e4c4db09aa 0xd3c32a49dd8966 0x11242ac8b4693cb) (w 0x16ec0db882e93eb 0x136a0dbc1fb0b6e 0x1a7a0fdc4890586 0x2b4079469f8ade)))) (q (q (q (w 0x283e0f2819e93ff 0x273a50cc0090179 0x4dc27349cf890e 0x28be19f883a9457) (w 0x16942d181bd141d 0x7e42ca4a0f850a 0x268c579459b8b36 0x83430d49a38bd6)) (q (w 0x29762248b369493 0x28c2342c5d90d09 0x1692538c2e305ca 0x175c5a0459b8b36) (w 0x14cc025891894ef 0x267c20f49198a62 0xf5c573441f9572 0x17f4179846e933f))) (q (q (w 0x10cc23985d288df 0x269a04ac091012a 0x159c3a144738bf2 0x2abe2fe8ae8934f) (w 0x5a2538c2df14e1 0x20845ce41698212 0x2b1e1bf8b829043 0x1b6197806d0739)) (q (w 0x1c7a564c2010269 0x11ca573c589097e 0xbc432344738a8e 0x2ba6092831485e3) (w 0x9dc31484f91571 0x13e6303880d1176 0x2cd256cc12515b1 0x2862464cb451192)))))) (q (q (q (q (q (w 0x24c23d4a19801a 0x176448b4093881e 0x2e9c0f288d2922f 0x2a6257ac6130ca2) (w 0xfd421f8b0f1192 0x177e2ef8af49193 0x6ce14281b303ad 0x21ca0ebc3670869)) (q (w 0x246a142c0ef0026 0x203417889db03a2 0xd9e30384a91852 0x293248dc015064d) (w 0xd4c14149db826e 0xffc4624a4d8bf6 0x19b6127866c918b 0x5bc4ca81e504a5))) (q (q (w 0x26e41c249958bf6 0x13bc39b89b9877a 0x28f257ec3ff0bca 0x1446288850d0736) (w 0x13bc2fd809f045e 0xff41fc85c90bca 0x2bf4299409f87fe 0x13bc2fd809f0496)) (q (w 0x1cdc4dc8532813f 0x85404f85d30c3a 0x92e2f285fb09de 0x92c33682330a21) (w 0x27c2e9828b0c3a 0x179410a84ef0bf6 0x5bc578819e813f 0x92e04f85e509de)))) (q (q (q (w 0x26540cf82331711 0x27c2f282150122 0x6f411b428b89de 0x1c0c2f281530a1a) (w 0x17ec04f824b0516 0x293204fc21509de 0x55404f800f09de 0x1794578409f89de)) (q (w 0x17ec1ad8282837b 0xa0e1fd88f48497 0x8da04fc547013d 0xa2e2f28153059a) (w 0xb363b081050ec5 0x1f9a1adc7290549 0xe721ffc7db020a 0x120c1494025804a))) (q (q (w 0x714480429387d6 0x29bc18a83110c5e 0x4fc3d04511960a 0xc8c1c988ca8c3b) (w 0x119c30388bb0c56 0x20341d686070c5a 0x12e4335466d937e 0x1cde43f87888e07)) (q (w 0xa9c18781a70c55 0x20340e88ab88f43 0x21fe065824683a3 0x17ec02281df02e9) (w 0x232e29884c30782 0x217247ac5d5167d 0x151c162485d889e 0x24061fd8948858b))))) (q (q (q (q (w 0x27924a4c555133d 0x175437349958886 0x164e2eb85928dcf 0x283a0b8c5f702e1) (w 0x16fc5cc41b38366 0x26e62a186cc933f 0x2d3a0a3c541028d 0x178c05949e58bba)) (q (w 0xc629f80308167 0x18e2507c3df13bd 0x28f601c853d1976 0x19c2526c1050f35) (w 0x138a012c567004a 0x237a578c4cb00aa 0x225c51e875b14d2 0x1174089875b835a))) (q (q (w 0x2bc427984dd09c6 0x6443ad4a3d87be 0x1d6e27984cb0226 0x1d6c26f845d04e5) (w 0x12ac203849515e2 0x330c20f849d0952 0x27c2fd8a4d0c0e 0xe429e83e90bfe)) (q (w 0x1d0a3adc4ef07be 0x16d464a8afd8ab6 0xe429e841f05f6 0xfa467584ef0a2e) (w 0x101c24a8a3c883f 0xc8420f849d0952 0x33ac3038cc3112e 0x1254578441f87d2)))) (q (q (q (w 0x28f61f4849d080e 0x107e082841f0f35 0x269a465c34b1195 0x16fc07c4af1865a) (w 0x3184016800f1552 0x10a424e8777067e 0x14f41f48bfd0b52 0x1d6423285170072)) (q (w 0xfa467586071986 0xc46f88968b53 0x9f413c8322912f 0x1cac2d988970d5e) (w 0x1b0c36086f10dee 0x145c2d487b30dea 0x33ac2328407092a 0x9f61f486071986))) (q (q (w 0x9f422e819109bd 0x125417d849d147a 0xf7c2658465080e 0x33ac3038cc30a2e) (w 0x1614465419187d2 0x14f417d849d070a 0x330c28b83df0072 0x9f61f48ceb0c0e)) (q (w 0x9fc64a81af06cd 0x2934675819104fa 0x8842f2815515e2 0x14f41f4875b083e) (w 0x13bc28b84f30072 0xe14590879c8323 0x64427780390a7a 0xc8e48c859e84fb))))))) (q (q (q (q (q (q (w 0xcb457885e50049 0x30aa012c3df04fa 0x943ce827d8c32 0x150c3cb40258322) (w 0x30d401280390323 0xd9e4528912804b 0x171c48f81d50a65 0xf3c1e0441f8be6)) (q (w 0x4144be879a879f 0x340c17844df87d2 0x2a6a178c7070e62 0xa3e4ca8473051e) (w 0x18b22d4c8eb0ff9 0x1f5a233c60908ce 0x1abe3f18609820a 0x1f343e180250f89))) (q (q (w 0x13de27b81888d83 0x2ae4269899112e9 0x9dc12146c3901a 0xd7c191427984f2) (w 0x1d0c27785f90a62 0x2d2a191c5e50a8e 0x454210435f8aa6 0x1f6208ac0cb0852)) (q (w 0x33a237bc1050002 0xe8c55c4707874e 0x37c5bf475b874a 0x22962ac8b4a912f) (w 0x27fa0dbc445036d 0x14c0c648cb80b6 0x24662258aa491bf 0x268a260c4c11225)))) (q (q (q (w 0xd3c64249758b06 0x21161fb8844932b 0x28ea4d1c48d0c51 0x84407749ff8a7e) (w 0x176459b421181d2 0x157c63f8c9a9477 0x22ec07f84f8947b 0x129423f826f09aa)) (q (w 0x9be25281d081ff 0x3bc10886e51235 0xce619c841089f3 0xd7a0ffc1ff0571) (w 0x154c56142b98bae 0x1224650435f8bae 0xd6e359835a9537 0x1ca41be85611929))) (q (q (w 0x2a9624e8a8a8ac3 0x23ba40cc81904a5 0x136a477c19f123e 0xe3431445118a22) (w 0x20a1c6c48d09a6 0x2a7c293408380d6 0x16c41f385ad048a 0x2aa616e8664953f)) (q (w 0x177a578c5670b3d 0x29ec1234b158bea 0xb7c0b185431916 0x32c6348c2294f7) (w 0x13de0ae84f69643 0x160c27785470c91 0x2ee43f246498be6 0xe3e1c7893e964b))))) (q (q (q (q (w 0xb7c0b18a970c89 0x2a5e000879a927f 0x13e2566c0c31599 0x13e628084ff0722) (w 0x13fe48089430709 0x6f627785470379 0x1822280c48b0fb9 0xf9404246098002)) (q (w 0x21ae667886a810b 0x29224a1c56b0739 0x33ac17d4a49841e 0x148448642fb894a) (w 0x2cc60298a56965f 0xf8c18f80630b49 0x26b43a540638402 0x102a031c55900c6))) (q (q (w 0x28a43564201854a 0x13bc3f281631882 0x18c3f58607123a 0x50c61c81490bae) (w 0x21cc42d82910536 0x81c24485590c76 0x18e181865912ca 0x18c152c73b0f35)) (q (w 0x9c1d040638f1e 0x156419884151186 0x170c3ca83a188aa 0x105611089b50b82) (w 0x208e2528823188d 0x48c3a287131385 0x150423684f90ab6 0x100c4b4814b09d6)))) (q (q (q (w 0x9740318559082a 0x18c342879713e6 0x1c3453544f993e6 0x58c64188e703d2) (w 0x13e43f189650fca 0x26d42e085c30742 0x88418180630d0a 0x3024598406393e6)) (q (w 0x29ac0c581a7149e 0x52c2a088dd1906 0xc0c3ca84f982c6 0x16940f283ae8e1b) (w 0x1c4a0f2c3170b3a 0x79418f83af935a 0x24f414886290ab6 0x1ed43df84890c0e))) (q (q (w 0x1f020f2c63d0e1a 0x320c1d7459d93a6 0x16921d7c79503d2 0x194425e83af1502) (w 0x16ec40a85b714ee 0x11242f785590c06 0x1c364d68744875f 0xc5c2d283e318c6)) (q (w 0x156412e83af05ae 0xc5c2ad8b8e862f 0x243c4fa81e50b3a 0x180c2dc8b4914ee) (w 0x9742f785590892 0x79405d87bc83cb 0x180c2dc8b4914ee 0x9742f785590892)))))) (q (q (q (q (q (w 0xe12031c9f300c6 0x18c3ac40bb8c32 0x2d243f7406384ce 0x180c3f685b909f2) (w 0x156418185ef14ee 0x29cc62387ec83cb 0x7943f089690fde 0x1a843c941e5840e)) (q (w 0x27d439d406380c6 0x32c5fd87d8862f 0x22443e98207036a 0x11b43de46a18442) (w 0x105412e814b150a 0x16fc319855b0d0a 0xc5c35089b50636 0xc5e12e85d513ea))) (q (q (w 0x26d418dc6590f1d 0x18cc40d87b88c67 0x1e442ab825d0226 0x156430184490f36) (w 0x17bc3c846338bae 0x101c24a80548d43 0xc6e18d878f07d2 0x170c1d0879b0d42)) (q (w 0xe8611086330b82 0x1e6c3c8831b00c5 0x18c18b83a08637 0xc5c18d43a184ce) (w 0x1dd218dc06304ce 0x18ce0a5813913b2 0x156c2d283e30e19 0x1ef431987b911ba)))) (q (q (q (w 0xc742ac87bb0f7e 0x156c1d7859c8d43 0x1e5418188dd09f2 0x16e45a487970632) (w 0x11242ac85ef0c06 0x23742ad889e875f 0xebc3cb87950ab2 0x180c2dc8b49063a)) (q (w 0x1a8422485590bde 0x112430185b91692 0xc5c2ac831b0bde 0xc6e1d0826700c6) (w 0xc6a1d7c99112e5 0x7943dc431b84ba 0x200427c87be83cb 0x13e43cb459d8ff6))) (q (q (w 0x2f2c3ce84150606 0x208a20ac5590d0a 0x259431981e51526 0x115418184150f76) (w 0x9744878bcb0f3a 0x9743ce859d0ab2 0xe8418d86851796 0x18c1338303062e)) (q (w 0x4143bc40638ab2 0x18c3ac41e58f22 0x21ca031c9f304ce 0xb8c06180c7101e) (w 0xc5e0b188e7158a 0x74a18dc28513a9 0x72c2be81671442 0x3e41d8416785ca))))) (q (q (q (q (w 0x28fa07cc619097a 0x72438a41cb8536 0x74e122824304f2 0x13ec13cc3911595) (w 0x5c27d8aca8743 0x1056439894d0816 0x117622e80b5039d 0x31d227cc34d06d5)) (q (w 0xfac00a8389018e 0x3a426d80ef07da 0x122c47b8957076a 0x124449043898232) (w 0xdb21dac96d055e 0x19a025c04b007e 0x326c3b7459d8972 0x82319c0ed0eda))) (q (q (w 0x1652010c54f069e 0xc64273468597de 0x1d5a350c3df0886 0x18cc076876d055e) (w 0x1c361578c9a8c67 0x10ac257804d0c65 0x15bc0cf846f0182 0x12cc0898139070a)) (q (w 0x156c58b8bef09ce 0x9543c4825b052a 0x110c010800902f2 0x1a142d0442b87be) (w 0xf7c22180210856 0x11be36c87fc8857 0x1b643fd44af93c2 0x1c3436c877e8c67)))) (q (q (q (w 0x200c51787fc8d0b 0x15e400d8ab91302 0x2c5c24e85a1073a 0x844a489e1065e) (w 0x11ba00dc3df0886 0x278400d855b0d0a 0xf7c22180211292 0x1e1436787528037)) (q (w 0x12cc1c2801b0eda 0x4fc3c4825b162e 0x110c5e382d5063e 0x95414a842b07be) (w 0xabc3b8401b8d42 0x6c18e84e68043 0x6e1ef844317de 0x6a16ac0530e91))) (q (q (w 0x6e1ef844316be 0x1a7a197c0250f1d 0x1b643f141fd83fa 0x1a7e19787908857) (w 0xd7400e854f1325 0x241ef8c590822 0x1952350c333089e 0x2b6c60846558696)) (q (w 0xccc35086550012 0xf7c2278c59089e 0x1fac01287de8667 0x6c199869e8cab) (w 0x1a7c2e58bda8037 0x2f6c26588488667 0x15da199c69f0666 0x27741c245cb8332)))))))) (q (q (q (q (q (q (q (w 0x26344ee8a508d43 0x1c4e2fe844301ba 0x110c06f89011379 0x1c4c007473b8bfa) (w 0xcce00d83330e76 0x16842ad8685095d 0xc7418c8b7f0a5e 0x2443c489e1131a)) (q (w 0x245457f800f0b7a 0x284442e84b90822 0x2f241dc89970656 0x145c22183df07ea) (w 0x139c18e85a08633 0x5b402585950736 0x21a41bf83df16fe 0x110c50885d101be))) (q (q (w 0x21e42b7896a8097 0x5b6179898505ee 0xf7c06f88690096 0xdfc0b6404b86fe) (w 0x145c4f0863281bf 0x156c2e985e90632 0x25242d0861f09e2 0x5e4580852f033a)) (q (w 0x2dfc4c68381052a 0x20bc06f82550f12 0x3741ef83fd0886 0x145c025800f043a) (w 0x2ed43a8416d8bfa 0x5e458081df109e 0x75c06f8b7f02b6 0x3c10e83fd105e)))) (q (q (q (w 0x1fdc02587690296 0xf7c29e85550a9e 0x1e2412d85fd0886 0x4e451640df84aa) (w 0x156c4c6870d09ce 0x2004401859b001e 0xdfc1ef82950096 0x7f42ce87890886)) (q (w 0x2dfa025c25501be 0x26342e8800f007e 0x12c1a7885714fe 0xf7c06f81fd130a) (w 0x12e0b6898f0886 0x1f6206fc44f039d 0xd6209cc7e5004a 0x265c06f813d04aa))) (q (q (w 0x5b634f844f1792 0x21740bc81e10ae9 0x8741fc8a6d0c22 0xbe412a80bd1432) (w 0x265c06f813d0992 0x1a7c2278bc90772 0xdfc1c0804b02da 0x6e031801b0666)) (q (w 0x8aa025c6d305cd 0x4f61568c9b0356 0xa7407f838d0d85 0x124430388bb0562) (w 0x1224248877881ff 0x75e46a879082db 0x956499814b0f29 0xbdc4dd8aeb1309))))) (q (q (q (q (w 0x156c58d8794853b 0x1e5c53c810d0c6e 0xbce37b87e48563 0x1f8217bc0010f21) (w 0x35407542f99166 0x1b8c193891b0006 0x158c39087270cfa 0x11b41c888af18fe)) (q (w 0x13ac0a588eb17ee 0xc664d6870881ab 0x131218ec43b0855 0x14dc127843908ea) (w 0x156c584831d069e 0x13f431b85290b76 0x6d42fd854f14f2 0x1de218ec25b0442))) (q (q (w 0xc9e3b087491786 0xc7637e831d0a59 0x267c58481fd0709 0x17ec18e85c70c2a) (w 0x6c03182b10a9e 0xf8c03941fd821a 0x79c2d182530086 0x161c0b780050b9e)) (q (w 0x162a785fb13ae 0x1e5a039c8f30fc5 0x278412a879501aa 0x1d9c58d876881ab) (w 0x135425280d483cf 0x11bc08986210472 0x144f086370ab6 0x7e453c819d07e6)))) (q (q (q (w 0x356086829d03fa 0x2844528898b001d 0x185421e8a13161a 0x1f5c2df85b70b92) (w 0x1dfc039848b106e 0x43406a87ad0c12 0x7f40fc800513c2 0x15ac2ad8a79053a)) (q (w 0x43400d8bd50c6e 0xa740fe81f9000a 0x1ce31b855b14f2 0x1fb206ac9e10f59) (w 0x1cc56480d50632 0x278431b855b03ce 0x7f40fc825b000a 0xa74086801b14f2))) (q (q (w 0x3bc01782aa800b 0x1fb43bf811901d2 0x7041648291115e 0x22bc3b340739376) (w 0xa4400d807304b6 0xb32039c10d000a 0x4082832705aa 0x1d2c367877a81ab)) (q (w 0x1b4206ac0d50ec6 0x3740078335193e 0x94c12d80d5112e 0x16942e085cf07c6) (w 0x17742b2890316fa 0x43411080730aaa 0xb241638291053a 0x1600289bb03f2)))))) (q (q (q (q (q (w 0x12a039c48d1939 0x39c4f3404b8d52 0x27c1b440d582f6 0x23141c240dd89de) (w 0x67419a800e833b 0x3742b48567033e 0x16144eb85d70bda 0x3762a484ef15e6)) (q (w 0x260c0248cbf04a5 0xa8c2f680dd02e6 0x37604f8789024a 0x156c3ce860715a5) (w 0x13bc29580dd15ee 0x1e4206ec09f0f12 0x28543ce824b177e 0x67c2b489370a1a))) (q (q (w 0x15e406e821d0436 0x13bc57989d70a56 0x1dba06ec5d70a92 0x2bcc2bc825f177e) (w 0x676277852b0a92 0x25c43cd80dd0eb1 0x29cc3cd80dd033a 0x6762c888ee81bb)) (q (w 0x1e343c5859301b9 0x10d206ec78b04ba 0x11143d541e7849e 0x7f62d58ad283f3) (w 0x1e4a10dc1050fc1 0x116c3c9421d88a2 0x37606e85d7167e 0x1aca127c3dd09cd)))) (q (q (q (w 0x7f4113429d854e 0xac6003878883fb 0x31aa163c8a90e81 0xb5629585830b8e) (w 0x1e2418cc2a3115d 0xabc0d684e6863b 0xf7c3c4831d115e 0x1e5422d89cd0f36)) (q (w 0x9743c9825901ba 0xaf408841ad8f16 0xc7654e87748223 0x1f12193c5cb0b3d) (w 0x974199cc870cb2 0x9643c4879b0f1e 0x6b42ea85d90f16 0x17b404e81e686d3))) (q (q (w 0x1e3a04ec78b035a 0xd3c29b41e7990e 0x16ec2f68601013a 0x2761b4854d0b72) (w 0x20621b4c1b50f21 0xb040d986230b0e 0xde4245863503ca 0x2fe44cf80e90182)) (q (w 0x24d4029874b07c6 0x1f8c3e98965024a 0x11243cd81b5059a 0x6b406e85ed136a) (w 0x97c59f854d04b2 0x1f4a0d9c78b013a 0x17b44b28c87136a 0x9643c481b3035a))))) (q (q (q (q (w 0x27459f84490f16 0x1224151897a8583 0xe065c2878a86f3 0x25ca199c41b0665) (w 0x2efc33a866f0a06 0x181c092817b0296 0x26d43eb43918f12 0x145c2ff883f0722)) (q (w 0xe0419980dd0bda 0x2cfc12e81b30582 0x1e2c12c8789013a 0x26d43ef409d835a) (w 0x9643c48c870bda 0x97404e878d0366 0x242a04ec1ad0f16 0x25d4447849d17be))) (q (q (w 0x49404e8a8b0b06 0x9740d6854d0f1a 0x215a04ec3810f16 0x41411140dd931e) (w 0x414494879a835b 0x88e24f8a1a8367 0x17641fa843f081d 0xb0619c838484b3)) (q (w 0x91a10dc21b0fa9 0x1e32199c2431492 0xce604e879d05be 0x20cc19c82d705a9) (w 0xe46151886a8673 0x27419c89670f36 0x2cfa1dcc7590f26 0xee41f9c7890bb6)))) (q (q (q (w 0xee63ac879308be 0x1f22215ca850139 0xee422f842b14e6 0x29f441987590f26) (w 0x1e321dcc3b90eb2 0xfdc209442b84ce 0x10ee552879c8873 0x1e2222fc2df0721)) (q (w 0x9943c443918722 0xce458f839088df 0x1db219cc09d111a 0x1524277833913ca) (w 0xc0c04e823904d2 0x185c4384391911a 0xee457d83910c2a 0x27411c82690cc2))) (q (q (w 0xce43b6888d0606 0x30021c8c4ef0a92 0x15c44728af7045e 0x27411c82690722) (w 0xce43b6888d0606 0x8be3b3854909de 0x23d422684590d5d 0xe4619c87fb045e)) (q (w 0xce43cd826511d9 0x1e22117c391045e 0x2741178265150a 0x32c3c8422f8eb2) (w 0x1f14154877a84cb 0x93e09b824e8673 0x2721c8c3ad0519 0x4143e243b9973a))))))) (q (q (q (q (q (q (w 0x181c1dc44598f86 0x14cc0ad887e8773 0x1e7416f83b90af2 0x1f8410d879b0a56) (w 0x2742f6845b0f8e 0x152427783f3045e 0xfcc22287928773 0x24b21dcc3b9093f)) (q (w 0x5ec4f8881714d2 0x1302257c2df0d76 0x193460d874d07c6 0x17b429585830b8e) (w 0x8bc3f080cb0aa2 0x332426144c1813a 0x2e7419f82df0af2 0x13043ce86070cc6))) (q (q (w 0x274065879b0aa2 0x1f1c10d822f0fc2 0xfca10dc49f0772 0x56c5cb43b988b6) (w 0x86e1dc821a893f 0xb5c16f82d50f39 0x86c3c742d5813a 0x1e2413183f3043a)) (q (w 0x87633c879c8437 0x98e3ce86071739 0x160c2d181e91911 0x8742a6821b045e) (w 0xb5460d874907c6 0x27422487d30196 0x20fc2a6822f0436 0x8761f985ff00c6)))) (q (q (q (w 0x1e744ba84271515 0x115410e42d58cf2 0x1c117421d87e6 0x220a1dcc21b0f12) (w 0x2bec0de89e50b0e 0x4142a683b909de 0x6f610e821b0f12 0x2bec295857904c5)) (q (w 0x6f43cd809d09de 0x86c3c480070436 0x10ec47e4007845e 0x8bc04e84890afe) (w 0x86c10e81bd0f36 0xb543e24007800e 0x18c003854d0892 0x86c1f9822f013a))) (q (q (w 0x6f61108368800f 0x9a210dc0630f19 0x8bc072809d0472 0x1e03180070442) (w 0x76c0cc85771605 0xf7c55689131146 0x87616c8aa8813b 0x73a005c00b0f61)) (q (w 0x10f4445422f8162 0xb562a78b6a84c7 0x2dda1b4c7ab0709 0x2afc50143b98692) (w 0xfce2fa8ae70bbe 0x2ce22b83310165 0x2082213c54f141d 0x2e43c4443b85be))))) (q (q (q (q (w 0x86610c87888983 0x1352261c4551475 0x2e408844c988fe 0x44601c878e8173) (w 0x342258c1170961 0x267418a8ad30346 0x36437f40d1853e 0xb2e16587888347)) (q (w 0x1e2205ac0b50f11 0x88405e4237846e 0x2960528788817b 0x1e22118c2310f11) (w 0x17843c442338466 0x14a62f3878889fb 0x1e22295c5e50f11 0xafc3c44215842a))) (q (q (w 0x54e0a98788857f 0x9a2139c22104e5 0x88413642698442 0x9ae110826a84db) (w 0x1e220abc22102ad 0xb3c3c44235846a 0xaf615e8788859f 0x1e22296c9a10f11)) (q (w 0x299c3c4452f91b2 0x78e0f187888a93 0x1e222a6c84d0f11 0x20c43c445358a6a) (w 0x158e45687888aa3 0x1e222b8cb5d0f11 0x2dc43c445759102 0x164e1108b7a8b0f)))) (q (q (q (w 0x1e222cecaa30f11 0x2dbc3c4436186c2 0x168e1108c4c8b3f 0x1e222d2ccf50f11) (w 0x5543c4407980f2 0x6d611081b482ab 0x1e221acc22106b1 0x27043c445bb922a)) (q (w 0x27e04f87888b7b 0x1e22145c28b0f11 0xc8c3c445cb908a 0x117622e87888647) (w 0x2ca2e8ca1f0f11 0x2e43c440b38442 0xc944508bf48173 0x1f6c00387d88443))) (q (q (w 0x174e0638c50864b 0x181c32283911019 0x175e4ea80ea8723 0x8aa146cb0b0519) (w 0x293c65245db828a 0x203a2efc207048a 0xb8c2ef45e185c6 0x177e0a4814511ce)) (q (w 0x179619281050fc9 0x209214ec2970539 0x22bc3fc45e79632 0xecc157801b0bd3) (w 0xfd419585bb122e 0x6c40245ed8886 0x245c5a985ed0bf7 0x1e0a2f6c3f50656)))))) (q (q (w 0x245c13185ed0036 0x1e0a131c3f50656 0x284400d800f1632 0x17b612e844307ea) (w 0x17ee14a825d0bf5 0x167415783b30bd1 0x6c00785fb0bda 0x97422183f51422)) (q (w 0x167413187128b3b 0x167618c879484c7 0x1c4c5a9878d0f36 0x98c1d984430a6a) (w 0xbd3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102516093015),(2,1144053406526529657),(3,2040039),(5,100065759912069),(12,69826370846779),(13,123708011634809),(16,85770296074293),(18,123703179010133),(24,36573806527539157284364295),(25,772468305686171296656278002680647115962157780434004787204),(28,66527433515093),(32,1044953874766004359),(35,70126220901799928511389849),(37,2361467000100808409132),(42,106113677393948),(46,10268778512),(49,2040001),(50,563007134804353069),(51,140202632208556),(54,1062963875027329157),(55,61662153550824910076723344),(57,314474553005990655443782287404),(60,9408979010356273111092),(61,563005484933021741),(65,62871706577752443885592718),(66,8301827554674377605256),(69,139103724937380),(71,563009333223759925),(73,5071206582755552506971799168393350),(74,4990076945549871644891738849583251),(78,5152356031233508186207974107807948),(79,127008962437172),(80,968374535534575763),(82,84122639949876),(85,139104865656919),(87,12282175540),(89,1044961021926776885),(90,117108257234996),(92,7859096689706898915380),(93,140204578554060),(94,5756068780064155664437),(95,35893456234921920675547322936431018116),(100,463922444504342535),(102,1787976884513071108),(103,69825297080375),(104,562985691106353184),(106,1819524072808554528),(107,127008022667411),(110,8523368657784919220356),(111,123709353992340),(113,963853893275656326),(115,1819489987679658030),(123,1022374296796299300),(124,9408825884121121398916),(125,122608030015634),(127,314474552489441283483764162589),(128,140204511649982),(129,563000534983155748),(130,16979255381),(132,468430992672219143),(134,12953509940),(136,116556353568855),(138,252566972055261711015891640326),(141,35737684910097),(144,4362280977),(149,1819489987813892140),(150,77072858387118536547295257),(153,1040449725516931225),(154,7121298999746992775313),(156,8486515701484524347494),(158,69827377405997),(163,56631627194406),(169,125905692565556),(170,1044961022799028276),(171,94569074032693),(172,51682885181459),(178,544992186539368455),(179,572013781216280623),(180,3837386691972967055367),(181,10847144912193109417993),(182,954848891298914397),(184,1148545463832027319),(189,69823350824992),(191,57728051879975),(200,15436030057),(201,69827377356839),(202,88520953921552),(203,220455974060076),(205,105565935550637),(206,5172618633796568188539819372503212),(209,1040449725718012039),(214,6510272597),(216,1062977069368320165),(217,391859901187940405),(218,1139537709519003701),(219,9408961001457536655543),(221,1071984268623061157),(222,1139537713680285749),(229,68725651234869),(231,118761551667348),(232,69827377741871),(233,307028474806638644704122732566),(235,16980295892),(238,140203236507863),(241,140204712501300),(242,1139528367697264668),(243,954831846989373493),(248,5608377720134768689176),(250,1139514613868953628),(251,495453140528062486),(252,136904298946775),(253,563003285440143392),(254,563009331411779637),(255,12483698833),(256,13429720633001693061164),(264,224855966613529),(265,8781713125361339580448),(266,12282388532),(267,138544975421525),(268,12013690932),(269,2039872),(270,1751935993403334700),(271,218254735982601),(272,55531041890309),(273,53332421566486),(274,562985691106394148),(278,69825297104947),(279,972894631258988697),(280,12684795956),(281,11074183220),(282,103914923008052),(283,9002857882567748780084),(286,9408911461860494532791),(292,68725651497020),(293,8560329705974398378119),(294,1148536666665394374),(295,1013428677172764817),(296,140204712960188),(298,125350500278325),(299,563017030140862524),(300,136903627808964),(304,103914653884478),(305,1013428127954116791),(306,117651435364375),(308,105565331324981),(309,136352328237109),(310,1116998272919207989),(311,572025878663061551),(313,136352327991349),(314,1819549918512554033),(316,490947339595644932),(318,140203236532443),(319,68725584339004),(320,772468305686171296656277982380905747113042722044642639876),(321,76473634987712128990503090),(322,247727118711201797),(323,572010484829118496),(324,797206957395509303),(325,9335083923479846879284),(326,3542202751401538994252),(327,127008962781399),(329,563001636575420442),(330,139103321989303),(334,1842040971433844782),(338,14362312789),(341,270245117787611142),(344,1026874047126208537),(346,68725986992210),(347,12953264180),(348,136904567431383),(349,4685909891720541642777),(350,103915527053364),(351,139100906020916),(352,8043753310768690528389),(353,68725181653069),(354,1108012517295775942),(355,79169199767577),(357,103915459944500),(358,1139528367697231896),(359,139100905775156),(361,1139541561568633005),(362,130857387614374),(373,1432213955031851062),(374,4648867771589467684908),(375,106115690905654),(376,15053115177380602298444),(377,1139537163924217958),(378,140200686117036),(379,139102583955577),(380,1139533865389334624),(381,314474552673922236670552981580),(384,3837386693624248025165),(390,12952436760),(395,572013781216305177),(396,68726255263797),(397,14646962521644095184919),(398,55011880739619910873260086),(401,71939794170730649237241908),(402,116556286443604),(403,623993719446414914264226988207),(407,123709286195287),(409,279253416419704836),(411,1031444175731146949),(412,7896071240446439505981),(413,8560320698775210991749),(417,1013431976445845649),(427,8191327264457945718919),(428,5756068781163868618805),(429,4021840605968463151148),(431,140204444524760),(432,959382182706593844),(434,30240126844950),(435,9298230997419579539653),(436,1013428677844254924),(442,1044954974814503048),(443,572024227247915055),(444,4612140935321771057205),(446,224306412503116),(448,16710549528),(449,139653010940118),(452,436895896790343705),(453,53332622811168),(454,563017030140936269),(455,68727664648261),(456,38388006891177951707627582),(458,8781713156154913759408),(459,140203236368560),(464,490930295487635460),(469,38387453479846891496267846),(471,314470320990746151607964385324),(472,118210855846020),(473,15369691349),(474,68725986730013),(476,7969961827575019020423),(483,563003284902903825),(484,12396648917279309037584),(487,8781663611061588770958),(489,574467049602587974962543591449),(505,140204712845525),(511,1139547059529613432),(512,1148538315932745878),(520,118761551593620),(522,37782326446714477726834732),(523,9371990951015598104741),(524,9408979012007151444116),(526,1148557008100057140),(527,77078282337941882249027756),(531,140203236532400),(532,391858252256043033),(533,16711360576),(536,999917878962077846),(539,123709488226454),(540,1098998720098902164),(541,572017630178107414),(556,1139528367697559616),(558,1013427027905290292),(559,572025876515315765),(561,117112150016204),(563,68725852823612),(564,4095636601008636354566),(566,59380540940324),(567,16711360564),(568,628947897159993720095716720790),(569,127008962699471),(571,130857387729111),(574,136346421878869),(576,9663938585),(578,15100780697),(583,4021840617514677665836),(588,495453140528185391),(589,105181121517887267174752284),(591,1148545463832068135),(598,28715308972093318854197292),(599,38388006751547118986723353),(600,292763115857354777),(608,117108525670452),(609,17114800341),(611,60480052568119),(612,563003286044237856),(616,3726656680789526233092),(623,5839167517),(624,123709488111769),(630,110016861721360227189096492),(635,468404601172123684),(636,8560262142083846406279),(638,16980549684),(639,74357239914028594649202823),(640,9298113844446847803421),(641,572024229395554336),(644,9335115475617956929572),(647,1062977070777794724),(648,309514329667076999896604573728),(649,270245116848054277),(650,314454301432238054227293814788),(657,98531513050719486512644174),(660,16443416628),(661,16443547700),(662,7969952822025031721012),(663,139100905914420),(666,118761551192116),(668,563007134804648013),(669,71939609662750368669941926),(676,6715182364557341802548),(677,127008962683044),(678,140204712624180),(680,972894631594336308),(683,136905708314849),(688,123315045737117300424278060),(689,117107988676660),(696,125908376821812),(697,468400752075808773),(698,139104999415860),(703,4685909891720541560857),(707,1148557008569606196),(710,105565331325049),(712,9408884439714383716527),(713,8560320690527530942517),(717,76775497453693314849685697),(718,125352714706997),(719,139103590129716),(721,864795044049289269),(722,76471273272976657831329820),(724,9371972879435638014005),(733,972894631594852404),(734,972894630654926900),(738,1076430138117726263),(741,1013430326977044532),(744,9002984002601855721524),(745,3691192327),(747,1787959290313637892),(749,4026966061),(751,4685720721841340063769),(752,38385719310244882747113478),(754,9335088446873300566118),(755,972894628037697670),(756,1013428127954034835),(776,9408695262138332397718),(781,2140070034721686568964),(782,8302007728900203356305),(786,572025878663061566),(795,16980476092),(796,8560320682276428455989),(797,4026982453),(804,1148544913941905582),(809,140203706269886),(810,9371959417022582866041),(811,9408965508355497320620),(812,68725987008597),(813,574473998380395573308752715798),(814,16979533911),(815,572024227046481959),(818,213858904293420),(819,222652312633348),(820,17113776228),(821,123709957578897),(822,4686036000755103023164),(823,68723436593188),(824,15369609380),(825,869264005636980760),(826,563017030409134125),(827,57179235549189),(829,571992890495377430),(831,101553347880813606199631905),(832,3252503),(833,3173083187703512612868),(835,3350807),(836,140203236565190),(837,140203236311206),(840,37782363340203724858834988),(841,4648867771589668995111),(842,14315123789751604518916),(843,3252517),(844,20937105661722705870220209271324483606),(845,3350821),(846,35187996393496),(847,123709421158521),(848,74357239914028594380767382),(849,3285287),(850,136904298971296),(851,441397847553171511),(852,216057927548972),(853,14646976032994075500562),(854,217707194990636),(856,222105241501740),(857,224854020571180),(858,463926293466570784),(859,4685968447862754230310),(860,1044949475913162761),(861,572025876515348512),(862,69825297129531),(863,123705863905296),(864,9150598488138068787264),(866,1008875041712513077),(867,1040450275138650308),(869,140203236565158),(870,495453140528185399),(872,139103590449316),(875,3350847),(876,59380608049205),(878,31133160660864922755940356),(879,3252549),(880,1148555358832697527),(881,3318085),(883,139104933036245),(885,3252551),(886,4362510381),(888,222657145061452),(889,27204004159657834113449988),(890,217709342736460),(891,1139537157682937943),(892,224307217989731),(893,79169199546393),(895,127008023158934),(896,3318097),(897,1148541614467293329),(898,139103590686896),(899,69827377619015),(901,3689731665791421562884),(903,3318109),(904,74356280566225577106915463),(906,37479061866046405432614940),(907,15101288663),(908,3219821),(909,1148541615004664012),(910,117111210000518),(911,1148557009174118615),(913,1134992872366907445),(914,70126220505421030774784055),(918,2213848004917117108228),(921,270245117787734022),(922,1031448024222597253),(923,1013428127953821748),(924,140202833862860),(926,1108009217821393103),(929,1099008066954502340),(931,7969961822626344124548),(935,139102852333756),(941,69827377635407),(953,123709488226329),(975,9335065929423644672132),(976,563017027993190445),(977,68010047315149916877668502),(978,16980566252),(979,3691421701),(980,37479061875055253954797596),(981,123709756735703),(983,534854177714488231954710855812),(1029,463924093772251215),(1030,69827377741886),(1032,68726255427661),(1033,10268852361),(1034,1148536666665402575),(1035,30238717452295),(1037,47832447057945),(1038,140203706269907),(1039,8043501078399339872396),(1042,959353042293014660),(1043,34088551882774),(1044,140204713124076),(1045,1130522268155822230),(1046,6174728277),(1050,68726725247027),(1052,9408884439714182652111),(1053,495453140528439366),(1054,3557064723),(1056,119305065365528),(1057,68723839180832),(1059,4649007398023202455628),(1060,106113677393944),(1061,314474552415622775944287592494),(1064,119307280056404),(1065,140203236565127),(1066,47830903496711),(1068,572017632124526614),(1069,68723033915437),(1070,1099002018432434381),(1071,468407899572772902),(1072,1148557009576886460),(1073,572024229395554366),(1074,977381184965869622),(1075,10268180532),(1077,292768064666525749),(1078,86321931657268),(1079,3172948079714691497988),(1081,3691421732),(1082,16980418748),(1083,3320765255823988736044),(1085,76471494859125663271723153),(1086,15053106167432971141196),(1090,1139529467276443796),(1091,8560262145932002394247),(1092,16980222140),(1093,972894631258988691),(1094,16710631448),(1095,140200551833772),(1096,1139528367697477686),(1097,1121501864626929688),(1098,7896071221203576725568),(1100,1031448024155627655),(1101,69825498669118),(1102,1139541563179573456),(1106,136905574064343),(1107,139104798802108),(1109,572025878662783005),(1111,6778486837),(1112,981903480318443668),(1114,117108257235078),(1115,7969714099905612644497),(1116,32946770778245046251143196),(1117,69827377725500),(1118,1121512861085368344),(1119,571992890495336480),(1120,571992890495352870),(1121,1044961022799683748),(1123,1044953874564677768),(1124,136904097587413),(1125,7969714102104837243013),(1126,4095636601008770613294),(1127,4685909891719199383577),(1128,4685936918815998222391),(1129,1148557009711120606),(1131,6174711827),(1133,468429890140897318),(1134,59380540940341),(1135,468400752075939857),(1136,69826370822199),(1137,572010484829143110),(1139,34088551882790),(1140,62871706505693199774892168),(1141,56631627382837),(1144,15301812329),(1147,53332018872349),(1148,139104127500494),(1149,139101174464612),(1151,16712114228),(1154,869299193499615293),(1155,105015575634054),(1156,562985690770677785),(1157,130857454665901),(1158,4685909891719534927897),(1159,136904768676053),(1160,69827377856604),(1161,9298230997419579539660),(1164,1040453574142926998),(1165,1459212463857246217),(1167,140204578291884),(1169,38387896237737305700835372),(1170,130857454665777),(1171,8255144021),(1173,68725651284021),(1174,2140029502323630850052),(1175,218254266122244),(1176,490947890895298597),(1177,50583239565348),(1180,32946549349750620708782124),(1181,16711606324),(1183,572017632728326199),(1184,138001393885276),(1185,1139525068692947084),(1186,97311141642272),(1187,137997098778716),(1189,4058752127206357917734),(1190,68726725247061),(1191,105007051849766),(1192,68725651431484),(1193,563003285440069692),(1194,1031443076219117701),(1196,1139538264443338916),(1197,46733808017444),(1198,3837386693622905561120),(1199,2361444477154198085648),(1200,1026906480974405660),(1201,563003834994483255),(1207,1143983031003390005),(1209,4095636594410358423596),(1211,999917329071923353),(1212,53330676514833),(1214,68725181661213),(1215,8302007719553615929480),(1218,106115691372716),(1219,117657945956485),(1220,9372080965826292457557),(1222,972895730301067411),(1223,118209782145156),(1224,38387490413869084560539692),(1226,8560329699926614417553),(1227,123709555318944),(1228,1139548161053663293),(1229,123709555400864),(1233,563017030879158349),(1234,140204511650014),(1235,1099005318041018564),(1236,1148553160413692070),(1237,127008962699430),(1238,6509764625),(1239,544992186539229222),(1240,222105711362097),(1241,1148553160883183793),(1242,16712122581),(1243,1040455223477846152),(1244,544996034964144183),(1247,69827377872958),(1250,2109620692289712716710386317246500),(1251,123709958062287),(1252,140202833805519),(1253,47832447229977),(1255,29319882602904070756810756),(1256,9076766467046702309459),(1258,1787959290313760772),(1260,68723033800733),(1261,123709353599121),(1262,9076811514592278274198),(1263,1148545463832150192),(1264,126459139006569),(1265,4648863265240792809516),(1268,1148544913472413846),(1269,59929558425677),(1270,405368501919383568),(1271,4295409716),(1272,34088551653395),(1273,16711688244),(1274,16980582615),(1275,53332421550148),(1276,12952453172),(1277,572010485097168925),(1278,572010485097603104),(1279,544994935452770372),(1280,1148557008100319422),(1281,1148540514956067020),(1282,391851654649405465),(1283,139101174472756),(1284,1148557006959206557),(1285,37479061866046405432672284),(1286,9408947493957323702462),(1288,972895731106373767),(1291,140202162692231),(1294,468430992672604215),(1297,68725651152941),(1298,14462814863972964425774),(1299,1148557005885464733),(1301,1013428677374091409),(1302,968383331761438748),(1304,19345063877848428137775132),(1305,314465183056012789434441646124),(1306,175375997321260),(1307,4648867771589669011500),(1308,52232909922372),(1310,4686036001857030864941),(1312,68725651234845),(1313,9408965508355497582782),(1314,69827176046639),(1315,140203236507838),(1317,468430992873914404),(1318,8322211925),(1319,69822679785519),(1320,119861197504711),(1321,15503843494),(1322,56631627472951),(1323,2361444477154332344336),(1324,127008492937429),(1325,1139544861982875836),(1326,140204444647639),(1327,1148555359436914878),(1328,1108007568553975958),(1329,468430990793490487),(1330,468429889805164549),(1332,2147688453),(1333,55529364185141),(1334,140203236368577),(1335,68725651284027),(1336,38385719337267581029810204),(1338,140203236540631),(1339,136905708314840),(1340,139103590424764),(1341,549710667369640007405794762807),(1345,1786065),(1346,6778445877),(1347,572025878461554743),(1348,127557308375089),(1350,1824027674583752780),(1351,1783495277937418316),(1352,27203708975711765798461486),(1353,100061396803607),(1354,34088820334630),(1355,117106310848599),(1356,136903627808916),(1357,563003285574426692),(1358,563003286044024861),(1359,609133602643964089856338354214),(1360,9297978721614351212598),(1363,70126110225840184721735812),(1365,1044953874094497927),(1366,70126110225840185393381574),(1367,8191327264458147291289),(1368,7969930297429825085575),(1369,572013781887410229),(1370,999917878961954951),(1371,8523395679932774531204),(1372,69827377872990),(1373,9408974512256620175567),(1374,1148555360443285679),(1375,140204712829133),(1376,14631403599),(1377,1148554810553598168),(1378,56628540252182),(1379,139653010940109),(1380,869299194304897169),(1382,2089231806845254059076751081005060),(1383,1148538315999994054),(1384,55531511914501),(1385,563017030878896181),(1386,4021840609816753848364),(1387,436900846606229533),(1388,4685909879624235933721),(1389,1035950524204638342),(1390,9408979022453585797303),(1391,17114833125),(1392,16980590821),(1393,140203236270257),(1394,123709689569486),(1395,140204712845519),(1396,436884902009765913),(1398,15301271605),(1399,1071984270166843558),(1400,8781695140107338227888),(1402,1148557009711169758),(1404,9076770979996407218326),(1406,1099005318040944749),(1408,126455716831366),(1409,129757943177392),(1410,563000535318634528),(1411,123709555400911),(1412,135255434215631),(1413,6376087637),(1414,1098997070630109317),(1415,1121515068766961797),(1416,53328260309014),(1417,53330676228118),(1418,1148557008100319445),(1419,15101313239),(1420,118761551274117),(1422,125909182128261),(1424,4685972942113311342617),(1425,140202833731774),(1426,9408979005958091751510),(1427,139104060186781),(1428,8560329705424709935237),(1429,76473118393303624419164336),(1430,70125593703468927250366550),(1431,314470321470447071964445335577),(1433,9076770979996205965462),(1435,140204444647640),(1436,1148557009710751933),(1437,9335174021313602404500),(1438,53330676531217),(1441,9076798002144061571207),(1448,4686035998007800373303),(1449,139102651064525),(1450,85768417058849),(1452,68723168157725),(1453,7969714099905612644361),(1456,139103590383803),(1458,1148541614736162970),(1460,8560248631284359962759),(1465,8560329700476370673800),(1466,436884902144081949),(1468,9076798003793396162710),(1471,7932955736241568268438),(1475,1139544861982810300),(1477,423386197419933718),(1478,8301958157414907936913),(1480,126447998394421),(1482,314473646016437503046470606892),(1485,1837521980522930254),(1486,572024230267854903),(1487,8302007725048287985692),(1488,79171347292193),(1489,83569393803297),(1492,563000534983090213),(1493,563000534513369133),(1494,391858251249369095),(1495,436900846203306001),(1496,19647295310230786880356356),(1497,140203236565207),(1500,140204712976574),(1501,436896996973273113),(1502,631423777755100336306609701014),(1503,572025879535558743),(1504,1139548161054703677),(1506,125908377288852),(1508,123709353894045),(1510,1121520016233308313),(1511,15100805273),(1513,1139536613564719249),(1516,123709354016928),(1520,563003285440004149),(1521,1139538264174731440),(1524,1013431976445812881),(1525,544996034964398118),(1528,544992183452041224),(1531,468430988511485959),(1536,139101979844796),(1537,123709554950289),(1538,47833453633555),(1539,468430989786751023),(1540,33539064520742),(1541,68725181423645),(1542,47832447000584),(1544,15101313237),(1546,15101075609),(1547,3557179397),(1548,140204444647649),(1549,35735805804561),(1550,47832447107091),(1551,563017029335531597),(1553,423386197419933721),(1554,9371909829592087273534),(1555,85771571437601),(1559,38386900045993434027507756),(1560,8389091381),(1561,124808865546388),(1566,1035911485299957784),(1567,4058752127205888016406),(1569,999917878961954963),(1570,1139538264443191472),(1571,6778429490),(1575,7932820611758193541265),(1577,1648378493358686257),(1579,14295441541),(1582,55531511914549),(1585,56629010030645),(1591,3210048751038498021398),(1597,4685941425714160476215),(1600,1842007985816510510),(1603,563003285440045109),(1604,436884902143983641),(1605,4685941425713019625527),(1607,25993934493259411985842180),(1610,68726725238869),(1611,1004372540053184550),(1612,56629010030614),(1613,69827377856572),(1617,55529364168754),(1620,572024229798355023),(1624,468429893161099269),(1627,68726724976693),(1632,1819524072808636460),(1637,554003234286264358),(1640,468430992672546863),(1642,436895897461628957),(1643,5838675975),(1651,906210194384828244073138995238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7f22f6cb530f35 0x3c011839d0ab6 0xfd419585bb0546 0x37c131878d0bda) (w 0xfd450885e907aa 0x110c1b440238886 0xfd42fe873d04c7 0x2ac457c40238046)) (q (w 0x18ea1cec35106d3 0x863c5879b0042 0x16d41ce85e701bd 0xf5419583f510ba) (w 0x8c010439d8886 0xcac1fa85bb16a6 0xe12010c39d0886 0x2c341ac84370126))) (q (q (w 0xfd422185b50b7e 0x294421a40938042 0x110c27f80e113ba 0x110c21b87a281c3) (w 0x10b4608439d86a2 0x2c3400783d5873a 0xfd422180e10b6a 0x2de2216c0210046)) (q (w 0x10dc1c284b30126 0x110c00685350122 0xe72048c42d0042 0x315c053800f01b2) (w 0x841ea40938042 0x2a42218b19001e 0x2a407080930122 0x8c1fa80930122)))) (q (q (q (w 0x1c7420840238042 0x8c20985b509fe 0x246221802107ea 0x12cc5bc809908f5) (w 0x16dc39e8091070a 0x8401184130b6a 0x22e2010c3f50886 0x8e45d8c9b08ce)) (q (w 0x2465c5865b0849 0x2872049cb21187d 0x23fc45240a78b5e 0xe76157810281c3) (w 0x17d430c84bd0c99 0x10b6503887487ab 0x205c1208345014d 0xe2c37a40a782c6))) (q (q (w 0x27c158447b925e 0x25344f5841489ff 0x47608e83c6882b 0xfb4122816910dd) (w 0x155428545358b62 0x3ca2f4c32d0ace 0x17b602c844b01b2 0x63a2fdc50310ed)) (q (w 0x15541ba4601809e 0x182616f86b686eb 0x1f8a29ac5ad0a69 0x83c069461584a2) (w 0x298c4608247006e 0x25cc34081630a86 0x1efa30fc2df0d5a 0x2ca311c775055e))))) (q (q (q (q (w 0x1fa2059c5710aaa 0x1dd22b8c77b076a 0xcec05e4633876a 0x103c20885cd07f2) (w 0x155405983310bc6 0x103c4aa85928677 0xcec2aa83310bc6 0x155419885928677)) (q (w 0xe141e684f8881f 0xcec2de800e89f3 0xf5c02045938662 0x17342a843d789f2) (w 0xf5c2c944f982aa 0x155419d84f90662 0xcc419d85ba87af 0x1eda19dc3d707ee))) (q (q (w 0x1d02132ca9304ca 0xf8c05987590246 0xf5c240875887af 0x1dea1ebc0b307c6) (w 0x13640ab84a50982 0x136c2488bc5004e 0x4f403943f7887a 0x206c3ba44f9977e)) (q (w 0x113c1eb87928aa3 0x113c3c943d78676 0xf412945938676 0xe122dec36f007e) (w 0x171c30c864d8bd2 0x12602487108cb7 0x54e2b481530a1d 0x216438385211199)))) (q (q (q (w 0x123423f8c23121a 0x1294312891105ca 0x15942ad879b0196 0x26440d2885e8cc3) (w 0x69452b466382c6 0x8fc0c5818900ee 0x152c04882870286 0x15543318769119a)) (q (w 0x1de25280cf0166 0xf9c5e282290981 0x24417d81430476 0x1dc61e85430a96) (w 0x326c137880d177e 0x1244246847f0eae 0x19843b68b511222 0x156c2c98555094a))) (q (q (w 0x130203bc0b30aca 0xe7c2318bc510e6 0x13cc59688cd0286 0x24619d843d0aaa) (w 0xb9404885430cc5 0x2460678ab9101a 0xd144dc8641014d 0x2c2423140a7902e)) (q (w 0x2cb427783f70b86 0x164c2aa84f30fca 0x15943f485690ace 0x29a0d2c33b087a) (w 0x133c37581a50a86 0x24426684a7151e 0x123423f877b1936 0x1d8c3f489110922)))))) (q (q (q (q (q (w 0xcec21e80b300ee 0x15942b3855b0b26 0x143c0a1887280ef 0x2462aa833100ee) (w 0x58c0c586b90a4d 0x6963f28543014f 0x32c2a181630125 0x21640b084688127)) (q (w 0x2e2c1c6890d0446 0x129404988010c0e 0x30ca049c0010196 0x2d4407f87570982) (w 0x425280930eda 0x13a40a18091034a 0x1dc28587430a1e 0x155405983310bc6))) (q (q (w 0x164c1eb833b087a 0xcc4053879680ef 0x2460c883d70aaa 0x147c08a89a31001) (w 0x32c21482450446 0x24e2d685a70b5e 0x123423f8c091521 0x13dc314862b0312)) (q (w 0x30f43b681631016 0x142c2ad80930ed2 0x169c2d684e9175a 0xcc42f180910b5e) (w 0x405985930aaa 0x134492818c8123 0x149419f857906de 0x1da461e8163143a)))) (q (q (q (w 0x10a426783d28127 0x308c12285b1106a 0x58c3cb40a78196 0x24c3cd855b014e) (w 0x50c461850f09d2 0x155405983310122 0x246000859307ae 0x192436581d513bd)) (q (w 0xf5c2aa80910f3a 0x283203bc23900ee 0x1dc3c840918b82 0x1de3c5833b087a) (w 0x24e56d85890121 0xcc42b481b10a1d 0x16f2053c3d70aaa 0x55c46140ff8092))) (q (q (w 0x155419880ff0b9e 0x29c44785f707ae 0x29c0ab411580ee 0x24e049835c82c3) (w 0x173c1298abd02f1 0x38c0b088c30b8e 0x10f42aa80b3022a 0x29c44785f70676)) (q (w 0x24c1b7411580ee 0x24013801d1186 0x10f42aa8331022a 0x29c44783d70676) (w 0x13bc0ce409380ee 0x15542f180a70126 0x24e19d840d00ee 0x142c013856902ad))))) (q (q (q (q (w 0x155419885e31186 0x3fc16b8c24814f 0x15c43f480a9001e 0x170403b83d70aaa) (w 0x1e7428480270b9e 0xcec21e80930b26 0x29c28283310286 0x15e40dd8156822b)) (q (w 0x16ac08a84a50c86 0x50c1eb85550452 0x164c049879d004e 0x3c16b80fe804f) (w 0xed43ab80a90c8e 0x155430385cf0b82 0x1db4053807707ae 0x129419880270da2))) (q (q (w 0x164c19d843d0ec6 0x45605980930ede 0x45405b83b50ead 0x1b442c980b30eda) (w 0x244208ac331004e 0x32dc3c3878109f2 0x32423d4161876a 0x1e14252811913f6)) (q (w 0xe7c0b088091002 0x15c419f835d180a 0x4400e80b706de 0x30943e840118012) (w 0x15c200ec2d7130a 0x3fc00780a902c2 0x443cd8639003a 0x143c2ad8569022a)))) (q (q (q (w 0x173c27780270da2 0xcc404980a70b82 0xf5c19d843d0aaa 0x1aca008c0770b26) (w 0xab41be80730932 0x326c2a1847f091a 0x1fa43f28cb71222 0xef432b879d11c6)) (q (w 0x7c1b7833f15b6 0x15a41cf8b090012 0x118c207855b0aca 0x17a42e185c907ce) (w 0x30cc5e288c30a16 0x155419885e30022 0x164c1eb833b087a 0x4843a9401180ee))) (q (q (w 0x15e44df876d0f9e 0xe0c02b803b0782 0xb5c447836f0f3a 0x159400780ff069a) (w 0x5542e183f908c6 0x30cc5e2850b0bd2 0xf5c22780b30bc6 0x434198855502a6)) (q (w 0x10f403b8011042a 0x8d452d401d8676 0x178c2b286d10a16 0x7400885550662) (w 0x223c612879c803f 0xa9c519402785ae 0x1ddc13784a51952 0x124424683390f02))))))) (q (q (q (q (q (q (w 0x181c4888c9b08fe 0x17dc285879d0ab6 0x3fc2b1403b8b82 0xf5c2f180270076) (w 0x854198855502a6 0x74260843d013e 0x1dc008810d0b26 0x4600f879b0676)) (q (w 0x7619d84550f32 0xd0a00fc4a510b1 0x32c1734027889e 0xbc41f786d70842) (w 0x1aec2fd403b919a 0xc54246847f034e 0x22ec569812506ee 0x132203bc6070546))) (q (q (w 0x17c44da40938942 0x2a62f58af4814f 0x32643b86910491 0x244207fc3a30ac1) (w 0x70c66541158402 0xd44134153948a 0xc8457e403591ce 0x1cac2c0852282c3)) (q (w 0x110c4cd419d8dd2 0x4031876a834b 0x69e60a8763059a 0x110c3d5888914a1) (w 0x69c42481a48363 0x17c1b641a58996 0x18743cf833d001a 0x110c13183cb0692)))) (q (q (q (w 0x141c1b941a78042 0x69c006805f06da 0x10dc30e800b0f3e 0x15ac13183490796) (w 0x110c0d280e50472 0xa4431d8a068017 0x75c005c00b0c6e 0xbdc4f9879880bf)) (q (w 0x1ffa0d3c05f0016 0x99400081b5158a 0x39411c80630f22 0x69c02f800b034a) (w 0x1e6400387968017 0x696010879080bf 0x69e172865f11cd 0x6d6534866701a9))) (q (q (w 0x1d6c2bd84ab0755 0xa743948114846b 0x110c1a141158c4e 0x153c1f181ba8477) (w 0x98e244894c8493 0x1e12143caa10f69 0x1faa0b6c16d0a02 0x1eda14ec7df020a)) (q (w 0xee2172c00b052a 0x35c3cb42e78f5e 0x35c00742f7801e 0xcc654d8a4c85f7) (w 0x1e2a19ccc270f25 0x2cc3dd433b84be 0x20e42e389a48687 0x56c6374349897e))))) (q (q (q (q (w 0x32c2988533067e 0x91c19f849e869b 0xd3404882d7140a 0xd362f985830196) (w 0x1aca00cc2770031 0xc4418a82db03de 0x25ca1bec17b1902 0x8b45ce8383875a)) (q (w 0x714396422d8b56 0xc5401783110962 0xeae15080ef01d2 0x120c1dec4930721) (w 0x1e743cd80251176 0xf7404143cb8f26 0xf9447483848107 0x11e432b43d39646))) (q (q (w 0x207c39c819903b6 0x1f41ee80b90216 0x19aa03ec4c1001a 0x1f4040806b0e72) (w 0x2bc3ac406b810a 0x20623e878e80fb 0x21603e81170ee1 0x12d425d80830709)) (q (w 0xbfc0ef81e10ca6 0x1e3a041c1791602 0x12e43c880250172 0x223c03482ff0226) (w 0x24ec3cc866b0df6 0x1bec08980830c22 0x20e03e8215010a 0x1a408780fb0cd5)))) (q (q (q (w 0x3444782fd0596 0x1e4420083d280d3 0x1ac2a1878f0072 0x12401f80450f32) (w 0x20c03482531276 0x44c10a86fb0f2e 0x1e4c042807d0bee 0x138a01fc07d024a)) (q (w 0x2d941c284bb07a2 0x38c04c809b171a 0x202022c987001e 0x10c01e893b00d6) (w 0x1e6201ec791008a 0x1e5c01e85431276 0xfc3c986fb0e06 0x44c03e80e5024a))) (q (q (w 0xf603e81170ee2 0x1dc401fc1170eb1 0x1165d187928087 0x1e3a034c4b903b9) (w 0x1a43c8802513b6 0xf400386fb0f32 0xf602280430eb2 0xf2034cba10f25)) (q (w 0xe3c4ff403d815e 0x212c011406b8aba 0x1914406857d0af6 0x56449740238c0e) (w 0xb6c61786ad14ca 0x1ac01182e10612 0x181c08b81650cea 0x32541de40238a86)))))) (q (q (q (q (q (w 0x27c3cb40819222 0x1e64041c54311e2 0x127411d40859276 0x2660128791101a) (w 0xb540b9834f0e8d 0xe142bc879700da 0x12742598643172a 0x156c1cf84430476)) (q (w 0xb6c64d827f0192 0xf9404c82e1060e 0x19d401287910df6 0x452036c8110c0e) (w 0x1e8404083cb0afa 0x1e743038621137e 0x263c5bf4081804a 0x1340ad84430e6a))) (q (q (w 0x2b540d5818f0312 0xb6c45d8c9b0926 0xb5c17083070612 0x1e5404f87970102) (w 0x854012879100da 0x1e7404280431746 0x11449d8799007a 0x1e52036c07d015e)) (q (w 0xdec24b40818b26 0x3304359870f05e2 0xe4c04080230cea 0xc1c16d88bb1936) (w 0x8e3c7860705c2 0x8c406849d004d 0x1b43c787370f22 0xfc02180451746)))) (q (q (q (w 0xf403e879d0df6 0x8e057893b0f32 0x19ac25984b70e9d 0xb3c32e8791004f) (w 0x1f437d80230f36 0x24ec02280430f32 0x843c74023815e 0xc84528836e807b)) (q (w 0x10241678b8717a6 0x2343c788f70ee2 0x1d0400883e30aaa 0x13c02880530d06) (w 0x159407780e9009a 0x19743c884fd0562 0xb3c01384808023 0x8da013c65d0f22))) (q (q (w 0x300419e802b0052 0x6c41b9836d0aaa 0x13f402683df0886 0xc8403089428053) (w 0x1eac2048107070a 0xf7c221808d0112 0xa421b86830522 0x3bc060804f00a2)) (q (w 0x19743c8878f01d2 0x1e4c01080270ee2 0x8c10a82390022 0x24ec3cc865d0f22) (w 0x155444e40118f36 0x12f447c402787be 0x223c50088610053 0xae27e81e315ce))))) (q (q (q (q (w 0xfe3db80011121 0x10e28180931465 0xb02026c2f30bc9 0x113c4cb404f816e) (w 0x1b629485d080c3 0x2a203ec44b0771 0xb4443d40818baa 0x22619a8374810b)) (q (w 0x252049c0211655 0x71c0a94095812e 0x26615181fc812f 0x8d204dc60706ed) (w 0x13ac01840a98682 0x2de106861e8063 0x1f0a05cc55b1069 0x257a064c7c90166))) (q (q (w 0x1960c7818b00ca 0x1cca071c13d0095 0x8b207dc2a310aa 0x90c123820d039a) (w 0xe8c2338510820f 0xea401d410b89b6 0x2efc486838d019e 0x12945a8862504de)) (q (w 0x19d4083403b8c0e 0x41e30382df173a 0x8a208ac44f12fd 0x8da075c0eb0026) (w 0x144c1d541538a52 0x199a0b9c1170542 0x99c3e5417991ae 0x23a0ccc0070ed2)))) (q (q (q (w 0x1114583408f8912 0x1db400087608363 0x77614a875c839b 0x10f450888250821) (w 0x3e456741e187ea 0x173453a40f99632 0x253c52141fd8266 0x1b3450e85790b5e)) (q (w 0x105c0ab422d82c6 0xcb42aa88c682af 0x8ee64b8a7a846b 0x1082121c54511b5) (w 0x2a52129c423074e 0x9fe0f789b10256 0x20ec55c8cd10959 0x181c27589910c8a))) (q (q (w 0x184c2b586308583 0x162c1ea42cb89fa 0x2b9c165852f070a 0x52c2458932859f) (w 0xf541c242d18f2a 0x6fc1cc85a085c3 0x58c4a541bf8ade 0x14ec0ef807085e3)) (q (w 0xf3c2238be906ae 0x1682038c4b706aa 0x77e2ca82d30406 0x1f0c00582950f69) (w 0x2c7444c800e85a7 0xc2625c8b1685ff 0x107a0ecc1d90405 0x160c4ef82039216)))))))) (q (q (q (q (q (q (q (w 0x20045ac8780865b 0xd5625a84e28683 0xf6c1abc56f0b41 0xd5438d84e486df) (w 0x186227806107be 0x21742e185c90c9d 0x2c8c32984b5070a 0xdd644a87c286ab)) (q (w 0xdde3da80390f6d 0xba21bdc3210815 0x4dc3a042e9946a 0xe3e0128790826f) (w 0xe662fa84b915e9 0x10520eec1dd0ed9 0x19a1d3c2071756 0xe1431b84bd0ada))) (q (q (w 0x19e5048a2715ce 0x9b62ff823904d9 0x26218dc31b01d1 0x1e4204ccc3115aa) (w 0x18543cd43a98072 0xeae14882a3149a 0x143a03cc0790505 0xad2141c55b06f6)) (q (w 0x1ab21bdc48912a2 0x934023431b8636 0xcb441c8ae4808f 0x9f425c89a50b8e) (w 0xf541a48384849b 0xb2c170427d8b06 0xcb63cd82e195ce 0x75c3cd43498b06)))) (q (q (q (w 0xee60d6879083af 0x10c42e4833f0459 0x2b1406085f50866 0xef63058256845b) (w 0x8c3c543cb8536 0x91410682ec879f 0x15cc0c643d1848e 0xca2066c23f019a)) (q (w 0x82c2048c47090e 0xe00183ed11ae 0x8fe0a4867712b5 0x1e6a194c3290811) (w 0x2ee43fd43d3964a 0x1dc21ebc54513c2 0x1e6c1eec78b00ce 0x47c18a43f78f22))) (q (q (w 0x1e5a150c2a10f26 0xa841fb43f99766 0xa442a642a1949a 0xfdc3cd811f062a) (w 0xa861508a4d0f26 0x7c631e80af03e1 0xac4200cadf0f35 0x7c652681f10813)) (q (w 0x7c43f982cf0055 0x18f452687910a92 0x2b7c16883dc8057 0xae01587930f36) (w 0x293415081f18f22 0xb465d987ec8543 0x1a21eecbb30f75 0xa82034c113189e))))) (q (q (q (q (w 0x1ef2206c793190e 0x2bc3b443dd87ba 0x7f43b3440f8a86 0x1514207809f03fb) (w 0x1ee153807a881f 0x27dc64a80130741 0x7244238189031a 0x7ec26a89e30746)) (q (w 0x1e2c01184db160a 0x106c244863d14de 0x1e5a1d0c2a1081a 0x15141ee840f09fe) (w 0x103420d83a10a86 0x1e2c04183a88743 0x20e3c9840d0742 0x169c0a28cd105d1))) (q (q (w 0xc7a1d0c62d0206 0xc7e57181011282 0x3344206c5ad0569 0xf2c1d082ad05d2) (w 0x2ecc3e442e98912 0xadc3ae43a182e2 0x7240b5440f8f66 0x5ae0a588db031e)) (q (w 0x2f8413182ad0401 0x1c6424482e902d6 0xbac36a86a30da6 0x5ae150863d0106) (w 0x15140c7c3a10f2d 0x1e2c0b5853d0a86 0xee404189ef0106 0x1b6c00140838f26)))) (q (q (q (w 0x6240a2821d10de 0x2fc45628163005e 0x2ee43cd40038f4e 0xb5c001879702d7) (w 0xc6a0e4c41b0106 0xb640e481250dda 0xf5a0e4c08305ba 0x280a150c54307f2)) (q (w 0xba65008ae70596 0xa840e482eb8f36 0x216c1ad41c985ae 0x81c1bc808f12a6) (w 0x87434a408f8546 0xa841538ba88543 0x2fc40b181890026 0x122427689528637))) (q (q (w 0x135407f84da86b7 0x1c841ad830703f6 0xb7416c821d0d66 0x1b2c3ca40ff8912) (w 0x6ac0c4815b0f2e 0xc6c07f82a70c5e 0xb740e4808f0912 0xa020d5c08305b2)) (q (w 0x13ac4d781471962 0x8760b184c714aa 0x136c1d18b0b10ed 0xb641bd830709aa) (w 0x1ec29c848905ba 0x20c0e484890356 0x3fc153837a80f7 0x72403d80ff8a8a)))))) (q (q (q (q (q (w 0x514566407b8106 0xb641038ac50006 0x58c0c4801305ba 0xa82001cbf10a86) (w 0xb7416c86a9144a 0x47c2c3877a8357 0x6a40a383150fc6 0x62400980030356)) (q (w 0x1e6c2a18bf102c6 0xb5c31e8a4d07a6 0xea2001c07b0106 0x20c00180ff00f6) (w 0x1ee54286688007 0x29343c882eb0106 0x12241d340ff85ae 0x122410082628357))) (q (q (w 0x54434d87290393 0x8061bd86930312 0xbb2140c6770815 0x16ac30584fb09ee) (w 0x122431689530c5e 0x122449882628543 0x80415086930312 0x6ae24482810356)) (q (w 0x8061bd81af04c5 0x9e420541ab8356 0x6ac2a2848904c6 0x199439081c884c7) (w 0x5c00a81868393 0x98c0e4815d0816 0x1514244837b04ee 0x20c31e82010356)))) (q (q (q (w 0x2b52001c0ff0006 0x56316862b0926 0xc24001c0030f25 0x5c1c78002802f) (w 0x109c2a782028007 0x5e1ef85830202 0x196a041c3090f21 0x93432889e10b6e)) (q (w 0x14f459185f50972 0x3fc00b813881ff 0x47c1fb40178a86 0xf3a07fc7930626) (w 0xc3c07f81398546 0x3fe01c80030626 0x15ac3c68b390c6d 0x280457384bd070a))) (q (q (w 0x1e320c3c5f50f36 0x52c13c41ab81fe 0x8fc499840b129a 0x6ac3c989f90912) (w 0xba207fc0ff030e 0x61e3cd8bb91722 0x2a7c15a41ab8006 0x27a43cb420182c6)) (q (w 0xccc06082018402 0x6ac2fa84890502 0x2ef2101c0ff0006 0x91c2bc833f0182) (w 0x17d40b182f114c6 0x160c0488a74847f 0xc101823f0fde 0x304034409181fe))))) (q (q (q (q (w 0x2d54140886d0666 0x11418782a30912 0x6ac3c980458626 0x186a034c0ff0006) (w 0x122447383cb11ae 0x186432682b08357 0x1da42c485b70b8e 0x1f2c15b86530ca2)) (q (w 0x146c01942038bea 0x58c1788a63074a 0xc7c3c640338072 0x134c08980330f2e) (w 0x18f4244828109aa 0xe141c3849d0006 0x2443c984bd097e 0xc07f8069030e))) (q (q (w 0x1e2c0338b548067 0xc18987930f36 0x18f4177878c80cf 0x19e019806700d3) (w 0x1a41898139061d 0x19e019800300ce 0x26942bc82f10f2d 0x1d3a048c6130e3e)) (q (w 0x2465738091097a 0x3fe3658853120d 0x1e6a09cc5f50401 0xc3c1488091008a) (w 0x1163c980670006 0x2e442c188d30f35 0x15e417842018bea 0x19cc3cd87cb0e3e)))) (q (q (q (w 0x8041a484090c7a 0xb543cb42018072 0xcb463188e702b6 0x4e4100c2010c96) (w 0xd5a09cc0c10006 0xe1417a89b30786 0x12f4325878d09a6 0xccc09c849d097e)) (q (w 0xc10084890502 0x11403380330bea 0xce01c87910f26 0x1e6c3c880910f15) (w 0xa44153829f0046 0xe40018313061e 0xe40f840458066 0x1224156810280cf))) (q (q (w 0x1e4c4f7814500ce 0x1e32048c033008a 0x8040c3410385ea 0x18a209cc0390f22) (w 0x80a0c3c62d035e 0x1e5a0f8c79114be 0x9040b181030202 0x12240c385ab0c0a)) (q (w 0xcc0d080030272 0xce3c98091008a 0x20a022c0230625 0xf5a019c0330072) (w 0x64401940839766 0x29d42dc8adc8123 0x151429e8bb30ff6 0x27c27f81fc8207))))))) (q (q (q (q (q (q (w 0x2441688103190e 0x15142a1841b07ba 0xeac18741a18066 0x7f601985450006) (w 0x6840fe80450f15 0x63c1ee40458006 0x63e2a285430a7a 0x1e442a181ad0fdd)) (q (w 0xeec05d41a1831e 0x291c53686890202 0x1f1a05dc7b30f76 0x14f405d81710cb2) (w 0x3fc3dd40bb949a 0x5c60b8878c8203 0x151429e80bb0202 0x2ee0d0818f0f22))) (q (q (w 0x2b52022c033008a 0x16c40c7c835183e 0x5d412081c10b56 0x8e4365885302b6) (w 0x1e6c6048489054e 0x23c4365825102b6 0xc18782910322 0x11401987930a8a)) (q (w 0xc0bf88e68383 0x9f20bfc0450066 0x7f62c183230ace 0x1f2415882b70ecd) (w 0x151429e841b03fa 0x1d0c05c824083fb 0x1e54365852b02b6 0x293419884890642)))) (q (q (q (w 0x2440bf81fd0f22 0x11411c87930382 0xe01985450006 0x160c08083df0479) (w 0x5c2a2853d0122 0x1f8a022c0030066 0x24412680b981fe 0x9400b80450472)) (q (w 0xcc29e85450006 0x335401c83f68007 0x262019c793002f 0x7ac279892b0926) (w 0xce001803303de 0xa445ba404585d6 0x18f43df82510b4a 0x78c3cd409189e6))) (q (q (w 0x11416b8091111e 0xf22019c0330f26 0x1c841ad830b03f6 0x29bc35886650e02) (w 0x7bc3c980458912 0xc0f984f303d6 0x288c0e440338066 0x24624481cb0006)) (q (w 0x71c0e1840d0a49 0x1e0409a87ca8203 0x2f8414881010ea2 0xc0f4809103da) (w 0x27bc034c0691816 0x1e4c019802b09e6 0xe1432580788067 0xba427e82cb05c2))))) (q (q (q (q (w 0x5c03cc79b15ce 0xcc27885f50f26 0xf3c1e440178606 0xde440889b10e02) (w 0x7cc244804514de 0x1e4c048c1ef03d6 0x1a200bc003002e 0x1a72034c48918ba)) (q (w 0xe403481018562 0xcc00b802b0f26 0x2b5c24e841c802f 0x5c3c8402b99aa) (w 0x11440040178072 0x7bc3a883e3188a 0x6843f781f303d6 0x14f42a1854513c2))) (q (q (w 0x5e00181e9002e 0x2c4a019c2cf04a1 0x1e2034c6670186 0x17d420084f115da) (w 0x1e600b83a90606 0xb5c175807b002d 0x1e43c880170272 0xbb203cc7930072)) (q (w 0xf2c0d581c5011e 0x1ee2448a230f4e 0x114408821d0f2d 0x122451181f303d6) (w 0x63a047c63d0006 0x4d62d585b1041a 0x9041768a370779 0x288c0b18c07026a)))) (q (q (q (w 0x204410e41358912 0x23c3cb8c07026a 0x1e43c980030c7a 0x7ac0224017802e) (w 0x1162448a2303e6 0x2b7200bc191002d 0xe5c1c240798bba 0xc0f48ae707aa)) (q (w 0x23e00b879b0b06 0xac0f282490109 0xf4c3cd874b111e 0x7a40f9808f06ee) (w 0x5c2c185170006 0xae03387930072 0x21ac2b5830b0425 0xf5416b849d070a))) (q (q (w 0x2b9c5dc82e10e3e 0x1e6c033c58303d2 0x1e4401580170006 0xb5c0b540858072) (w 0xac00b80850272 0x269c1c2402b8f26 0x2bc2042c5b70c32 0x12f426983850786)) (q (w 0x15a41ca408f893a 0x186448f8085070a 0x23c3c5859114be 0x160c244854708e6) (w 0x21600181e9002e 0x1e44042817101fd 0xe4001802b0122 0x952042c0170a8e)))))) (q (q (q (q (q (w 0x404042802b0912 0xe40018091010a 0xc2c1bd40858056 0x1ac440887010792) (w 0x7cc0f5804514de 0x7c2048c4891446 0xc8c047855b128e 0x7a42a3847301fe)) (q (w 0x122400b85830a2e 0x1ec04887910472 0xc01580850c7a 0x1734023408f8072) (w 0xb5453a834f0896 0x11e2c1875f0a9e 0x11c536854f04f9 0x2443c8808f0562))) (q (q (w 0xc31e808500f6 0x1e4c0158039002e 0x11e2eb86ac8057 0x151428b810307b9) (w 0x1e6c03c87e280f7 0x151429e807b0f6e 0x2ecc03387fa80f3 0x145c05c83d280cf)) (q (w 0xb5c47381fc80f7 0x8e403d808300ce 0x151400b8a4d00f2 0x19e001802b0306) (w 0x11203cc3e31329 0x19c001802b0a8a 0x28da03dc02b0176 0xee2041c8e7038a)))) (q (q (q (w 0x1141bd808303fa 0x122403d82391446 0x151400b863d00ce 0x1e4c001802b0306) (w 0x943c883090007 0x3ea001c78f0006 0x128c5d7401783d6 0x1ab406682230de2)) (q (w 0xf1c14b82dd0256 0x210c0f98979167a 0x34400b402b824e 0x42a00bc12515d2) (w 0x1161548a9d0922 0x1db2033c6330f71 0x11203dc7851622 0x222c5284045823e))) (q (q (w 0x10f458c80f90762 0x2d0c1b0842e8107 0x1ee03d87f2810b 0x1e2a047c22d0681) (w 0x8b4400409195da 0x23c03340b98f7e 0x20c0018b150172 0x296400e842f13c2)) (q (w 0xc1fa85f5087a 0x1dfc18c877680cf 0x2e618c8766811f 0x2c32047c3b5011d) (w 0x1ec04786e10b6e 0x310c060800f0106 0x745308b43085e 0x17d40338977087a))))) (q (q (q (q (w 0x1e4c0018b1507ea 0x17d421e808480cf 0x84001806707ea 0x2afc00140678006) (w 0x12fc25e83850f36 0x2d4c3b6407b80ce 0xc059859c810b 0xd3c363408f80f6)) (q (w 0x52c248839c8177 0x100c04780c90eee 0x12f41c28441045e 0x1ec0018067097e) (w 0x21400e80b8811f 0x19c25f84bd070a 0x23e047875f0006 0x1dfa05cc8af0f29))) (q (q (w 0x2e41578623150a 0x1ec059822f04b6 0xe140478441157e 0xc03384bf097a) (w 0x1d5c02781e0811f 0x2a14457875d055e 0x10f4042801d0ece 0x12f41c2808f0656)) (q (w 0x13e0018067097e 0x21621e832b0b75 0xe1400183f5009e 0x13e03384bf097a) (w 0x28b43bf86b513d9 0x20c03d83b508fe 0x3a44d680c1086a 0x17d426a84d90766)))) (q (q (q (w 0x13c1c3849d07ea 0x12fc25e8385087a 0xda203dc00300ce 0x20c0e785e707b2) (w 0x1dc43a0843d0656 0xe142fa81190246 0x212041c4bf097a 0xfd4027808300f6)) (q (w 0x12fc25e83850006 0x19c25c879300ce 0x18ea033c79d009f 0x282a03dc8730e2a) (w 0x96c3c640198032 0x21666a87708107 0xb7c43580351761 0x1ea4114408f949e))) (q (q (w 0x71c4b940b9844e 0x20a40148080819b 0x13c404a402995ce 0x179c4584081870a) (w 0x10f450b881501f2 0x23ac3ca409587ea 0x9641d983210f2e 0x12243cc878f000e)) (q (w 0x3e64fa879a81a3 0x243a068c0d10f32 0x2acc3c540fb8aa6 0x40638b8ae481ff) (w 0x29da081c1b1179a 0x3443c9410b8892 0xa8c1638758823f 0x6c438b8385049e))))))))) (q (q (q (q (q (q (q (q (w 0x47c4fa879b088a 0x202081c11f0206 0x2f459983b30656 0x2a6458785d906b2) (w 0x1c1fa8259087e 0x3e2040c78f0bde 0xdba05ec77d092a 0x185c0cf859503fe)) (q (w 0x222431885a303be 0x6c41c2856b07b6 0x7e401485d5000e 0x2f4181879b0053) (w 0xa8c15c8960823f 0x271c0804123892a 0x40622284b909ba 0x20405e8123023d))) (q (q (w 0x1fb2040c10301a2 0x1c3f788eb01f6 0x3ee3ea82590642 0xcea08fc3030051) (w 0x139c089831105be 0x6c438b838507b6 0x3ec08f8723089a 0xc8419b85a8823f)) (q (w 0x232412c84b70966 0x1c08f87df1006 0x2e7a07dc0fb0202 0xe143cd83db092a) (w 0xc0c0d887170052 0x20407d80bd089a 0x86c3cc80d10206 0x1f1c24487ce8053)))) (q (q (q (w 0x42a05ec7c30103 0xab42ed40d18bde 0x40e4c487de81f7 0x1ab2014c0290f31) (w 0x9e2085c29b055a 0x102c31485b1182e 0x1a8208fc927080e 0x1c2091c443086e)) (q (w 0x16c0ab40718b0a 0x49e2aa82350ce2 0x4cc23885cd1611 0xd3c2fc844b01b6) (w 0xb141e68aac8257 0x632099c54f06fe 0x1e6a04bc15f012e 0x86c3cc413583ce))) (q (q (w 0x55e4b780f88273 0x4e20b5c0210f25 0xa63cc802902ae 0x243c4fa81350271) (w 0x9a209ac7990ab2 0x4e62ac8063036e 0xa409c81350f25 0x117c40040298f32)) (q (w 0x1e7407f8796826b 0x3fe215800704be 0x1e6c3ca814b0449 0x97c3c6878b040e) (w 0x99c4fa80ff06be 0xa63cc8029089a 0x12a440681d10095 0x32c103869881ff))))) (q (q (q (q (w 0x55e0a580988273 0x2fa20b8c58f15dd 0x4ec22989970e72 0x1db413387ce8277) (w 0x3ac11186dc82ff 0x56410380cb121a 0xd0c3ae40eb894a 0x63e01487908307)) (q (w 0x6863ef81ad0fe9 0x116c3eb835f0fbd 0x7c5978b8a8357 0x1b14526401f894a) (w 0x6de00e87fc8363 0x3943cc806304d1 0x1e343cc825d0383 0x71604d87328387))) (q (q (w 0x1e3c3cc80a70381 0x6c42ab8794838f 0x71c52682a3115e 0x1e640e085f1031e) (w 0x1e64446818f8386 0x7060c787588363 0x9a20e1c33b0f31 0x63c3b686e70be2)) (q (w 0x29aa0e3c79900c6 0x72646e85bf1332 0x5fc06485590c06 0x21043cc80630332) (w 0x23440db417f831e 0x1b9a0ccc0290f22 0x5fc02f81990392 0x1e6c0e387990bb2)))) (q (q (q (w 0x17c0e181c680bf 0x1d7c559876e80bf 0x63c3cc80070ed2 0x5fc54280c882ff) (w 0x200a064c79900c6 0x4d63cc8007026a 0x4d45598a6b036d 0x32631080c90546)) (q (w 0x60a0bfc0631125 0xa8c0e088af04be 0x1e6402f80c902fe 0x1e642ec8b37031e) (w 0x17e3c7818f1082 0x3c444285c31369 0x11443cd81c7179e 0x6da064c7990f26))) (q (q (w 0x4d40b182071182 0x6c41518a6b0c42 0x176459b805f0192 0x1e6402f879308a2) (w 0xcec053875c80bf 0x1e3c3cc818f00be 0x17c0d981b080bf 0x1e641c080290f22)) (q (w 0x19fc2694029831e 0x1041ae405f89aa 0xbcc400404186d6 0x32617287c4814f) (w 0x23e33d80c3011d 0x1f72023cc31008d 0x3243f440f185a6 0x2c14a87c08193)))))) (q (q (q (q (q (w 0x20341c189be826b 0x2c3b6417f8096 0x19c014418383ba 0x6660338790831f) (w 0x6c63db804f0f81 0x6ce401804f0fc9 0x6de404804f0fd1 0x706156855f1935)) (q (w 0x4f609e8c3102fd 0x1f120e1c0770f25 0x1a9a0e3c7d1009e 0x7264f8889b0de6) (w 0x6a631d81a910e5 0x90a0e5c24b001d 0x181c0148a450326 0x82414c82268327))) (q (q (w 0x32606487e083bb 0x32402781350fe9 0x13c3f14135836e 0x143c641b78ffa) (w 0x78631e81df8f16 0x39c43b8a8d175d 0x78e136802881cf 0xd940ad89ab0f29)) (q (w 0x29e0de80a683cf 0x89c3e5829114f1 0x21cc3fb8149011e 0x81c20d81b3150a) (w 0x50c04541498052 0x81c60b808e8117 0x33c5058ca2811f 0x30424e8b1103ce)))) (q (q (q (w 0x81c37f8a5902d6 0x30c28a416b949e 0x81c60b81dd1622 0x274438541bd8ba6) (w 0x282c06080c3019e 0x6f404587d703a6 0x2a1443985d3044e 0x305c527834f0bf2)) (q (w 0x1fb20b5c16b040e 0x2a1404587c90016 0x23c0a4816b10e6 0x77a045c1a9031e) (w 0x126a047c029009e 0x13641c584d50652 0x32242d9860d0c7e 0x23462381850df2))) (q (q (w 0xbc0da820b107a 0x29a40b980e901de 0x35438786e306fa 0x236045808f024a) (w 0x26dc049807f09cd 0x1cfc22183e10a9e 0x28aa03fc34f0efa 0x1e4c3a0844307be)) (q (w 0x2340b9812100fe 0x1fe0458797011e 0x6c402780050fa1 0x9ca002c0290836) (w 0x1fc002808d8606 0x1e6c04580290bfe 0x163cd8029014e 0x31c06182851259))))) (q (q (q (q (w 0x2c4408c81dd0352 0x1ec05c81c880ff 0x53c03f82070c76 0x14fc275816910e6) (w 0x22e014820702ce 0xa40cc84030f2a 0x24e002808f003a 0x1dfc11089cf09a1)) (q (w 0x218c53c851d0b66 0x643078c09006a 0x6a403d80b90522 0x1fc3bc82270eee) (w 0xd6002820702ce 0x1342053c2c911f5 0x33c4318a8f090e 0x2e40e989d50c1e))) (q (q (w 0x18ec439822100f6 0x29c275808b02d2 0x1fc049803503c6 0xd6002820702ce) (w 0x2e400c851911cd 0x1fc01a863b0352 0x664002820702ce 0x19743c8808f0052)) (q (w 0x17fc04640198052 0x660148019006b 0x324012800101e1 0xc5c0f0407b85f2) (w 0x4d40e3407f8052 0xa403d841b00fe 0xa40028019006a 0x332c32140058f36)))) (q (q (q (w 0x38a00cc57d02be 0xc3ef40359862 0xe34075803480f7 0x9bc2528077101a) (w 0x123443e40358c0e 0x22e00e879480ff 0x1dd2046c01b0f15 0x3042047c01b1792)) (q (w 0xc3ce40938e72 0x8ac04d8156814f 0xa8c495849301f6 0x6c3c640b98f1e) (w 0x2e43c580290187 0x177a05cc005034a 0x11e439804702fa 0x3ec05c87a7034e))) (q (q (w 0x11a05cc0050c0e 0x11e07d87a7149e 0x20f4032821f0215 0x52c2a28193115e) (w 0x743c989ad0f2a 0x1960148c310386 0x23ac236889b1271 0x19bc0bf804b1952)) (q (w 0x181c0a581930382 0x122407d811e8097 0x1e4c03b804b0f1e 0x11c05c800500ca) (w 0x15741604047800a 0x1b64337817f01fe 0x151418c81930382 0x712025c0290296))))))) (q (q (q (q (q (q (w 0x6c3e440658546 0x26200dc01d0f76 0x2b4c04d839301f6 0x12c00d82a31176) (w 0x6e4e580290c0e 0x12e66b80fb00c9 0x11c00d832f0051 0xd409e401b800a)) (q (w 0x272c025879304de 0x6e00280470036 0x1e3201ac0290332 0x9403d8139011e) (w 0x22bc4ec82ad0052 0x1ec045814b0632 0x6c01a8029004a 0x5c3f64047800a))) (q (q (w 0x1418c801d0546 0x1e3400bc047006a 0x1e4c4d687408097 0x1dc402582ef1592) (w 0x22bc14882ad0272 0x6c002814b13b2 0x1e5400b8047006a 0xc0d04005803a)) (q (w 0xd402380050052 0xf141d740058036 0x134c55c82930252 0x1a3c3588a8d09aa) (w 0x143ac40178cca 0x6e52681cc800b 0xa2201ac1db0b29 0x11e4448be30522)))) (q (q (q (w 0x1e6a025c0830009 0x17fc13540658cba 0x2841d840778052 0x25dc262847518ae) (w 0xa40278a11116a 0x36c1fa8b3315f2 0x20e03b85fd000a 0x11c4045c3b705cd)) (q (w 0x16455a8351158e 0x17f4014804f0012 0x39a047c00501b6 0x25e41c58099853e) (w 0x65204dc17b0e82 0x1d603a878f19aa 0x16c07981130136 0x119423a80a1001e))) (q (q (w 0x2ccc24e84c50d7a 0x36c2fe804f155e 0x20c0478029000a 0xc043ca409b80ee) (w 0x25e416d80890132 0x1e5c3a089fd167a 0x44c03a817b0f1e 0xff4409800f01e6)) (q (w 0x23c04d83e707f6 0x20c03b800501b6 0x164563808a80eb 0xec4007843108e2) (w 0x13c00280a3015a 0x2143c740898052 0x36c2fe80750112 0x1d60418077000a))))) (q (q (q (q (w 0x14014804f0255 0x1e4c3c6807700ea 0x1d6002844b031e 0x20e03a84850009) (w 0x46c35f8c030e81 0x1403a84470ee2 0x1203ac78d0106 0x17e43cb408380b2)) (q (w 0x10c41b983b708e2 0x150c29e804f06a2 0x20c00280d90052 0xdc419a8794810b) (w 0x1402d82f68113 0xbea045c0290a86 0x2ca417d405b80b6 0x2660c88028811f))) (q (q (w 0x24641b983b708e1 0x2140458099069e 0x14f4014804f000a 0x14f40418886810b) (w 0x23c09389e08107 0x14f402781230106 0x1406d85fd0052 0x1406d85fd010a)) (q (w 0x14225807700ea 0x156c0dc850c80eb 0xa44488810f00de 0x30c407d873300e6) (w 0xb2453c406f9572 0x1d4098806f0f36 0x642aa8aab005a 0xd4406c8431093a)))) (q (q (q (w 0x5b2037c0050896 0x1de19c84d715c2 0x1dc033806f0f2d 0x2cc24e8ac71056) (w 0x17042da83c31556 0xedc262847508e2 0x13c02c855506e6 0xd4406c84310052)) (q (w 0x1be3c980050896 0x3ec16b89050e65 0x165c593879b101a 0x2a9c19e836d0b32) (w 0x1d409885ed0162 0x2b1c02c802d0012 0xd4406c8431093a 0xa402780050896))) (q (q (w 0x2f043cd407780de 0x11b445582ab0ab6 0x2bb43dd87750296 0xb43c98af90b6a) (w 0x127400c806f1056 0x112c1a880d90862 0x1e940b6402d800a 0xf0c2cb847109ae)) (q (w 0x2fc1b6807d0226 0x1dc0168aa7067a 0x343c980750032 0x2b1c24e80590012) (w 0x112c1a880d90862 0x1bc014804f000a 0x6dc54281b0801b 0x1bc014841b001a)))))) (q (q (q (q (q (w 0xb0c00b400d8f2e 0x19045cd879b09a6 0x1b3407a8ca912b2 0xdc34685a709d2) (w 0x65c359878f02d2 0xb8c0a181450bc2 0x2b140b18c630316 0xc0c00280e5040e)) (q (w 0x2d6a00bc09700ea 0x3c04380170146 0x1e2c56280c11196 0x112c03a80fd0262) (w 0x5e2aa80050166 0x1dc43d3853511ed 0x1407281630f1e 0x1405980170f16))) (q (q (w 0x106c0cc80910836 0x1e4c00687970052 0x1f423b833c801b 0x2adc2388ac7077e) (w 0x112c00480d90346 0x3da004c34f0bf2 0x56c3ca85370296 0xc8419a80c106ca)) (q (w 0x153c099837108e2 0x3c62b834f0bf2 0x112c004805b01ae 0x1e2c0028029009e) (w 0x1403a8c15001a 0x1412d8074801b 0xa40c8800d801a 0x3c02d8088802f)))) (q (q (q (w 0x5c06b834f0012 0x14f4002844b009e 0x1384014800d0a8a 0x1e42006c075000a) (w 0x5e0068029152e 0x1e4200ccb510f19 0x2cc002400d801a 0x17cc4d4402d8f2a)) (q (w 0xb201bc79d0f2e 0x2cc3ca404f950a 0x13e027878a80b3 0xa402781110019) (w 0x5c18c802c809f 0x5c025804e802f 0xa400680390f1e 0x142a28058802f))) (q (q (w 0x1e3c002c0170052 0x3200bc00d035a 0x1400b8793065e 0x127453d40058052) (w 0xb7c0b1823a801b 0xa6002846e802f 0xafc5b0402d8f32 0x14186404b800a)) (q (w 0x8140a18152809f 0x25cc0ae88c10312 0x1e841488297019a 0x181c4df8c7b0cda) (w 0xea02cc00505be 0x2ba01dc0cb003e 0x1be3ac805b800a 0x1408640758f16))))) (q (q (q (q (w 0x1b203ec78d00ef 0x32c64c406d800a 0x216002893a8107 0x2032043c2831221) (w 0x3a006c2df001a 0x13bc06b81550012 0x1e5a004c0050aaa 0x240cc844b002e)) (q (w 0x1bba007c78b0996 0x4241a280d30d0e 0x91c2bd851b041e 0x58c49f8c8b1182) (w 0x3c3cc408985be 0x22e0018798801f 0x1d643c8800f003a 0x1f0c05e8086801f))) (q (q (w 0x1dba043c4cb003a 0x23e00281c7056e 0x28c452b811d15a9 0x50c0c48c09180e) (w 0x58c4888087035e 0x1f2c05e82570a86 0x13cc15b80090f86 0x742aa80030996)) (q (w 0x1e6c3ac80050c0e 0x2600e8003011e 0x1d7a043c00510cd 0x140048087085a) (w 0x1f12004c005081e 0x240028763056e 0xadc3e64009801e 0x3c004808f8ed6)))) (q (q (q (w 0x1c9437b4009800a 0x24616f8c7b001f 0x15540488543001d 0x3e5a8879b05be) (w 0x1ed401f82871059 0x3e20d801d001e 0xc00781ad0fbd 0x3e3cc8009003a)) (q (w 0x101448881610f95 0x1f441ba852b0a86 0x20452683e90006 0xadc22c84cb0f86) (w 0xfe002801d0836 0x101448881610ed1 0x12241f4852b0a86 0xc3b780390036))) (q (q (w 0xfc002801d0ec2 0x3c047800f0012 0x743c74009800a 0xc46787de801f) (w 0x20b42bf81028037 0x6e001801b020a 0x6c3da82bb0f81 0x140c629401b8006)) (q (w 0x9fc13d88e102c6 0xb7c45f83111362 0x1a40cc872f024a 0x6c092881714d2) (w 0x6e3c58009003a 0x122c10b81f510e9 0xfe002801b001e 0x226c43189eb091d)))))))) (q (q (q (q (q (q (w 0x95c0c3891114e2 0x13cc1c4879b0c0e 0x1401f8009001e 0x10b400d878c8013) (w 0x29a004c0050012 0x1e2c004801b803a 0x22ec15384ae8013 0x243cc403f824a)) (q (w 0x1a600288bc8013 0x1d64002846f0011 0x1e44467829c8103 0x1f0c3ee80d115be) (w 0x1e42047c063003a 0x23e0478a4d01f2 0x23c3df89f51121 0x23e0408009003a))) (q (q (w 0x3c3ce8489007d 0xfc52e8790807f 0x1e345dd80050a56 0x24047878b00c6) (w 0x1411b40098102 0x20600284c0807f 0x8c2047c0050149 0x141194091800a)) (q (w 0x2660028218812f 0x23fa04dc0050565 0x1429440a1800a 0x296002852a8147) (w 0x542053c0050429 0x1415e40ad800a 0x2c6002852c815f 0xac2059c0050d55)))) (q (q (q (w 0x142ba40b9800a 0x2fe0028360817b 0x29c2063c0050b3d 0x1414540c9800a) (w 0x33e0028562819b 0x117204fc005013d 0x142e540d1800a 0x2d600280b481a7)) (q (w 0xada06ac00501c1 0x1400840d7800a 0x8e00280228023 0x1fc2002c0050065) (w 0x3340cf4033802e 0x12c0ed8099011e 0xcc382802705fe 0x29343c880290896))) (q (q (w 0x1e343cd8009001e 0x110c00b402781ae 0x60c15c875f0ed6 0x740138765059a) (w 0x201a013c79b0012 0x1e4401480050332 0xe643b74005949a 0x2940028765059a)) (q (w 0x3c3cd8009003a 0x243c94005804e 0x111c00b8066804f 0xce0148799010e) (w 0x15ec46087a1016d 0x181c16f893f0afa 0xc01286550d82 0x35c01681630bfe))))) (q (q (q (q (w 0x140138033003a 0xe0a002c759001e 0x20344df8297054e 0xa3c3cb40338cda) (w 0x943c88005004e 0x12e0168027001e 0x1dac012828f0ec5 0x3c0258769000e)) (q (w 0x9c2002c027000a 0x9c07283030572 0x3942c6404b800a 0x2512033c0050606) (w 0x45c0d5870505be 0x1e440f283ff020a 0x74279879b018e 0xc9404187d2811f))) (q (q (w 0x19c3cc409985be 0xb7c0418790816f 0x127409b86a48107 0x137c60d8a870f02) (w 0x1c04187e50196 0x23c00e8099016e 0x14013804b00ce 0x116c561879c8097)) (q (w 0x12c05285550f32 0x1e32025c02700ce 0x1e6a033c79b0016 0xae407282710016) (w 0x125402a84e68017 0x156c3b9859a80ab 0x110c1ef80551222 0x74001878f0f1a)))) (q (q (q (w 0x2c0cc8555051e 0x106c02580270012 0x9c15c8799000a 0x1600e869e8007) (w 0x1e3400280630f31 0x1e2c013804b0006 0x1630480f08007 0x1f32004c07b0fb5)) (q (w 0x16c001400b838e 0xc008801d8eb2 0xfb42498328804f 0x12e279866702f2) (w 0x2fdc30083050065 0x2b436f86b10096 0x5453486ad0d2e 0x1aec421860709e6))) (q (q (w 0x8c007801d02f6 0xc04f81910006 0x2143cc80270036 0x1dc001400f8006) (w 0x1e2001c00f0f1a 0xc05c400f8a9e 0x6e05c806e802b 0x2243a0800f0f2d)) (q (w 0x1d643c582df167a 0x3c00188f0801f 0x543c9400f8f26 0x3e3c68799001e) (w 0x3a00ac0030f29 0x1e443c980030036 0x3c05c804e801f 0x6e05c8758801f)))))) (q (q (q (q (q (w 0x3e3c98003001d 0x26a00ec0770f15 0x275427a86c912c6 0xe44199846b1472) (w 0x18a40c380c9101a 0x204430388bb15a2 0xc014801a804f 0x64007c793001e)) (q (w 0x1cc380805e8033 0x15ec51e838d1982 0x13ac4068ab905b6 0x6e30384a50a7e) (w 0x1352025c8cf0f9d 0x1224252878b0046 0x2ac3cd405f8f1e 0x29343c78073801e))) (q (q (w 0x2b044914079801e 0x6c33a8439045e 0x12943dd875d10ca 0x2d4405184030c0e) (w 0x10a00dc0030102 0x181c1c6826f1086 0x6c18e4043894a 0x12945a880430046)) (q (w 0x1e200dc799001e 0x16c3d940198032 0x1e400d875f0032 0x6e021800e8033) (w 0x1e400c878d024a 0x1eec2a283768033 0x106c5a8801b0046 0x6e3cc8003001e)))) (q (q (q (w 0x1f243e6854506e9 0x1e400c801b0006 0x18d200cc00f0836 0x1b9c2df801b8122) (w 0x23441c040438142 0x1c00780290ed2 0xa4445340798032 0x2840258ad90dce)) (q (w 0x170c00d84128097 0x12c3df86e70b7e 0x1e422a80a1010a 0x12e3c68019001e) (w 0x3c2528a870701 0x135203cc04b0032 0x203416d86b300fe 0x10e433a8385073e))) (q (q (w 0xc743dd8081039e 0x4940e88b510c0e 0x11540428003094a 0x6403c800f0142) (w 0x32c00f404b8096 0x1c3e580850f66 0x3c02580290ebe 0x106c0eb40198032)) (q (w 0x7c5a8805e803f 0x663c6800f0032 0x1cc007803b009e 0x1f6a00fc019003a) (w 0x7c0078a4d00ca 0x13c01d801c803f 0x18c00c800f003e 0x2712007c7930032))))) (q (q (w 0x53453285b307de 0xd1a00cc6670166 0x3141f88c0504a6 0x984273401d90aa) (w 0x1c41c283db1112 0x5c22387ab0f2e 0x1d6416f800f088e 0x1e2a00fc7910f36)) (q (w 0x7c03a403b80b6 0x4c0178c8e803f 0x5740c681891182 0x34019810703d6) (w 0x542a2801f05be 0x1e4400784470076 0xd8eb2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(1,229),(2,37388837566760983817196220924285083686),(3,2040039),(4,136353669955668),(5,1116998269160570944),(6,572023678901428248),(7,1835135),(8,100613635973145),(10,100),(11,65289926931165350583607351),(12,303093244386799333505872476227303586512817341029564422),(13,139105000128661),(14,12027736551051522940947),(16,15101255893),(17,12281454625),(18,123703179010133),(19,172884213632031961014737002350413594460185),(20,2039961),(21,37782769222621490269577233),(22,1253496),(24,4464575992126815543303),(26,1144045712428351665),(27,124255955042406),(28,66527433515093),(30,15101255764),(31,1098981675118133396),(32,70126184012817579743232196),(33,139104932765845),(34,68725986828317),(35,76473118393298121155682359),(36,9076694405056833142919),(38,1139537163924963430),(39,1581080),(42,557138307347395111797215961173),(44,4320519714217441200067233586880567),(45,1499289),(46,10268778512),(48,140202833780896),(49,2040001),(50,8322490455),(51,123703380148279),(52,136903425425432),(53,4612235524109293625421),(54,118761551708317),(55,1499160),(59,1581239),(62,1499200),(64,14295474325),(66,2039991),(67,1253440),(69,17114792148),(70,123708011126838),(72,1548437),(73,140202833780940),(74,140202162692253),(75,1351829),(78,5152356031233508186207974107807948),(80,2040053),(81,2007253),(83,1499315),(84,572025879065714767),(85,139104865656919),(87,12685000861),(88,972894631594852505),(90,14295441557),(92,125350835830809),(93,1040450275608494276),(94,16980590749),(95,117112082849926),(97,123707340038208),(103,14295408774),(104,123709353992345),(105,123709756711065),(106,16711950551),(107,1581209),(110,8523368657784919220356),(111,123709353992340),(128,140204444491991),(131,38388006918205595376345110),(138,8301994208754733817992),(150,77072858387118536547295257),(157,1148541614333042833),(163,56631627194406),(172,51682885181459),(178,544992186539368455),(184,1148545463832141990),(188,1824008432324231172),(189,69823350824992),(195,68727664771117),(202,88520953921552),(204,8456708182),(205,105565935550637),(206,970583075800442688314964295726),(210,15101239382),(217,1035897191648772182),(221,1071984268623061157),(223,8781573520375263109284),(229,70126220951342271513641092),(236,864788446778097807),(242,1139528367697264668),(251,495453140528062486),(255,12483698833),(264,224855966613529),(269,2039872),(279,972894631258988697),(295,1013428677172764817),(306,117659958190103),(314,1819549918512554033),(326,3542202751401538994252),(338,14362312789),(352,2576175536109455283082613892792364),(358,1139528367697231896),(403,623993719446414914264226988207),(407,123709286195287),(422,77077581330136376671658009),(426,9408938486757934670014),(435,9298230997419579539653),(448,16710549528),(488,38083524748825525051768854),(505,140204712845525),(524,9408979012007151444116),(531,140203236532400),(540,1098998720098902164),(541,572017630178107414),(561,117112150016204),(609,17114800341),(611,60480052568119),(623,5839167517),(668,563007134804648013),(680,6715317452203050106905),(738,1076430138117726263),(776,9408695262138332397718),(819,222652312633348),(826,563017030409134125),(837,140203236311206),(852,216057927548972),(854,217707194990636),(856,222105241501740),(857,224854020571180),(861,572025876515348512),(883,139104933036245),(924,140202833862860),(1030,69827377741886),(1032,68726255427661),(1037,47832447057945),(1038,140203706269907),(1056,119305065365528),(1064,119307280056404),(1066,47830903496711),(1070,1099002018432434381),(1094,16710631448),(1095,140200551833772),(1096,1139528367697477686),(1115,7969714099905612644497),(1135,468400752075939857),(1156,562985690770677785),(1161,9298230997419579539660),(1165,1459212463857246217),(1175,218254266122244),(1198,3837386693622905561120),(1214,68725181661213),(1222,972895730301067411),(1238,6509764625),(1242,16712122581),(1247,69827377872958),(1252,140202833805519),(1264,126459139006569),(1282,391851654649405465),(1312,68725651234845),(1317,468430992873914404),(1318,8322211925),(1321,15503843494),(1332,2147688453),(1345,1786065),(1347,572025878461554743),(1348,127557308375089),(1353,100061396803607),(1366,70126110225840185393381574),(1373,9408974512256620175567),(1409,129757943177392),(1424,4685972942113311342617),(1425,140202833731774),(1428,8560329705424709935237),(1435,140204444647640),(1437,9335174021313602404500),(1438,53330676531217),(1460,8560248631284359962759),(1465,8560329700476370673800),(1486,572024230267854903),(1501,436896996973273113),(1508,123709353894045),(1516,123709354016928),(1525,544996034964398118),(1542,47832447000584),(1544,15101313237),(1548,140204444647649),(1550,47832447107091),(1553,423386197419933721),(1559,38386900045993434027507756),(1604,436884902143983641),(1640,468430992672546863),(1651,906210194384828244073138995238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755667 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x21c006802d0eb1 0x11c556400d8eb2 0x110c010854f069e 0x1e5c001800f07be) (w 0x3c22180170f36 0x132c408828c8027 0x26fc40683ad001e 0x3c01e82df002a)) (q (w 0x443c540138026 0x3a00bc00d0026 0x120c0bc401f807a 0xb640880310582) (w 0x3744c685cd0395 0x110c2a78b29069e 0xbc0168796805f 0x1aec0bd8a690d62))) (q (q (w 0x3c00f878b0046 0x5400686070cea 0x278200bc0170026 0x5c007878b005e) (w 0x19c009c0030026 0x2ec3cb4017801e 0x102c1f583210582 0x9c0c3897d1482)) (q (w 0x110c265878d00aa 0x14e4303800f07be 0x4c0068017003e 0x3600a8545002a) (w 0x3a009c0130f19 0x1e440068013011a 0x1e4400780d50f32 0x4e0438758801b)))) (q (q (q (w 0x2c8408385211409 0x1e2c00bc43b05be 0x1940068a93002a 0x5a00fc00d0f1a) (w 0x5e00a800d0196 0x3c3cd8001065d 0x12ac02c4027801a 0x3400a8545150e)) (q (w 0xc0c13880b50f16 0x943c7802700de 0x62016c00d001e 0x1ac0548c2f02b2) (w 0x181c00a854509d6 0x6635886ad001a 0x6400e8a69125d 0x215435986ad0dde))) (q (q (w 0x8c0bd86bb001a 0x5c00a86070cea 0x9c0168303003e 0x62c48d8a4a802f) (w 0x1ac43728667029a 0x5c00940198d66 0xf9409f8bd88027 0x3c60680530e82)) (q (w 0x1f4006801f0f16 0x9400b80130f1e 0x4e3cc800d001e 0x171200bc0431675) (w 0x5c3cd89130c0e 0x26d41c085c310ba 0x4c05083df0ab2 0xd9a00bc003001e))))) (q (q (q (q (w 0xdfc5ce80410af2 0xb34526809d0c0e 0x1564014838100d2 0x106c31e845b07be) (w 0x3c0098007001a 0x4a00bc0170006 0x2cea00bc017111a 0x1e2a00dc0a10036)) (q (w 0x244c3038579173a 0x170c42e801b0f36 0xf7c2ac89b50b7e 0xc00780130142) (w 0x45c54483128037 0x15040b1800505be 0x13444880bd03ca 0x106c00a879b054a))) (q (q (w 0x6c00b8007001a 0x156430185bf07be 0x4c007845b0142 0xd9c01a8b02800b) (w 0x2741bf80410736 0xf7c2ac80050c42 0x3420d863d08b6 0x6c0078013000e)) (q (w 0x16009821b0006 0x1600280850025 0x360028ce717d5 0x143c883f3100d) (w 0x1e6c05580050332 0x4e002819c801f 0x1b406f89c908c5 0x4a00bc44f0102)))) (q (q (q (w 0x143ce40138d52 0x7601c81988037 0x1a2a00fc0bf0d15 0x308c212815b067e) (w 0x8e065834d093a 0x3c3cd85eb0dcd 0x1a4004400f8036 0xb640094009800a)) (q (w 0x4bc45b401385ba 0x91c59e80c10e96 0x13ac0b181470026 0x75419340138a8a) (w 0x961a58b6902ea 0x4c0d9854f14a6 0xe141cf83cd0b12 0x1f9c22b8439045e))) (q (q (w 0x20431080a30016 0x2e0028003012a 0x58c1238cd107a1 0x1740794013800a) (w 0x3f40ca84570102 0x16ac0358018804f 0x91c12282dd05b2 0x1e3401580270182)) (q (w 0x5940b18c1d028e 0x5400587990a82 0xac3c640198012 0x1742a78b72804f) (w 0x10e41c283cd0f2e 0x115c11780810146 0x5c2013c545004e 0x153c5418385004a)))))) (q (q (q (q (q (w 0x1ffc21c822f0b06 0x2c00c80271082 0x20400a86210146 0x2e3ac80030012) (w 0x1e4c3c680450ee1 0x6c004800f0016 0x2e3c5804f0f26 0x2c2ff8841166d)) (q (w 0x16c00d80090146 0x7641e0400b8eb2 0x2c42bb83630b42 0x162455d881d0336) (w 0xf7c06b813b1646 0x34c06883850976 0x16c05a84190006 0x6c00584cb10a2))) (q (q (w 0x3e5e482708017 0x26004800b0eb1 0x2e2005c1f311bd 0x4a00ac0031776) (w 0x7dc28d8795028e 0x4e3cb8163025a 0x2e4065853d0a9e 0x278400940198006)) (q (w 0x32c00a80190046 0x6c3c580030172 0x1e62009c7930012 0x4c00cc01b0986) (w 0x32240c080ee8027 0x29c0ad861105ae 0x1cc2011c0c1024a 0x2574011800d0422)))) (q (q (q (w 0x2e43ca8545024a 0xd4c00f400d8006 0x1e5c01b868b0b9a 0x9d40c4401f800a) (w 0x1440a181bb0cce 0x5bc05780ef007e 0x160c2a7801f02b6 0x1d041f1800d0f2e)) (q (w 0x28c3ca8545135a 0x2040928855014e 0x2405c80c50036 0x2409280e90006) (w 0x4c0088008801b 0x11400687708023 0x1dc3c680130022 0x3600c87930026))) (q (q (w 0x4626180770f99 0xda009c81b0f7d 0x143c58795098e 0x15e42c581770006) (w 0xb5c213835509e2 0xaa4484831103d2 0x28c00080130aa2 0x3c0308113034a)) (q (w 0x1e6400184c301ca 0x3400d80090986 0x1e3409f87408003 0x44c13280ed00a6) (w 0x24000802100c2 0x24a000c00d0036 0xcac049400f81be 0x192c0ff81be8027))))) (q (q (q (q (w 0x223c04880970e72 0x4540248c1105fa 0x3c06780570026 0x39403080170282) (w 0x42fb80a70012 0x26181800d0036 0x400480c30021 0x63c7800d0036)) (q (w 0x2004c0850f81 0x151400e400d8806 0xc00080050ffa 0x340458005100e) (w 0x1d6405c8792801f 0x3c001841b0052 0x46007801b0202 0x28459b84610eb1))) (q (q (w 0x1e4a009c00f0036 0x2143c58013002a 0x1e42009c78d001e 0x30643fe40158022) (w 0xc009800f0142 0x93c3aa4017800a 0x1dbc26f800b0f0e 0x156459b8029013a)) (q (w 0x1884050800708b6 0x58c00a8011054a 0x4c00780170a82 0xc0068001000a) (w 0x3c0508c188003 0x440180038026 0x6002800f000e 0x1400780030011)))) (q (w 0xc3e840018002 0x3c03180050002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h10 h15 h20 h28 h36 h44 h58 h59 h64 h79 h92 h110 h120 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u100 := (R (R (R Z3969 u15 15) u36 36) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4152,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u120 Z1228 120),(R Z2112 u97 97),(R u92 Z3094 92)⟩,⟨Z401,(R u21 Z1462 21),Z2333,Z3425⟩,⟨Z681,(R Z1600 u79 79),(R (R Z2565 u58 58) u178 178),Z3694⟩,⟨(R u20 Z995 20),(R u101 Z1891 101),(R (R Z2830 u53 53) u56 56),Z3954⟩⟩,⟨⟨(R u65 Z65 65),Z1288,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3158⟩,⟨Z455,Z1512,Z2385,Z3501⟩,⟨Z794,Z1712,Z2613,Z3810⟩,⟨Z1076,(R u37 Z1959 37),(R (R u120 Z2909 120) u128 128),Z4035⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2253,Z3231⟩,⟨Z512,Z1536,(R Z2430 u79 79),Z3559⟩,⟨(R Z824 u79 79),Z1782,(R u20 Z2651 20),(R (R Z3897 u15 15) u79 79)⟩,⟨Z1129,Z2009,(R u121 Z2936 121),Z4064⟩⟩,⟨⟨Z247,(R u92 Z1432 92),(R u100 Z2269 100),Z3321⟩,⟨(R Z559 u79 79),Z1562,(R (R Z2484 u110 110) u128 128),Z3637⟩,⟨(R u20 Z944 20),(R u100 Z1846 100),(R (R Z2776 u53 53) u56 56),Z3929⟩,⟨(R u85 Z1168 85),(R u100 Z2055 100),(R u121 Z2979 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4167,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1242 57),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R u1 Z417 1),(R u85 Z1481 85),Z2341,Z3441⟩,⟨(R (R Z693 u10 10) u142 142),Z1614,Z2586,Z3743⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),(R u37 Z1906 37),(R u120 Z2840 120),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2201,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z492,Z1516,Z2394,Z3517⟩,⟨(R Z798 u15 15),(R (R Z1735 u33 33) u36 36),(R (R Z2619 u59 59) u179 179),Z3817⟩,⟨(R u21 Z1081 21),(R u37 Z1970 37),(R u57 Z2924 57),Z4042⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1369 92),(R u100 Z2257 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z521,Z1542,(R Z2434 u79 79),Z3601⟩,⟨(R u20 Z897 20),(R u100 Z1796 100),Z2675,Z3907⟩,⟨(R u21 Z1140 21),(R (R Z2034 u36 36) u56 56),(R u121 Z2940 121),Z4071⟩⟩,⟨⟨Z287,(R u92 (R Z1441 u84 84) 92),(R u37 Z2284 37),Z3326⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1575,Z2488,Z3644⟩,⟨Z956,(R u100 Z1855 100),(R u120 Z2792 120),Z3933⟩,⟨Z1182,(R u57 Z2067 57),Z2998,Z4131⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1254 57),(R Z2165 u110 110),(R Z3129 u53 53)⟩,⟨(R u65 Z434 65),Z1500,Z2345,Z3471⟩,⟨(R Z723 u110 110),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2591,Z3749⟩,⟨(R u21 Z1044 21),(R u37 Z1911 37),Z2850,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z91 1),(R u92 Z1326 92),Z2218,(R (R Z3205 u110 110) u128 128)⟩,⟨Z498,Z1520,(R Z2408 u15 15),Z3524⟩,⟨Z815,(R u100 Z1752 100),Z2641,Z3825⟩,⟨(R u85 Z1103 85),(R u37 Z1974 37),(R u57 Z2928 57),Z4049⟩⟩,⟨⟨(R u20 Z155 20),Z1384,Z2261,(R Z3260 u128 128)⟩,⟨(R Z533 u15 15),Z1546,Z2444,Z3606⟩,⟨(R Z908 u17 17),(R u100 Z1800 100),(R u100 Z2681 100),Z3911⟩,⟨(R u21 Z1144 21),Z2046,(R u121 Z2944 121),Z4078⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R u92 (R Z1445 u84 84) 92),(R u101 Z2313 101),Z3357⟩,⟨(R u92 Z603 92),(R Z1579 u15 15),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3661⟩,⟨Z981,(R u100 Z1868 100),Z2796,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u20 Z1194 20),(R u57 Z2080 57),(R u121 Z3029 121),Z4138⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),(R u121 Z1271 121),(R Z2169 u110 110),(R u121 Z3143 121)⟩,⟨(R u65 Z443 65),Z1506,Z2353,Z3495⟩,⟨Z790,(R u92 Z1638 92),Z2601,Z3765⟩,⟨(R u85 Z1060 85),(R u101 Z1935 101),(R u120 Z2904 120),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z104 1),Z1341,Z2222,(R Z3209 u110 110)⟩,⟨Z504,Z1526,Z2414,Z3547⟩,⟨Z819,Z1756,Z2645,Z3868⟩,⟨(R u85 Z1108 85),(R u101 Z1987 101),(R u121 Z2932 121),Z4056⟩⟩,⟨⟨(R u100 Z176 100),(R u92 Z1424 92),Z2265,Z3317⟩,⟨Z547,Z1554,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3613⟩,⟨(R (R Z932 u81 81) u84 84),Z1810,(R u120 (R u100 Z2690 100) 120),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u85 Z1158 85),(R u100 Z2050 100),(R u121 Z2975 121),Z4117⟩⟩,⟨⟨(R Z375 u136 136),(R u21 Z1452 21),(R u101 Z2322 101),Z3375⟩,⟨Z651,Z1586,Z2551,Z3668⟩,⟨(R (R Z985 u81 81) u84 84),(R u37 Z1875 37),Z2806,Z3950⟩,⟨(R u120 Z1217 120),(R u121 Z2100 121),(R u121 Z3039 121),Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4153,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1229 u84 84),Z2117,(R Z3099 u128 128)⟩,⟨Z403,(R Z1470 u157 157),Z2335,Z3427⟩,⟨Z687,Z1606,(R (R Z2567 u58 58) u178 178),Z3697⟩,⟨(R u20 Z996 20),(R u101 Z1895 101),(R u120 Z2837 120),Z3958⟩⟩,⟨⟨(R u65 Z66 65),Z1293,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3166⟩,⟨Z486,Z1513,Z2387,Z3503⟩,⟨Z795,Z1729,(R (R Z2615 u59 59) u179 179),Z3811⟩,⟨(R u21 Z1077 21),(R u37 Z1960 37),(R (R u120 Z2910 120) u128 128),Z4039⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u100 Z2254 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z515,Z1538,(R Z2431 u79 79),Z3560⟩,⟨Z883,Z1785,(R u20 Z2656 20),Z3901⟩,⟨(R u21 Z1130 21),Z2011,(R u121 Z2937 121),Z4068⟩⟩,⟨⟨(R Z270 u5 5),(R u92 Z1433 92),Z2272,Z3322⟩,⟨(R Z560 u79 79),Z1566,(R (R Z2485 u110 110) u128 128),Z3639⟩,⟨(R u20 Z945 20),(R u100 Z1847 100),(R (R Z2777 u53 53) u56 56),Z3930⟩,⟨(R u85 Z1169 85),(R u120 (R u100 Z2056 100) 120),(R u121 Z2980 121),Z4125⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1245 57),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R u1 Z420 1),(R u85 Z1490 85),Z2342,Z3445⟩,⟨(R Z719 u110 110),Z1620,Z2588,Z3745⟩,⟨(R (R (R u20 Z1013 20) u28 28) u148 148),(R u37 Z1907 37),(R u120 Z2841 120),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2214,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z495,Z1517,Z2399,Z3519⟩,⟨(R Z799 u15 15),(R u100 Z1749 100),Z2630,Z3820⟩,⟨(R u21 Z1083 21),(R u37 Z1971 37),(R u57 Z2925 57),Z4043⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1372 92),(R u100 Z2258 100),Z3257⟩,⟨Z522,Z1543,Z2435,Z3602⟩,⟨(R u20 Z898 20),(R u100 Z1797 100),(R u100 Z2676 100),Z3908⟩,⟨(R u21 Z1141 21),(R u100 Z2042 100),(R u121 Z2941 121),Z4072⟩⟩,⟨⟨Z288,(R u92 (R Z1442 u84 84) 92),(R u37 Z2287 37),Z3327⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R Z1576 u15 15),(R u57 Z2490 57),Z3645⟩,⟨(R Z962 u17 17),(R u100 Z1865 100),(R u120 Z2793 120),Z3937⟩,⟨(R u20 Z1187 20),(R u57 Z2070 57),(R u121 Z3026 121),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1256 u17 17),(R Z2166 u110 110),(R u121 Z3132 121)⟩,⟨(R u65 Z437 65),Z1501,Z2346,Z3473⟩,⟨Z777,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2592,Z3750⟩,⟨(R u21 Z1046 21),(R u37 Z1913 37),Z2851,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z92 1),(R u92 Z1328 92),Z2219,(R Z3206 u128 128)⟩,⟨Z500,Z1521,Z2409,Z3525⟩,⟨Z816,(R u100 Z1753 100),Z2642,Z3854⟩,⟨(R u85 Z1104 85),(R Z1983 u167 167),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4050⟩⟩,⟨⟨(R u20 Z158 20),Z1393,Z2262,(R Z3261 u128 128)⟩,⟨(R Z534 u15 15),Z1547,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3608⟩,⟨Z927,(R u100 Z1801 100),(R u120 Z2684 120),Z3916⟩,⟨(R Z1154 u151 151),(R u120 Z2047 120),(R u121 Z2945 121),Z4114⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R u92 (R Z1446 u84 84) 92),(R u101 Z2316 101),Z3359⟩,⟨Z613,Z1580,Z2541,Z3663⟩,⟨Z982,(R u100 Z1869 100),Z2797,Z3944⟩,⟨(R u20 Z1199 20),(R Z2086 u33 33),(R u121 Z3036 121),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z1274 121),Z2170,(R u121 Z3144 121)⟩,⟨(R u65 Z447 65),Z1507,Z2354,Z3496⟩,⟨Z791,(R u92 Z1644 92),Z2606,Z3769⟩,⟨(R u85 Z1062 85),(R u101 Z1937 101),(R (R u120 Z2906 120) u128 128),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z115 65),Z1353,Z2250,(R (R Z3210 u110 110) u128 128)⟩,⟨Z505,Z1530,Z2416,Z3550⟩,⟨Z821,Z1758,Z2646,Z3870⟩,⟨(R u85 Z1109 85),(R u101 Z1995 101),(R u121 Z2933 121),Z4057⟩⟩,⟨⟨(R u100 Z182 100),(R u92 Z1426 92),(R u100 Z2266 100),Z3318⟩,⟨Z548,Z1557,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3632⟩,⟨Z936,Z1811,Z2753,Z3923⟩,⟨(R u85 Z1159 85),(R u120 Z2051 120),(R u121 Z2976 121),Z4121⟩⟩,⟨⟨(R Z377 u136 136),(R u21 Z1456 21),(R Z2325 u110 110),Z3378⟩,⟨(R (R Z670 u69 69) u79 79),Z1588,Z2560,Z3670⟩,⟨(R u20 Z990 20),(R u37 Z1879 37),Z2823,Z3951⟩,⟨(R u120 Z1218 120),(R u121 Z2102 121),(R u121 Z3040 121),Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4165,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1235,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3105⟩,⟨Z404,(R u85 Z1475 85),Z2336,Z3428⟩,⟨Z691,Z1608,Z2574,Z3706⟩,⟨(R u20 Z1001 20),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2838 120),Z3959⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3168⟩,⟨Z488,Z1514,Z2388,Z3505⟩,⟨Z796,Z1732,(R (R Z2616 u59 59) u179 179),Z3813⟩,⟨(R u21 Z1078 21),(R u37 Z1961 37),(R (R u120 Z2911 120) u128 128),Z4040⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2255,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z516,Z1539,(R Z2432 u79 79),Z3598⟩,⟨(R u20 Z894 20),(R (R Z1787 u33 33) u36 36),(R u20 Z2662 20),Z3902⟩,⟨(R u21 Z1131 21),Z2020,(R u121 Z2938 121),Z4069⟩⟩,⟨⟨(R Z271 u5 5),(R u92 Z1436 92),Z2276,Z3323⟩,⟨Z565,Z1571,(R Z2486 u128 128),Z3641⟩,⟨(R u20 Z946 20),(R u100 Z1849 100),(R u120 Z2790 120),Z3931⟩,⟨(R u85 Z1170 85),(R u120 Z2057 120),(R u121 Z2981 121),Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1248 57),Z2147,(R u57 Z3117 57)⟩,⟨(R u1 Z421 1),(R u85 Z1493 85),Z2343,Z3446⟩,⟨(R Z720 u110 110),(R (R Z1627 u28 28) u160 160),Z2589,Z3746⟩,⟨(R (R (R u20 Z1014 20) u28 28) u148 148),(R u37 Z1908 37),(R u120 Z2842 120),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨Z88,(R u92 Z1315 92),Z2215,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z496,Z1518,(R Z2404 u15 15),Z3521⟩,⟨(R Z800 u15 15),(R u100 Z1750 100),Z2636,Z3823⟩,⟨(R u21 Z1084 21),(R u37 Z1972 37),(R u57 Z2926 57),Z4047⟩⟩,⟨⟨Z141,(R u92 Z1373 92),Z2259,(R Z3258 u128 128)⟩,⟨Z528,Z1544,Z2437,Z3603⟩,⟨(R u20 Z899 20),(R u100 Z1798 100),(R u120 Z2678 120),Z3909⟩,⟨(R u21 Z1142 21),(R u120 (R u100 Z2043 100) 120),(R u121 Z2942 121),Z4076⟩⟩,⟨⟨Z291,(R u92 Z1443 92),(R u37 Z2291 37),Z3328⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1577 u15 15),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3649⟩,⟨Z979,(R u100 Z1866 100),(R u120 Z2794 120),Z3938⟩,⟨(R u20 Z1188 20),(R u57 Z2074 57),(R u121 Z3027 121),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1265 121),Z2167,(R u121 Z3137 121)⟩,⟨(R u65 Z440 65),Z1503,Z2348,Z3488⟩,⟨Z788,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2593,Z3752⟩,⟨(R u21 Z1050 21),(R u101 Z1932 101),(R Z2858 u117 117),(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z102 1),Z1331,Z2220,(R (R Z3207 u110 110) u128 128)⟩,⟨Z501,Z1524,Z2411,Z3545⟩,⟨Z817,(R u100 Z1754 100),Z2643,Z3865⟩,⟨(R u85 Z1106 85),(R u101 Z1985 101),(R u121 Z2930 121),Z4054⟩⟩,⟨⟨(R Z163 u36 36),(R u92 Z1421 92),(R u100 Z2263 100),(R Z3262 u128 128)⟩,⟨(R Z538 u15 15),Z1551,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3610⟩,⟨Z929,Z1808,(R u120 (R u100 Z2685 100) 120),Z3917⟩,⟨(R u85 Z1156 85),(R u100 Z2048 100),(R u121 Z2973 121),Z4115⟩⟩,⟨⟨Z353,Z1447,(R u101 Z2317 101),Z3372⟩,⟨(R (R Z639 u5 5) u15 15),Z1583,Z2547,Z3665⟩,⟨(R (R Z983 u81 81) u84 84),(R u100 Z1870 100),Z2799,Z3945⟩,⟨(R Z1206 u56 56),(R u121 Z2093 121),(R u121 Z3037 121),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1277 121),Z2188,(R u121 Z3150 121)⟩,⟨(R u65 Z449 65),Z1510,Z2382,Z3498⟩,⟨Z792,(R u92 Z1649 92),Z2607,Z3773⟩,⟨(R u85 Z1066 85),(R Z1957 u110 110),(R (R u120 Z2907 120) u128 128),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z116 65),Z1355,(R u100 Z2251 100),Z3211⟩,⟨Z506,Z1532,Z2420,Z3551⟩,⟨Z822,(R Z1763 u97 97),Z2647,Z3871⟩,⟨(R u85 Z1111 85),(R u101 Z1996 101),(R u121 Z2934 121),Z4058⟩⟩,⟨⟨(R u100 Z185 100),(R u92 Z1427 92),(R u100 Z2267 100),Z3319⟩,⟨Z554,Z1558,(R (R Z2482 u110 110) u128 128),Z3633⟩,⟨(R u20 Z941 20),(R Z1817 u97 97),Z2770,Z3924⟩,⟨(R u85 Z1166 85),Z2052,(R u121 Z2977 121),Z4122⟩⟩,⟨⟨Z395,(R u21 Z1458 21),Z2330,Z3422⟩,⟨Z671,Z1592,(R (R Z2562 u58 58) u178 178),Z3690⟩,⟨(R u20 Z992 20),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2824,Z3952⟩,⟨(R u120 Z1223 120),(R u121 Z2106 121),(R u121 Z3041 121),Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4166,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u57 Z1239 57),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨Z406,(R u85 Z1478 85),Z2340,Z3430⟩,⟨(R (R Z692 u10 10) u142 142),Z1609,Z2579,Z3742⟩,⟨(R (R (R u20 Z1010 20) u28 28) u148 148),Z1905,(R u120 Z2839 120),Z3960⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2198,Z3178⟩,⟨Z489,Z1515,Z2390,Z3506⟩,⟨Z797,(R (R Z1734 u33 33) u36 36),(R (R Z2618 u59 59) u179 179),Z3816⟩,⟨(R u21 Z1080 21),(R u37 Z1969 37),(R u57 Z2923 57),Z4041⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2256,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z520,Z1541,(R Z2433 u79 79),Z3599⟩,⟨(R u20 Z896 20),(R (R Z1788 u33 33) u36 36),(R u120 Z2674 120),Z3903⟩,⟨(R u21 Z1133 21),Z2026,(R u121 Z2939 121),Z4070⟩⟩,⟨⟨(R Z272 u5 5),(R u92 Z1439 92),(R u37 Z2278 37),Z3325⟩,⟨Z570,(R Z1574 u15 15),(R (R Z2487 u110 110) u128 128),Z3642⟩,⟨Z954,(R u100 Z1854 100),(R u120 Z2791 120),Z3932⟩,⟨Z1180,Z2064,(R u121 Z2982 121),Z4130⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1251 57),(R Z2164 u110 110),(R u57 Z3118 57)⟩,⟨(R (R Z429 u10 10) u137 137),Z1496,Z2344,Z3469⟩,⟨(R Z721 u110 110),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2590,Z3747⟩,⟨(R (R (R u20 Z1015 20) u28 28) u148 148),(R u37 Z1910 37),Z2849,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z90 1),(R u92 Z1325 92),Z2217,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z497,Z1519,(R Z2406 u15 15),Z3522⟩,⟨Z814,(R u100 Z1751 100),Z2639,Z3824⟩,⟨(R u21 Z1085 21),(R u37 Z1973 37),(R u57 Z2927 57),Z4048⟩⟩,⟨⟨(R u20 Z149 20),(R u92 Z1375 92),(R u100 Z2260 100),(R Z3259 u128 128)⟩,⟨Z532,Z1545,Z2439,Z3604⟩,⟨Z903,(R u100 Z1799 100),(R u120 (R u100 Z2679 100) 120),Z3910⟩,⟨(R u21 Z1143 21),(R u120 Z2045 120),(R u121 Z2943 121),Z4077⟩⟩,⟨⟨(R Z296 u69 69),(R u92 (R Z1444 u84 84) 92),(R Z2299 u173 173),Z3351⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1578 u15 15),(R u121 Z2516 121),Z3651⟩,⟨Z980,(R u100 Z1867 100),(R u120 Z2795 120),Z3939⟩,⟨(R u20 Z1193 20),(R u57 Z2076 57),(R u121 Z3028 121),Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1268 121),(R Z2168 u110 110),(R u121 Z3138 121)⟩,⟨(R u65 Z441 65),Z1504,Z2351,Z3491⟩,⟨Z789,(R u92 Z1637 92),Z2594,Z3756⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1934 101),(R u120 Z2897 120),(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z103 1),Z1339,Z2221,(R (R Z3208 u110 110) u128 128)⟩,⟨Z503,Z1525,Z2413,Z3546⟩,⟨Z818,Z1755,Z2644,Z3866⟩,⟨(R u85 Z1107 85),(R u101 Z1986 101),(R u121 Z2931 121),Z4055⟩⟩,⟨⟨(R u100 Z174 100),(R u92 Z1423 92),(R u100 Z2264 100),Z3263⟩,⟨Z542,Z1553,(R (R Z2459 u64 64) u176 176),Z3612⟩,⟨(R (R Z930 u81 81) u84 84),Z1809,(R u100 Z2687 100),Z3918⟩,⟨(R u85 Z1157 85),(R u120 (R u100 Z2049 100) 120),(R u121 Z2974 121),Z4116⟩⟩,⟨⟨Z370,(R u21 Z1449 21),(R u101 Z2320 101),Z3373⟩,⟨(R (R Z640 u5 5) u15 15),Z1584,Z2548,Z3666⟩,⟨(R (R Z984 u81 81) u84 84),(R u37 Z1873 37),(R Z2804 u117 117),Z3946⟩,⟨Z1216,(R u121 Z2096 121),(R u121 Z3038 121),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1282 u81 81),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3155 u117 117)⟩,⟨(R u65 Z450 65),Z1511,Z2383,Z3500⟩,⟨Z793,(R Z1656 u128 128),Z2610,Z3774⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1958,(R u120 Z2908 120),Z4034⟩⟩,⟨⟨(R u65 Z117 65),Z1358,Z2252,Z3227⟩,⟨Z510,Z1533,Z2425,Z3557⟩,⟨Z823,Z1765,Z2649,Z3896⟩,⟨Z1128,(R u101 Z1998 101),(R u121 Z2935 121),Z4063⟩⟩,⟨⟨(R Z188 u84 84),(R u92 Z1430 92),Z2268,Z3320⟩,⟨Z558,Z1560,(R Z2483 u110 110),Z3635⟩,⟨(R u20 Z943 20),(R u100 Z1845 100),Z2771,Z3925⟩,⟨(R u85 Z1167 85),(R u120 (R u100 Z2054 100) 120),(R u121 Z2978 121),Z4123⟩⟩,⟨⟨Z396,(R u21 Z1461 21),Z2332,Z3424⟩,⟨Z674,Z1597,(R (R Z2563 u58 58) u178 178),Z3692⟩,⟨(R u20 Z993 20),(R u101 Z1889 101),(R (R Z2829 u53 53) u56 56),Z3953⟩,⟨(R u120 Z1224 120),(R u121 Z2109 121),Z3052,Z4151⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
