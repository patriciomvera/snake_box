import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2756143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375461) (lf 57349) (lf 57349)) (lf 10805829785) (lf 34638576148511) (lf 1908967)) (node (node (lf 11342585993) (lf 116558433779736) (lf 11342585993) (lf 11342585993)) (lf 1035927981531652230) (lf 14430101703) (lf 1728691)) (node (node (lf 46731190509573) (lf 116560312827956) (lf 46731190509573) (lf 46731190509573)) (lf 35737416622121) (lf 1744981) (lf 3416479)) (node (node (lf 17044376608787) (lf 16643981419) (lf 17044376608787) (lf 17044376608787)) (lf 104465887019174) (lf 14832803997) (lf 3473719))) (node (node (node (lf 4630618117) (lf 3260783) (lf 4630618117) (lf 4630618117)) (lf 417827) (lf 12819292319) (lf 1941739)) (node (node (lf 25840603750407) (lf 116558702215196) (lf 25840603750407) (lf 25840603750407)) (lf 1044931881915957384) (lf 1044953874094915720) (lf 16712106216)) (node (node (lf 99516339626117) (lf 136351656640566) (lf 99516339626117) (lf 99516339626117)) (lf 106114751766673) (lf 22951944262) (lf 3227925)) (node (lf 981886983952621714) (lf 16845889723) (lf 1769632) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (lf 99517145063557) (lf 106115624304800) (lf 9298226494919463764140)) (node (node (lf 97317584773257) (lf 126454441230366) (lf 97317584773257) (lf 97317584773257)) (lf 4094009381) (lf 1794243) (lf 8389615709)) (node (node (lf 118209782161559) (lf 15301640259) (lf 118209782161559) (lf 118209782161559)) (lf 12550840499) (lf 1777877) (lf 3326241)) (node (lf 8117414157133615890572) (lf 68723839311901) (lf 13134568226422339960868) (lf 3293515))) (node (node (node (lf 13745036271621) (lf 13087408144) (lf 13745036271621) (lf 13745036271621)) (lf 56628540203047) (lf 11953868503918561476612) (lf 15973843120)) (node (node (lf 12013756563) (lf 98967321215016) (lf 12013756563) (lf 12013756563)) (lf 3288719399) (lf 6376005711) (lf 2048238)) (node (node (lf 1261025489527668744) (lf 136353669906516) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 134702322458773) (lf 16846119067) (lf 3244331)) (node (lf 1318945) (lf 106115557073053) (lf 13208364209366475784230) (lf 3539287)))) (node (node (node (node (lf 1106053) (lf 3539301) (lf 1106053) (lf 1106053)) (lf 88521223381137) (lf 106115691405471) (lf 1908965)) (node (node (lf 15944059559941) (lf 10201423896) (lf 15944059559941) (lf 15944059559941)) (lf 26940786663433) (lf 14430036103) (lf 16712114389)) (node (node (lf 86321931657363) (lf 12080472116) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605713) (lf 186922681532436) (lf 3178761)) (node (node (lf 10404369013426366930962) (lf 138555109113976) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 855784546461073558) (lf 139103053717709) (lf 3277117))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (lf 55528357437477) (lf 4362592317) (lf 1941613)) (node (node (lf 96217938927759) (lf 10469859356) (lf 96217938927759) (lf 96217938927759)) (lf 483375) (lf 745549) (lf 8389615707)) (node (node (lf 6641530511650192507012) (lf 116561118134336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12953460905) (lf 118761685827734) (lf 3473689)) (node (lf 33537319477269) (lf 1548349) (lf 106993846205060452603936802) (lf 3293509))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (lf 125906229502117) (lf 1597507) (lf 16040911055)) (node (node (lf 792721505079378060) (lf 11274616867) (lf 792721505079378060) (lf 792721505079378060)) (lf 90673421238059478307602444) (lf 6241755205) (lf 8389501021)) (node (node (lf 100615985488007) (lf 876611) (lf 100615985488007) (lf 100615985488007)) (lf 12550824083) (lf 136903762026649) (lf 3260709)) (node (lf 10551816850933027127310) (lf 68723570745373) (lf 8707908163813707907236) (lf 3260753))) (node (node (node (lf 9740061023700435124228) (lf 126453501706256) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 88859811120685952352403462) (lf 13758931077) (lf 1007667)) (node (node (lf 15944596496403) (lf 13087604776) (lf 15944596496403) (lf 15944596496403)) (lf 7449468967) (lf 6375989263) (lf 16779165886)) (node (node (lf 1261025489527668744) (lf 14362173526) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1098977826827436180) (lf 51133398294557) (lf 3178801)) (node (lf 18144022437905) (lf 139100905971885) (lf 1071984270166999206) (lf 3293533)))) (node (node (node (node (lf 1597575) (lf 3506535) (lf 1597575) (lf 1597575)) (lf 10805813393) (lf 12953575607) (lf 2040041)) (node (node (lf 86321394720901) (lf 86871887822876) (lf 86321394720901) (lf 86321394720901)) (lf 10920940888539839889416) (lf 127008023044231) (lf 16980549813)) (node (node (lf 117108525670547) (lf 12214362166) (lf 117108525670547) (lf 117108525670547)) (lf 97318524493969) (lf 9003002018649834406084) (lf 3244301)) (node (lf 120407060603027) (lf 4228341811) (lf 52232909938719) (lf 3326271))) (node (node (node (lf 11074117765) (lf 3375481) (lf 11074117765) (lf 11074117765)) (lf 55528894341157) (lf 4362575905) (lf 13429788191944845393964)) (node (node (lf 113810124955783) (lf 98966650126366) (lf 113810124955783) (lf 113810124955783)) (lf 1433773) (lf 876635) (lf 2072827)) (node (node (lf 87421443301523) (lf 12885778496) (lf 87421443301523) (lf 87421443301523)) (lf 1466419) (lf 136903762043093) (lf 3326235)) (node (lf 85837127663781805736280076) (lf 33539064504349) (lf 59930162520133) (lf 3227975))) (node (node (node (lf 11208351879) (lf 83572547584016) (lf 11208351879) (lf 11208351879)) (lf 1026915284316102788) (lf 1614019) (lf 16040714415)) (node (node (lf 3422724115) (lf 1597475) (lf 3422724115) (lf 3422724115)) (lf 12684992677) (lf 100344827939109294114897932) (lf 14020088513050138345532)) (node (node (lf 6715326495144419672198) (lf 16644595832) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33538661720085) (lf 1794139) (lf 3227943)) (node (lf 105014166282383) (lf 106115557187741) (lf 1892455) (lf 3424597))) (node (node (node (lf 10268778631) (lf 86871619387416) (lf 10268778631) (lf 10268778631)) (lf 100616656707719) (lf 125908377247941) (lf 2007267)) (node (node (lf 46731190509587) (lf 126455112319016) (lf 46731190509587) (lf 46731190509587)) (lf 11879702671) (lf 184723389923404) (lf 3187075)) (node (node (lf 88520954912905) (lf 126459138850916) (lf 88520954912905) (lf 88520954912905)) (lf 34638307680295) (lf 12839492372788972978204) (lf 3375413)) (node (lf 35736342732825) (lf 9298023808194401632412) (lf 1908841) (lf 3277151)))) (node (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (lf 12953329809) (lf 105015911309471) (lf 893035)) (node (node (lf 95118293049477) (lf 100066027552796) (lf 95118293049477) (lf 95118293049477)) (lf 792726454291169416) (lf 15638143113) (lf 9298276040562678857908)) (node (node (lf 117108525703317) (lf 125356540198966) (lf 117108525703317) (lf 117108525703317)) (lf 11879702673) (lf 9003002018649834291348) (lf 3358995)) (node (lf 837756402579759250) (lf 12819341499) (lf 1802456) (lf 3440961))) (node (node (node (lf 13221798021) (lf 3473785) (lf 13221798021) (lf 13221798021)) (lf 88255274414894044026257412) (lf 106115691323553) (lf 16980484301)) (node (node (lf 26940249612297) (lf 13087522846) (lf 26940249612297) (lf 26940249612297)) (lf 1417261) (lf 1925325) (lf 2056379)) (node (node (lf 100615985504407) (lf 14227767363) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 14564384921) (lf 3522845)) (node (lf 6936696433977169445004) (lf 35738221977629) (lf 13134568226422340206660) (lf 3162443))) (node (node (node (lf 7305658333200028598407) (lf 92368640737296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628003282983) (lf 1613893) (lf 16040960177)) (node (node (lf 14161191059) (lf 15435874339) (lf 14161191059) (lf 14161191059)) (lf 15906349229) (lf 15906611405) (lf 1139548161054703804)) (node (node (lf 7896026205551422750854) (lf 125358553464916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1387141674136010772) (lf 6376087579) (lf 3457321)) (node (lf 7010483411371519295630) (lf 139100906021021) (lf 13208364209916567371846) (lf 3359063))) (node (node (node (lf 92919001325701) (lf 100065759117336) (lf 92919001325701) (lf 92919001325701)) (lf 127005875364007) (lf 1630279) (lf 2056403)) (node (node (lf 46731190542357) (lf 100067638165556) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 14295916691) (lf 3260675)) (node (node (lf 972861642219094152) (lf 138553766936676) (lf 972861642219094152) (lf 972861642219094152)) (lf 170428463505446) (lf 139103053766869) (lf 3506485)) (node (lf 10625612834976674545680) (lf 35738356244511) (lf 66527500738601) (lf 3162467))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (lf 106113677910161) (lf 34638307647519) (lf 15638257833)) (node (node (lf 11342651529) (lf 117657945423896) (lf 11342651529) (lf 11342651529)) (lf 1384489) (lf 15503843527) (lf 1126034062429536434)) (node (node (lf 46732801187861) (lf 117659824472116) (lf 46732801187861) (lf 46732801187861)) (lf 26941189333009) (lf 51132995510293) (lf 3514795)) (node (node (lf 32437673631771) (lf 16644923512) (lf 32437673631771) (lf 32437673631771)) (lf 104465887019158) (lf 16980353229) (lf 3506487))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (lf 811043) (lf 12819226783) (lf 1958123)) (node (node (lf 9961593105864873598982) (lf 117658213859356) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1044931881915941000) (lf 127557845958792) (lf 16712106200)) (node (node (lf 117108525670533) (lf 138550679928886) (lf 117108525670533) (lf 117108525670533)) (lf 12953460909) (lf 118761685926086) (lf 3293461)) (node (lf 1286173) (lf 12550824091) (lf 14765719712) (lf 3178821))) (node (node (node (lf 4764852231) (lf 3309947) (lf 4764852231) (lf 4764852231)) (lf 125906229469349) (lf 869299194305052832) (lf 1957999)) (node (node (lf 6493974569610265067656) (lf 10604077086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7315234853) (lf 1053962173398220994) (lf 8389615677)) (node (node (lf 100615985488019) (lf 15302418532) (lf 100615985488019) (lf 100615985488019)) (lf 12148170899) (lf 16711885013) (lf 3178789)) (node (lf 1302559) (lf 33538661785629) (lf 130307766132933) (lf 3342667))) (node (node (node (lf 22541666164741) (lf 116557896908816) (lf 22541666164741) (lf 22541666164741)) (lf 56628540137479) (lf 11953940561512599404548) (lf 15973810352)) (node (node (lf 14161240211) (lf 100066832859176) (lf 14161240211) (lf 14161240211)) (lf 4228259887) (lf 6375989319) (lf 16779165886)) (node (node (lf 153933775577108) (lf 138552693194836) (lf 153933775577108) (lf 153933775577108)) (lf 846776247694688404) (lf 1126020867820241050) (lf 3260715)) (node (lf 18144022470681) (lf 139101174472877) (lf 128108608413863) (lf 3178845)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 12953575611) (lf 15638241449)) (node (node (lf 24740957921293) (lf 15771828248) (lf 24740957921293) (lf 24740957921293)) (lf 57727112241161) (lf 15503777927) (lf 16712114357)) (node (node (lf 99516071190675) (lf 136351522422836) (lf 99516071190675) (lf 99516071190675)) (lf 35737416572945) (lf 1531274456545656852) (lf 3227913)) (node (lf 10404369013426501148690) (lf 1531963) (lf 139103053717661) (lf 3211583))) (node (node (node (lf 10000343173) (lf 3391859) (lf 10000343173) (lf 10000343173)) (lf 29139809902597) (lf 35738356162593) (lf 68726792429645)) (node (node (lf 113810124972175) (lf 136349911810076) (lf 113810124972175) (lf 113810124972175)) (lf 876591) (lf 876621) (lf 8389615675)) (node (node (lf 7822122132367603810436) (lf 117660629778496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879653521) (lf 118211594469526) (lf 3490073)) (node (lf 51131384602653) (lf 35738222026805) (lf 15504023779) (lf 3342661))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (lf 125905692565637) (lf 565315) (lf 16040911023)) (node (node (lf 792721505079378056) (lf 12080021539) (lf 792721505079378056) (lf 792721505079378056)) (lf 11879686309) (lf 7315497029) (lf 8389500989)) (node (node (lf 118208171532423) (lf 1925187) (lf 118208171532423) (lf 118208171532423)) (lf 1482805) (lf 2040025) (lf 3309861)) (node (lf 88521357615255) (lf 95507501207548606221221916) (lf 9003056068993060733092) (lf 3342673))) (node (node (node (lf 92918464454791) (lf 136349106503696) (lf 92918464454791) (lf 92918464454791)) (lf 100617059377319) (lf 15369674949) (lf 811059)) (node (node (lf 29138736029715) (lf 116559507521576) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 16040714439) (lf 8389599297)) (node (node (lf 88520954929301) (lf 15772336214) (lf 88520954929301) (lf 88520954929301)) (lf 9002857884217955877012) (lf 68725718556749) (lf 3162419)) (node (lf 35736342749209) (lf 139100905971869) (lf 1044962122311188646) (lf 3342685)))) (node (node (node (node (lf 1597587) (lf 3539303) (lf 1597587) (lf 1597587)) (lf 12953329821) (lf 106115691307167) (lf 16712016041)) (node (node (lf 95117487743109) (lf 10469269532) (lf 95117487743109) (lf 95117487743109)) (lf 10920940892388331929608) (lf 8486466157489704943750) (lf 16443547861)) (node (node (lf 117110136283283) (lf 13087719478) (lf 117110136283283) (lf 117110136283283)) (lf 11879702697) (lf 8117540287063797563540) (lf 3211535)) (node (lf 120409073885339) (lf 4228341787) (lf 52232641437727) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3408249) (lf 13221601413) (lf 13221601413)) (lf 55528357404677) (lf 4362477601) (lf 16980484325)) (node (node (lf 927837190414786694) (lf 100066161770526) (lf 927837190414786694) (lf 927837190414786694)) (lf 1532077) (lf 12175328519692063703106) (lf 16980599003)) (node (node (lf 100615582834835) (lf 15772155968) (lf 100615582834835) (lf 100615582834835)) (lf 3691421747) (lf 119311441764505) (lf 3391773)) (node (lf 85837127663780156267462668) (lf 68723570860085) (lf 55531981545509) (lf 3260743))) (node (node (node (lf 11208417415) (lf 85771570872336) (lf 11208417415) (lf 11208417415)) (lf 1026919682631049348) (lf 1630403) (lf 16040911055)) (node (node (lf 1234013787435204627) (lf 14227767331) (lf 1234013787435204627) (lf 1234013787435204627)) (lf 11611185293) (lf 14832738501) (lf 139104664395965)) (node (node (lf 7895918115861830975622) (lf 16912449603) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1387141674136125476) (lf 6376104027) (lf 3309863)) (node (lf 105014032031895) (lf 139101174472891) (lf 57731273482311) (lf 3473749))) (node (node (node (lf 11342520455) (lf 10200834072) (lf 11342520455) (lf 11342520455)) (lf 127005875314855) (lf 117111747289221) (lf 2007251)) (node (node (lf 46732801122323) (lf 11275165736) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 184723389923344) (lf 3195139)) (node (node (lf 720660063086346376) (lf 15301697636) (lf 720660063086346376) (lf 720660063086346376)) (lf 1396149973036711974) (lf 14832853205) (lf 3391797)) (node (lf 35736342732817) (lf 9298010295745849426076) (lf 66527500755045) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (lf 7084274890716363292816) (lf 12819325111) (lf 909419)) (node (node (lf 918820095555379332) (lf 105563585773596) (lf 918820095555379332) (lf 918820095555379332)) (lf 1044931881915957412) (lf 127557845958852) (lf 2039929)) (node (node (lf 99516071190661) (lf 126456051843126) (lf 99516071190661) (lf 99516071190661)) (lf 106114751766697) (lf 1761367) (lf 3490067)) (node (lf 981871590655615122) (lf 12685107355) (lf 14765719712) (lf 3473729))) (node (node (node (lf 7231862348606289805445) (lf 3506553) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413531813) (lf 106115557105825) (lf 16980484269)) (node (node (lf 82209907356971112272592904) (lf 116558836432926) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 3288703013) (lf 1695939) (lf 16846119099)) (node (node (lf 118208171548823) (lf 14228676692) (lf 118208171548823) (lf 118208171548823)) (lf 3691405331) (lf 16711885015) (lf 3522847)) (node (lf 8117288054694580748428) (lf 68723839311925) (lf 13134568226422340206628) (lf 3195211))) (node (node (node (lf 1122313) (lf 98965710602256) (lf 1122313) (lf 1122313)) (lf 30239321546759) (lf 55531042086981) (lf 16040927409)) (node (node (lf 10403111059) (lf 1925155) (lf 10403111059) (lf 10403111059)) (lf 15906218125) (lf 14832738445) (lf 1139548161054572732)) (node (node (lf 1253401) (lf 126458065109076) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 16846135515) (lf 3522857)) (node (lf 855771900802187406) (lf 106115557138605) (lf 13208364209916567371814) (lf 3408215))) (node (node (node (lf 10268778629) (lf 105563317338136) (lf 10268778629) (lf 10268778629)) (lf 127005875298439) (lf 56630687948871) (lf 2056371)) (node (node (lf 29138736029701) (lf 105565196386356) (lf 29138736029701) (lf 29138736029701)) (lf 16040583343) (lf 14698602707) (lf 3293443)) (node (node (lf 972865490711134344) (lf 15435915366) (lf 972865490711134344) (lf 972865490711134344)) (lf 1396149973036711974) (lf 139103053766813) (lf 3522869)) (node (lf 106113677910173) (lf 35738356211759) (lf 15638257893) (lf 3195235))))) (node (node (node (node (node (lf 155655) (lf 3457381) (lf 155655) (lf 155655)) (lf 10805829777) (lf 11732417495893935505438) (lf 15638257833)) (node (node (lf 6198790635083801870468) (lf 125354526933016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786663461) (lf 13893165191) (lf 16980582645)) (node (node (lf 46732801122309) (lf 125356405981236) (lf 46732801122309) (lf 46732801122309)) (lf 35737416605737) (lf 186923151433796) (lf 3547567)) (node (node (lf 50029859676187) (lf 16912449643) (lf 50029859676187) (lf 50029859676187)) (lf 100617260679318) (lf 14832738461) (lf 3522871))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (lf 1351717) (lf 7084410014100092207262) (lf 1925347)) (node (node (lf 87420906365063) (lf 125354795368476) (lf 87420906365063) (lf 87420906365063)) (lf 483373) (lf 127557845942408) (lf 16712007896)) (node (node (lf 117110136348821) (lf 12885450816) (lf 117110136348821) (lf 117110136348821)) (lf 11879686289) (lf 118761685926038) (lf 3375385)) (node (lf 33537051025429) (lf 16845856923) (lf 1859683) (lf 3227973))) (node (node (node (lf 4765048839) (lf 3342715) (lf 4765048839) (lf 4765048839)) (lf 125905424130181) (lf 106115624206496) (lf 1648378493627121710)) (node (node (lf 720655664502898824) (lf 136350046027806) (lf 720655664502898824) (lf 720655664502898824)) (lf 4094009357) (lf 1679437) (lf 68727732019293)) (node (node (lf 118208171532435) (lf 15435874371) (lf 118208171532435) (lf 118208171532435)) (lf 12550856883) (lf 14564368537) (lf 3195173)) (node (lf 52231030448159) (lf 68723570810925) (lf 9003074085041039229124) (lf 3457357))) (node (node (node (lf 22541666230281) (lf 117657408552976) (lf 22541666230281) (lf 22541666230281)) (lf 88858040197222780681601030) (lf 14295867589) (lf 15839592624)) (node (node (lf 7748434236364146507923) (lf 105564391079976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449485359) (lf 7449731143) (lf 2048190)) (node (node (lf 153933305774088) (lf 125358687682646) (lf 153933305774088) (lf 153933305774088)) (lf 1098981675319574692) (lf 1810525) (lf 3309867)) (node (lf 18144022470673) (lf 139101174472861) (lf 131407143297191) (lf 3244381)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (lf 10805813401) (lf 106115691372719) (lf 136904835899561)) (node (node (lf 42333143965709) (lf 136349643374616) (lf 42333143965709) (lf 42333143965709)) (lf 26940786647049) (lf 127008023109831) (lf 16980549861)) (node (node (lf 117108257235091) (lf 138550545711156) (lf 117108257235091) (lf 117108257235091)) (lf 11215908654132681342992) (lf 1531274456545656852) (lf 3326217)) (node (lf 87421711769747) (lf 4228358203) (lf 139103053652125) (lf 3244351))) (node (node (node (lf 11074084997) (lf 3539315) (lf 11074084997) (lf 11074084997)) (lf 55528894308389) (lf 4362592289) (lf 68726792429613)) (node (node (lf 113811198713999) (lf 138548935098396) (lf 113811198713999) (lf 113811198713999)) (lf 876603) (lf 745551) (lf 8255135803)) (node (node (lf 7822230220957683957892) (lf 125357211287616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953460881) (lf 14564384981) (lf 3522841)) (node (lf 85835946946058649289785356) (lf 35738222026781) (lf 1053968771944571074) (lf 3162439))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (lf 125906229436549) (lf 581699) (lf 1958095)) (node (node (lf 792721505079361672) (lf 12214255651) (lf 792721505079361672) (lf 792721505079361672)) (lf 12685025453) (lf 5167947789) (lf 8389369917)) (node (node (lf 118209782210711) (lf 1597547) (lf 118209782210711) (lf 118209782210711)) (lf 33538661834773) (lf 1777817) (lf 3326245)) (node (lf 105014166282395) (lf 95509714830349899919622172) (lf 9003074083391570215076) (lf 3375445))) (node (node (node (lf 9731907719) (lf 138548129792016) (lf 9731907719) (lf 9731907719)) (lf 96218610196615) (lf 14295801989) (lf 203417839222834)) (node (node (lf 46730922074131) (lf 117659019165736) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 16040714383) (lf 25770819648)) (node (node (lf 88520954929289) (lf 136353804124246) (lf 88520954929289) (lf 88520954929289)) (lf 1098981675319459988) (lf 51132995575837) (lf 3277107)) (node (lf 35736342749201) (lf 139100905906333) (lf 1071984270166769830) (lf 3162463)))) (node (node (node (node (lf 106662426886276) (lf 3178861) (lf 106662426886276) (lf 106662426886276)) (lf 10805780625) (lf 12953575599) (lf 1908905)) (node (node (lf 95118293082253) (lf 92369446043676) (lf 95118293082253) (lf 95118293082253)) (lf 10920940892388331913224) (lf 14564253893) (lf 16443547829)) (node (node (lf 86321931657349) (lf 116560447045686) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783057) (lf 9003002018649834406036) (lf 3457297)) (node (lf 102815008776339) (lf 8254906427) (lf 1576312102422429726) (lf 3375425))) (node (node (node (lf 11074183301) (lf 3424633) (lf 11074183301) (lf 11074183301)) (lf 88253503491431971867082756) (lf 11806208975238779502624) (lf 15906676941)) (node (node (lf 927837191354318991) (lf 105563719991326) (lf 927837191354318991) (lf 927837191354318991)) (lf 1532079) (lf 1695949) (lf 16980598971)) (node (node (lf 118207768879251) (lf 136352327729216) (lf 118207768879251) (lf 118207768879251)) (lf 3959857203) (lf 1777879) (lf 3440925)) (node (lf 85837127663781805736230924) (lf 68723570860061) (lf 57731139018789) (lf 3293511))) (node (node (node (lf 13355901063) (lf 86871082516496) (lf 13355901063) (lf 13355901063)) (lf 1368103) (lf 1728707) (lf 16040911023)) (node (node (lf 10134659219) (lf 14362001443) (lf 10134659219) (lf 10134659219)) (lf 15906218149) (lf 15906480325) (lf 139104127525053)) (node (node (lf 7896026205551489900690) (lf 16913031292) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1387141674136125460) (lf 8255152219) (lf 3375401)) (node (lf 105014032031887) (lf 103916399665309) (lf 57731273252903) (lf 3490133))) (node (node (node (lf 84122371432581) (lf 92369177608216) (lf 84122371432581) (lf 84122371432581)) (lf 127004935774343) (lf 125908377182341) (lf 2007219)) (node (node (lf 15944596496389) (lf 136350717116456) (lf 15944596496389) (lf 15944596496389)) (lf 12819226791) (lf 14430150867) (lf 3227907)) (node (node (lf 7969714099905612644488) (lf 15772450916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 170428463505458) (lf 16980353243) (lf 3424565)) (node (lf 35736342700049) (lf 1564735) (lf 57731273498665) (lf 3342687)))) (node (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (lf 303139) (lf 12819325087) (lf 876643)) (node (node (lf 918828892453707908) (lf 10469531676) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560081976655523119240) (lf 118760544960648) (lf 25233924200)) (node (node (lf 117108257235077) (lf 12214689846) (lf 117108257235077) (lf 117108257235077)) (lf 97318390276241) (lf 188022797295686) (lf 3522835)) (node (lf 981886983952629915) (lf 16845873339) (lf 14765719712) (lf 3506497))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (lf 95119098552453) (lf 869299194305052832) (lf 15906480301)) (node (node (lf 82209907429036952849072140) (lf 117658348077086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4094042157) (lf 1794255) (lf 2072701)) (node (node (lf 100615582834823) (lf 14362001475) (lf 100615582834823) (lf 100615582834823)) (lf 92484965266054652776169490) (lf 14564384921) (lf 3178785)) (node (lf 8117414157133615939732) (lf 35738221912093) (lf 13134550210374361710628) (lf 3244363))) (node (node (node (lf 13745036271623) (lf 100065222246416) (lf 13745036271623) (lf 13745036271623)) (lf 56628540153895) (lf 46734412128261) (lf 15973843176)) (node (node (lf 12013723795) (lf 16643981347) (lf 12013723795) (lf 12013723795)) (lf 8707709976289488437388) (lf 15906480269) (lf 1139548160517701820)) (node (node (lf 18143619751945) (lf 14227955796) (lf 18143619751945) (lf 18143619751945)) (lf 134702859460773) (lf 14832853147) (lf 3162411)) (node (lf 855771900802154638) (lf 106115557138589) (lf 13208337187768711561254) (lf 3473751))) (node (node (node (lf 11342520453) (lf 10201096216) (lf 11342520453) (lf 11342520453)) (lf 819750800968704134) (lf 56630687883271) (lf 1859795)) (node (node (lf 46730922074117) (lf 12080144436) (lf 46730922074117) (lf 46730922074117)) (lf 16040452239) (lf 14430134419) (lf 3326211)) (node (node (lf 972865490711117960) (lf 136354877866086) (lf 972865490711117960) (lf 972865490711117960)) (lf 105015642841239) (lf 14832804045) (lf 3359031)) (node (lf 10805829789) (lf 35738356211743) (lf 15638257893) (lf 3228003))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12953329823) (lf 106115691405495) (lf 16712016101)) (node (node (lf 1155085) (lf 126454038577176) (lf 1155085) (lf 1155085)) (lf 22542605918217) (lf 15503909063) (lf 16712114405)) (node (node (lf 83417800140907063963435012) (lf 126455917625396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 26941055115281) (lf 186923151433748) (lf 3383707)) (node (node (lf 10404369013426501156891) (lf 16913358972) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 104465886920854) (lf 16980353181) (lf 3178813))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (lf 29140078370853) (lf 1581121) (lf 2056427)) (node (node (lf 113809185431687) (lf 126454307012636) (lf 113809185431687) (lf 113809185431687)) (lf 876589) (lf 647245) (lf 2056315)) (node (node (lf 117110136283269) (lf 13087801408) (lf 117110136283269) (lf 117110136283269)) (lf 106114751733905) (lf 972895731106496662) (lf 3408153)) (node (lf 51131384569883) (lf 9224227824150620029082) (lf 6913040483) (lf 3260741))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (lf 99517413499013) (lf 106115489988768) (lf 1958119)) (node (node (lf 792713258540826760) (lf 138549069316126) (lf 792713258540826760) (lf 792713258540826760)) (lf 7315365933) (lf 5436448837) (lf 68727731888189)) (node (node (lf 118209782145171) (lf 15436636262) (lf 118209782145171) (lf 118209782145171)) (lf 12282388627) (lf 14564368537) (lf 3227941)) (node (lf 52231030431759) (lf 68723570810909) (lf 9003074085041039229092) (lf 3178833))) (node (node (node (lf 9739988966106397196292) (lf 125353990062096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 88859811084653856798556166) (lf 15369609413) (lf 1007715)) (node (node (lf 1220629) (lf 11274838056) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 7449862223) (lf 1949886)) (node (node (lf 153933775577096) (lf 126458199326806) (lf 153933775577096) (lf 153933775577096)) (lf 1098981675319574676) (lf 68725718605909) (lf 3457325)) (node (lf 35736342749213) (lf 103915996946589) (lf 1071984270166999238) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (lf 106113677893777) (lf 106115691372703) (lf 15638241449)) (node (node (lf 9887797121271134789636) (lf 138548666662936) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 10920940892388331929636) (lf 118211393151111) (lf 16980549845)) (node (node (lf 99516339626131) (lf 105565330604086) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783081) (lf 121510330671253) (lf 3178765)) (node (lf 102815008792731) (lf 4094124083) (lf 9298154428528259072156) (lf 3277119))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (lf 55528088969221) (lf 4362575921) (lf 13429720636300764741676)) (node (node (lf 96217938911367) (lf 92369580261406) (lf 96217938911367) (lf 96217938911367)) (lf 10994736881380318609442) (lf 745539) (lf 13946297033705294348346)) (node (node (lf 7822230220957885309060) (lf 126456722931776) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7084346957107568115856) (lf 14564384981) (lf 3195163)) (node (lf 85837127663781805736280084) (lf 68723839311931) (lf 1876069) (lf 3211591))) (node (node (node (lf 10134610055) (lf 3211649) (lf 10134610055) (lf 10134610055)) (lf 810742502202318980) (lf 811075) (lf 1958063)) (node (node (lf 1204243) (lf 12885426211) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 7315628109) (lf 68726792364093)) (node (node (lf 118209782145159) (lf 16643981379) (lf 118209782145159) (lf 118209782145159)) (lf 29140480991253) (lf 16711884953) (lf 3211559)) (node (lf 105014166282391) (lf 106115557187765) (lf 9003074085041038983332) (lf 3391829))) (node (node (node (lf 92919001325703) (lf 85772107743256) (lf 92919001325703) (lf 92919001325703)) (lf 127005338443943) (lf 15369543813) (lf 2056437)) (node (node (lf 29139004465171) (lf 125355600674856) (lf 29139004465171) (lf 29139004465171)) (lf 12819243183) (lf 130855776862350) (lf 3162371)) (node (node (lf 119307280507017) (lf 138552827412566) (lf 119307280507017) (lf 119307280507017)) (lf 1499191) (lf 68725718556701) (lf 3309875)) (node (lf 18143888220177) (lf 7084401006900703232156) (lf 1071983720075411622) (lf 3211615)))) (node (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (lf 12953329817) (lf 12953575583) (lf 16712016041)) (node (node (lf 112710479126669) (lf 98966515908636) (lf 112710479126669) (lf 112710479126669)) (lf 97318121808009) (lf 15637995717) (lf 16443416757)) (node (node (lf 99516339658901) (lf 117659958689846) (lf 99516339658901) (lf 99516339658901)) (lf 12953460911) (lf 9002984002601856041108) (lf 3522833)) (node (lf 120409073868947) (lf 3959840795) (lf 14832836769) (lf 3408193))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (lf 88255274378863047984037892) (lf 106115691421857) (lf 15906676909)) (node (node (lf 927837191354310790) (lf 10603749406) (lf 927837191354310790) (lf 927837191354310790)) (lf 128655344124076) (lf 1679555) (lf 2056411)) (node (node (lf 87421443301511) (lf 138551351017536) (lf 87421443301511) (lf 87421443301511)) (lf 3557187603) (lf 16711885015) (lf 3490077)) (node (lf 103914654638235) (lf 35738221977645) (lf 59930162274341) (lf 3342663))) (node (node (node (lf 13356032135) (lf 9663963152) (lf 13356032135) (lf 13356032135)) (lf 30239724216359) (lf 1859779) (lf 16040960233)) (node (node (lf 10403094675) (lf 15301640227) (lf 10403094675) (lf 10403094675)) (lf 12684992653) (lf 13758931085) (lf 1139548161054703836)) (node (node (lf 7896026205551489900678) (lf 117661971955796) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1387137825643986964) (lf 8255168603) (lf 3408169)) (node (lf 105014031999119) (lf 139100906021045) (lf 56631493189671) (lf 3539285))) (node (node (node (lf 9731907717) (lf 98966247473176) (lf 9731907717) (lf 9731907717)) (lf 100617059360903) (lf 8412670172895966150788) (lf 2056419)) (node (node (lf 29139004497941) (lf 138549740404776) (lf 29139004497941) (lf 29139004497941)) (lf 11745419407) (lf 14698586323) (lf 3252619)) (node (node (lf 972865490711134356) (lf 136354743648356) (lf 972865490711134356) (lf 972865490711134356)) (lf 170427993702438) (lf 14832853149) (lf 3473717)) (node (lf 10625612834976808796184) (lf 35738356244535) (lf 66527500754985) (lf 3514795)))) (node (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (lf 319523) (lf 12819292335) (lf 1007723)) (node (node (lf 1171471) (lf 13087506460) (lf 1171471) (lf 1171471)) (lf 1044928033423917192) (lf 127556637982856) (lf 136905574121688)) (node (node (lf 117110136316053) (lf 15772074038) (lf 117110136316053) (lf 117110136316053)) (lf 11879686313) (lf 22952001623) (lf 3178773)) (node (lf 981886983818403986) (lf 12819325083) (lf 1802400) (lf 3522881))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (lf 125905692598437) (lf 106115624304816) (lf 139104127590573)) (node (node (lf 97316511015049) (lf 125354929586206) (lf 97316511015049) (lf 97316511015049)) (lf 7315267629) (lf 1925327) (lf 8389615725)) (node (node (lf 118207768879239) (lf 14362894422) (lf 118207768879239) (lf 118207768879239)) (lf 12282405043) (lf 136903762043033) (lf 3244321)) (node (lf 8117414155484147122316) (lf 68723839311917) (lf 13134568224772871192612) (lf 3260747))) (node (node (node (lf 22541666164743) (lf 105562780467216) (lf 22541666164743) (lf 22541666164743)) (lf 56627600613383) (lf 55531042021381) (lf 130857723297968)) (node (node (lf 14161207443) (lf 16912449571) (lf 14161207443) (lf 14161207443)) (lf 1433647) (lf 1695823) (lf 1139544861982818492)) (node (node (lf 1261025489527668744) (lf 15772319828) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 134702859460757) (lf 14698569883) (lf 3195179)) (node (lf 855771350710796430) (lf 139101174472885) (lf 13208364209916567142438) (lf 3490135))) (node (node (node (lf 92919001391241) (lf 13087473688) (lf 92919001391241) (lf 92919001391241)) (lf 1035923583082487942) (lf 12027736546106338197510) (lf 1859763)) (node (node (lf 46732801155093) (lf 13087703092) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 14698569875) (lf 3350935)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 16980353237) (lf 3408183)) (node (lf 106113677910169) (lf 35738356146207) (lf 16712016103) (lf 3342691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdb2357c61f0d5d 0xf9c1b1c3630cea 0xe0a4c5c121048e 0x9041b1498d867e) (w 0xb4c0dc498f8242 0x105415b499185a2 0x212440149938816 0x1b7c33786dc9007)) (q (w 0x1b7e07f83548dbb 0xf741b349958666 0x266642687d8932f 0x1c944cdc84d0ef9) (w 0xccc0b18375133b 0x2124423499f81fe 0x172433885ce9343 0x173e33f85e88b93))) (q (q (w 0x1c924d1c6790dc1 0x269e28f89a59332 0x19cc28949a982ce 0x19e428a45138a32) (w 0xdd228cc68f0dae 0x1ac436b49ab8666 0x14924d7c68f135b 0x120429449b18276)) (q (w 0x49c23685169367 0x26de07b8354936b 0x26e648686331209 0x26ee4b1863312b1) (w 0x26f634586911311 0x26fe49b8207118d 0x10262048413056d 0x2232209c5a70bb1)))) (q (q (q (w 0x1cca4e0c54d0a96 0x1ac436d47339092 0x271608f85149387 0x1f663ec884d0f99) (w 0x271e46282071269 0x270a4e4c8490f2d 0x1a444e149cb87be 0x14224e7c3df139b)) (q (w 0x147628e89d18fb2 0x20a638388290cd9 0x274e35883e90db5 0x1dd24eac423056d) (w 0x122402c4775906e 0x275e20b86e480b3 0x276640788270fb9 0xdcc4edc99b0ee1))) (q (q (w 0x277e210838693bb 0xe0a30bc6170d49 0x17c42ed49e18842 0x279642487ce93c7) (w 0x1a8a4f3c4870a4d 0x20dc3e849e98d0a 0x6d428587350fa3 0x27ae23285108e6b)) (q (w 0x14a24f6c6b10db1 0x1a5c4e249ef8912 0x1cbe420872e938b 0xd624f8c99b0f29) (w 0x1dd621a87990eea 0xada4f9c6110d49 0x47c45049f58476 0xc6c15b49f7912e))))) (q (q (q (q (w 0x27ee4af899293f3 0x111a4fec4650a25 0x1df41b949ff8652 0x280619983568efb) (w 0x1cda501c6330db9 0x1a3c4b047038e06 0x47c48647378d0a 0x1a3c4804a0592c6)) (q (w 0x1fcc3e04a078d22 0x282615784b30eca 0xe12505c64f056d 0xd0c1b34a0d84e2) (w 0xca421f4a0f8226 0x284e24480149423 0x197a50ac23b06c5 0x28663198a178c9e))) (q (q (w 0x1a4450dc3df0db5 0x27764ee8a00943b 0x287e3b988491065 0x2772510c4f50a29) (w 0x15c14f49dd8666 0x289633585bc9447 0x289e1f586910db5 0x27dc08b81191201)) (q (w 0x28a6347851493ef 0x1dca515c2cb056d 0x254400a4a2d9092 0x163431c86dc92a3) (w 0x1f543fb8778945f 0x201441387d29463 0x28d62de85091467 0xd9a51bc6b1144d)))) (q (q (q (w 0x106c15b4a3987d6 0x1f563fb87d49477 0x284a51ec21711f5 0x85c4954a1388a6) (w 0x290631486dc947f 0x20ca41ac8371069 0x2134405483793ca 0x291634083849487)) (q (w 0xaba523c5830b31 0x15fc4e147658eca 0x8042d04a498d1e 0x29362ae859c9497) (w 0x1972527c587144d 0x6442b14a5189aa 0xc7c1514a5389fe 0xc6c11d82a294ab))) (q (q (w 0x2966194844494af 0x18ec52dc31f0cc9 0x22e645c801494bb 0x28e619f86911471) (w 0x297e30a83290541 0x298610583e5088d 0x5f2423c9c9108d 0x11ac2e549c9822a)) (q (w 0x299635d868294c7 0x1bd2533c6b10dc1 0x29a60038761105e 0x29ae1eb83e9056d) (w 0xda2536c0270521 0xccc1a949f593ea 0x29c641787bc94df 0xd9a539c33f06d1)))))) (q (q (q (q (q (w 0xccc1b94a758752 0x31604b80c494ef 0x29e61ec83ed056d 0x1bf253dc22d0b79) (w 0xd0c07246fd8dfe 0x1c043e785048dff 0x106416882b694fb 0xcfc4c6836906ce)) (q (w 0x2a061a2868294ff 0x1e0c541c7f70fbd 0x2a1e116828e950b 0x1a0a544c345056d) (w 0x101c2204a8b8d66 0x2a3e34286a0951b 0x110a548c78306f1 0xb3c32e4a938752))) (q (q (w 0x19bc3704a958cc6 0x190254cc6a1152f 0xada54dc65d152a 0x2a141bb4a9d8d72) (w 0x1cb6382872c953f 0x111c22283e10811 0x3e444b4aa183f6 0x2a9634586a09547)) (q (w 0x1a3e8c7d11095 0x1df237ac6f70dea 0xbb421f46f78e0e 0x2a241c1470785ea) (w 0xcfc1b2477d84f2 0x1d6e382875a9097 0x28023c2c7050f09 0x1c143bd4aa781fe)))) (q (q (q (w 0x1dee53482ae8e0b 0xaba534c2491095 0x1ef425947618ec2 0x2aa61e782b68f7b) (w 0x2aae1f383d5056d 0x27d2556c9331136 0x27d6313867b073a 0x1c9a557c6330b8d)) (q (w 0xd9a3b9c7731092 0x3fc1ab4ab185a2 0x2a8e07f8aa29567 0x171a55ac33106d5) (w 0x26740b34ab78c7e 0x2ae64f28726933b 0x1bbc0034abb8a12 0x1f3c28346ef8de2))) (q (q (w 0x209c3ac46f18e02 0x14823acc7290e03 0x26960b187cf934a 0x1b8a54fca9f0a41) (w 0x189c54e4abd8822 0x2afe55c8162953b 0x2ae42834ac18a0e 0x8741108ab29587)) (q (w 0x2b1603288649567 0x10f2563c4590a09 0xff41bc443d8406 0x2b2e35886e29593) (w 0xdda566c3f506f1 0x11d42e54acf8666 0x2b4e04a80c895a3 0x144a56ac3250191))))) (q (q (q (q (w 0xd1c3414ad788ea 0x10743744ad989f2 0x243c13988e495b7 0x2b7e426875495bb) (w 0x1a0a570c0e70a0d 0x30a571c3a50746 0x1ae456d4ae585ee 0x2ce17b80b295b7)) (q (w 0x1482573c08302f9 0xdee1bd8a85950a 0xfc2554c3db1551 0x153c3524ae985a2) (w 0x2bb64ed835495d7 0x178e2f285e31531 0x77a54cc75b051d 0x77e20c8143032a))) (q (q (w 0x2bbe1ab866b0b75 0x2262578c2f7016d 0x15bc2834af381f2 0x1a8a57bc0f915eb) (w 0x181c3504af98a86 0x2bf629b86a295f7 0x19ec57fc2cb06c9 0x1112580c2cf0db2)) (q (w 0x6145044b03862e 0x195c16e41858306 0x1a2457c42dd8646 0x2c0048152960b) (w 0x2bf63458afc960f 0x149a584c4fb0a45 0x2542585c14709fa 0xb2c1b14b0d828e)))) (q (q (q (w 0x10443724b0f888e 0x147c3ec85069623 0xf7c4c38aa89627 0xf441f082b6930f) (w 0x2c5619182b687a3 0x6e40e085770341 0x2c661918446962f 0xd92561cac302c1)) (q (w 0x2c6e159834104a2 0xe1258ec213088d 0x254258fc05500ae 0xd9c42580d5006a) (w 0x152c4f94b21867e 0x2c9612a85da9647 0x5ea593c55d033d 0x1f642904b298096))) (q (q (w 0x5f401683689657 0x20442ee4b2d8236 0x1f7e3ef866b0fee 0x2cbe081856f0a15) (w 0x1114223840d07a1 0xadc1e88a8c9663 0x2a365988323062e 0xdea598c3171551)) (q (w 0x2c621bdc5210fbe 0x160c2d147df87b6 0x1f463e886d09633 0x203a599c6290db1) (w 0x2b7c405480f904e 0xbb409e827e9017 0x272256fc3810706 0x190c3704b3580f6))))))) (q (q (q (q (q (q (w 0x2ce636485c0966f 0x5da402c8271009 0x2ba259dc17b0056 0x2ba61b483670732) (w 0xd9a59ec2ed0889 0x39c36d8b3f8cf6 0x2d0628285090aca 0x89433d8b330b81)) (q (w 0x2c52599c36d06ce 0x11042238407081a 0x2d0e0c783a6962b 0x16f25a2c4110701) (w 0x14c13e4b4788b2 0x1b625a4c2f506fe 0x14e40bd4b4b8c66 0x2d3e0738362969b))) (q (q (w 0xd04515c2ef1455 0xdb6223836706da 0x172a5a8c11f0a2d 0x19dc3714b53805e) (w 0x2c0e4c98b0296ab 0x2d5e338867f06c9 0xda25acc6470dc1 0x2d425adc6710cfe)) (q (w 0x198a5aec69709ea 0x1bf40034b5f8c12 0x6d404581848dfb 0xe025b0c1e5035e) (w 0x2af259ec40d167a 0x9ec1c24abd8cde 0x11142068aa896c7 0x191c13f4b65888e)))) (q (q (q (w 0x2d9e37183810c9e 0xfc251dc41f1475 0x9341b44b69856a 0x190c3714b6b8d2a) (w 0x2dbe17c838096db 0x2dc6358841f0dc6 0xcfc4c682f50709 0x2dd635a82b716e7)) (q (w 0xda25bbc5a70bb5 0x240ac4ab19562 0xfd45b64b798016 0x1e7e3d0879e96db) (w 0x26325bdc2ed070d 0x169c2ee4b7d9476 0x2e06208898c96ff 0x29aa5c1c0ab09dd))) (q (q (w 0x1b8a5c2c33f16e2 0x11ac1284b87953a 0x2e2e34586a29713 0x30a5c6c6010945) (w 0x5525c7c04b00a2 0x11120aac157001e 0x4aa0abc2070812 0x1452204c00f0012)) (q (w 0xbcc54e4b918afe 0xf8c1e982b69727 0x2e5e0818af4972b 0xfce15882b507e5) (w 0x179a5ccc67b0dc5 0x2dec2224b9b8b56 0xc5c5ca4b7b881a 0x2e7e0178516973b))))) (q (q (q (q (w 0x167239dc7a10e75 0x122c5c64ba18aca 0x1b943278a9c971b 0xfd43724ba38dce) (w 0x19a43538375174b 0x12cc53887a4974f 0x4e44f047a588c6 0x27545d14a71867e)) (q (w 0x2c524eac64715b6 0x173256dcb651662 0x1b92598c6d70cee 0x2d9654e82b7083a) (w 0xdb433d86210db1 0xdb61ef844106ce 0xc601882d304a1 0x2ca578c05115e1))) (q (q (w 0x114c24940b380a2 0x16b622b85ac8927 0x26ca23bc45108ed 0x188432049b38a6a) (w 0x2ea6345884a8c83 0x2d72539c68b14e5 0x45c4cb4b5d8a66 0x18c630c8630932f)) (q (w 0x992317c6190c5d 0x87c1344265843e 0x99e10f826684d3 0x118a19ec2210679) (w 0x113423f44638896 0x8d610e823488ff 0x1182322c61b0c89 0x18742d444618896)))) (q (q (q (w 0x8de10e82368b53 0x274a11cc21d0471 0x14d44f749d38d22 0x298e3498a629757) (w 0x2b4255bc68d156d 0x1a5c5a84ad18d26 0x2cc63468b3096a3 0x27d2580c3e91601)) (q (w 0x2dcc53f49f58cde 0x2d063488b4094ff 0x1a599c6911665 0x1bcc00346fb8df6) (w 0x1e37c80068de7 0x34a37cc71901a5 0x1c7406947198e36 0x1c6e3ae82ae81a7))) (q (q (w 0xaba38ec75f055d 0x1d9c16442af8ec6 0x1d763b6833c8593 0xcf23afc76f0679) (w 0x1ee4259433d8ed6 0x1d9e3dd84b28ec7 0x12ca3b5c7bf0965 0x1f0c259476d8f82)) (q (w 0x13463e284d08967 0x16a23b7c7fd0b51 0x1fec2d447b98ffe 0x16a63fc85a88f77) (w 0x19b23dfc82b0cd9 0x2114357466d905a 0x1abe42186ae8f83 0x1efa37cc84d0df1)))))) (q (q (q (q (q (w 0x209c38a47bf9092 0xb2641382c88e2b 0x1caa268c82709a1 0x1fdc38c472b8fee) (w 0x1ce63d087388e33 0x34a38bc7a10e2d 0x20fc3d640d38f42 0x1eb641f87ec8f43)) (q (w 0xcf238dc83f0e35 0x20fc3b1433d907e 0x16a641f85a88ec7 0x1bca3a2c8410e89) (w 0x210438e46f39082 0x1d9e42087668e3b 0x1c2a3ddc8410f75 0x20bc390470b905e))) (q (q (w 0x1d1e41787468e43 0x1ec23a8c82f0ea1 0x20bc3b747b1905e 0x1d2641187488edf) (w 0x1e9a3e1c8231041 0x208c3d947a79046 0x1f1641187c88f67 0xaba003c823000d)) (q (w 0x208c3b542af9046 0x1c8e3f987228ed7 0x1ed23d4c7f30f51 0x1fcc3f447b58fe6) (w 0x1bee3f986fa8f93 0x1e423b6c7f30ed9 0x1e4c3a647918f26 0x1cc63c987308e9b)))) (q (q (q (w 0x1d02386c7930e19 0x12ec00a47418f26 0x115622a80148977 0x52228c4510029) (w 0x253400a479391a2 0x112622480148fd3 0x52229c4530029 0x12dc00a445788ae)) (q (w 0x13062608014896f 0x523f6c8e90029 0x24ec00a47f39286 0x1fe649380148fef) (w 0x523fdc9550029 0x244c00a47fd927e 0x20864a380148fff 0x52411c87f0029))) (q (q (w 0x218400a482791fe 0x5644f80149057 0x130a009c0130985 0x44261400d801a) (w 0x130e11187b88023 0x1eea2d4c2230b51 0x88c3b747b98446 0x1eee3488b008edf)) (q (w 0x2bba3bec77d070d 0x3422a482d845a 0x13e44d1864d0022 0x4f409987f8905f) (w 0x26ac4f88434907f 0x8b42e0484187fa 0x8b451283529087 0x188431c882e908b))))) (q (q (q (q (w 0x15fc28a851909ee 0x1c45c645198d1e 0x13e42368454905f 0x1a3c2bf85150a26) (w 0xee41dd88ac9093 0x182423584a4909b 0x28b4401884490c3 0x440098950908b)) (q (w 0x16ea43fc983001a 0x11bc252489f9006 0x1142474c60911a3 0x254247fc13d0266) (w 0xdd2489c13d0266 0x9cc2f5492787fa 0x24fe3c283749277 0x199435a831f07dd))) (q (q (w 0x1a3431986dd0dae 0x18dc1f849438c16 0xd8c1b485c70682 0x182c121869516b6) (w 0x253631a865c928f 0xd9a4aac2d90db5 0x19ec35c8ab107e2 0x27c650f83549307)) (q (w 0x287e121834306d1 0x128a512ca3b0705 0x132c5044aef8c2a 0x16ec2de8619057e) (w 0x2eb6323865e9603 0xbec2124baf8c06 0x2ec63588a670dca 0x2ece2c985910ed9)))) (q (q (q (w 0xcfc5dac24106d1 0x260e3378982976f 0x1cd25dcc4f908a1 0x1be239ac45f0112) (w 0x28aa37cc3370302 0xa8414f83810836 0x9cc32386030b9e 0x21061dc88408b9f)) (q (w 0x2eee1998aed1355 0x4cc4134bbd87fa 0x9bc54e4bbf827a 0x2ebc37185e90c6e) (w 0x2f0630585ab0c8e 0x2f0e32382730bd1 0x1b9437382cd1725 0x2e4e20b84450882))) (q (q (w 0x2e545ce84150889 0x2f162068444973b 0xe125cecb9d0881 0xd41b24b8f971e) (w 0x2c6e58d8341178f 0x11043dd82ef056e 0x7023ddc36d088e 0x14325e4c3630062)) (q (w 0x27942844bcb9572 0x96412f877a979b 0x2f4635886e4979f 0x1eee1ef86910f75) (w 0xd9c01a82d504a1 0x1b7436d867b06ca 0xd0458d836697a7 0xc8418a82b69637)))))))) (q (q (q (q (q (q (q (w 0x2f5612e85da8643 0x2d0a5ebc25d16ed 0xce43bd4bd98682 0x87c10e828e8ef7) (w 0x217448f832097b7 0x247e19d83748643 0x27b25eec5651481 0x113c4a085b90c52)) (q (w 0x105c4594bdf8896 0x3b40b14be18822 0x2f9620b8bd097c7 0x177226bc4d70139) (w 0x49c2244be784ba 0x12042914be98226 0x4400987f897d7 0x96c1bb4bed801a))) (q (q (w 0x24403b80cc97df 0x2fce2b2850697e3 0x59a5fac4170885 0x16ec46b4bf780be) (w 0x22d25fcc21d0446 0x1e1c1e54bfb829a 0x1014157878e97fb 0xfd4221478f871a)) (q (w 0x26d634b89b497ff 0x30060a2814b12a1 0x1412586c14f1619 0x18ec4f64c038896) (w 0x301e31d8992980b 0x2f42604c0f91135 0x7ec5fa4c0b8842 0x1d8c40a8630981b)))) (q (q (q (w 0x1c6c3b44c0f8c32 0x121c2914c11861a 0x305615f86309827 0x9423086fd0f55) (w 0xcfc1b34c178896 0x306e3238a669833 0x89455a4c1d9236 0x307e30e85ba956b)) (q (w 0x308631182f914d5 0x308e21f83db1745 0xb841bc4c258822 0x116c53e4c2785c6) (w 0x30ae60588b49853 0xb9617282e116ed 0x30b603180fd02d1 0x16ec617c8051071))) (q (q (w 0xd8a618c5a70d3a 0x139c2ec4c33930e 0xf7c1ee88ac986b 0x1a441ef8c18986f) (w 0x30ee208843e9873 0x29f461ec8330d39 0x1cac41d869c94fb 0x59c396883c987f)) (q (w 0x191c5654c418d3a 0x31161fa83729887 0x1012310c621180d 0x191c3314c47872a) (w 0x16e2625c6011893 0x301c5654c4d8b4e 0x1a441ef884a980f 0x314600987fe989f))))) (q (q (q (q (w 0x1a72629c33f0709 0x170262ac7011072 0xe022e0c4c9099e 0x19ec36d4c57867e) (w 0x273c4984c5986d6 0x30dc1b14c5b930a 0x317e26785b898bb 0x1b9a62cc69118b1)) (q (w 0x1a5c4b14c618c8e 0x180424385e698c7 0xeb40d64c658c8e 0x307e30c8c1e98cf) (w 0xa42634c03908a1 0x443f94c6b8046 0x318a636c00d0026 0x1cac0b14c638d22))) (q (q (w 0x31c632385ec98df 0x2fb2639c317056d 0x30fc0b449339266 0x315662a829297db) (w 0x16e263ac32d10b9 0x299a63bc6190c3a 0x203c41c4c798c9a 0xfa460248398d3a)) (q (w 0xb544f643e98d22 0x31ee0098452980b 0x7ec5d183230885 0xc143b24c7d882e) (w 0xc8c5d143018602 0x1ff2612c411184a 0x25ac009800d0022 0x31fe4c98ba292d7)))) (q (q (q (w 0x191c295867d0bcd 0x2d52640c601090e 0x31c464085e71692 0x12725a4c4870c8e) (w 0x28ec3724b5588ca 0xa4a640c6b107d2 0x264c5c34c839016 0x2d22642c323062e)) (q (w 0x26741bc4b498c02 0x10f6196843c933b 0x17d45eb84e50bb9 0x312a643c25d0b4e) (w 0x304a644c647190a 0x128a609c52f09ea 0x32363008c8b890e 0x2d92647c6b50db1))) (q (q (w 0xfa45e88a6705f6 0x299c3118c809923 0x29ac31d86d89927 0x30b437a4c95856e) (w 0x204a64bcbf717c6 0x108c5d14c998f0a 0x1bde37b87549937 0x145264ec3eb18b1)) (q (w 0x2672298c4f50a62 0x320c2ee4c9f87fa 0x320e2fa85a704ba 0x1d66149875902cd) (w 0x2b02650c27f0709 0xc8c6394ca381f2 0x188c31386e098e7 0x189e1f489928c47)))))) (q (q (q (q (q (w 0x264c652c6550dcd 0x4940938014994f 0x12042448c7a9953 0xdac01881b898f7) (w 0x32b623484a49957 0x9f2654c1131951 0x32be2f585e705f2 0x126a2d6c6250b59)) (q (w 0x126a312c4a3005e 0x44c28b4cb188ee 0x2f1e5e383669967 0x14a265ac6110d3d) (w 0x2a6a65bc489029e 0x16244d74cb98c9a 0x108c3714cbb8c72 0x2aac1b34cbd8c9e))) (q (q (w 0x300c49c4125824a 0x201c3ea8504997f 0x330e20f83809983 0x8d2662c26b0701) (w 0x180c5e142358586 0x117c07e850c8587 0x331e32185da9787 0x178e2f385e30bd1)) (q (w 0x1a8a664c0db0341 0xa404e453f8a7e 0x5f2014c0c90196 0x2c3a665c07b0236) (w 0xdb2587c99307b6 0x153c4f4436d8d22 0x1a3431986d6999b 0x2e762088b9c999f)))) (q (q (q (w 0x3212668c54f0d45 0x14e44d84cd38c8e 0x335631a86649363 0x153c66bc6870d45) (w 0xe14025817899b3 0x33760a0852499b7 0x2e5421f865913d9 0x1b7266fcacb0c9e)) (q (w 0x179413f4ce18c76 0x5f2671c05705f2 0x1c422a407580ea 0x339e27e852499cb) (w 0x1102674c63313d9 0x5f2675c7df1326 0x2e22676c1770092 0x191c2f34b8988da))) (q (q (w 0x1bbc3d1846299df 0xda4558825099e3 0x33d634b836699e7 0x33de31b82490b8d) (w 0x337a5b7c2fb16dd 0x2e645a24cf98c4e 0x9fa5ccc2790caa 0xe0c5b78cfb80a6)) (q (w 0x33f62088abd168a 0x2bea67fc255070d 0x162c4e14afb8d0e 0x18443504d0187ca) (w 0x34164ec85dc9a07 0x110437382f307a1 0x7ee55081fb082e 0x1b9c3728b6f1539))))) (q (q (q (q (w 0xc5c21f4aa19476 0x150423585109a0f 0x342e4cc85209a13 0x2bfe33d8aff1539) (w 0x2daa534c3e714d1 0x9843bd4d0d8242 0x1dee1bc8375123e 0x141a687c5350b41)) (q (w 0x8841b94d118aa6 0xe7c5154d13843e 0x20c268ac4470882 0xccc1aa4d179336) (w 0x346e63787789a33 0x347628880370a29 0x16725e5cbcb02c5 0xe7c3724d1f842e))) (q (q (w 0x272603c89c89a43 0xd8c1b3834318d1 0x349607b81629a47 0x349e2ae854b0b31) (w 0x1672694c0d70891 0x11342904d2b8402 0x34be2b78c029a5b 0x1b9a698ca3106a9)) (q (w 0xbf40ee4d338c9e 0x4746944d358dce 0x34de2a6859c9a53 0x34ee2ae8d39842e) (w 0x31fa4e2c5451389 0x112409081c10132 0x252c0c883dd0426 0x78c56040998aba)))) (q (q (q (w 0x1b9420b88b70323 0x254a69ec0f90ade 0x26444e8d3d143a 0x145204cc55d0ac2) (w 0x24e45f486970a82 0x2662ae855f0132 0x1f6c3c28ba70f7d 0x113c22685210fc2)) (q (w 0x36c0a84d3d8666 0x14b42ce8525040e 0x1a7269fc55d0abe 0x350e4cc8d419062) (w 0x23f469f8d3d1279 0x244469d887d0132 0x20a436189949a7b 0x14243eb87cd0e0a))) (q (q (w 0x112c69e893901fe 0x26447e8333089e 0x34f64888d3b10fa 0x24f469fc5350b31) (w 0x14243e689991a5a 0x4a26a2c44b01fe 0x145428880d7006e 0x24f26a3c55d0abe)) (q (w 0x352e2968d498a42 0xd543b889991a8e 0xea41f2889d01ee 0x351449c868f0db6) (w 0x15842268d3d12a6 0x26447e83330aba 0x2664888d3b10fa 0x34ee1aa80f71139))))))) (q (q (q (q (q (q (w 0xccc1aa83b91139 0x2fa422488fd0246 0x1b825f4c0e701ae 0xb6415b8d3d8c9e) (w 0x252c36d86d70736 0x254c6a3c55d0ac2 0x22740c98bb09a9b 0x1dfc4f285090206)) (q (w 0x249422588b7124e 0x34da6a7c9110666 0x21f46a78d518402 0x24e447e855d1a8a) (w 0x254c6a6868f0d22 0x1ec4744d4d8132 0x24943758d4c91d3 0x266693894f0132))) (q (q (w 0x1ac44a58d331929 0x194c24185e69a4f 0x353e2fc85bc9a9b 0x254a6a9c24306c5) (w 0x14e42cd4d558dd6 0x355e06d85248b37 0x26c42cd820d0336 0x8040cd459b8a72)) (q (w 0x13f42ce89b1841a 0x254a2cdc5390b36 0x26ac37588fd139a 0x14824e6c3fd0f0a) (w 0x22dc1cd89cd0fc2 0x11341068201033a 0x24942cf859b127a 0x254a2cdc0991222)))) (q (q (q (w 0x193437349cd8a32 0x674009839f1ab3 0x160c5258d5b8336 0x252c37589530b0e) (w 0x161c2c18d5a9abb 0x34b43ec8c029ab7 0x26c40718d568fb3 0x355e3ec893d0b42)) (q (w 0x357e009800d0891 0x166c6aec54d1ab9 0x24e22cdc9250132 0x1a345a54d618afe) (w 0x345668a83629697 0x358e2b2854d1aad 0xd526b2c21702ed 0x358c49c4d678206))) (q (q (w 0xe6c1ee819e9ac7 0x1a7461785bc9ad3 0x35ae4738c2f8bf2 0x35926b6c54502ed) (w 0x358a6b7c0db0a8a 0x5f26b8c0990a8a 0x11240ac81ff00f6 0x7fc0cd41598a36)) (q (w 0x35c40ac4d738416 0x34a46b78d731ada 0x56604c859b1ac6 0x2cec09d85810335) (w 0x35cc0ac893d0a66 0x358c6948d6f0892 0x353a0acc0990b36 0x2cee227844b045a))))) (q (q (q (q (w 0x250424385ab195d 0x17c42fb85f9128a 0xb541274d2991ce 0x191c2ec89449a9f) (w 0x20c0bc4d638c86 0x113c2268be69adb 0x56469c859a9adf 0x674187815682b3)) (q (w 0xe6c1ee83db1552 0x14822cdc94b1a2a 0xf7c1b14d719a86 0x11241208d6a9ae7) (w 0x894227844b1ad7 0x35d407083669aeb 0x35d61ef86911282 0x32ba6bbc46b0a2d))) (q (q (w 0x33a46ba4caf8bfa 0x35ce34883df1ae6 0x16ac5718ca7056d 0x20c45218d6f128a) (w 0x24444a58d290d3a 0x334c6244ae391ce 0x1a742f885f7128a 0x24f429089991062)) (q (w 0x112447380e315c6 0x1a5412682490486 0x672571c94b089a 0xd9c10382130736) (w 0x112c6174ca78b36 0x15bc5e54c2f889e 0x784109889d01f2 0x329c34b89390b36)))) (q (q (q (w 0x112c0708c2f11ce 0x2b8c4a08d6b1282 0x21f4227844b044a 0x35cc4a9809902b2) (w 0x166e243862481c3 0x95419486150535 0x290c6b78b7f11ce 0x11342f9869d1062)) (q (w 0x32244a24ae39282 0x30325e5c94b15c6 0x67c0d08c731ad2 0x1a541b483410686) (w 0x2644a580e11796 0x1a545e540e19222 0x4840cf83a3178e 0x35c2248d69006a))) (q (q (w 0x386488809901c2 0x25121d1c2070881 0x30362f98bcb9826 0x1604609c5410b39) (w 0x3402653c213185f 0xea45ef4d298d1e 0x20cc382880306aa 0x301a5efc69d107a)) (q (w 0x239c6698baf0c8e 0x2f7c2f985f9128a 0x1a3c4a083331296 0x16e46068d4897bf) (w 0x266441488050d7e 0xf1c1aa87710eee 0x227407b8bdf12a6 0x113c225844d194e)))))) (q (q (q (q (q (w 0x2444199815910fa 0x1afe4a080e111fa 0x18e45efc6251961 0xca424386650a6a) (w 0x17c42f98953128a 0x1a74361893d11ce 0x20cc4ca8d2d1676 0x1c144cc8829100a)) (q (w 0x1f5c3e687d313ca 0x1afc49c80ff0a12 0x21f4227844b1282 0x23f4488833302b2) (w 0xf8c36c46bf81c2 0x343a603c68d0d62 0x105c0ce8c0d8426 0xfd41ba4cb18dca))) (q (q (w 0xe8a6a4c2130886 0xccc6a4819d082e 0x34ea1d1c91111fa 0x1dc41d183a907c2) (w 0x1a9c3df88290efe 0x31fc15983231962 0x56443e844f1296 0x38447e89110666)) (q (w 0x18fc60343a38132 0x3dc653889c980f 0x1b043618cbf06aa 0x3dc680889c9963) (w 0xccc4ca83551272 0x34041d48ce89a03 0x1efc65889530d1a 0x1f843ed870513ca)))) (q (q (q (w 0x11341d1893d0a42 0xccc0ac887d089e 0x1afc07088fd1222 0x3846aa892481c3) (w 0x1afe3588a4e8747 0x6746ad839b1385 0x32542118d269963 0x252c3588cb1032a)) (q (w 0x24fc3f041958d22 0x26435f8194927f 0x352c28a41958746 0x1e0c49c8a830d1e) (w 0xff40f58927133e 0x11340c68587116e 0x32c619980e301ae 0x159449c852d1451))) (q (q (w 0x14840d78509127a 0x1de44cc87030faa 0xee407b83550ee2 0x1134658889d03e2) (w 0x38c06b817f0896 0x21f40ca88fd0666 0x384492891102b2 0x150468e40d78746)) (q (w 0x2fa42a0884881c7 0x24f429087e10e0a 0x1a3c2bf80e309ea 0x32071c449089a) (w 0x293c44e417f8c9a 0x142407f80f911fa 0x24f429087db13ca 0x112c22686b10a6a))))) (q (q (q (q (w 0x21261cf8bd0832b 0x161c2cc4a29833e 0x38c49c81951452 0x24440ac887d0132) (w 0x35c1d180e1124a 0x113c2258a7a81af 0x38e54c880881c3 0x20220acc6b11979)) (q (w 0x26920cac3570e0a 0x1dc41aa43a381f2 0x1efc3bf4be99052 0x33a63c289aa9963) (w 0x340628a84d30a2d 0x253c2a486890d45 0x184c6b788e68a93 0xe961d28d208d47))) (q (q (w 0x67268ec6430bb1 0x1684525820d074a 0x35c4a780990a9e 0x3486109859e8133) (w 0x542693c57d0a25 0x149406d86e503a6 0x34ee4e88d2c83a7 0x24e407f81d3127a)) (q (w 0x1a7c33786730d12 0x253c04c887d0896 0x3fc4e841d381ae 0x150c49e89391a5a) (w 0x1b8a2a1c44b0a6e 0xdd435383f51ac6 0x1f743c287bf101e 0x113c22687e10fb6)))) (q (q (q (w 0x1f7622685210be2 0x227434485810a61 0x39c07f80f71272 0x38411681948a63) (w 0x274630988e6832b 0x14c43038941032a 0x74c2f887dd127a 0x244447e83330a86)) (q (w 0x35c4a7809910fa 0x204454185208133 0x1a8c4a24195889a 0x2bf449e81950bfe) (w 0x253c04c8aa50be2 0x168204cc91101ae 0x15429240d7840a 0x123c29441958a46))) (q (q (w 0x66c008814b03a7 0x123e00785870b06 0x1a7a298c5370d49 0x16ac67745438a6e) (w 0x112c07f85088c0f 0x19c432385e28d47 0x1a822f1c5ff0d42 0x1f7634585ff8c26)) (q (w 0x67a408c6931aed 0xd522b0c6b50ac2 0x351c0cf4aa5878e 0x15fc2b086db0736) (w 0x2bf604c800f0d1e 0x351e22580f91a75 0x34526a4c44b1a75 0x39c08188fd07be))))))))) (q (q (q (q (q (q (q (q (w 0x21f44a582171a92 0x35726a4c89d1a8e 0x108c0ee4d4b8aba 0x6640578201026e) (w 0x3c4a5839b14d6 0x227449c810311fa 0x40c47e86910db6 0x24946a5800f0ac2)) (q (w 0x22746a3887d1a92 0x2bf449c8d3b1272 0x2c8c4a780990896 0x15862c3859e815f) (w 0x34ee0578afd841a 0x24e46a4c5410b31 0x1ac452788fd0d46 0x14843ed89e50b0e))) (q (q (w 0x19e436d4d4b889a 0x34ec6a5887c9ab7 0x351447e40af815e 0xe7c05881dc9a77) (w 0x66c0cf80110296 0x157424785970b06 0x3c514414b801e 0xe7c2af8194873f)) (q (w 0x351464888fc873f 0x6641cf852d1272 0x3c4a5814b1092 0x293c69d414b90fa) (w 0x24e41cfc5870d62 0x24f40a5887d0a5a 0x6522cbc099015e 0x1a3c49c48498cf2)))) (q (q (q (w 0x6dc47e86db1a8a 0x21242c3859d149e 0x24f40a5887d0b2e 0x16720a5c099015e) (w 0x3c4a589b1091e 0x157c29241b78a72 0x52c29c813f036e 0x2be04c80af127a)) (q (w 0x52e591894f1aaa 0x11020dbc3331549 0xdd40cc83f50736 0x266c007817b026e) (w 0xccc1e383550ee2 0x47c08c88fd113a 0x1534038821701ce 0x157e2c0859c891f))) (q (q (w 0x5d409b8a4d0336 0x1c410b800f091e 0x15946ab41758a9a 0x153410b8a4d0b3a) (w 0x16620bac1751272 0x15f42ce448f8aba 0x66c10385a08b2f 0x52c492800f091e)) (q (w 0x84c2d0419b8132 0x52c492819b091f 0x15942c08cbe8337 0x26c62b2859e9093) (w 0x150449e89390fb2 0x24e2514c2130a6a 0x14d42a0893d1a8e 0x6641598c7e949b))))) (q (q (q (q (w 0x22720ccc94b1452 0x167a514c87d149a 0x14843ed89e51092 0x81c5148535127a) (w 0x24940ba819b0332 0x3c05789530296 0x266488844d0132 0x2be10983dd0379)) (q (w 0x24943758d4b12a5 0x1a8c07388fd015e 0x22744f288490a12 0x24e42908d470fb6) (w 0x113429a8541127a 0x254a0a5c0990896 0x22720bac6eb073e 0x39c07c88fd015e))) (q (q (w 0x32fc28486a30aca 0x31220ccc9390896 0x90c1b4419b8652 0x1a3431989ac873f) (w 0x52c2a6887c9093 0x85c37589248297 0x28a655d8162935b 0x52c2cc4a4d8896)) (q (w 0x3e40ba889c954b 0x27940cc8509124a 0x140404c844b1066 0xa7c189828082eb) (w 0x17e434e41998546 0x34ee27c85149577 0x279465f857f1aa9 0x35162b2869d1066)))) (q (q (q (w 0x35144928ae31795 0x16f46968225127a 0x27944018999197e 0x112c34e88331062) (w 0x2b8e2d78565089e 0x227449c80f91499 0x35540f085870afe 0x254c3ec8d60949b)) (q (w 0x20c64686eb127a 0x66c4928a4d10fa 0x17cc2fc894511ce 0x15940a58ae30be2) (w 0x27b2526c911154a 0x199432e82f314d6 0x17c434a894b0c66 0x2a9452689411a8a))) (q (q (w 0x16c4304ae39aaa 0x5d4396893902ce 0x5d60f0814b107a 0x252c332863718fd) (w 0x2bfc1a083a69797 0xc5c21d8c730872 0x17c434a8bcb1296 0x85c43e81750d3a)) (q (w 0x29344a08ae3124a 0x446af41758132 0x5d40a585a0949b 0x2b8e3198c8e82eb) (w 0x293257fc6470cb9 0xbbc3304a4d9296 0x74e09f81d29797 0x20424f7c13f13dd)))))) (q (q (q (q (q (w 0x20dc34e4c8f89f2 0x3234696893c906f 0x17cc47389450106 0x2cee5a589411676) (w 0x126c0978a2f08ed 0x24f464684870056 0x25042f98521128a 0x1b0c4a98b4b1676)) (q (w 0x1a9c34e83a90be2 0x20a4402883306aa 0x1f4c4f287051332 0x39c28487d70f9a) (w 0xccc227844b089a 0x2c62097c93911fa 0x126c0b4847703c2 0x3234243805b00fa))) (q (q (w 0x2cec43e8521127a 0x1f5c3e9872d100a 0x24e4225844d0a12 0x239c2f989450be2) (w 0x28be5a589410bf2 0x2c6610685870379 0x3fc081887d113a 0x1a743588a2e9677)) (q (w 0x1f344f289991066 0x2642258b3b0a12 0x5d4097893911fa 0x142204cc9110296) (w 0x1672097c44b1a62 0x2cee1068a2f8b0e 0x3fc081887d113a 0x52c04c83a9025e)))) (q (q (q (w 0x5d447e89110666 0x85c2d040999272 0x32fe07f887d191b 0x4bc3e686c31051) (w 0x1bac4928cbf0a12 0x113c225809912a6 0x23f448883330296 0x273204cc93902ea)) (q (w 0x1cac0b186eb01ce 0x249445b89270f06 0x83410981fd10fa 0x52c2c0859d03c2) (w 0x5d447e89110666 0x1adc2b1412f8132 0x26ac07b8aec8ac7 0x1b9c4d683f510fa))) (q (q (w 0x29341e3864d0b42 0x15fc2b9857d12a6 0x2444199814b154a 0x227404c817511fa) (w 0x120c24d4099825e 0x264591894e825f 0x52e27d81948133 0x27ca0bac4fd13cd)) (q (w 0x1ac45a544838a76 0x22de3088a8e8a77 0x280a488cab902c9 0x193456549ad87d6) (w 0x2a9619989b6939b 0x2ae6304846b0935 0x6f2576c6510cbd 0x16e265fc20b022e))))) (q (q (q (q (w 0x3516227844b0be6 0x14ce08f85331441 0x2c42510c4fb0a49 0x191c4d14d478d62) (w 0x172c6a785c49a97 0x2b7a6a7c6730cfa 0x334c6398329068a 0x2644a58411088a)) (q (w 0x4360868c8e9aab 0x323e09e807102f5 0x35c266dc13d19b5 0x18dc2e44d57889a) (w 0x355610b8d549abb 0x15d4370864d1499 0x1ac431986d70b06 0x249437589530d1a))) (q (q (w 0x2bec4a74d5f9aaa 0x112c2844d5f9abe 0x250407089d09ac3 0x83444e40e18be2) (w 0x3584073810302ee 0x83459a49d18a9e 0x2cbe2258b2e9ac3 0x11245978d611139)) (q (w 0x1f544e8813d0266 0x254c2a780e1100e 0x23f46af8099199a 0x334434489390d16) (w 0x1292070c54f0d4a 0x25042fc88e70106 0x1126070894f1abe 0x253c3758d551249)))) (q (q (q (w 0x26cc526468981c2 0x50434489530b06 0x1122344c4fb0132 0x1a242cc44498be2) (w 0x1a2604c81410a4a 0x201e2bf868f0a21 0x26ba4e8c57f0b31 0x355c49e4a4d8afe)) (q (w 0x3844a784490d12 0x9cc1c240e18a9a 0x47c34b83688893 0xbc01b81788d13) (w 0x24943758548965f 0x28ec5d145499aaa 0x1ac42bf86d70c76 0x254c34780991296))) (q (q (w 0xbec15b45498a92 0xcfc34a83689297 0x90c0858368999b 0x20c0bd4cd18d2a) (w 0xb341514d558a9a 0x296e31b8a5a9ac3 0x358e19f869106d1 0x40c69788fd12a6)) (q (w 0x8344f2889d0a12 0xdc290817d0fb6 0x23fc49e8c69005e 0x11340a0813d0266) (w 0x24e407080990896 0x1662697c54d0a92 0x34bc597847709a6 0x3846af85490a9a))))))) (q (q (q (q (q (q (w 0x1526210838881c3 0x2272697c2431999 0x3fc0b14d5f87ba 0x32e625a8cb89ad3) (w 0x4400680130fed 0x10745ec495f92be 0xc7c51d8b8697b3 0x161404b81ba970f)) (q (w 0x90c1a08364812f 0x27e618789f88377 0x35ae13783130541 0x1294275804d0925) (w 0x143c23b4d6f8936 0x154c259450f806e 0x289c47d44cf899e 0x35ce07c80ff1136))) (q (q (w 0x226a6bac039049d 0xbb414f4d7787d6 0xd6e535835b0546 0x2e4a6bcc20717e9) (w 0x41437e4b93840e 0x4c4114d7b81e6 0x35f6445800d0022 0x35fe27c81130dfd)) (q (w 0x147a6c0ca3b1595 0xe6415b4d839332 0x361636d86d705b2 0x14a2692c1e31a49) (w 0x27aa6c3c1410a72 0x2fbc11b49eb8afa 0x1d943b086fb0e8e 0xddc022852097df)))) (q (q (q (w 0x20f441887851332 0x1e0c541851e9b13 0x1db43574d8b9356 0x1e450f87928d5f) (w 0x30fc0b14d8d80de 0x363e08d8b6a987f 0x340a6c8c2cd0531 0x49c5da4d938d16)) (q (w 0x2ac45be4bb58d2e 0x365e37588dc9b2b 0x23726ccc0f9187d 0x46c3c94d9b8d3a) (w 0xac14f4d9d8216 0x36c0a94d9f8482 0x9e46614da184e2 0x368e31485ba9987))) (q (q (w 0x3696669864716bd 0x32a58ac2171629 0x18cc46b4da7842a 0x1bac58a88ce9b53) (w 0x20dc2834b1591b6 0x1bac64088de906f 0x32066c988dd11b6 0x32066408c25119d)) (q (w 0x27b26d5c04d0a51 0xf5c5d84dad8c72 0x36c61fa8bd09b5f 0x266c6a04d139a26) (w 0x36d668b83769b67 0x88410f8db78d3a 0x320446685f11b73 0x23326ddc9e911ba))))) (q (q (q (q (w 0x23746dccc811b72 0x36746914dbd93d2 0x35ac41784a514d6 0x236c2f988d90106) (w 0x36ec4f488dd0d22 0x20c1ad4d6b9b7a 0x18cc2e38b5b16ae 0x235c121869111b6)) (q (w 0x348a1adcdbb1ad6 0x36742e2864b14d6 0x16ac41786330cba 0x17dc2fc88d911ae) (w 0x36ec6de835b1192 0x27a446e869111b6 0x44009879286b7 0x15341ad49e9801a))) (q (q (w 0x7c407c816286b7 0x1cac3588a4f1126 0xd6c4398d130f06 0x27426b5cc81119a) (w 0x35ac46989d18a82 0x10fc4a586629ad7 0x17e446489f90c76 0x1b746dc85f111b6)) (q (w 0x1a4450d86b507be 0x1b746d48d6b119e 0x252e6b588cf07be 0x92415b83170cc9) (w 0x1b6433b86b50b8e 0xf7c34888db0c66 0x36e42f88d6b119e 0x36a60f08ac09437)))) (q (q (q (w 0x235c2fc88c913fe 0x161c44980f91436 0x2744469894b0aca 0x35ac46783df1b72) (w 0x1a821adc35b10e6 0x252e1ad88dd0d22 0x252c1ad861111b9 0x252e1248ab686b7)) (q (w 0x14fa50dc5f711b1 0x8843df453f8d16 0x87c1bb4d6b8446 0x178446c4dbb8442) (w 0x1b9a2f0c6430c8e 0x364c6cb4cc7998e 0x36326dec35b11be 0x66c4674d8d9b3a))) (q (q (w 0x31220cdc6051b7a 0x36fe1948d9d8c06 0x36d26e0c78506ed 0x32044668221043e) (w 0x2aec6d288d69903 0x233c6c988dd11b6 0x32040cd88c91b7a 0x1a541e781ba8337)) (q (w 0x36960f781689903 0x363634a806f1b19 0x287c5ad8b530f25 0xa6c151804b0d2a) (w 0x236c64089f90c16 0x287e1218dbd119e 0x5a439389e515e9 0x224c040885703de)))))) (q (q (q (q (q (w 0x1e4c08988d3021e 0x21cc50f80e70056 0xa6c02d804b1b1a 0x32044fc860b0546) (w 0xd6c46f88db0486 0x36e21adcdbd119e 0x23740cd88d90bee 0xd6e1ad88c91b26)) (q (w 0x36e23c9c53d13dd 0x23641ad88d70be6 0x66e6c988dd0336 0x33ac3ef8b031551) (w 0x1f7e2088a5886b7 0x168e2c082130b45 0xd4a42bc64d0cc5 0x87411089ef8d86))) (q (q (w 0x28b46b5819b1196 0x2c0e11e82a2943f 0x235a5a9c4790a41 0x23646b785f308d6) (w 0x2322675c5f10c8e 0x198c1948cd31436 0x236c37588cf19d6 0x15042f888d30a36)) (q (w 0x287c419869d11a6 0x286c58288dc9437 0x18445754a1b91a6 0x2bae2a68a4a943f) (w 0x1dfc51689ef1ad5 0x232c10e82211b76 0xd141c049ef8336 0xd4c1d48b1499d7)))) (q (q (q (w 0x66c465821d0442 0x233a58ac9ef119a 0x224c375820d151a 0x2c543bc87d5172e) (w 0x23340cd88cb11b6 0x23724f7ca1b13de 0x1a7a4f7c9ef143e 0x1b04283469f8a96)) (q (w 0x1dc43bc88290faa 0x27bc43980ff1566 0x232c11182211436 0x2e1c33149ef8336) (w 0x236c6218647083e 0x27bc46f85f311b2 0x17c44cd8dbb119a 0x2acc51688330d3a))) (q (q (w 0x235a50dc19b1196 0x2c5635388df199e 0x2c5450d85f91191 0x159451688330d3a) (w 0x27bc07f85071566 0x232c11182211052 0x15945634a1b8336 0x18cc2d586d70b8a)) (q (w 0x17dc46b88d90d1a 0x224a58ac5f10bf2 0x10bc08188cf14c2 0x2f6c1a9835705fe) (w 0x1a7441e875b0e0a 0x27bc46f821d162a 0x88c11088290d4e 0x286c439819b1196))))) (q (q (q (q (w 0x161c5208bf8885f 0xea408188931696 0x1c14401835306ae 0x88434e883d1066) (w 0x232c4f788df043a 0x15342524a618336 0x17c428484590106 0x40c57e8892962b)) (q (w 0x10bc4648a61162a 0x20a435389ef11be 0x66c46582230442 0x224a217ca1b10e6) (w 0x15942c385070206 0x2b9a50dc19b1196 0x10bc46e4a618a9a 0x2c561068d36885f))) (q (q (w 0x21cc08188931436 0x10bc3b88ab306ae 0x27bc46f821d0442 0x235a217c19b1196) (w 0x298250dc5f91696 0x286c4648b87841a 0x39c08183a91126 0xd5c1a9869d10e6)) (q (w 0x232c10e82211566 0x20a441986a70336 0x1f5c3e689e50e0a 0x88c11088dd085e) (w 0x1844217c9ef11be 0x237c21786850d42 0x161c36d442f93de 0xd4c08183a91126)))) (q (q (q (w 0x232c10e822106ae 0x28b461e48c98336 0x162e2c586da9437 0x2e425edc64f1729) (w 0x1a3c2a2857f1ab6 0xee468f88ce97f3 0xea45fc81191126 0x15fc2a2819b1196)) (q (w 0xb6451d8bd097f3 0x1a3c46d89c3135e 0x266c6dd88cd0afe 0x270c1d483530ee2) (w 0x1a3c10e82210afe 0x27bc46f842f11a6 0x141a217c19b1196 0x14c446a49ef9462))) (q (q (w 0x224a298c611085e 0x8841ab81031676 0x232c34788d3043a 0x236c4f44b3b8336) (w 0x30f62988d9a93d3 0x30f42f98c6511b1 0x14c446e842f11aa 0x19c459d8a2d1066)) (q (w 0x2f7246bc68d11ae 0x4d40ba4b3b8752 0x5041bb88cc82eb 0x10bc46a8221043e) (w 0x232433c8524987b 0x10bc46a8bf911a6 0x66c465821d06a6 0x290c2f04d1f8442)))))))) (q (q (q (q (q (q (q (w 0x14a43b884790dc2 0x88c10f86b11a3e 0x178646b842f11aa 0x1acc4498cc91631) (w 0x234c46481030d6a 0xd4c07383a917f2 0x30f43bf8a2d06ae 0x88446b85e10276)) (q (w 0x232c21788d5043a 0x10bc46a85390336 0x234c347858a8277 0x8841a98ab30752) (w 0x162e0cd88cb043a 0x107c51d8a7919c1 0x178646d858717a2 0x1ac468989db0b15))) (q (q (w 0x4ec43985e1119a 0xbfc31d86648b17 0x233c1dc81f10eea 0x27744668b111476) (w 0x236c10f8bd107ea 0x21cc2c5889301ee 0x8740cd88cb0276 0x8542d0458b8d62)) (q (w 0x1a3c2968b908bc3 0x2acc07388d309ea 0x235410e822106ae 0x21cc0cd88cb085e) (w 0x14c446e8a1b0276 0x4ee46f858b0be2 0x14c609d85311b2d 0x233c2c5c2171a1d)))) (q (q (q (w 0x232621788d50a62 0x10be2178d0f11a9 0x277407b82131125 0x87c1fa8411119a) (w 0x23360cd88cb043a 0x1dc43328a4313c5 0x23644f483530c7a 0x190c323864d078e)) (q (w 0x84c63f86e71126 0x88c10e8221043e 0x31cc35b819b1196 0x10bc46686e50d72) (w 0x236c09d88c910e6 0x21f209dc531119e 0x113c3b740e181c2 0x87622784c28337))) (q (q (w 0x1ee210fc44f0b51 0x134c2874221889e 0x10be34289ec8447 0x432261c6a301c1) (w 0x1a5c299410d8a8e 0x5d629e81748a1f 0x20ba298c54110c1 0x17cc5bf45338a9a)) (q (w 0x1a8e34a8a688b53 0x2b8a3b7c6931a11 0x153447447b98d1a 0x21ce1ee8cbe905f) (w 0x133a04bc211012d 0x1a540dd44cf8c32 0x3be07786f88377 0x260a37cc1e71081))))) (q (q (q (q (w 0x17cc61848418d62 0x12fe25f8cb890fb 0x2f4a092c6970249 0x82c54648938d22) (w 0x1cd608087349193 0x3342465c6911929 0x17d45eb48cd8686 0x12e625c8c88919f)) (q (w 0x2e62469c56b1851 0x1a4467c48d5883e 0x17dc2fc897091af 0x23d4040886a91b3) (w 0x23d4039895091b7 0x237e11d8c4e91bb 0x243a474c5a714f5 0x194c370498397f6))) (q (q (w 0x27c434e49dd8cde 0x9741998dc093c7 0xbac37b828e93d3 0x233c12e85f505ca) (w 0x1d544cd83768def 0x19b24f8c25d0666 0x2c042658c150d52 0x27a440485bd0b76)) (q (w 0x1c6c40a89f1051e 0x17d4643836f0132 0xccc37b85a704ba 0x4ec467861b045a) (w 0x1ab6356866c8def 0x132c60786ab0cd9 0x16ec15f86f70d5a 0x2644f488090b7a)))) (q (q (q (w 0x17d41478c8706de 0x191215fc5a704ba 0x4ec678466d903e 0x1bde19286648d5b) (w 0xea42838a3106b1 0x205636b86d90aca 0x70400581fd0341 0x2e0188251037e)) (q (w 0x289a0dfc5871135 0x2a3a128c6b30af6 0x135436e481f8c26 0x269e4d3816293e3) (w 0x29a61c6838f06e5 0x15d42c1897518d9 0xb646c28ba294f7 0x270c36b8a670c9e))) (q (q (w 0x1ac44ba8c7914f6 0x29ee29c85e092eb 0x223c4918a71118d 0x240964a8f921a) (w 0x1fbc2ca412d801e 0x14aa571c7671567 0x159c2824b0189f6 0x4ec37e86ad0966)) (q (w 0x2dfe19d83769633 0x4ec377871f020d 0x2e6615d82389723 0x147a03ac11b00e9) (w 0x85c0be4bd39a86 0x16142cf4bd78a8a 0x201e296880697f3 0x36aa5fdc2731689)))))) (q (q (q (q (q (w 0x121c5844c298092 0x30c62c8851e9613 0x1bf461ec7b708fd 0x59c0b1804101fa) (w 0x1422636c13b17c6 0x1d9c37980fd08ba 0x247c022847f0f5e 0x148463681c506f2)) (q (w 0x1e1439689e51332 0x20f441988310b22 0x117609d869d17a6 0x59a36fc3350dbd) (w 0x4ec0c24c6d83d6 0x2d8609d8b60830b 0x1bba5e7c13b179d 0x4ec00346ef8276))) (q (q (w 0x1bce09d86f2800f 0x1bd237ec13b0df9 0x4ec37d46f58276 0x1d9609d87648df7) (w 0x1c6a3b0c13b0ec1 0x4ec38e471b8276 0xabe09d82ae8e3b 0xc02504c13b1411)) (q (w 0x4ec60843018276 0x322609d8c969823 0x1e3a60bc13b182d 0x4ec3bd478f8276) (w 0x325609d8d7a8ef7 0x246a09dc13b17dd 0x23b25f7c9190be6 0x12ca64bc965045a)))) (q (q (q (w 0x1bbc3844cb9992a 0x1aba65fc0690e13 0x27943df85070aaa 0x1abe07c89a68aab) (w 0x2c72668c6fd0965 0x222c63f4b1d87a2 0x83c221488b87d2 0xddc33585da841f)) (q (w 0x33e63c28cf19486 0x1492684c83d1062 0x1992689c4fd028e 0x134c4f84d1f8c66) (w 0x350e116835693e3 0xa6a5edcbdb1595 0x22826adc2a1005a 0x35ee07f8d6b81ee))) (q (q (w 0x269a125c24b0b91 0xad41f74d8d83d6 0x9ac5444d978562 0x1ba2544c3870706) (w 0xee46b34d9b9476 0x144c015849c9acf 0x1bc44194dab88da 0x36e66d989aa9b6b)) (q (w 0xdca6ddc5fb0bd1 0x1ec423f4dbd9b66 0x2a6441e4dc18f7a 0x9746de4a999576) (w 0x5f26dec5f70666 0xde26e1c17b01aa 0x7a40b34dc584ba 0x372607f81649b8f))))) (q (q (q (q (w 0xe0a6e5c25d0525 0x16ea6e6c38119f6 0x33ec1c040e381c6 0x349267dc33f131a) (w 0x30f26e7c7790e56 0x35d42e24dd18dfa 0x14c5944d758b8e 0x374e1d4836a9653)) (q (w 0x201a6eacd0b1061 0x2914292480789ea 0xb0416385ba948b 0x1e4120829e9baf) (w 0xcd419b8bce9bb3 0x19e38480669bb7 0x1b92384c47d0a41 0x1e146e24ddd8842))) (q (q (w 0x8941a94ddf907a 0x378e11283589bc3 0xd4a4edc9db06a5 0x8b44ed4de5845a) (w 0x16f411a85b893b7 0x379e37d8300846b 0x8be117845f0b79 0x97c6f4c47d0b51)) (q (w 0x1d8412d86f484bf 0x37b61fa86e69bd7 0x1bf26f7c0410a41 0xe4c0c34df1808a) (w 0x37ce2078444830f 0x2b5a6fac3a906c5 0x20c57741238246 0xa64301828095af)))) (q (q (q (w 0x14f46b64df78546 0x37e602f81649adb 0x1046fdc0450525 0x37fe2908dfd88fe) (w 0x37f2700c7670f5e 0x17c37e85210f6e 0x1aec20c83a69c07 0x2aac15b8013031a)) (q (w 0x29405480ab0fda 0x30fa052c623067e 0x138c290441983d6 0xa4c12d86f28d77) (w 0x138c6fe8e030f5e 0x148407e80ed0a3e 0x1ab42824e039a5a 0x381e38486fc9c0b))) (q (q (w 0x12cc23185530a09 0xbdc13f4e098f56 0x152421081dd00a2 0x1afc4bf41dd83fa) (w 0x317c28242f7914e 0x7744634c5f88b6 0x382e37588ad1246 0x161c44c85491121)) (q (w 0x167c14982551c16 0x10d40f081eb02ba 0xcc43af8391071e 0x342a0aec75b0f3e) (w 0x382e2ab87bd08f6 0x360c705815d1051 0x169c62f834b107a 0x1bec41989e51006))))))) (q (q (q (q (q (q (w 0x290c12f80fd0dea 0x1bac17b869d1062 0x20a20aec0ed01f2 0x1d7630f82ad0eba) (w 0x3f41a5800702ba 0x290c12f85a701da 0x1bac17b869d1062 0x1a444ba415d81f2)) (q (w 0x13943224e0b92f2 0x21f41428b770b52 0xb9440d8825182a 0x18a41f586dc850b) (w 0x351444e89530aca 0x381c14242e59806 0x20c4521899905ca 0x317c07680fd01f2))) (q (q (w 0x20cc4f288030b4e 0x161c64e42858d3a 0x227632285da8b53 0xfac4e14c158cd6) (w 0x35160f0859e993b 0x15c42ca87ad0fc5 0x147c2908d1109c6 0x132420c88311332)) (q (w 0x20cc4f285090a0e 0x11ec61a47ad8d3a 0x7c461f4c358a3e 0x1eb637587ad1c1b) (w 0x167a707c1fd0b3d 0x7d40344205840a 0x1d7461a87bc9c23 0x290c4cc80070dea)))) (q (q (q (w 0x1dac3f38570986b 0x385625685709c27 0x15c270bc05b02c9 0x1a270cc7e30dd6) (w 0x23da70dc4b30e1a 0x5743d64e1d8dd6 0x1b9c0bf87fa82bb 0x248c0a181490842)) (q (w 0x188c3758bf90b52 0x226460588ac82ff 0x231a0bfc6eb02fe 0x1bac0bf88910b52) (w 0x21f40f0822502ba 0xa941c78631086a 0x155c414875f0722 0x39c41e879f1b06))) (q (q (w 0x381c40d86fb0ba2 0xb9461a8c310aa2 0x97c07680f90dd6 0x317c3d680fd1486) (w 0x169c41989e51006 0x1a7441889990696 0x574375828482bb 0x17c6fd415d8f5a)) (q (w 0x11fa0bfc6fd0a42 0x37f2142c52109c6 0x1edc28f852109c6 0x266441e875b02fe) (w 0x3b407e869d1062 0x108437342e59aae 0x18743ae43918c8e 0x1edc1428bd28b53))))) (q (q (q (q (w 0x1a7441889990dfa 0x59a142c0ed01fa 0x1cb4142805f0866 0xa16172869d107a) (w 0xbfc1428c4b1289 0x5763d6815d05ca 0x3e444a86bf1c39 0x5760ae87ad050b)) (q (w 0x233c5bf861b19a1 0x307c3b342e584ba 0x11fc5bf87af050e 0x117c6f782e51ba2) (w 0x14240b28d110992 0x20f439687850a0e 0x290c419880313ca 0x147c29084e31a5a))) (q (q (w 0xa1e34e88311332 0x233c37a83fb0cd9 0x20c4521825f1bbe 0x3f42718dd08cdb) (w 0x10ac149475d81da 0x2fdc12d805f06f2 0x3f4076866d0eba 0x1d6c3968785050e)) (q (w 0x14842718d2d107a 0x1a7441889990a3e 0x7d46f78e1a8857 0x59468884c908be) (w 0x34b4283850902c6 0xa1428f852109c6 0x2794418899911e6 0x1a7441e872d1066)))) (q (q (q (w 0xd920aec15d0856 0xf7c6bb4285844a 0x22645c0889a8cdb 0x2516615890e8f5b) (w 0x224a4e5c6911396 0x81c2cf4c2b87be 0xa5417082689a5b 0x19b41b142698522)) (q (w 0x15dc2c289329aef 0x386e55583629bf7 0x387e0f089b10a0d 0x30fa710c0531689) (w 0x1a7441989e51c3e 0x389635f88989c47 0x19b6348866d1832 0x1fe43268bf90019))) (q (q (w 0x10840a181490dce 0x226c45a81fd03ba 0x389e3118551121e 0x2d1412a864516ed) (w 0xa52714c8311486 0x16dc17f832100ca 0xf7410986d10886 0x2f8471488991246)) (q (w 0xe2c154866d1c4e 0x20a4198875f071e 0x154c2ab881d0a0a 0x1bcc37d84ad1862) (w 0x39c07c80ed186a 0x97c1178c5f1c46 0x5741a585d10b4e 0x200c4f2883d0eb6)))))) (q (q (q (q (q (w 0x290c4cc88331342 0xc865e9869d1062 0x37543f184e30ec5 0x14242648d110ae2) (w 0xe2e41989e50a0e 0x2512336cdf90df9 0x1423f47e38b26 0x1d9c33687af0a42)) (q (w 0x24c43f1866d8966 0x20c44cc883d0e5a 0x141c28484c91a22 0x1f8e34e883313ca) (w 0x307c48e8225189d 0x272e2c989ca986b 0x1cb43f18c350cda 0x20c44cc8803107a))) (q (q (w 0x141c26485651a22 0x20cc4f2850908be 0x1aec33647e38d3a 0x266441e872d1262) (w 0x14242648d111062 0x1a7441989e50a0e 0x20c44cc86ba986b 0x1fa413d8b44989f)) (q (w 0xf741b18121021e 0x89419f8af51152 0x307c48e898512f6 0x1a74419880313ca) (w 0x1fa4627866c8fd3 0x132422f87e3186a 0x1cb428385091a22 0x266441989e5107a)))) (q (q (q (w 0xa42336c69d1062 0x17c29087e3808a 0x1fa43ae85208fd3 0x20c44cc883d0eb6) (w 0xe3c19e8bfc986b 0x16dc2d986d11052 0x20c42a985570a0a 0xcf641989a113ca)) (q (w 0x194c27780ad1c35 0x167c2c285771266 0x39c2ca81e910be 0x11e407c889b044a) (w 0x78441889990a42 0x20f4396828d02ce 0x5fc3f886230d3a 0x20f43ad84b30ed6))) (q (q (w 0x24c407e88311332 0xcf441988d3125e 0x3e40768c350452 0x1aec1a5869d0cda) (w 0x24dc34e88311332 0x89407c80e71aee 0xc840ae866d186a 0x2a82056c69d17a6)) (q (w 0x188c19f836307b6 0x313e6a2816697fb 0x35de259817f051a 0xd0c00989dd06d5) (w 0x16142bb8bf10ffe 0x217448d889907ba 0x59c0f481e117fa 0xbfc146803d0b2a))))) (q (q (q (q (w 0x1dac70086fd0fe2 0x188c1128d770966 0x2fc6612891c851b 0x1cb45f886bb0519) (w 0x20c44cc883d0eb6 0xcf441988d301fa 0x8a4073822518ba 0x19b407c80ed186a)) (q (w 0xc84056834b0d3a 0xd8a056c15d17a6 0x39c07c82251abe 0x113c49285090b7a) (w 0xa3640189e50896 0xce43c58c310809 0xddc37982eb0966 0x377c4678e0718be))) (q (q (w 0x1e142d3825d04be 0x20cc40189e5107a 0x147c29084e31486 0x3f434e88311332) (w 0x1012190c28701da 0x1174171871d0f16 0xde419c82930452 0x96c6c4805f0fd2)) (q (w 0x1d6c3c283210eba 0x14842718287107a 0x1a7441889990a3e 0x7845ff83788643) (w 0x380c5fb825b05fe 0x22a446783dd0eba 0x3e4190861b1262 0x2b429082870a3e)))) (q (q (q (w 0x1d6c4cc8a43051a 0x20cc41887850e5a 0x2b60ae869d107a 0x5744728c2511c5) (w 0x61c38c4287815a 0xcec0f781e9030f 0x1c3437e8069123e 0x117c6f784b30e62)) (q (w 0x58c0b28d110992 0x148427185070a12 0x2d0c15b433d8a3e 0x9843b282b9153a) (w 0x1b9c179864316ee 0xcc419c84170886 0x155c45788290426 0x317c25986fb1862))) (q (q (w 0x239c2d38e0708fa 0x14842718a4311e6 0x113e31189990a3e 0x310a336c2130ac1) (w 0x31f44574925882e 0x113c29084e308ba 0x225440180fd01da 0x20cc4f2833d01f2)) (q (w 0x20ec41e87850e5a 0x266428f88e711e6 0x22541ee869d1062 0x2664143833d01f2) (w 0x20ec3c2872d13ca 0x1a7441e88331062 0x2b447388f311ca 0xa943af40ad82ba)))))))))) (q (q (q (q (w 0x182468f415d8472 0x113e304849e850f 0x16c03187a512e6 0x14840b2847909c6) (w 0x344422c844b0992 0x1cb405685070a12 0x266441989e5107a 0x112e5e9869d1062)) (q (w 0x12a45a1c4a70b29 0x1bf45cc87e897fb 0x1fa261ac74d02fe 0x16a43a480070472) (w 0x1652003c999054e 0x355c61a82398fea 0x20f43ad80fd01da 0x1484271834b015a))) (q (q (w 0x2f4c2a988311332 0x1652153c69d0896 0x16a629084e30aa6 0x24b444d89ad126d) (w 0x26b6108859e8e93 0x382c42488ad10da 0x15ac3a48c6d00ca 0x3e439680070966)) (q (w 0x3f40768d57186a 0x20f43ad88311332 0x31762b2834b0d3a 0x24c43a4856b0965) (w 0x37146e84d1f8aca 0x347c0f583fd17ee 0x1e142a982a718ba 0x148427180f90e5a)))) (w 0x3b46ab8c3517a6 0x20c44cc844b01fa 0x2b434e883d0eb6 0x2a78696)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,37728311669551449142920810180736693648573962797060),(5,37887460549781589250162963966414004372),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(20,61661710828967140980301966),(24,125355601207437),(44,7932847631706153353351),(51,19948161548430509430849540),(58,7969808679346279424133),(75,923324245609709713),(76,1491011),(82,277700821169431406551924067374575217836072),(86,448185073570311969668955021337),(87,8117436686676624883860),(89,113260906021007),(98,7563885732482690171016),(105,1950086128187113491),(107,14496817297),(112,548888),(113,267426484283635801780595769380),(119,1860015785242763283),(134,125908376821907),(145,8449599696438547423365),(146,8634035592734449189021),(150,954862087519248519),(151,1044962121640173764),(157,3456759802112509794809503356645026060241616900),(165,120411020517511),(170,963870386419859607),(171,1053948427489345695),(172,16979976351),(174,8194816467083355486296141260275716),(186,127008022667411),(191,556758782783325891885285063127003167866884),(194,2150128559605231334346751075393563),(195,8701851945351879022627333664309267),(200,3394583732575260581908),(202,118761685926023),(204,70126183859670450447646854),(205,218259904036963),(219,11363757329598631878676),(221,1031427681311695017),(223,1139532214645030940),(233,972895730904801415),(238,69519986937905258561773718),(239,842273746303737998),(253,128655813763229),(258,14765252753),(263,7121298999746992775313),(270,224307217989731),(271,213861857525859),(272,216060880781411),(273,125359158239381),(279,107598235323386772274356229),(282,7221260807318735326679160785797124),(283,10773348923201055662084),(284,1837520880809918494),(293,8707908163811694452869),(296,139102919237789),(303,108203325431501441642864647),(306,10846928735012546469894),(307,10847144907794660253702),(308,6004321182859828938078344638955526),(322,1098981675319574565),(323,16980418736),(326,1032496700494722388863717212185),(339,31905143430960668945310868729244229657),(343,1806001728584532012),(351,7261835529744121302002566739337252),(353,127008761110697),(356,128452353101016640017170444),(366,72241914774010535626440844),(370,3992255357787822697983132766719908444970729476),(379,1035927428419862556),(384,14905446628855839596585),(400,164714279970299055416571476730046929248281),(414,321047155025504792637797505635759971279747843262455828),(429,128655813943456),(433,103366241058964),(438,1139516820744831124),(445,31435871731111197359398950),(453,7646775461746462017157867916984340),(456,15503646879),(463,9003042531802678108308),(465,3210116313278843166745),(466,1532059),(488,1053948428361777309),(500,16980025517),(505,1135011022027219100),(516,954848893111279751),(521,13208364209916567396422),(524,4464580475935166504980),(533,2454429084098610541974714692476953),(535,139104932954300),(542,869299194304913553),(548,1040432131183288470),(549,3671532122687995592476582287187988),(551,125907370541192),(552,108311694327940),(553,109411205955716),(554,116008275722372),(555,124804368744580),(558,164714279970301531296650101534891767488537),(560,1459212463857246212),(561,1459221259950268420),(571,1026937276964839556),(575,1468229558850871302),(577,2040023),(583,14497095837),(585,1035945575865442438),(601,15053020595190753755202),(603,112709740839044),(604,15503827137),(605,113809252466820),(607,138554036224207),(608,120406322233476),(609,186922681524277),(615,15053034108739421585474),(616,128452353245149422426816524),(619,887303695062114436),(647,990910129817165977),(649,990910679573102740),(652,139102718173332),(654,3468379745758919294996),(664,15369674888),(665,15503401095),(669,16980418748),(671,136903627546777),(673,136905574121687),(676,824256599485046934),(682,567611593208238103180267554874140695871508),(687,118761551298717),(688,16979853469),(689,120960977617050),(709,14429986969),(715,118761551667360),(717,1044962121640239237),(721,118761551569053),(724,12914261134902290997278),(726,15436906723),(736,13134550210374026240036),(740,1062977070777794724),(743,1053969318680010888),(752,14496768145),(753,2040039),(767,16712106153),(771,127558852845766),(779,16711876777),(784,139104127295679),(785,235),(786,127557845958789),(787,1139539361538760885),(791,1639370194458083372),(792,1639378441399271468),(800,1135037413527748780),(802,201218077605934),(822,16980123805),(836,959366238378950809),(847,16712106216),(849,1031424932129906845),(854,30225949706249592599789572),(855,3468379745756368838681),(861,188022864404559),(863,16980025501),(878,139104060407996),(879,11363577188362718978073),(887,1751936540138848260),(888,229254349103124),(889,1769950938648330244),(890,1787965337157812228),(891,129757942751377),(892,2398324456702026702877),(893,1823994134176776196),(894,1842008532686258180),(895,7748447747163028619411),(896,3481897),(897,3514653),(898,3547445),(899,106115489980583),(900,188023401275399),(901,3252489),(902,3350793),(906,3481873),(907,3547409),(908,1932071729677631507),(909,1751958533056086060),(910,1769972931565568044),(912,3252501),(913,3318037),(917,3514649),(918,3547417),(919,3219739),(920,3350811),(921,3416349),(922,250091696365714678103039680517),(923,139104663568468),(924,3547421),(925,3547423),(928,3350817),(930,3219749),(931,3252517),(932,66498004443748618063052828),(934,3350821),(936,3252519),(940,31433842382079912250122248),(941,3547433),(942,252568483138699707912049303558),(943,14905230450026009223186),(944,1783483730447679532),(945,14352044320389790793794),(946,1819512527466643500),(947,14499618272979467206722),(949,14794766178158820032578),(950,14942340130748496445506),(951,125908847075538),(953,2531609),(954,160950945671151468505186172948),(957,6287809451552621436589773842071556),(958,8634116662475879710870),(962,3547447),(967,32038895686789422668677150),(968,3350847),(969,14429659271),(975,3547457),(976,3187015),(978,262473514794756239832709087236),(979,3285317),(980,3318085),(982,6678423998692394975260),(984,3252551),(985,3285319),(986,3318087),(988,139103590383803),(989,76473192193778621430956192),(990,14610298737421724516418),(991,229256362475570),(992,1837536825943212090),(993,3285359),(994,3285329),(996,3318109),(999,18858303558),(1000,12581242475300793319484),(1002,3514709),(1004,50583374045251),(1006,16711590057),(1007,106115154387104),(1009,89464347894028006462652423),(1012,846840451219166193631501688839),(1014,756685010740740136),(1017,1026900988382969956),(1019,954843394345042004),(1020,864771401797632064),(1021,1134987379439861884),(1022,963850593599782998),(1023,819735405523927094),(1025,3416421),(1026,3481957),(1027,139102651064516),(1029,2941225),(1031,3481959),(1032,1031443076219551892),(1034,626473226745202337637497864212),(1039,16980582569),(1040,1035908187637710950),(1041,684627416702812184),(1043,810728206269186100),(1044,227057339220018),(1045,657604719426961424),(1046,881506399244266231986032812052),(1047,15369183365),(1050,3449209),(1051,544992735691186196),(1052,24093073512),(1055,7084373967159050666048),(1056,1130509071734243476),(1057,107598382910851808959569961),(1058,126034354072493372836585513),(1059,3121473),(1060,16980418780),(1061,1098981675453816996),(1062,1134992872366907445),(1067,15570952368),(1072,125908578640008),(1081,8117436686676624883865),(1086,544994935452770340),(1087,1117012568181407864),(1093,1139516820744765464),(1097,9335079442970970595496),(1102,906280311455140562511805661222),(1103,15385071003414905503780),(1115,2072825),(1116,711649014467035166),(1124,1053948427958984857),(1125,9335178529859219923118),(1126,1031423831812808851),(1127,13208364209366676987945),(1128,1044961022127964293),(1129,1878069770868924493),(1130,127006546518191),(1131,139103925969077),(1132,1035953266741813289),(1133,1116968032187777040),(1134,9150242661430939549736),(1135,9334921796642577686697),(1140,107598235332395619655786537),(1151,887309742174822532),(1160,187468410421256),(1161,9150409303414520447096),(1167,170428463505427),(1170,139103724642463),(1171,1396151622304153631),(1177,981897982156210240),(1181,8560329705973257527465),(1183,188570405363762),(1185,76473007690308537493561500),(1186,1139516263136411678),(1187,76170776109298042581254292),(1189,9335097462319832539309),(1190,130857454837965),(1192,1116972980930379896),(1194,9335178535360200933549),(1199,981901280825409620),(1205,981902380337037398),(1210,139104597344356),(1217,7932964725840985636894),(1219,869298644079460476),(1221,99517413433477),(1222,104465887043734),(1223,846776247090651269),(1224,6383316631413488566420),(1225,128655814025388),(1226,11363577188362450542617),(1227,9002880402216092672153),(1228,3383639),(1229,3383607),(1230,2287643984012358393864),(1231,3136225745947647541273),(1232,3416445),(1233,1949907),(1234,391851652635893780),(1235,423386195876323348),(1236,423386195876323336),(1237,170428463505461),(1238,14765236369),(1239,139104060408021),(1240,1310813),(1241,14430101654),(1242,972894631594729605),(1243,11363464594523139842073),(1244,1067452076055625780),(1245,1067469668241670228),(1246,134702322122872),(1247,1134995625105424414),(1248,14563606552),(1249,139104597278908),(1250,990909030104211609),(1251,1116981226327506974),(1252,7969754636151019479173),(1253,626464157476630468185081511990),(1254,16980238526),(1255,139102986444981),(1256,2072789),(1257,139102986346669),(1258,128658364006559),(1259,16778797215),(1260,2941271),(1261,11474329710398611537961),(1262,16443564239),(1263,100616455315606),(1264,100617260621974),(1265,4464580473187864035348),(1266,3416405),(1267,1040450275608510614),(1268,1950115267191676969),(1269,1098997070630109389),(1270,139104597409980),(1271,169880721203220),(1272,139101979844796),(1273,2040024),(1274,9261116804849248575636),(1275,689132662241525788),(1276,1053948428160475305),(1277,954869236693827668),(1278,990910679573176468),(1279,106115489931424),(1280,1387138925356941332),(1281,139103590645948),(1282,9297848145814540156980),(1283,139104663273524),(1284,262470492037476332793191841836),(1285,131407344517292),(1286,824256599686299783),(1287,1098995419684708499),(1288,106115624304809),(1289,118210855846020),(1290,846776247359185044),(1291,129757942775983),(1292,1139538264442929327),(1293,20737630312),(1294,1139548159443738805),(1295,2039961),(1296,120411020517526),(1297,8560185559446818193543),(1298,1053942930065424534),(1299,1139548159443640477),(1300,382843353869525012),(1301,1053947328648847525),(1302,3416373),(1303,139102717739165),(1304,2793781),(1305,2924885),(1306,31435797993682745161973780),(1307,139102986346653),(1308,1139511323186667668),(1309,128655679742124),(1310,810736453880905780),(1311,963858841211682880),(1312,139102986403949),(1313,3383655),(1314,972895729294295190),(1315,16980312269),(1316,16980287676),(1317,14496817305),(1318,16980476117),(1319,139104999612573),(1320,130857454641349),(1321,1126020867819806867),(1322,1044930232648499336),(1323,8560158544446727987336),(1324,106115624149152),(1325,127558718169257),(1326,139103791587497),(1327,106114214838408),(1328,92919471218836),(1329,1044961022799683748),(1330,9003029041896664555698),(1331,2072814),(1332,1396149423549374502),(1333,1139539361270243502),(1334,89464347885020807342129157),(1335,1387141674270367780),(1336,100617461948569),(1337,1121496924677243028),(1338,1098977826827305021),(1339,1396149973036736550),(1340,1139539361270186141),(1341,14429659281),(1342,544992735691186244),(1343,73753108896977124009885844),(1344,9224471039422762541239),(1345,3514711),(1346,20871569478),(1347,89464348029142593159110694),(1348,8633932011042128601238),(1349,9335151503865624019122),(1350,1053948427959009437),(1351,9297717489193711812632),(1352,235299649544230),(1353,869299193499615293),(1354,15973810349),(1355,2007278),(1356,36573843420999817516859428),(1357,9298230998519359766732),(1358,16845750444),(1359,391851654179602470),(1360,128655142830252),(1361,810733700538114069),(1362,11363464595622852796441),(1363,11363577185613537116185),(1364,1053948428361834670),(1365,1053946228801650845),(1366,7084401004151520624668),(1367,9335151507164830122148),(1368,1098977826827509908),(1369,1765463286771990558),(1370,9002857884215941685285),(1371,9335097462319832473764),(1372,125908578640070),(1373,206716307021865),(1374,134706147893431),(1375,187468880224276),(1376,414377897109954580),(1377,3394583733124747919368),(1378,7895855029175781105673),(1379,186930197921877),(1380,1396151622304055327),(1381,16980492478),(1382,170437120548902),(1383,170427993727014),(1384,8560320698775009263749),(1385,6494033124652764766350),(1386,779210706197266572),(1387,118760544739481),(1388,9224471039422963835027),(1389,1053948427959181472),(1390,8523260544995784310824),(1391,69520245214845787398537369),(1392,186926976696405),(1393,32040039506528530462162974),(1394,53199193175658590463164552),(1395,972870438983245972),(1396,623995531359238162279860240532),(1397,1302681),(1398,1062977069301235887),(1399,118760544739464),(1400,113260906135695),(1401,6715317451105014849557),(1402,1531292598487195668),(1403,1531292598487195673),(1404,16712106197),(1405,2040037),(1406,16979828889),(1407,15839592679),(1408,120410953269398),(1409,8560081978854747472005),(1410,2040021),(1411,963857191877664901),(1412,127008291619031),(1413,972895730301067411),(1414,9150553435095270719608),(1415,8633945526239661129876),(1416,16778797239),(1417,423388948346871828),(1418,14765236377),(1419,465521675725584822268471689356),(1420,462804790350093481308189430282135533568004),(1421,9003038032051945513128),(1422,1053948427489362077),(1423,109413689344135),(1424,614092010897345138692159750264),(1425,249),(1426,13208620918393929523298),(1427,995397782700515474),(1428,972869339471618183),(1429,22884835398),(1430,73752444805181622010978437),(1431,972885831676248197),(1432,9335115476717939490980),(1433,881489779466072385641662685252),(1434,972865490979594373),(1435,2048111),(1436,107599010100150316762169380),(1437,139095536541757),(1438,869295345343258784),(1439,1130537659506532500),(1440,12544925484194460246084),(1441,1576312102422421534),(1442,106115154460838),(1443,13134969046789176180772),(1444,15503909032),(1445,139105000005820),(1446,968361891083763848),(1447,103366241058837),(1448,7969952822025031950489),(1449,22952861783),(1450,972894631259324552),(1451,124807187701924),(1452,2048231),(1453,124806717800596),(1454,968391031027835033),(1455,15973785776),(1456,3166850113202627131669033295454382120826470417),(1457,1040432131183132807),(1458,128654538801311),(1459,9224227821401236897926),(1460,9298023808193663434908),(1461,1031423832416747653),(1462,16778125375),(1463,131403921899695),(1464,139100503294127),(1465,100617462079638),(1466,76473819410093227761827990),(1467,13208364209916567396390),(1468,963870386419851397),(1469,869295345141809302),(1470,1053942930266751126),(1471,170427993604115),(1472,106115154485398),(1473,1071970524056510609),(1474,1139539361270259893),(1475,92919269892244),(1476,959375034069352613),(1477,16711876789),(1478,127008089636999),(1479,453139858071396603970599354503),(1480,163423802254450952530827460612),(1481,1581215),(1482,1139539361538744494),(1483,1531292598487392285),(1484,10773348927599706152964),(1485,1071984270167023814),(1486,1139539361538695328),(1487,73752444949314401467441285),(1488,14496825437),(1489,1556652),(1490,2048063),(1491,20804755511),(1492,1121499673590669476),(1493,14429634695),(1494,129757943226544),(1495,129757875667113),(1496,1139516271324741790),(1497,122407650373614628820762655),(1498,959366238378991749),(1499,9002835366219214913669),(1500,959382732328190084),(1501,279256165937225748),(1502,2398346975800010727444),(1503,6752319063033396625460),(1504,1040457420756091049),(1505,12544240884268098854917),(1506,869295345209041056),(1507,1098981675319574661),(1508,564567155771003225575670390932),(1509,130857722962095),(1510,229253879201812),(1511,2150190453584585897409895756611588),(1512,2072766),(1513,66527433572439),(1514,108202919607636519910039593),(1515,959372833770864776),(1516,9224218816401206665373),(1517,1139539361538752701),(1518,139100838273117),(1519,8560316189677756973254),(1520,106115690315806),(1521,1261054627055607827),(1522,16980123807),(1523,108202698242201285109932073),(1524,4501446939737518915604),(1525,118761685926095),(1526,4464580457792821952520),(1527,8486529194685113376822),(1528,106115019661366),(1529,186931808477204),(1530,869298093987987615),(1532,13758627997),(1533,1040437629077045417),(1534,192420910833694),(1535,869298093987987519),(1536,9150553421901131186296),(1537,186923151433795),(1538,1139544858761207973),(1539,139103590424749),(1540,7084252332579876970517),(1541,16980041887),(1542,14429986973),(1543,37480722203628425615786028),(1544,32038895664264827462058000),(1545,14765695136),(1546,906280311455140551514877444134),(1547,3099395315889445421062),(1548,1098981675453816980),(1549,2072807),(1550,139100435562550),(1551,1603340298196131876),(1552,1139542110049312935),(1553,106115624247472),(1554,12953510069),(1555,170427993694255),(1556,118761685328007),(1557,9335079442971306139816),(1558,10330559509787811454981),(1559,14295498909),(1560,188022595969055),(1561,7121258459652959666300),(1562,4560967948561005738517043783241608947717783556),(1563,869298644079050780),(1564,1139516820879220884),(1565,106115490046128),(1566,1837524728295251974),(1567,544992731664162836),(1568,544992731664162824),(1569,16980435134),(1570,1396220891536703526),(1571,11732683208822041722910),(1572,15571148976),(1573,1892528),(1574,13134568226422474448964),(1575,153946392043528),(1576,579421832443704358699682267190),(1577,100617462005910),(1578,4464580466589988864008),(1579,104465887043750),(1580,9335043396581295685780),(1581,990891432146198592),(1583,107606942200102012205047885),(1584,1892542),(1585,134702322122836),(1586,15503999191),(1587,703169589535524665697258078220),(1588,108312969494662),(1589,89464347758918367367462917),(1590,1261043631872221192),(1591,235847391846420),(1592,127558852591782),(1593,128655813984433),(1594,869294795519344656),(1595,1603340298196131908),(1596,2072783),(1597,8634058129426028748932),(1598,106115489849501),(1599,15705055404),(1600,1031430430090764457),(1601,31133566412661804285370376),(1602,130857588760753),(1603,13208332683068297371689),(1604,119996218156275477900427289),(1605,1044962121640239240),(1606,14497095833),(1607,972878135564640391),(1608,139103925870751),(1609,16980041909),(1610,15089819494550180372486),(1611,8412679160296561352741),(1612,2941239),(1613,11745460383),(1614,1139544860908757149),(1615,19647073881740212246355976),(1616,69519986937908557700579462),(1617,414377897109987353),(1618,15503704239),(1619,14295769245),(1620,959366236432547868),(1621,40546078726349731936860903593536077972),(1622,1044953874564186245),(1623,69823915709452973465993350),(1624,170982246203442),(1625,73752444949314404689027219),(1626,16712106200),(1627,118761685704839),(1628,2150158272886700134584118252052486),(1629,16980287693),(1630,16778649759),(1631,19948751844240868136501252),(1632,196269000269892),(1633,127005875388591),(1634,855784546461147305),(1635,13208724497886757011494),(1636,981886983952621719),(1637,972877036053012613),(1638,1031424932129833108),(1639,139105000005852),(1640,262470492037476332790507159556),(1641,128658364178609),(1642,127558718431408),(1643,16711983320),(1644,16711983257),(1645,7969817696441138839687),(1646,972895731106373785),(1647,1139544861848379582),(1648,139102986404013),(1649,131404995559591),(1650,950343643813716100),(1651,118761685434515),(1652,238048428613685),(1653,104466155495590),(1654,972865490711117959),(1655,127558852821190),(1656,124833028351989302738477094),(1657,73752887527039391577047172),(1658,959370086871089300),(1659,9003056068993060610221),(1660,130881457479341632779640870),(1661,8486358058453056209064),(1662,9039940530147129966760),(1663,104465886789671),(1664,9002984002601856114836),(1665,2040052),(1666,12654934865557425012774),(1667,106115624304815),(1668,13909340484717529980966),(1669,27716673606),(1670,1031423832416821381),(1671,1761440),(1672,1531276106215890964),(1673,118761685704851),(1674,70729281737444505093890196),(1675,3088695),(1676,1387141674270367764),(1677,169876694179860),(1678,13208945174268498165830),(1680,14765531293),(1681,9002898420463094104198),(1682,1261037034802487321),(1683,972894631259308180),(1684,139102516682909),(1685,120960775872665),(1686,14765531295),(1687,1031424932129874068),(1688,1535760461839351828),(1689,1556655),(1690,855780147206545558),(1691,14765260953),(1692,14765531289),(1693,9003002018649833898131),(1694,2048175),(1695,1802455),(1696,27649843304),(1697,11363649242107862130708),(1698,1802273),(1699,16980123831),(1700,1802453),(1701,1892563),(1702,127558852821199),(1703,70126147096801536703266948),(1704,14765252761),(1705,1031427680908943508),(1706,92919471218838),(1707,66527433515075),(1708,1695934),(1709,1044931881915957381),(1710,1044961020786090148),(1712,8560140525649903517832),(1713,1139511323186725012),(1714,972883632652992660),(1715,11363577191111095369757),(1716,1261054628464951321),(1717,7822122094977765023765),(1718,968366838886088852),(1719,8818588628805050089668),(1720,66527433515078),(1721,626473225859560463716573192213),(1722,604186074354943536044875022504),(1724,106115489988767),(1725,954848886466486293),(1726,981897982155882520),(1727,959366236768223379),(1728,1139541563313414316),(1729,27716730967),(1730,76473782561669116780339374),(1731,118210789040281),(1732,1697904891965882375),(1733,423386197889835061),(1734,3468379734761185419284),(1735,1031423832416788613),(1736,6973648475517619568776),(1737,2039989),(1738,73753108896977125284954260),(1739,864795044384989340),(1740,4464580486930349924377),(1741,1126030764431302828),(1742,15503589545),(1743,8560104494653659848837),(1744,529893651406141811864989008023),(1745,13135149190774271000612),(1746,10330307299411780313096),(1747,792717656788680840),(1748,725130123245985812),(1749,990910679573119109),(1750,139104597156028),(1751,9334917296341552373918),(1752,2072639),(1753,20871848040),(1754,207264116547604),(1755,544992733207871526),(1756,544992733677674549),(1757,1071983720276967590),(1758,4464575970687882534953),(1759,15503728809),(1760,262474119257666047147430658054),(1761,972865490711109768),(1762,1396172513494884393),(1763,1261024939771830280),(1764,1261054628464893960),(1765,89464348038150891925479432),(1766,8486358058452854882472),(1767,1391641423996231705),(1768,30830486412040401280090116),(1769,9002826357370357186621),(1770,25300754502),(1771,13134550210374361653293),(1772,8560104494653659881605),(1773,2150190453584401461496005454520324),(1774,16778715295),(1775,1697913688528707625),(1776,1387199398966370354),(1777,1387199398966370324),(1778,11363649245956354228265),(1779,2150098845719447346883892655210500),(1780,108203325431501441642840071),(1781,17613609726801645310645872814238875652),(1782,1949759),(1783,188022326894599),(1784,15089756444154457636868),(1785,869295345208918175),(1786,99516809379901),(1787,55012618830098828113281158),(1788,1261030437329993735),(1789,995408780232728640),(1790,807226369962101599172454383657),(1791,6937391310818833386594080666288169),(1794,6896266881057855160135903675990020),(1795,123625283092460845251313668),(1796,67797524066769466065293509006912405508),(1797,125356473286756),(1798,4464580475935032287252),(1799,14765252765),(1800,653651987263137681299793297412),(1801,307041169708493860410606764060),(1802,12839492372788234780700),(1803,153940822007828),(1804,117270269033569116127502364),(1806,1134999473194803240),(1807,186922681245716),(1808,869295345343062151),(1809,544992735220932628),(1810,1139510773430009884),(1811,4665429631618367272255947830181916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756143,get4 s2756143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c45fbc4a91c11 0x2f4c29084e30b2a 0x3b46ab8c350fea 0x20c44cc844b01fa) (w 0xd2c056883d0eb6 0x317634e883313ca 0x9746e58b990521 0x347e37d8dd10e96)) (q (w 0x18245af80bf093d 0x15dc499864d09de 0x7840f4885f0b3e 0x11e441e872d02ce) (w 0x116441889990a42 0x279428284c51136 0x113a05fc69d1066 0x12cc05f8d5f80b6))) (q (q (w 0x148423c892d1262 0x20f43ad8d57186a 0x279428284590696 0x20c44cc8c311066) (w 0x113c70540bf8d3a 0x16c22c84790dd6 0x148441989e50a0a 0x1cb463688311332)) (q (w 0x317405f869d107a 0x3f407c80ad054e 0x1484271844b01da 0x2f4c34e88311332) (w 0x22943368978817f 0x362455a87e8854f 0x20c44cc883d0eb6 0x30d43fa85a88fd3)))) (q (q (q (w 0x266407e80ed1aae 0x1a7441e875b1062 0x12a42ca45a98696 0x1eac29084e308c6) (w 0x26646ab8c350fea 0xd2c41e875b1062 0x1a7441989e50a0a 0x16a607e80ed0b52)) (q (w 0xf743f48bd51ba1 0x25cc45480070d2a 0x1d6c1a5861b0c3a 0x1e4188a43107a) (w 0x30523f4c9cf1245 0x9746e283770806 0x30643f48ab588ba 0x15ac61b82a70d2a))) (q (q (w 0x290c3c280070966 0x355c61a88250a42 0x30c41a5883d0eb6 0x159434e88311332) (w 0x3b407e80f901ce 0x84c208844097ab 0x3056452891907ba 0x31761488b990525)) (q (w 0x31426bbcc251131 0x31d403b806d10ae 0x16c0b381e910ba 0x167c22786090aee) (w 0x35dc1ee8c190426 0x20f43968c150d2a 0x20c44cc852108f2 0x20cc4f2850508b2))))) (q (q (q (q (w 0x131455a86230d3a 0x290c3c28463000e 0x30d441287ab0a42 0x1d6c41889991aae) (w 0x2794282834b107a 0x16a45ea869d1066 0x148427180f901ce 0x20c44cc80fd01da)) (q (w 0xbac20240078d3a 0x112c00380be8b53 0x1ab2003c0ad17a6 0x7c3d240bf803e) (w 0x3444290816509c6 0x239c0568bd30897 0x266441e872d11e6 0x141c28484c91062))) (q (q (w 0x1c34e883313ca 0x1324225851e956b 0x3872225c5070a12 0x32ba5eac8e31816) (w 0xf423e88f10b56 0x23bc47386ad182b 0x2f541b78c5188f2 0x77c3f64bd591ca)) (q (w 0xb5412682b7014a 0x17142e5885904f2 0x16ac2fe81f50bd6 0xf402088f102ce) (w 0x1fbc3fa86f31c0e 0x11e434a88e717fa 0x22bc22c88e50a42 0x2aca052c623098a)))) (q (q (q (w 0x2ace27181df8de6 0x2f5425480a5182a 0x147c47788e7115e 0x2964cc852108f2) (w 0x11640528d5f18d9 0x20f439680ad11de 0x3e444a80ed01fa 0x26642908479156a)) (q (w 0x1c472869d1062 0x239c3b18e18814b 0x266429084e311e6 0x23da5eac55311ca) (w 0x15945ea856b193a 0x23bc34a80a50a0a 0x225441989e5015a 0x266428f8ab501f2))) (q (q (w 0x296003869d1062 0x148407680fd18a1 0x306434e88311332 0x23bc34a80e707ba) (w 0x3e444a80a5015a 0x1fb25eac007156a 0x22bc1b5818d049a 0xf46c4845d0662)) (q (w 0x2bc25986fd1c0e 0x2f5428285650aa6 0x20cc4f288f311ce 0x148427180ed01fa) (w 0x1a7441889990a3e 0x22541ee8c1911c6 0x1a5455a80e701f2 0x1c05280ad11de)))))) (q (q (q (q (q (w 0x138c47381de807b 0x63623c8c14815f 0xae44c9832d0885 0x7a40e288590ef6) (w 0x77e31188f311ce 0x2bc0ef8d5f02cd 0x239c22c818d1ba2 0x3f441e872d0f0a)) (q (w 0x1484271847901da 0x1a7441889990a3e 0x39c1ee8c1911c6 0x84c05688ef0d2a) (w 0x2ad407c8895014a 0xf601e84a9000e 0x84c01e89b10a09 0x29434e883313ca))) (q (q (w 0x1c55a80f9112a 0xf63678358800f 0x23e44588c0b1219 0x8b41dc8358814b) (w 0xf341578788815b 0x6360098826815f 0x77e1ac82c70c61 0x292163ce1f1859)) (q (w 0x31b405243cd9862 0x23f425986fd00be 0x313a1e6c3cd1212 0x317c2d3875d00be) (w 0x161c29084e3079a 0x279441e872d121a 0x20c44cc88331006 0x23f40768aa30d3a)))) (q (q (q (w 0x1d7a1e6c42b01fe 0x1bac1e6442b8df6 0x31f41f08ba2879b 0xf8661888b117c2) (w 0x1b9c221865507a1 0x5fc48382ff0822 0x138c1f084b31c0e 0x19b448688d30a42)) (q (w 0xc8447d88f90426 0x20cc41e875b079a 0x2a8c34e88311332 0x3fc48488fd01da) (w 0x26e436b417f8c46 0x24342c3868d0d62 0x3fc0bf89051546 0x3fc5e988fb0dd6))) (q (q (w 0x632190ce23000e 0x2fda0c6c00d0022 0x242447e83cd895a 0x1b3e35d84b287c3) (w 0x2d0c48488fd1332 0x93a1f0c7f507c2 0x172c00684430596 0x1b44304864d0752)) (q (w 0x15ac28284590996 0x164c61884b3098a 0x19dc35386b707c2 0x104437286e70cde) (w 0x243410989a113ca 0x30d455189050cda 0x1d6c418899902fe 0x23f448480ed107a))))) (q (q (q (q (w 0xc8434e883317a6 0x188c0038e2301fe 0x11f46af8d1e898b 0x15ac282845908ba) (w 0x138c1f08c310966 0x131447c852108f2 0x30d4190866d121a 0x23f4484817f120a)) (q (w 0x388c07f8aa301da 0x20cc4f2883d0eb6 0x1c34e88311332 0x1cb4163417f97a6) (w 0x20f441989e501fa 0x9a20bfc17f0d3a 0x1c74273874f0bb2 0xa4414a82e11412))) (q (q (w 0xedc1188358858f 0xf860208e108643 0x1c342908165187e 0x20f4396845f0d9e) (w 0x23cc47388311332 0x344428385090992 0x1a7441989e517a6 0x1c47080ff11ca)) (q (w 0x20f4396844b02fe 0x23cc47388311332 0x27940bf88e101fe 0x1316003869d1066) (w 0x23dc57a8d211129 0xcf4471841117a2 0x20f439687851076 0x23cc47388311332)))) (q (q (q (w 0x238407f85070aca 0x1c34e883313ca 0x1cb422584c502fe 0x239c4188999107a) (w 0x5fc47080ff11e6 0x1c34e883313ca 0x21bc35f888e800f 0x302c43844c590ee)) (q (w 0x188c5be475d90f2 0x26c6300849a8f13 0x34ac45a49b98a9a 0xbac5bb4ab58a9a) (w 0x2f561f38bc89687 0x5ec08580710ff5 0x30ac2a68ccb02ee 0x28f469b4bf7842e))) (q (q (w 0x45c1ee8bc897fb 0x30564d688509793 0x241251cc1171471 0x3652616c90d1092) (w 0x243c34a8117067e 0x188c47d892d0f5a 0x97453686ac8f5b 0x28e448740bf817e)) (q (w 0x282251cc9371136 0x2292536c47b04b2 0x289e3588849144e 0x222e43b888b111d) (w 0x21ea5e4c20b1791 0x5c424e4a399472 0x2dd63118b74986b 0xada2f5c27b0bd5))))))) (q (q (q (q (q (q (w 0x188c1c18407081a 0x15a42b68cd0989f 0x6c6354c518202 0x31d66a8889098d7) (w 0x231a60acc1510dd 0x18744144c7d9aa2 0x2c5463a4c9d8c3e 0x32be63e888e98eb)) (q (w 0x21e4695c21706d9 0xc0c3b04c399872 0x89c1db83589abf 0x1534304849a9b2b) (w 0x8b40ef882c9c03 0x210c59d884483bf 0x2e7448c48438a0a 0x2f40334b3b8c46))) (q (q (w 0xb14701c295017b 0x23ea162c0e1057a 0x1d441344a399472 0x29b6148876114da) (w 0x22fa303c5fb0c0d 0x118a705c9191816 0x13242b887e70f4e 0x1e8c23d821e8f4f)) (q (w 0x1b1c41484630f4a 0x2212708c4c90f4e 0x2214452820d1a6e 0x188c6c04e199092) (w 0x28ee3118a3a9b03 0x386e2b585670f79 0x24c2183c3071abd 0x222448e88a91192)))) (q (q (q (w 0x161c4524d5f8c46 0x18cc30485c89c3b 0x223c70089789c3f 0x38a62c388489c47) (w 0x221445288c91259 0xa42715c6231232 0x1d8418382e100ce 0x24b2716c0e10dea)) (q (w 0x1b42717c87b1c02 0x24ba1dac6ab076a 0x38524dcc87b1372 0x2ec1864e15894e) (w 0xa4a718c4f1061b 0x38b414740bd817a 0x2f2719c0e1179e 0x95c3b040bd81c2))) (q (q (w 0x13243564e35851e 0x381271bc5070a12 0x21ea702c4a71c2a 0x226c49b8587156a) (w 0x4141158a00956b 0xeac1808e349c73 0x38d61998353076e 0x381637e87eb1c09)) (q (w 0x38b2718c08f1c61 0x380a15ec2bd14d2 0xa241864e0381c2 0xb8c3b0430d9c06) (w 0x25c44ea88be9c77 0xe5441449718c46 0x85c223439586e6 0x316e62d89089c7b))))) (q (q (q (q (w 0x29a41b983930361 0x19c05c83070672 0x13346e88d1f04ba 0x1bd428186ad094e) (w 0x2124496406781c2 0x2cec49640b9926e 0x30b450e80b88363 0x1bf440d81de8727)) (q (w 0x22c20efc45f066e 0xc0240dc907124a 0x359c0f38435066a 0x2f442b883f50772) (w 0x382c3b6876b0fce 0x388c2b2884912e6 0x384290847909c6 0x266441e87050f3e))) (q (q (w 0x141c2648d111062 0x20cc4f2850908b2 0x212470549258d3a 0xea46f18b3094d3) (w 0x3862501c6331406 0x2c52598c1030aca 0x2cee44288a51c3a 0x2e8c53383991415)) (q (w 0x1ac45a58e1f05a2 0x2cec22c8a0b8c46 0x2cc659885050206 0x83459dc54d0b41) (w 0x223c08188ad1a3f 0x2794598cb311bc7 0x2f4c492869d1066 0x1f2470a4925800e)))) (q (q (q (w 0x18c460783b91032 0x34446ca83590b82 0x18c61168507105a 0x2cec57e82011121) (w 0x148402087e28f93 0x16442598c950fc7 0x1f243ae48198b26 0x8b4070845b1032)) (q (w 0x279442147c98206 0x8b460f87c91006 0x306c46047c99006 0x1d6c3e488329033) (w 0x1a744188999107a 0x200c31887c99bc6 0x20f4382883313ca 0x1c0708bd30d3a))) (q (q (w 0x85c4964631924a 0x6c650188850362 0x6c449b8d39111d 0x141c284856508b2) (w 0x210e5058e1c8363 0x21ba0d8cb310361 0x17040ef49258cda 0x8b4283850906ae)) (q (w 0x266411687e30f92 0x20c43ad86310362 0x20cc4f2880317a6 0x38434e883d0e0a) (w 0x232445641b1800e 0x188c49b888f1246 0x133c19b86fc83bf 0x1424416835708be)))))) (q (q (q (q (q (w 0x38435d822d0a0e 0x18c619a8e32899f 0x20ec0d387191c6d 0xccc1aa8d891c72) (w 0x1c1441989e50a0e 0x34443d3869d107a 0x20cc4f285070a12 0x1a7441e87051c72)) (q (w 0x1fd470285948f93 0xddc12e8dd09407 0x3cc19985930a42 0xccc64e83cc9663) (w 0x32540818a03079b 0x3844cc8b3101e6 0x20c441989e50f0a 0x1c1471c8bd30f92))) (q (q (w 0x1a741998d89107a 0x1f2600380e10362 0x23c70182891c61 0x1da438784f1058a) (w 0x95c05180e10dde 0x116c3798713045a 0x384377873d03ee 0x8b415e8a868147)) (q (w 0xa243e580a28513 0xc32051c333193a 0x138427482c5011e 0x7dc14482570146) (w 0x32744cc845b1662 0x3254081822d0666 0x1bbc3b4873d0e1e 0x15c2051c0e101e6)))) (q (q (q (w 0x1412144c5c10aa6 0x40c11682890146 0x38d40708c950fd6 0xd4c07986fb0dea) (w 0x36243e4822d1402 0x6c41998e39193a 0x20c45e9800701c2 0x1c5c382875b0f0a)) (q (w 0x20cc40189e5107a 0x384429040a38d3a 0x1aec3d241b186aa 0x2e5c0708d5f0513) (w 0x3444283856b0dd6 0x20c44cc89e50a12 0xb1a15ec69d1066 0xf141708d5f14da))) (q (q (w 0xa4414a866b066a 0x8ac00f835706b2 0x15ac37582bd0002 0x38428385091a22) (w 0x290c41e87050eb6 0x20cc4f28b971062 0x132c35642bd8d3a 0xd3433485030da2)) (q (w 0x3cc082834f0fc6 0x1aec70d42c581c2 0x3cc08287e30dea 0x1bac6af42c781c2) (w 0xd3c1628505058e 0x26644d0883d0eb6 0x20cc4f28b971062 0x176a162c2bd0d3a))))) (q (q (q (q (w 0x3846e88bcf166e 0xc3668f889a85c3 0x191c6dd433590f6 0xb84290434d8b56) (w 0x1b4435386670d56 0x1482170c22706a2 0xf14719834f88fe 0x132c17083530766)) (q (w 0x1eac3db8463094e 0x1c143ad80e1192a 0x290c4cc89a1107a 0x327407981051066) (w 0x140c34e8831058a 0x2f8471342e1857a 0x19bc33a85fb0dca 0x169431485cd0b92))) (q (q (w 0x16442ab88290da2 0x1aec08287a48b4b 0x17364cc8c9d01c2 0x2c4443c8d1f1131) (w 0x132c36886a7066a 0x268471585a50b9a 0x116441989e5172e 0x1f8c1a886eb044a)) (q (w 0xb8441e875b1332 0x1a7441882c50a06 0x1c5e980a3057a 0x38464a86ce85c3) (w 0xb8c0fc81c886a3 0x1aac50481890606 0x10c149819b1052 0x1484020804508fa)))) (q (q (q (w 0x12cc3a087311332 0x1fbc2ca8c9d01c2 0x1d6c0708e1b0ece 0x20c464e883d0e76) (w 0x1aec2b585530d3a 0xb1c11383510dd6 0xb8428285530ad6 0xaf407982c5193a)) (q (w 0x20f43ad8bd3000e 0x28c5cb88311332 0x62634e883313ca 0x21f4414862d0c61) (w 0x155c2908dd10b4e 0x4140798351095a 0x234c60f87e3099e 0x1c0708189045a))) (q (q (w 0x20f4382875b17a6 0x2664419880313ca 0x626051869d1062 0x141c2848d110361) (w 0x20cc4f28b971332 0x327441e87051c72 0x6c634e83331062 0x2f20fcc25d0bbd)) (q (w 0x4ec12b8a7705c6 0x1c3c1998227011e 0xd4a09dc0e10dde 0x20a4355813b0d8e) (w 0x1bac0fb81f9043a 0x138427484e70b26 0x1e142b58e1b09c6 0x2e5c52187170eb6)))))))) (q (q (q (q (q (q (q (w 0x20c464e883313ca 0x1bbc39e86f5192a 0xccc6c481b101e6 0x20f43828e3901c2) (w 0x27941e6413b8d3a 0x325441e87051c72 0x20c41998d890362 0x118a15ec69d1066)) (q (w 0x2cc415e8239094e 0x32543d5813b0a0a 0x2f4c00380e10362 0x279405189990f0a) (w 0x20f43828e391066 0x1a741998d891062 0xb8c53b413b8312 0x1bec3b28257150e))) (q (q (w 0xd4c07983b3078a 0x362409d822d1402 0x6241998e39193a 0x1e143ad87050146) (w 0x38434e883d1062 0x20fc1c240a3800e 0x23e209dc90f10f6 0x4ee09d8b450fd2)) (q (w 0x15942b881ad0866 0x38414a876b0fce 0xe5c1c7829104aa 0x9c00f80210ebe) (w 0x1e8c23180170006 0xcc4070876d0ec6 0x344441e87390eb6 0x279428385090992)))) (q (q (q (w 0x266435d869d1066 0x5763a5815c8313 0x28c5e980070311 0x6b6649891c8313) (w 0x28c48481b1930a 0x8e40c48d408473 0x8e60c087188313 0xc14180818518cd)) (q (w 0x9a4148829504b2 0x1bf4013801f0042 0x1fbc2ca81e70472 0x1d9c2598e130ea6) (w 0x2a3a010c4c90eda 0x384010859314d2 0x20ec05180070aca 0x327441e87390eb6))) (q (q (w 0x2f4c68881891062 0x20cc4f285070a12 0x414440218d3a 0x23e46a388fa830b) (w 0xcfc50e890e8513 0x248a14ac67b0512 0x4ec14a890d067e 0x9c00f829104aa)) (q (w 0x165411c86fd002e 0x12cc70987ef01c2 0x61401085650ece 0x142468885070992) (w 0x327441d883313ca 0x1d6c41889990312 0x2f4c051869d107a 0x2a3a00bc00701c2))))) (q (q (q (q (w 0x5c2c980a51396 0x159426481850042 0x327428385091a22 0x20cc41889e51332) (w 0x2f4c00380e10d3a 0x30b200bc1890146 0x11f46fe40218aca 0x31443f18b990a42)) (q (w 0x1d2c3d780f10202 0x4ee3b687671c26 0x38470c856d035a 0x1d6c2c985530aca) (w 0x20f401088311332 0x6262b28a690d3a 0x4cc14ac13d0ff5 0xcfc5b58ab116fa))) (q (q (w 0x223c4bc89230d2a 0x63215ec623121a 0x30b42ba858318f2 0x614668418d8c46) (w 0x1e92162c5910b26 0xb1e2c88593004a 0xb866498a0b1231 0xaf2180c4eb0cb9)) (q (w 0x63422c80e705c2 0x39c15e81890a0a 0x62634e883313ca 0xaf601280e10f49) (w 0x10ac66682250fc5 0xab464e897301a2 0xab64cc80e701c2 0x3142170caeb1121)))) (q (q (q (w 0x1c0c4430381e2 0x5e00b80a317a6 0x62643d8a711169 0x2b24290825d1b81) (w 0x8428343058b26 0x8634e883313ca 0x8e6162833b0471 0xd464bd834d12e5)) (q (w 0x95412d825d060a 0x266441e87851592 0x14242648d111062 0x1a7441989e50a0e) (w 0xc05f847e871f 0x384c3b382390f5e 0x14841c78c5b030a 0x266441e875b0b26))) (q (q (w 0x1594688883b1062 0x279428385090992 0x299a001c69d1066 0x25c205fca6b0caa) (w 0x1b6c36b82d9199e 0x171211cc6910d62 0x7e411c438f8bf6 0x25ca1cbc4e309ce)) (q (w 0x290c1cb8ae31092 0x2fc49743b39062 0x188c34889cf1386 0x9c00f8290817f) (w 0x8200fcb7f0dfa 0x13242b28d110766 0x20cc4f285070a12 0x32bc07080030d3a)))))) (q (q (q (q (q (w 0x38428385650006 0xe34e883313ca 0x86482834d120d 0x289a148c0251ba1) (w 0xa4428285650606 0x96c12e802106a2 0xff4564891f04aa 0x279441e878501c2)) (q (w 0x20c44cc85211066 0x28f459d40218d3a 0x11021a8c8770607 0xece3118217161e) (w 0x27b41b182d518fd 0x188c3488e2f07be 0x2664290835108f2 0x164c010869d1062))) (q (q (w 0xf1622c800301ce 0xf364448d2b1261 0x4ec4e7856d0e91 0xf341e285050aca) (w 0x1d6c070802106a2 0x39c41989e5107a 0x26642c885930006 0x25fa010c69d1062)) (q (w 0x2b2412a825d069a 0x11e422c8e00878b 0x1a7441889990a42 0x30dc1d943cd92f2) (w 0xf34282813b0ada 0x223c4bc83c5126e 0x16440108985121a 0x1d6c3c280e10b26)))) (q (q (q (w 0x266441989e5107a 0xc073869d1062 0x4ee0208c5c8043 0x4ec29043c584b6) (w 0x4ee3a286f304b6 0x11fa1e6c0a30319 0x7c3d0843384ba 0x118c3a687a3078a)) (q (w 0x12c625484b11c12 0x12c2267c3e913a9 0x20f43ad878501c2 0x9434e883313ca) (w 0x19ac62286e68ae3 0x9740fc85dd0c86 0x1c2b88d708b4b 0x14822b8c0a317a6))) (q (q (w 0x1ecc0028b7f0866 0x16543f787f10276 0x2f4c00380e10ae2 0x20f43ad87850146) (w 0x9434e88311332 0x208426788b88867 0x15d4008800d0026 0xe5c0fc86230b06)) (q (w 0x10cc26f84e309ce 0xc34e88311486 0x2f4c05180170042 0x22721cbc3cd000e) (w 0xddc1bc866b07f6 0x1fc43e1823904ba 0x20f43c284e30b2a 0x159434e88311486))))) (q (q (q (q (w 0x279428285210aa6 0x20c44cc80211066 0x28c00b83970d3a 0x8e61e6800717a6) (w 0x16521cbc2550699 0x4ec3f783cd8962 0x20f43ad87850867 0x20c44cc883313ca)) (q (w 0xe5c5bf44cf8d3a 0x1a7441e8785099e 0x12c4559439792f2 0x25fc12e847d16fe) (w 0x20f43ad8785072e 0x148434e883313ca 0x1a74418899901c2 0xc01282390042))) (q (q (w 0x1c5e980a3002e 0x1a7441889990d76 0x159463e439797a6 0x8e444783970a0a) (w 0x8434e883313ca 0x1c5e980a3002e 0x221c695892e8473 0x26640708432872f)) (q (w 0x10cc6d8891e8867 0x206c47d4433804a 0x133c60d8396899f 0x39c52184330b4a) (w 0x22c45f288fa872f 0x24cc6958d7c8867 0x10cc05f85750b06 0xe5c26f84e30b4a)))) (q (q (q (w 0xe3a1cbc0e71486 0x188c4c9438f8b56 0xade31182b68867 0x29fa26fc6230ef9) (w 0x188c53c45718c46 0x17363118aaa8b4b 0xf422efc6231551 0x188c54d43d18c46)) (q (w 0x1b1e31189d48c63 0x28aa367c62315b5 0x188c0ab47138c46 0x1cf63118b9482af) (w 0x2d923a0c62314d5 0x188c5c247498c46 0x1d7e3118a248e9b 0x322e7c6230b9d))) (q (q (w 0x188c3dd400d8c46 0x4631180108ed3 0x3242009c6230025 0x188c642476b8c46) (w 0x1df631188ca8edb 0x4923d0c62318fd 0x188c58741258c46 0x1ede31188d68f57)) (q (w 0x31ca3ddc62319bd 0x188c1ad47c38c46 0x189e311862686b7 0x2e723e4c62319a5) (w 0x188c54647cb8c46 0x206e3118c7a8fcf 0x345244ec6231541 0x188c0fd48cb8c46))))))) (q (q (q (q (q (q (w 0x232631188c883f7 0x27e246bc6231b09 0x188c54449718c46 0x272e3118b1c9327) (w 0x2f6a4eac6231b35 0xaec60846238c46 0xce43a38c27060e 0x36243f183c51bfa)) (q (w 0x1e1409d87af0522 0x20c44cc883d0eb6 0x15941c943c5804a 0x1e141cb86b10a0a) (w 0x20cc4f2883d0eb6 0x8e4010869d1062 0x28c35e80170006 0xe4e141817f17a6))) (q (q (w 0xe521cbc3391051 0x311c41443958672 0x19ac17583728e8f 0x9740fc85dd0c8a) (w 0x2dfc635810685d7 0x27e660d897a86e7 0x95c0688747123d 0x1e44012801f0dfa)) (q (w 0x87c0ae8828803f 0x9423187a30f52 0x5764cc87e3000a 0x57430f85570579) (w 0x28c5e9817f0d76 0x266441e875b0506 0x20a20aec69d1062 0x118c06887a3043e)))) (q (q (q (w 0x2f4c15e85571632 0xa0c00b817f01c2 0x1a74418883313ca 0x24720aec15d004a) (w 0x57210fc909055a 0x87c4cc8bd30d76 0x20c441e875b004a 0xa0c0bf80a30d3a)) (q (w 0x1f8c5cc8dfe82bb 0x1d143d9834f055b 0x12a42ca87ef0fe2 0x28c5e9815d094e) (w 0x266441e875b0506 0x576012869d1062 0x6a60d281a90391 0x26e41a885df06c5))) (q (q (w 0x41c1da871b05be 0x1d0c3a582bb0e46 0x1040228c5d0526 0x1f8c112852108f2) (w 0x21e215dc0e7000a 0x20a43538b111c02 0x1ebc71582211372 0xa4423f80f101a2)) (q (w 0x132c15d852108f2 0x87c0ae8593058e 0x38422c8503004a 0x20f43ad801717a6) (w 0x20c44cc88331342 0xa0c0bf80a30d3a 0x1c7c35d876282bb 0x4083821f0523))))) (q (q (q (q (w 0x87e4cc80e1000a 0xaee29084e315c5 0x15c215ec99901c2 0x247446186950272) (w 0xaf4444890912e6 0x343441f42bd81ce 0x21ec44d833f0f5a 0x370429042c7921e)) (q (w 0x164c0708d5f1332 0x154c2b5821f057a 0x27940ae85050ade 0x20f441988310eb6) (w 0x5fc05180170d3a 0x14820aec28317a6 0x28c5e981850962 0x1e14141817f01c2))) (q (q (w 0x20cc4f2883d0eb6 0x61634e88311332 0xa0c0bf80e10d5a 0x26645e980f10d76) (w 0x940ae869d1062 0xe3431786d0843f 0x1e4440b8405054a 0x155c414821d0336)) (q (w 0x2dfc48f825715c6 0x138c0c28b9101a2 0x28c5e9821f0a42 0x1e14141817f01c2) (w 0x266441989a1107a 0x140c0ae869d1062 0xea41d94185804a 0x222448489310da2)))) (q (q (q (w 0x5fc0c286190c3e 0x268407382830146 0x616281869d1066 0x1b9c2208655130d) (w 0x231c4df819b882e 0x876486893712fe 0xe4c14180a3030a 0x1ecc156801e830b)) (q (w 0x1fc43fa87450442 0x944cc85950fde 0xa9609887fa843f 0x61425384a9043d) (w 0x5fc07080a317a6 0x1d6c3c288310506 0x6160ae869d107a 0xecc22282f30bbd))) (q (q (w 0xf74220421f842e 0xcc434a8a74855b 0x242464e89730da2 0x268441886190c3e) (w 0x88441442bd9066 0x34423f87af174e 0x1e1407083c5000a 0x8415e8593107a)) (q (w 0x1484073850317a6 0x1a744188999030a 0xa0c0bf80a302ba 0x2b8c2b5821c830b) (w 0x2f4c0bf855301c2 0x14141c982830146 0x1a7441989e5030a 0x20c44cc8bd30d76)))))) (q (q (q (q (q (w 0x1aac1cb421d8d3a 0xdcc12d8dc08443 0x15bc2b58e1b0e42 0x8742c980210a42) (w 0x1e140bf80e10146 0x20c44cc883d0eb6 0x27940c285050aa6 0x2f4c0ae869d1066)) (q (w 0x265c454415d8506 0x87619886950ade 0x32744b989851262 0x14140ae88891212) (w 0x20cc41889e5030a 0xa0c051817f0d3a 0xb1c496415d8726 0x6260c4890e830b))) (q (q (w 0x21c2163cc2510f1 0xe0a1a7c217040e 0x1a546c78ae9107e 0x243c43d892d067e) (w 0x104459e8dcc86e7 0x85c59d4397867e 0xdcc1e2c2c70767 0xa0c0bf80a306a2)) (q (w 0xdce0d180e70726 0x1b9a231c3dd1831 0x85c10fc7ab043e 0x21e4231886e894f) (w 0x38ac0c28695094e 0x111433d8ade830b 0x28f420884639622 0x61443b88f911f6)))) (q (q (q (w 0xa0c051817f06e6 0x6160ae85d101ce 0x7e60fc84e705d5 0x1fbc0fc84e30799) (w 0x14145e9813b103a 0x1d6c6358b910ade 0xa0c051817f01c2 0x20c44cc8a430e12)) (q (w 0x1e140ae825d16fe 0x20cc4f28185107a 0x19c05e413b8d3a 0x131c26681c5038e) (w 0x2f4c16283790a42 0x31ac5c887170e72 0x28c0bf80e10eb6 0x20c44cc87090506))) (q (q (w 0x20f43c2825d16fe 0x15bc282813b0d3a 0x2dfc3848c6b1722 0x384051818504ba) (w 0x1e140ae828302fe 0x20cc4f2883d0eb6 0x19e34e88311332 0x25cc498821d0579)) (q (w 0x19c4448909193a 0x28c0bf869d1062 0x5f2033c0e70506 0x1d0c62e805b0a9a) (w 0x2dfc63587090dde 0x20c43c2875b1332 0x26fc12e869d107a 0x19c00b888f0042))))) (q (q (q (q (w 0x28c5e980e702ba 0xe4c141817f01c2 0x279457a830c8043 0x24dc010869d1066) (w 0xa0c0bf887b0726 0x4ee10b835a80cf 0x3484437415d80ce 0x19c141817f02ba)) (q (w 0x2794283856515ea 0x19e010869d1066 0x21da0aec00d104d 0x141c2b2806717fa) (w 0x28c34e883313ca 0x19e010828302fe 0x5a0c2cc370881 0x28c5e980670006))) (q (q (w 0xe010828302fe 0x5e44c8a711121 0xa0c11c86eb0005 0xb8c6fe40038006) (w 0x28412f81a90a42 0x2b8c50487b10dea 0xf144dc40218f7a 0x1bd412f852108f2)) (q (w 0x266446980e10f7a 0xd4422c88311486 0x1a7441989e50a0a 0xa0c0bf80a30006) (w 0x16441e2818880cf 0xd4408080f100ce 0xa0c0bf80a317a6 0x1a7441889990d76)))) (q (q (q (w 0x375c1e5406797a6 0xcd41e283508143 0xa0c051817f00ce 0x169c1344067906e) (w 0x400d8023045e 0x2ab41b14001820e 0x6a62718dc08313 0xd4419a8d39058d)) (q (w 0x28c03385650ade 0x6e2033c28302fe 0xf741b180311196 0x71e2d7820b022e) (w 0x19c4848bf11261 0x2752033c2830146 0x1d4400041f996de 0x1bac03340018e42))) (q (q (w 0x16c41c686d080cf 0x155c3c8801f080a 0x9746e08c3d0b22 0x145bf891f04ae) (w 0x1e14418817f01c2 0x234c4d0883d0eb6 0x20cc4f285050a0e 0x138c00180671576)) (q (w 0xa4a00fc28317a6 0xce41bc82291c76 0x362412d87e30082 0x7c0838b910e42) (w 0x141c282845f0a42 0xa0c0bf80e10146 0x279441e875b0f0a 0x2aec41889991066))))))))) (q (q (q (q (q (q (q (q (w 0x2b8a00fc00300ce 0x6a210eca090802 0x145bf852104ba 0x20f43c2817f01c2) (w 0x20c44cc883311a6 0x154c00180671576 0x221a0d4c28317a6 0xb8211cc8710d8e)) (q (w 0xd3c2cf42699792 0x1bd470d8593066a 0x1d6c5e980e10fc6 0x2aec4188999107a) (w 0x6a4141817f0aca 0xaf6001845f003e 0x30541a882690669 0x95c0fb80bd060e))) (q (q (w 0x23c27084e90b26 0x1c4439f8e1b0ec2 0x1d6c5e980e10dea 0x20cc469883d0e2e) (w 0x5fc05185af0aca 0x117c00f81a90506 0xaf42d982210452 0x19c0018abb1062)) (q (w 0x8742018ae2817b 0x96c290837909c6 0x38415e8229017a 0x234c41e878502fe) (w 0x2aec41889991066 0x7c2a9800300ce 0x2ce205ec28317a6 0x20cc05e801f1006)))) (q (q (q (w 0x41a0fbc0031576 0x14240fb80230522 0x7c2a981a9017a 0x5fc07080a317a6) (w 0x20cc46989e50506 0xc55d88311332 0x1d8412b8a98803f 0x18b411080239c5a)) (q (w 0x20f43ad88310b62 0x2f607086f51576 0x2aec41e875b0045 0x1b42011c0e10dea) (w 0x16ec01186670792 0x1d6c3f180bd076a 0x20cc4d08803107a 0x8e55d88311332))) (q (q (w 0xd4205ecb59125d 0x155c36883a906c6 0x89407380a30f7a 0x2f4c46989a10b6e) (w 0x40401180e10dea 0x27942828af501e2 0x7c2b78abb1066 0x19c001828302fe)) (q (w 0x20c44cc8bd30d76 0x1e3a083c0031576 0xa4c61380210b22 0x19a427180410da2) (w 0x362412d852106f2 0x16cc2db8221020e 0x3c408080230452 0x7c2b78af50a0a))))) (q (q (q (q (w 0xa0c0bf80e117a6 0x20f439d875b0f0a 0x20cc46989a113ca 0x2aec4188a431332) (w 0x37d200fc00300ce 0x15bc57a86d101ce 0x307c11281c71152 0x187c44489091262)) (q (w 0x28c0bf801f0c32 0x268440189e50506 0x1bac0018abb1066 0x77c61c8288803f) (w 0x141c07380f11472 0x28c34e883313ca 0x8e00f828302fe 0x2a3c0528c391289))) (q (q (w 0x248c46a897e80cf 0x2432083cc391866 0x41e08381a98512 0x23ec49b8d63121d) (w 0x1f8c12f8225020e 0x164c2c887bd0dea 0x116c01180e100ce 0x5fc0518bd308be)) (q (w 0x1d6c00f80030506 0x20c45218999107a 0x20cc4f2850701ce 0x20cc4f285050d3a) (w 0x133c48640238d3a 0x2ad41a7818500cf 0xfd42718dc10b22 0x247c078852104ba)))) (q (q (q (w 0x16070800516fe 0x9741ca85a906f1 0x41e52185a7119e 0x1da4463819b12fd) (w 0x22d2033c067069e 0x41c033887b15d6 0x1e1441885af0506 0x1ef2033cabb107a)) (q (w 0x1e3403385930b22 0x19a083c45b01c2 0x87438e85910f16 0x8a42718dfd05c6) (w 0x97c290833906f2 0x1bd46c4825b0fc6 0x290c3ad81070f62 0x116c070845f000a))) (q (q (w 0x20cc4f285070a0a 0x20f43c288311332 0x7c01180031576 0xa0c0bf8bd30146) (w 0x1fec2a68cca800b 0x2fdc615813d0266 0x8e44587e9042e 0x24dc487874d1125)) (q (w 0x142b281a90046 0x28c00185af003e 0x222a011c28302fe 0x142b2817f1a72) (w 0x19e14180a3003e 0x97c62f822f05c9 0x5fc07085a7190e 0x279441e87850506)))))) (q (q (q (q (q (w 0x20c452188331006 0x24da083c0031576 0x28c03388fb017e 0x8c0838565003e) (w 0xa0c5e980050aa6 0x83459a87fa800b 0x153400088ad019e 0x11e44d84001911e)) (q (w 0x1bf412f897f0a42 0x12cc66d800101e2 0x164419f854d0f7a 0x223c54789230b26) (w 0x3840518bd3121a 0x20f43ad801f02fe 0x20c452189991006 0x117c22c850701ce))) (q (q (w 0x20cc4f2850508b6 0x600182830d3a 0x8e00680130ffd 0x19e2a68a4b1165) (w 0x2fe19f874d06cd 0x19e348875d00ce 0x3c437a825f1839 0x141c4188a431c4a)) (q (w 0x116c2c987bd08be 0x1a7441989e50a0a 0x3845e985910006 0x2272067c28302fe) (w 0x33c19f81859562 0x20cc4f2850701ce 0x5fc03386910d3a 0x20cc4f2850701ce)))) (q (q (q (w 0x19e00082830d3a 0x10d41de83ad0041 0x216c44b830b01e2 0x16840f08215041a) (w 0x16442a68bd107ea 0x19c43b80a50b26 0x5fc07080a30002 0x1d6c3cf801f17a6)) (q (w 0x290c4cc883d0e76 0x116c22f85071062 0x1a7441989e50a0a 0x60018283000a) (w 0x1ac44e98a3b0dc9 0x21dc44788790043 0x2962a6859880cf 0x241a067c56d15c5))) (q (q (w 0x294033419b8c8e 0x159400f817f0146 0x2b22000c2830002 0x41c5718dc104b6) (w 0x20f43c2817f01c2 0x2794282845b0002 0xc002869d1066 0x6a61418bd309c6)) (q (w 0x231a0e3c0130ff5 0x2f4c0d485911496 0xa0c0bf888f0a9a 0x20c44cc8521003e) (w 0xabc3f841df8d3a 0xdd42ca83fb07ee 0x317c114866b124e 0x5fc0708e130b82))))) (q (q (q (q (w 0x20f43c2801f0006 0x1a74419880313ca 0x2f4c2a98001000a 0x164c63e41f78506) (w 0x19ac11786f4843b 0x2b24493891f04b6 0x15b463e87bd07fa 0x15942a9821d03ee)) (q (w 0x3845e9888f03be 0x1e1400f800302fe 0x1a744198803107a 0x77e0008283000a) (w 0x40838c1b110d 0x876141817f03be 0x1d0415b8c0506c5 0x21c45e88423083a))) (q (q (w 0x21dc348821d0b22 0x77c5e980a302fe 0x20cc4f2850701ce 0x299a10ec2830d3a) (w 0x44410422f8ca6 0x306c134c00d0026 0xde2144c5750b06 0x97432182919bda)) (q (w 0x206215ec8cf055f 0x20f43c282bd15d6 0x77c00088311486 0x87634e821d0006) (w 0x8742c881a90a41 0x1a74418899917a6 0x96c2b683048353 0x3842c98ac903ee)))) (q (q (q (w 0x266441e878502fe 0x4002869d1062 0xa0c5e981a90aa6 0x876211874883ef) (w 0xb1e4e982c597a2 0x2ec2171c87710e2 0x1a444e183d71aa2 0x7dc171836f084e)) (q (w 0x40ef81a90aca 0xa0c0bf80a3000a 0x1460d8906800b 0x77c0d48553020e) (w 0x41418bd30146 0x27e446781ac8003 0xc34e88311486 0xa0c05189090c36))) (q (q (w 0x600f8001130a 0xe000800710e9 0x3b422d8e070965 0x2f0c28385051806) (w 0x246c612892e800b 0x2cf42ef8440800f 0x21e41a78417067e 0xab200fc87b10e2)) (q (w 0x3182051c1fd082e 0x10841c0410797c2 0x116c15d417f867e 0x279414689990a0a) (w 0x6a634e88331062 0x10ac3a982a904c9 0x104c2ed847d0df6 0x37a421541ad8b4e))))))) (q (q (q (q (q (q (w 0x6b432282a905d2 0x141c0688e07104a 0x27943df8a431786 0x169c00088331062) (w 0xd2c34e88311332 0x243c56e817e81a3 0x3440038107116a 0x6a425684af0aae)) (q (w 0x25c200fc01f0002 0x105c2228441079e 0x21ec438834f01a3 0x231c05188ac820f) (w 0x1d941b88b428147 0x284368862d0ef6 0x1bbc37d83390f0e 0x2642d3847d0f7e))) (q (q (w 0x2864d0880306de 0xde40f083f514b1 0x37446f7804502ce 0x2641a580a30142) (w 0x20f4396878506de 0x26642908bc31486 0x141c07680f91062 0x28e34e883313ca)) (q (w 0x7f425f8bf91265 0x28c45a889b0c2a 0x279428380f90b5e 0x15442ab869d1066) (w 0x148422d84e315c6 0x20c44f289990a0a 0x264083869d1066 0x7e001801f06de)))) (q (q (q (w 0x8ec1ed866f1095 0x28e19f889d1622 0x404078847d0de9 0x266428387bd0a42) (w 0x20cc41889e511a6 0x34e0c080d2820f 0x41e07081070d39 0x21bc0838d9d110d)) (q (w 0x223c194835b0426 0x1902083c87b0006 0x199424f8a5709aa 0x27fa0bfc3290c2a) (w 0x5fa0d4c3dd0426 0x16c4cc852108f2 0x78c2838ac30f9a 0x16bc0d48d7701f2))) (q (q (w 0x11720bfc003020e 0x20c44f28999000a 0x163ec869d1066 0x62607380f90311) (w 0x198c14d86431649 0x1f3452185a70c2a 0x180c63841ad8a0e 0x6b4003827303bf)) (q (w 0x1f344cc852108f2 0x8ec18f81890a0e 0x243c19f889d0562 0xc083800502fe) (w 0x1e00f85910b26 0x2c4422286b912e1 0x22c200fc879069e 0x3fc083caa303f6))))) (q (q (q (q (w 0xc5f0801f106e 0x19342bb8d7c803f 0x21bc0bfc59f17f2 0x1b9c41989e5172e) (w 0x21dc1a784170d3a 0x66a0c4c88f10e2 0x105c2ab86e70142 0x138c48688b115c6)) (q (w 0x3fc07c80ed08b6 0x2f0c28385050a42 0x1e144f289991486 0x1a7441e88331062) (w 0x7c1b780990312 0x3fc41b401f800e 0x2e5a050c8fb10f6 0x2ddc437880d13ca))) (q (q (w 0x25c444382551396 0x190c5fd8b4516de 0x2c44373867b0d72 0x141a0c4c8790822) (w 0x20cc4f288d31972 0x624199869d1b12 0xc070888f10ee 0xc3c1e841898142)) (q (w 0x66e20884450882 0x2a8c47c81ad8426 0x1441b81f781fe 0x7c2c985910312) (w 0x1e00180070142 0x7e0ad834f06b5 0x1a0c4c0e7106d 0x7ec44a401f803e)))) (q (q (q (w 0x99645788e10206 0x2982146c3331b11 0x994073815b069e 0x20dc003801f0002) (w 0x453088e4803f 0x20dc45a80e70402 0x325200fc007003e 0x27945704265851a)) (q (w 0x1a7410b8833043e 0x111c1ed84328553 0x10cc22042ad888a 0xab4187831b0bbe) (w 0x238a171c217055b 0x225464a88c9051a 0x234c2838b970966 0x238434e883313ca))) (q (q (w 0x56c070800111ee 0x20dc0738a6085cb 0x164415482e5042e 0x7e003801f0b26) (w 0xb9604186150949 0x1414174c54d08b2 0x20c5a98aee85d7 0xc1e4cc83058a9a)) (q (w 0x2394175830d8f9a 0x88c2cc42eb8002 0xbaa1a7c615094a 0x2242003c007003e) (w 0x1e8200fc213040e 0x2214175cd5307b6 0x3e417588a486a3 0xc07381a906a2)))))) (q (q (q (q (q (w 0x193c5af42eb800e 0xbae175883686a3 0x197c1b8c6370865 0x5fc194860b0dce) (w 0x21dc081886f0426 0x1c1758003110a 0x4c008815c82ff 0x2fe42bb885702bb)) (q (w 0x84c194860b0b3e 0x5fc55180ff120a 0x20dc1758003000e 0x22541058b3a82ff) (w 0x141c15488e10206 0x434e883313ca 0x1bc14042a982fe 0xbae151829b175e))) (q (q (w 0x182c219823f0c6e 0x10542088329120a 0x18dc30582ea86e7 0xf4421988a5047e) (w 0x40c20a84110652 0x85c223844506e6 0x5fc154813b0652 0x8fc6ae413b800e)) (q (w 0x4ec41b417f8c16 0xdac1d486d08277 0x172433f8629174e 0x1a54121860b0b96) (w 0x27944d0850508b2 0x1a7441e88330f0a 0x24dc0738d2f121e 0x24b4050800111ca)))) (q (q (q (w 0x1e41b80070276 0x2394154c3071061 0x1e09d80070002 0xda42e6867b1a79) (w 0x90c34a8d53128e 0xbae51d8ba28277 0x1b92003c0070d39 0xadc54e81bb0732)) (q (w 0xa7c151826d063e 0x4ec08d87f900de 0x4ee30588cd0486 0x1ac45888e2503ed) (w 0xdb408341f781f2 0x41e07c80e7003e 0x2a8a002c5910009 0x164c00243078cda))) (q (q (w 0x1af444581f7020e 0x40c49240058006 0x1c41b800501fe 0x2494081888a800b) (w 0x354c15341078d7a 0x41c07c830707be 0x1c41b86bd01ce 0x2842002c0050006)) (q (w 0x1fb2083c3df0c4e 0x11120fbc00d0026 0xf8c1e9843312e2 0x12153c21713fe) (w 0x101c4b840058766 0x2f121b6c4470882 0xdb41e9873d12e2 0xe4e11d889c86e7))))) (q (q (q (q (w 0x293c44d80f9106d 0x14358887b0142 0x32f43a440a1800e 0xeb62118d32872b) (w 0x2fa1dac5a70b75 0xd045d840bf8d22 0xf1411d82c4878b 0x2fc348836706c6)) (q (w 0x1d040ac8bb0858b 0x239405f82c507ae 0x2c5205fc0e70002 0x23ec081889b037e) (w 0x1c0508837017e 0x3fc43c4005800a 0x3682050c8f9000f 0xd141d383810396))) (q (q (w 0x22c205fc993056e 0x1bf20dfc87101fe 0x8ec52a41cb9bde 0x31b21e4c615113a) (w 0x14821e5c0ed0396 0xff4564891f1be2 0x71a1e6cae30966 0x127a0e3c00d0022)) (q (w 0x1bfc30a87fb00fa 0x268c05881d703aa 0x71c32684ef0dce 0x164446381fd17f2) (w 0x11e427183cd0aa2 0x223c07c8521115a 0xe5446340b181ce 0x172c02d867718da)))) (q (q (q (w 0x1a54305817f089e 0x116c23c89790486 0xc1444780b10a42 0x141c2828459004a) (w 0x1e1439689e51332 0x1a7441e88331062 0x437588f71246 0x99a058c099000a)) (q (w 0x87437341d58bae 0x3fc6f141d78c9a 0x279428386eb121a 0x14058869d1066) (w 0x2b8c1e584b28163 0xf2e3758004872b 0x9ac3fd85cd131d 0x27841c081490286))) (q (q (w 0xe521e7c33f0842 0xf3c46385930b22 0x2f0c07c845b115a 0x27944cc85070a0a) (w 0x20f441988310e5a 0x447b80050d3a 0x10ae05883cb12a6 0xec1b182d71139)) (q (w 0x5e409987fb0482 0x20c2a6833f19b6 0x11642a68083069e 0x2b5a01dc00111ee) (w 0xc34282444f8a9a 0x16bc215888f0076 0x2c41e5800111ee 0x25e40c48d2e8077)))))))) (q (q (q (q (q (w 0xf2c47b80b10076 0x2e1c456403b8002 0x39c07f8103111e 0x243441989e50a0e) (w 0xf2c47b803b0d3a 0x104c11c403b8002 0x2c627184e70b26 0xf342c8876b10e1)) (q (w 0x9422d83e90162 0x266452185070a0a 0x20cc418878513ca 0x1443c869d107a) (w 0x1b92058c0990076 0x37440228189959a 0xc360fa88528473 0x127c02d808102ce))) (q (q (w 0x148423c8a4f0c2a 0x20f439680030d62 0x141c07c88311332 0x20cc4f2850508b2) (w 0x2cfc52743cb8d3a 0xf2c058442b87d6 0x1722058c03b000a 0x11641e5c60b0c66)) (q (w 0x1a7441989e50a0a 0xc01d88850486 0x381c11c445d8162 0xec4218a268473) (w 0x141422c850701f2 0x117434e883313ca 0x39c0c240b18162 0x1a7441989e50a0e)))) (q (q (q (w 0xec64980b0830b 0x164c2c883cc8163 0x266457588af08bb 0x1a7441e88310f0a) (w 0x384002800111c6 0xb92253c0b102b6 0xba425342e58a9a 0x2c6058845b08be)) (q (w 0xd3a253c5a70b79 0x60437a434f8a9a 0x12be2ac87bd15c6 0xf12058c0b114f9) (w 0x354c1b4874102b2 0xa7a0acc2430d22 0x108c69a44b184da 0x133650588ee898f))) (q (q (w 0x1334348815912e9 0x141c28280e708b2 0x2c434e883313ca 0xec00284270002) (w 0xcfc34881848163 0x21da058c03b0162 0x566551886f0206 0x116c22e8e0f037d)) (q (w 0x6160ac8587004a 0x6fe48280ff1109 0x1e1404c81851092 0x14144188999107a) (w 0x141c0ac85870142 0x2c434e883313ca 0x2262050c03b000a 0x141c47c810315fa))))) (q (q (w 0x2c434e883313ca 0xea0c2c03b0142 0x22c2266c0a115fa 0x153422d845d1496) (w 0x249c17044cf920a 0x133426783330206 0x266441e87850132 0x141c28280251062)) (w 0x2c434e883313ca 0x160c280a1000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544992735355641897),(1,6198790622437203173461),(2,4624840036380797956592789757812821),(3,6715299436706505596949),(5,37887460549781589250162963966414004372),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,6678424000340991131676),(15,106113676853276),(16,139102986363061),(17,8043708269823003770934),(20,61661710828967140980301966),(24,125355601207437),(29,623958353717053171302341992533),(30,93091900287288364071419924),(44,7932847631706153353351),(51,8117252007748908253208),(58,7969808679346279424133),(75,923324245609709713),(76,1491011),(81,106115154485417),(82,1802393),(86,93091014645392451370721300),(87,307041168638452088749129302044),(88,448170868138529172266666352725),(89,113260906021007),(92,990897479460094016),(94,137451839209536),(95,41542715774407843679973139260615434392),(98,7563885732482690171016),(103,2150170654705387390012889210535965),(104,869294245227528351),(105,15975105564858216775699),(107,14496817297),(112,548888),(113,267426484283635801780595769380),(119,1860015785242763283),(131,139101174407337),(134,125908376821907),(145,8449599696438547423365),(146,959366238379032733),(150,954862087519248519),(151,1044962121640173764),(157,76170776109298042581229632),(165,120411020517511),(170,963870386419859607),(171,106114684649631),(172,810733705034899477),(174,981897982156111924),(186,127008022667411),(191,125907236135081),(194,3691698161394482649632478012809270),(195,8701851945351879022627333664309267),(196,170441079971878),(198,1139509670093553716),(200,3394583732575260581908),(202,118761685926023),(204,70126183859670450447646854),(205,869295344739156125),(212,106115020169373),(214,106115154387101),(216,99514124689462),(219,11363757329598631878676),(221,1031427681311695017),(223,8412526029114077519893),(227,1135026966690889852),(229,123625283020391703119994884),(233,972895730904801415),(234,88859700516782703827542022),(235,13892944031),(238,69519986937905258561773718),(239,127006881947814),(251,8043708269822064246824),(252,1126000524103377068),(253,12953313437),(258,14765252753),(263,7121298999746992775313),(270,12819202207),(271,869294244623491220),(272,1860055372157902903),(273,125359158239381),(279,16980435151),(282,7221260807318735326679160785797124),(283,10773348923201055662084),(284,556758783067641104828322605556841597517828),(293,8707908163811694452869),(296,139102919237789),(303,108203325431501441642864647),(306,1012748896604056054748563283989),(307,10847144907794660253702),(308,1035947774888738918),(322,1098981675319574565),(323,16980418736),(324,139103053660262),(326,1697904891965906951),(328,170440274665510),(330,76169078833186381616939132),(338,76168193389470842753155196),(339,139101174309017),(340,207269284487255),(342,106115020169376),(343,1396176914292858921),(347,12483674284),(349,846783026910706641509265457182),(350,13209264929292151087145),(351,7261835529744121302002566739337252),(353,127008761110697),(354,9334917295791729352852),(355,139102986346655),(356,128452353101016640017170444),(366,72241914774010535626440844),(369,106115020169369),(370,13154721945),(372,11342651461),(373,1499308),(379,1035927428419862556),(384,129757943029959),(385,98966314680372),(386,188027831001175),(387,9334921794986866581525),(390,5756032705080064180249),(400,11363649248705133256724),(410,105557411463192),(414,321047155025504792637797505635759971279747843262455828),(422,15504023718),(423,1026913634041897096),(424,15369371823),(429,12953493664),(433,103366241058964),(438,869298094457823392),(440,130307497402559),(441,1139516820879122592),(445,31435871731111197359398950),(453,7646775461746462017157867916984340),(455,1099008066954502340),(456,15503646879),(457,824258249557876901),(458,255940360163912533167339309239238509322080978399830020),(459,8486371569251938271392),(463,9003042531802678108308),(465,3210116313278843166745),(466,1532059),(470,1433759),(473,1581209),(474,13134568226422474448932),(482,9334917292493194551454),(484,824258249557876872),(485,1139536612960837796),(486,3813849396697916516815288719781256772700266500),(487,76169078959297067660583036),(488,106115557081245),(496,653653801574235836525544808452),(500,16980025517),(505,1135011022027219100),(516,954848893111279751),(521,13208364209916567396422),(524,4464580475935166504980),(533,1139544858291314836),(535,139104932954300),(537,12953575596),(542,869299194304913553),(548,1040432131183288470),(549,56831393532348857358355310152226381844),(551,13288939673),(552,108311694327940),(553,109411205955716),(554,116008275722372),(555,124804368744580),(558,465557787682851136399453551671585873846276),(560,1459212463857246212),(561,69520355926838175222464665),(571,1026937276964839556),(575,1468229558850871302),(577,2040023),(583,14497095837),(585,1035945575865442438),(595,13134550211474074664996),(599,2150170650171398972028632365580292),(600,8560077473055761301639),(601,15053020595190753755202),(603,112709740839044),(604,15503827137),(605,113809252466820),(607,138554036224207),(608,120406322233476),(609,186922681524277),(610,684615316571127832),(611,96218006151318),(616,128452353245149422426816524),(619,887303695062114436),(623,1040435979809554582),(647,990910129817165977),(649,990910679573102740),(652,139102718173332),(654,3468379745758919294996),(664,15369674888),(665,15503401095),(669,16980418748),(671,136903627546777),(673,136905574121687),(676,824256599485046934),(682,567611593208238103180267554874140695871508),(687,118761551298717),(688,16979853469),(689,120960977617050),(709,14429986969),(715,118761551667360),(717,1044962121640239237),(721,118761551569053),(722,139100905914525),(726,15436906723),(740,1062977070777794724),(742,103915996954781),(743,127005875314824),(751,106115557138606),(752,14496768145),(753,2040039),(757,8560329705973257527431),(767,16712106153),(771,15504023750),(779,16711876777),(784,139104127295679),(785,139101174481085),(786,127557845958789),(792,1135037963552194764),(800,1135037413527748780),(822,16980123805),(836,959366238378950809),(847,16712106216),(849,1031424932129906845),(854,30225949706249592599789572),(855,3468379745756368838681),(863,16980025501),(871,106115154485408),(878,139104060407996),(879,11363577188362718978073),(887,1751936540138848260),(888,229254349103124),(889,1769950938648330244),(890,1787965337157812228),(891,129757942751377),(892,2398324456702026702877),(893,1823994134176776196),(894,1842008532686258180),(895,7748447747163028619411),(896,3481897),(897,3514653),(898,3547445),(899,106115489980583),(901,3252489),(902,3350793),(905,105015844151461),(906,3481873),(908,1932071729677631507),(917,3514649),(918,3547417),(919,3219739),(920,3350811),(921,3416349),(922,250091696365714678103039680517),(923,139104663568468),(924,3547421),(925,3547423),(926,139101174472878),(928,139100905971886),(932,11678351519),(934,139100905988277),(940,31433842382079912250122248),(941,3547433),(942,1139494272232570904),(943,100617260728470),(945,14352044320389790793794),(946,1819512527466643500),(947,14499618272979467206722),(948,9335079428127093751968),(949,16980025503),(950,15973490865),(951,125908847075538),(953,2531609),(954,160950945671151468505186172948),(957,6287809451552621436589773842071556),(958,1139548157161939118),(962,3547447),(964,100617462055062),(968,3350847),(969,14429659271),(975,3547457),(976,1581228),(978,262473514794756239832709087236),(979,37480390175752494325661700),(986,3318087),(987,16980123829),(988,139103590383803),(989,139104597057726),(990,14610298737421724516418),(991,229256362475570),(992,1837536825943212090),(993,12953534641),(994,3285329),(996,15503728817),(997,139101174423712),(999,18858303558),(1000,12581242475300793319484),(1002,3514709),(1006,16711590057),(1007,106115154387104),(1009,103374078517964623246032903),(1011,106115154313373),(1012,8117436687227991064630),(1017,1026900988382969956),(1019,954843394345042004),(1020,864771401797632064),(1021,1134987379439861884),(1022,963850593599782998),(1023,819735405523927094),(1025,3416421),(1026,3481957),(1027,139102651064516),(1029,2941225),(1031,3481959),(1032,1031443076219551892),(1034,626473226745202337637497864212),(1037,981902929958592644),(1039,16980582569),(1040,1035908187637710950),(1041,684627416702812184),(1043,810728206269186100),(1044,227057339220018),(1045,657604719426961424),(1046,881506399244266231986032812052),(1047,15369183365),(1050,3449209),(1051,544992735691186196),(1052,24093073512),(1055,7084373967159050666048),(1056,1130509071734243476),(1058,126034354072493372836585513),(1059,3121473),(1060,16980418780),(1061,1098981675453816996),(1062,1134992872366907445),(1067,15570952368),(1072,125908578640008),(1081,8117436686676624883865),(1086,544994935452770340),(1087,1117012568181407864),(1102,12282380460),(1103,15385071003414905503780),(1115,2072825),(1116,711649014467035166),(1125,7121289988698373578900),(1126,1031423831812808851),(1127,13208364209366676987945),(1128,1044961022127964293),(1129,1878069770868924493),(1131,9335178535359059845294),(1132,1035953266741813289),(1133,1116968032187777040),(1134,9150242661430939549736),(1135,9334921796642577686697),(1140,107598235332395619655786537),(1151,887309742174822532),(1160,187468410421256),(1161,9150409303414520447096),(1167,170428463505427),(1171,1396151622304153631),(1177,981897982156210240),(1181,8560329705973257527465),(1183,188570405363762),(1185,76473007690308537493561500),(1186,1139516263136411678),(1187,76170776109298042581254292),(1189,9335097462319832539309),(1190,130857454837965),(1192,1116972980930379896),(1194,9335178535360200933549),(1199,981901280825409620),(1205,981902380337037398),(1208,106115355779241),(1217,7932964725840985636894),(1221,99517413433477),(1222,104465887043734),(1223,846776247090651269),(1224,6383316631413488566420),(1225,855784546058444950),(1226,11363577188362450542617),(1228,3383639),(1229,3383607),(1230,2287643984012358393864),(1231,3136225745947647541273),(1232,3416445),(1233,1949907),(1234,391851652635893780),(1235,423386195876323348),(1236,423386195876323336),(1237,170428463505461),(1238,14765236369),(1239,139104060408021),(1240,127008090144964),(1241,14430101654),(1242,972894631594729605),(1243,11363464594523139842073),(1245,1067469668241670228),(1246,134702322122872),(1248,14563606552),(1249,139104597278908),(1250,990909030104211609),(1251,1116981226327506974),(1252,7969754636151019479173),(1253,106114684666013),(1254,16980238526),(1255,139102986444981),(1256,2072789),(1257,139102986346669),(1258,137454926880940),(1259,16778797215),(1260,2941271),(1261,11474329710398611537961),(1262,16443564239),(1263,100616455315606),(1264,100617260621974),(1265,4464580473187864035348),(1266,3416405),(1267,1040450275608510614),(1268,1950115267191676969),(1269,1098997070630109389),(1270,139104597409980),(1271,169880721203220),(1272,139101979844796),(1273,2040024),(1274,9261116804849248575636),(1275,689132662241525788),(1277,954869236693827668),(1278,990910679573176468),(1280,1387138925356941332),(1282,9297848145814540156980),(1283,139104663273524),(1284,262470492037476332793191841836),(1286,824256599686299783),(1287,1098995419684708499),(1288,106115624304809),(1289,118210855846020),(1290,846776247359185044),(1291,129757942775983),(1292,1139538264442929327),(1293,20737630312),(1294,1139548159443738805),(1295,2039961),(1296,120411020517526),(1297,8560185559446818193543),(1299,1139531664151314460),(1300,382843353869525012),(1302,3416373),(1303,139102717739165),(1304,2793781),(1305,2924885),(1306,31435797993682745161973780),(1307,139102986346653),(1309,12819292332),(1311,963858841211682880),(1312,139102986403949),(1313,3383655),(1314,972895729294295190),(1315,16980312269),(1316,16980287676),(1317,14496817305),(1318,16980476117),(1319,139104999612573),(1320,130857454641349),(1321,1126020867819806867),(1322,1044930232648499336),(1323,8560158544446727987336),(1324,106115624149152),(1325,127558718169257),(1326,139103791587497),(1327,106114214838408),(1328,92919471218836),(1329,1044961022799683748),(1330,9003029041896664555698),(1331,2072814),(1335,1387141674270367780),(1336,100617461948569),(1337,1121496924677243028),(1341,14429659281),(1344,9224471039422762541239),(1345,3514711),(1346,20871569478),(1347,89464348029142593159110694),(1349,9335151503865624019122),(1352,235299649544230),(1353,869299193499615293),(1354,15973810349),(1355,2007278),(1358,16845750444),(1359,391851654179602470),(1361,810733700538114069),(1362,11363464595622852796441),(1363,11363577185613537116185),(1366,7084401004151520624668),(1367,9335151507164830122148),(1368,1098977826827509908),(1369,235235810914898493923309699076),(1371,9335097462319832473764),(1372,125908578640070),(1373,206716307021865),(1374,134706147893431),(1375,187468880224276),(1376,414377897109954580),(1377,3394583733124747919368),(1378,7895855029175781105673),(1379,186930197921877),(1380,1396151622304055327),(1381,16980492478),(1383,170427993727014),(1384,8560320698775009263749),(1385,6494033124652764766350),(1386,779210706197266572),(1387,118760544739481),(1388,9224471039422963835027),(1392,186926976696405),(1393,32040039506528530462162974),(1394,53199193175658590463164552),(1395,972870438983245972),(1396,623995531359238162279860240532),(1397,1302681),(1398,1062977069301235887),(1399,118760544739464),(1400,113260906135695),(1401,6715317451105014849557),(1402,1531292598487195668),(1403,1531292598487195673),(1404,16712106197),(1405,2040037),(1406,16979828889),(1407,15839592679),(1408,120410953269398),(1409,8560081978854747472005),(1410,2040021),(1411,963857191877664901),(1412,127008291619031),(1413,972895730301067411),(1414,9150553435095270719608),(1416,16778797239),(1417,423388948346871828),(1419,465521675725584822268471689356),(1420,462804790350093481308189430282135533568004),(1421,9003038032051945513128),(1423,109413689344135),(1424,614092010897345138692159750264),(1425,249),(1427,995397782700515474),(1428,972869339471618183),(1429,22884835398),(1430,73752444805181622010978437),(1431,972885831676248197),(1433,881489779466072385641662685252),(1437,1310873),(1440,12544925484194460246084),(1442,106115154460838),(1443,13134969046789176180772),(1444,15503909032),(1445,139105000005820),(1446,968361891083763848),(1447,103366241058837),(1448,7969952822025031950489),(1450,972894631259324552),(1451,124807187701924),(1452,2048231),(1453,124806717800596),(1454,968391031027835033),(1455,15973785776),(1456,3166850113202627131669033295454382120826470417),(1457,1040432131183132807),(1459,9224227821401236897926),(1460,9298023808193663434908),(1461,1031423832416747653),(1462,16778125375),(1463,131403921899695),(1464,139100503294127),(1465,100617462079638),(1466,9335183005420965167254),(1468,963870386419851397),(1469,869295345141809302),(1471,170427993604115),(1472,106115154485398),(1473,1071970524056510609),(1475,92919269892244),(1476,959375034069352613),(1477,16711876789),(1478,127008089636999),(1479,453139858071396603970599354503),(1481,1581215),(1483,1531292598487392285),(1485,1071984270167023814),(1487,73752444949314401467441285),(1488,14496825437),(1489,1556652),(1490,2048063),(1492,1121499673590669476),(1493,14429634695),(1494,129757943226544),(1495,129757875667113),(1497,122407650373614628820762655),(1498,959366238378991749),(1499,9002835366219214913669),(1500,959382732328190084),(1501,279256165937225748),(1502,2398346975800010727444),(1503,6752319063033396625460),(1504,1040457420756091049),(1507,1098981675319574661),(1509,130857722962095),(1510,229253879201812),(1512,2072766),(1513,66527433572439),(1514,564567155512712779746717704340),(1515,959372833770864776),(1516,9224218816401206665373),(1518,139100838273117),(1519,8560316189677756973254),(1521,1261054627055607827),(1523,108202698242201285109932073),(1524,4501446939737518915604),(1525,118761685926095),(1526,4464580457792821952520),(1527,8486529194685113376822),(1529,186931808477204),(1530,869298093987987615),(1532,13758627997),(1535,869298093987987519),(1536,9150553421901131186296),(1539,139103590424749),(1540,7084252332579876970517),(1541,16980041887),(1542,14429986973),(1545,14765695136),(1547,3099395315889445421062),(1548,1098981675453816980),(1549,2072807),(1552,1139542110049312935),(1553,106115624247472),(1554,12953510069),(1556,118761685328007),(1558,990890882390327348),(1559,14295498909),(1560,188022595969055),(1562,7969885260331690958997),(1565,106115490046128),(1567,544992731664162836),(1568,544992731664162824),(1569,16980435134),(1572,15571148976),(1573,1892528),(1574,13134568226422474448964),(1575,869295345343234198),(1577,100617462005910),(1578,4464580466589988864008),(1579,104465887043750),(1580,9335043396581295685780),(1583,107606942200102012205047885),(1584,1892542),(1585,134702322122836),(1586,15503999191),(1588,108312969494662),(1591,235847391846420),(1594,120956546957340),(1595,1603340298196131908),(1596,2072783),(1600,1031430430090764457),(1601,31133566412661804285370376),(1604,119996218156275477900427289),(1605,1044962121640239240),(1606,14497095833),(1607,972878135564640391),(1609,16980041909),(1610,15089819494550180372486),(1611,8412679160296561352741),(1612,2941239),(1613,11745460383),(1614,27716837426),(1615,19647073881740212246355976),(1616,69519986937908557700579462),(1617,414377897109987353),(1618,15503704239),(1619,14295769245),(1620,959366236432547868),(1621,40546078726349731936860903593536077972),(1622,1044953874564186245),(1624,170982246203442),(1625,73752444949314404689027219),(1626,16712106200),(1627,118761685704839),(1629,16980287693),(1631,19948751844240868136501252),(1632,196269000269892),(1633,127005875388591),(1634,855784546461147305),(1635,13208724497886757011494),(1636,981886983952621719),(1637,972877036053012613),(1639,139105000005852),(1640,262470492037476332790507159556),(1642,127558718431408),(1643,16711983320),(1644,16711983257),(1645,7969817696441138839687),(1646,972895731106373785),(1648,139102986404013),(1649,131404995559591),(1650,950343643813716100),(1651,118761685434515),(1652,238048428613685),(1653,104466155495590),(1654,972865490711117959),(1655,127558852821190),(1656,124833028351989302738477094),(1657,73752887527039391577047172),(1658,959370086871089300),(1659,9003056068993060610221),(1660,130881457479341632779640870),(1661,8486358058453056209064),(1662,9039940530147129966760),(1663,104465886789671),(1664,9002984002601856114836),(1665,2040052),(1666,12654934865557425012774),(1667,106115624304815),(1668,13909340484717529980966),(1669,27716673606),(1671,1761440),(1672,1531276106215890964),(1673,118761685704851),(1675,3088695),(1676,1387141674270367764),(1677,169876694179860),(1678,13208945174268498165830),(1679,1286297),(1680,14765531293),(1681,9002898420463094104198),(1682,1261037034802487321),(1683,972894631259308180),(1684,139102516682909),(1686,14765531295),(1687,1031424932129874068),(1688,1535760461839351828),(1691,14765260953),(1693,9003002018649833898131),(1695,1802455),(1696,27649843304),(1697,11363649242107862130708),(1698,1802273),(1699,16980123831),(1700,1802453),(1701,1892563),(1702,127558852821199),(1703,70126147096801536703266948),(1706,92919471218838),(1707,66527433515075),(1708,1695934),(1709,1044931881915957381),(1712,8560140525649903517832),(1714,972883632652992660),(1715,11363577191111095369757),(1716,1261054628464951321),(1717,7822122094977765023765),(1718,968366838886088852),(1719,8818588628805050089668),(1720,66527433515078),(1721,626473225859560463716573192213),(1722,604186074354943536044875022504),(1724,106115489988767),(1725,954848886466486293),(1726,981897982155882520),(1727,959366236768223379),(1728,139104194322604),(1729,27716730967),(1731,118210789040281),(1733,423386197889835061),(1734,3468379734761185419284),(1735,1031423832416788613),(1736,6973648475517619568776),(1737,2039989),(1739,864795044384989340),(1740,4464580486930349924377),(1743,8560104494653659848837),(1745,13135149190774271000612),(1746,10330307299411780313096),(1747,792717656788680840),(1748,725130123245985812),(1749,990910679573119109),(1750,139104597156028),(1751,9334917296341552373918),(1753,20871848040),(1754,207264116547604),(1755,544992733207871526),(1756,544992733677674549),(1758,4464575970687882534953),(1759,15503728809),(1760,262474119257666047147430658054),(1761,972865490711109768),(1762,1396172513494884393),(1763,1261024939771830280),(1764,1261054628464893960),(1765,89464348038150891925479432),(1766,8486358058452854882472),(1767,1391641423996231705),(1768,30830486412040401280090116),(1769,9002826357370357186621),(1770,25300754502),(1772,8560104494653659881605),(1773,2150190453584401461496005454520324),(1774,16778715295),(1775,1697913688528707625),(1776,1387199398966370354),(1778,11363649245956354228265),(1779,2150098845719447346883892655210500),(1781,17613609726801645310645872814238875652),(1783,188022326894599),(1785,869295345208918175),(1787,55012618830098828113281158),(1788,1261030437329993735),(1789,995408780232728640),(1795,123625283092460845251313668),(1798,4464580475935032287252),(1799,14765252765),(1801,307041169708493860410606764060),(1802,1567320846287626268),(1803,153940822007828),(1805,119688268305299409180672066),(1808,869295345343062151),(1810,1139510773430009884),(1812,16980418717),(1819,841829452995792693763126640644),(1822,106115489988761)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec2d786bd0319 0x2252050c0050162 0x37820c6c0011c52 0x6345a583cb0752) (w 0x1405083330206 0x1c1401d86b1030a 0x141c2828459107a 0x1634e883313ca)) (q (w 0x28651d85a519c1 0x279428381590b0e 0x2f4420f869d1066 0x63630a8664830b) (w 0x28ec170c63b063e 0x22521e5c00111c2 0x2cec081820d060a 0x20c44f289990a0e))) (q (q (w 0x2f441e5869d1066 0x2c400281850002 0xf3c45640058076 0x138c6b8403b918e) (w 0x2642a980b195c6 0xe520c2c0050ad6 0x20c407e872d1332 0x154c34e8419107a)) (q (w 0xc162c98099000a 0x21e418281a9121d 0x3f40e543958006 0x72e0b1816717c6) (w 0x3f419ec33d0895 0x247c1bc80450dea 0x27944cc81cb038a 0x20c441d87850e5a)))) (q (q (q (w 0x35c434e883d1066 0x1bac43d41cb8002 0x72c2cf82130797 0x12cc3de8565072a) (w 0x154c2b580990b26 0x72c4374395800a 0x1ef425983951132 0x154c2b581850b26)) (q (w 0x231a0c2c099000a 0xe5645685651c1e 0x10d434a82431ba5 0x1dec62f830912f2) (w 0x249c6e883310cd6 0x24dc4368def07fa 0x784109821102ce 0x1cb43c2879f1ae2))) (q (q (w 0x20cc40189e5107a 0x167c34e88311332 0x39c07e80ed072a 0x20cc26489e50a12) (w 0x35c4271869d1c26 0x614491888f115a 0x26400285530aca 0x78c57141858006)) (q (w 0x3e46b88c3f09c6 0x6142b7856d111e 0x61604c80050aa6 0x15940c282c71165) (w 0x3b411c4395800a 0x27944cc850901fa 0x20c426487f50f0a 0x384c2ca883d1066))))) (q (q (q (q (w 0x13146b884e30d3a 0x1ac435e80050aa6 0x2c62b680b08473 0x142a983950472) (w 0xc1211cc1850132 0x21e4712890f0ada 0x142b28185139e 0x19ac62f8a26860b)) (q (w 0x200c2848d73124e 0x20f4419878513ca 0x131470984c90d3a 0x273c35886bd0aa6) (w 0xe562c980050aca 0x404442845f0a11 0x27944cc845d1092 0x20f441988310f0a))) (q (q (w 0x12cc0e5887b0d3a 0xc141ca856d0f7a 0x6144e782390b26 0x26400285530aca) (w 0x8e653088f6830b 0x232a10fc21f11c9 0xc1608b887307ba 0x614002856518e9)) (q (w 0x1a446d789c2872b 0x8e60008238899b 0x142a980b10729 0x1bac48740b18132) (w 0x834375821e872b 0x15bc0008895022e 0x133e375889a843f 0x13562b78217041a)))) (q (q (q (w 0x135410f811714c1 0x133a270c005030a 0x135427084e7855a 0x614002856f043e) (w 0x248c3f484cc843f 0x2c40e180050aca 0x19ac49344d5843e 0x1e144f2880318be)) (q (w 0x1a7441e8833144e 0x1594709889b115a 0x85c266893689c3 0x21b44248866899b) (w 0x28241de84350612 0x142422f8dc104c2 0x148402283390202 0x2664564892708ba))) (q (q (w 0x20c43cf878513ca 0xff434e883d1066 0x854270856d099a 0x15940f08217041a) (w 0x164c0e180050aa6 0x87c26a8d370132 0x142b281850162 0x6163518bd48163)) (q (w 0x225408b820d113a 0x87e19f80010006 0x133a1dec6eb1169 0x15bc00f83bd03fa) (w 0x142b2859f000a 0x28ec0fc80be803f 0x30641b1866f0476 0x28ec66241f9867e)))))) (q (q (q (q (q (w 0xcfc1f38aad077b 0x8ec18f829888bb 0x13361c080491476 0x43c3fc8271070a) (w 0x146c22e898f03f2 0xef42e644d5867e 0xcfc0fc83bd87ce 0x15bc26a821e83f3)) (q (w 0x84c05880050aca 0x54c13884cc89ab 0x208c1388385067e 0x43c09084d50832) (w 0x15bc10f81f901ce 0x7c0e180050aca 0x133628d80b1067e 0x36c1c082710ff1))) (q (q (w 0xd8c16987891476 0x263c19f81c1037a 0x133c266859e85a7 0x15bc058821f0146) (w 0x2852266c0050aca 0x135620f8a3b0b9a 0x54c2e680db0379 0x26341c0827104d6)) (q (w 0xb4a270c33f09aa 0x83418286eb08ba 0x36441b142d3822e 0xe040b68a3b0476) (w 0x133a182c33f070a 0x4f4506445d842e 0xb4c22e84e6899f 0x15942b7821f099a)))) (q (q (q (w 0x23da10fc0b1000a 0x1382169c0010042 0x24dc20c80e703f2 0x28dc1e7803b0146) (w 0x22b201dc51b0346 0x78461f41f98042 0xab47068936879f 0x7e407c8021079e)) (q (w 0xb4c1b780670076 0x19e1bf86e48077 0x20c0fcc54d02f1 0x21041828067079f) (w 0x1fea033c217041a 0x42c08d816b141a 0x84169833f00ce 0x142b2821f0076))) (q (q (w 0x133c3fd40678162 0x19c11c810b0236 0x87c169803b0042 0x142b280b1067e) (w 0x12cc0e58ae28043 0x142a9856b1c36 0x30b201dcd7109c6 0x23ec493866b18be)) (q (w 0x384c0fe82131162 0x7840b180f902b2 0x35c427185530aca 0x279441e872d0f0a) (w 0xec34e88331006 0x167c00288fd10ee 0x19e01080050aca 0x1a72058c6eb11f5))))) (q (q (q (q (w 0x19c00088e10552 0x1740b340678042 0x3b441e86fd0e5a 0x106434e84b301fa) (w 0x22c442d88fb0b26 0x7840fe82110426 0x159443b859f11fa 0x15bc44b856b0aa6)) (q (w 0x238202ec021000a 0x174106800114c2 0x84002856f112e 0x1bc2a6817a8397) (w 0x42408a8bbf104e 0x225c02e81cb041a 0x447080050ade 0x176010806711f2))) (q (q (w 0x243400082e111c1 0x243435886e51476 0x8403388f900ba 0x117c02080688043) (w 0x112c290816503d2 0x386c571870b02c6 0x176284856b0aa6 0x19e189831f056d)) (q (w 0x247a034c615053a 0x142401386f5030e 0xa34199826506ae 0x20f438287851076) (w 0x426398883313ca 0xcdc1aa83ab0aa9 0x142422f85a70dea 0x3254284411593ca)))) (q (q (q (w 0x2b8c2ca84c90fea 0x4243f241878aa6 0x154c0c38e150fd6 0x42641989e5051a) (w 0x8407f838b0d39 0x72e3ae888e830f 0x20cc4f284c3030d 0x8400f81cb0d3a)) (q (w 0x21e40d6887a803f 0x1741c5418790de 0x355c39689e51332 0x1a7441e88331062) (w 0x84002800101fe 0x1bac0c3405d8b26 0xe001801f00ba 0x223c5e8841f0141))) (q (q (w 0x17443788790006 0xe0028565003e 0x27944cc84c30575 0x154c34e88331062) (w 0x14001856d0042 0x223c6a3887a803f 0x78c61f405d90f2 0x45423e84128143)) (q (w 0x290c5ac8885110e 0x20cc41888490e0a 0x299c321869d107a 0x223c02e87bd0d62) (w 0x7c2c980a101c2 0xc081856f0ada 0x8400285530aca 0x85c106889a8007))))))) (q (q (q (q (q (q (w 0x17618d8a9c803f 0x3862b2801f0b3d 0xc00285650149 0x238c6a388e48007) (w 0x348443d411591ee 0xec070856510de 0x14001836f0132 0x754414403b8dd6)) (q (w 0x99437987c10e9e 0x1324284810501e6 0xddc29084030802 0x4242c989ab1c26) (w 0x142a980010076 0xdbc04c8333051a 0x20cc4f2883d0f0a 0xc34e88311332))) (q (q (w 0x16cc11b403b8042 0x1bbc3e087431052 0x69c1e187190dfa 0xd5428480270762) (w 0xec081856f1402 0x20c441d870513ca 0xccc04c883d1066 0xc1b7869d051a)) (q (w 0x142a980010042 0x1a54121884a8007 0x84c1f2836c800b 0x20c1a783ce8043) (w 0x38633a87ba8077 0x10fc187831b017d 0x13ac37040bf8822 0x264a082c49301e7)))) (q (q (q (w 0x15ec49941099476 0x15c2f28492830f 0x72e0338856834f 0x1d04033864f0cc1) (w 0x1ac431c86d907ae 0x8ec42541d58d22 0x4c0088014843f 0x2bcc43c4237801a)) (q (w 0xe0018bd28473 0x177c05f805d087d 0x10445a2826b055a 0x8942dd405d867e) (w 0xa361008d5484cb 0x1b6a154c6551595 0xaee35886910e82 0x21bc08781211045))) (q (q (w 0xb8619f8a0c85a7 0x248a182c6150cc5 0xcdc0694295852a 0xedc118835281a7) (w 0xc3e51d8bd08463 0x24ca18dc2170f95 0x440fb43538ca6 0x8e008802283ef)) (q (w 0x11221b6c407056d 0x2e84283438b867e 0x99e17382668757 0xc121d8c2170d9d) (w 0xede19486151ade 0x1bf21b6c40d06d9 0xa6a206c0ed01fa 0xada129cd5b04a6))))) (q (q (q (q (w 0x81c068444985aa 0x9cc2ed897a88bb 0x133630e861b04aa 0x28c49886eb0361) (w 0x242400088f3123a 0x45c5c340a38006 0x25cc073839e8363 0x1ab21cfcc770a12)) (q (w 0x39c012836904ca 0xe7c34a897284cb 0x3664444439f98ee 0x6a40f082171152) (w 0x23cc3758931055a 0x133e00189090002 0x99424f8e171111 0x11f422c861505ca))) (q (q (w 0xcec2ec839f08f2 0x1efc521897b0662 0x2d6439689e51006 0x1a7441e88331062) (w 0x186c255861f0c32 0x447989490c3a 0x261434886b10146 0x28e0018909099e)) (q (w 0x2612132c2130fcd 0x66a1cfc6eb15fa 0x66e1cf89310416 0xccc34e8c9d1061) (w 0x22240cd88a88417 0x22220cdc0ff0206 0x279420c850905d2 0x261460588331186)))) (q (q (q (w 0x447986eb0d3a 0xc051820b123a 0x2d1441c84cc85d3 0x19ec105891d1262) (w 0x66c17489311622 0x82c48e800111e6 0x1f42000c0030146 0xe5cb856f078e)) (q (w 0x28e45580f91119 0x254415b80db074d 0xd8c4c7866f0476 0x9ac13885cd1832) (w 0xcfc26a898d0702 0x1a2c1de83668337 0x82e000833f0336 0x235a174c54b0c2d))) (q (q (w 0x116424f439f883e 0xa641668a3a877b 0x11a424e44198702 0x133648987888957) (w 0x87a267c4c91c25 0x904266421f8b9a 0x28344a844cd8476 0x138608d810b1226)) (q (w 0x1382068c9c701a1 0x3541c344e1867e 0xa6c14f82ef11ba 0x34bc141860f1b3e) (w 0x127a273c26b0486 0x139c3a044e98926 0x139e4c48977000a 0x4c6098813712a1)))))) (q (q (q (q (q (w 0x21fa2a9c64b0bd1 0x43c46e45558aee 0x263c1418363053e 0x193c18986628aaf) (w 0x12fc2aa45598c2a 0x18542b8c59f17f2 0xadc54e8bd88b53 0x16a60fe85a88b63)) (q (w 0x4c22d9cd050a41 0x22344e082011996 0x170655f8af48b6f 0x28c44685d983e2) (w 0xca461145e59156 0x56c2db828c8c2f 0x16de3288660851b 0x18663a086d50626))) (q (q (w 0x28c30dc1f11581 0xa8230ec88d1156 0x20c30a83051842 0x1b9a30fc7410626) (w 0xa6c17c82f585ea 0x2542313c5cd0626 0x43c151829b0096 0x6ec1b1898f00ce)) (q (w 0x18be121860b0c4e 0x27943958a830895 0x171a322c77f0f06 0xada32ac6330c16) (w 0x279456346678c7e 0x1ab655b82b68d47 0x20c22786151445 0xb940ea84768d77)))) (q (q (q (w 0x6ec5ab86ac8d8f 0xa7c15182ed0e82 0x90c041860f0d5b 0xadc46e84b08de7) (w 0x2adc1a1803708a2 0xd8c5ab83650b96 0x183c12182830376 0x1e403787fa806f)) (q (w 0x45c2e683628377 0x2ccc5198b408963 0x16f666085bc8e13 0x1482356c2430d59) (w 0x2a0c0b1816507c2 0x7c451443e18e56 0x98c1bd471181f2 0x8ec15b437b88fa))) (q (q (w 0x1c5e1b383630682 0x1e0c48f47198b9a 0x111a37ec6fd07c2 0x55e103815705a2) (w 0x111e2bb85850025 0x28d4284801d1221 0x1c2c20686fd08be 0x169c2b58e1b0966)) (q (w 0x1944182401d86f6 0x18e403382b710fe 0x1b6c36e86b50d66 0x2a42206c61514ba) (w 0xe8c1f086fd008a 0x12cc709870d03e2 0xf8622d845f0a06 0x16e407e862d0ef5))))) (q (q (q (q (w 0x1e144f288030a12 0x11ec29087e10fb6 0x169c2b3837b003a 0x247c01f8cbe86f7) (w 0x7d43c2816506f2 0x360c4d387e10e4a 0x193443f403f8a3e 0x167c5fc86e70aee)) (q (w 0x299c17d88d68967 0x326c3a445b997a2 0x10be31d842e8dfb 0xb0c22786bb0209) (w 0x13340cd884116b6 0x428d842709c2 0x66c1d889348337 0x4490888d0002))) (q (q (w 0x106c034419b8fba 0xd841c283810092 0x28ea034c271067e 0x87e1c0841f043e) (w 0x4844a8827100d2 0x15bc455820b021e 0x2542034c33f0002 0x43c090855704e2)) (q (w 0x4105836106be 0x16c52a889c86bf 0x28c0f883931586 0x24d430a835f1156) (w 0xcfc28d815b00ba 0x9c410f435f8002 0x82c087812112a2 0xf22105c001067e)))) (q (q (q (w 0x28c0f88ac300b6 0x24d41af820b1156 0x56c28d806900ba 0x103202ec33f0002) (w 0x3545ba406987d6 0x30645e386db0256 0x227c393420b867e 0x18a44be81610b4e)) (q (w 0x1994325822500b6 0x1854182829b0542 0x1d04033826b09ce 0x28c0f8820b07ae) (w 0x14044e980691156 0x44c489bd02b6 0x237c010820a80d3 0x1a449a402187be))) (q (q (w 0x26f40ad85010042 0x368a010c0011312 0x25f436c88050b4e 0x141c1c58b750fa6) (w 0x89411d812b01aa 0x30644258bc712ee 0x28c19f8501000a 0x15d42c1887f0c32)) (q (w 0x262401085650b0e 0x4490805d137a 0x104a002c7dd02b6 0x66a010c7cd1486) (w 0x2cac2824005800a 0x116423c856f00bb 0x6c4172844f1156 0x140c2c9803e80d3)))))))) (q (q (q (q (q (q (q (w 0x159c1bd801d08be 0x761fe836f0132 0x104a01fc35d0c4d 0x127c23c852113b2) (w 0xe9432180e511ba 0x156422c82b70dc2 0xd8c112823b0b7a 0x169c00e8ac101ce)) (q (w 0x55430a89770506 0x231444681eb06de 0x263c28d86bd0b52 0x7600080690bca) (w 0xfc00e8b5912f9 0x1a5430a80690bca 0x433786730cea 0x237423c83bc803b))) (q (q (w 0x43c09089a51452 0x7ac2ac871901ce 0x179431785a9118a 0x7430a8069111a) (w 0x435e80050506 0x24d406888c4803b 0x10cc30a8a56807f 0x78c561805b0c2e)) (q (w 0x15bc171888d0146 0x24d401f81a91156 0x115a00ec001003a 0x1ab432a807900de) (w 0xfe12188cd0c16 0x187c20682230e11 0xb9401f845912ee 0x161c206403f8002)))) (q (q (q (w 0x1a64c489bd07d6 0x15a42b6845f0799 0xdbc04c861d0e22 0x266c35783a309c6) (w 0x28c0b187251332 0x34644688ab03e2 0x4ae1eb80670cc9 0x3444bb80370c66)) (q (w 0x26f430a803f00d2 0x2cba01bc0011312 0x41c49a403f96f2 0x1400e8989006e) (w 0x16142aa40058002 0x7420e81ca803b 0x18540fe859f0966 0x193c1898b5e806f))) (q (q (w 0x18d423385c880d3 0x1a43a08b4a81a3 0xbd415041558d62 0xf5c3a080670c9e) (w 0x10740334161858a 0x163ee80048337 0x242a0d8c1ef1581 0x198a0e5c00105d2)) (q (w 0x87e1e8820b8c9e 0x42002c0050395 0x160c0ae41cb890a 0x2ef449042c58aea) (w 0x4c448980e7118a 0x8344e4817b02fa 0xa92098c54d0106 0x11bc2e4417b826e))))) (q (q (q (q (w 0x127a152c60f048a 0x1f5422542e388ce 0x1dc43bc89990e56 0x244a1aec99505eb) (w 0xd7e041860f11a2 0x359a1b0cb1f08a5 0xbb4140437b9462 0xe8e1fe8d8a8727)) (q (w 0x28221d2c4591799 0x124a1d8c56b0ace 0x173c30a844f097e 0x4f428d89c106be) (w 0x4446891300f2 0xf2642b849286bf 0xc7c30a844f0b9e 0x4c41e7812d0106))) (q (q (w 0x146c280835f0212 0x144c483bb0696 0x4c60008935111a 0xd7e199837b172d) (w 0x8341bdc9c10b41 0x4c4490835f1156 0x22340028989126a 0x13c405d41318002)) (q (w 0x21ac0218041011e 0x1bd438787c70642 0x386c3b187a50422 0xcdc2c985210b3e) (w 0xd641aa80270a3e 0x28b45e689990e2a 0x1ca42b2856b0ace 0x58c56087270e4a)))) (q (q (q (w 0x22ac01b88c503d6 0x3fc1dd894f0bb2 0x4c44c48001000a 0x3232020c001126a) (w 0x23e44680439382 0x64205dc0410002 0xc8645581318ade 0x24841afc3a91329)) (q (w 0xf361948df317ea 0x22ac3bc87d5172d 0xde1038037079a 0x3fc190801d0b3d) (w 0xf3658889208643 0x78410985c11155 0x215c01b88c50642 0x262430a832901fe))) (q (q (w 0x1405d80410002 0x1f5c0e28ce8806f 0x3fc2838b131582 0xde17480368083) (w 0x10d205dc1eb02c5 0x11e424f432187ea 0xccc49343cf80b6 0xd7607f835c881b)) (q (w 0x112e0f583fd133d 0x3342259c6370cc9 0x1472266c47d08f6 0x1e9a270c47908b2) (w 0xd5c2848507004e 0x1dfc51689e51ace 0x147a013c33306ea 0xdfc5d144e7927e)))))) (q (q (q (q (q (w 0x244c52e8039053e 0x20c30a803b05ca 0x444680370b5e 0x8344e0859c8077) (w 0x27041d544f18b0e 0x23143bc82010faa 0x147627888aa8a07 0x223401b80050206)) (q (w 0x160c43f45558002 0x2ef428145578aea 0x13c445583b91ace 0x155401d89210666) (w 0x44468037000a 0x13c615389348077 0x401b803b111a 0x140e31d82b68077))) (q (q (w 0xdfc31f841913d9 0x9145e88a3b06fa 0x1a34490891300f2 0x141c27180ce86fb) (w 0x26643ea85211a22 0x22ac6b387710ef2 0x253c0e18e29019f 0x9a2acc37d0666)) (q (w 0x2312013c59107fa 0x1af41be80270ab2 0x234266437d92ee 0x25f40da85210112) (w 0x194c39c80d31332 0x141c43f87d70f9a 0x235c2b285750b06 0x4245338bd10562)))) (q (q (q (w 0x23141dc85910d62 0x85410088ab10d6 0x24846aa81e1041a 0x1a34446894f000a) (w 0xdc000803b12ee 0x161c2d289c281a7 0x231410084c7019e 0xdf40698333004e)) (q (w 0x253c35e80050aaa 0xec4bb868d111a 0x22aa067c001006e 0xdea069c10315fa) (w 0x23141bdc88d0402 0x333c33b865486fb 0x22ac2c384c78d1a 0x131a2aac0010206))) (q (q (w 0x9142aa8b130aca 0x444689211226 0x40c2b28b12898f 0x2bf431f88ab0dae) (w 0x1a3426386b10212 0x131e000888d1242 0x333c33286b500cd 0x359a2aac60b0c66)) (q (w 0x161c455810313de 0xccc2aa85598aca 0x25dc00280cf098e 0x13c400080370076) (w 0xee000888d006e 0xf642d2806715d9 0xdc0fe8560819f 0x16442c984ce87b3))))) (q (q (q (q (w 0x1c9c4f285091b1a 0x23140f581631582 0xdc35e81a307b2 0x1401d80ff129e) (w 0x302c01b43d98002 0x1814338893a898f 0x2f444be841f11ae 0x117c2908479099a)) (q (w 0x1ac45e6899901de 0x1c942b2856d0ad2 0x2314692861d0e4e 0xdc1ec88ab098e) (w 0x3fc0ad8001129e 0xada263c0050076 0x131c49044cf8aa6 0x235c37244c78002))) (q (q (w 0x1ac44e18d9709e3 0xd2c1ec861d0aca 0x1401d842702b6 0x426389770d1a) (w 0x1dcc6b443d9806e 0x131e19981f11ace 0x231419985591c1d 0x155626388ab0896)) (q (w 0xec000803707b2 0x351c01b43d9800a 0x156600083d9126a 0x2a4a1e1c3c31329) (w 0x2654193856187ea 0x1e14382886b1356 0x141c45587d703de 0x34b42b285871582)))) (q (q (q (w 0x3482193c0ff040e 0xf0c3b245698aca 0x2ecc2008403145a 0x34942b6899f0e4e) (w 0x1042b488ab03c6 0xc9e4a78327118a 0x6ac1c682c1015d 0xddc4ca8aa705ce)) (q (w 0x139c3f087850e0a 0xc9c4d3851f1626 0x1af42ac89210666 0x1401d80ff006e) (w 0xee00083d9126a 0x2be1b986b1017d 0x2fe2ba85830045 0xde01b881f0075))) (q (q (w 0xd7a0c3c58d030d 0x15943f086db0e0a 0x6ae07f8b130a3e 0xeaa160ca43057d) (w 0x2d2a173c7790faa 0x1d6c160435f8cee 0x8b42dd88091002 0x2f42160c3330b4e)) (q (w 0xeae603838d8866 0x2a9a1e1c0d50709 0x1dfc3228a2d045a 0xe043838dcc8807) (w 0xccc20183768ab3 0x15b63278d808807 0xd622cec5a507da 0x3fc20145a98e0a))))))) (q (q (q (q (q (q (w 0x11de23b849e8807 0x279455385b50a11 0x147c3f087db0e0a 0x1dcc0b245b581fe) (w 0x11040f089a48b7b 0xddc1d483f50baa 0x191417a83551356 0xd5a17ac0ff0666)) (q (w 0x85c19980d305ce 0x34c18d892081a7 0x8b4000888d1382 0x16bc10b87691216) (w 0x401d88f5111a 0xeac4bb40d3916e 0x34e45b800101a6 0x191c62186210cbd))) (q (q (w 0xc6e2f882e78f92 0x110645b897d01a6 0x172a2ecc07112a1 0x221a2f2c46f049a) (w 0x186606985f105ce 0x2aba30fc7c30cc9 0x25c415046218d1a 0x18cc3dc861e8c4f)) (q (w 0x1cf43e18a168c3f 0x23643198b4b07a6 0x23c2317c6b10be2 0x186418d862f054e) (w 0x23c2069c44101a6 0x186618d84418c5e 0x137e1b6813309bd 0x42f882e712f5)))) (q (q (q (w 0x34e06988b71302 0x1e04380880f057d 0x1562317c333045a 0x25da070c41101c2) (w 0x18fe2f885f50c3e 0x23a356c1071215 0x187c442408f916e 0x1aee30f88ee8d5f)) (q (w 0x38f2384c61f117d 0x17c435786bb0652 0x42fb85f30002 0x2dea357c0d3011e) (w 0x286209cc1ff0272 0x21d4442873d12e2 0x286447741ff87a6 0x6d40468b608e17))) (q (q (w 0x1f0c153870a811b 0x42f985f70be2 0x1abc0ff83d30e7a 0x42f985f70be2) (w 0x20b2047c0d3011e 0x2794401850717ba 0x180417340d3945a 0xa9e45b897d03ff)) (q (w 0x1cf41f184330551 0x1abe34689768553 0x2484201c25d0805 0x23c485870b9a8e) (w 0x1c3645b894f1302 0x187a336c66d0145 0x2dc467d461f8c12 0x1f32387c33f0822))))) (q (q (q (q (w 0x1c5628387d719f2 0x23143c181e318dd 0x1b9c1fa841706f2 0x1afc45587150c86) (w 0x159431f815b0cda 0x1c3c490825d139e 0x22dc38685d10506 0x16d4357463f811e)) (q (w 0x260401d83270356 0x2bc49086ad0357 0x146c31f88f50d62 0xa9c45b808f02b6) (w 0x253c4c0870a864f 0xf7c485808f054e 0xf32153c8b7064e 0x242c04786b10356))) (q (q (w 0xa9c47a88b707be 0x38da0d5c8b7064e 0x2462153c4c3066e 0xa0c30c43278c3e) (w 0x11021e6c0010bee 0x17c435d831b0be6 0x110617389068637 0x269a261c1ff1235)) (q (w 0x16d4261837303c2 0x17c42f9844101fe 0x7845ff43738002 0x6fc19989a709ce) (w 0x2bc5a58327120a 0x56c28d83730d62 0x418d81070652 0x17cc17a4373879a)))) (q (q (q (w 0x239c30c88e1022a 0xf3400086bd11e6 0x230208ac08f0356 0xb9e19482e71af2) (w 0x159436e863b0f41 0x17c422082e70082 0x42f98115011e 0x2bc26142e78356)) (q (w 0x56c28d85f305ce 0x45404781ab0002 0x13240e28a2885cf 0x10432287671356) (w 0x25cc48285930b22 0x35e44278b4b0e12 0x1af419486ed0d62 0xb9c08a80010be2))) (q (q (w 0xdcc183836f0132 0xc9a020c08f0356 0x146c1738041015e 0x10608a808f02b6) (w 0x10400081070635 0x20f2020c1ab079a 0x9ac12940af8b52 0x241208ac919020f)) (q (w 0xdbc04c897306ba 0x94e3b98358838b 0xb9e2f985f10881 0x327439587d50679) (w 0x1dc43bc899b1332 0x130c17ac333132a 0x25c4083809905ce 0x17c42d785f30c32)))))) (q (q (q (q (q (w 0x1a447041078002 0xdbc04c81c505ea 0xf94551873d020e 0xea41f183d307be) (w 0xc1e2b688e285cf 0xc1c4b88a190229 0x17c439e810705ce 0xf8c1d483cd0002)) (q (w 0xf7c1f28aa307a6 0x10604781ab0082 0x3fc1b7809905e9 0x197c3598352811f) (w 0xb4416589f11696 0x16ac2e38d750b8a 0x24b4497868d0c66 0x17c414185f90bee))) (q (q (w 0x33e0678186820f 0x20fc08482d11ac1 0x1f5c3828d19121e 0x33c44d81030a0e) (w 0x2d2c2b282a50752 0x17cc49680b90c66 0x21ec0418c1b125e 0x239447d85f10d7a)) (q (w 0x24d400086b1020e 0x2f208ac041116e 0x24d400086b10be6 0x251205ec041116e) (w 0x226c3eb872d1a4a 0xea40678507011e 0x2e43198b4b0aca 0x45407f80bd125a)))) (q (q (q (w 0x239447d85f10d7a 0x24d400086b1020e 0x197205cc041116e 0x1ee415b80cf8c96) (w 0x33c3a041078c66 0x24bc2d5894b020e 0x33e31985f10bee 0x171c33b812b1695)) (q (w 0x18cc06788e50486 0x42f880bd125a 0x1a4445b8041126a 0x1ec2ec40418172) (w 0x2f62fa83b48173 0x20543bb8629100a 0x1972067c22d06b2 0x1f6c28f41078ca2))) (q (q (w 0x1c9a08ac5f501a6 0x10407f80bb01a6 0x12bc2b281ae8257 0x1de43f185990e06) (w 0x1f6c22f845b0b26 0x28d408a83590eae 0x40c1dc81e701a6 0x22344e08afd1156)) (q (w 0x1044a789810256 0x23142d385f5045a 0x27042cc40d39816 0x1b4c3bc872b0176) (w 0x22ac08180cf06b2 0x231406983a90b3a 0x8b402086b11816 0x25dc60d897d1216))))) (q (q (q (q (w 0x249c1be40cf916e 0x248420183330c5e 0x242c4bb897d019e 0x306c45b8981129e) (w 0xb2c33240cf8082 0x45657d80ce81a7 0x19dc6ba80d30b8d 0x1824319868d0db2)) (q (w 0x35d416585c681a7 0xfbc1cc8dcc8257 0x333c5a58587059a 0x4ac33b867f0b56) (w 0x1a34143865d05e6 0x10421386090c66 0x41c43f4187819e 0x19dc667858d0af6))) (q (q (w 0x34c1f685a51aea 0x34e30486330d1a 0xee41bd8bbd1189 0x34c45584c70206) (w 0x33c02081871242 0x23d2067c1151216 0x562067c0cf116e 0xb7c50440d38b3a)) (q (w 0x1b7435a8666822b 0x61e2c385a50db6 0xdec60585551241 0x28bc45541ab8082) (w 0x7840f581e71382 0xb463cf8320854b 0x2c22019c03309ad 0xcfc5da42df8a6a)))) (q (q (q (w 0xbce19f8d8e85cf 0x23a2068c60901a1 0x1a3432a42f58bea 0xc6e34a85e4860f) (w 0x372a190c6011a99 0x11346e843278bee 0xd4e2e685b0867b 0xf120c3c68d030d)) (q (w 0x1134266435d867e 0xdf607b80a086e7 0xb021a7c083069d 0x8b415f42c18bea) (w 0xed62268ab2857f 0x2b0209dc6f30275 0x1ad428143c58aca 0x198a1e6c6db0dba))) (q (q (w 0x2fc42443d38ca2 0x1c0415f40bf98f2 0xdcc2ee42bf9486 0x17c452e82ea87cb) (w 0x155449083d907db 0x223406789810082 0x1b9a1f7c8b71216 0x66e32688570336)) (q (w 0x6ae45b81ab1215 0x100e22784e105c9 0x297424980550211 0x31e4041844f0b9e) (w 0x113649085f10883 0x11345de83b90a39 0x6ac1ec815b118a 0x146c48580cf07de))))))))) (q (q (q (q (q (q (q (q (w 0x6ae02088b71302 0xdec16381f10789 0xf163588a4f1156 0x58c4e08bf30b31) (w 0x1dfc3c189e50e56 0xf1446282a51592 0x1045ac897d04ba 0x6ac64989210d62)) (q (w 0xf140d542a5916e 0x22321e2c8b70082 0xf144628d8d0806 0x22dc02082a511ea) (w 0x20c1a7816087df 0xf84388416182aa 0x25dc0b0888d0c3a 0xff452781551156))) (q (q (w 0xf1446285910b26 0x109c4a786bd07de 0x6ac64989210d62 0xa9447a83d90be2) (w 0x58645b89810082 0xd944f68b1b0891 0xb920d5cb710e9a 0x21aa01fc6c7007e)) (q (w 0xd3e18582a58bc2 0x6aa1e2c2230939 0x38a0d5c691067e 0x9742d385f5050a) (w 0x18a42ab822f12fa 0xc2c4f689c306ba 0x85c49a821510d6 0xc0424940e38d22)))) (q (q (q (w 0xa163078aef0c66 0x2a7a01fc6f3007d 0x127a180c5b30cd6 0x190c46743d980b6) (w 0x1ad416a800a87c3 0xfac12886dd18b2 0x2252005c587149e 0x2292128c87501f2)) (q (w 0x2a1f5c9050206 0x2e067816101ce 0x96c12e85930679 0x2664564851f0a42) (w 0xea421a87951336 0x23140f080e307fa 0x15341bd834f0b42 0x40407c897711ea))) (q (q (w 0x248402088ab01e2 0x2c05180cf0356 0x1b9a005c8b702c2 0x1d04326866105de) (w 0x1a3442489ed0aae 0x33c45b800b0c66 0x229a067c81f0017 0xa82071c88701f2)) (q (w 0xf5c3a0806704d6 0x22aa078c6911832 0x39c0058103170e 0x33c0b080ff111a) (w 0x10aa080c0cf1216 0x404348816101ce 0x20c078803e8357 0x140428d828d1382))))) (q (q (q (q (w 0x2c01d85f101ce 0x3e405181011302 0x58406781ab1156 0x23bc2f988f08017) (w 0x193c32e403b91b2 0x18cc3588b4b0e82 0x460d803a819f 0x4ac5d640f18016)) (q (w 0x1a3400580010be2 0x40607885ab0c66 0x193413485f703ed 0x212432e85750b06) (w 0x402095c6330be2 0x42f8812b019e 0x198a067c0f10016 0x17cc48340f180ce))) (q (q (w 0xfb40004101920a 0x229a095c0cf0016 0x8040fe8887098e 0x246c0cd82890b3e) (w 0x42f880410be6 0x58660580cf0016 0x714322842906e9 0x6ae199897301fe)) (q (w 0x24640d58aeb1109 0x404605809902c2 0x2c02080011836 0x28b46b388a682c3) (w 0x26ac443877f15fa 0x23041fe83330896 0x10400085f31236 0x2bf41f541ab8016)))) (q (q (q (w 0x112c1d18885004e 0x4ac0d588bf1232 0x1af460d810102c2 0x9e00580410002) (w 0x440098457060d 0x160c63c8225001a 0x1ac442488150aea 0x9c319868d019e)) (q (w 0x27b422080d282c3 0x42f8851b02c2 0x9c319868d0016 0x346405f40d3819e) (w 0x159428387d70e0a 0x1a344f683a91092 0x72c14240bf8c66 0x5642a6844f0106))) (q (q (w 0x15d42c18587017e 0x33c28d80d31092 0xb1205fcc1b004e 0xc4c0c389430c9a) (w 0x18cc05f82870cba 0x109c00085f1004e 0x9e067800b0082 0x2fe44285f3110d)) (q (w 0x34e17b85f31149 0x127c16380810435 0x116423c85650b3e 0x7c438889a51582) (w 0x1af43588a4f01a6 0x9c06784270be2 0x460d80bf0082 0x1afc06940418016)))))) (q (q (q (q (q (w 0x2fc02080f90d7a 0x9c00580011836 0x1534575803e8083 0x146c0958041007f) (w 0x55401380cf0a02 0xd5a013c0cf004e 0x270a020c3371a36 0xd428940cf8552)) (q (w 0x26ba01ac47515a2 0x34e34786b112aa 0x4ae2ba858312bd 0x5562d585fd14c5) (w 0x5862bc858910fd 0x22820c3c2ef056d 0x26aa0d5c57f0b0e 0xcdc60b41c593b6))) (q (q (w 0x1dcc68c41cb86b2 0x10cc311425b82c6 0x9746db428587c6 0x2262143c3330bee) (w 0x1164626428986fa 0x342434e428d8c52 0xbde11d83648553 0x10ca183c41d1ab1)) (q (w 0x109219ec285085e 0x37921abc2b10566 0x94c0b4437b8e0a 0xdf61dc80f704a7) (w 0x25f2070c28501c1 0xf32142c99b1b8a 0x105c6ac43a38e7a 0x194420a86e6879b)))) (q (q (q (w 0x3ec6f786fa87af 0xfec1fb876501d6 0x26ac1188c3f02ce 0x1c1439687850666) (w 0x1a744188999107a 0x3ee12e830081d7 0xdf2118c0d50251 0x2f42180c1f1045a)) (q (w 0xbaa19ec961067a 0x1b6c36b837d85b2 0xfae63c812b0d62 0x24020e2c3330389) (w 0x2aec41e89e90f6e 0x7fc4ad88eb12b2 0x24521f6c9d1004e 0x27440ff83ed01c2))) (q (q (w 0x9c4e8833d004e 0x132c23040e18756 0x20143d182f5017a 0xd6402087770dde) (w 0xc0407b805f00c6 0x24e41d4859d1142 0x106116802713a2 0x22ec1dc83fd0389)) (q (w 0x153457e8a4b1142 0x9c070892911d6 0xdec41e406393a2 0x22040758abb0862) (w 0x257449c833300c6 0x23ac2fc80e11252 0x2b22031c9d1004e 0x17e40e2c25d1b66))))) (q (q (q (q (w 0x4ac183877c867b 0xcf445d82c7075a 0x18c4808c1b12b6 0x38449488eb0d62) (w 0x18e01389d112b2 0x27440318b2312c1 0x4ac0524063804e 0x104520430798f2)) (q (w 0xc1c44081eb10fa 0x31e40958c0b1176 0x24a41f58a07045a 0x23ac031891501c2) (w 0x10601389d112b2 0x191c070ca951475 0x1044ad86011886 0x27440138063122a))) (q (q (w 0x1cdc68189608083 0x1064e880270082 0x182432e864d0255 0x16bc35e89bb1092) (w 0x2744013804100c7 0x1ac44fd86e48083 0x3aa183c61514ba 0x24e405288811a8a)) (q (w 0x22ea052c95912ba 0x29449440eb8df2 0x27440138041060e 0x66c17f80ea814b) (w 0x29409581ab10ae 0x10418389290c2a 0x2452052c9d1004e 0x274401380a5061e)))) (q (q (q (w 0x296020861514ba 0x16c24f84590469 0x11f437781670e86 0x3a4396880308f2) (w 0x20f44198dd501ea 0x22040f8869d187e 0x293c1f588a1007e 0x17cc0528901140e)) (q (w 0x24a460d895b0b4e 0x24e428d8615060e 0x9c4ac80410506 0x258201fc6b113a2) (w 0x2744013803f05d2 0x9c4e880630082 0xac418c8028807f 0x32416b80288083))) (q (q (w 0x18e05581da8053 0x2112052c2ff17fd 0x2ae1168de50396 0x102074c4cb10f9) (w 0x18540cd40418152 0x3d63da875281d7 0x24b2030c06106e5 0x33aa0cdc92f0be6)) (q (w 0x126a0d5c627080e 0x30fa026c4a5009a 0x9cc62b41cb81ee 0xc445728298846b) (w 0x82404882410962 0x14d4291420980fe 0x191c3e4866285af 0xc3e0098452860f))))))) (q (q (q (q (q (q (w 0xc4627a852d0a45 0x148a18cc6491735 0x95c6f5433d8ce6 0xee4057869c84af) (w 0x179c02b827c815f 0x34c45cb427d8bd2 0x15d42cc437b8206 0x17cc66789588757)) (q (w 0xfc29a895687d7 0xfb61d585410756 0xfbe0fa81eb10a9 0xfbc45a81e910bd) (w 0xfee02b838887ef 0x3382201c06517d9 0x2c39b43e387c6 0x17dc5f6400b92da))) (q (q (w 0x107629a8bea880f 0x26c2212c0651b8d 0x3413484511036 0x10ae29a80110026) (w 0x23b44b685f912c9 0x25ac013895e885f 0x110633e85228863 0x112622984550a45)) (q (w 0x4422a881b05ad 0x343a226c00d0026 0x51c2284461840e 0xf1c5524475829e) (w 0x59c00d8162895f 0x8ce11985ba8037 0x32a261c3250199 0x1a0468040cb8432)))) (q (q (q (w 0xe6c1f844c78cea 0x132634085228737 0x3732265c3450f85 0x19ec1c144cd875a) (w 0x135e06a81528707 0x240a270c5df0e2d 0x268c16b44e7807e 0x147629c85a08a07)) (q (w 0x1a722aac6eb0ff1 0xafc3bb456d8bee 0x144a15fc3330ee2 0x5342a445798b02) (w 0x3b407e86fa8a93 0x10441c18b108af7 0x162619f86828707 0x3c22bcc5450af1))) (q (q (w 0x2d6432386030d72 0x1636138829881e3 0x2e022cec11d0a2d 0xb822d8c33f1c42) (w 0x47c67a42e1827a 0xdee1e3837a8b67 0x2b3a18cc48d0631 0x11ac6a7448d84ba)) (q (w 0xd1415b45b59022 0x373c50045bb989e 0x13ac29445cf81ee 0x179634b8cb28bb3) (w 0x183e06a80db0371 0x186607b83c706b1 0x179230ec55d0341 0x18bc1bb45e589f2))))) (q (q (q (q (w 0x26c230fc33304ba 0x11b42ce4623890e 0x46608c857888db 0xe1bd86690005) (w 0x5f428a802f1771 0x8342c0811919da 0xcc26e85c8805f 0x18f43324033813a)) (q (w 0x18d43058664813b 0x206c240800c8a2b 0x11c62388d268af3 0x1b8217ec2fd016d) (w 0x32c45bf459d8d6e 0xbec15b46278676 0x149e2bc85268c5f 0x104a31fc0090251))) (q (q (w 0x14dc66b464988f2 0x198c16c862e8a6f 0x100a317c3990cca 0x84c43b885b02b2) (w 0x100e0f082170432 0x102e20587c31395 0x95a325c3d10885 0x132c21f46558672)) (q (w 0x197e2a5890a8997 0x197e32f89f31215 0x17dc48385f1060d 0x343a333c65f0002) (w 0x17dc33389030806 0x1e82201c65f120e 0x2d24201465f8646 0x100e33389030506)))) (q (q (q (w 0xbf21c7c635071d 0x14f466e42fd89da 0x199e4d1852289db 0xc5410180a90051) (w 0xef61de85048053 0x1662336c07b19c9 0x31e42738535058a 0x83e196820e858b)) (q (w 0x2e7a18cc5fb0631 0x15f40ae411d823a 0x18fe007863e8d1b 0x294a296c52d0b31) (w 0x1ac42dc46ad8d6e 0x1a362b9868c8b73 0x169444081cb1141 0x167c36e853903c2))) (q (q (w 0x257c50386390b32 0xbec1f683eb0b72 0x2f4463c8a670256 0x258c01f86b112ae) (w 0x1ae4033412b8dd6 0x1fda1f5c6630dc2 0x61a1f6c13d0266 0x7620c3c399059a)) (q (w 0xd140c783890166 0x220c07b88a28167 0x13fc532418f9206 0xcfc1cc836683b3) (w 0x1abc06f898c8d5f 0x263206cc69501b2 0xe741d08c1901aa 0xcfc2d580d90d06)))))) (q (q (q (q (q (w 0x33dc15b40d98d2a 0x36434a85ab04f2 0x37c19f83c281bf 0x171c16c836a84f3) (w 0x9e426786950492 0xcfc2d580d901be 0x9ec18d845281b3 0x3642d585e90bce)) (q (w 0x1a5467b40d98c8e 0x9e62298cee81bf 0x2a2a13dc4910bd5 0x17ec06c43a189f6) (w 0xf0e0f5889081b3 0x1d7a248c13d16c5 0x220a267c33f1562 0x25b22e3c881004e))) (q (q (w 0x7da2f3c961004e 0x1c4a2f5c5730afa 0x3d413346af868a 0x3dc6d240f588fe) (w 0x11fe2ea837884cf 0x1ad62b9857d10fd 0x2a35dca8506f1 0x1a5c507400b8d0a)) (q (w 0xbde1ed82f68d0b 0x27aa35fc57d1a91 0x1adc58846c78a82 0x1b5e3048cd48da7) (w 0x18ba311c5350c45 0x11407a462f830e 0x2360f2808c808b 0x25e2055ca2d0155)))) (q (q (q (w 0x11207ac97f0be6 0x3fc486404589c6 0xa2c02246d9911e 0x1f6c0b285210a3e) (w 0x141a022c0010e4e 0x28b44f289950d9a 0x19141bb8375008a 0x1482022c0ff0666)) (q (w 0x42f88dc9079e 0x1732145c7db0e4e 0xdda1e7c8ad00d2 0x12ca28fc3330c8a) (w 0xf7402044b38646 0xcb421e86d70bbe 0xe3e233838e8083 0x4400684530c0d))) (q (q (w 0xccc1bd46db8026 0x1b6c31a8afe8ddb 0x16ac00085f10642 0x1bbe35b8b588db7) (w 0x17dc4bf46db8db6 0x15dc69046f391ee 0x1b346d484428df7 0x56444b808f0752)) (q (w 0x18dc15b84331902 0x225403483290cca 0x5660ad80010be2 0xaac36584d115c5) (w 0x62c27984050366 0x1cbc3e287910032 0x1fbc3f887f51c0e 0xde45bf822108b2))))) (q (q (q (q (w 0x17542e9849f0b2a 0x148402d847909c6 0x1cb439c899902ca 0x1f4c0f781e30f0a) (w 0x2c4c56087d70f9a 0x5642b78af701f2 0x1bac00085f10bee 0x230420b804082b3)) (q (w 0x7840f781e310d2 0x15bc48380419582 0x25ec45380e3008a 0x1b6c2d786fb02b2) (w 0x62e0ad80990aa2 0x90c31b846f0065 0x11e4332849f019a 0x1484195808111f6))) (q (q (w 0x1c144cc885f095e 0x1f5c3e681e103de 0x15bc57b80f91582 0xce00085f11136) (w 0x6264d285d50311 0x449885af0c8a 0x37c15b41b38dd6 0x7be1b5867f0682)) (q (w 0x23ec34a8243155a 0x7840d980e701fe 0xcc0d185770b3e 0x24bc2fb88e500d2) (w 0x42f886eb0316 0xce35b80990db6 0x239409d86ed11f5 0x21ec49783350bee)))) (q (q (q (w 0xadc64088768277 0x199431486370006 0x17dc43a80690652 0xecc37d888710de) (w 0x1bac09d418b8be2 0x1b6c00080330316 0x11642b2805c8067 0x113c172859908f2)) (q (w 0x6c1da41b38a9a 0x185c49b8ac9085a 0x2dfc1fa8333121a 0x175423e837906ee) (w 0x1cb44cc8d830a42 0x23dc3eb87cd0f0a 0x90c0f7401b8bee 0x3e436c83cf0d2a))) (q (q (w 0x6220f7c88f01ce 0x141c2b2859f03c2 0x223c00d81ef0c8a 0x17dc47b80690366) (w 0x9c019898512fe 0x1b6c2d780010be2 0x6e35b80990aa2 0x65c4f28bf30ac5)) (q (w 0x5943ff872709fe 0xadc02d807d00e6 0xce034817f093e 0xab4314800311f1) (w 0xca40f088990cca 0x1cb448781630df6 0x17c428487d70dd6 0x62601389230002)))))))) (q (q (q (q (q (q (w 0x279437d8af71131 0x148437587db121e 0xca0cbc0271246 0x1bec11c818908b2) (w 0x65c23c86eb121e 0x238c01389230be2 0x436d891b0bee 0xe52019c15b0036)) (q (w 0x6c49180330316 0x6e36d80270002 0xce49785f711c9 0xc7c01986eb0de5) (w 0x1b9451d86370cca 0x9c00d86d30d6e 0x6e36d80010be2 0x71c233817f05d5))) (q (q (w 0x6c2f883eb0c9a 0x1b6c4bf85f711ee 0x26920bfc0270002 0x3ac1fb83f508fe) (w 0x1934194832b0dce 0x26aa075c5f110ae 0x243449b808f0852 0x34436b82430652)) (q (w 0x7bc32280eb038e 0x248c03481b3111e 0x25fc2fb88f702fe 0x17c4013898512a6) (w 0x6c36d85af0002 0x1c1455388fa81d7 0xf2c29087e10dd6 0xa5c24f8479072a)))) (q (q (q (w 0x119c00085f10652 0x5fe0688243044a 0x1bc20c4c8571af9 0x23c07f828b0d9a) (w 0xadc2288c8102ba 0x4c00680111266 0x6c03488570046 0x17c433286370dae)) (q (w 0x62407586eb0002 0x6c00085f10dae 0x24cc32683ea8047 0x6c00085f10dd6) (w 0x8c075817f0652 0x3fc1ad88e08047 0x7a42b48ac082bb 0xcb41a98859115e))) (q (q (w 0xf7422183170646 0xddc1fa833311c2 0x17540ae864506f2 0x141a0bfc21311e6) (w 0x14843ed89e50ad2 0x564109817f02ba 0x23c437588e50002 0x56607585af0db6)) (q (w 0x1aec0fb83f51ab1 0x84c58c826317f2 0x141c44a802501da 0x1f6c4f28af70a0a) (w 0x1bac472801b0a42 0x16bc36d88f111e6 0x5642b384a9095a 0xf340fb402581d6))))) (q (q (q (q (w 0x266461888af17f2 0x3f41098b190f9a 0x12b443a88f304a2 0xb8c0fb415d8952) (w 0x22bc0b283cd00b6 0x2c4c3eb85910e5a 0x11f4313815d0a0e 0x9423c85d50ba6)) (q (w 0x23940ac85670d52 0x238c43a88f10dd6 0x16bc00085f10046 0x264075801b0db6) (w 0x96109835a8047 0x229c071856f0081 0x1bac0198025110e 0x221c48d8045120e))) (q (q (w 0x8c14185f712f6 0x1b6c2d780010132 0x12cc497402381d6 0x42f886eb05d6) (w 0x9601180eb0db6 0xc7c16580d103ed 0x18dc54a86650c9a 0xce2fb85f105d6)) (q (w 0x401280230036 0x4ec019890e8047 0x4375815b0766 0x8c075801b0db6) (w 0x9637580ea8037 0x6c01283b3125d 0x12fa00dc6db0046 0x6c00085f1004e)))) (q (q (q (w 0x84c10f84428047 0x241c2ef8a10804b 0x10cc01288a70006 0x9c07a863d0c9e) (w 0xca43328629060a 0x42f8801b0076 0x229c0718130804b 0xb646bc88c10df6)) (q (w 0x8c01282690c82 0xecc05f802701ea 0xec19485f10cca 0x22fa011c01b0002) (w 0xc080845d0322 0x9c07a856f01f2 0x199431483b3017e 0x17c400d803b0652))) (q (q (w 0x9600080230be6 0x23c322856106e9 0x2fbc0df89050666 0x229410981ad0352) (w 0x17cc4b98941004a 0xecc19480bf0046 0x6c000803b11b2 0x9622c83d88047)) (q (w 0x3d401186eb0335 0x8e00d80270002 0xce4bc85f911ed 0x1f2447285f91259) (w 0x17c401986eb1892 0x11652886308083 0x17c402082e50c8e 0x1bac183887a811f)))))) (q (q (q (q (q (w 0x17c4013808f111e 0x2fe011801b0002 0x401380f10081 0x17a200dc0230036) (w 0x8e33b8a9d05da 0xc6416f84670855 0x23aa020c5d10c46 0x2da2075c95b0bee)) (q (w 0x6c495413b8562 0x26da0acc9351252 0x11bc2e5415d878e 0x46c1b141658bfa) (w 0x4460888d3a82ff 0x2a0c6448c310f79 0x1dfc3c188d30e56 0x258c00d896e8313))) (q (q (w 0xb220c5c5450a72 0x134c5ef41918116 0x7d43ac41978936 0x152c06b41a980ca) (w 0x13dc2b9876e835b 0x6c09f896e8367 0x370c0be8a050ff6 0x15457741bf8316)) (q (w 0x2d1a0f7c18b0ff6 0x258c34485e5044a 0x25bc49380010cd6 0x233409a892312f2) (w 0x231c0f781330686 0x20f43c281bf0402 0x62c48688331006 0xe7432d86e2837f)))) (q (q (q (w 0xa64166818707e2 0x46c12083631bb2 0x180c15141ef884e 0x266c3ca843505fe) (w 0xea409d83790502 0x9040f7836304aa 0x248c1fe811b0012 0xcc34e41ef926e)) (q (w 0x20d41ba833116d6 0x10d43ca87991336 0x7d61fe83630752 0x974467880b051d) (w 0x2d64370897f0c86 0x9344bc80331082 0x23dc18581f5044a 0x25bc0a0892303de))) (q (q (w 0x85443681e10036 0x85c49b8201118e 0x62c08d817d041a 0x62c100817c83df) (w 0x87e03e8b0283eb 0x2622126c0950985 0x1fea134cb230036 0xa8a145c11b0216)) (q (w 0xfcc3834245848a 0x2ebc1b88bc0851f 0x97428f42978652 0xb2635b86e48557) (w 0xc9404a804b0185 0xe9439340c380a2 0x2edc099829485bf 0x9a463185fe852b))))) (q (q (w 0xa5614a892285c7 0x1a72047c08f01e9 0x251c041808f037e 0xb8c4c4834b126e) (w 0x318c14a836f16f2 0x2f5a047c51b04d2 0x19c6fb41bf8106 0x2ed41b183410276)) (q (w 0x5ec09b80790482 0xa541b781bf011e 0x19e1348c6312c6 0x1bfc3428ab10735) (w 0x5e2047c4f90686 0x318c04781bb0316 0x258c03382e31312 0x8f84d2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,563009332753899549),(2,6235476935654773530676),(3,6715299436706505596949),(5,139104664338552),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(11,6678424000340991131676),(13,8120885333),(14,1117014217448464504),(15,88520954216476),(16,12581174911410442641478),(17,9261337509272361509036),(18,127556636942345),(19,16979255381),(20,61662338094835087308980369),(23,9002984002598298919060),(24,125355601207437),(25,9298185926231953711209),(26,70126147164368727669645445),(27,761166618121920597),(29,1035953269896061033),(30,93091900287288364071419924),(31,2072663),(32,15504023767),(33,106113140719640),(34,1135037963552194757),(38,127557845942407),(44,7932847631706153353351),(46,414379000178720836),(48,17614360255194815450199046304487841801),(49,7637807818416556556433),(51,5111615405497314206497066867195991),(52,15369363625),(58,7969808679346279424133),(70,386578382959305066761281567924922548912145),(71,5111642643805435572564817014128727),(75,923324245609709713),(76,1491011),(78,127557107581101),(80,4464580457243334615060),(81,9150287705672744869909),(82,869298092913451057),(85,8458022326779394266463513256206342),(86,93091014645392451370721300),(87,36573843258872979374972948),(88,864790092891234356),(89,4178646852091206847815849136537744),(92,1116976830026424440),(93,1261043631872221204),(94,13134568225872583925796),(95,66526292647960),(97,6383325638612743233671),(98,7563885732482690171016),(101,869291494837698696),(103,1139544861647274177),(104,15369609380),(105,139102986608813),(107,14496817297),(108,127008962437301),(111,1044961022799421613),(112,130857454526647),(113,8486204919017993052181),(116,4464575992129835802660),(117,8486457129394494054484),(119,1860015785242763283),(120,1892521),(121,16778911943),(122,9298194966416557285481),(125,3837386685926659776553),(128,8486529193585601749044),(130,1126026365042745478),(131,129757943029935),(132,100616858050710),(134,125908376821907),(136,9003002018649833971859),(138,433311053604868139712348897324),(140,117111142981785),(142,73752444949314401802985605),(145,8449599696438547423365),(146,959366238379032733),(149,954829648368926785),(150,954862087519248519),(151,1044962121640173764),(152,4612068841440090988564),(156,869295345141801113),(157,1135012671898640540),(165,120411020517511),(170,127008962683044),(171,106114684592287),(172,1117010369560707136),(174,11363757328498918924313),(176,9335169515514951745656),(178,9003051565393433100421),(186,127008022667411),(189,9297875169613139968124),(191,846776246755074181),(194,544748932320315260028465684628),(195,12819341489),(196,3467936037169292050687899400701112638022869017),(197,1135026413377650809),(198,15839133865),(199,7896017197252722999317),(200,1052281676603528315020660416529),(202,118761685926023),(203,8560316192426804543686),(204,70126183859670450447646854),(205,8486529200182671515712),(211,1076477972511776935),(212,31434469602905265436565521),(213,8560158545545971155080),(214,16711409809),(216,3394583731475480477713),(217,15369724117),(219,11363757329598631878676),(226,36573843430016363559985183),(227,1135026966690889852),(229,4464580469338163879961),(233,972895730904801415),(234,139101979713705),(235,13892944031),(236,9003029041895120978067),(238,69519986937905258561773718),(239,127006881947814),(247,5111615400661426384026722192269397),(250,76168193389469193619865721),(251,981897982156013608),(252,84122707067016),(253,12953313437),(255,16980435137),(258,14765252753),(260,6678482549341814923397),(261,15570698415),(263,869299194304897169),(270,12819202207),(271,1044931882184417413),(272,1860055372157902903),(273,125359158239381),(279,16980435151),(280,6641530511650326749316),(281,107598382910851810972770309),(282,1040435979809628329),(283,981897982155915292),(284,6715317487940734992405),(290,8560320671284265549957),(293,8707908163811694452869),(294,779210707002597512),(296,6198808653876867432469),(297,18135842811238431282331656),(299,2150098843603716459575852614696964),(301,2213857015963857395732),(303,108203325431501441642864647),(306,12953510045),(307,10330415388002196004872),(308,138546787311701),(316,8560329705969767465092),(317,8560329705974398378119),(318,71939646596776408078729384),(322,124830741496164911380095017),(323,544992183452082217),(324,450657326871423860490423754777),(325,9297974248804807917692),(326,13135149241901763059813),(327,9298028306845488439452),(328,170440274665510),(331,127008962519209),(338,1117011465112322064),(339,841829452995734164010535272452),(340,4464607518978239553574),(341,144296839413380026924446053385247345811476),(342,106115020169376),(343,1396176914292858921),(347,12483674284),(349,139102986346670),(350,13209264929292151087145),(351,11400551763843150684201),(352,3984960646211910934569),(353,127008761110697),(354,16980017204),(355,139102986346655),(356,1794238),(360,15975740591099454292000),(361,6678405983748827086872),(363,14430126278),(366,72241914774010535626440844),(367,154494604845076),(368,824258248953766023),(369,9298280508973973995607),(371,959367338091946117),(372,2039977),(373,1499308),(377,1031424932129742981),(378,13134545706772720951337),(379,9002880402216092803241),(382,131402243891334),(384,30527775260712291088408584),(385,98966314680372),(386,15973351593),(387,15571148993),(390,5756032705080064180249),(391,8043708269824144621700),(392,14430150854),(397,1044961022799421573),(400,15503999183),(403,89464975227449398050234376),(414,134704671678662),(422,15504023718),(423,74961370498663569405911081),(424,15369371823),(425,815247201609703581),(427,864796144030818462),(429,12953493664),(430,1139516270989172894),(431,139103590703292),(432,896316943107244164),(433,103366241058964),(438,106115691372716),(441,262474421489161483201370275844),(445,562996686222671901),(446,15906349239),(449,12953510038),(453,1040432131384615062),(454,16980123820),(455,134155922612429),(456,15503646879),(457,1035927981732978822),(459,8486371569251938271392),(463,9335178535359059845303),(464,9335151503865624060082),(465,1139544860908855470),(469,16980336856),(470,1433759),(472,2535563671855448907461402672087084),(473,1581209),(475,8486475169086804861097),(478,12544830914096823763029),(481,5829873724570430832665),(482,8412710711889748992136),(484,8560325195776627441798),(485,864774699728445464),(486,13893116063),(488,106115557081245),(489,127557241798831),(491,13893116079),(496,13208945173718607781929),(497,139102986444973),(498,487301963811353673864738312059618219671556),(500,16980025517),(501,15973810345),(502,7822243730107432730708),(503,711647910324084761),(505,1135011022027219100),(509,7342659925882862485639),(513,869293689833685033),(515,36573806257286895288614920),(516,954848893111279751),(517,106115691298973),(518,1396151622304178207),(521,13208364209916567396422),(524,57128497286855859746668680),(526,14430126287),(530,1261030437732687889),(535,9150611998933997396054),(536,9335034403677772824780),(537,12953575596),(542,869299194304913553),(544,124809067028678),(547,121509860581523),(548,972895726811005060),(549,3136239256746529644569),(550,119861197521100),(552,108311694327940),(553,109411205955716),(554,116008275722372),(555,124804368744580),(560,14429986975),(561,69520355926838175222464665),(566,9002984002601855688837),(568,1031443076219510932),(570,968382234062151812),(571,70126110207821388165742724),(577,2040023),(582,1396172513025105961),(583,14497095837),(584,1040432131183157383),(585,1035945575865442438),(595,13134550211474074664996),(597,972890232742543493),(599,11363757329598631878681),(600,815247201072816281),(601,127558718333101),(603,112709740839044),(604,15503827137),(605,113809252466820),(607,138554036224207),(608,120406322233476),(610,684615316571127832),(611,972894631259168916),(612,118761685827763),(613,869299194305110195),(614,8486358058452854833311),(615,1098978926540275860),(618,7047480494406002516116),(619,7895918115861831000198),(623,8523265057398753271955),(624,9002880402215824334996),(627,139102583685172),(628,70126184003805981636100230),(630,118211594346649),(632,1139548161054572718),(641,15973671110),(647,990910129817165977),(649,990910679573102740),(650,125907840139433),(652,139102718173332),(654,14429716633),(659,8043753311868471050390),(662,14765711573),(664,15369674888),(665,15503401095),(667,16711983319),(669,16980418748),(671,136903627546777),(673,136905574121687),(676,968374537145335967),(681,1044962122311000230),(682,7084207323526202368121),(683,1139547059999326328),(684,69520355926840925008314536),(687,118761551298717),(694,206716307038249),(696,76171477265742666558316664),(700,119861197504711),(701,14942245541958624911366),(708,9224471039422762508469),(709,14429986969),(710,6752301057431852613767),(715,118761551667360),(717,1044962121640239237),(718,1949915),(721,118761551569053),(722,139100905914525),(724,1950091627557322772),(726,15436906723),(728,106115154485383),(729,959370086871089305),(730,574473397201542190603923783812),(731,129756265054383),(732,16980541660),(733,869295345074798742),(734,169876224376840),(736,4612068841989846802452),(739,1139528367697231896),(740,1062977070777794724),(742,103915996954781),(743,2029380558681591226393),(748,1076479072627450006),(751,106115557138606),(752,14496768145),(753,2040039),(754,972894630655205523),(755,1139547059529613432),(757,995412629463040040),(771,15504023750),(775,6936696433976968110220),(780,11363757328497979400217),(781,3394583751266958254100),(782,995397782834733202),(783,463926290647785513),(784,1139538264443338916),(786,127557845958789),(787,549493034300260371),(791,15570821309),(792,1135037963552194764),(799,810733705035423879),(800,1135037413527748780),(802,770030744659466993303550107668),(804,13208765033582005379173),(805,7121298993149788815517),(810,2150098842696874520912291057254404),(815,1581233),(819,130856380981446),(822,116008745582729),(836,959366238378950809),(838,995412629463138356),(847,16712106216),(849,229261395591253),(854,120960977182867),(855,860288146155643045),(858,1117014217918627960),(861,391851654649405478),(863,1745101),(867,134154714497229),(871,106115154485408),(873,14698422455),(875,15369609392),(878,139104060407996),(879,11363577188362718978073),(887,1892571),(888,229254349103124),(890,1787965337157812228),(891,129757942751377),(892,2398324456702026702877),(893,14698422429),(894,1409183),(896,3481897),(897,3514653),(898,3547445),(917,3514649),(918,3547417),(921,3416349),(922,250091696365714678103039680517),(923,139104663568468),(925,3547423),(926,139101174472878),(928,139100905971886),(932,11678351519),(940,31433842382079912250122248),(941,3547433),(943,100617260728470),(946,1819512527466643500),(949,16980025503),(950,15973490865),(954,160950945671151468505186172948),(962,3547447),(964,100617462055062),(969,14429659271),(976,1581228),(993,12953534641),(999,18858303558),(1002,3514709),(1007,106115154387104),(1017,1026900988382969956),(1019,954843394345042004),(1020,864771401797632064),(1021,1134987379439861884),(1022,963850593599782998),(1023,819735405523927094),(1025,3416421),(1026,3481957),(1027,139102651064516),(1031,3481959),(1032,1031443076219551892),(1040,1035908187637710950),(1041,684627416702812184),(1044,227057339220018),(1045,657604719426961424),(1047,15369183365),(1051,544992735691186196),(1056,1130509071734243476),(1059,3121473),(1060,16980418780),(1061,1098981675453816996),(1062,1134992872366907445),(1067,15570952368),(1072,125908578640008),(1086,544994935452770340),(1087,1117012568181407864),(1102,12282380460),(1115,2072825),(1116,711649014467035166),(1129,1878069770868924493),(1132,1035953266741813289),(1133,1116968032187777040),(1134,9150242661430939549736),(1151,887309742174822532),(1161,9150409303414520447096),(1171,1396151622304153631),(1177,981897982156210240),(1190,130857454837965),(1192,1116972980930379896),(1199,981901280825409620),(1205,981902380337037398),(1217,7932964725840985636894),(1221,99517413433477),(1222,104465887043734),(1223,846776247090651269),(1224,6383316631413488566420),(1228,3383639),(1229,3383607),(1230,2287643984012358393864),(1232,3416445),(1233,1949907),(1234,391851652635893780),(1235,423386195876323348),(1236,423386195876323336),(1238,14765236369),(1239,139104060408021),(1241,14430101654),(1242,972894631594729605),(1246,134702322122872),(1248,14563606552),(1250,990909030104211609),(1251,1116981226327506974),(1253,106114684666013),(1254,16980238526),(1255,139102986444981),(1256,2072789),(1258,137454926880940),(1259,16778797215),(1262,16443564239),(1263,100616455315606),(1264,100617260621974),(1265,4464580473187864035348),(1266,3416405),(1267,1040450275608510614),(1274,9261116804849248575636),(1275,689132662241525788),(1278,990910679573176468),(1284,262470492037476332793191841836),(1288,106115624304809),(1289,118210855846020),(1293,20737630312),(1294,1139548159443738805),(1295,2039961),(1296,120411020517526),(1302,3416373),(1306,31435797993682745161973780),(1309,12819292332),(1311,963858841211682880),(1313,3383655),(1314,972895729294295190),(1315,16980312269),(1316,16980287676),(1318,16980476117),(1324,106115624149152),(1325,127558718169257),(1327,106114214838408),(1329,1044961022799683748),(1331,2072814),(1335,1387141674270367780),(1336,100617461948569),(1337,1121496924677243028),(1341,14429659281),(1344,9224471039422762541239),(1347,89464348029142593159110694),(1353,869299193499615293),(1354,15973810349),(1355,2007278),(1358,16845750444),(1361,810733700538114069),(1368,1098977826827509908),(1372,125908578640070),(1373,206716307021865),(1374,134706147893431),(1376,414377897109954580),(1377,3394583733124747919368),(1378,7895855029175781105673),(1380,1396151622304055327),(1381,16980492478),(1383,170427993727014),(1385,6494033124652764766350),(1386,779210706197266572),(1387,118760544739481),(1388,9224471039422963835027),(1392,186926976696405),(1395,972870438983245972),(1396,623995531359238162279860240532),(1397,1302681),(1400,113260906135695),(1403,1531292598487195673),(1404,16712106197),(1405,2040037),(1408,120410953269398),(1410,2040021),(1411,963857191877664901),(1413,972895730301067411),(1414,9150553435095270719608),(1416,16778797239),(1419,465521675725584822268471689356),(1423,109413689344135),(1424,614092010897345138692159750264),(1425,249),(1427,995397782700515474),(1428,972869339471618183),(1430,73752444805181622010978437),(1437,1310873),(1442,106115154460838),(1444,15503909032),(1445,139105000005820),(1446,968361891083763848),(1447,103366241058837),(1448,7969952822025031950489),(1450,972894631259324552),(1452,2048231),(1454,968391031027835033),(1459,9224227821401236897926),(1462,16778125375),(1463,131403921899695),(1465,100617462079638),(1472,106115154485398),(1473,1071970524056510609),(1476,959375034069352613),(1477,16711876789),(1478,127008089636999),(1479,453139858071396603970599354503),(1481,1581215),(1483,1531292598487392285),(1489,1556652),(1490,2048063),(1492,1121499673590669476),(1493,14429634695),(1499,9002835366219214913669),(1501,279256165937225748),(1509,130857722962095),(1512,2072766),(1523,108202698242201285109932073),(1524,4501446939737518915604),(1525,118761685926095),(1526,4464580457792821952520),(1532,13758627997),(1536,9150553421901131186296),(1540,7084252332579876970517),(1541,16980041887),(1542,14429986973),(1545,14765695136),(1549,2072807),(1554,12953510069),(1556,118761685328007),(1559,14295498909),(1562,7969885260331690958997),(1565,106115490046128),(1567,544992731664162836),(1568,544992731664162824),(1569,16980435134),(1572,15571148976),(1573,1892528),(1577,100617462005910),(1578,4464580466589988864008),(1584,1892542),(1586,15503999191),(1588,108312969494662),(1596,2072783),(1600,1031430430090764457),(1601,31133566412661804285370376),(1605,1044962121640239240),(1606,14497095833),(1607,972878135564640391),(1609,16980041909),(1611,8412679160296561352741),(1612,2941239),(1615,19647073881740212246355976),(1616,69519986937908557700579462),(1617,414377897109987353),(1618,15503704239),(1619,14295769245),(1620,959366236432547868),(1621,40546078726349731936860903593536077972),(1622,1044953874564186245),(1624,170982246203442),(1626,16712106200),(1627,118761685704839),(1629,16980287693),(1631,19948751844240868136501252),(1633,127005875388591),(1635,13208724497886757011494),(1636,981886983952621719),(1639,139105000005852),(1643,16711983320),(1644,16711983257),(1645,7969817696441138839687),(1646,972895731106373785),(1649,131404995559591),(1651,118761685434515),(1656,124833028351989302738477094),(1657,73752887527039391577047172),(1662,9039940530147129966760),(1663,104465886789671),(1665,2040052),(1667,106115624304815),(1669,27716673606),(1671,1761440),(1673,118761685704851),(1675,3088695),(1676,1387141674270367764),(1678,13208945174268498165830),(1679,1286297),(1680,14765531293),(1681,9002898420463094104198),(1682,1261037034802487321),(1684,139102516682909),(1686,14765531295),(1691,14765260953),(1695,1802455),(1696,27649843304),(1697,11363649242107862130708),(1699,16980123831),(1700,1802453),(1701,1892563),(1702,127558852821199),(1703,70126147096801536703266948),(1708,1695934),(1714,972883632652992660),(1715,11363577191111095369757),(1717,7822122094977765023765),(1718,968366838886088852),(1719,8818588628805050089668),(1724,106115489988767),(1725,954848886466486293),(1726,981897982155882520),(1727,959366236768223379),(1728,139104194322604),(1731,118210789040281),(1737,2039989),(1740,4464580486930349924377),(1743,8560104494653659848837),(1747,792717656788680840),(1749,990910679573119109),(1750,139104597156028),(1754,207264116547604),(1756,544992733677674549),(1758,4464575970687882534953),(1759,15503728809),(1762,1396172513494884393),(1766,8486358058452854882472),(1770,25300754502),(1773,2150190453584401461496005454520324),(1774,16778715295),(1775,1697913688528707625),(1779,2150098845719447346883892655210500),(1788,1261030437329993735),(1789,995408780232728640),(1799,14765252765),(1805,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756143 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c047818b1ac9 0x322033c2e31312 0x1804249408f89b6 0x4743408b2c826f) (w 0x25ba0bdc17b023b 0x4bc0e3418b98ca 0x11ac1c781b30a82 0x17c413489630d26)) (q (w 0x23dc2fb897f0066 0x17dc4bf85ab0316 0x1fea019c8f70066 0x2712097c13f026a) (w 0x33ca0c5c4f70ae6 0x25bc239802f00ce 0x131c238850f0a26 0x151434b811f0afa))) (q (q (w 0x2ac40338b888377 0x144c34b802f0d12 0x27143408545023e 0xcba017c50f12de) (w 0x170c32041bf85de 0x145c0df86610cc6 0x178437389a306ae 0x47c1b785450c9a)) (q (w 0x62c0dd81c70d2e 0x2ba45b341bf8386 0x248c267833f027a 0x47c4208697037e) (w 0x5da0dfc02f0b02 0x47c10081f502f6 0x2c8c4c485450d2e 0x151464681be82f7)))) (q (q (q (w 0x148a0bdc17b118e 0x85c09d89f501e6 0x348c573806712de 0x25bc5ae84f503a6) (w 0xbc2c0817b00ce 0x15140c581bb038e 0xd82017c697023e 0x19e19f811b0216)) (q (w 0x662079c6150c49 0x90430a80f3090e 0x35b40a0813f025e 0x258c134896f0a7a) (w 0x2b5a079c083005e 0x14f408587fb0912 0x258c134896f0236 0x339a079c0f3005e))) (q (q (w 0x26220bdc539026a 0x258c134896f0a7e 0x5b40f74199805e 0x258c134896f025e) (w 0x4be0cc8b3b005e 0x2d4145817100b1 0x338c2ec82fb15d2 0x19e434089a30dca)) (q (w 0x83409785250a52 0x25bc0798b3b042a 0x19cc017896304d2 0x25bc29c812f0a4a) (w 0x258c59d820104d2 0xbe59d8217005e 0x190202cc2730355 0x373205ac2db09ba))))) (q (q (q (q (w 0x13ac31840f396de 0x6662bd8764825f 0x6ae237807d0949 0x298a0ddc07d1959) (w 0x6fe33e8d4f005a 0x304a0e9c6370ded 0x17ec18341ef840e 0x806162890c83eb)) (q (w 0x242a10ac07d0489 0xa02058cb230162 0xa6c15182458096 0x8fe18f860b047e) (w 0x1a32058c0b10401 0x80629684f5083a 0x1b4404f81a50391 0x11e439d89a109de))) (q (q (w 0x2846ea883d1066 0xfd431481e30d3a 0x198445885f10d4e 0x1db433186e10dce) (w 0x160432683cd112e 0x242c05885650d1a 0x139c4868d491646 0x65a04fc2011206)) (q (w 0x296c32189050c92 0x240c29a83050c2a 0x2c8c48589010036 0x20c452180b10652) (w 0x1e8407889070d3a 0x100c4708b231216 0x69604f80b11202 0x1e842f88a5b0201)))) (q (q (q (w 0x2c8c48580f10162 0x3c40d28d3e81e3 0x6c201890311c2 0x242c058809f1202) (w 0x109c181409f9646 0x27e04f88770162 0x2c62be83cd12d5 0x26bc4b286290581)) (q (w 0x196c6b740f19092 0x40620884450eda 0x259a0d2c57f1825 0x19344b541c983fe) (w 0x15d42c1865d03ff 0x17cc4b28ccf0c66 0x141a100c6b10be2 0x16842a6888301f2))) (q (q (w 0x255c2b285871146 0x20cc4f2859f034a 0x25aa145c2010d3a 0x61c330429598f2) (w 0x25ac32686e7058b 0x18cc5a585750b06 0x1b7216dc6b1199e 0x25ac2c18639058a)) (q (w 0x310c3778647045e 0x27a117c28b12ce 0x1514441428b86b6 0x1604451815d0b42) (w 0x25ac3268304858b 0x6da172c32905c7 0x15dc17241b78206 0x255c0db88a30b0a)))))) (q (q (q (q (q (w 0x1a7441e8705058a 0x27c48b85f30666 0x36fc15687df12ce 0x102c37342ad92de) (w 0x15dc4b5864d07ae 0x40c41b42c58b0a 0xb162b282c51146 0x104444185cf122d)) (q (w 0x19342d086e70a8a 0x2c44b588a3117a 0x255c2be85730b02 0xab42178c97058a) (w 0x1bac49589650b3e 0xa2c34d822f12de 0x8bc4b786eb1256 0x19343b688568163))) (q (q (w 0xd6c143809e855b 0xb966308966858b 0x17ec13e42c5858a 0x259a13ec6470b56) (w 0xfd420a827d1b7a 0x27c1b78283058a 0x8fc21942c586b6 0x23b414b8a59082a)) (q (w 0x22f211fc36f058a 0x1944eb8bed03d2 0xcb43e188650d72 0xf442728114852f) (w 0x15ac2b385db0bba 0x2e5c2838ddb1146 0x1b7c33582270456 0x110c1d489e306b2)))) (q (q (q (w 0x118c44180ff052e 0x20c438289e51486 0x15b42fb883d1066 0x7d404f88ed12ce) (w 0x245c36784110fbe 0x45649e8969047e 0x89c1158ddb198d 0x25a44f183590cd6)) (q (w 0x63a113c5f7127a 0x2a4c113423f985e 0x1c14521823f052e 0x17dc441883d1062) (w 0x27c4b384630ada 0x7d647686cf03ea 0xc9a113cacf122d 0x8fe17f832d158a))) (q (q (w 0x4544ab85450b41 0x25bc375892b0162 0x177c04f4297845e 0x8fc1138443058b) (w 0x20f412e87850eb6 0x23b40fa856d122e 0x259c441811512ae 0x6cc4b541f598c2)) (q (w 0x19340fa83290a2a 0x1b9c08a89570c9e 0x371468b856c822b 0x245c476827d12ce) (w 0x7d43058a5a83eb 0xfd420a84110866 0x24ac0588297022a 0x2c6117896f0dd6))))) (q (q (q (q (w 0x30fc08ac2010391 0x84c45181e101f2 0x72605882171106 0x1940fac30511d9) (w 0x18e44b586511882 0xf7c50e86dd0d66 0x228c0f081cb013e 0x220c10c88650426)) (q (w 0xe8c18b80b1042e 0x7244ab857f0d1e 0x15bc6514115822a 0xbdc124842e8393) (w 0x27c198869706ca 0x28b44cd84af06ea 0x30fc0b187270e4a 0x89e0e489570d36))) (q (q (w 0x89a117c601060d 0x104448b8433086e 0x220c10988a307ea 0x4544b78427147e) (w 0x3102113c0b103c2 0x23b41248065085e 0x63c34b84e106c6 0x7244ab822701ce)) (q (w 0x1a6c21b84150866 0x109c51f888303c2 0x86443282131146 0x63e058811512de) (w 0x1afc373857303fd 0x228c07c89571a92 0x28fc441818f0426 0x27a0e4c0b1084e)))) (q (q (q (w 0x1a425782b71902 0x23b44b28a2d14b6 0x17c42fb85f30e4e 0x228c0f08c3f02c6) (w 0x28fc44181c90426 0x4544b780b1084e 0x1942fb8c4080d3 0x30ea0e4c88311da)) (q (w 0x724194818d06fa 0x21942138a3f03c2 0x1a448b80b10432 0x1b92034c18f05ca) (w 0x160c31c86dd030e 0x24ac375896f0d62 0x1964533418d80d2 0xa540c385750dba))) (q (q (w 0x1bac4b7818d17a2 0x25aa0c6c0691256 0x35640c7c5750b06 0x7261f4821d058e) (w 0x1bac4b7857505c5 0x7fe0c680691256 0x7fc15d864f0609 0x1bac4b781d5031a)) (q (w 0x75604f80691256 0x8040ea81c511d9 0x72445e8c1b12ce 0x24ac375896f013e) (w 0xbac48b41c580d2 0x25bc04f83e9038a 0x716034892b0dd6 0x72663c818f0b71))))))) (q (q (q (q (q (q (w 0x2bc3178615192d 0x306c4b3820105b6 0x1a449586eb12de 0x169445181c50206) (w 0xbac5e8863b0dba 0x1a3c4ab8c79031e 0x24ac375896f0392 0x286c6b340af80d2)) (q (w 0x25bc60d89670402 0xccc034892b0dd6 0x112c45e418f838a 0x228c10681fd1106) (w 0x2c4034892b031e 0x15fc27840b1838a 0x245c05889570d1e 0x1bac4b786b1015e))) (q (q (w 0x7d2057c0691256 0x2c44ab857f01e2 0xac43278d81122e 0x259c0c681c5015e) (w 0x24ac375896f1836 0xbe437340af80d2 0x3c60328c408163 0x6362d585fb01bd)) (q (w 0x133a0c7c25d0551 0xe7415b41c58ce6 0x756420809e8393 0x1a5c0b7816d0239) (w 0x5be19d8654823b 0x7d64b7826912c5 0x7fe19982bf1a85 0x1862100c1e902bd)))) (q (q (q (w 0x33f443c4227845a 0x9f66c9809e847f 0x47c14ac57d13f9 0x181402c42978a9a) (w 0x6ec10f864080b3 0xca430a8665042a 0xa3c2dd41bb9a8e 0x8561b6898d070e)) (q (w 0x190210fc4cb0ab1 0x18042cd428f89b2 0x34fc188858e8577 0x1b9c33d80f2857f) (w 0xaec0dd84111622 0x19413341bb8a6a 0x12f424082be84cf 0x2a8c6b542bf896a))) (q (q (w 0xc8c04e42c7813e 0x127c117849285b7 0x11a4004802d096a 0x23ac2fc895885c7) (w 0xb8c068842f0036 0x8b42d442e58be2 0x23ac4ac883d078e 0xb1c00d869d1142)) (q (w 0xb8c06842ed8696 0xb9405782ed0c12 0x1f402c84e885c7 0x11a425a80090c2a) (w 0x16413282e280b3 0x1666a381bb03ea 0x2fe44080bf1105 0x1ec25281370955))))) (q (q (q (q (w 0x11a425a80090a9a 0x22ec212886280f7 0x2e0209bc01b11d6 0x27c3678207160e) (w 0x6ec03d80bf00b2 0x36ac25c849280b3 0x12d402c85410afa 0x3202cc1bb0012)) (q (w 0x1ee20886d31ab2 0x1ea0ddc0ff1b69 0x228202ccb2300b2 0x199203dc8a30036) (w 0x6c4af42e38c12 0x1b4c6ac82e592d6 0x349404f42ef8822 0x20f41cb88b90e5a))) (q (q (w 0x2142b6821901ae 0x118a17bc82102b6 0x7dc17b8d7d042e 0x114422983b7093a) (w 0x440098237045e 0x150420886d31ab2 0xbbe02c82ef194e 0x11d417bc4530935)) (q (w 0x112217dc14f028e 0x28842bc43038a6a 0xc1629a81471616 0x53c0a589b30021) (w 0xc14181414b8a6a 0x52e02c82ef0296 0x12da177c14f1755 0xbbe29a82ef1a26)))) (q (q (q (w 0x256a14ac5410529 0x8bc183c9670036 0x2d52188c0d5052a 0x12411783070a82) (w 0xc4618884b700aa 0x35411885b102a5 0x165c14a81ef042e 0x7be2a08ca70afa)) (q (w 0x2192118cc25013d 0x4dc45e88ed084a 0x32e19680ca826f 0x1a74075801b00d1) (w 0x174409b872b1076 0x2fc0658a5f01d7 0x524029804f0092 0xbb4057404f827a))) (q (q (w 0x1b5c04f803b0197 0x86419680970d9e 0x17446a381f501d6 0x185416d87a0812f) (w 0x36c06a80bf012e 0x13c25b81330286 0x422027c1ef0622 0x32a04bc61505b6)) (q (w 0x7d45c0809f04ca 0x1b5c01d86d71a8e 0x42419680ea8213 0x12e40278097060e) (w 0x134c25c810081d7 0x2fc10b854d1a6e 0x137c13f40eb81d6 0x11141c384b70646)))))) (q (q (q (q (q (w 0x25c2a68c8f0272 0x32a080c207081e 0x93c068803b0166 0x42419683230f86) (w 0x27c08080bf045e 0x3ac20782070d9e 0x12d46a381f5012e 0xbe455e40b3809e)) (q (w 0x12e41c486c704fe 0x18fc1a384f9012e 0x85c2088b810252 0x15046538597052a) (w 0x52c177804f0166 0xbc447404f80b2 0x25e01f811480b3 0x2202059c1d90025))) (q (q (w 0x15dc00640cb943e 0xbec4f340eb8b0a 0x42616c86408203 0x27a08ac3bb1a31) (w 0x5bc1bc41379716 0x4e61b7809906ea 0x52e054842303b5 0x15946fd8c090a0d)) (q (w 0x44006845482df 0x2ce1a480b283b3 0x57607b85bd02b9 0xf1c0edc1e304b5) (w 0xd2c16388a11176 0x1684106858e83c7 0x7be25e84b50b32 0x51627e81450a49)))) (q (q (q (w 0x92a127c1f10619 0xf7404f424b859e 0x6c607c81b0858f 0x145a176c1051b55) (w 0x662177c66f0cf2 0x16820ccc26104c6 0x343c47642fb8a82 0xc3617d88eb0036)) (q (w 0x1e842f884b30075 0x21d41178251187e 0xc3410981e10766 0x27a01dcb2311ea) (w 0x36e461f82d5169e 0x10cc21c84370cc2 0x356432685f107ea 0x3522128c1e1055a))) (q (q (w 0xec47582510bd6 0x238c1d98875061a 0xee59188f5009e 0x122461483c50b31) (w 0x31e452381f684a3 0x23d437588f70756 0xec47241f79646 0x7de29a81f70077)) (q (w 0x23b201dc6eb0075 0xec47b803f03ee 0x1b8a01dcb2311ea 0x27a0fbc64f1796) (w 0x263404f4117822e 0xc361a1809e855b 0x27a188c4210591 0x91c04f431787ce))))) (q (q (q (q (w 0x8ee11d809e848f 0x27a18cc365013d 0x262c04f432786d2 0xd0e1b3809e866b) (w 0x27a1a4c3db013d 0xdac04f411f823e 0xd8e1b1809e86b7 0x4a21b2c98f013d)) (q (w 0x48404f41298696 0x43e087809e8243 0x27a085c10b013d 0x46c04f41138226) (w 0x49e093809e8237 0x27a1b3c68b013d 0xd2c34c43698d22 0xdb634b809e86d7))) (q (q (w 0x27a1b8c695013d 0xcfc04f42418482 0xd061a0809e867f 0x27a1bec3d5013d) (w 0x92404f42438486 0xe564de809e8493 0x27a1cbc84b013d 0x173404f439b9752)) (q (w 0xe96539809e8747 0x27a1daca71013d 0x2ac404f43b796a2 0xf36574809e878b) (w 0x27a1e7c741013d 0x1e2404f43d59642 0xf6e5b9809e87b3 0x27a1eec34b07e5)))) (q (q (q (w 0x1dac04f43df9926 0xfa64da809e87cf 0x27a1f8c9cf013d 0x32a404f4125824a) (w 0xfde655809e87e7 0x27a201cd9f013d 0x35fc04f44058d12 0x10761a58d4e8817)) (q (w 0x4b203ac075013d 0xb9c04f412d8696 0xbce179809e85cf 0x27a211cc53013d) (w 0xb4c04f435d86ba 0xe2e1c5809e85a7 0x27a1a9c353013d 0x135404f4185830a))) (q (q (w 0x5e00b809e8853 0x27a215c4b1013d 0x16cc04f431b8636 0x8d611a809e885f) (w 0x27a104c209013d 0xb8404f44378b12 0x11162f2809e85c3 0x27a225c5b1013d)) (q (w 0x133c04f40d981b2 0x37e06f809e889f 0x27a22ec34b0c7d 0xbc04f418b8316) (w 0x6fe1a581be805f 0x27a0bfc17f013d 0x19c04f4463976e 0x16602c809e80cf)))))))) (q (q (q (q (q (q (q (w 0x27a0e2c1c5013d 0xd2c2da411d823a 0xa5e14b809e8697 0x25b204fc18d013d) (w 0x16ac0b2418d815e 0x11c6591896c82cb 0xb0411f447380d2 0x221c681867506ce)) (q (w 0x221417488750bc6 0xd04341423f95f6 0xea41ad42c18d72 0x8d2174c6d1044a) (w 0x14d464542358852 0xd041be835a88eb 0x11fe2ae819c86fb 0x127e08183c71775))) (q (q (w 0x24d2014c0290589 0x14bc5f544a98176 0x288429344ab89ea 0x65629a819502a2) (w 0x268440182e90b7d 0x15cc255801285d3 0xb5a256cd490afa 0x12ac008800d08a6)) (q (w 0x35242b9857d095a 0x6ac01944ab89ea 0x2fe2019c5f101ea 0x34744d141ab83fa) (w 0x14d4294852508f2 0x1a041868194895b 0x9a60138268832b 0x12c62be85731265)))) (q (q (q (w 0xcf619e84c9064d 0x12d666e81410389 0x19e41548b6d06f1 0x20f43c2825d05ae) (w 0x34fa154c5f70d3a 0x2794154848102de 0x12ac494869d1066 0x22aa0b7c87b0bee)) (q (w 0x18242e2407b80f6 0x24aa154c4670c6a 0x2bc23842d788e6 0x11ce08b817c88e3) (w 0x213210fca11043d 0x151c43044818b02 0x114a25cc10d0cda 0x1824252849b00e2))) (q (q (w 0x4342a384b908da 0xc3a086c46b0d26 0x16ac0aa8321005a 0x16840608662805b) (w 0x35bc08683eb010a 0x15f4016846b0c12 0xb655c85310366 0x1f401581bf1021)) (q (w 0x1824298802d08d6 0x1cc298402b8956 0xac004845d0696 0x4a2015c609021a) (w 0x144c33e84f9006a 0x11ac349802b0a22 0x1292015c609021a 0x44420e845500e6))))) (q (q (q (q (w 0x11ac34985110246 0xac2c0802b0c12 0x111430482f68057 0xfa2016c46b0056) (w 0xb201ac31b0cfa 0xac01a846b009a 0x13dc0ec402b8c12 0x1504015402d89f2)) (q (w 0xd602a83fa8057 0x13631b82490b91 0x95412e834d12f9 0x30608383ce810b) (w 0xa418a80a9011d 0xe7a014c203058a 0x9241ad408f8d62 0x24409081c08153))) (q (q (w 0x3fc01e81ba820f 0x1bc201ec83d0e0a 0xc2465f410d8206 0x15e432686668223) (w 0x556073835a8247 0x9a42b780f90c35 0x4400684488367 0xeac63c8a470026)) (q (w 0xbb422a41bb8a6a 0xa54363845d09f2 0x1cf41d583d710fe 0x150469483f1019e) (w 0x1ac42f3857f1492 0x2e0ad8b230016 0x2a034c02700d1 0x2202005c1bb012e)))) (q (q (q (w 0x28fc0d240978766 0x1a404b803f1106 0x291c6be4069884e 0x162c29a83ab18f2) (w 0x2934314823e812f 0x10c03485c7111a 0x2e005809700d2 0x31e42ab83e30719)) (q (w 0xcfc21483808087 0x25e20883ca80d3 0x33e48a801b122d 0xa2a0d2c2a30075) (w 0xca401d41bf842e 0x766121803a8383 0x80e085830d064d 0x14f419e8c690939))) (q (q (w 0x2f9a09fc13f026a 0x1d4435423f9932 0xa2e1a083a68487 0xd0a176c803094d) (w 0xea17bc66f0cf6 0x184c01d406f80de 0x1dc44cd8ace861b 0xa7e14f803a861f)) (q (w 0x110218aca590075 0xf6218dcc65090e 0x10cc22143218282 0xe0413583a28653) (w 0xed4460433d867e 0x1bac4464343910e 0x17c401b80f28697 0x22341b386a10dce)))))) (q (q (q (q (q (w 0x1084444833f0036 0xd2c1b68af8806f 0x53444180371102 0x10841568c0b00b2) (w 0xe24058827e806f 0x107c65040b1867e 0x2e3a058c33f0162 0x254446839b0596)) (q (w 0xcfc51d8097062e 0x3564062801081e7 0x2a7415b828b0326 0x14413b83a30186) (w 0x2c407983890096 0x26b2028c86f067e 0x9f444640c38b02 0x220c06188810036))) (q (q (w 0x2144028886f029e 0x21c40f384c503da 0x2c5a061c1e1006e 0xacc18b80950c1e) (w 0x31419f889c818b 0x78402880c305a6 0x21440f3886f098a 0x14601b887103da)) (q (w 0xadc41180db0515 0x9ac062836505ee 0x10a403482ad067a 0x1632034c86f05a6) (w 0xe0451d831d0476 0x144034827100d6 0x21c40f381ed10a2 0xde0f0833f006e)))) (q (q (q (w 0x228c028c1411699 0x1a645088a9000a 0x22ec00280511179 0x17c403481e71186) (w 0x8ec15184050856 0x78419f82b1063a 0x153403a400580fe 0xb840f081e71172)) (q (w 0xed400283d90266 0xe9403d4051806e 0x369a034c2090482 0x1fc25d832b15e2) (w 0x46c173806880d7 0xe04099805100d6 0x1451d832107b2 0xdc17083b5067e))) (q (q (w 0xdfc19e807a800b 0x5cc1d284190282 0x904173807902fe 0x1460f0833f0236) (w 0x1a641581ed1171 0x10a41b3836d00f5 0x5dc29c82ad089e 0x14403481330216)) (q (w 0x14617083b503c2 0x1440f981e710a9 0x1601b83b5000a 0x22f445d801b1189) (w 0x2ca46c385450a9e 0xf6c211827f00ae 0x44624051876a 0x15142a785f51176))))) (q (q (q (q (w 0x22e41798075117e 0x50409e8133117a 0x79c1a1885500a2 0xdc1da81e103e6) (w 0x3152000c0050076 0x2154462805b0616 0x153403a813702fa 0x28ec2fa838104aa)) (q (w 0x22e41798335117e 0x14408b813d0266 0xed419f83431122 0x90c4a840518076) (w 0x23fc08c83ec80d3 0x1ae099813d002a 0x1ac03a811d10c5 0x1ff2035c9f702fa))) (q (q (w 0x1ac00d886500ea 0x4f40a0813700d2 0x7b42a680698266 0x784002800100a2) (w 0x153c03d4051806e 0x5cc08b811f1b0e 0x9fc02580571652 0x402883db0846)) (q (w 0x60f08037000a 0x7ac44884210559 0x2b52002c00103e2 0x15dc2c28011014e) (w 0xab451d89ad012a 0xcfc0ee83ef0162 0xde002800103c2 0x9c419a810f1171)))) (q (q (q (w 0x27841c283d90852 0xcfc0028037055a 0xe5a002c00103d6 0xd4c11d86e50cde) (w 0xcfc19e838104d6 0xcfc26640378842 0x231201bc0370842 0x160445d801b04fa)) (q (w 0x3aa028c8bd0b3e 0x31451d89ad1ab2 0x51c0a788b90242 0x1401b83ef00a2) (w 0xde0f0800103d6 0x15cc11b819f00c5 0x91c1d2807b0afa 0x2c9c0a540518566))) (q (q (w 0x6b403d4063856a 0x18c3a4805107e6 0x50c10280150842 0x93c448814d0292) (w 0x7ac0f88005006e 0xe44000c1e10002 0x332415989d4800b 0xe8c01881b905ee)) (q (w 0xcfc08b8cc30856 0x19dc370403181b2 0x54c02980550bde 0x78432386ef0062) (w 0x118a018c0050002 0x180c33883610806 0x9cc19f82c303be 0xd8a018c0010062))))))) (q (q (q (q (q (q (w 0x107c51d83a31322 0x111c32986e8806f 0x1461fb81bd0cde 0x144029cca50745) (w 0x35406d8235006e 0x3640f0833f0062 0x79c43840318002 0xf0c437403783e2)) (q (w 0x15140344051806e 0x7840f381ed00f6 0xc402880010bc6 0x151403a4055800a) (w 0x7cc00d88551176 0x5c46288bd1172 0x15400bc05103c2 0xc402884910266))) (q (q (w 0x42f1833f06de 0x1ae43744031800a 0x6e4075861d0ca6 0x14e0298091020e) (w 0x13141698851012e 0x7ac0f6888d1046 0x51c00085e303c2 0x5040288037029e)) (q (w 0x14a01bc0050062 0xfbc09080c51476 0x14401b88711172 0xc40a08147029e) (w 0x1600081e1000a 0xc6000839100a1 0x22f400d8c2f1175 0x178c0f588c51692)))) (q (q (q (w 0x400283910716 0x25c630403783c2 0x178c01b888d098a 0xc601881a30002) (w 0x15dc0d089dd088d 0x10ac0c2844f1322 0xf6c1da838b022e 0x5a01bc3d90566)) (q (w 0xdb429c807b03ce 0x714227817701ca 0x12441da85e306de 0x140188037067e) (w 0x22e200bc1e10002 0x46c085801503ce 0x5c377819c80a3 0xf64159803700a2))) (q (q (w 0x1401883b50922 0x60f0833f0002 0x2194435801b10c5 0x23140f5888c800b) (w 0x22ac0f8888c802f 0xde01f87fa8063 0x1ff43fd8451100d 0x185401d4037806e)) (q (w 0x1304181843080a3 0xdc25d84b70ff6 0x14e57b8268806f 0x9a202ac4151a0d) (w 0xb1c0144063893e 0x1a607f8ac08053 0x302035c53504a1 0x72417b40758daa))))) (q (q (q (q (w 0x1fe33d866f078a 0xea048c31f0075 0x8ec01d4097847a 0x2c6306803a814f) (w 0xea060c60b0075 0xcac01d40c38c06 0x356189803a818b 0xea040c0810075)) (q (w 0x1e401d40838106 0x1ce039803a80f3 0xea06cc2410075 0x9b401d40eb84d6) (w 0x41e137803a81e7 0xea08bc2750075 0x1f401d411984e6 0x476138803a80fb))) (q (q (w 0xea099c29b0075 0xa8401d41378532 0xee14e803a8297 0xcba0a9c28304fd) (w 0x14d424d41738506 0x5f629c844882ef 0x5da0bfc1c10295 0x616304845308a2)) (q (w 0x5da0c9c1bf0aa9 0x5de228845300a2 0x67604180510941 0x6720cfc411043d) (w 0x67622884530a8e 0x6862fc802b0fe5 0x20820d1c555006d 0x13c3ff822f091a)))) (q (q (q (w 0x35044cd819d0346 0x10ba0cec19d0342 0x6740c941a3867e 0x5f41724193806e) (w 0x64c25b84c10976 0x5f42a7895082fb 0x5f435289508327 0x5f44a886110326)) (q (w 0x1a7401e887c82fb 0x17d41168b2312a2 0xf60be8823006e 0xf601e81850fe5) (w 0xf4410845718c9 0x115c13c403d82ee 0x12ac3fb41778186 0x7842d0403d807a))) (q (q (w 0xf1c58887ff04b6 0x4a400a82ef01ee 0x208c22880370b46 0x2c144a8401582fa) (w 0x543fc80370dd6 0x6c3fe40158a82 0x5600a87f7007a 0x5401ecb2312a1)) (q (w 0x4a618686a4802b 0xf20c2c5350a49 0x64e18187fd0036 0x6842f981771041) (w 0x6760c987f7007a 0x114423c85410935 0x375402881930fee 0xc0c3fe819d0d3a)))))) (q (q (q (q (q (w 0x86417d41a1807a 0x1bac3fc81930fee 0x2e8a0d6c03d006e 0x22e420b8d790692) (w 0x1f0c0d6882b084a 0xdb422b84550582 0x1cb400a81930fee 0x6840ce869d107a)) (q (w 0x1fe40be88230fe6 0xac01e80370dd6 0x33201bc1930fee 0x12720bec0c50422) (w 0x15944d641938a82 0x14ac24a8524833b 0x17242378c010b92 0x24406a82b68343))) (q (q (w 0x20c02884a281ab 0x6e608c8b44835b 0x11e06680470191 0x3262b9857d1af9) (w 0x3363b8899b0819 0xf3409d81530701 0x6fc19f81a319b6 0x17b209dc36d023e)) (q (w 0x129208bc48b022e 0xa7a0d1c4670c12 0x1a820dec1a50726 0x52a058c6870162) (w 0x52e1c383850d5e 0xd141c380eb056d 0xf20e2c75f1476 0x27844ef8347023a)))) (q (q (q (w 0x52e0a5829e807b 0xf920e4c11d00e6 0x1b145f483371bb6 0x2f4283862d0ace) (w 0x1de452188050faa 0x116c22f87710eee 0x17d41168a3506b2 0x37e205ec2690b4e)) (q (w 0x1e820eec47d0f9e 0x7dc1e741df8c6e 0xda435886391b5a 0x7c66da856c83db) (w 0x149409a8d9910f5 0x63c48a41f389fa 0x25c01d41f792b6 0x82627d84ec812f))) (q (q (w 0x11da10fc0a70865 0x2c043d080490c6e 0x3c0048a130022 0x4740bf40098cae) (w 0x45a007c07300a2 0x69208bc0510c8e 0x3cc02582b7014e 0x1e1452182bc8097)) (q (w 0x3ce55d883d1062 0xa0421980a70265 0x704162819f087e 0x3d601580f482ff) (w 0x87e21f821f06c5 0x154a02ac3dd00a9 0x1132083c0c3020e 0x256a11ac5830aea))))) (q (q (q (q (w 0x6ec057412b8256 0x19c25a4237807e 0x2e00589288477 0x199211ec35f0c41) (w 0x90606086370122 0xd6a086c10d1159 0x18bc1ba833115c2 0xbac5d1890f07ea)) (q (w 0xdc406081d90482 0x1a740198a128487 0x4340f88833035a 0xbc456810312fe) (w 0x20bc3c980368067 0x163c10481bc821b 0x284c2528c6908d2 0x1440d680830912))) (q (q (w 0x826106817b0a6a 0x91e52181410959 0x159437580330255 0x34fc29a817b041a) (w 0x243a019c2371a1e 0xd640ff8771048e 0x169c11683c70206 0x91e0bd810d125a)) (q (w 0x5ac0b68479027d 0xda09fc4ad17ce 0x2e92035c11b00d6 0x204c3c2837903aa) (w 0x834487825d027e 0x91c035892d0b4e 0x5ec0868d0f003e 0x7c123806b096a)))) (q (q (q (w 0x66c4948937125e 0x5ec08682090066 0x8dc69f8d0f0a6a 0x1342378036803f) (w 0xce1758cb71a26 0x71c2bc864d0a05 0x1ae69f85850aee 0x223c0358ca31159)) (q (w 0x343c0f086eb0256 0x7c11b8d3f0aca 0x343c0f0806880d7 0x243a095cd3f0aca) (w 0x2794121816f0066 0x1a7441e88330f0a 0x34fc2b285350c12 0x143432180208067))) (q (q (w 0x1f42528459008a 0x226c07c81f3006e 0x65c6fd84790912 0x78429a8051097e) (w 0x8dc69f85651a1e 0x226a010c92d1252 0x109407c885f0422 0x290c2568983187e)) (q (w 0x15b441e88310e5a 0x24b42d3802102de 0x21ec68781e10066 0x55456040219252) (w 0x1bf45d181950c5e 0x9041b880d105d6 0x17c42fb819b03b2 0x24bc43d812b0042))))))))) (q (q (q (q (q (q (q (q (w 0x159400f806b1252 0x7e6878d3f03c2 0x7c0fa86eb02b1 0x12ac00fc2370d36) (w 0xbd407480aa8043 0x140411b8481045a 0xa3433040339006 0x86c07383250a2e)) (q (w 0xcc02c802f0176 0x200c52188c704be 0x20c417584210e5a 0x15b4491883d1066) (w 0x25fc01080af01e6 0x15042d0897901ea 0x2a5c4d18d590b02 0x71c25f80510c9a))) (q (q (w 0x1afc3758d490ae6 0xbe11b801f0056 0x8b4055862b10f9 0x37144874033878e) (w 0x160449785410276 0x12fc0288d5907ea 0xba2035c02b0962 0x198428b862908b2)) (q (w 0x1a9c050832501ce 0xcfc21b88b50436 0xaf448782eb0842 0x97c019806b10f6) (w 0x20cc41887851486 0x2bc280856d107a 0x66c49b85ad0042 0x1684497892d0b4e)))) (q (q (q (w 0x226c6ac85650a82 0x193454b89a30b02 0x352425884bf00a2 0x8dc00f802b005e) (w 0x861788172803f 0x312c54a80230dc1 0x17ec4a6402f8c02 0x312454a80228067)) (q (w 0x191c01740238c8e 0x7c200fc01f005f 0xc8c4e588990ade 0x1c48d87a10562) (w 0x7c11b8923122a 0x6dc4e5886e800f 0x8dc44788810f86 0x190c0c7406b803e))) (q (q (w 0x192a050c3f50dce 0x12c09940ab8426 0x26c16e86e08097 0x4400680368137) (w 0x704624400d8026 0x95456740118186 0x1dc402d899b0076 0x4e19984af02ba)) (q (w 0x2bc00d8b3b1101 0xb92068c2fb1a1e 0xf4419482db0df6 0x198c3278857003e) (w 0x55c00940e99a1e 0x33c074807b03c6 0x258c02881c1009e 0x6c00f82370d36))))) (q (q (q (q (w 0x4e68780af01a2 0x3461838287019d 0xbec009822f009e 0x2262009c01f1a1e) (w 0x3a649189150006 0xb5400482810265 0x199411787a105b6 0x704331864f10ae)) (q (w 0x6c0f140f380a2 0x3cc05781f5017e 0x13c332862901d2 0x84c11b80510382) (w 0x7c0098217040e 0x342b98d48817f 0x215c3318d6f08ca 0x150411780510382))) (q (q (w 0x2fe00f80bf0956 0x2fc0098217000d 0x1e00f804f045e 0x1ac074c25d061d) (w 0x4c00f8217110e 0x3d62f88c3e80d7 0x16b434180dd02a1 0x1adc27d8a2106d6)) (q (w 0x1994004858f0c6e 0x35ec07a82db152a 0xacc191800700d6 0x14d43d082bf0b32) (w 0x154117820703c2 0x1a6c05f8217009e 0x8dc00f80130426 0x7c117804f01a2)))) (q (q (q (w 0xa244594007817e 0x187c442400990f2 0x72c4534055910e 0x23640048055050e) (w 0x1c117802b009e 0x81c10981e1017e 0x1e00f8013042e 0x272c10f840902fd)) (q (w 0x44331864f058a 0x1c0df80510382 0x1942034009803e 0x245411c885d1236) (w 0x2846ef401390f2 0x1ae2fb80558ada 0x84c10c8013110e 0x14d418d8d0f03c2))) (q (q (w 0x1c0df8009009e 0x38c61f40a1803e 0x864009806b12b6 0xc6c68781e10426) (w 0x6fc004804f0a6a 0x4e050801f000e 0x12cc3d0406b8be2 0x14d418d801311b2)) (q (w 0x4e035801f0012 0x20f432187850521 0x9742fb856d03ee 0x33c00d822f12b6) (w 0x240278013015e 0x12c0bf4009803e 0x119432082b3014e 0x1504008864f1ade)))))) (q (q (q (q (q (w 0x70433286630056 0x8dc00484ab00a2 0x2172009c01f000e 0x1c0df887901e2) (w 0x13c10c81e10026 0x2417d8055003e 0x3246a4404b8026 0x19ec04d404f8c9a)) (q (w 0x4241f482d50632 0x352435f89a3051e 0x864109836d0a82 0x8dc330802b05f6) (w 0x1db4004801f000e 0x1b9c2198a95003e 0x2400381bf009e 0x12c4344007803e))) (q (q (w 0x23640038c4100ca 0x7c10c81e10026 0x8bc00482fb0056 0x1e400a4007803e) (w 0xb540d2400980de 0xd1c0044013859e 0x4740a784228013 0x7e523800c802b)) (q (w 0x16e4025cc790469 0x156164800c809f 0x8242d0406b9ab2 0x12e69f804b0a6a) (w 0x3204dc23b1b0d 0x14d42c285770246 0x83423940a19a7e 0x4da057c54d0106)))) (q (q (q (w 0x6f205fc37f030e 0xb1202bc29f00ae 0x167400640c98416 0x5da067cc7903da) (w 0x41c6a682b70166 0x7641b8838f02ca 0x45c06185ab013e 0x2ce19f81b8813f)) (q (w 0x1ba41c482f902a5 0xc5c0544035806a 0x19e401a40a986e2 0x26a01ac5250a52) (w 0xcec414409b8a72 0x31e41d5801e81a3 0x3760bd810c803f 0x14ec067864f079d))) (q (q (w 0x38e31b82e2819f 0x191c37780330019 0x3c62b28d3e8067 0x199204bc07d012d) (w 0x80207ac60903be 0x12ac07940f980ca 0x31a425240f3926a 0x14401b807d034a)) (q (w 0x51c16d8214820f 0x3cc0078107060a 0x14d40288d0f0426 0x3e49a80430382) (w 0x6da079c1fb1155 0xc8c07a410d81d2 0x43449082eb01eb 0x10c4c4804112fa))))) (q (q (q (q (w 0x24d42558961001e 0x86407c886a821b 0x18643bc872b1a1e 0x22ac0868977045a) (w 0x231400780431312 0x258407f893508c2 0x24d4606888d0956 0x23140668114801f)) (q (w 0x90417586fd1242 0x258407f81bb1312 0x336007888d0956 0x514083c091020d) (w 0x103446283ad0e92 0x248408a87711336 0x16640cb84891312 0x6ec0288535019a))) (q (q (w 0x2234255896101fe 0x344c083410d801e 0x65c244810d05d6 0x14d402880cd0b32) (w 0x3a408a40cd8956 0x12ac4b080ff001e 0x6ec4c480cd111a 0x92a074c04112fa)) (q (w 0x344c071803708de 0x3a449082eb196e 0x31a074c5350c12 0x2dc02d8107864a) (w 0x29140a6815f0436 0x6d41588153010e 0x1cac38182eb196e 0x2b40ff87791242)))) (q (q (q (w 0x3a418d897712fa 0xee40dd8d0f057e 0x14d407888ab0062 0x2234255896101fe) (w 0x2840078427019a 0x22c0448256801f 0xfd43408034810f 0x24843ba814109da)) (q (w 0x78418581ff045a 0x21ac49a89770776 0x162c06e89891a1e 0x25f400f8a7b0096) (w 0x2584081800f0a7a 0x254200fc8ab0956 0x7c0ba85330576 0x147200fc00f0a7a))) (q (q (w 0x3e007801f041a 0x129200fc57d0019 0x9140d240358102 0x120c007404b8266) (w 0x22607b81da801f 0x22aa045c0431269 0xdec07940cd84ca 0x26244e382fb12c2)) (q (w 0x25b44908333007e 0x3a60e18935001e 0x3c6196826710d5 0x2f4396897705c6) (w 0xc1e387d70c52 0x26244c0894f00a6 0x3c4b680ff0086 0xf4c43f40f3911a))))))) (q (q (q (q (q (q (w 0x2f44bb86090dae 0x253c22180ab0752 0x2ae007896d1302 0x103c18a80f30199) (w 0x1992086c2fb12c2 0x1f5c314872d01e2 0x10c4c480530006 0x334446800f12da)) (q (w 0x2584086897d0c02 0x103c4e3831505f6 0xe49a81c301d2 0x3482044c3c70111) (w 0x70442b80cd803a 0xaaa074c93500a2 0x258407f80e90c3e 0x253c04488ab194e))) (q (q (w 0x25b400188c51302 0x10c4c4888d001e 0xb643d04089926a 0x1440e08665033e) (w 0x224490893501d3 0x89c4bb40f192fa 0x2584393802b145a 0x231444680f31a4a)) (q (w 0x24d402189890006 0x2aa001c0f112fa 0x3fc20886d30cbe 0x22ac653821312c2) (w 0x22449080f10006 0x8bc49a888d12fa 0x6ac0354003926a 0x27442f340898842)))) (q (q (q (w 0x12fa078c00f0157 0x25dc35a830100a2 0x14c4b0802b1a92 0x25b40b4872713ca) (w 0x223407b8003001e 0x244009866480a7 0x2312009c2eb00a2 0x150439580d70952)) (q (w 0x2f405689610ef2 0x312c071897d12ee 0x4c032886b064a 0x2484175805300b6) (w 0x25b44c0894f04b6 0xc1dc8427001e 0xc4078888d01ee 0x2622029c0031156))) (q (q (w 0x1ab446e40ab8156 0x27403e801d10fe 0x4c1208091097e 0xa9a04ec2eb00a2) (w 0x181c4b0897d03ba 0x8b411589770056 0xd542908479013a 0x1c9451689e51332)) (q (w 0x5a412989210e4e 0x1af4446896d04b6 0x3c02980ab0776 0x16046a440bd8006) (w 0x21ac0ce806881e3 0x2f4490809d00ca 0x2ac1dd86bd04b6 0x258444680ff0006))))) (q (q (q (q (w 0x1a6007805301e2 0x224490842d1775 0x3c05583bb002e 0x3c44b080ff0006) (w 0xe034888d00a6 0x52a01ac0510069 0x30c08c83850012 0x16b454082b68013)) (q (w 0xb4327884901a6 0x310c4e68acb02c2 0x582016ccbb0d62 0x1cdc016808f18f2) (w 0xecc001402d8a02 0x8342af4053926a 0x23e575800280d3 0x11401d84eb034d))) (q (q (w 0x29bc01f82ff044a 0x1dfc51683b90df2 0x834617403b881a 0x6b4015803b1156) (w 0x15340288083094a 0x14c04788c50006 0xee007896d1242 0x18c455820d0b41)) (q (w 0x23141fe803b12c2 0x2484029854d011e 0xee001800f12da 0x7140e480910791) (w 0x14401d800f0012 0x26001854d035a 0x4641bf8d590925 0x244c09e8039053e)))) (q (q (q (w 0x14425281ad0012 0x3c01d854d0106 0x11c05b40098006 0x179a01cc09515a6) (w 0x15142f0402d805a 0x11e04589888077 0x1c0c1bb80870369 0x1de4200899b01de)) (q (w 0x15bc0db80630ee2 0xbec1e389610206 0x24d410b80431312 0x253c49083330df2) (w 0xc007896d1302 0x124a021c1e50012 0x7bc09684a30066 0xce2a6802b0c12))) (q (q (w 0xfd43808cff150d 0x12943ba87770be2 0x25dc111822d015a 0x24073816b0066) (w 0x22ac10b89350772 0x15342cc800f005a 0xb443eb40338006 0x11642ad850b0dca)) (q (w 0x2584252858f0206 0xee401586090346 0x15342cc85651156 0x116417640538006) (w 0x10d4177897d0f2e 0xfd437085f10c02 0x1ad46ac864d097e 0x104a031c9770b32)))))) (q (q (q (q (q (w 0x25f4321847b0bea 0x1c0c63086e7011a 0x1de41fa83ff1486 0x40c05687750ee2) (w 0x25dc116806312c2 0x26044a7803300a6 0xb41dc81e512da 0x85c49a830b0086)) (q (w 0x22ac57588c50012 0x15342cc8565001e 0x352c0a9400f8006 0x5c41a3838501ca) (w 0x3c03880b902da 0x166415882b308fe 0xc2c021854d05d6 0x23140048217126a))) (q (q (w 0x2cec455800315d6 0xc2a682a50006 0x4a2001c0031a3e 0x22dc4b740098a96) (w 0xf40a18036801f 0xa016c03d0292 0x19dc31040039646 0x9c0054033999e)) (q (w 0xf610885a08017 0xa021c0eb0701 0x30411e4003800e 0x18e13d803680a7) (w 0x7a038c1c10cc5 0xac6a484bf0ae6 0x3564006401f80a2 0x21e18884210d7e)))) (q (q (q (w 0x11d2011c02316b1 0x33a045c0c30106 0x304019408d8006 0x2232019c00303b2) (w 0x266c678408f800e 0xdc03c81bc812b 0x37c33f80a8813b 0x33c4c440ab8006)) (q (w 0x2e633e81a0815b 0x152056c0030159 0xaa406f821d03ae 0x1b8202ac00306e2) (w 0x9a400740bd8c9a 0x1b403b8036801f 0xac66c888080ef 0x34e0038960819f))) (q (q (w 0xc62067c02b019e 0xc19340df8006 0x3ae001834881cb 0xd8a077c00306b5) (w 0xc08540f38006 0x3fe001811281ef 0x49a081c0030235 0xc1b4410b8006)) (q (w 0x44e001836c821b 0xcfa08ac00306e1 0xc1a041178006 0x46e00182488233) (w 0xe5a091c0030729 0xc1d141278006 0x4ae00182c48253 0xf52096c003076d))))) (q (q (q (q (w 0xc0ea413d8006 0x50600183e6827f 0xfa20a1c0030461 0xc09241478006) (w 0x526001840a824b 0x108a0a5c00305e5 0xc1ae414d8006 0x5460018352829f)) (q (w 0x112a0aac00307bd 0xc03341578006 0x166001805880cf 0x62a0aec003052d) (w 0xc08741618006 0x47e001811e821f 0x4820b2c003058d 0xc01441218006))) (q (q (w 0x5a6001837c8053 0x13203ac00300e9 0xc0ec404d8006 0x1fe001807e82d7) (w 0x3620b7c0030515 0xc00040d98006 0x5c600183d88003 0x80a053c003014d)) (q (w 0xc0f641738006 0x2be00180ae82eb 0x4ea064c0030191 0xc00a413b8006) (w 0x2ce00180b2802b 0x26a054c0030151 0xc04f409b8006 0x27e29b808e8007)))) (q (q (q (w 0x1b9202cc08d00b1 0x46406f8399073a 0x27403781a501aa 0x5ac2e8811502e6) (w 0x150c047406f8182 0x23603780c1022a 0x220c00d80b11119 0x1be067806f011a)) (q (w 0xf040f3834f0869 0x266c3ca8d1f00f6 0x2bac46283fd1592 0x974015854d19ae) (w 0x16403780dd000e 0x16466c815880b3 0x16601583b301ba 0x335c446406f813e))) (q (q (w 0x220c00d89c10036 0x166067805900de 0x1644be85fb0045 0x23a037c00719b2) (w 0x16403788870bc6 0x14c03a823480b3 0xce060816b0066 0x14dc01980071311)) (q (w 0xac56089608067 0x28c018856f0a6e 0x1c4b080a11156 0x14dc02c815b0056) (w 0x48401b40338066 0x14dc00380ac80a7 0x46c31b80b880df 0x15630486fd00aa)))))))) (q (q (q (q (q (q (w 0x60c0c0805f1bcd 0x6bc0af84350032 0x1ccc3958795036a 0x37143bf87831336) (w 0xf0402a88c507fa 0x22ac05180310aca 0x1040508d3f12fa 0x2604015896102b6)) (q (w 0x5c64f40198a6e 0x62018c15b118a 0x264019806f000e 0x22dc2f3401980b2) (w 0x2b02019c02b03ea 0x10613081990762 0x10d202fc3ad02a1 0x1cac3ca81670222))) (q (q (w 0x1e0c4cd80fd01da 0x1aac1ba8ac10332 0xff433486c30d82 0xc24002406f84c6) (w 0x1e744d68a09086a 0x15942b586cd0442 0x2b042eb87250e56 0x6cc03d89a502c6)) (q (w 0xd4415b407584c2 0x2b22046c24101aa 0x19142c8859300ea 0x2340b480e7134e) (w 0x17c462801707fa 0x6cc120897d00f6 0x25844c0896d0006 0xac08a85af1646)))) (q (q (q (w 0xe0b5803302b6 0x3564462801d1c1d 0x141203ac3f507fa 0x17c70d8031004a) (w 0x3f407680ab0dea 0x1dfc32289e501ce 0xde423c847b08fa 0x25f403d80750d76)) (q (w 0x25b404280230366 0xac2d789611302 0x1a7c30480030066 0x6400381150c12) (w 0x4ca001c0590132 0x704038804b05f2 0x10f401482048033 0x24d407a87a0804b))) (q (q (w 0xc29b8029800e 0x15940d880048067 0x562025c02500f6 0x4c2038c02b15f6) (w 0x334042c07b0146 0x34b2046c96102b6 0x234462805f0096 0x258407a84331ab2)) (q (w 0x16400380711646 0xc16b800b03ea 0x2482001c02b0066 0xe001800715f6) (w 0x2e0fa800f0bcd 0x664020847b1349 0x56c042400f84d2 0x74c10d40338016))))) (q (q (q (q (w 0x26c05086091a1e 0x28a020c00305d6 0xc08b80e70152 0x109c02a80408097) (w 0x34a020cafb000e 0xb3407140558056 0x244c0b8811b024e 0x15400d888d0296)) (q (w 0xc0208471022a 0xbac001401b95f6 0x13416f80ba8083 0x1c30480410096) (w 0x6c0ad802b01a6 0x19dc154401b95f6 0x2314210806b1bba 0x6c0018115000e))) (q (q (w 0xe57d802915f6 0x6e07f810b006d 0x44c08580d901c9 0x40c50984a28053) (w 0x144041817901ee 0x36401b402b8a7a 0x12e08780528083 0x148c23c823f06f1)) (q (w 0x121401b404d84ba 0x156097800c80a7 0x10202cc00712ed 0xac2448057026a) (w 0x14e40d680510106 0x19f4031402b8116 0x166c24381011616 0x16da020c5350c02)))) (q (q (q (w 0xc095843b0212 0x57402a81ac80af 0xc2a0805102c2 0x166001805880ab) (w 0x5d4006814f0741 0x16b4213810d18f2 0xc4b689890ba2 0xfc00389890282)) (q (w 0x25b201fc0071312 0xae003888d0056 0x25b202fc4ab12d9 0x31a031c0070142) (w 0x11433282fd016a 0x86c0408035018a 0x25a01ac00300a2 0xeb450980910502))) (q (q (w 0x122401a81450dfa 0x1442cc81971a1e 0x17c03180030a6a 0xfc35e85d1084e) (w 0x1c4b6802b02b6 0xfc35e80548057 0x17201ac007111a 0x6b4252847908b2)) (q (w 0x1534455856f00a2 0x20c01a80d3015e 0x1c446802b007e 0xfc35e801e806b) (w 0x1aec3138060803f 0xff40e189810062 0x17541198372808b 0x1e5c68580d11006)))))) (q (q (q (q (q (w 0x169c18484350f2a 0xce4658892680ab 0x11402a805d801e 0x159c360856b0d92) (w 0xff40f585a70d9a 0x27941de40459302 0x1aec3bf805b08f2 0xff40e18ac90062)) (q (w 0xebc1df800e8063 0x1b444238434801f 0x3c02e862d0612 0x169c022803100de) (w 0x34c02883fd03d6 0x26044908035003e 0x1c04c8059007e 0x2d4332400f8056))) (q (q (w 0x21ac46d80c502fa 0x22ac35e8051001e 0xac00f80d30366 0xc0038035007e) (w 0xc0288570801f 0x22ac00788c503fa 0x1af400f80d30366 0xac0038035007e)) (q (w 0xdc09f8ad8801f 0x45c20f8042803f 0x44c00d801e8057 0x29c05f8126803f) (w 0xe141c080491476 0xa4092801f023a 0x7e01581170226 0xa6025812901e5)))) (q (q (q (w 0x2c3401b84fd0309 0x3c003818d002a 0xc603e8012802b 0x7e200ac00f002a) (w 0x47401b80f70106 0x4a01ac913029a 0x1c446803500f2 0x4740144035801e)) (q (w 0x45c0b88385014e 0x35409b403f8056 0xe0420d8a3b014e 0x3c08b811d00e6) (w 0x28ec0b782b68087 0xa403f80db014e 0xfc02184d7006e 0x56c28d802b0252))) (q (q (w 0xd4003800f005a 0x16c0094029802a 0x22ac051856f1586 0x56c13480010052) (w 0x1c00f80d3006a 0x109c2e885ad001e 0x3c0188003002a 0x25f40618022801f)) (q (w 0x3e0048007001e 0x6421f80a70865 0x440e080510192 0x460078007126a) (w 0x24d400880b301d1 0x26004800f000e 0x13ba007c0cb01a5 0x190424b86610042))))) (q (q (q (q (w 0x12fc4d18357025a 0xec5758d590c9a 0x5840ae800d0766 0x47c28c80030012) (w 0x44300813a8023 0x5740068519097e 0x47c2a6816100d2 0x23a006c0030012)) (q (w 0x44c0068541196a 0xc2c0d4400d801e 0x50c49a400f8012 0x51c0294011960a) (w 0x7344d184ef0292 0x356432681cf03a2 0x2c142a08d490d6a 0x2f435a401385f6))) (q (q (w 0x56582813f1a92 0x1b43928b8d0509 0x54073801b0176 0x4c462821b07fa) (w 0xbec07880071242 0x1504006815b160a 0x3ca009c009084e 0x10cc21c866105aa)) (q (w 0x1ad46ac864d00ae 0xbec58282951a92 0x266c1578094802b 0x5407380f90e4a) (w 0x25f443585f504ba 0x24d435e822f0432 0x24844bb89c7008e 0x4c58282fb000e)))) (w 0x4e0018009001a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12281454625),(1,229),(2,1117010369560313872),(3,121),(4,40),(5,963886876812312661),(6,688152),(7,468410097924775953),(8,117110270263360),(9,14295679060),(11,9150296712871999447073),(13,14295408774),(14,1117014217448464504),(18,106115624067217),(19,16979255381),(23,231),(25,614082944839020113781934252057),(27,9798992004),(28,510084495341885865300120019089),(30,14496800913),(32,15503909047),(38,4381532852078096441550818010128425),(39,16980541655),(44,2031716),(51,109413689139349),(58,9150292191676495028279),(59,9799082121),(61,1117010369560412188),(67,14295687327),(68,12282224797),(71,16644243480),(74,15237506058024617697318),(77,14429905049),(80,1761437),(81,9150287705672744869909),(82,869298092913451057),(105,16644735060),(107,14496817297),(112,130857454526647),(117,12953559213),(119,1098981675118133396),(120,1745053),(124,10330361345906179211281),(125,3837386685926659776553),(130,1126026365042745478),(131,779202459658715272),(137,2007253),(139,1499315),(145,16442687608),(156,93695662009130803884531716),(158,74962403673992324487102584),(159,138001595465876),(166,12282282134),(169,1035923583015108649),(170,2072759),(171,12953510023),(178,12953559197),(196,3467936037169292050687899400701112638022869017),(198,16644751446),(200,1052281676603528315020660416529),(201,117111277518984),(216,414377896908627985),(217,391859901187727385),(263,869299194304897169),(273,125359158239381),(279,1892545),(294,779210707002597512),(308,8322211925),(351,138552895201436),(373,1499308),(381,1745056),(397,15503917271),(404,869298093988085920),(449,12953510038),(473,1581209),(496,13208945173718607781929),(530,1261030437732687889),(560,14429986975),(583,14497095837),(607,138554036224207),(641,15973671110),(676,968374537145335967),(736,4612068841989846802452),(752,14496768145),(755,1139547059529613432),(849,229261395591253),(858,1117014217918627960),(917,3514649),(922,250091696365714678103039680517),(940,31433842382079912250122248),(1031,3481959),(1102,12282380460),(1129,1878069770868924493),(1229,3383607),(1230,2287643984012358393864),(1233,1949907),(1236,423386195876323336),(1238,14765236369),(1284,262470492037476332793191841836),(1341,14429659281),(1380,1396151622304055327),(1397,1302681),(1410,2040021),(1416,16778797239),(1423,109413689344135),(1425,249),(1437,1310873),(1473,1071970524056510609),(1481,1581215),(1562,7969885260331690958997),(1584,1892542),(1601,31133566412661804285370376),(1627,118761685704839),(1645,7969817696441138839687),(1671,1761440),(1673,118761685704851),(1679,1286297),(1700,1802453),(1762,1396172513494884393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2756143 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x198416a82d901dd 0xbac35a83250c9a 0x2c1408b81131a92 0xc1118d48802b) (w 0x6458f81928033 0x1c00a801b00da 0xbec07880870436 0x4c08b800d02b6)) (q (w 0x1c008400d884e 0x34a006c013001a 0x1404006c00d1646 0x24c03b81068023) (w 0x54c2a4821b016e 0xbac15f82b11a1e 0x45c0aa80410142 0x32dc68980370136))) (q (q (w 0x12fa009c0090a6a 0x7412680158932 0x84400389ad05d6 0x38200cc003007a) (w 0x6e63086470c02 0x7e00880330019 0x1c4c48123009d 0x8e32180948043)) (q (w 0x10d402687951346 0x21ac462830b07fa 0x343c0f08a7b15d6 0x9744bb85a70bea) (w 0x1c29a831b12fa 0xf82014c0030012 0x1343c089a3101e 0x169c2fa83fd1592)))) (q (q (q (w 0x140a015c00904ba 0xa4c23c87550046 0x21ac032830b1906 0x223401588c501ae) (w 0x25f42fa825d0052 0x8418d89210782 0x14d44bb89350026 0x2400380a11156)) (q (w 0x8a40c840138006 0x1e6c4cd81390c5a 0xc2c39a84350f2a 0x34004856f0782) (w 0x842f080048043 0x231403d83fd03ce 0x26042a68aeb1a3e 0x1c490800b12ee))) (q (q (w 0x86001800d0022 0x3ec6e2847b0311 0x5c004800d0bea 0x743218b83118a) (w 0x1440789ad0bb6 0x11e41bc800f0f02 0x17d42d380fb04ba 0x253c4c0802f12fa)) (q (w 0x6cc03d80750016 0x24844bb818d111a 0x240088021000e 0x4c49a8003001a) (w 0x88c61a4017800e 0x127200ec00300ce 0x10d40b687970d46 0x4140a983f5029a))))) (q (q (q (q (w 0x7409f8cdb0dca 0x166415880050616 0x45c59d82eb0bc2 0xf0400b801b0002) (w 0x347c03d856f126a 0x3400380130016 0x762a680110012 0x28241d783f90869)) (q (w 0x164c2c888d30f3a 0x26a412c87270e56 0x194185800f084a 0xbac00c82b9000a) (w 0x179c005894f1302 0x6c4be85f50002 0x1c04488c512ee 0x44004800d031a))) (q (q (w 0x28c2e0400f8006 0x74446800f00f6 0x5c00080130016 0x440068007126a) (w 0x268c1fa804c8003 0x2005c0090dce 0x3e1d980019646 0x21ac04a872501f1)) (q (w 0x231400582190c86 0x2842308d0f0146 0x974047896d0a6a 0x1c02c85a70bea) (w 0x3400080091646 0x123c000400b801e 0x93400a80388027 0xcb41078329082a)))) (q (q (q (w 0x400181650426 0x1d64052899c8007 0xc002806503d2 0x1642fa825d118a) (w 0x23c00580270a36 0x1c00981650426 0x4400480011646 0x45c9800d001e)) (q (w 0x105c01280048007 0x7c2b788c50362 0x146c134800300f6 0x2c8c04780070016) (w 0x3c00680110002 0x1c117897c8007 0xe0008b230006 0x227433780eb0279))) (q (w 0x55c1c181171622 0xc00080071242 0x1646 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h28 h36 h41 h44 h58 h59 h64 h81 h92 h100 h111 h112 h120 h123 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3775,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u112 Z810 112),Z1565,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u100 Z186 100),Z3929,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z988 u81 81),(R u100 Z1796 100),(R u121 Z2944 121)⟩,⟨⟨Z477,Z4039,Z477,Z477⟩,Z1187,Z2117,Z3331⟩,⟨⟨Z619,Z4156,Z619,Z619⟩,(R (R Z1389 u92 92) u123 123),(R u112 Z2368 112),Z3577⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3822,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 (R u1 Z847 1) 21),(R u127 Z1598 127),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z317,Z3950,Z317,Z317⟩,(R Z1040 u92 92),(R u100 Z1868 100),(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨Z502,Z4062,Z502,Z502⟩,Z1222,(R (R (R (R Z2194 u11 11) u41 41) u44 44) u59 59),Z3415⟩,⟨(R Z670 u69 69),(R u85 Z1488 85),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,Z923,(R (R Z1655 u92 92) u128 128),Z2804⟩,⟨⟨Z396,Z3974,Z396,Z396⟩,(R u21 Z1081 21),(R u101 Z1898 101),(R u64 Z3161 64)⟩,⟨⟨Z548,Z4087,Z548,Z548⟩,(R u121 Z1268 121),(R u112 (R u100 Z2260 100) 112),Z3475⟩,⟨Z723,Z1516,(R Z2567 u58 58),Z3668⟩⟩,⟨⟨⟨Z152,Z3905,Z152,Z152⟩,Z954,(R Z1734 u36 36),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4017,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1130 21),(R u37 Z1960 37),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨⟨(R (R Z587 u11 11) u44 44),Z4121,(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,Z1334,(R u101 Z2322 101),Z3521⟩,⟨Z777,Z1540,(R Z2620 u59 59),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R u65 Z19 65),(R u65 Z19 65)⟩,Z814,Z1582,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z258,Z3934,Z258,Z258⟩,Z995,(R u100 Z1800 100),(R u121 Z2975 121)⟩,⟨⟨Z486,Z4044,Z486,Z486⟩,Z1196,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3351⟩,⟨⟨(R Z643 u5 5),Z4165,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1393 u123 123),Z2372,Z3602⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,Z896,(R u64 Z1610 64),Z2753⟩,⟨⟨Z334,Z3955,Z334,Z334⟩,(R u21 Z1050 21),(R u37 Z1875 37),(R u57 Z3111 57)⟩,⟨⟨Z506,Z4068,Z506,Z506⟩,(R u120 Z1226 120),(R (R Z2221 u111 111) u123 123),Z3436⟩,⟨Z683,Z1500,Z2511,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,Z927,Z1659,(R u120 Z2838 120)⟩,⟨⟨(R Z403 u104 104),Z3981,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1102,(R u37 Z1910 37),(R u64 Z3172 64)⟩,⟨⟨Z555,Z4091,Z555,Z555⟩,(R u121 Z1280 121),Z2265,Z3493⟩,⟨(R Z745 u11 11),Z1520,Z2590,Z3692⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3911,(R Z164 u36 36),(R Z164 u36 36)⟩,Z962,(R u100 Z1751 100),(R u57 Z2925 57)⟩,⟨⟨Z460,Z4021,Z460,Z460⟩,(R u21 Z1142 21),(R u37 Z1973 37),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4127,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R Z1338 u92 92),Z2336,Z3545⟩,⟨Z782,Z1544,(R Z2642 u123 123),Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3791,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u112 Z818 112),(R u127 Z1586 127),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z284,Z3940,Z284,Z284⟩,(R Z1013 u28 28),Z1811,(R u121 Z2979 121)⟩,⟨⟨Z492,Z4051,Z492,Z492⟩,Z1214,Z2164,Z3375⟩,⟨Z651,(R u21 Z1458 21),Z2395,Z3612⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R u65 Z67 65),(R u65 Z67 65)⟩,Z901,(R u64 Z1622 64),(R Z2777 u56 56)⟩,⟨⟨Z344,Z3964,Z344,Z344⟩,(R u85 Z1060 85),(R u37 Z1885 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z539,Z4073,Z539,Z539⟩,Z1235,Z2252,Z3449⟩,⟨Z695,Z1506,Z2547,Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3895,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z932 u81 81),(R u101 (R u65 Z1692 65) 101),(R u120 Z2842 120)⟩,⟨⟨(R u1 Z414 1),Z3990,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1107 85),Z1931,(R Z3183 u58 58)⟩,⟨⟨Z559,Z4098,Z559,Z559⟩,Z1305,Z2276,Z3501⟩,⟨Z758,Z1529,Z2594,Z3710⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3919,(R u100 Z176 100),(R u100 Z176 100)⟩,Z970,Z1755,(R u121 Z2932 121)⟩,⟨⟨Z466,Z4027,Z466,Z466⟩,(R u85 Z1158 85),(R (R (R Z2032 u36 36) u48 48) u56 56),Z3318⟩,⟨⟨Z602,Z4141,Z602,Z602⟩,Z1352,(R Z2353 u48 48),Z3563⟩,⟨Z789,Z1550,Z2647,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u112 Z823 112),Z1591,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z290,Z3945,Z290,Z290⟩,(R Z1036 u92 92),(R u100 Z1864 100),Z2998⟩,⟨⟨Z498,Z4057,Z498,Z498⟩,(R u120 Z1218 120),Z2169,Z3401⟩,⟨(R Z665 u69 69),(R u85 Z1475 85),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3616⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R u65 Z71 65),(R u65 Z71 65)⟩,Z908,Z1640,(R u120 Z2793 120)⟩,⟨⟨Z370,Z3968,Z370,Z370⟩,Z1076,(R u101 Z1892 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z544,Z4081,Z544,Z544⟩,(R u57 Z1248 57),(R u112 Z2256 112),Z3458⟩,⟨Z718,Z1512,(R Z2562 u58 58),Z3661⟩⟩,⟨⟨⟨Z139,Z3900,Z139,Z139⟩,Z943,Z1712,(R u120 Z2889 120)⟩,⟨⟨(R u65 Z441 65),Z4003,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1111 85),(R u101 Z1939 101),(R Z3206 u128 128)⟩,⟨⟨Z564,Z4116,Z564,Z564⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2291 37),Z3512⟩,⟨Z771,Z1536,(R Z2615 u59 59),Z3716⟩⟩,⟨⟨⟨Z181,Z3924,Z181,Z181⟩,Z980,Z1765,(R u121 Z2940 121)⟩,⟨⟨Z472,Z4034,Z472,Z472⟩,(R u85 Z1168 85),(R u121 Z2100 121),Z3323⟩,⟨⟨(R Z615 u92 92),Z4146,(R Z615 u92 92),(R Z615 u92 92)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2361,Z3569⟩,⟨(R Z803 u48 48),Z1556,Z2662,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,Z811,Z1570,(R u120 Z2680 120)⟩,⟨⟨(R u100 Z187 100),Z3930,(R u100 Z187 100),(R u100 Z187 100)⟩,Z989,(R u100 Z1797 100),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z478,Z4040,Z478,Z478⟩,Z1188,Z2135,Z3337⟩,⟨⟨Z621,Z4157,Z621,Z621⟩,(R (R Z1390 u92 92) u123 123),(R u112 Z2369 112),Z3578⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R u1 Z849 1) 21),(R u127 Z1599 127),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z326 u5 5),Z3951,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1041 u92 92),(R (R u100 Z1869 100) u104 104),(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨⟨Z503,Z4063,Z503,Z503⟩,(R u120 Z1223 120),(R (R Z2217 u111 111) u123 123),Z3418⟩,⟨Z671,(R u85 Z1490 85),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3632⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3871,(R u1 Z101 1),(R u1 Z101 1)⟩,Z924,(R Z1656 u128 128),Z2806⟩,⟨⟨Z400,Z3975,Z400,Z400⟩,(R u21 Z1083 21),(R u101 (R Z1904 u69 69) 101),(R u64 Z3162 64)⟩,⟨⟨Z550,Z4088,Z550,Z550⟩,(R u121 Z1271 121),(R u112 Z2261 112),Z3488⟩,⟨Z724,Z1517,Z2579,Z3670⟩⟩,⟨⟨⟨Z155,Z3907,Z155,Z155⟩,Z956,(R Z1735 u36 36),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4018,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1131 21),(R u37 Z1969 37),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z4122,(R (R (R Z588 u11 11) u28 28) u44 44),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,(R Z1335 u92 92),(R Z2325 u111 111),Z3522⟩,⟨Z778,Z1541,Z2630,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,Z815,(R u127 Z1583 127),(R u120 Z2686 120)⟩,⟨⟨Z261,Z3935,Z261,Z261⟩,Z999,(R u100 Z1801 100),(R u121 Z2976 121)⟩,⟨⟨Z488,Z4047,Z488,Z488⟩,Z1199,(R (R Z2142 u41 41) u58 58),Z3353⟩,⟨(R Z644 u5 5),Z1447,Z2374,Z3608⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R u65 Z63 65),(R u65 Z63 65)⟩,Z897,Z1614,Z2770⟩,⟨⟨Z335,Z3958,Z335,Z335⟩,(R u21 Z1052 21),(R u37 Z1876 37),(R u57 Z3112 57)⟩,⟨⟨Z507,Z4069,Z507,Z507⟩,(R u120 Z1227 120),(R (R Z2222 u111 111) u123 123),Z3437⟩,⟨Z687,Z1501,(R u121 Z2516 121),Z3641⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,Z928,(R u37 (R u1 Z1666 1) 37),(R u120 Z2839 120)⟩,⟨⟨(R Z404 u104 104),Z3983,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u85 Z1103 85),(R u37 Z1911 37),(R u64 Z3173 64)⟩,⟨⟨Z556,Z4092,Z556,Z556⟩,Z1288,(R u112 (R u100 Z2266 100) 112),Z3495⟩,⟨Z751,Z1521,Z2591,Z3696⟩⟩,⟨⟨⟨Z173,Z3915,Z173,Z173⟩,Z967,(R u100 Z1752 100),(R u57 Z2927 57)⟩,⟨⟨Z462,Z4023,Z462,Z462⟩,(R u21 Z1144 21),(R u101 Z1996 101),(R u64 Z3277 64)⟩,⟨⟨Z592,Z4128,Z592,Z592⟩,Z1339,Z2346,Z3553⟩,⟨Z783,Z1545,(R Z2644 u123 123),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3792,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u112 Z819 112),Z1587,(R u120 Z2691 120)⟩,⟨⟨Z285,Z3941,Z285,Z285⟩,(R Z1014 u28 28),Z1817,(R u121 Z2980 121)⟩,⟨⟨Z495,Z4052,Z495,Z495⟩,(R u120 Z1215 120),Z2165,Z3384⟩,⟨Z654,(R u21 Z1461 21),Z2400,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R u65 Z68 65),(R u65 Z68 65)⟩,Z902,(R u64 Z1626 64),(R u120 Z2790 120)⟩,⟨⟨(R Z349 u69 69),Z3965,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121)⟩,⟨⟨Z541,Z4074,Z541,Z541⟩,(R u57 Z1239 57),Z2253,Z3452⟩,⟨Z696,Z1507,Z2551,Z3647⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3896,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z934 u81 81),(R u101 (R u65 Z1698 65) 101),(R u127 Z2849 127)⟩,⟨⟨(R (R Z429 u11 11) u41 41),Z3995,(R (R Z429 u11 11) u41 41),(R (R Z429 u11 11) u41 41)⟩,(R u85 Z1108 85),(R u101 Z1936 101),Z3203⟩,⟨⟨Z560,Z4099,Z560,Z560⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2278 37),Z3505⟩,⟨Z762,Z1530,Z2597,Z3712⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3920,(R u100 Z177 100),(R u100 Z177 100)⟩,Z971,Z1756,(R u121 Z2933 121)⟩,⟨⟨Z469,Z4028,Z469,Z469⟩,(R u85 Z1159 85),(R (R (R Z2036 u36 36) u48 48) u56 56),Z3319⟩,⟨⟨(R Z612 u92 92),Z4142,(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R Z1363 u28 28) u59 59),(R u112 Z2356 112),Z3564⟩,⟨Z791,Z1551,Z2649,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,Z824,(R u127 Z1592 127),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z295 u69 69),Z3946,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1037 u92 92),(R (R u100 Z1865 100) u104 104),Z3052⟩,⟨⟨Z499,Z4058,Z499,Z499⟩,Z1219,Z2170,Z3408⟩,⟨(R Z666 u69 69),(R u85 Z1481 85),(R u112 (R (R Z2483 u104 104) u111 111) 112),Z3617⟩⟩,⟨⟨⟨Z87,Z3863,Z87,Z87⟩,Z920,Z1646,(R u120 Z2794 120)⟩,⟨⟨Z375,Z3970,Z375,Z375⟩,(R u21 Z1077 21),(R u101 Z1894 101),(R u121 Z3150 121)⟩,⟨⟨Z545,Z4082,Z545,Z545⟩,(R u57 Z1251 57),(R u100 Z2257 100),Z3467⟩,⟨Z719,Z1513,(R Z2563 u58 58),Z3663⟩⟩,⟨⟨⟨Z141,Z3901,Z141,Z141⟩,Z944,Z1729,(R u120 Z2892 120)⟩,⟨⟨(R u65 Z443 65),Z4006,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1112 85),(R u101 Z1940 101),(R Z3207 u128 128)⟩,⟨⟨Z565,Z4117,Z565,Z565⟩,Z1331,(R u101 Z2310 101),Z3515⟩,⟨(R Z774 u111 111),Z1537,(R Z2616 u59 59),Z3718⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3925,(R u100 Z182 100),(R u100 Z182 100)⟩,Z982,Z1782,(R u121 Z2941 121)⟩,⟨⟨Z473,Z4035,Z473,Z473⟩,(R u85 Z1170 85),(R u121 Z2102 121),Z3325⟩,⟨⟨(R Z616 u92 92),Z4148,(R Z616 u92 92),(R Z616 u92 92)⟩,(R (R Z1367 u11 11) u59 59),Z2365,Z3570⟩,⟨Z806,Z1558,(R u120 Z2674 120),Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3780,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u112 Z812 112),(R Z1577 u63 63),(R u100 Z2683 100)⟩,⟨⟨Z188,Z3932,Z188,Z188⟩,Z990,(R u100 Z1798 100),(R u121 Z2973 121)⟩,⟨⟨Z479,Z4042,Z479,Z479⟩,Z1193,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3339⟩,⟨⟨Z622,Z4158,Z622,Z622⟩,(R (R Z1391 u92 92) u123 123),(R u112 Z2370 112),Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,Z883,Z1600,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z331,Z3953,Z331,Z331⟩,(R u21 Z1046 21),(R (R u100 Z1870 100) u104 104),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z504,Z4065,Z504,Z504⟩,(R u120 Z1224 120),(R (R Z2219 u111 111) u123 123),Z3432⟩,⟨Z677,(R u85 Z1493 85),Z2488,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3872,(R u1 Z104 1),(R u1 Z104 1)⟩,Z925,(R (R Z1657 u92 92) u128 128),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R Z401 u104 104),Z3978,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u21 Z1084 21),Z1905,Z3166⟩,⟨⟨Z551,Z4089,Z551,Z551⟩,(R u121 Z1274 121),(R u112 Z2262 112),Z3489⟩,⟨Z734,Z1518,Z2588,Z3675⟩⟩,⟨⟨⟨Z158,Z3908,Z158,Z158⟩,Z957,(R u100 Z1749 100),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩,⟨⟨Z455,Z4019,Z455,Z455⟩,(R u21 Z1133 21),(R u37 Z1970 37),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4125,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,(R Z1336 u92 92),Z2329,Z3524⟩,⟨Z779,Z1542,Z2639,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u112 Z816 112),Z1584,Z2688⟩,⟨⟨Z262,Z3937,Z262,Z262⟩,Z1001,Z1808,(R u121 Z2977 121)⟩,⟨⟨Z489,Z4048,Z489,Z489⟩,(R Z1206 u56 56),(R (R Z2143 u44 44) u58 58),Z3359⟩,⟨Z645,(R u21 Z1449 21),Z2375,Z3609⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3841,(R u65 Z64 65),(R u65 Z64 65)⟩,Z898,(R u64 Z1616 64),Z2771⟩,⟨⟨Z336,Z3959,Z336,Z336⟩,(R u21 Z1057 21),(R u37 Z1879 37),(R u57 Z3124 57)⟩,⟨⟨Z510,Z4071,Z510,Z510⟩,(R u120 Z1228 120),(R u112 Z2250 112),Z3439⟩,⟨Z692,Z1503,(R Z2537 u81 81),Z3642⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,Z929,(R u37 (R u1 Z1672 1) 37),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R Z405 u104 104),Z3985,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u85 Z1104 85),(R u37 Z1912 37),(R u64 Z3174 64)⟩,⟨⟨Z557,Z4093,Z557,Z557⟩,Z1294,(R u112 (R u100 Z2267 100) 112),Z3496⟩,⟨Z753,Z1524,Z2592,Z3707⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3916,(R u100 Z174 100),(R u100 Z174 100)⟩,Z968,(R u100 Z1753 100),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z463,Z4024,Z463,Z463⟩,(R u85 Z1156 85),(R u101 Z2000 101),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64)⟩,⟨⟨Z596,Z4130,Z596,Z596⟩,(R Z1340 u92 92),Z2347,Z3559⟩,⟨Z785,Z1546,(R Z2645 u123 123),Z3750⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3810,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u112 Z821 112),(R u127 Z1588 127),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z287,Z3943,Z287,Z287⟩,(R Z1015 u28 28),(R u100 Z1846 100),(R u121 Z2981 121)⟩,⟨⟨Z496,Z4054,Z496,Z496⟩,Z1216,Z2166,Z3395⟩,⟨Z656,(R u21 Z1462 21),(R (R Z2406 u48 48) u63 63),Z3614⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R u65 Z69 65),(R u65 Z69 65)⟩,Z904,(R Z1627 u28 28),(R u120 Z2791 120)⟩,⟨⟨(R Z350 u69 69),Z3966,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1066 85),(R u101 Z1889 101),(R u121 Z3138 121)⟩,⟨⟨Z542,Z4076,Z542,Z542⟩,(R u57 Z1242 57),(R u112 (R u100 Z2254 100) 112),Z3454⟩,⟨Z697,Z1510,Z2557,Z3649⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3897,(R u65 Z129 65),(R u65 Z129 65)⟩,Z936,(R u101 (R u65 Z1703 65) 101),(R u127 Z2850 127)⟩,⟨⟨(R u65 Z434 65),Z3997,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1109 85),(R u101 Z1937 101),Z3204⟩,⟨⟨Z561,Z4100,Z561,Z561⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2284 37),Z3508⟩,⟨Z764,Z1532,Z2604,Z3713⟩⟩,⟨⟨⟨Z178,Z3922,Z178,Z178⟩,Z972,Z1758,(R u121 Z2934 121)⟩,⟨⟨Z470,Z4031,Z470,Z470⟩,(R u85 Z1166 85),(R u121 Z2093 121),Z3321⟩,⟨⟨Z613,Z4143,Z613,Z613⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),(R u112 Z2358 112),Z3566⟩,⟨Z794,Z1553,Z2651,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R u1 Z836 1) 21),(R u127 Z1595 127),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3947,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1038,(R (R u100 Z1866 100) u104 104),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z500,Z4059,Z500,Z500⟩,Z1220,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3410⟩,⟨(R Z668 u69 69),(R u85 Z1482 85),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3618⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,Z921,(R Z1653 u92 92),(R u120 Z2795 120)⟩,⟨⟨Z377,Z3971,Z377,Z377⟩,(R u21 Z1078 21),(R u101 Z1895 101),Z3158⟩,⟨⟨Z546,Z4083,Z546,Z546⟩,Z1256,(R u100 Z2258 100),Z3469⟩,⟨Z720,Z1514,(R Z2565 u58 58),Z3665⟩⟩,⟨⟨⟨Z146,Z3902,Z146,Z146⟩,Z945,Z1730,(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4011,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1128,(R u101 Z1941 101),(R Z3208 u128 128)⟩,⟨⟨Z576,Z4118,Z576,Z576⟩,Z1332,(R u101 Z2311 101),Z3517⟩,⟨(R Z775 u111 111),Z1538,(R Z2618 u59 59),Z3721⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3926,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z983 u81 81),Z1785,(R u121 Z2942 121)⟩,⟨⟨Z474,Z4036,Z474,Z474⟩,(R u85 Z1171 85),(R u121 Z2106 121),Z3327⟩,⟨⟨(R Z617 u92 92),Z4151,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1379,(R u112 Z2366 112),Z3572⟩,⟨(R u112 Z807 112),Z1559,(R u100 Z2676 100),Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3782,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u112 Z813 112),Z1580,(R u120 Z2684 120)⟩,⟨⟨Z247,Z3933,Z247,Z247⟩,Z992,(R u100 Z1799 100),(R u121 Z2974 121)⟩,⟨⟨Z480,Z4043,Z480,Z480⟩,Z1194,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3341⟩,⟨⟨(R Z642 u5 5),Z4159,(R Z642 u5 5),(R Z642 u5 5)⟩,(R (R Z1392 u92 92) u123 123),(R u112 Z2371 112),Z3598⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,Z894,Z1606,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z333,Z3954,Z333,Z333⟩,(R u21 Z1048 21),(R u37 Z1873 37),Z3105⟩,⟨⟨Z505,Z4066,Z505,Z505⟩,Z1225,(R Z2220 u123 123),Z3433⟩,⟨Z681,Z1496,(R u57 Z2490 57),Z3637⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,Z926,(R (R Z1658 u92 92) u128 128),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R Z402 u104 104),Z3979,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u21 Z1085 21),(R u37 Z1906 37),Z3168⟩,⟨⟨Z554,Z4090,Z554,Z554⟩,(R u121 Z1277 121),(R u100 Z2264 100),Z3491⟩,⟨Z744,Z1519,Z2589,Z3689⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3910,(R Z163 u36 36),(R Z163 u36 36)⟩,Z959,(R u100 Z1750 100),(R u57 Z2923 57)⟩,⟨⟨Z459,Z4020,Z459,Z459⟩,(R u21 Z1140 21),(R u37 Z1972 37),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z4126,(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,(R Z1337 u92 92),Z2335,Z3531⟩,⟨Z780,Z1543,(R Z2641 u123 123),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,Z817,Z1585,(R u100 Z2689 100)⟩,⟨⟨(R Z272 u5 5),Z3938,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1011 u28 28),Z1809,(R u121 Z2978 121)⟩,⟨⟨Z491,Z4050,Z491,Z491⟩,Z1213,Z2161,Z3372⟩,⟨Z647,(R u21 Z1452 21),Z2380,Z3610⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,Z899,(R u64 Z1621 64),(R Z2776 u56 56)⟩,⟨⟨Z343,Z3963,Z343,Z343⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1882 37),(R Z3129 u63 63)⟩,⟨⟨Z511,Z4072,Z511,Z511⟩,Z1229,(R u100 Z2251 100),Z3443⟩,⟨Z694,Z1504,Z2541,Z3644⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3888,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z930 u81 81),(R u37 (R u1 Z1678 1) 37),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z406,Z3987,Z406,Z406⟩,(R u85 Z1106 85),(R u37 Z1913 37),Z3178⟩,⟨⟨Z558,Z4097,Z558,Z558⟩,Z1296,(R u112 Z2268 112),Z3500⟩,⟨Z756,Z1527,Z2593,Z3708⟩⟩,⟨⟨⟨Z175,Z3918,Z175,Z175⟩,Z969,(R u100 Z1754 100),(R u121 Z2931 121)⟩,⟨⟨Z465,Z4026,Z465,Z465⟩,(R u85 Z1157 85),(R (R Z2009 u104 104) u111 111),Z3317⟩,⟨⟨Z600,Z4131,Z600,Z600⟩,Z1341,Z2348,Z3560⟩,⟨Z788,Z1547,(R Z2646 u123 123),Z3752⟩⟩⟩,⟨⟨⟨⟨Z35,Z3813,Z35,Z35⟩,(R u112 Z822 112),(R u127 Z1589 127),(R u100 Z2693 100)⟩,⟨⟨Z288,Z3944,Z288,Z288⟩,Z1027,(R u100 Z1847 100),(R u121 Z2982 121)⟩,⟨⟨Z497,Z4055,Z497,Z497⟩,(R u120 Z1217 120),Z2167,Z3399⟩,⟨Z663,(R u21 Z1464 21),(R u112 Z2474 112),Z3615⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,Z906,Z1635,(R u120 Z2792 120)⟩,⟨⟨(R Z352 u69 69),Z3967,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1890 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z543,Z4077,Z543,Z543⟩,(R u57 Z1245 57),(R u112 Z2255 112),Z3456⟩,⟨Z700,Z1511,Z2560,Z3651⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3898,(R u65 Z130 65),(R u65 Z130 65)⟩,Z941,(R u101 (R u65 Z1704 65) 101),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z437 65),Z4001,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1110 85),(R u101 Z1938 101),(R Z3205 u128 128)⟩,⟨⟨Z563,Z4114,Z563,Z563⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2290 37),Z3509⟩,⟨Z767,Z1533,Z2610,Z3715⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3923,(R u100 Z180 100),(R u100 Z180 100)⟩,Z979,Z1763,(R u121 Z2939 121)⟩,⟨⟨Z471,Z4032,Z471,Z471⟩,(R u85 Z1167 85),(R u121 Z2096 121),Z3322⟩,⟨⟨(R Z614 u92 92),Z4145,(R Z614 u92 92),(R Z614 u92 92)⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u112 Z2359 112),Z3568⟩,⟨(R Z800 u48 48),Z1554,Z2656,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R u1 Z842 1) 21),(R u127 Z1597 127),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z300,Z3948,Z300,Z300⟩,(R Z1039 u92 92),(R (R u100 Z1867 100) u104 104),(R (R Z3099 u123 123) u128 128)⟩,⟨⟨Z501,Z4060,Z501,Z501⟩,(R u120 Z1221 120),(R (R (R (R Z2193 u11 11) u41 41) u44 44) u59 59),Z3412⟩,⟨(R Z669 u69 69),(R u85 Z1487 85),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3619⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,Z922,(R (R Z1654 u92 92) u128 128),Z2797⟩,⟨⟨Z385,Z3973,Z385,Z385⟩,(R u21 Z1080 21),(R u101 Z1896 101),(R u64 Z3160 64)⟩,⟨⟨Z547,Z4084,Z547,Z547⟩,(R u121 Z1265 121),Z2259,Z3471⟩,⟨Z722,Z1515,(R Z2566 u58 58),Z3666⟩⟩,⟨⟨⟨Z149,Z3903,Z149,Z149⟩,Z946,Z1732,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4013,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1129,Z1958,(R Z3210 u128 128)⟩,⟨⟨(R (R Z586 u11 11) u28 28),Z4119,(R (R Z586 u11 11) u28 28),(R (R Z586 u11 11) u28 28)⟩,Z1333,(R u101 Z2320 101),Z3519⟩,⟨(R Z776 u111 111),Z1539,(R Z2619 u59 59),Z3722⟩⟩,⟨⟨⟨Z184,Z3927,Z184,Z184⟩,(R Z985 u81 81),(R Z1788 u36 36),(R u121 Z2943 121)⟩,⟨⟨Z475,Z4037,Z475,Z475⟩,Z1182,(R u121 Z2109 121),Z3328⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,Z1384,(R u112 Z2367 112),Z3574⟩,⟨Z809,Z1561,(R u120 Z2678 120),Z3774⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
