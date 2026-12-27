import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2755148 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966650126366) (lf 57349) (lf 57349)) (lf 1532077) (lf 5436465223) (lf 811091)) (node (node (lf 43432789811215) (lf 125357211287616) (lf 43432789811215) (lf 43432789811215)) (lf 12550856883) (lf 1540282755446358086) (lf 3195139)) (node (node (lf 819742003734659206) (lf 15772450916) (lf 819742003734659206) (lf 819742003734659206)) (lf 139100905971869) (lf 69825364418591) (lf 3350935)) (node (lf 6510092321) (lf 1630279) (lf 9076870067985174806694) (lf 3162479))) (node (node (node (lf 10000343173) (lf 12214255651) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 8781650092566125265038) (lf 16712130775)) (node (node (lf 82209907429036952849055752) (lf 15302418532) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1396149973036711958) (lf 9076798002144061472918) (lf 3408153)) (node (node (lf 120409073868947) (lf 16644030584) (lf 120409073868947) (lf 120409073868947)) (lf 96114251527134608856825886) (lf 53332690051105) (lf 3260747)) (node (lf 811043) (lf 114912455614661) (lf 1117020816129425608) (lf 3187075))) (node (node (node (lf 10134560903) (lf 13087703092) (lf 10134560903) (lf 10134560903)) (lf 11745419407) (lf 15101206729) (lf 16980598971)) (node (node (lf 14161240211) (lf 15436677222) (lf 14161240211) (lf 14161240211)) (lf 4228358203) (lf 1794139) (lf 3408169)) (node (lf 846764701413228684) (lf 12953559201) (lf 1876069) (lf 3490135)) (node (lf 3691372583) (lf 630851) (lf 15906676909) (lf 98965710602256))) (node (node (node (lf 110510650499207) (lf 116560447045686) (lf 110510650499207) (lf 110510650499207)) (lf 106114751766673) (lf 14430134419) (lf 69827243532351)) (node (node (lf 3691241495) (lf 125358687682646) (lf 3691241495) (lf 3691241495)) (lf 35738221912093) (lf 53332555767837) (lf 3277107)) (node (lf 8191210140627843104918) (lf 55531042021381) (lf 1892455) (lf 3539297)) (node (lf 7046750217) (lf 1794243) (lf 131407143362735) (lf 86871887822876)))) (node (node (node (node (lf 1106053) (lf 13087522846) (lf 1106053) (lf 1106053)) (lf 128655344124076) (lf 5302181903) (lf 2056439)) (node (node (lf 87420906365063) (lf 136352327729216) (lf 87420906365063) (lf 87420906365063)) (lf 33538661834789) (lf 12617996332616565440534) (lf 3293443)) (node (node (lf 18790662152) (lf 15435915366) (lf 18790662152) (lf 18790662152)) (lf 1564735) (lf 123710025195735) (lf 3547567)) (node (lf 123705863954589) (lf 12027736546106338197510) (lf 8121032807) (lf 3342703))) (node (node (node (lf 11074117765) (lf 14227767331) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 1513254010252525584) (lf 16577650871)) (node (node (lf 7674638247921714299016) (lf 1925187) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819292327) (lf 136903762043093) (lf 3522841)) (node (lf 981886983952621714) (lf 106115691372703) (lf 123710025113761) (lf 3211601)) (node (lf 3557072901) (lf 128107132035271) (lf 1007723) (lf 3441021))) (node (node (node (lf 11208351879) (lf 123157382692916) (lf 11208351879) (lf 11208351879)) (lf 8781505959783715618958) (lf 8265082710607389065360) (lf 8389615709)) (node (node (lf 117110136283283) (lf 16913072252) (lf 117110136283283) (lf 117110136283283)) (lf 12685107355) (lf 14967070931) (lf 3162411)) (node (lf 52229017165847) (lf 1597507) (lf 13134568226422340206660) (lf 3293533)) (node (lf 6912532487) (lf 745551) (lf 139104127590605) (lf 13087408144))) (node (node (node (lf 15944059559941) (lf 126456051843126) (lf 15944059559941) (lf 15944059559941)) (lf 864788446912544912) (lf 1531274456545771588) (lf 8523849793)) (node (node (lf 5838921751) (lf 136353804124246) (lf 5838921751) (lf 5838921751)) (lf 68723570745373) (lf 68725718556701) (lf 3424565)) (node (lf 1318945) (lf 125907840344261) (lf 13208337187768711561254) (lf 3457381)) (node (lf 1333091880531165192) (lf 5436448837) (lf 15906709713) (lf 105563585773596)))) (node (node (node (node (lf 1597575) (lf 123155906297886) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 16040730831) (lf 2056419)) (node (node (lf 113810124972175) (lf 1638595) (lf 113810124972175) (lf 113810124972175)) (lf 169328817643556) (lf 122609976631495) (lf 3514795)) (node (node (lf 32437673631771) (lf 15436071014) (lf 32437673631771) (lf 32437673631771)) (lf 69823350956087) (lf 123710025097375) (lf 3293509)) (node (lf 106113677893777) (lf 127008023060679) (lf 128108608659657) (lf 3539315))) (node (node (node (lf 13221798021) (lf 15435874339) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 123709085573265) (lf 16712130777)) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (lf 16711606453) (lf 123709622493385) (lf 3522845)) (node (lf 10478164998020239958042) (lf 1581121) (lf 123709957996704) (lf 3391829)) (node (lf 99517413499013) (lf 128107668906181) (lf 2056427) (lf 3408255))) (node (node (node (lf 13356032135) (lf 15772057652) (lf 13356032135) (lf 13356032135)) (lf 35737416622097) (lf 5704933395) (lf 14020088513050138345532)) (node (node (lf 117110136283269) (lf 125358553464916) (lf 117110136283269) (lf 117110136283269)) (lf 16845856923) (lf 16846119067) (lf 3309867)) (node (lf 86441664369572614550798358) (lf 811075) (lf 13134568226422339960868) (lf 3244383)) (node (lf 127005875364007) (lf 12175328519692063703106) (lf 1957999) (lf 123154966773776))) (node (node (node (lf 112709673787525) (lf 138550679928886) (lf 112709673787525) (lf 112709673787525)) (lf 3557187603) (lf 186923151433796) (lf 8389599329)) (node (node (lf 84023517546408279781031942) (lf 126458870415456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 139100906021045) (lf 53332690001999) (lf 3359031)) (node (lf 2214846481) (lf 125907571875973) (lf 127008828350631) (lf 3457383)) (node (lf 1333122667527831560) (lf 7315628109) (lf 130857723297968) (lf 123155772080156)))) (node (node (node (node (lf 4630585349) (lf 136350046027806) (lf 4630585349) (lf 4630585349)) (lf 12685025453) (lf 13893165199) (lf 1859763)) (node (node (lf 113811198828687) (lf 14362894422) (lf 113811198828687) (lf 113811198828687)) (lf 12148056213) (lf 9076798002144061571270) (lf 3293455)) (node (node (lf 120407194837147) (lf 16913358972) (lf 120407194837147) (lf 120407194837147)) (lf 34638307647519) (lf 1008928926708973726) (lf 3342663)) (node (lf 864779649745649808) (lf 127008023044231) (lf 16712016101) (lf 3449251))) (node (node (node (lf 2617319431) (lf 1032227) (lf 2617319431) (lf 2617319431)) (lf 91277957943850287122137102) (lf 114912724066449) (lf 8389615707)) (node (node (lf 12013707411) (lf 14228717652) (lf 12013707411) (lf 12013707411)) (lf 16644489396) (lf 1008925627905638600) (lf 3211553)) (node (lf 103914654638221) (lf 12953575613) (lf 6913040483) (lf 3539285)) (node (lf 125356406571173) (lf 8560262138234951729288) (lf 13429720636300764741676) (lf 3244417))) (node (node (node (lf 1140924421) (lf 105565330604086) (lf 1140924421) (lf 1140924421)) (lf 11215908654132681342992) (lf 14430150867) (lf 16980476092)) (node (node (lf 2080563219) (lf 136353669906516) (lf 2080563219) (lf 2080563219)) (lf 68723570860085) (lf 68725718605909) (lf 3211569)) (node (lf 105014166282395) (lf 1859779) (lf 1062977070778040484) (lf 3375457)) (node (lf 3288653861) (lf 1925325) (lf 13503584176538449985582) (lf 15771762704))) (node (node (node (lf 918828891648401540) (lf 13423345728) (lf 918828891648401540) (lf 918828891648401540)) (lf 92484965266054652776169490) (lf 117112082825364) (lf 1729451534465302592)) (node (node (lf 100615985488007) (lf 138553498501216) (lf 100615985488007) (lf 100615985488007)) (lf 106115557073053) (lf 53332689936415) (lf 3522871)) (node (lf 4362346525) (lf 7822338331541218279556) (lf 9076870068535266394278) (lf 3195245)) (node (lf 876591) (lf 13758931085) (lf 129757943038128) (lf 136349911810076))))) (node (node (node (node (node (lf 548869) (lf 100066161770526) (lf 548869) (lf 548869)) (lf 1925293) (lf 7449747535) (lf 811059)) (node (node (lf 43433863667727) (lf 126456722931776) (lf 43433863667727) (lf 43433863667727)) (lf 12282388627) (lf 1540282755446358038) (lf 3227907)) (node (node (lf 2214780937) (lf 136354743648356) (lf 2214780937) (lf 2214780937)) (lf 139100905906333) (lf 69825364353055) (lf 3440961)) (node (lf 87046201075363972919820304) (lf 56630687948871) (lf 1908841) (lf 3211631))) (node (node (node (lf 11074084997) (lf 12885426211) (lf 11074084997) (lf 11074084997)) (lf 12684992653) (lf 1712209) (lf 16712130743)) (node (node (lf 97317584773261) (lf 15435874371) (lf 97317584773261) (lf 97317584773261)) (lf 1396146124410372118) (lf 9076798001593970114710) (lf 3424537)) (node (node (lf 837756402579759250) (lf 16912466044) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691405495) (lf 6510338081) (lf 3293515)) (node (lf 1351717) (lf 119310502125765) (lf 893035) (lf 3219847))) (node (node (node (lf 11208302727) (lf 13423247412) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 123709085524113) (lf 16846119099)) (node (node (lf 7748434236364146507923) (lf 1638507) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094124083) (lf 6376104027) (lf 3457321)) (node (lf 846763051944411276) (lf 106115557105825) (lf 59930162520133) (lf 3539287)) (node (lf 6912598055) (lf 745549) (lf 16980484301) (lf 100065222246416))) (node (node (node (lf 110510650499205) (lf 117659958689846) (lf 110510650499205) (lf 110510650499205)) (lf 12953460909) (lf 14698569875) (lf 14093884496544365527102)) (node (node (lf 5838725143) (lf 126458199326806) (lf 5838725143) (lf 5838725143)) (lf 33538661785629) (lf 53332555702301) (lf 3309875)) (node (lf 8191210140627843104910) (lf 11953868503918561476612) (lf 61029808136231) (lf 3342691)) (node (lf 3288637449) (lf 1925339) (lf 1076488969238724782) (lf 10469269532)))) (node (node (node (node (lf 1204357) (lf 13423067166) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 7449862223) (lf 2023651)) (node (node (lf 96216999387271) (lf 138551351017536) (lf 96216999387271) (lf 96216999387271)) (lf 1387141674136125476) (lf 119311441748167) (lf 3326211)) (node (node (lf 153933775552520) (lf 15772467302) (lf 153933775552520) (lf 153933775552520)) (lf 69823350956091) (lf 123710025195679) (lf 3178821)) (node (lf 106113677910161) (lf 118211393167559) (lf 8121032805) (lf 3482023))) (node (node (node (lf 13221601413) (lf 14362001443) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 123709085573321) (lf 2039929)) (node (node (lf 7674638256168252850316) (lf 1597547) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282290327) (lf 123709622509769) (lf 3391773)) (node (lf 1286173) (lf 106115691307167) (lf 123709958062288) (lf 3244369)) (node (lf 6778429477) (lf 119310502125705) (lf 1941739) (lf 3539325))) (node (node (node (lf 13355835527) (lf 125356405981236) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 1728595) (lf 68727732019293)) (node (node (lf 99516339626117) (lf 1638526) (lf 99516339626117) (lf 99516339626117)) (lf 16845873339) (lf 16846151899) (lf 3195179)) (node (lf 52231030448159) (lf 565315) (lf 13134568226422340206628) (lf 3342685)) (node (lf 56628540137479) (lf 876623) (lf 139104127590573) (lf 13422952464))) (node (node (node (lf 24740957921293) (lf 12214689846) (lf 24740957921293) (lf 24740957921293)) (lf 1466419) (lf 186923151433810) (lf 8523817057)) (node (node (lf 47832446984211) (lf 138552827412566) (lf 47832446984211) (lf 47832446984211)) (lf 95509714830349899919622172) (lf 105181121531399715726917660) (lf 3473717)) (node (lf 2214846493) (lf 112713432342661) (lf 131407277777063) (lf 3539301)) (node (lf 1333122667527847972) (lf 7315529805) (lf 15906709681) (lf 13423050780)))) (node (node (node (node (lf 1597587) (lf 125354929586206) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 14027448463) (lf 2056403)) (node (node (lf 113811198713999) (lf 14227767363) (lf 113811198713999) (lf 113811198713999)) (lf 12685058227) (lf 118211661586583) (lf 3547567)) (node (node (lf 50029859676187) (lf 16643981419) (lf 50029859676187) (lf 50029859676187)) (lf 69823350956079) (lf 122610245099679) (lf 3342661)) (node (lf 123705863938193) (lf 118210990497927) (lf 16712016103) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 1925155) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243471) (lf 14027448465) (lf 136905708339416)) (node (node (lf 5570224147) (lf 16913031292) (lf 5570224147) (lf 5570224147)) (lf 16711688375) (lf 136904298930389) (lf 3359007)) (node (lf 10478164998020239958028) (lf 4362592305) (lf 1013431976446263456) (lf 3424597)) (node (lf 125906229502117) (lf 8560262142083443769540) (lf 1941613) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 136351522422836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4362477613) (lf 6107619411) (lf 16980590828)) (node (node (lf 810733704834072708) (lf 126458065109076) (lf 810733704834072708) (lf 810733704834072708)) (lf 9224227824150620029082) (lf 1126021967331868826) (lf 3326251)) (node (lf 86441664369572614550765582) (lf 1614019) (lf 128108474179749) (lf 3277151)) (node (lf 127005875298439) (lf 1695949) (lf 69826438291535) (lf 125353990062096))) (node (node (node (lf 95118293082253) (lf 12214845494) (lf 95118293082253) (lf 95118293082253)) (lf 3959873587) (lf 118761551708356) (lf 8389599297)) (node (node (lf 100615985488019) (lf 15033262176) (lf 100615985488019) (lf 100615985488019)) (lf 139100906021021) (lf 69825498701911) (lf 3408183)) (node (lf 4362346527) (lf 125908377247941) (lf 135805726941383) (lf 3506535)) (node (lf 483373) (lf 15906513101) (lf 1071986469257216176) (lf 125354795368476)))) (node (node (node (node (lf 4630618117) (lf 138549069316126) (lf 4630618117) (lf 4630618117)) (lf 15906250925) (lf 16040845519) (lf 1728691)) (node (node (lf 927828394321764486) (lf 15033172035) (lf 927828394321764486) (lf 927828394321764486)) (lf 846776247694688404) (lf 8191327264458147414166) (lf 3457297)) (node (node (lf 120409073885339) (lf 1032299) (lf 120409073885339) (lf 120409073885339)) (lf 69823216672815) (lf 1008928926440472734) (lf 3162443)) (node (lf 303139) (lf 7896134315035445444742) (lf 15638241481) (lf 3473785))) (node (node (node (lf 4764803079) (lf 100067638165556) (lf 4764803079) (lf 4764803079)) (lf 11879702695) (lf 15101206733) (lf 8389615675)) (node (node (lf 14161191059) (lf 14362935382) (lf 14161191059) (lf 14161191059)) (lf 16644571318) (lf 1117015867454570708) (lf 3211559)) (node (lf 6936696433977169445004) (lf 12953575601) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 125355869642884) (lf 8560262142083443769480) (lf 13429788191944845393964) (lf 85771570872336))) (node (node (node (lf 1140924421) (lf 12214362166) (lf 1140924421) (lf 1140924421)) (lf 106114751783057) (lf 14698586323) (lf 8523735135)) (node (node (lf 3691175955) (lf 138552693194836) (lf 3691175955) (lf 3691175955)) (lf 35738221977645) (lf 51133398294557) (lf 3244337)) (node (lf 88521357582479) (lf 1613893) (lf 1044961022799544484) (lf 3408225)) (node (lf 2617548809) (lf 1695939) (lf 16040911055) (lf 136349106503696))) (node (node (node (lf 918828892453707908) (lf 116561118134336) (lf 918828892453707908) (lf 918828892453707908)) (lf 12282405043) (lf 118761551593620) (lf 1729451534465105984)) (node (node (lf 118208171532423) (lf 15033417824) (lf 118208171532423) (lf 118208171532423)) (lf 139101174472877) (lf 69825498701855) (lf 3178813)) (node (lf 6509830173) (lf 8412634141899923931268) (lf 8781695141208057757862) (lf 3244397)) (node (lf 876603) (lf 15906480269) (lf 1007715) (lf 138548935098396))))) (node (node (node (node (node (lf 155655) (lf 105563719991326) (lf 155655) (lf 155655)) (lf 1532079) (lf 6375989319) (lf 679987)) (node (node (lf 9961593105863934074886) (lf 12885778496) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 837769598330101906) (lf 1540278906820018198) (lf 3252619)) (node (node (lf 153933775552520) (lf 138553766936676) (lf 153933775552520) (lf 153933775552520)) (lf 7084401006900703232156) (lf 105785658228184424664121374) (lf 3506497)) (node (lf 88521357631633) (lf 56630687883271) (lf 66527500755045) (lf 3244399))) (node (node (node (lf 13221568645) (lf 1597475) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 53331750395921) (lf 16577781975)) (node (node (lf 97317584773257) (lf 15436636262) (lf 97317584773257) (lf 97317584773257)) (lf 1396149973036613654) (lf 123709622509781) (lf 3473689)) (node (lf 981886983952629915) (lf 106115691405471) (lf 6510321697) (lf 3342667)) (node (lf 3557138469) (lf 128106595147973) (lf 909419) (lf 3391869))) (node (node (node (lf 13355786375) (lf 116560312827956) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 14027399313) (lf 1135045110511911098)) (node (node (lf 99516339626131) (lf 1925320) (lf 99516339626131) (lf 99516339626131)) (lf 4228341811) (lf 8255152219) (lf 3506473)) (node (lf 846764701413179532) (lf 12953460897) (lf 57731139018789) (lf 3178845)) (node (lf 3691307015) (lf 876621) (lf 16980484269) (lf 105562780467216))) (node (node (node (lf 79174032212100) (lf 123157516910646) (lf 79174032212100) (lf 79174032212100)) (lf 11879686289) (lf 8043744303020015894674) (lf 8523849849)) (node (node (lf 3691175943) (lf 14362173526) (lf 3691175943) (lf 3691175943)) (lf 68723570810925) (lf 68725718556749) (lf 3375413)) (node (lf 8191210140627843072142) (lf 11953940561512599404548) (lf 13208364209916567371846) (lf 3375461)) (node (lf 7046733833) (lf 1053962173398220994) (lf 16040960209) (lf 98966515908636)))) (node (node (node (node (lf 1597573) (lf 116558836432926) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 14027448519) (lf 2023635)) (node (node (lf 113809185431687) (lf 12885934144) (lf 113809185431687) (lf 113809185431687)) (lf 169328817643570) (lf 122610110881991) (lf 3350935)) (node (node (lf 18790744072) (lf 136354877866086) (lf 18790744072) (lf 18790744072)) (lf 35738356211759) (lf 123710025162959) (lf 3195205)) (node (lf 123705863954577) (lf 127007486189767) (lf 15638257893) (lf 3359091))) (node (node (node (lf 11074183301) (lf 15033172003) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 14027448521) (lf 25233924200)) (node (node (lf 7674638256168252850312) (lf 16643981379) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9076653868811560468630) (lf 136904298930391) (lf 3440925)) (node (lf 51131384602653) (lf 105015911309471) (lf 1013431976446263456) (lf 3342673)) (node (lf 6778298373) (lf 128106595147913) (lf 1958123) (lf 3359103))) (node (node (node (lf 11208417415) (lf 126455917625396) (lf 11208417415) (lf 11208417415)) (lf 4362477615) (lf 5839167571) (lf 8389369917)) (node (node (lf 117108525670533) (lf 117661971955796) (lf 117108525670533) (lf 117108525670533)) (lf 16845889723) (lf 14967070875) (lf 3244331)) (node (lf 34636696870935) (lf 581699) (lf 13134550210374361710628) (lf 3162463)) (node (lf 88859811120685952352403462) (lf 745539) (lf 139104127393965) (lf 116557896908816))) (node (node (node (lf 42333143965709) (lf 15772074038) (lf 42333143965709) (lf 42333143965709)) (lf 3691421747) (lf 186922681647172) (lf 8523817025)) (node (node (lf 47832447049751) (lf 14362329174) (lf 47832447049751) (lf 47832447049751)) (lf 106115557187741) (lf 1826911) (lf 3506485)) (node (lf 18144022470673) (lf 125908377215173) (lf 128108608413863) (lf 3359079)) (node (lf 1333122666856742920) (lf 6241755205) (lf 15906513073) (lf 116558702215196)))) (node (node (node (node (lf 106662426886276) (lf 126454441230366) (lf 106662426886276) (lf 106662426886276)) (lf 7315365933) (lf 14966972615) (lf 2056371)) (node (node (lf 96217938911367) (lf 14228676692) (lf 96217938911367) (lf 96217938911367)) (lf 12685058213) (lf 122609976533143) (lf 3383707)) (node (node (lf 87421711769747) (lf 16644923512) (lf 87421711769747) (lf 87421711769747)) (lf 69823350956063) (lf 122609976598687) (lf 3211591)) (node (lf 123708011454621) (lf 127007083520135) (lf 15638257865) (lf 3375481))) (node (node (node (lf 1105927) (lf 16643981347) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 123709085556937) (lf 2056315)) (node (node (lf 10134659219) (lf 1032259) (lf 10134659219) (lf 10134659219)) (lf 16711688373) (lf 136903762026697) (lf 3440927)) (node (lf 103914654638235) (lf 4362477601) (lf 123709555343520) (lf 3473749)) (node (lf 125906229436549) (lf 7969930299079227113608) (lf 68726792429645) (lf 3539327))) (node (node (node (lf 1122313) (lf 138550545711156) (lf 1122313) (lf 1122313)) (lf 3288702993) (lf 5839151123) (lf 139105000063164)) (node (node (lf 954862087519248530) (lf 14227955796) (lf 954862087519248530) (lf 954862087519248530)) (lf 1548349) (lf 53332555817045) (lf 3408175)) (node (lf 88521357615255) (lf 1630403) (lf 130307497435301) (lf 3318163)) (node (lf 100067236438150) (lf 1679555) (lf 69826438291503) (lf 126453501706256))) (node (node (node (lf 112711552868493) (lf 12885450816) (lf 112711552868493) (lf 112711552868493)) (lf 3691405331) (lf 118761551708308) (lf 8389402689)) (node (node (lf 118208171532435) (lf 15772418144) (lf 118208171532435) (lf 118208171532435)) (lf 106115557138589) (lf 53332690001951) (lf 3473719)) (node (lf 6509830175) (lf 125907840311429) (lf 131407143297191) (lf 3539303)) (node (lf 876589) (lf 14027432077) (lf 130857723101360) (lf 126454307012636)))) (node (node (node (node (lf 4630814725) (lf 10604232734) (lf 4630814725) (lf 4630814725)) (lf 12684992677) (lf 14966972559) (lf 1126035161941164210)) (node (node (lf 927837190414786694) (lf 15033983072) (lf 927837190414786694) (lf 927837190414786694)) (lf 1499191) (lf 9076798002144061571222) (lf 3277079)) (node (node (lf 102815008776339) (lf 1925246) (lf 102815008776339) (lf 102815008776339)) (lf 69823216672799) (lf 1004422578034032798) (lf 3195211)) (node (lf 319523) (lf 8486430125394151096454) (lf 136904835899593) (lf 3506553))) (node (node (node (lf 2617434119) (lf 105565196386356) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 123709085556881) (lf 8255135803)) (node (node (lf 10403111059) (lf 15034024032) (lf 10403111059) (lf 10403111059)) (lf 16644571316) (lf 1117012018962530504) (lf 3227943)) (node (lf 720662262378037388) (lf 12953575585) (lf 15504023779) (lf 3408215)) (node (lf 125356406513796) (lf 8560262142083443753096) (lf 16980484325) (lf 86871082516496))) (node (node (node (lf 73733) (lf 13087719478) (lf 73733) (lf 73733)) (lf 12953460911) (lf 14295916691) (lf 8523735103)) (node (node (lf 5838659603) (lf 14228111444) (lf 5838659603) (lf 5838659603)) (lf 35738221977629) (lf 53332555767885) (lf 3260721)) (node (lf 122606218076311) (lf 55531042086981) (lf 1062975421309026468) (lf 3490145)) (node (lf 7046750245) (lf 1794255) (lf 16040911023) (lf 138548129792016))) (node (node (node (lf 17043571204103) (lf 117660629778496) (lf 17043571204103) (lf 17043571204103)) (lf 12550840499) (lf 1761367) (lf 3162371)) (node (node (lf 118209782210711) (lf 126459138850916) (lf 118209782210711) (lf 118209782210711)) (lf 139101174472861) (lf 69825364451415) (lf 3309885)) (node (lf 4362346513) (lf 8412670170696942895236) (lf 9076843046387410583718) (lf 3309933)) (node (lf 10994736881380318609442) (lf 1062963875027648652) (lf 1007699) (lf 10470015004))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10603749406) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 7449731143) (lf 1666398938913718322)) (node (node (lf 9961593105864873598982) (lf 15772155968) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1482805) (lf 1540282755446259734) (lf 3260675)) (node (node (lf 18790744086) (lf 15301853284) (lf 18790744086) (lf 18790744086)) (lf 9298010295745849426076) (lf 105785658223678075989245982) (lf 3522881)) (node (lf 106113677910173) (lf 12027664488512300269574) (lf 7047274597) (lf 3285391))) (node (node (node (lf 10000375941) (lf 1638435) (lf 10000375941) (lf 10000375941)) (lf 15906218125) (lf 1513262256791076940) (lf 16577781943)) (node (node (lf 6493974569610265067656) (lf 876611) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282388647) (lf 119311441764553) (lf 3490073)) (node (lf 981886983818403986) (lf 106115691372719) (lf 12986944728738600452128) (lf 3178833)) (node (lf 6778363941) (lf 119311039013063) (lf 876643) (lf 3416479))) (node (node (node (lf 10134610055) (lf 117659824472116) (lf 10134610055) (lf 10134610055)) (lf 16040452239) (lf 15101206673) (lf 2072701)) (node (node (lf 117108525670547) (lf 16644636792) (lf 117108525670547) (lf 117108525670547)) (lf 8254906427) (lf 6376087635) (lf 3522857)) (node (lf 1302559) (lf 869299194305052832) (lf 59930162274341) (lf 3277149)) (node (lf 6912663591) (lf 647235) (lf 15906480301) (lf 9664225296))) (node (node (node (lf 1155085) (lf 125356540198966) (lf 1155085) (lf 1155085)) (lf 12953460881) (lf 1744981) (lf 8523849825)) (node (node (lf 5838659591) (lf 15772336214) (lf 5838659591) (lf 5838659591)) (lf 68723570810909) (lf 51132995575837) (lf 3391797)) (node (lf 8191210140077751713934) (lf 117111747322053) (lf 13208364209916567371814) (lf 3391845)) (node (lf 7046832137) (lf 1679437) (lf 16040960177) (lf 100066027552796)))) (node (node (node (node (lf 1204359) (lf 117658348077086) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 14966989007) (lf 2023603)) (node (node (lf 96217938927759) (lf 1638467) (lf 96217938927759) (lf 96217938927759)) (lf 169328347856932) (lf 119311441649815) (lf 3416479)) (node (node (lf 17044376608787) (lf 138553901154406) (lf 17044376608787) (lf 17044376608787)) (lf 35738356211743) (lf 123710025162911) (lf 3227973)) (node (lf 123708011454623) (lf 113812943986823) (lf 136904835916005) (lf 3391859))) (node (node (node (lf 13221666949) (lf 15301640227) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 15101206735) (lf 16712130793)) (node (node (lf 7674638256168252833928) (lf 16644595832) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953510069) (lf 136903762043081) (lf 3490077)) (node (lf 51131384569869) (lf 105015642808479) (lf 123709958062240) (lf 3375445)) (node (lf 55528894341157) (lf 119311039013061) (lf 1925347) (lf 3383707))) (node (node (node (lf 13355901063) (lf 12080472116) (lf 13355901063) (lf 13355901063)) (lf 3288719377) (lf 6107603027) (lf 68726792364093)) (node (node (lf 117110136348821) (lf 123159530176596) (lf 117110136348821) (lf 117110136348821)) (lf 12550824091) (lf 14698569883) (lf 3260715)) (node (lf 52231030431767) (lf 680003) (lf 13134568224772871192612) (lf 3211615)) (node (lf 100617059360903) (lf 876635) (lf 9298226494919463764140) (lf 117657408552976))) (node (node (node (lf 86321394720901) (lf 136351656640566) (lf 86321394720901) (lf 86321394720901)) (lf 3959857203) (lf 1531274456545771588) (lf 8523620417)) (node (node (lf 47832446984199) (lf 125359358771296) (lf 47832446984199) (lf 47832446984199)) (lf 139101174472891) (lf 53332690034775) (lf 3522869)) (node (lf 53328528793629) (lf 117111478853765) (lf 131407143526599) (lf 3408231)) (node (lf 1333122667527847944) (lf 7315497029) (lf 130857723298000) (lf 117658213859356)))) (node (node (node (node (lf 1089541) (lf 10604077086) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 16040714439) (lf 1859795)) (node (node (lf 113811198697607) (lf 14362001475) (lf 113811198697607) (lf 113811198697607)) (lf 12685058197) (lf 135804653068439) (lf 3211535)) (node (node (lf 102815008792731) (lf 16912449643) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705591) (lf 1008928926708973774) (lf 3227975)) (node (lf 123708011454609) (lf 127008023109831) (lf 136904835915977) (lf 3408249))) (node (node (node (lf 1543577607) (lf 16912449571) (lf 1543577607) (lf 1543577607)) (lf 7449468943) (lf 14027432137) (lf 8523849851)) (node (node (lf 10403094675) (lf 1597566) (lf 10403094675) (lf 10403094675)) (lf 12886393012) (lf 136904298930377) (lf 3490079)) (node (lf 103914654638229) (lf 11806208975238779502624) (lf 1859683) (lf 3490133)) (node (lf 98967590576260) (lf 8560226109437932765320) (lf 68726792429613) (lf 3178881))) (node (node (node (lf 73735) (lf 12080627764) (lf 73735) (lf 73735)) (lf 4362477585) (lf 6107586579) (lf 16980590780)) (node (node (lf 1237015) (lf 15772319828) (lf 1237015) (lf 1237015)) (lf 33539064504349) (lf 53332555816989) (lf 3178801)) (node (lf 88521357615247) (lf 1728707) (lf 1062977070778040516) (lf 3342687)) (node (lf 126455515504774) (lf 1794253) (lf 13503516619794991923246) (lf 9664552976))) (node (node (node (lf 112710479093893) (lf 13087801408) (lf 112710479093893) (lf 112710479093893)) (lf 3959840787) (lf 972894631594852500) (lf 8120967233)) (node (node (lf 118209782145171) (lf 136354475212896) (lf 118209782145171) (lf 118209782145171)) (lf 139101174472885) (lf 69825498701903) (lf 3506487)) (node (lf 2214830097) (lf 125908377182341) (lf 9076870068535266394310) (lf 3178861)) (node (lf 385059) (lf 15906480325) (lf 130857454665904) (lf 15771861020)))) (node (node (node (node (lf 9463472261) (lf 12080021539) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 16040714383) (lf 16712130791)) (node (node (lf 82209907356971112272592904) (lf 15301640259) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1396149973036711974) (lf 9076770979996205891734) (lf 3375385)) (node (node (lf 120409073901723) (lf 138555109113976) (lf 120409073901723) (lf 120409073901723)) (lf 69823216607263) (lf 1843297) (lf 3244363)) (node (lf 417827) (lf 8486466157489704943750) (lf 16712016073) (lf 3539321))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 4765048839) (lf 4765048839)) (lf 12819226791) (lf 14027432081) (lf 16980599003)) (node (node (lf 12013756563) (lf 15302459492) (lf 12013756563) (lf 12013756563)) (lf 1531963) (lf 1117015867454570696) (lf 3375401)) (node (lf 846764701413228692) (lf 12953559217) (lf 1053968771944571074) (lf 3473751)) (node (lf 1368103) (lf 647245) (lf 15906676941) (lf 9663963152))) (node (node (node (lf 139273) (lf 13423263798) (lf 139273) (lf 139273)) (lf 11879702673) (lf 14698602707) (lf 8523604031)) (node (node (lf 2080563207) (lf 123159664394326) (lf 2080563207) (lf 2080563207)) (lf 68723839311925) (lf 68725987057749) (lf 3326257)) (node (lf 7010483411371519295630) (lf 55530505150469) (lf 1062977070777794724) (lf 3514795)) (node (lf 3288653833) (lf 1925327) (lf 16040714415) (lf 9664708624))) (node (node (node (lf 25840603766799) (lf 123158187999296) (lf 25840603766799) (lf 25840603766799)) (lf 12148170899) (lf 52232641372183) (lf 3187075)) (node (node (lf 118209782145159) (lf 15301697636) (lf 118209782145159) (lf 118209782145159)) (lf 139100905971885) (lf 69825364418639) (lf 3277119)) (node (lf 6509830161) (lf 8412670172895966150788) (lf 9076870068535266164902) (lf 3342701)) (node (lf 1433773) (lf 1695823) (lf 1007667) (lf 10603487262))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24961c184f10901 0x1d9a493c44d0905 0x1cec24349298f4e 0x42c495c69f0d2a) (w 0x24be27a8486925b 0x1cea498c26d0519 0x1ebc37849338f5e 0xa8449bc69f126b)) (q (w 0x1e9249cc26d020e 0x70414f47a58f4e 0x1a1436681fd0636 0x27249dc0070d06) (w 0x18642bc493d848e 0x3a4083493f8c1e 0x1ec04680a89283 0xbc1bd408d87ca))) (q (q (w 0x194c23984750b7a 0x4a24a1c45b0c7e 0x251609e81450592 0x120c4a3c9330d3d) (w 0x144428583e49293 0x253630284829297 0x253e329861308e9 0x2546076826d0541)) (q (w 0x1eb24a9c44d08d5 0x31409d47ad8f5e 0x18342504955822a 0x14341c5849b8936) (w 0x3441b784768943 0x24be071892e92af 0x256642a85bd1095 0x206a4adc6090ca5)))) (q (q (q (w 0x257647c888b031e 0x257e192832b0411 0x21124b0c5390ac9 0x258e4298843096a) (w 0x222443c84b510f5 0x1aae3d386aa92cb 0x259e39d87af0e5d 0x23dc40c818f1111)) (q (w 0x25ae3d1871c92d3 0x11b24b6c4410a55 0x1134240896f92ce 0x1a543c6860692e3) (w 0x187c2cb86328f1b 0x1ba63cc86e892e7 0x1cfa029c39300a5 0x1b924bac7710f16))) (q (q (w 0x1e9c3984977926a 0x25ee2de855692f3 0xa3a3aec75f0eb9 0x127a4bec68f0dce) (w 0x1e64399497f8722 0x4cc23786ad0e67 0x26061b3847288df 0x23ba4c1c3930935)) (q (w 0x11041dd49858b0a 0x1c0c3748290930f 0x1bc414f4703866e 0x262e22085349313) (w 0x23b24c6c26d051d 0x16f432c498f8c42 0x1a4634886ae9323 0xf4436887550e45))))) (q (q (q (q (w 0xe4c00a46af83fa 0x265617b86569327 0x1b4a4cbc2d50cad 0x11d2369c1fd0d1a) (w 0xc0432b499988b2 0x267632082089337 0x524cfc7a70dcd 0x170c32c48af915e)) (q (w 0x1cdc3af86ec9343 0x1cd24d2c28f1347 0x11b44d3c7690f16 0xe4c24f49a98a9a) (w 0x1d7c39b49ab8c12 0x264e1aa89928e6f 0x19624d6c61b093d 0x25e43cb49af8b66))) (q (q (w 0x1ebc3b649b188da 0x26ce2de85ee8edb 0x11b24dac63f09a5 0x1b440fe49b78c0a) (w 0x26e620b85e28da3 0x195a4ddc3f70bdd 0x1a3c37949bd8c12 0x26fe13686e70542)) (q (w 0xa12404c8090029 0x270615a81d5040a 0x1ea24e1c3110549 0xc4414f46e98dd2) (w 0x271e3d386c0938b 0x156a4e4c4cd0a2d 0x190c30e49cb86da 0x273e302828c939b)))) (q (q (q (w 0x18ca4e8c4b50c65 0x1e4c34149d38c3e 0x275e00386cd13ab 0x276617882ff0411) (w 0xf4400389d50e3d 0x276e136828a93ab 0x12024eec7930e3d 0x46426949df89e6)) (q (w 0x2786136829e8233 0xbce17983030411 0x1a2a4f1c1ab0a99 0x9fc061468b8d1a) (w 0x11a430085488d1b 0x1d9e34787310ece 0x19124f2c2810c39 0x124c4e0861d09a2))) (q (q (w 0x1440b18165017a 0x13463af87408927 0x180423647418dee 0x132431f861c9383) (w 0x138423545178a2e 0xf942e6820893cf 0x196432b863f0c82 0xe9c2fb45cd85e6)) (q (w 0x27ae2df855693d3 0xf924f6c2d5068d 0x17dc2f8840d0b8e 0x86c2f749ef86aa) (w 0x12a431949f18bee 0x17bc4f885ce93e7 0x27de11d81d493eb 0xa8a4fcc66711d9)))))) (q (q (q (q (q (w 0x9b424389fb8e82 0x17da4fec4f301d2 0x27a41cd89ff881a 0x8ec500c35513d3) (w 0x2232501c05103aa 0x281e3338a058cea 0x434354c6930d51 0x282e33388dc9413)) (q (w 0x1a399c7330f51 0x2622341c6850d06 0x17c3ef46858d2a 0x17dc1d388ca8f53) (w 0x18cc15981d50476 0x15d42b6861f00a2 0x283615988729313 0x262633a89891119))) (q (q (w 0x11aa4e3c9c70e61 0x28461478a0f8c0a 0xd1a509c6e70e62 0x262250ac23f0476) (w 0xfcc2e749898cce 0x58250bc5f10bee 0x17c0854a19822e 0x287622f89cc9437)) (q (w 0x1be2363c6930d8d 0x45c0a046f98d26 0x1a4e34986ee943f 0x275c0fe46ef931a) (w 0x68c1ad855a93af 0x28863988a1308e2 0x432366c6cd03f9 0x1c7c1e84a2382d2)))) (q (q (q (w 0x75432089e48e3f 0x17dc4f8823b0412 0x289e1c888ca944b 0x1a82514c5bd0ab1) (w 0x6da515c6e70f4e 0x26dc1474a2d843a 0x1b02373c6e70e62 0xc7449c4a2f9252)) (q (w 0x2fc142493981c2 0x28c60ba8938850b 0xa92519c5cb0ab1 0x86432c4a3581c2) (w 0xf9410485c313de 0x18744f7c63f0c82 0x18742d889ee946f 0x15b430f8355054e))) (q (q (w 0x7441cb85710aea 0x28e6245863293df 0x27be2b6861f13de 0x81415a828509a5) (w 0xa1631f805103aa 0x28ee0c0817b0fd1 0xa1415b82930cad 0x170c1f2863f0c3a)) (q (w 0x187c1aa848d0be2 0x8ec10383970aea 0x15c44f7805103aa 0x24dc08542078ada) (w 0x187c1038632850b 0x15b430f8a390ada 0xa4e4bc86a0840f 0x28e608689ef88da))))) (q (q (q (q (w 0x28f633f867d000d 0x222a51fc66f144d 0x124a520ca3f0566 0x28c440d44938316) (w 0x285c2df84490926 0x8fc11d85f10bee 0x21540ff82050482 0x18cc24682b503aa)) (q (w 0x147c30f8a4110e2 0x15c42ba856d00a2 0x246451383970722 0x28d211fca3f1116) (w 0x6ac4824449863a 0x2624103823e891b 0x1a3c398846a840f 0x124e0c08106847f))) (q (q (w 0x1a5434f82b51116 0x21c407484850e76 0x23ac158844d0702 0x24cc3724731840e) (w 0x1134074898d090a 0x1b0e3c586c2944f 0x277c4914a3f8d4a 0xfec50f4a418702)) (q (w 0x27c42f782090b9e 0x1c2c1b28541088a 0x206c0c2867d0cfe 0x1fec00388c90fba) (w 0x17c06e80e305aa 0x279c26e801900ae 0x1b9c08681070522 0x1a7c372872f1426)))) (q (q (q (w 0x1cec39e86950d1e 0xacc44581811482 0xe04513887103a2 0x20dc48c85750ada) (w 0x248a0c2c44d1162 0x156c246467d89e6 0x187c31984b90746 0x119c2b8856d0a3e)) (q (w 0x68c3988855040e 0x19fe4a38484891b 0x1a3e22680e91282 0x1cc442a848d0309) (w 0x12120c2c20711d6 0x3a4136848d93f6 0x1cc6337888a8dcf 0x41a50fc693051d))) (q (q (w 0xa3a513c46b0526 0x42a520c19b033e 0x26240c24a4381ca 0x29160d588e0830b) (w 0x1a8a509ca211426 0xa0416946a38f32 0x288618782a48f33 0x144523c9f70bed)) (q (w 0x18cc25c83a70aea 0x119c103856d0c3e 0x11344ef4a498a3e 0x23b4497881c9497) (w 0xcc05181610cde 0x133c231801501aa 0x173451283e50372 0x9a42d585c30b7a))))))) (q (q (q (q (q (q (w 0x145c2fb89f10bde 0x74415882a9054e 0xe041aa80d71492 0xe9c2b8857500a2) (w 0x12e41c683a30756 0x15b430f81850c66 0xcc428f8467040e 0x1e9c50940a38e76)) (q (w 0x1fbc08384e10d42 0x74415885cd108e 0x270c43140d591ce 0xe041aa8a4b01aa) (w 0x6042b8856d037e 0x23b4226848481ab 0x1bc439d80a301aa 0x18cc25c838d0702))) (q (q (w 0x81c2b6861f030a 0x1ff2051c51f08ce 0x247422685cd13ce 0x19bc52381d111da) (w 0xe9c2ba805106aa 0x61431984b9071a 0x119c103856d0c3e 0x28c34a872f0a3e)) (q (w 0x35614e8a468147 0x215c1d1c2b51119 0x6fc476844d0dce 0x21f415988628757) (w 0xeac506888c8a2f 0x17344f387e88757 0x1736443885903a2 0x41c497c0e31005)))) (q (q (q (w 0xbf450a8169030e 0xacc0ea89e70fce 0x1a5434f872f0b9a 0x145c2268a4b0e76) (w 0xe0402883ab06aa 0xe9c1c680a301aa 0x81c0c286330972 0x14428f861f08ce)) (q (w 0x280a051c5750ada 0xe6a06ac87b0952 0xd544668185896a 0xe9e33788dc840f) (w 0x1444ff820713e6 0x187c31980a30aea 0x11f44f443ab8ada 0x8ec0e880d50756))) (q (q (w 0x28c2ba805106aa 0x3562b6861f0c66 0xbcc16482250609 0x18ca1d5c6570ca6) (w 0x14423e85cd9402 0x1cee30f85750ada 0x1c0a4e1ca2b051d 0x202c45f83150356)) (q (w 0x59c16a89631196 0x16f430983ab0cae 0xaa415585ef144a 0x10540c0824b03aa) (w 0xe6c1ef8419081a 0x27a6028847d06aa 0x18ac4f484b5074d 0xac431980a30ae2))))) (q (q (q (q (w 0x15b402880d503aa 0x259439d861f0aea 0x187c31980a30c56 0x12d4466473b8ada) (w 0xe9c43d49e98722 0xe5c2458a36874f 0x147c1aa88d70972 0xa9c2b885750ada)) (q (w 0x1c0a153c05103aa 0xb540d5880f062a 0xeac32b88e102ce 0x28942f786130b7a) (w 0x103420a89ff0496 0x211c47681810832 0x12a443e820711ce 0xac415582a9054e))) (q (q (w 0x35439d89e903aa 0x28c2b8857500a2 0x3562b6861f0c66 0x1732103c26d0545) (w 0x22e2153c6330952 0x211446e89fd13d2 0xacc4fb82a710c2 0xe0431980d5056a)) (q (w 0x15b402881bf0c3e 0xa8a06ac0a30aea 0xeae24282a78c0a 0x236a20cc3770ab5) (w 0x1bc4151448b9312 0x28c24545718d2a 0xddc23d40a381aa 0x1174141861c8917)))) (q (q (q (w 0xe344c488c88b9b 0x27cc0c240d581aa 0x28c06a83550c66 0x28e2b680510c3e) (w 0x35616882cf0c39 0x141c1e8896b0e9d 0x276120809c830b 0x1212167c2e70fd1)) (q (w 0x25dc14642d18e82 0x1a5649b81068adb 0x232a378c4b70c65 0x1cee47d8633096e) (w 0x152a4b5c45908ed 0x12e24c4c28f0c06 0x198a4f4c397071a 0x254a2fdc5650bf6))) (q (q (w 0x23c05649fd89d2 0x2806274846a93ff 0x280e08881130d5d 0x284e25584410769) (w 0x187c2c7853d0af9 0x28de2868498944b 0x291e22f85090931 0x18a407b8461093d)) (q (w 0x293607b88ae9493 0x15ae2fa856b0bf1 0x259e493896708d5 0x822527c05f0f95) (w 0x1c32176c2ed05f2 0x1754357470d8f46 0x11041de4a518ba6 0x295629e857894a7)))))) (q (q (q (q (q (w 0x194252bc4350a69 0x167c46247338e66 0x269e4d3854894b3 0x200252dc1130261) (w 0x252e42088511296 0x14ca3b8c78b0ee1 0x14342994a5d8a1e 0x10ec29a4a5f885e)) (q (w 0x298e284852e94c3 0x275a532c59f1171 0x444087807d00fe 0x1f60b6815102a6) (w 0x206a533c5ff0cc5 0x29a647589230a02 0x9223b4c78b0ed1 0x45c1694a6b811e))) (q (q (w 0x29be2c488c094db 0x15f2538c5bd0ca9 0x11042fb4a73808a 0x1a2c0034a758b36) (w 0x4cc0358a028d17 0x126a53bc16d0262 0xba453b4a798a12 0x544040807f1406)) (q (w 0x5b435686b502a6 0x206332887280ff 0x159a0b6c0890159 0xb2c30e42e98a72) (w 0x1ad638487068d5b 0x512383c447015d 0x14e42b44a038052 0x29ee1b681ba94ef)))) (q (q (q (w 0x29e0218049014d 0x29f62df83690aad 0x29fe17d82ef0411 0xc1e0ff8205060d) (w 0x259a540c53d0aed 0x27743874967889a 0x15724eec36507a2 0x21a2541c6530c22)) (q (w 0x6ea542c81501da 0x2a260148a87843e 0x27220fc41f1279 0x16c4322409d8092) (w 0x178e2d685e28c8b 0xe721cfc355073d 0xd6429f439d86aa 0xe6e1aa839a8a7f))) (q (q (w 0xdfa232c35708c9 0xd4c1bc437f86a6 0xdee1a9837a86f3 0x12821bec35306f9) (w 0x16ac2e744a18956 0x24f62d689b88b9f 0x16ea4dcc62113e5 0x168c2dc45bb8b46)) (q (w 0x7360ce81cc8b73 0xd9213cc19f04f1 0xd341c343658696 0xe261a68388870f) (w 0xd8a2ecc5a50bb1 0x16942eb43638696 0x14ee2d3853a8baf 0x250a4f9c0ed1441))))) (q (q (q (q (w 0x1694528494387c2 0x236008808c9443 0x1a49dc19b1275 0x1a0400346898d12) (w 0x1e34380068d03 0x7f2343c6c903f9 0x1b3c0fe46c98d96 0x8e636a823883fb)) (q (w 0x9e2365c6e104f1 0x1c6c1e842798dc6 0x1b5638e83d08d9f 0xf42370c72107a1) (w 0x1c941e846e38e46 0x14ee3b1853a87a3 0x181a38dc78f0c0d 0x1ebc35946078f22))) (q (q (w 0x1c6e3d3871a8d67 0x1a9a34dc78b0d35 0x1d7c35b46a78ebe 0x1ac638486b08d6f) (w 0x1e02384c7a10e99 0x1e84343471d8f42 0x1b3e3d086ce8d0f 0x1a02390c7a30ef1)) (q (w 0x1e8c36446818f46 0x1b563d186d48d93 0x1c3a35ec7930d79 0x1e4c38b470f8f26) (w 0x1b763c386dc8e2f 0x7f2003c787000d 0x1e1c37041fd8f0e 0x1a663aa86988dc3)))) (q (q (q (w 0x1d22388c7550e21 0x1d5434447238eaa 0x1b8e3aa86e28d13 0x5236fc7010dbd) (w 0xd5c00a43db87b6 0xd4e1a9801486af 0x52380c8250029 0xd2400a47259156)) (q (w 0xd561aa80148693 0x521acc3590029 0xf8400a43d587aa 0x1d26450801487c3) (w 0x523a6c8910029 0x21dc00a4755912a 0x1d8e45980148ebf 0x523bcc8b70029))) (q (q (w 0x217400a47819132 0x1e2e45280148f0f 0x523c7c89d0029 0x1f2400a47919082) (w 0x4e00983e4802b 0xf92006c00d07c9 0x68429d40118022 0x14ee1eb894287cb)) (q (w 0x2622046c0090119 0x162c45f47938356 0x9c413789d68f43 0xa4414681a90f47) (w 0x166c1b683bc8f4f 0x4c45747af8882 0x1f2648a800d0022 0xa82412c6270af9)))))))) (q (q (q (q (q (q (q (w 0xfbc35748418df2 0x152c2a685a30422 0x19cc336892290bb 0x2246217852a90ef) (w 0x225637587690a95 0x51244cc70b06c5 0x113c4ea489d9512 0x199c49048a188a2)) (q (w 0x25e44db828c914b 0x86c4ce48ab933e 0x275a10dc6590cae 0x8220e1c1c30392) (w 0x2ba130c26104b6 0x2a240f888b380aa 0x36c34148b78346 0x2626309849e9287))) (q (q (w 0x29b24cec1c705d1 0xd1c130864104fa 0x6740cd81ea936f 0x144c22f811894a3) (w 0x3d406141198c7e 0x45413f8a8b88c2 0x9843ed4a8d818a 0x21b41304a8f922a)) (q (w 0x1c34e4a918f86 0x148423540f181e2 0x2a4e06d81068d3b 0x43402e80570d15) (w 0x9d41504a959526 0x21ba54cc0db152f 0xca440e4a9b855e 0x3640834a9d90e6)))) (q (q (q (w 0x2a7e320865681b3 0x42a550c3f900f5 0x6b41b14aa381c2 0xdea552c5490a96) (w 0x129c1fb829b0062 0x196423a84790c2a 0x2a9e22c80cf0cae 0x11d2554c1c70ad1)) (q (w 0x144c3e44aab819e 0x4c3af4aad8a2a 0x7b2557c00d0022 0x67c0cd82a30206) (w 0x2ac636386f9033a 0x1de2559c1c50545 0x2ad648e800d0022 0x1be0378063015d))) (q (q (w 0x42a55bc06102d9 0x20ba06fc05701be 0x2ae60cd81a10a96 0x1de24a1c0e51285) (w 0x3841504abb81fe 0x260e07d8982957b 0xb0419081fd0dfd 0xfe4015837a83fb)) (q (w 0x2afe067814508f2 0x33c560c4a708e9 0x11643f488791587 0x1bc55b88ae958b) (w 0x293607f8a4c958f 0x2b261a7834b08d1 0x3ec0298073014d 0x1de44af80610112))))) (q (q (q (q (w 0x1f7c222806f136e 0x29e5468301123a 0x7d60fa81f904b1 0x7e614d827b0575) (w 0x15c085803d03d9 0x1b6201ec6c70d52 0xfac12c85bb0e42 0x1ddc2dd49b78422)) (q (w 0x1740f64acb8d9e 0x9641b1822b159b 0x1dfc3be86df0e22 0x8442a383ef0b76) (w 0x1b7e2d18aca8a8f 0x2b2e17b8aa71019 0x2b3e2e2895f068d 0x2b2e2d582f71596))) (q (q (w 0x1b5a568c2110dbd 0x1c9a36bc2590d0e 0x2a92393c4290d9e 0x1ca438686d506a2) (w 0x76414f4ad38852 0x1be42a485510c06 0x2b563cb89290f3e 0x2b5e31283910931)) (q (w 0x2a9256cc2110b75 0x1c8456c8ad30b4e 0x2b4e21487290e1a 0xa8a535c32f14d5) (w 0x1aa437c810b03be 0x2b7602e810c95b7 0x2b6c06d80e50d02 0x2ae4552860315bf)))) (q (q (q (w 0xf34386872115b2 0x1aa42148ad30e52 0x1c363cb89290f3e 0x6143a986dd03e9) (w 0x169c2a541858a0e 0x16b412189d883eb 0x2b86157887295a7 0x2b8e116822b0549)) (q (w 0x7b2572c22d053d 0x432573c19d0336 0xabc4464ae983c6 0x8ac1744aeb90e6) (w 0x39456d422f845e 0x1b5c36c82730d02 0x62c0534aed84b2 0x248c46587df0ffa))) (q (q (w 0x8ac507829e814f 0x2b2456e8aed045a 0x1be435489791526 0x2bac316879f0f2e) (w 0x152c3b4879a95df 0x11aa578c5390c5a 0x25e4494854b0c02 0x844106862d0f2e)) (q (w 0xf3c453818495e7 0x20e457783cb078a 0xd7445043c595e6 0x229e564846b08e2) (w 0x37c3cb897915ba 0x21aa577c79f0d52 0x2bd64428af3855e 0x2bbe57a8aef0c59)))))) (q (q (q (q (q (w 0x21d211fc23f0f2d 0x181411f4af5855e 0x384316879f15b6 0x102c2b2423f95de) (w 0x6b41af854c95df 0x141c3a881850d06 0xf0456c8ad4830b 0x39430181850696)) (q (w 0x8ac54c82a5053e 0x1c8436e8259045a 0x1be4283874f0ea6 0x6163cb89290f3e) (w 0x1b5c36c827315bd 0xf341afc6a904b2 0x1dfc56c8aa48db3 0x1b760d6868b0e26))) (q (q (w 0x151e2a585470a99 0xa7c07286030dba 0x8b41158a99054a 0x24a43cf86c70df2) (w 0x1b6236ec62d0f2e 0xf341e186dd079e 0x616316879f030a 0x151c3cf86a915d1)) (q (w 0x8b4115829f0c06 0x6141e383cb06be 0x1e5c37c86c71252 0x20e4575862d0f3e) (w 0x1a2c3898362830b 0xf2e56e83c306bf 0xf2c28383bf06bd 0x36c56e868b0eae)))) (q (q (q (w 0x1544301835115b6 0x1aa401e89290a96 0x2bac316879f0f2e 0xf140c28211041a) (w 0xbd43fd41859072 0x78c2a3435f85ee 0x2b6c494810b0c06 0x1e7c3cb86a90d8e)) (q (w 0x8fc57580e10c5a 0x20e4291818509f2 0x61633b86710cd6 0x8fe3168a090f3d) (w 0x1e5c31643c580be 0x1a9c3ce862c8797 0x42c354879e879b 0xf140c245078c5a))) (q (q (w 0x2a9c3fe41858a46 0x151e1af88dd1246 0x42423581df054d 0x5ec2a3888c854f) (w 0x76457282588a8f 0x1dec56c854b041a 0xd841ae86830db6 0x11ac23886050c02)) (q (w 0x2b2415380e501b6 0x1be40bf8ab10a8e 0x26dc2a5420d8d52 0x2b6c57181e30c06) (w 0x96635486f90216 0x18041f48ad90a95 0x434235847103c6 0x29e053881c854f))))) (q (q (q (q (w 0x2b2454a877f054d 0x1e5c49489790d52 0xd8a153c62d0f3e 0xfac56c454787d2) (w 0x1dec38985470aa2 0x1c322a3c6830d16 0x78c2a383c70782 0x18b43cb892900ba)) (q (w 0x36c07282a7047e 0x19ac4bc820d04b2 0x18b43cf87971252 0x2ae212cc6770ce2) (w 0x19dc12c81f7136e 0x18b43cb89290ce2 0x96629c854883ef 0x7dc153c05f0219))) (q (q (w 0x24a43ae820d0a4e 0x1e5c3ce86a912f2 0x19dc575862d0f3e 0x2b320fbc66b0ce2) (w 0x8363bb8a3d15d2 0xf061e483c30851 0x15420c2c18503ed 0x20120fbc3ed07e2)) (q (w 0x116456043c3855e 0x151e2e2895e878f 0x195a36ccacf0cb1 0x61236dc29b0c2a) (w 0x2b1443d46dd8a4a 0x1c8614b86568e1b 0x8fa1f8c3f10a91 0xf34083474f83c6)))) (q (q (q (w 0x1d5e35481068ea3 0x8b419081f315d9 0x2b642a58603053e 0x77c003820d0dfe) (w 0x38411f805d00be 0x24a40fb875701b6 0x1be435486c7007a 0x2bac316879f0f2e)) (q (w 0x19ac48d86dd0e9e 0x19ac41c88b5030a 0x36e22c8478807b 0x16541c88445076d) (w 0x61646589110fbe 0x7d201ec6770079 0x116456141df8b46 0x7d6018835283e7))) (q (q (w 0x202c40681f30fc1 0xf6338803c83e7 0x241a106c1d10559 0x15c521422d8cd6) (w 0x2ce059846a8643 0x3400980110e91 0xf601e822c8dbb 0x1bfe0d6805d03e1)) (q (w 0x1d3e22c84a712fd 0xeda4dbc1db0545 0x1a9c0834a098b2a 0x236c06887629487) (w 0x2a96335888c9533 0x19ac4394aa7855e 0x43451f81f09563 0x19dc5538ab09573))))))) (q (q (q (q (q (q (w 0x1f2c0c88abe954f 0xbd422c8475094e 0x2b2c32c4ab1819e 0x2ac43e688db04ce) (w 0x41c07081f3030e 0x2341a941f386be 0x11cc2e2863f0192 0x195c4ab898108ea)) (q (w 0x111413384590cb2 0x1eec3f687fb094e 0xd7c0f987f70fd6 0x43402a805f0e1a) (w 0x126c289880483e7 0xe4c00880d701c2 0x11cc0648353020e 0x129c4ab898108ea))) (q (q (w 0xffc43c8459110e 0x221443d86830e3e 0x232a190c32110ea 0x11d4253870d8cd6) (w 0x62c0b647f788b2 0x2a6440d844504ce 0x99c046416d8fba 0x1de431f85c5088a)) (q (w 0x195c32c891d0fbe 0x11cc1b3816d0cd6 0x32422c870d094e 0x232254cc7f701a2) (w 0x2a640b6c2f702da 0x1fdc064810701c2 0x1fde316879f0d52 0x1fda54cc66b11b9)))) (q (q (q (w 0xc8454c805500be 0x434316879f0d52 0x4ac26b84e31526 0x294437f867103e6) (w 0x18b43cf86a90d8e 0x7ce33b803d154e 0x1d8a190c66b15c1 0x9f413f82090116)) (q (w 0x22440d44d79232 0x314083876301c2 0x2bc03984d70536 0x99c03788b7015a) (w 0x1fec3ee8191088a 0x135e02f805506be 0x822271c66b014d 0x190427187f784ba))) (q (q (w 0x19644cd85ab0b8a 0x17c08380e106be 0x1aa4363870d09ae 0x1ff226bc62d0f3e) (w 0x2a9408684d70cd6 0x2a9c316879f0d52 0x19dc0f984df09c2 0x22740fc403d807a)) (q (w 0x2b411d821a83e7 0x3ec030844500a6 0x7cc065875f0112 0x222c43c8a8d0602) (w 0x28ec44388050f8a 0x5fc0ba818102d2 0x202c13386d880a7 0x7ce46488c50f96))))) (q (q (q (q (w 0x2aba01ec5250079 0x19dc55241f9910e 0x138e25388ca89af 0x1de236cc45908ea) (w 0x129c49186571356 0x3840b684591196 0x1e7c354810701ae 0x15402f83210c5a)) (q (w 0x19ac36c80c901a2 0x135c54c823f0ce2 0xfa41f5876682db 0x3c44ce81848643) (w 0xd6c05984f90816 0x2b242388107114e 0x1e5c3ca89790eda 0x15456e891b1072))) (q (q (w 0x2ce316805f00ae 0x10041ad85650309 0x229c23886010806 0x1db43ae852708d6) (w 0x1e5c3ca879d12f2 0x15456e891b1072 0x2cc316805f00ae 0xf433583cd021a)) (q (w 0x99c3e1403d82da 0x14e33880528167 0x29c078c2670fbd 0x5d40bd86710cd6) (w 0xf601e805302fe 0x1e6a029c0e10545 0x1082053c62d0ee2 0x24421985db072e)))) (q (q (q (w 0x4c1aa416d8a2a 0x1b8c3be85b8830b 0xf601e822c8803 0x13e61a385470bf1) (w 0xf601e858b0459 0x151e12682530da1 0x1b662ee81d10af1 0x4c00680110f01)) (q (w 0x19ac476476791ce 0x127201ec03d0efb 0x127a3cdc629149a 0x2276314839301fe) (w 0x2482042c6970109 0xf434bc8890cde 0x239e01e8920916f 0x71c2a68a2f03d9))) (q (q (w 0x18fc32b49ab8a72 0x2a4e2e28658945f 0xa92552c03d118d 0x18fc3e44285850a) (w 0x257c2e280750caa 0x99c48a891f068e 0x10b421040758316 0x1f242ef80990716)) (q (w 0x1714320863f0412 0x245432c86570b86 0x13ec40c82f7154f 0x62c1a34aaf89da) (w 0x2abc48f4ab184ce 0x2abe49088e90cce 0x99c222818b09f1 0x22dc01e8aae89f3)))))) (q (q (q (q (q (w 0x101c2b44aaf954a 0x71c29c8587133a 0x9d418c89d69583 0x38402982a504e6) (w 0x7ac108854a8633 0x1b1c4948319034e 0xc663ba876f0df2 0x275e253845915ad)) (q (w 0x32431f808d115d 0x196423a86570b8a 0xbdc4c08aab122a 0x129c4ab8667123e) (w 0x1114133805508b2 0xa6a555c05f0fb6 0xdfc13e802f0062 0x17742e285c30412))) (q (q (w 0xe442fb85f9076e 0x24c0564ac38b2a 0x18fc0c882090f92 0x1fe42e285c30c82) (w 0x245427086590cae 0x1c641c3409384ce 0x1db454a8ac10ad2 0x14e43b087590d52)) (q (w 0x1dbc2b44759838e 0x14e439383870642 0xc8639683c10e32 0x20640c58075015d) (w 0x20d41ff8ac10632 0xbdc13388ad1226 0x1d60e38539123e 0x2a543508979114d)))) (q (q (q (w 0x1d6429380750642 0x2b0c48681c70126 0x2364333891f05ee 0x245448988351556) (w 0x2abc54d8903115a 0x17402a88e711d2 0x111445b826700ae 0x2a9401e805f0fb6)) (q (w 0x2bc0ad80a880eb 0x2401584a30202 0x1f241bf845f0016 0x17dc2fc85db07ee) (w 0x18941c889d7076e 0x1d42c18587121a 0x17c3ed8267088a 0x2a6c14e890300aa))) (q (q (w 0xf447488b7154a 0x42c49b84488127 0x15dc12182088633 0x171430886410afa) (w 0x1f22190c6590cae 0xe4419047278bb6 0xbdc48a86250b2a 0xc6607083188eb3)) (q (w 0x71c18c8aa71031 0x247c17b8759121a 0xc823acc8e90cce 0xe44333891f05ee) (w 0x2a6c04987588ec3 0x239c55288b7007a 0x1d661c883ba8127 0xbdc561476f8b2a))))) (q (q (q (q (w 0x1dbc2538667123e 0x111403a8587121a 0x15402f87db04ce 0x2a944738903122a) (w 0x1d601e88e9116e 0x24de21684370f91 0x245431285950ec1 0x275e333891e8ec3)) (q (w 0x199c48f82f71341 0x71c18c8819155a 0x2a6c03a8761121a 0x23a445b8aa50126) (w 0x1f2203ac8e7007a 0x111456340939342 0x1f6c5468267118e 0x5fc3fc88891032))) (q (q (w 0x5a40bd818102ea 0xf601e88e900ea 0x11d203ac66f1195 0x190432a47618192) (w 0x239e03a8878916f 0x1a94361833303dd 0x2a3633789068667 0x37c06c8add0d05)) (q (w 0x2a56337887281bf 0xdea552c01103e9 0x2a5442c4aa7801a 0x2aae37c8774952b) (w 0x1afa557c97908d9 0x4c55a46858d0a 0x12a42394ab5923a 0x11d2562c4591587)))) (q (q (q (w 0x2682563c4590952 0x28fc0854ac98602 0x98c3fb4a3f83de 0xf415a88e68fef) (w 0xe2c1c981849597 0x2b360648354830b 0x752567c45912ad 0x2b562be85770486)) (q (w 0x14fa56dc4450775 0x941d9453f8b5e 0xdfc1d94adf8776 0x2ba6064847695cb) (w 0x18c1b584390769 0x2bb62cf86328873 0x2be62578af78c42 0x126a565c03d1596))) (q (q (w 0xd5a57dc39301fe 0x23c0554afd88c2 0x19bc4764aff84be 0x2b2e565887d1603) (w 0x2c0e32b829708e9 0x18cc582c6090c1a 0xeea584c4b5160f 0xad45654b0b8702)) (q (w 0xfdc1bd403d807a 0x250c0e582a2961b 0x250e36886cd0d12 0x1ea238c36108e1) (w 0x2ae05580ad003e 0x10ac2994b0f811e 0xe7a589c5111623 0x16f43294b15882a))))))))) (q (q (q (q (q (q (q (q (w 0x29ca58cc63f162f 0x16fc2fc4a738086 0x90c2ba81d69637 0x10541ce424380a2) (w 0x118424f8b1d893a 0x3b44934b1f8c42 0x29ee1b78a7a9643 0xd9651e870b06c9)) (q (w 0x11e2039c073015d 0x6cc2ac470b88b6 0x28c2bc4b238b82 0x14f42ac4b258aee) (w 0x163c29e8556964f 0x2ca622c849e8b1f 0x11ca4bac9750ad1 0xb540994b2b88b2))) (q (q (w 0x2cbe1b68472965b 0x12944cc4b318962 0x2cd611d81d69667 0x14aa59bc4410bf1) (w 0x2cee2868b398856 0x12ac59ec4410a65 0x130c263846a967f 0x2d060748484898f)) (q (w 0x1bb25a1c9350f29 0x2d161468a439486 0x2d1e239802f08e9 0x21d25a4c59d0c65) (w 0xd345a04b4b8cde 0xd3c2364b4d869e 0x1cf44bc8b4f8696 0xa325a8c893169a)))) (q (q (q (w 0x19ac45a4b539346 0x2d5e33288b496ab 0x2d6649987950c59 0x2d6e22084ab0a55) (w 0x2d76066836f08f5 0x14c25aacb551135 0xe342bb4b5f888e 0x2d8e287852e96c3)) (q (w 0x10bc009800d0691 0x2d9649483ca8693 0x19625b3c221036d 0x18944bf4b6985fa) (w 0xd441a68aa892ff 0x2db617e865696d7 0x11e21a4c43b0691 0xdb423b45558aaa))) (q (q (w 0xe442208ade96df 0x2dce25383b896e3 0x170c572cadf15c9 0x2dd659b84410956) (w 0x1d0a5bbc2fb0ca9 0x25bc5a648419082 0x2de6349876a92df 0x105424f4b7b851e)) (q (w 0x1b941464b7d893a 0x9b455e4b7f8f1a 0x2e0e38d86f29703 0xd225c2c4b308e9) (w 0x9b438d43499152 0x2e262c98632970f 0x3a42444b8b8c3e 0x2e025c6c34f069a))))) (q (q (q (q (w 0x6542984b81863a 0x225c4b78892971f 0xd2c1a784ad0966 0x2dee0d58b7a92df) (w 0x12725c8c5990c65 0x1bda5c9c499009e 0x12bc3194b958d6e 0x18842568632972f)) (q (w 0x2d465a888969733 0x19545cdc2950ab1 0x16f42e1837a973b 0x20fc0e386e6973f) (w 0x2d2c1a7834d056a 0x129c4c046e7916a 0xb9c1464b4b88b2 0x2e8e26784749743))) (q (q (w 0x195a5d2c2d51341 0x2e4a5d3c1230592 0xa825d4c6090c26 0x2e820a8c151172a) (w 0x12c45a84b9584da 0xbd409f4b518956 0x2d4442d4bab832a 0x2eb65a7889296a3)) (q (w 0x26425a8cb51111d 0x1141ab4baf85ee 0x272c01183b308ba 0x11043d7836d1662) (w 0x27bc0834bb1911e 0x28e24f7c34b069e 0xd3c0c687c700be 0x27ba3e3c1690696)))) (q (q (q (w 0x224c3e3880701c2 0x216c5a881691762 0x18fc00883488f8f 0x2d5c45885bd0ca6) (w 0x22a429a843b085e 0x1f1e5a887c70693 0x22a61a5834f1361 0x225c070850f100d)) (q (w 0x1104295868f13de 0xd240b4834d111e 0x223a1a4c85b16a2 0x185c1a488931662) (w 0x166c44743498f8e 0x29c5b543498692 0x1f1e2c5862c814f 0x201e5a689330f2a))) (q (q (w 0x1dbc4518585014d 0x201e2208807112e 0x25fa4d8c45d08e9 0x224c06b889708b2) (w 0x24cc454810b1682 0x228c3cf87950d52 0x1542c580a70c5a 0x227c1a7834d100e)) (q (w 0x110429a81690692 0x29e447885b16a2 0x26d21a4c5bd116d 0x2e4c1aa48078a12) (w 0x22a61c683b2913f 0x26d623986130ca5 0x41a4f7c331056d 0x1d0c354853502d2)))))) (q (q (q (q (q (w 0x223a51ccb8d01d2 0x225c31086330b3e 0x216c29584ed1472 0x223a51cc0a7115a) (w 0x216a51cca390882 0x29c4568a3912de 0x1b9c30f88a2814f 0x29c44d885b0c66)) (q (w 0x1b9e57c88970b3e 0x25e437384b51759 0x2be444b8b4d0e7a 0x2d52373c88f10b6) (w 0x29e37388ad014e 0x2caa373cba909a5 0x117c24e485b86da 0x156c5b385569147))) (q (q (w 0xab251cc61712df 0x87c0db4b2b8c52 0x2d562e0855896a3 0xdfa5abc0630769) (w 0x2dae1d98adf07ee 0x1d525c6c94d0545 0x235c008800d0026 0x12741cc8afc91af)) (q (w 0x292a57ec6250936 0x1141cf4a4b8706 0x2eb61d983bd082e 0x27923a7c6250e9d) (w 0x12cc31949e58c4e 0x2ece01881b69763 0x15645dac557043a 0x26443298611176f)))) (q (q (q (w 0xc043f44bb98b7a 0x201e22f88069777 0x2ef621584350021 0x3a45dfc94d0541) (w 0x41a5e0c933126a 0x1e8c1464bc382d6 0x3be0778ab28f47 0x1541c08adb0f7d)) (q (w 0x29440f6856904ae 0x161c37a86c30ee2 0x187c41c8831138a 0x67c0ce859f0c66) (w 0xad441181a10336 0xa8a528c2b11042 0x2ace07486958d2a 0x12bc416882b0302))) (q (q (w 0x208c4108a51096e 0x67c0ce82b50562 0x2b6e337883894a3 0x2f1637b84d1124d) (w 0x209a5e3c6751059 0x199441a4bc98b3e 0x2b3e2538ace9797 0x20e25e6c66b1069)) (q (w 0x19ac4164bcf8cd6 0x2f4e332883897a3 0xef25eac66d1069 0x74452a4bd7888a) (w 0x2f66336883894ab 0xac441a82af1046 0x27164e2883897b7 0x2f763168b430545))))) (q (q (q (q (w 0x1c025efc19f033a 0x1c0600680110026 0x20c25f0c4470a69 0x126c1c083910ad2) (w 0x20ac3ff84ab0a1e 0x35c07480e10eda 0x6743168bdf0f2a 0x209c5ed88210342)) (q (w 0x82412e8b3697bf 0x184432085590366 0xbdc41985bd0caa 0x209c2c18bd91046) (w 0x162c4174bd997be 0x20d25eccbdf17b2 0x29c25efcbd9056a 0x2944319882f0c12))) (q (q (w 0x20d42c18827096e 0x182c5144be397b2 0x12dc5288633105e 0x20d42c18be3052a) (w 0x2712528c82717b2 0x6740f686bf126a 0x208c528819b033e 0x27165ed882117be)) (q (w 0x14d441581690d1d 0xeec41486210702 0x12dc2218b070c66 0x15402f88270f7e) (w 0x20d45ed8821138a 0x167c41a47bf97b2 0x1efe41387bf17b2 0x208a4e2c0e90545)))) (q (q (q (w 0x27ec2414a51856a 0x67c0ce8ab293f7 0x20b415a88230302 0x2ace5ed88210f7e) (w 0x20ac583c621172d 0x28ca5cbc8271566 0x12bc4134a338366 0x16645654bd99056)) (q (w 0x20b45cb8ab3056a 0x2f3c4164ab38f7e 0x1efe55988350f7e 0x18ca559c5931731) (w 0x18842568acb9792 0x20dc15a8823178e 0xfdc1bc4b978f7e 0x67c226871a978f))) (q (q (w 0xa645b74bcf8342 0x161c413882f1396 0x1544c3882697bf 0x2f7c2b48ae70702) (w 0x182c306861f1062 0x2f3c41484b31762 0x1efc41b81a10c6e 0x1bd43b886c30de6)) (q (w 0x2e5c41580e90546 0x67c0ce8bdb1042 0x27124c3cbc91072 0x20da573c19f033a) (w 0x261c41687bf0cea 0x137c4a9498794a2 0x1efc5e9883692a7 0x20d23dfc987106a))))))) (q (q (q (q (q (q (w 0x5dc086498797a6 0x2e5e2c4862c94a3 0x67c3df828f103d 0x2f4e4cf8bcf8336) (w 0x12c45edc1950a69 0xacc4c34bdf8882 0x20b45e48bb0930f 0x19cc41a86230cea)) (q (w 0x261e41489871046 0x6744c389c51041 0x6765e986f3033e 0x26344c3c97715cd) (w 0x27163df881f0336 0x1e3439b864908d5 0x113452086e50dda 0x207c0d0819f033a))) (q (q (w 0x2c5c417419d8f7e 0x18b42c58635106e 0x674520899f0f2e 0x207c0d0819f0f1a) (w 0x26ba0d0c44d0f7e 0x68441a464985aa 0x6843728a408343 0xa2a0d0c7bf103e)) (q (w 0x2b6c4114a41932e 0x6844e288210566 0x18cc25b882697a7 0x188c5e9882d1792) (w 0x6860d089c51042 0x208416a89870521 0x2ec430486230cae 0x20a43df881f0336)))) (q (q (q (w 0x261e0ce88370342 0x66c0cf86091481 0x67441b87bf103e 0x18cc25a8826833b) (w 0x2b9c379899f033a 0x68441482b31042 0x261c56d882c833b 0x1b020cec19d1046)) (q (w 0x2f240ce482192fa 0xf2e4cf83ca833b 0x2f524bec40f0a69 0x12c429a4987833a) (w 0x290641389c58882 0x2b6e0d08829031e 0x6860d08a411051 0x6543f189c31785))) (q (q (w 0x2b6c3ff80e30342 0x1efc40f819b033e 0x20d44c3882317a2 0x189c52a419d833a) (w 0x6760ce88388343 0x20ac3108acb17b2 0x20cc38047e3833a 0x17e420885e28e03)) (q (w 0xc41bc44118be2 0x170c21d85f88fff 0x17142ef82089053 0x1c0421785f90bee) (w 0x19b441187f71052 0x19043f188351066 0x1f8c5e647018c7e 0x14d402a8a229047))))) (q (q (q (q (w 0x20c425584410ede 0x2c5c4178585104e 0x1bb4353819d1056 0x18b4411882d0e02) (w 0x67c147899f0f2e 0x20d43df881f0336 0x2f3a0cdc8390fc6 0x160c3f188350796)) (q (w 0xbf44d0419b8336 0x66e0cd8836833b 0x20e40cd87e31795 0x67e1a883e48337) (w 0x1eba1a8c4a710b5 0x161453b43cb8962 0x1c0630f8b2487cb 0x2c7a3d7c58515e1))) (q (q (w 0x12ac59d47bf801e 0x207e2c389aa8fc7 0x146628c83dd0a35 0x146e2bd860b0afd) (w 0x1d822bdc5871339 0x16645dc457f88ba 0x16242c588fc8ec3 0x135426e83d09047)) (q (w 0x20ae29c89e2904f 0x196436d86130aa9 0x155606783010cae 0x6ea416c0131549) (w 0x184c11084790062 0xc044cd86db0cb2 0x2d94415482f819e 0x22ac3cb48318b0a)))) (q (q (q (w 0x1a140f548338c5a 0x71c2c3822f046a 0x9b441042358af6 0x114430346858356) (w 0x2b6434483630c72 0x152c42e801907de 0xec377876b0a9a 0x1ddc34281ed03d6)) (q (w 0x29c36886870e22 0x161c2b48ac1053a 0x9b411a8539038e 0x66c2bd85a50356) (w 0x18f422b8606846b 0xd8c450860688af 0x1c7c36f870f0c76 0x226231cc19b07de))) (q (q (w 0x115c3038a3d089e 0x84411a86390c7a 0x1dac2a6854b07de 0x2b0414e80a70dde) (w 0xec0f5857b0b4a 0x71c2c3856903da 0x1e3211ac19b0a72 0x66c1b2419f833e)) (q (w 0x171413285f886cb 0x115e4d18290889f 0xa8a303c4f31119 0x3a44b34639838e) (w 0x97c3e2463b90b2 0x41c2ef817f0bee 0x7e42e2842d0412 0xc0431f86410cb2)))))) (q (q (q (q (q (w 0x13843f4899b1592 0x1d0c35488870c76 0x12dc43f8607124e 0x167c158885901d2) (w 0x18ac4b284af10fa 0x2c0c481288c77 0x2a240dd8143028a 0x50e31f899a8253)) (q (w 0x18f6319863b10f1 0x18f436fc59f10f1 0x1962387c99b0c12 0x24cc5c6471187ee) (w 0x2c2443c4821926a 0x110c29a48358dbe 0x28ec3e2887f106f 0x1aa4083816902ee))) (q (q (w 0x20e607487e90e86 0x13b4303896d10fd 0x21e431d8839124e 0xac442c80e90e1e) (w 0x18f2303c83510f6 0x1b7c303887d0c42 0xa3c5bc854c8c0f 0x14c422084bc8c77)) (q (w 0x251c493463d8a5e 0xb0c14f46df820e 0x15ec47842c18582 0x3a4084470f90ca) (w 0x8b611688ee906b 0x196236ec9010db9 0x14aa17fc5c505fe 0x275241cc4410962)))) (q (q (q (w 0x249c24080dd0706 0x344566485b8336 0x3ac13a82a29133 0x1f1c4108794928f) (w 0x2d64493496581d2 0x267633388ca930f 0x23b24d1c6651569 0x20724d5c4fb09ea)) (q (w 0x26ae4d5880f09e6 0x248a4e1c6651039 0x278e33889d58cd6 0x23ea452c8a5123d) (w 0x177428d4a238cca 0x3400980149477 0x14ba3ecc7d90022 0x10ec298497d92fa))) (q (q (w 0x29062528472947b 0x1a4c52ac9290f25 0x29de316879f0f2e 0x2a9602080450935) (w 0x2b2e3128391148d 0x2b3618e80ed0549 0xe2256dc36f16ad 0x13fc3574ae78e32)) (q (w 0xa32578c19b09fa 0x185c23c4b0984de 0x1f60cd807c963f 0x288203fc19b00fd) (w 0x66c3d34a218336 0x70e0cd81c28f4f 0x1a42ec19b10b9 0x66c34040078336))))) (q (q (q (q (w 0x22860cd88a08d03 0x1a0a345c19b0d15 0x66c34446838336 0x1b460cd86d08d13) (w 0x1b32369c19b0da5 0x66c34346cd8336 0x1b260cd86c88d0f 0x1aba453c19b114d)) (q (w 0x66c2a346af8336 0x1b5e0cd86d68a8f 0x7f206fc19b01bd 0x66c4a141fd8336) (w 0x66e0cd87a29287 0x21a23d1c61f10d1 0x1b42592c8670b0a 0x1a0c3c24b578d12))) (q (q (w 0x152c1f785ba8f0b 0x2d660d585391056 0x17ce11082170be5 0x1b7a5b2c61f1221) (w 0x443c74b7981d2 0x2e3647a8013001a 0x2ee62e184370bdd 0xd1a5e4c68b07a1)) (q (w 0x180c2b34bcb8322 0x1be45e6c76d0546 0x12725e7c79f0f2a 0x2f46230862901ee) (w 0xa3a5e9c5bd0bf1 0x18543294bd58356 0x5c40bb87e097b3 0x304267812697c7)))) (q (q (q (w 0x2bf41ce849a824f 0x2f9e07186de97cb 0x8141824be982e6 0x841da4beb83fe) (w 0xa825f6c36f08f6 0x120a5f7c26d01d2 0x28425f8c50101c6 0x1e7c3cb869312f2)) (q (w 0x2fce33289189423 0x16ac2d684410bdd 0x155c3ff855897eb 0x2fde2d785ab07b2) (w 0x15da5fcc6711231 0x16bc2d6857900a2 0x1c7c38b838897f7 0x16ac2d8865497fb))) (q (q (w 0x30060e389e097ff 0x41a51ac1c71469 0xad45d94c0381c2 0x80c2cc85570ab2) (w 0x2fe2101c5af0b56 0x2e342d585b10ca6 0xf661f183d907be 0x23121efc1710215)) (q (w 0x2fd41ec43e386da 0x166c46243d997ee 0x155a1ecc3d917eb 0xf8c2d785ab17ea) (w 0x80e101891507b2 0x24021ecc6a90211 0x71c4b242038406 0x24745ff8bf287c7)))))))) (q (q (q (q (q (q (q (w 0x19742bd4901867e 0x1afc49a876d1802 0x71c0d581eb0cbb 0x6ac34281ea92cb) (w 0xad44368851038e 0x80c2c3824b0566 0x27da101c901122a 0x65c29a46858566)) (q (w 0x80c2c9890a90a3 0x15e45fd868490db 0x187c2d785ad10da 0x121a101c2031216) (w 0x1a2c57345af81d2 0x80c48089148d0b 0x16ac2d886528407 0x15645d985568b63))) (q (q (w 0xbc05b835490db 0x240622c8a40816f 0xa92485c459168d 0x152a520c3e508fe) (w 0x4fa109c213042a 0x2462013c141004e 0x80c44386690b62 0x161c4b24203923a)) (q (w 0x9bc13881c28b63 0x246652083e2910f 0x17c24b2c0510739 0x290610185ab0b5a) (w 0xa2a573c1a30521 0x29645204bf38356 0x290433589149483 0x6da47ac8f5123a)))) (q (q (q (w 0x11044624915805a 0x16ac2d685f511ea 0x13cc2d742038406 0x143c252852c8b57) (w 0x16be34387768b5b 0x15323bbc0dd0211 0xf92462c1ad06c2 0xf420e4c1c9070a)) (q (w 0x71434148f589fe 0x2534147491d8d9a 0x374073868a9483 0xec01c83aa94b3) (w 0x110c25e403981d2 0x1b421d5c5310a5e 0xab2185c3130616 0x6943d343138c4e))) (q (q (w 0x3342454bf58522 0x122e0d586ee819b 0x2fde02b80e70211 0xe2401d803f03dd) (w 0x5cc071875097f3 0x1a2c1c2848497f7 0xfc42344bff94b2 0x1b2c3c643f186ba)) (q (w 0x17620fdc5a903f6 0x76417483e5080e 0x1dfc3c48ad90f5e 0x7665ff866d045e) (w 0x268440e85111569 0x14c443b822f8602 0x1ff447d866d0882 0xb14161833702d2))))) (q (q (q (q (w 0x1304262878d04f2 0x2ffc344874b09d6 0x19b429c82871266 0x141438487448587) (w 0x1214263840509d6 0x19b416180dd124e 0x1e54499879f0d6a 0x11ac1f6834b17f6)) (q (w 0x25e4226846d06c2 0x1db40e4862d0f2e 0x2bba161c62d0f2a 0xf44174c85b0706) (w 0x37452c800703f6 0xb0c0bc84db0ea2 0x24cc29c81c90ce6 0xd2c14387950eda))) (q (q (w 0x11b41b0846b07da 0x18b43cb8979089a 0xf9633689108587 0x2b443d742c38586) (w 0x12140f184c7080a 0x76406e8777124e 0x1db4499879f0d52 0x11ac1f6834b0f2a)) (q (w 0x25e4226846d06c2 0x1c7a0ecc62d0f2e 0x1c34181fb05d2 0x1e3b68933089a) (w 0x217432582770f19 0x12140f184050f5e 0x1c06e8777124e 0x14e40e481d909b2)))) (q (q (q (w 0x24cc494879f0d52 0xfb41a587950eda 0x1134236836108d6 0x934316879712f2) (w 0x1b843a384ea83b3 0xb0c0ec83e483c7 0x1d2c27541d9850e 0x12142408a59098e)) (q (w 0xfb41a587951266 0x25e4226846b08da 0x110425d41fb8f2e 0x2072126c3b9076e) (w 0x19b431e87df031a 0x11f423382778c56 0x12ec5eb87d08587 0x5e4086805f0586))) (q (q (w 0xe0424081fb09da 0x11f4233862b049a 0x1e54499879f0d52 0x1134236835b17f6) (w 0x1654316879712f2 0x2fe41e484ea8587 0x5e438c874b03f6 0x154084810d14b2)) (q (w 0x1e7c36386a90586 0x11ac23683ed0696 0x18b43cb8979089a 0x11b41b086730ac2) (w 0x18b43cb8979089a 0x13b413b88fa8587 0x15412683810902 0x18ac3368335021a)))))) (q (q (q (q (q (w 0xe2213bc59508fa 0x1d2c174c4eb0792 0x39c52c81790e32 0x93402a8109021a) (w 0x9da25dc47d0702 0x24cc3cf86a908ce 0x11b41ad8bfb0f2a 0x18b43cb8979089a)) (q (w 0xba40fd427784ae 0x29640bc87190e96 0x1aa4084810d01ce 0x11b41f6834b0f3e) (w 0x1e5c4bc844d08d6 0x76413b82c283f7 0x18f411787ea83b3 0x5a40bc84c10cda))) (q (q (w 0x18ac3bb810d000e 0x1e54143847d08ce 0xd2c5fd879f0d52 0x1134235846d07da) (w 0x22f4316879712f2 0x9de0c68534845f 0x8bc161ca4f088e 0x12f41b086731192)) (q (w 0x202c233862b08fa 0x113423688bd17f6 0x72429c879712f2 0x8be31687950eda) (w 0x19cc45e82c303f5 0x18ac23e84bd06c2 0x11b45fd880b08ce 0x18b43cb8979089a)))) (q (q (q (w 0x76633b81d9045e 0x15ec4a385a51791 0x77c36a41fb838e 0xe244a3871503b6) (w 0xd8401c81fb0d0a 0x11b441a84c707da 0x1e7c35486f908d6 0x1db43cb892912f2)) (q (w 0x11345a08405169a 0x1e5449980e9124e 0x7660ec80398c5a 0x8be43882af1115) (w 0x7bc2b1866315d5 0x268428881f88587 0xbfc10442e98c7a 0xc0417483470656))) (q (q (w 0xf0c40145638406 0x18ac161824b0ac6 0x1f9c15787e88587 0x21fa161c2c30d6b) (w 0xb0c365c865055e 0xb0e0868169045e 0x62418082af05d1 0x63c2b143c38786)) (q (w 0xf0c42c88031522 0x8bc36586b50c56 0xb1415f82c300be 0x136c26c878d04f2) (w 0x119c23584d5098a 0x1aa40ec828708fa 0x3743d6879f0d8e 0x24cc240898701c6))))) (q (q (q (q (w 0x1e5c4bc85390f2a 0xb0e260844d0c5a 0x1a1e1c2f71775 0x23141f886890586) (w 0x1e54143844d0a72 0x18b43cb892912f2 0xb0e4c380e701ba 0xc82162c2c504f1)) (q (w 0x1654156857715a6 0x2164441827b0c4e 0xc822b1c20310f2 0xabc434885f0b2a) (w 0x158c17b89950c12 0xc24162878d0a6e 0xe043d682870cc6 0x80c499844d0902))) (q (q (w 0x16540e88a3a858b 0x220c101865713b2 0x12041c0887910b2 0x26543ca8933089a) (w 0x76457582c50c6a 0x1a14203868901ae 0x1e5c4bc846d06c2 0xb0c4c380dd01ce)) (q (w 0x1e54499844d0902 0x199444642c38c5a 0x199457082c59116 0xb0e0ec82c3045e) (w 0x7b40f8822b0399 0x1f145af887e839b 0x14de2218530880f 0xabc42f87c310ca)))) (q (q (q (w 0x1ad60b484068ac7 0x14840b484ed0ac5 0x1d4402f85210d6a 0x131c00380dd0eee) (w 0x1aa40ec828708d6 0x72416184ed0f3e 0xfc446287950eda 0x1e5c4bc89290a72)) (q (w 0x209a35ac44d0c5a 0x13c43a886cb94b2 0x25e4226846b0a42 0x422278c62d0f2e) (w 0x2964345870980ae 0x1d1e27f888c8e33 0x1c5424280050711 0xf4436a8a590e32))) (q (q (w 0x1aa44428747000b 0x131c3ca89330f3e 0x1134235846d07da 0x1dde316879712f2) (w 0x2bcc00284ff15d5 0x24cc3cf86a90eee 0x11ac1f684c70f2a 0x25e4226846d06c2)) (q (w 0x21c2002c62d0f2e 0x1ad40024777855e 0x29a002c1d90586 0xe400242c395ea) (w 0xba2002c1d90586 0x78c23e862b0982 0x19ac323888510fe 0xd9456e8169111a))))))) (q (q (q (q (q (q (w 0x1e7c35484670706 0x12041a680e701ba 0x11b41f687951266 0x1e5c4bc844d08d6) (w 0x261c07188050c5a 0x76606e83648073 0x24cc240834d01ce 0x6fc2be42c387da)) (q (w 0x7443c81ed0b22 0x189c29e82c30032 0x113424083811106 0x3a442c88811266) (w 0xba41e1803885d3 0x25e4226846b08da 0x1e7c36389870f2e 0x2f4a01cc62d0f2a))) (q (q (w 0x1f1422182e98b36 0xe4270817710fe 0x1aa456e88791102 0x6400e81f10496) (w 0x3743cf86c706ca 0xd3423583ed01ce 0x11b43ca89330902 0x18b43cb8979089a)) (q (w 0x19944454039930e 0xe644680390787 0x7456e833503e1 0x11b401c82c30032) (w 0x1e7c36386a908d6 0x1e54226879712f2 0xe600289870c5a 0x196415785bd10cd)))) (q (q (q (w 0x261c07482f70d6b 0x8bc3328ae08f13 0x261c07487890662 0xd9201cc0050072) (w 0x1e2606e822f8696 0xcd444287470d9d 0x148432384eb0e8a 0x101a162c335058a)) (q (w 0x13b4162817902ee 0x1b1c00e81f10696 0x2b7429081690032 0x131c5fb83ed0f12) (w 0x1e7c354800508da 0x1e5c4bc844d08d6 0x1b3a162c0390c5a 0x2b84435874509fe))) (q (q (w 0x101e32382af09d6 0x1b843a986650a09 0x13fc57985058a42 0x1484203877715c2) (w 0x101c0bb8562880f 0x2b740b48521058a 0x1407480e30f12 0x2fdc01c84c709da)) (q (w 0xfb41a5879f0d52 0x25e4226846b08da 0xeda162c62d0f2e 0x23cc3eb84430b36) (w 0x14844ee88ff1186 0x101402a805d00be 0x121408487510702 0xd6c1a583ed058a))))) (q (q (q (q (w 0x1134235846d098e 0x25e43cf86a9000a 0x18b43ca89330f2e 0x65440840058072) (w 0xc043fe4039830e 0x641b242c59322 0x101400c89dc880f 0x4322b1c4850212)) (q (w 0x1aa427885210032 0x1134236846b0f3e 0x13c6316879712f2 0xfb449384c70ac5) (w 0x1486226846b08da 0x6ac327c64f0521 0x4b414846cf94ee 0x1d1632682908dc3))) (q (q (w 0x1d1e31580050579 0x1e3413c82bf0fed 0xbf434283470a72 0x13ac3f283c9098a) (w 0xca41a68689089a 0x212442a818f1076 0x4c3c842798406 0x20a40318061057f)) (q (w 0x142c1338595076e 0x5dc3e084430a62 0x21340c7835b021a 0x110c50440638406) (w 0x18c02a805f0f82 0x216c1e8884d07fe 0x2154421827909b6 0x1aa442788011092)))) (q (q (q (w 0xe0407180e90f3e 0x3740738a590e96 0x24cc240834d130e 0x11ac1f6835b0f2a) (w 0x1e5c4bc844d08da 0x8542dd40638c5a 0x29dc0d582158522 0x1dfc3cf869300c6)) (q (w 0x24cc240834d14b2 0x11b41f689870f2a 0x1e5c4bc844d08d6 0x261c3ca82c30c5a) (w 0x25e4226846b08da 0x215a031c62d0f2e 0xd9436782798cca 0x11ac23683ed00c6))) (q (q (w 0x1e5c4bc879f0d26 0xd344c380e701ba 0x1e54499844d0902 0x142c15f40638c5a) (w 0x2ac298841d0112 0x2a0c3e085c90886 0xbec3f281b702ee 0x2154194834705fa)) (q (w 0x200442488431096 0x22610181691076 0x1a1c39183cf09d5 0x83c17586fb0dfa) (w 0xa3c148826f025a 0x4b612583310112 0x8ac096874504f1 0xd8400e81ed03e2)))))) (q (q (q (q (w 0x11ac236835b07da 0x18c00b805d15ba 0x261c07480e30e8e 0x1a4c36386a9089a) (w 0x18b43cb89790f3e 0x1e242b14063800a 0xd2c5fb8933109e 0x169c138878c825b)) (q (w 0x42429084070b52 0xd2c5fb81d884f3 0x2fdc499812d04f2 0x11b41f6834b098e) (w 0x215a096c44d08d6 0x7664278a5911ea 0x5a413cc5370f81 0x764084875100be))) (q (q (w 0x131c27688491086 0x11ac23683ed0696 0x1aa43cb8979089a 0x16ea15fc62d0f3e) (w 0x9c410987190efe 0x6ac2a1828f0522 0x24a434982bf14ee 0x11ac23683ed0696)) (q (w 0x1e5c4bc812d089a 0x18b43ca879f0d52 0xb0e27f8856857f 0x764084805f04f1) (w 0x1f944248843032a 0x1d1c15f89fd0d9e 0x131c1a583ed025a 0x1aa4226846b08da)))) (w 0x1e5c4bc879f0d26 0x13b4002862d0f2a 0x12d80c6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,815218059987574869),(3,309052791132707841708386536293634101726974730301390852),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,657604719426961424),(19,846764701413228677),(28,869283249305419806),(30,125356473065558),(41,1396146124410372127),(49,4464580492981825101909),(55,62871559003799854209179781),(57,62870636653085369849487496),(58,13422567489),(62,389300641935207681905832873525591345864708),(63,4683326650489069047411050351887272877389692945),(64,100063947726902),(66,14462598659849064669190),(68,2185735757354463968468794711776386399405875230),(70,38884340957047103400135936313234882695),(73,9335169513865214394488),(78,113260906021007),(81,1121523314164293729),(83,1491011),(85,515044718053547161499015979150),(89,869294795519344656),(91,896324638145159302),(102,1031443076219117701),(106,1108009767241474203),(108,153933775626259),(109,118211795779732),(111,1788082988123422751),(119,1396163716932059143),(120,106114751381520),(140,1139531116677685405),(147,116010960257179),(148,4624946528543653260316782477156500),(150,4464580492981355323396),(161,139102919237789),(168,232751467765222564116929134614),(182,1040449725315408017),(194,70730204196258027646017668),(205,6247244621162532862840330510188548),(206,139101979811997),(207,124836643967869845626306610),(208,8781695141208258961583),(225,262474420603587145679784525828),(228,13208413748962578325511),(230,732949363142068962167430905862),(239,1603340298196131876),(241,2515281263158786803703400460992540),(249,60453412270708609819852816),(250,108312969494662),(251,13134550210374026240036),(252,981897982156210240),(253,3992255357787822697985852923646059699979206660),(254,311992928795602618697247981598),(257,235),(259,1396146124611698710),(262,74357461157846294518423702),(265,13134550210374361653293),(266,110023613337786942260420644),(269,1139539361203101870),(278,125359358943332),(279,3689691126247949647876),(282,7261835529744121302002566739296260),(284,125732343802867218601263118),(287,66527433064456),(289,16040648871),(294,614088385079247602024996962440),(300,13134568226422474448964),(304,1053948428160475281),(315,1013428677374107793),(322,2287643984012358369288),(329,2793753),(339,18790744081),(352,1396149423549374502),(353,810700165568127028),(354,1139536611953852444),(359,7084252354570109820981),(360,1400667318371532822),(372,1139536613766406320),(374,1053948428361777309),(377,1139539361270186141),(383,16980025517),(387,1135011022027219100),(389,14905541226988472623148),(393,8523251546600273920150),(396,4685720713594600153096),(400,76473634942679432056848572),(409,10367538579524370612232),(420,139103590383803),(424,125908511531209),(425,108311694327940),(426,109411205955716),(427,116008275722372),(428,124804368744580),(431,869298644079050780),(433,1459212463857246212),(434,30225949706249592599789572),(444,954875284611965060),(445,1026932878649892996),(446,1026937276696404100),(447,1026937276964839556),(451,1468220762757849094),(452,1468229558850871302),(461,963883583378350214),(462,1035941177416278150),(463,1035945575865442438),(465,136901345394752),(467,116561118240852),(469,74961702850856957378822289),(480,184724061036560),(481,1135012667737448512),(482,66527433064465),(483,118211795820692),(485,1031448024021803144),(486,18858582120),(488,15053020595190753755202),(490,112709740839044),(492,29058318344),(493,113809252466820),(495,1261024939570503688),(496,120406322233476),(497,4464575992130976800823),(498,126451958202433),(504,881516070503235683983752314957),(512,269902968788186869195566759980),(515,30225949706249592599814150),(520,1062977070844739758),(524,8560320698775009263749),(527,131401304367238),(540,7969916788280344584325),(548,1396185707164516383),(551,1139538263033618577),(555,187470759501860),(562,981902380739747986),(567,227806659927749087301925576716),(568,1531279404817883141),(581,238051045859381),(582,26297162157928486757777430),(585,153938137980950),(589,999917878962077846),(592,1013428127551529110),(605,14062228296465081499639960920905423510245629602102610517041156),(611,186923352809557),(616,3514711),(619,12885893217),(625,119311441764478),(632,299613529878641482926800937026),(636,626468390599044454747500437649),(642,170161290184076133289652332284263153279006),(643,544992731664138248),(651,1121513960731312182),(652,123160269340830),(653,1071984270166769830),(656,6937425968304303876752357196316694),(669,1139531116745236680),(671,15436906723),(675,1819512527936503857),(682,1139536614101786781),(693,1062976519612530855),(694,170978085085234),(696,1860016886029533206),(701,1612349146651205687),(703,118761551470739),(711,1121526065091354820),(725,12618144956902162350135),(726,8302003224201131196575),(727,1643872141999194156),(728,4685936921012873895984),(732,1639370194458083372),(733,1639378441399271468),(742,9224480046622218576019),(743,1135037413527748780),(747,1648378493358686254),(748,1648386740299874350),(753,131407076245678),(761,1071984268623061157),(765,7748766872050519959116362566647870),(771,1139547607808778304),(796,1396172513025081366),(797,31435797993673398306619428),(798,9150598492536249680032),(802,138555311210682),(804,16979435581),(807,11363757359288130379812),(814,10957937993567776989237),(830,1134975282328625239),(831,1265559329550417942),(832,1769950938648330244),(833,1787965337157812228),(836,1823994134176776196),(837,1842008532686258180),(838,7748447747163028619411),(839,391859901523484704),(840,3514653),(841,3547445),(842,247725469846470678),(843,136352327729249),(844,3318031),(845,3481873),(846,12544222871518857281569),(849,3449113),(851,3514649),(852,3547417),(853,3416349),(854,9076816013242291151026),(855,262470492037476332793191841836),(856,3547421),(857,3383583),(858,9334921799391356158006),(859,3514655),(862,3252519),(865,3481897),(867,3547433),(868,1769972931565568044),(869,2150175606465433851069546549665796),(870,1783483730447679532),(872,1819512527466643500),(873,1842030525603495980),(874,14499618272979467206722),(875,32038895664264827462058000),(876,9076843046387410460847),(877,1139514071965794452),(878,1026940575633997924),(879,423386199433150486),(880,11363613213309903577117),(881,14942340130748496445506),(883,67103463635411935085936775),(884,3121461),(887,238047958835236),(888,1121531562716569801),(892,3547447),(895,1333122671084699653),(896,9187550532977523703905),(897,19647332235247981995261984),(899,8301827554674377588872),(900,18790662151),(901,120410819035284),(902,13422764129),(903,108207347366689597001867360),(904,139101979844796),(907,3252551),(909,1878068121400131634),(910,3187055),(911,14610298737421724516418),(912,139104999612565),(914,80273342496875),(915,9150661547879103561848),(920,1135012667737473121),(921,12581242475300793319484),(923,3514709),(925,1121531562715758688),(928,2810167),(932,1026900988382969956),(934,109960961769604),(935,1040449725718405270),(936,66527433064470),(938,954843394345042004),(939,29058400278),(940,70126220906306276918108296),(942,3514721),(943,864771401797632064),(944,139104932896948),(945,1134987379439861884),(947,981902380337037398),(948,3481957),(950,3383655),(951,8523368657784785150088),(952,3481959),(955,1135013221117165622),(956,80273342496894),(958,117655865139286),(960,963850593599782998),(962,1652857348336697348),(963,819735405523927094),(965,1035908187637710950),(966,1860053722890649650),(967,1008886589873487968),(968,810728206269186100),(969,13135468948547038912565),(972,9224227824150620070042),(973,614085362838499057492575682680),(976,125357748330601),(977,1121532109115932726),(978,3416445),(979,762603103169254499858438782982),(980,9664708617),(982,3383679),(983,544994935452770340),(991,75264118746180302954217619),(995,25233924197),(996,1117012568181407864),(1004,981897982155816976),(1009,123709488226505),(1019,128655813984433),(1023,954875284611965093),(1027,1139534415481462938),(1028,711649014467035166),(1039,3800484180133618679816),(1040,15237433991081509568534),(1041,126459139006569),(1042,8560329705973257527462),(1043,123314344747336099095494722),(1044,1139538264174731440),(1045,13134550211474074665013),(1046,8634058124478226407589),(1047,1139536064345972893),(1048,544992186539212853),(1049,4464580486932766097461),(1050,153937466810376),(1051,1013428676904353937),(1052,123709958037705),(1056,1544768760739938326),(1064,1013428677374386321),(1069,3813571725788028250200155760373684982306095108),(1078,8707908163813707776172),(1083,16912425025),(1091,262474420603564631530274086916),(1096,123709958062287),(1098,11400574283493642354724),(1100,959376134184804486),(1102,7969961829224622252167),(1103,609133602681357536394053042308),(1104,262468981064678267941168398340),(1105,9076798003793396162710),(1106,138555109081185),(1107,841831266974935055394060419076),(1108,70126220906302428560302276),(1109,1878047778421571637),(1111,1116972980930379896),(1113,7674638256168252833801),(1115,139104060145851),(1122,13134550210374361849861),(1131,981901280825409620),(1139,13423345761),(1152,123709488275652),(1157,118761685950597),(1162,98967590576277),(1164,7261870197505461475076665401335846),(1166,2150098843603716468584701136879620),(1170,12618036870511105556559),(1171,1540282755446382614),(1172,3416421),(1173,1265563178176659478),(1174,3468379737510031573000),(1175,819741999438938135),(1176,169328817659957),(1177,3383639),(1178,3383607),(1179,1117012568382709880),(1180,571987392802848799),(1181,3456788386828252150479121184780894575161032708),(1182,131407076188334),(1183,1071984270166614182),(1184,153937466810400),(1185,421967749342159459622661963987299036446724),(1186,65892360838755939798630540),(1187,1396163716931960851),(1188,1265563178176757782),(1189,8302039248048467902494),(1190,1540282755446104086),(1191,1139540462594072724),(1192,11437373172956055117855),(1193,1531292599292977237),(1194,56826191963905616159858828),(1195,7969952822025367494789),(1196,1067452076055625780),(1197,16980566252),(1198,9297884160865784561694),(1199,1053948428495978655),(1200,13208364209916567396422),(1201,977380083239649332),(1202,1035941177416278183),(1203,423388948346871830),(1204,9150310206077084893214),(1205,972895731307806868),(1206,123709958062281),(1207,8560320698773868544132),(1208,423386199433461828),(1209,136904701575369),(1210,12654934865557425012774),(1211,2548021),(1212,3416405),(1213,1139538264443338948),(1214,123709555335328),(1215,8523368657784919367830),(1216,972894631594926281),(1217,8191327264457543114887),(1218,8412724170455587283040),(1219,4464580491881843695638),(1220,9261373529272213880982),(1221,123709555286176),(1222,169328482099236),(1223,136905774579798),(1224,16980418748),(1225,968384434159108228),(1226,139104999710901),(1227,16980590653),(1228,118761685950612),(1229,139104999612573),(1230,13422796897),(1231,3416373),(1232,16980222140),(1233,981897982155661433),(1234,187470289715236),(1235,12581165904211053658180),(1236,31435797993682746101760036),(1237,117658348167263),(1238,9076770979995400429718),(1239,16980082797),(1240,118761551200403),(1241,1139541563179573456),(1242,1139540462594072772),(1243,11437229051169701281801),(1244,136904768676053),(1245,1071984268623323333),(1246,16980566204),(1247,1391646373409366038),(1248,186923621195844),(1249,86869808193566),(1250,123709353959584),(1251,2793769),(1252,1008928926440472731),(1253,8560320698775009566884),(1254,9076816018191502762162),(1255,169330361204789),(1256,1121531562716471497),(1257,136904768807128),(1258,138546787590241),(1259,1135043454063018081),(1260,1139539361270243502),(1261,1387141674270367780),(1263,12618144956902162448454),(1264,1396149973036736550),(1265,16912425057),(1266,9224412492627606724791),(1267,1531277205324840989),(1268,8523404687681584226503),(1269,1044961022799618244),(1270,869299193499615293),(1271,12215287873),(1272,130857454665901),(1273,11437373174605322436639),(1274,76171108339870595209101516),(1275,100067437764742),(1276,117656133574742),(1277,28412966863738020437475350),(1278,1531292598621872157),(1279,62870636662092569238446216),(1280,1531292598487629853),(1281,6936718953624775065733),(1282,105561573007457),(1283,12885925985),(1285,116556621946964),(1286,136902150701110),(1287,186923151433779),(1288,1697907642758242340),(1289,8302003217603390636168),(1290,869298093920936096),(1291,76171108339870595208839340),(1292,67102393593621030745907350),(1293,153933775552529),(1294,9076816018191838306482),(1295,238047824592932),(1296,314470321470415540720478142508),(1297,123153691910240),(1298,1121523316177813670),(1299,414377900465455126),(1300,1139538264443338916),(1301,2531609),(1302,103915929772164),(1303,16980336828),(1304,572010482681421855),(1305,9335097462319832539309),(1306,1396172513494884383),(1307,74357239914028594649227462),(1308,8560320690527531335812),(1310,123709957972128),(1311,3837138961006569111560),(1312,103374521194786396806873110),(1313,20736901142),(1314,1026938368556441637),(1315,9076811514592278274246),(1316,972895730301067411),(1317,103367843513969610435764303),(1318,9150553435095270719608),(1319,13422952457),(1320,153933574184968),(1321,8560302678878136598664),(1322,15385971725539604209717),(1323,1013428677173125280),(1324,1842020080779714564),(1325,85837127803408787548921885),(1326,8302007728900270194847),(1327,1013428677844263072),(1328,123709555318944),(1329,1013430327178879136),(1330,136904835760212),(1331,14093884489946221756467),(1332,1135024764445753439),(1333,71937838568131166416920721),(1334,75564874335441879278280861),(1335,126457259958377),(1336,139105000005820),(1337,9076843046387410083975),(1338,1071982620496699568),(1339,544994935519879221),(1340,8302021240249378193558),(1341,959377234770362533),(1342,1044961022799618249),(1343,1139539361538744494),(1344,9076870068535266418886),(1345,1139540463466348708),(1346,8486322015906839584791),(1347,125355399684228),(1348,15302172813),(1349,7932901679850289528979),(1350,125351037247553),(1351,9150454357554480742416),(1353,16980082861),(1354,105565330874422),(1355,1396149973036482579),(1356,116556353511508),(1357,1116998822607650870),(1358,869299739899117598),(1359,16980082875),(1360,887303695062114436),(1361,1261038134381240328),(1362,999917878961578119),(1363,70730573144651400432124101),(1364,13208337187768711561271),(1365,2941239),(1366,9150589481488032718968),(1367,229253879316548),(1368,869299194304913553),(1369,136904701649111),(1370,119860593524862),(1371,62871559003799854343397511),(1372,468400751941779464),(1373,7932924193449842868350),(1374,1396149973036711967),(1375,564565040962561218607280554141),(1376,1612345298226110519),(1377,1121514519011147972),(1378,136903627808964),(1379,136903627808916),(1380,139101979713693),(1381,8523409192380991725769),(1382,11437553330685045162015),(1383,968391031363379333),(1386,74357498236005667501949062),(1387,8523395679932775022793),(1389,65289853509024612403519621),(1390,18790744069),(1391,8560262142083443769477),(1392,106115019817014),(1393,1396146124343336982),(1394,574473094970082798742581878982),(1395,169335864131637),(1396,7969952822025031950483),(1398,136905708208329),(1400,2576128491667288936085707345477676),(1403,136903694934217),(1404,16711868617),(1405,8191327264457543311495),(1406,8523395679932774531204),(1407,7674633752569565028492),(1408,117654254436417),(1409,9335178519965427450037),(1410,1139546509908025525),(1411,136904768676041),(1412,169328817692725),(1413,8560262142083443261511),(1414,1067478469435760772),(1415,4219246330294769081509776649846929),(1416,8302034751047723458720),(1417,8302007724501753921695),(1418,1035950524204638342),(1419,16980590821),(1420,16980418779),(1421,1044961021591658672),(1422,4990042280206309504225034221305990),(1423,124808865546388),(1424,12617996332616766644255),(1425,1044961022799421613),(1426,8486529194685113376822),(1427,1062977070912282788),(1428,9076770979996407218326),(1429,7932955736241568268438),(1430,10478601864776280940556),(1431,1031443076219551945),(1432,1031448024021876937),(1433,123709488275604),(1434,126455716831366),(1435,1062977070509400240),(1436,1013431976446255305),(1437,1013428677844263113),(1438,1013431976446206112),(1439,1013431976379097248),(1440,1540278906820018231),(1441,3088695),(1442,270245118056071190),(1443,118761551708293),(1444,1121531562515169481),(1445,118211795853513),(1447,22817710147),(1448,98967120617604),(1449,187470759501874),(1450,1044961022799356068),(1451,262463237744553761983627837444),(1452,901327947572963503395953877036),(1453,123709958054089),(1454,972894630990553221),(1455,123709957603473),(1456,74357719601440902302261449),(1457,1013428677843878047),(1458,136905774579814),(1459,130304208838788),(1460,139104060186781),(1461,586853704731496090487578239174),(1462,139104999710877),(1463,8449581680390569533588),(1464,70126220946839223790018693),(1465,70125630596977422077821064),(1466,5132024102819174754963721633185968),(1467,1139548160517480621),(1468,423386199433338912),(1469,196269603987506),(1470,9076770979996205965462),(1471,4501446951832616607794),(1472,1396185707164639263),(1473,1400686560898859058),(1474,1121520016569286804),(1475,15385134050509878386741),(1476,136905708331224),(1477,16711999704),(1478,1008926177124515936),(1479,1013431975909269661),(1480,136905708314840),(1481,9076798002144061571207),(1482,1387177408398270493),(1483,25233924199),(1484,136904768757975),(1485,8707908163813707849909),(1486,76473782525639220854014133),(1487,1139541011276013700),(1488,1387177408264028189),(1489,986407079945396372),(1490,16980222013),(1491,9335178488075764588690),(1492,1130525566757953671),(1493,8301904127413720400020),(1494,591805464962424588981524570308),(1495,139103590424757),(1496,1121531562716569813),(1497,108313976340645),(1498,71335183677961894706446501),(1499,8707908163813707849908),(1500,1139541563179376841),(1502,8634089656273023344775),(1503,103374594981762692249214998),(1504,1860038328989499447),(1505,153933708501014),(1506,1400671166997897238),(1507,1067469673342738564),(1508,262470492037476332790507159556),(1509,7121298999746992775313),(1510,1022632168259496368033604354070),(1511,113945317250806005604073494),(1512,999917878961954963),(1513,1139538264443191472),(1514,169331569106994),(1516,16980476083),(1517,1013428677374386333),(1518,4464580470438883541014),(1519,1013427027637182621),(1520,123709554950289),(1521,86871887847441),(1522,549710667369995835210221011076),(1523,423386199433150495),(1524,423386199433420831),(1525,864795044384989340),(1526,7969952820925856006277),(1527,1396163717401862197),(1528,1540300897388216351),(1529,1387164214594281522),(1530,93091199117340637189750790),(1531,18791194631),(1533,544992735355478047),(1534,262474119257666047147430658054),(1535,1012738319093439253098075930628),(1536,1396172513494884405),(1537,153935319138335)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755148,get4 s2755148 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755148 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14120ecc3351079 0x213c0ec80890586 0x20d42638003002e 0xd6c0318add0292) (w 0x4241b0846b07da 0x740f8824b0d52 0x1e5c4bc844d08da 0x14316879f0d8e)) (q (w 0x732044c12d00ba 0x1b2420586bb0aca 0x7b40f8822b0d5e 0xca4189890883b3) (w 0x169443588170aca 0x9bc10782bd03b2 0xa3c148826b0c06 0x7b40f881bf0112))) (q (q (w 0xfb400e80d708fe 0x131c41a81090292 0x17456e846b08da 0x18c09680030002) (w 0x1a4c36386a9089a 0x1db43cb89790f3e 0x18ac002862d0f2a 0xe33588568003)) (q (w 0xbaa031c2fd068d 0x1bf413782130cee 0x1a242a1828f0522 0x1a4c1b08a770356) (w 0x39c06e89290f3e 0x24cc240834d130e 0x137c23689e70f2a 0x1e5c4bc844d08d6)))) (q (q (q (w 0x149408640898c5a 0x11b426e8089080e 0x39c1a6800308d6 0x11344c3848101ba) (w 0x1e5c4bc879f0d52 0x22631687951266 0x13cc5a7891b09e1 0x1e5c4bc80010112)) (q (w 0xa42000c0050c5a 0x18f2002c2db035e 0x19b441e4089831e 0x52622083b2825b) (w 0x186415641af8b2a 0x83e0e9857c83b3 0x84e2d485a70f19 0x1b32115c66d0785))) (q (q (w 0xb6c148424f849e 0xb544c84279834a 0xb0e2ee8580857f 0x8560d582150f25) (w 0xb6e13681a51275 0x2162175c66510a9 0x1c7a189c7e705fa 0x93a19ac4e509b2)) (q (w 0xfb41b2424f84aa 0x21a12ac46b08da 0xb1c3c640878466 0x2b8442b4233853e) (w 0xb1e3bf8214853f 0xb541b2cae71505 0x2ad21e1c5bd1322 0x19dc47d43c98c7e))))) (q (q (q (q (w 0x101e0c4863c879f 0x159a205c02916a1 0xa243c641c38386 0x69417182908513) (w 0x71c330819e88ff 0x13aa0cfc2a30542 0x155a0fbc1f70986 0x182c2ab44c58c22)) (q (w 0x1376330878c898f 0x2a5a275c58d0aad 0x3ae13a84dd01d6 0x82226ec53d09d5) (w 0x80c04642098406 0x13ae101895e811b 0xbca278c203142d 0x80c17642f38406))) (q (q (w 0x141610189f485db 0x276229bc20314fd 0x80c00645438406 0x86e101821a801b) (w 0x42130c20304c1 0x80c00940118406 0x13e610184f88027 0x2a9a190c2030641)) (q (w 0x80c3fb45638406 0x61610181848b4b 0x20b2330c2031779 0x9cc11942038406) (w 0x1a1600687908467 0x1e1a343cb1303f1 0x2d7a35dc00d0026 0x4c3b146cf831a)))) (q (q (q (w 0x10ac330800d0df7 0x10ac55a46fd886a 0x443c54719886a 0x17da391c00d0026) (w 0x63c3f047458ba2 0x1a1201cc0390fe2 0x18f2342c0130022 0x1d1e276847d08ce)) (q (w 0x12123a9c5390a95 0x4437d47898076 0x14e42a646fb801a 0x1f5e0718bc28f23) (w 0x1fde0c481951009 0x1d4240bc18f1005 0x14ca416c0e302d6 0xcb4104485d8886))) (q (q (w 0x8f42a148f5865e 0x2ee432a85f91277 0x9524afc5c3086e 0x4435d401d803a) (w 0x261e19182088d77 0x82240bc81710c9 0x261a4ecc6550c82 0x14e41f84987864e)) (q (w 0x1a121f8c92912f2 0x14c24eec50b0a22 0x16941a349f5885e 0x13a417387329413) (w 0x3cc45747339402 0x26ac47d40f381f2 0x10d41b583b4942f 0x29fe1f681e29477)))))) (q (q (q (q (q (w 0x139c1ae806d08dd 0x2a462ee857888df 0x2a5e218843d0f91 0x2502553c19317c1) (w 0x11342368ad18526 0x25d64ba8b4095a7 0x1134500817915a1 0x18fc288809295a3)) (q (w 0x2b6628887c88127 0xc044cd80930c79 0x27d2049c189123e 0xfcc2984ae18a22) (w 0x18fc2e187c895cf 0x177c2fa4aeb8cb2 0x1a9c268852095df 0x2bce37986f712f2))) (q (q (w 0x1d0a57ac5cb0411 0x5e456943d987b2 0x24d4075868a969b 0x13fc34f838507a2) (w 0x25043478a270986 0x3a4226817916f2 0x15640178bc681d7 0x11144ff4b518ab6)) (q (w 0x11a64d384689777 0x243201fc03f0549 0x64c5af49a78a36 0x2f1e3348888977b) (w 0x13443b887b30bf5 0x13fc2e984810e7e 0xda42af45fb8706 0x5dc5134bd78b7e)))) (q (q (q (w 0x2124337885697c3 0x13fc01d8bfc97f3 0x1cf40848927090a 0x1cba01dc44d0d42) (w 0xa2623689a90512 0x1482602c4350f91 0x1bb449986a70e6e 0x3a449885218dca)) (q (w 0x302633488fa980f 0x16e2118c23103f9 0x10ec3e445af8b5e 0x14d4297897d0a16) (w 0x302e19782ac8b73 0x21e2606c4370bf1 0x12dc4c54c0f8cd2 0x25442808bc49823))) (q (q (w 0x2cf25e2c0e9063a 0x5cc0834b3d896e 0x30562768b3c9827 0x17e260bc6690ff9) (w 0x19bc4914c198b82 0xe141c18bc89837 0x307604880ac9793 0x249a60fc4db08d5)) (q (w 0x1e2408448419082 0x1e2607386a10e7a 0x11b423583610d95 0x171410446cb889a) (w 0x2fa2611c6591843 0x94419b4be98a02 0x14584830b0da6 0x1a84353899f0e0a))))) (q (q (q (q (w 0x2962002c17905ba 0x14083810d00b2 0x113423783d10dc6 0x13f427f817905ba) (w 0x1f6c0c683aa800b 0x119c276800504a3 0x163fc88ad08fa 0x822185c30b066d)) (q (w 0x1864140846f9522 0x2a4631388f5055a 0x25e4455801d0521 0x1314329401d933e) (w 0x27b2262c5c906d2 0x5ec51349ed8612 0x29fc5574c2589c2 0x29fe0838a270d42))) (q (q (w 0x41a557c7710ac9 0x38c6094c278d3e 0x4c006874c9827 0x149629289669853) (w 0x1db411a4c2b96f2 0xa3c31d86e506c2 0x9b40d585390cba 0xb6e0d482da985b)) (q (w 0x279a4d2c9a508d5 0xc82617c6ed0e6e 0x12e45c44c318702 0x4ee014813a9713) (w 0xa32619c2870ec1 0x166447e42bf857e 0xc4c32b4c358b26 0x8ca61bc6090c46)))) (q (q (q (w 0x181c41e4233926a 0x13cc0748c2a9873 0x9bc35e824e9857 0x1b0c14781cd03e2) (w 0x39c35086a5133e 0x5fc02f86df021a 0x82429b8a9e839b 0x111422785f70bba)) (q (w 0x6ac0e687c30166 0x15842798c2b10ce 0x5fc50d40b38b2e 0xc245338abc849f) (w 0x14dc27c83471002 0x11142fb85d10bba 0x1ecc12787c104ce 0x1d0c26886f90d52))) (q (q (w 0x13cc41d80e9124e 0x5d436f46bd8b2e 0x98c2fc4a6781c6 0x155c2ac83af1766) (w 0x2af62cb85bd0a7a 0x18cc55e80b30d79 0x30ee2cb82b50566 0x20ea059cabd0165)) (q (w 0x2cc61ec16916f2 0xad431982b31876 0x2632059c4f30b2e 0x1aa4349810903b6) (w 0x9b449389fb0e86 0x2e2261dc44d01d2 0x147c23e84670166 0x13cc29286de8167))))))) (q (q (q (q (q (q (w 0x267c49482148a4b 0x1a4c3b482149713 0x292c36587390e6a 0x29643bf8b890e7a) (w 0x6ac4d4835d06c2 0x856292844d0a72 0x219a0bfc17f054d 0x191c10a82a78ec2)) (q (w 0x30ac43480a7050e 0x1d12292c2b30166 0x1f042b38267088a 0x180c421824f0b3e) (w 0x71c41089fb0d3e 0x249c39f877101d2 0xad4426883b01d2 0xacc3a2c4f3089a))) (q (q (w 0x2192059c0b30a4a 0x217a292c4b71876 0x11b2292c5251876 0x267c39b803b06ba) (w 0x292e0d5898d0dda 0x2af443288ef01d2 0x1584143844d096e 0x6ac4c64c3f814e)) (q (w 0x31063798af3133e 0x292a621c0e917de 0x22fc525c0e9089a 0x1d84053885f09fa) (w 0xa1c29284fd187e 0x14962c986330ac2 0x263435481db0211 0x249c29089fb0e86)))) (q (q (q (w 0x27ee22680e904da 0x1a7a1ecc3d9124d 0x76c3698109033e 0xc6c151898d034a) (w 0x310c5798521062e 0x67e22680e904da 0x149261fc5970de1 0x67c4fd45258566)) (q (w 0x21944788c2d033f 0x30b45254c45814e 0x312640b852e988f 0x3114625c4b715d9) (w 0x30b44604c4d8a4a 0x67c42f4c2d90be 0x14946268c2d189f 0xb541484525814e))) (q (q (w 0x38c28083d8985b 0x14961598524989b 0x149462582b51091 0x314e15a884298a3) (w 0x2ce059852518a2 0x155c2ac82fb1765 0x219c2de852594e2 0x1824323821518a3)) (q (w 0x21a414380a70c16 0x2cc311861f1856 0x188c615885f0b3e 0x187c3a242158166) (w 0x85610a80b30c46 0x67c61d84fd188d 0x1a4c4cb82908e8b 0x16cc2a5876b132f))))) (q (q (q (q (w 0x219c0d585390ca6 0x1d16053874510d2 0x315640b8b131005 0x312435dc50b0d75) (w 0x1b7a624c80318aa 0x3156071850102d6 0x313a624ca571891 0x12dc6244c4f814e)) (q (w 0x30dc62a8c4f102e 0x31143a28541033e 0x188c053861f0c12 0x14ba3a2c2150166) (w 0x63c25b8a5713ba 0xbf43f28c551002 0xad442488430cae 0xc7442049dd8c12))) (q (q (w 0x277405948418a02 0x2502059c745042a 0x1bb435387370d3a 0x30ec48381ab131a) (w 0x1da43c94215889a 0x1a7639c87350d26 0x28323a2c4f514cd 0x7f24eec0b3042a)) (q (w 0x301c4c681c1034a 0x2bcc29082a30542 0x3a413680a70e8a 0x11fc3d34a67853a) (w 0x39c39c86930f4f 0x15045338872986f 0x277605989dd0566 0x2cc622c2b510ad)))) (q (q (q (w 0x20ea4eec9dd1893 0x299a627c2b50566 0x244210ac2150a82 0x1b9461f89350c72) (w 0x241c0d5898d1196 0x299e13680e911f6 0x28940a583810d1d 0x71c0e0891103fa)) (q (w 0x263415181a5037e 0x301c4fd852115e6 0x29c6218a670a82 0x2cc14e80e904da) (w 0x31240598a0d13ba 0x9b462082a283fb 0x71c62289dd81d2 0x188c5b288b510e6))) (q (q (w 0x311a059c0b303fa 0x13cc0cf896709aa 0x2cc43a821501d2 0x24a42d9879283fb) (w 0x1d0c39e86590d26 0xb1a26ac44d0906 0xa24462835d14b2 0x1da414782910c06)) (q (w 0x113439c87350d26 0x13cc26a81ab0c8e 0xffc4d081f88513 0x18d431f82890d96) (w 0x195c27984d510ea 0xcbc0ec857c8513 0x220c17981d10b2e 0xe041c180d70fd2)))))) (q (q (q (q (q (w 0x277c49389e70d96 0x1b9437689330e6e 0x21e414482d50522 0x216443a844d0356) (w 0x1d1440284f303fa 0x30cc44041d98166 0x76605981d903fb 0xf64290805717e9)) (q (w 0xcbe2e486528513 0x76605981d91119 0x1d0c4fdc6930521 0x6ac26a892705aa) (w 0xa443248792941b 0x21fc625887894cf 0x1bc20ecc0b303b2 0x76461c46f18b3a))) (q (q (w 0x277461c41d98166 0x188c4418859038e 0x2cc43a81d90c3e 0x3a4159886a8167) (w 0x4244db898c83b3 0x1c6c34f86e50de6 0xacc435826d0426 0x213c22685a70b52)) (q (w 0x76644281d9056a 0x176c28d40b38166 0x10c1bf83b68e37 0xb6c14749b78012) (w 0x24cc61889de85b7 0x13e43e1817f0d3e 0x277e3a28803089a 0xb541898c2f0521)))) (q (q (q (w 0x21a443381ab13be 0x12e4159844d1876 0x147c23e84670c66 0xc4e27980b30b06) (w 0x15040cf8abd10d1 0x18cc25c82b50626 0x29c28f847d08ce 0xc4e05985830566)) (q (w 0xc4c6158587054d 0xc4e05982b3056a 0x30f42c386bd1099 0x251c12a46bd89e6) (w 0xf645fb81e100ba 0x1be435489790d7a 0x3a449387430e7a 0x11342798313189e))) (q (q (w 0x12e415980a7056a 0x147c23e84670c66 0x21ca189c0b30b06 0x215c18982b3042a) (w 0x7e210ac2b50626 0x29b41044313945e 0xc4c4f483208d7b 0x119c44186331342)) (q (w 0xc4e05985830a3e 0x113c17981d11521 0x35c3e287e9088a 0x1cdc241817f13ce) (w 0x1b9437689330d4e 0x6ac18982d50522 0x12e444184f3089a 0x147c23e84670c66))))) (q (q (q (q (w 0xa1c15b8745100a 0x8540fe80b30b06 0x26342a2846c8627 0x1d0c39e869312f2) (w 0x151622680e9124e 0x2cc189858703f9 0x223410a8c39042a 0x13f452541fd842a)) (q (w 0x12dc42f42158a8a 0x29c10a831390ca 0x212425b8c528a8b 0x29c0cf82a693bf) (w 0xad431989df0a8a 0x2cc2c181fd0566 0x151625b8842854f 0x29c189819f1092))) (q (q (w 0xad431982a70b0e 0x2cc2c181fd0566 0x26345158108833f 0x31144ee81ab03c2) (w 0x29c319831301d2 0x2cc2c181fd0566 0x7744c642a7833e 0x77607489dd0a42)) (q (w 0xa9c15980a710e6 0xad442b80b3033e 0x12dc43c419f833e 0x160c31982a790fe) (w 0x67e0cf80b303fa 0x21a415a82151099 0x29c30f80b316ca 0x2cc2c3819f0c46)))) (q (q (q (w 0x182c3048c5083fb 0x149210ac2b50c46 0x8540ee884b12b2 0x182c30485830c8e) (w 0x7f415a8623014e 0xada059c19f0166 0x67c31180b30c0e 0x176c2fb40b383b2)) (q (w 0x1f2449b85a5033f 0x8220ecc63f0c82 0x7645bb4095812a 0x155c2ac83691766) (w 0x7762c8853d0b7a 0x1c420fec0ed1081 0xc45d9837905f6 0x16f42c685570ab2))) (q (q (w 0x8ec28d42158a7a 0xdc40da855a8477 0x136026857c86e3 0x86a290c537068d) (w 0x10b42fc452584ba 0x18fc2d283690406 0x1e82420c5590aae 0x162c4774215842a)) (q (w 0x17c422085bd12b3 0x21024eec5830bee 0x16f453883490c22 0x2cdc33588f09083) (w 0x16f442082ef0b4a 0x241a4efc5831046 0x2af64208a4b8b16 0x241a5bbc583042a)))))))) (q (q (q (q (q (q (q (w 0x17742c585f10b7a 0xbbc2c185a50a6e 0x212a5bbcb771767 0x21044114bf58b16) (w 0x2af44654c078b06 0x21044814abd8b06 0x261a615c5830b0e 0x2104409407380e6)) (q (w 0x29443fc4c2f9016 0x206436281170d4e 0xb4c02f8c4d03e2 0x99c32082810fb6) (w 0x1b16125833b0b4a 0x206459b874511ed 0x30c64c383290b8a 0x61c47b87451031))) (q (q (w 0x7343ed4745832a 0x20644b4818b09e6 0xd1c3a287f918aa 0x240c0d586c51862) (w 0x243448985951082 0x2cc14382b9053a 0x24a44d78792839b 0x7344634793933e)) (q (w 0x57454841cd8166 0x7a447b81bf0a62 0x1a944bc86c313ce 0x24dc0bb810d0d42) (w 0x206408b811f0ff2 0x1f6c169805f189a 0x169413386410502 0x92c19d834504c6)))) (q (q (q (w 0x6ac14382b9089a 0x5fa0aec8411206 0x279c3ed87390d52 0x315440c89690316) (w 0x7a622687450ff2 0xae40ae8c31068d 0x7342c181e9050e 0x2484059890d118e)) (q (w 0x7644cd415d8166 0x18f20e6c595033a 0x1f6c02f83d909da 0x206447b896909f2) (w 0x7343fc8c55184a 0x113423e84670b2a 0x2cc157886f01d2 0x13cc2808968839b))) (q (q (w 0x231a0ecc16916f2 0x574429890d039a 0x57605989210166 0x12041c085950af9) (w 0xf4415684ff0c32 0xd8401d8a5901ae 0x11ac23684db09ce 0x1bb44cf89330e6e)) (q (w 0x240c0d582910dca 0x231c4568913089a 0x24340e886270ff2 0x243446382b903ba) (w 0x13ac429853705aa 0xbf43fc8c551032 0x2cc0ae82fb05ee 0x1af20aec0b31242))))) (q (q (q (q (w 0x73631382ad03a2 0x1b141a481ab1205 0xd1c15c88530b4a 0xd1a35ec8190652) (w 0x172c3208987151e 0x240c02f86590cae 0x135642984d507b2 0x7a426a80e30d79)) (q (w 0x1af226ac0b30572 0x7a415c84d50a02 0x2cc49080b31856 0x764292834689ab) (w 0x1d0c37c82a50612 0x71c07480b3124e 0x13cc3a388f683b3 0x1af62cd88408a4b))) (q (q (w 0x13cc28089690a49 0x2cc54d80b303b2 0x231c059892109aa 0x279a0ecc15d0166) (w 0x13562268c25186e 0x216a144ca0d0511 0x1bb44998737183e 0xa441b0835d0dca)) (q (w 0x113429c81ab1352 0x1b1622082e88a4b 0x1f6c2e48443161d 0xd6c0db81771506) (w 0x954236801715ba 0x1a843d386ed0e6e 0xcfc2928903003a 0x113414480e701ba)))) (q (q (q (w 0x135447b82fb118e 0xb5442985370452 0x315440c8913115a 0x7617b82fd0ff2) (w 0x161c48185a50d89 0x7a43a3801c8513 0x8a426a88f70512 0xbf43fc88530a6e)) (q (w 0x244c45682d505ee 0x231c0ae81d905de 0x7605989210166 0xa3c5a7827104a9) (w 0x15c0f2869312f2 0xf643a1873d00ba 0x42c5844d124e 0x217c35e886682bb))) (q (q (w 0x7a635e88ee83b3 0xa4c12a4289917a 0x1d240bb8017021a 0x2a440e681d30fe6) (w 0x190414082d3023a 0x1f4c2d2826300be 0x63c19484f9068e 0x160c60386bd185e)) (q (w 0x85446040178b16 0xd2c4b8411d8b12 0x5c14441cd869a 0x301c0e68b770cd6) (w 0x37407181d9023a 0x57406b80e901ce 0x162c2268467050e 0x1af45fa40178002)))))) (q (q (q (q (q (w 0x251c35a415d9086 0x78437c897904aa 0x1d0c39e805d00ae 0x162c226892707b2) (w 0x734000801702ba 0x5c157815c839b 0x7342c580e903b2 0x22461740178002)) (q (w 0x13b42c1847d08ce 0x5c27982890a02 0x282200bc0010b16 0x5c55e408989d6) (w 0x17744ee40178002 0x119c08e89df0b4a 0x47600085890cd6 0x14dc08e8b771221))) (q (q (w 0x162400b82ef05ee 0x1d3200bc00108ce 0x476009800d0022 0x57607480e3102d) (w 0x232a0e6c5851221 0x213a0ecc9070d7a 0x5c00e4215970e 0x8a43d340178166)) (q (w 0x9561a485a4803b 0x17c431f85db03f1 0x87410b871114e2 0x14f42ac886d0aae) (w 0x162444088830b7a 0x1c6a149c5830b16 0xa4c00044d5871a 0xa4e00b80b31112)))) (q (q (q (w 0x17e20cfc42d033d 0x162c00045258b86 0x1ad600b80b31112 0x7e42ee842d0bdd) (w 0x29c41a4863f0412 0xe8411d471b8b7a 0x150c2ee85ef0be2 0x28cc2ab83690e36)) (q (w 0x162443c88830a7a 0x1ad444085bd0b06 0x2cc00b88890002 0x2ce33780178526) (w 0x1f2411dc38d0641 0x822149c6090c7e 0x190438083a18bba 0x2e3235ac5c50c22))) (q (q (w 0x195c190863f071a 0x30fc05986590b86 0x5c19882bd0c3e 0x1c6e2ed8ab48e03) (w 0x23ec32c86b50cad 0x1c04490861f187e 0x190436c8c228e03 0xadc3a2c6570c22)) (q (w 0x231c30f80170662 0x165446347018e02 0x210638087478b26 0x111454880a3076d) (w 0x35c1ad87df103a 0x434083846d00aa 0x1a9c39b817f1826 0x11340d582910dda))))) (q (q (q (q (w 0x28e42b80170302 0x10dc38d863f0ca5 0x171410c85f90be2 0x213c05188fa909f) (w 0x28e30f8c3f05aa 0x1545488575076d 0x5e401d810d01ae 0xbcc5c687f10982)) (q (w 0x15842ee85db0bca 0x2fa440888f31136 0xee2e185c5002e 0xe04381865f0901) (w 0x11142fb83b70496 0x43402a805f0fa2 0x1bb435386e51266 0x97c2fb465f8522))) (q (q (w 0x1f443f8844505e6 0xb5432f817d02f2 0x10dc11183fc8cbf 0x18fc3208b8d060a) (w 0x176c01d82f30ca6 0xd6c1ae865f0bba 0x267c353873708da 0x21240d582910dda)) (q (w 0xcc422680a30166 0x187c61f82d5002e 0x1d1c00b8331056e 0x13b420380048077) (w 0x19bc47b84bb0902 0xd6c1b0835d1242 0x304c236846b1032 0x1bb449986a70e6e)))) (q (q (q (w 0x11f423382910dca 0x1d1c2b08647089a 0x6ac00b88ad1226 0x28e12f89fe800b) (w 0xb5401d800510a5 0x30fc54688ee800b 0x210400289030c3e 0x142c0064005802e)) (q (w 0x634057816100f6 0x179402a8a4f01ae 0x43408385c30bce 0x190416481790ca6) (w 0x176c17982090fd6 0x3e41cd403b8bba 0x744570851b1522 0x30a2203c2f30312))) (q (q (w 0x2a44570850b03a6 0x35c2e1818d16be 0x4340838653149e 0x1fac18281790c82) (w 0xcc447a803b080e 0x111c527810c8077 0x8643f585f902f2 0x1a9c01d85c50606)) (q (w 0xa445f486ed1016 0x274c23e84670972 0xadc16a80171086 0x22fc0d587011196) (w 0xcc400288c71086 0x2d82002c747002e 0x2cc490403b8bb6 0x10a427785268607))))))) (q (q (q (q (q (q (w 0x2964396882707a2 0xd740bf8107124a 0x1a8439e875b06c2 0x161c29c87931352) (w 0x241c48881810356 0x5c226891b116a 0x10a62cf88ca880f 0x232c25cc4b711f5)) (q (w 0x197e25b88f08977 0x101c4f786230e75 0x215c00280170852 0x1da45ff82c6880f) (w 0x1ce439a82710d26 0xd741b0846b134a 0x11340d585391352 0x9bc5ab42c78b0e))) (q (q (w 0x1a4c3c6827904e2 0x8243b587650452 0x171431a86410a96 0xd8432c86570b66) (w 0x14e43c989a90f12 0x152e0d5858704f3 0x23bc478889b11e6 0x2302380c017089a)) (q (w 0x230c44788bf0a96 0x18cc0598701096e 0x152e3118017089a 0x22fc46081ab04f1) (w 0x160c2cf88c3111e 0x101c002844d0a96 0x5c19882b7002e 0x12dc337884884f3)))) (q (q (q (w 0x167c00b86230c66 0x101c13c8843056e 0x1daa13cc0170662 0x1b2c083440793f6) (w 0x24cc3538737124a 0x60414886e50dda 0x6ac48d88b51222 0x241c00b82d5089a)) (q (w 0x1b2e2c387528a97 0x1b2a32fc65f1181 0x1bac2d987018ed2 0x1cb60d582910ca6) (w 0x152c25d84290c65 0x10a63118279000a 0x40c15683090e05 0x4ac0fb8a0d01ae))) (q (q (w 0x7ac10581bf060a 0x1dfc2a38b5903e2 0x2ffc0ef86890e96 0x1e24138826f058e) (w 0x2dfc49986c30ed2 0x1bac4cf834b06c2 0x185431a86410dca 0x14e439682911352)) (q (w 0x191c22681ab0b0e 0x40e00b82d50662 0x40c45f84b711dd 0x2302095c6230cbe) (w 0x18cc2cf88bf0206 0x188c21480b30256 0x5a002c279000a 0x2fe2002c00513de))))) (q (q (q (q (w 0x5c3118633096e 0x1415b88430b3e 0xaf2002c0170662 0x14081c0170662) (w 0x4ae12b8702800b 0x15641d782170bf1 0x2edc53841df90da 0x16642de86090c16)) (q (w 0x16640ef855683ef 0x163b0800483bf 0x82e43682170ab1 0x2c5a002c0050205) (w 0x146a081c86d0c22 0x1b64104426f837e 0xb1e308864104f3 0x155c2ac87110ffd))) (q (q (w 0x16642de8a710c22 0x156410e8990860b 0xc0e18188f68697 0x30fa214c58d164d) (w 0x144429545478c3e 0x2ae231ac42b0a97 0x11b232fc05f02fa 0x1c0e1b086ff138e)) (q (w 0x5fa396c64115e9 0x15c1ec473b8d42 0x6045bc474b81ce 0x1d063a084828ea7) (w 0xbcc32b872d0cb1 0x1e260e88c0a8e5b 0x15721a5c5cb0695 0x2f0434f45cb843a)))) (q (q (q (w 0xa2e0d2828a8f1b 0x11923c4c6270f11 0x279416980c1099e 0xac55040c18502) (w 0x133e2558aca8057 0x2f5a3c9c4a51215 0x165426a47ff8b36 0x209e2c3882a89ab)) (q (w 0x1b622d6c1890b59 0x165401d46d98c4e 0xd3e1a788a08077 0x2ff235ac5930d69) (w 0xd345e4482b869a 0x21063628b74869b 0x7ea11ac1ab0469 0x155441741fb9582))) (q (q (w 0x20be226885a8aab 0x2ad2427c2b10009 0x187c56481430476 0x1ff418088cb0b2e) (w 0x151c47d80e9184a 0x8ee22688731196 0x8ea42dc9b713ed 0x7ea11dc005109e)) (q (w 0x24d43b6838506c2 0x1a7c3478ad307e2 0x124c0c084ef0d42 0x3a42c3844d0ea6) (w 0xd6c1c083b28303 0x1ff40bc8b4d0d1e 0x110431986091336 0x23ec25d80170b3e)))))) (q (q (q (q (q (w 0x241c46580170302 0x7ee61282c48303 0x18242f7893b0ca9 0x23ec37886c50882) (w 0x3a42ce85bd03f6 0x21cc0c088cb089a 0x8ec42780a71222 0x1aec2954181800a)) (q (w 0x18cc304895f0c6a 0x2fa4401859f0882 0x16f45ce41fb802e 0x1bc4304860b0477) (w 0x219418981fa858b 0x67a059c85f0166 0x10b41c684d510b6 0x165c0a18ac9171a))) (q (q (w 0xfc41541fb8a8e 0xd7434f84fd126a 0x2d344a08b79080a 0x3a418881790d1e) (w 0xfc0fd87f0807f 0x23cc2b0846711de 0x7ee00b866f0a8e 0x10a431f83690405)) (q (w 0x16f411d803b0b1e 0x7ec29e85970c3e 0x130c0f141fb8166 0x11ac46280eb124e) (w 0x25e449483f109a2 0xa942fd86f30dee 0x23bc0e385390b0e 0xc4422688f111e6)))) (q (q (q (w 0x1fd2075c0e90cde 0xfe48488fd007e 0x249c0f1c1691829 0x1bdc35384d11282) (w 0x266c01f81c7054a 0xc442cf86330c12 0x3ac25b80e9002e 0x82201fc0170c8e)) (q (w 0xd242fc85ef047a 0x16f4222844f0602 0x5f40bc87d10fe2 0xa9437b86a71282) (w 0x19bc18888f1038e 0xb142ce801701d2 0x29c0fd803f0b3a 0x2b8408e403f8166))) (q (q (w 0x1fac0c481431592 0x19bc45e8be91016 0xfb441540eb802e 0x2d3451381c7038a) (w 0x1a7c27e8935054a 0x1a3c4a08b79080a 0xfc46180eb02f2 0x2cc188844d01d2)) (q (w 0x142c295403f802e 0x604427803e8167 0x1904610403f800a 0xbcc075c6570cb2) (w 0x10b42ef85f68303 0xb1638086ea83f7 0x8d2249c62315d9 0x15a225dc76d0d86))))) (q (q (q (q (w 0xfc18144c3869a 0x182430a82ac8607 0x163e2858ad889df 0x25ea2fdc66f11ed) (w 0x191c04946158b36 0x1e242a187448127 0x1a347c27b0c4e 0x1ce439786a915ba)) (q (w 0x120402a8b0a8d77 0x1cbc3548933021a 0x15cc16346c38e72 0x1145dc895f073e) (w 0x18d452983b30f92 0x1b0c236835b05fe 0x1401f844d08fa 0x14ca059c4410166))) (q (q (w 0x27622b9ca570b1e 0x11a457f85b30a86 0x634227835b0056 0x17c1c087db049a) (w 0x24cc086848100aa 0x11ac39c872f0d52 0x140498441089a 0x93623e8467007e)) (q (w 0xf4439f85d3155d 0xd84345882f069a 0x139c26d86bb08da 0x14e42c3824d069b) (w 0x244c226868f121a 0x1d2c4378287115a 0x1fe436f80dd01ae 0x5c5f488190126)))) (q (q (q (w 0x119c00283031242 0x2cb2126c03f08fa 0x170c1fe865900ce 0x1f6c0c683ab0b1e) (w 0x1aa4358810d00be 0x1104233846b0e72 0x243429c834d0762 0x113412685830b2a)) (q (w 0x1d2c14388ad1226 0x24c3fc86df01ba 0x248400b8be91032 0x11f423380050606) (w 0x307c0034067807e 0x1a8434f897907e2 0x17c12b810d0e06 0x63448687db0a72))) (q (q (w 0x2cc2b985830b2a 0x37404987f900ce 0x2fa43a586df1032 0x22b4226846708fa) (w 0x24840028287002e 0xfc181844110de 0x206404987f8800f 0xc2a033c17302f2)) (q (w 0x1c14050812f00d6 0x43435286a70d36 0x1f6c213805f04ae 0x1b54371818d0e52) (w 0x22b448984e70a62 0x17c128406b8a3e 0x11ac39c86a9021a 0x13b4220844d00d6))))))))) (q (q (q (q (q (q (q (q (w 0x24c3fc84fd09fe 0x19c00385011032 0x141818921002e 0x1e01f847d08ce) (w 0x29c410486111465 0x17bc11e85430692 0x1b142de859b0127 0xfc22080071206)) (q (w 0xfc4638303000a 0x11f40338b78800f 0x19bc47b800508ce 0xfc00380171242) (w 0x29fc0358a268143 0x191c23e844100ce 0x22b4489844d08ce 0x23dc5f48819000a))) (q (q (w 0x1c00b80e90cde 0x28427e84ff09da 0x32002c03f1242 0x231a003c4350856) (w 0x15a2002c03f000a 0x166c4d9403f9556 0x1ae0bc810680cf 0x67a050c5710d3d)) (q (w 0x2ce2ca84d513ee 0x1222049c0930d89 0x2cc006412f870a 0x10c1db418d8012) (w 0xdfc4f484d50166 0x1232059c42d031a 0x63607489750c06 0x4a2126c5d10af5)))) (q (q (q (w 0x196436d86410442 0x4a64cd83010286 0x140407687411599 0x9460c485308287) (w 0x14c2170c2e1066d 0xf3c00b43038b1e 0x1400b866d000a 0x5c3368a4a8617)) (q (w 0x8ea19bc0050002 0x189c29e8a33058e 0xec62c48910869b 0xd3453784410125) (w 0x42c183370b7a 0x5c19882bb057a 0x1618580050c56 0x182431f803b1569))) (q (q (w 0x24e285852e802f 0xc2e29e8bb50851 0x23c20e6c1cd120d 0x19dc4244337930a) (w 0x150c54f8208869b 0xf463088656879f 0x299a1f8c1ab143d 0x109e0d5899f1252)) (q (w 0x374214c949020d 0x24ac08340dd88aa 0x12264cf8a5488d3 0x136e46c8547119d) (w 0x139e0f884270d81 0x14f45c585bd03bd 0x13f606389b083bf 0x187c2cb89d109b5))))) (q (q (q (q (w 0x15c62ee85f689ff 0x15ce27c82670a6e 0x17c429d83730e4d 0x16f425f85570416) (w 0x77629e81dd0b1a 0x2902031c26700c5 0x1a8434f899f1266 0x1a2e016847a8c6b)) (q (w 0x20da347c3770832 0x38c25887db12d2 0x43408388c700be 0x96c10d46b191ee) (w 0x1d1210dc327068e 0x15ca12dc6270b2a 0x1f7c22285738b2a 0x7600e85368d77))) (q (q (w 0x1fb22b9c5730f99 0xd1a031c7cd00c6 0x1b0e17e818104ba 0x1f7c258844304ed) (w 0x9de47d881d1196 0x20da36ac58b0911 0x16444e546db8962 0x103c05646e38a7a)) (q (w 0x11d2048c09102ca 0x17c3de40ad81a6 0x1ad432b440f81c6 0x18fc4c087c88d6b) (w 0x142c31e47018c26 0xb5c17186d08e07 0x1ca614082ac8e4f 0x169239fc0c7115d)))) (q (q (q (w 0x115416d474185de 0x29c27983170906 0x9b415181c5053a 0x24cc5f78921038b) (w 0x1a8434f899f126a 0x274216dc91301d2 0x17da2cbc61f0b2e 0x1fdc3f4474b84ce)) (q (w 0x2f642f4893e8ea7 0x4400983528f13 0x11e21b9c37706e6 0x342b1801306ae) (w 0x1ad45b443778022 0x3a4497456385fa 0x60419586c28d6b 0xc6c0e089e08d87))) (q (q (w 0x19042e280888fef 0x11ca044c6570cb2 0x9b45f9482f86f6 0x216e4cf8bd4909f) (w 0x40a44dc0891031 0x166c2de86bd05f6 0x242e0e388209143 0x3a413681c70d29)) (q (w 0xa8c17182308d2b 0x267c49a893117de 0x9b408386a10d3e 0x216c379492581d2) (w 0x2f72497c26d1257 0x24ee1368589038e 0x309a49fc1ab0f5d 0x3b44a4c1751782)))))) (q (q (q (q (q (w 0x25c6450890292bf 0x13cc40c831d12bd 0x5ec5a2495f9242 0x1fe44bac26d01d2) (w 0x27a4c2c2d505fa 0x1640348425010e 0x1c9c4a186af0d32 0xc6c0e5838308a6)) (q (w 0x208434d84870906 0x1a9449a89331782 0xb5c06e81070d3e 0x1fe43ed897505c6) (w 0x22b40b481870316 0x51c13684f31226 0xae202cc08901d2 0x27e14e8087850e))) (q (q (w 0x24844af898500b1 0x25341464059921a 0x1a7c4cf893301bb 0x38c5e181cb8d42) (w 0xb5417e87f905af 0x25c2212c81909e6 0x24cc4a688c717aa 0x2f0c350869f133e)) (q (w 0x1082229c0e3050e 0x177c04b838f126e 0x2d1c3e48353161a 0x2644309863f08e6) (w 0x2da427e81810cae 0x114c3fc4097833a 0x146440c8425012e 0x2484279851f08fa)))) (q (q (q (w 0x72e0e58106884b 0x4343ed80551775 0x161c21386a102fe 0x1a6614388a11206) (w 0x109c34dc73b0fb5 0x240c0c585870d4b 0x5ec46388a10d32 0x169417e87f9050e)) (q (w 0x1cea34cc53705de 0x26444818587084e 0xca434c8ab10fb6 0x243402c886f084a) (w 0x13cc16b881880b3 0xbf43fc82d51242 0x1096353817e85af 0xa4453586ed0fb6))) (q (q (w 0x240c43781ab03a2 0x147c23e81dd12ea 0xc2a357c5dd050e 0xb5a185c5bd0b1a) (w 0x14dc3fc85a50d5e 0xb5e16a82fd05de 0x240c3eb81ab0c69 0xa1c23e81dd01c6)) (q (w 0x1e0c23f86c883bb 0x17f433182370bae 0x54c24384830812 0x267c35b84d10f6a) (w 0x1bcc37b86f90222 0xc74076895102a2 0x7743fc415184da 0x11f428c8819012e))))) (q (q (q (q (w 0xb5c49084f30a3e 0x7760c38088812f 0x8de07482db020d 0x8dc437825b118d) (w 0x8de0ee87f902f6 0x16602c82d7012e 0x242a04bc0e30395 0x109c116425b81da)) (q (w 0x2af431687971322 0xb6e07387a685af 0xb5445a891b01ba 0x14dc11482fd0ffa) (w 0x24cc3cf86930cd6 0xb6c3a840dd8f2a 0xb6e316879f0d26 0x37631680dd0a46))) (q (q (w 0xb5445a891b0762 0x14dc11482fd0ffa 0x2ecc06e44098cd6 0x14dc3fe82290812) (w 0x22d448d82d505fa 0x2ac43ef40dd8cd6 0xcc4492817f153a 0x10260bd81471236)) (q (w 0x11fe316879f0d52 0x19ac06e851f05ad 0x135c34b405980b2 0x1a5202cc05901bb) (w 0x64410d42d782f6 0x1ff43ef82fd0302 0x21cc07187d7049e 0x1e7c3ca86a904b6)))) (q (q (q (w 0x26ac48883b10c5a 0xf2226bc81d08fa 0x6740c0865703f6 0xb5404b43c985fa) (w 0x8a40bd82da812f 0xb5417e85370ffa 0x1ff216dc8b51236 0x1aa416d81dd0812)) (q (w 0x135c1d8862d0f3e 0x2ecc16d44098cd6 0x60412e83c885b7 0xb6c55e882d0ffa) (w 0x147c23e84bf0b2a 0x19ac40e840900b2 0x2af423f87fc8793 0x10241e482db03ba))) (q (q (w 0x1d5c3b541dd8cd6 0x240c2d981ab0d96 0x5d43fc88a116d2 0x11f422984bf01c6) (w 0xb6e27982870a3e 0x25a1e4c2d50395 0x206204bc81902ea 0x5bc0a842db85b6)) (q (w 0x170c149415189e6 0x165404b86590cae 0x11f416d890d097e 0x25e49084f30a3e) (w 0x2440af89c902c9 0x1a644864091811e 0x14dc3fc85a50d5e 0xa4e16a82fd05de))))))) (q (q (q (q (q (q (w 0x21bc1948ab10d49 0x8dc486809f0b0e 0x12fc14986bd1206 0x147c23e81dd012e) (w 0x1e5202cc0dd00b2 0x25e0ec87c704b6 0xf441e786090585 0x76617b899505fe)) (q (w 0x76204bc2f7012d 0x208424381bf0702 0x215c3e387951266 0x17c451983a083bb) (w 0x14f42c682550692 0x24440ee89070b7a 0x215c17b80ed012e 0x11f44d5881d053e))) (q (q (w 0x2efa04bc66b00b2 0x1e7c3ca86f91266 0x25c06e41dd8c5a 0x8de5e7862c812f) (w 0x1e7c35480e9049d 0xbdc55887df0f8e 0x1db448c425b90ae 0x1f1c3cf87950df2)) (q (w 0x96e12d8309038e 0x96c149c991120d 0x232a12dc85705ee 0x1aa4074824f0d76) (w 0x244414987c70f3e 0xa7c42b82f704b6 0x37404b866b00b2 0x17542e98084812f)))) (q (q (q (w 0x1ed4331868102a6 0x17402b805f0d6e 0x1bdc37c85fd08aa 0x71c51a81430632) (w 0x2a6c042c0e3063a 0xf3a0a9c819115a 0x11142fb844f0bba 0x1f6c13388c70e8e)) (q (w 0xc745e0869f049e 0x243454d80e309ea 0x20640b784f502a6 0x26520a9c5550ff2) (w 0x24820b7c2f715d6 0x25c42980dd02a6 0x99c60e415380b2 0x42c3ed80550316))) (q (q (w 0x231c34f8937049e 0xf7407481c71042 0x20840df81d884b7 0x1034527810b0d3e) (w 0x766074842d0866 0x2082149c7470bed 0x1a7c2f5838104de 0x17c1278655125a)) (q (w 0x99c2d287db0c82 0x24342ed81d90526 0xabc43780e904b6 0xbdc0b784f302f6) (w 0x1fe40a980dd1242 0x16404b88530aaa 0x25e3728bf280b3 0x54e2e282190be9))))) (q (q (q (q (w 0x25a0b7c9750fe9 0x71c07487f31042 0x11e204bc26d12ea 0x34008835701a6) (w 0x7662e483730026 0x194c5a38b0d08e5 0xbf404b816e8433 0x25e23e89ab05aa)) (q (w 0x9b40d58b7b0d95 0x182404b865682df 0xf2432b40978c3e 0x25c40180e302ea) (w 0x11f44d586090c46 0x1fcc47f8150812f 0x9be0ba808484b7 0x26ac16b87fd0fc2))) (q (q (w 0xa4e14e80a708fa 0x20543fa890902a1 0x28ac5ea41519222 0x3a413687eb1786) (w 0x96c409429f9016 0x5442cb829f120e 0x9bc40941518526 0x11f44d5816f120e)) (q (w 0x252212dc29d014e 0x244440a8a85063a 0x158c5b485b304b6 0x11f44d5829d02a2) (w 0x96e159886682a3 0x217a137c59f13a1 0xa7e13782938566 0x25e3b0809702a2)))) (q (q (q (w 0x1b3436b805b0d05 0x3bc3fb8211062e 0x5bc4f081ed128e 0x19742d88587125e) (w 0xa74053826d038e 0x17411a405b8356 0x6ac2c3877103da 0x1ff43f986f50cba)) (q (w 0x9b40e382d70546 0x290c5ea415181d2 0x23f43fa82c382f6 0x165c16187ea85b7) (w 0x24cc0e28bc08633 0x1a8434f899f126a 0x1fcc279817b020e 0xb6c18c890711fe))) (q (q (w 0x54613680e902a2 0x5440e2c1870d85 0x1f0c1a0809082a3 0x1a9c086817f00aa) (w 0x13ac2d280d70dda 0xbbc29b83c90522 0x147c23e82d505f6 0xb6e0bd887309e6)) (q (w 0x1a84558817f0f85 0x16cc2e2848909d6 0x188c3f382db0caa 0xa7c2c381ab0c12) (w 0x1e8a16dc15104b6 0xb6c14f83198c46 0x1d8404b81c502a2 0x21342cb8842812f)))))) (q (q (q (q (q (w 0x313c41f808502a3 0x215c279805902ea 0x14dc12380aa810b 0x113c27c85f705fa) (w 0x26040c58267088a 0x9bc127860d0f82 0x258c421869f0b3e 0x18ac00281c71042)) (q (w 0x2004627815101d2 0x25c42b84f3010a 0xa7415b408580b2 0x239a055c085012f) (w 0x2a5402c862304de 0x862042c0850156 0x2ae304860d0c62 0x5461b684c704dd))) (q (q (w 0x12341518601007d 0x42c1998284807f 0x634302803e8433 0x11141dd8381007f) (w 0x86402a805f0fbe 0x12d42cf82b5111a 0x6360e380e91196 0x241c46585bd02a1)) (q (w 0x1640c685830b0e 0x2142aa87fd02f6 0x24442cb88ca82a3 0x2120a8c05902a2) (w 0x1640a888730562 0x63615a860682a3 0x21402c81510cde 0x23bc49f88f080b3)))) (q (q (q (w 0x18b42138796810b 0xd044e28b0c82a3 0x194c32b8473168e 0x34a10cc6090c1a) (w 0x25640a842478026 0x16442488f711de 0x160c3a28822850b 0x1e5c21388be853f)) (q (w 0x231c25887a10c5a 0x91a16dc2850962 0x14ec21d8377001a 0xd044e2853512fa) (w 0x162c0a8424785fa 0x1fcc41688128667 0x7b214fc333053e 0x17c0d584270d82))) (q (q (w 0xa7c3ed85831206 0x106c27785f7037e 0xd14069851d016a 0x20e40c78197067a) (w 0x2c3422089c517be 0x18fc23a8473168e 0x91c32c86570c26 0xae423e82db0432)) (q (w 0x38c50d429f850a 0x63c0cb88010f82 0x1aa442189c502d2 0x214c5fa862d0f3e) (w 0x22f2142c285053e 0xbec2de81030b36 0x11e2144c5410512 0x2bba14fc55d122a))))) (q (q (q (q (w 0x10bc17785370b4a 0x184c31f829f06e6 0x196432982fb0c22 0x16414285bd0512) (w 0x196c1f14285857a 0xa2643288f10e1e 0x1db4144803b1179 0x170c5c6862d0f2a)) (q (w 0x1964304863f055e 0x23bc4ac899507a2 0x23ec336887f05ee 0xa26142805911ee) (w 0x1404076831d03b9 0xae633688fa83bb 0xa245d782db90fe 0xa26142805911ee))) (q (q (w 0x15ec48880171195 0x18b42ec87950eda 0x1edc1ff82290e3a 0x19ec4398ab5079e) (w 0x16432389071496 0xf4417f82af0662 0x5e4ca863f05ee 0x1d42114c18f0111)) (q (w 0x7ca177c9c502d2 0x41c084816900be 0x3a40ee82ef01d2 0x18b43cf86a90c8e) (w 0x205c044880283e7 0x162c0f987e7105a 0x22615782f70aaa 0xbbe280816b0851)))) (q (q (q (w 0x177c2fb858303e5 0x1b741e785a5085e 0x16400b808910ce 0x18fc32082ff055e) (w 0xbdc32c85c3132a 0x1ac200bc289050a 0x14040b5831d0f1a 0xcc44b4889a8113)) (q (w 0x24843fc886f0112 0xcc417b82af002e 0x5e142855500b2 0x22604c851102cd) (w 0x2fec086805f04ed 0x5e4316879f0d52 0x15544468a4b0ffa 0x11d4258887882cf))) (q (q (w 0x108404c880483e7 0x121427685010702 0x23d404440998906 0x26406b80e3100a) (w 0x170c0fc842f0bbe 0x112c22d81270ca6 0x1c82044c2050c26 0x3e447a809989de)) (q (w 0x20b43af8805039e 0x2240f980c901a2 0x18b43ca89330576 0x22043f4858b079e) (w 0x155402c81670cda 0x5c142828905fe 0x18404580a88113 0x26042c7819904be)))))))) (q (q (q (q (q (q (w 0x3e622084730056 0x22423a84b1118d 0x38c17741278512 0x231a0b3c7f91032) (w 0x24840b3858f1072 0x194c2e185550896 0xa2404481270c26 0x3e441c4127850a)) (q (w 0x26207cc4b1138a 0x23204cc8f501e6 0x97c03086530b86 0x3e40cc861308b6) (w 0x2644638441138a 0x32406888af039e 0x2241e782bb024e 0xa2417f8555002e))) (q (q (w 0x2cc44654017850a 0x21e2044cb170c26 0x22433686131662 0x5c58b899105ee) (w 0x2cc44638289050a 0xa2400b8b170c26 0x22629b80ea802f 0x14ec4a785c306ed)) (q (w 0x26621d852a811b 0x20ba075c2f30331 0x3a401f40f9968e 0x12c459c403f838e) (w 0x59e05a80d2824f 0x7ce25884350a55 0x22f213bc56d17dd 0x18445cd428580b2)))) (q (q (q (w 0x16f458b89910ec2 0x24bc15142898b32 0x3a413681c705df 0x13fc47882b51092) (w 0xacc43280050c56 0x12d4582826e85e7 0xa1447782f3012e 0x9ba179c059002e)) (q (w 0xa1417988650c46 0x25ea02cc059002e 0xdb42ce89d10c16 0x16600b828500b2) (w 0x195c2e1861301f1 0x91e12382858cb2 0x5c02c84b310f2 0x2c34309847285e7))) (q (q (w 0xa5c06886590cae 0x5c0c682f28693 0x1dac3098996831b 0x16cc2e186cb01f2) (w 0x1da441342f38356 0xdde23986eb06b6 0xa421d0c5e30be9 0x194c16a861306ee)) (q (w 0x12cc0d582f30cb2 0x210c2598b8b1182 0x152a179c01700b2 0x10740544377885e) (w 0xac2958199004a 0x25f41bb85eb161a 0x2344a7847b085e 0xbcc2aa834905fe))))) (q (q (q (q (w 0x2ac319818d0662 0x22fc00b80590966 0x2c5c3048bb0811b 0x7644da418d8b32) (w 0x441ab41d986e6 0x13f40668613065e 0x7661b981d908e6 0x5c02c818d0119)) (q (w 0x2c0c10c82b6811b 0x12cc304860d0c46 0x5c02c808d04de 0x2cc430686f0831b) (w 0x5c02c808d031a 0x16600288b9002f 0x422046c2af1089 0x18b43cf86a901c6))) (q (q (w 0x636002801711b2 0xca410ccc2d068d 0x92c0c6880d031e 0x1a4c36381ab03e2) (w 0x5c46c862d0f3e 0x122c3cf418d800a 0x19b446e41f18c5a 0xada197c87b05e7)) (q (w 0xbfc1e74349850e 0xf262fe866286ef 0x5c1e7ca99119d 0x235402d43e3800a) (w 0x16e00b80050662 0x67451780b311ad 0x3a416187ed05fa 0x16c13688d31716)))) (q (q (q (w 0xad442282b310c2 0xf8c46c88dd14ca 0x14467805911a2 0xb5c42240b3802e) (w 0xbf417b88610fda 0x5c46c86bd0566 0x77a16bc059000a 0x236416b88d3056a)) (q (w 0x233c02c80b3079e 0x233c1d38017000a 0x7c2059c017000a 0x5c00288d10b16) (w 0x774114880c83bf 0x162c0ef884505ee 0x1446e88d10166 0x16c42241dd802e))) (q (q (w 0x236426d82b511a6 0x2cc28f805903ba 0x5c00288dd11a2 0x2ffc12586fe80b7) (w 0x9c43bf82d5068e 0xa440c783290c0a 0x20b44068bd51712 0x16cc1f78b690fda)) (q (w 0x224c32388270f5e 0x2cc15988d90b16 0x5c00281ab1252 0x261c3eb806283bb) (w 0x15cc0cb844f101a 0x16540c6805f0f9a 0x1e5c22081dd11a6 0x1e7c34986c70d52)))))) (q (q (q (q (q (w 0x162c31687951266 0x16c43082b311b2 0x1446880590166 0x16c430808d002e) (w 0x1b1202dc017000a 0x16c031c6bd0e82 0xcbc02dc0b300b2 0x17ba046c005002e)) (q (w 0x15a42e8838116d6 0xa9437a87710af6 0xc44532844101d2 0x161c29c81c711ba) (w 0x236426d84b711a6 0x2cc28f8059011a 0x5c468805b10f6 0x12dc249418d800a))) (q (q (w 0x634430808d11b2 0x5c00280b300b2 0x182c11d81f6811b 0x23642ce86f10c12) (w 0x16c43d808d05e6 0x2cc02c8017000a 0x1662ca819e802f 0x21b202dc3671719)) (q (w 0x264430882fb05ee 0x822046c5bd162e 0x88c10440b384be 0x220c2c28880831b) (w 0x7762e5829e833f 0x2a0a014c029036d 0x65c36d41df86b6 0xef402283b283e3)))) (q (q (q (w 0x38c0b5810a83ef 0x8a619187988447 0x1c9211dc20506ed 0xa7e008800d0026) (w 0xb5e22c84a50931 0x12b4319859f1185 0xacc44242f38c52 0xbce17988f30cde)) (q (w 0x2cfc52f8509053d 0x1962197c4ab14ae 0xa7c2e183a78682 0xcbc295850d0a12) (w 0x23cc46184410956 0x19b43358917110a 0xa7e17989130cca 0x14ba179c5db1501))) (q (q (w 0x53c083432f832a 0xa7c48d414b8296 0x11aa0a7c86b11ca 0x70448e429f939e) (w 0xf3e285852c8383 0x236c48283cb1191 0x183c53643e391f2 0x1ba432843ef8c12)) (q (w 0xffe17384e9051a 0x48a204cb531401 0x55405e82c9026a 0x112e220853a8853) (w 0x18944b282490411 0x22ec1ee88a30936 0x55c4b685ed0bca 0x5c08f815502b2))))) (q (q (w 0x195c112852b0a5e 0x22ea0aac63f0ca6 0x5c0aa88070882 0x3843a841558a56) (w 0x126c007839c82af 0x195c16484290246 0xb2633688ec82b3 0x14bc40381350cad)) (w 0x1358c7e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,98964167467060),(2,16979255381),(3,1013429776953188485),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,657604719426961424),(11,2072663),(14,51180409765250965799554422005672681478),(19,846764701413228677),(20,98967590576269),(21,108313439338637),(28,869283245211238428),(29,1108012517094449353),(30,125356473065558),(31,468430991934406711),(38,74357498236005667501695111),(41,1396146124410372127),(44,127007486189744),(45,67707889638215354966122592),(49,1139536614907257025),(51,1139541562978074825),(53,153935990202390),(55,62871559003799854209179781),(57,4219219100147671792618166002262152),(58,13422567489),(62,389300641935207681905832873525591345864708),(63,4683326650489069047411050351887272877389692945),(64,100063947726902),(66,69521647352011633334157365),(67,16644489269),(68,16980123822),(70,139103792046273),(72,37222724788103240020365959704943403144),(73,1013430327178428575),(74,837764099362381959),(75,12886376503),(76,123709958062285),(78,113260906021007),(79,16643448885),(80,1265541735216627734),(81,7674633752569565028488),(83,1491011),(85,9335174033409236967624),(86,65289853518020263967604868),(89,102266461061265),(91,896324638145159302),(96,5071174397523272421231499501068471),(102,1031443076219117701),(106,1108009767241474203),(108,153933775626259),(109,118211795779732),(110,16644571233),(111,1788082988123422751),(117,76471642491625597658448016),(119,1396163716932059143),(120,106114751381520),(121,9150409306713055330424),(124,8412688192243150454984),(129,9335115478367810781356),(140,1139531116677685405),(142,119860593524936),(147,1013431976244928713),(148,9335079445719279706260),(149,19647332235247981189922833),(150,864790093025452084),(151,103366958029716177836752903),(154,76472860125377992895160477),(157,56825601668094157741260933),(161,4685864852973475381279),(164,8560302678878136615108),(165,153938003746847),(167,7181353014),(168,1139477233158365237),(169,1139541561568633005),(170,9335065933273680773279),(171,544992733207724063),(172,2821384588200852874471158087963950661225382043),(174,7121262956101197553687),(179,810733704968315012),(182,1040449725315408017),(183,486445391383289909),(191,18791276561),(192,16979968157),(194,8043748802220925706372),(198,103916332499085),(205,6247244621162532862840330510188548),(206,139101979811997),(207,8486529200182671515712),(208,8781695141208258961583),(215,8523409190730717511876),(224,262463237744594294381683556356),(225,487302628465918862921509003409571105095684),(226,139101174227101),(228,13208413748962578325511),(229,3468379732013882802198),(230,1035953267077488745),(236,76473007681314534593249460),(238,584376917884760130771861610676),(239,1139540463466086469),(241,1121520015763038241),(244,76472823137299957770125408),(248,1013427027637182609),(249,1013431976244912329),(250,108312969494662),(251,8560262142083443753095),(252,981897982156210240),(253,1044948926493753519),(254,4685864854622742921247),(257,981897982156251301),(259,1396146124611698710),(260,12483674284),(261,8707908163813707776177),(262,74357461157846294518423702),(263,74357498236005667501957255),(265,227056332455986),(266,126037158072189611890327607),(268,93094409409319595300790308),(269,76471679380615094192046225),(273,1261055726500159496),(276,9224241334949502181530),(277,138551351042169),(278,125359358943332),(279,3689691126247949647876),(280,311992928795602618697113722910),(281,15237452002731508555814),(282,886454532439467932373360197636),(283,36574064795469738422878230),(284,125732343802867218601263118),(285,16980074677),(287,66527433064456),(289,16040648871),(291,626466576952128180762137075892),(294,1612420065151197239),(295,153938137628689),(296,1013431975908991133),(298,1139536612759666865),(300,13134568226422474448964),(301,1121521664493649974),(304,106115355779217),(311,136905708183753),(315,3210012724991399206962),(316,74357498236005666696650924),(322,9335079440773625217212),(324,16980582629),(325,1387141674136125485),(329,136902621012022),(335,12545173129390964834357),(339,1121515617112555584),(348,123153423269953),(351,1387247788819390514),(352,1396149423549374502),(353,3726679181193598181398),(354,1391671665398423588),(355,76473819464163364680687788),(356,117655865049153),(359,7084252354570109820981),(360,1400667318371532822),(363,9076811516241478590662),(365,123158188204128),(368,96716463925149484414402589),(372,1139536613766406320),(373,1135006070667681844),(374,106115557081245),(375,3726490030009248694294),(377,9076843046387611984070),(383,16980025517),(385,74961702787801061547827320),(386,9335174023512558469308),(387,1135011022027219100),(389,1139537714687221940),(393,1121515616441466934),(396,136905774383158),(400,9335160514364218851516),(407,1013431976446140573),(409,139096341913653),(410,119688268305299409180672066),(411,8486529217774857560160),(420,12886392885),(421,1139538264443338925),(422,1008905280698196020),(423,32039670540121858879045636),(424,125908511531209),(425,108311694327940),(426,109411205955716),(427,116008275722372),(428,124804368744580),(431,869298644079050780),(433,1459212463857246212),(434,93096623225803162780139573),(440,8560320698774204096645),(441,1031444175731146949),(443,16980025518),(444,954875284611965060),(445,1026932878649892996),(446,1026937276696404100),(447,1026937276964839556),(451,1468220762757849094),(452,1468229558850871302),(461,963883583378350214),(462,1035941177416278150),(463,1035945575865442438),(464,8707899145068238733486),(465,136901345394752),(467,139104060186785),(469,74961702850856957378822289),(472,126452293902441),(480,184724061036560),(481,1387247788820561973),(482,66527433064465),(483,118211795820692),(484,14093884489946221928510),(485,1031448024021803144),(486,18858582120),(487,8302021240248908120223),(488,16980402364),(490,112709740839044),(492,423386199433068552),(493,113809252466820),(495,1261024939570503688),(496,120406322233476),(497,9297771570875368996948),(498,126451958202433),(503,9113547359708362563741),(504,238051045842994),(511,37783433354946639397535773),(512,269902968788186869195566759980),(515,196266852524068),(516,37782068178777850683736093),(517,12080947341),(519,711647911800397833),(520,1062977070844739758),(524,8560320698775009263749),(527,131401304367238),(530,28790497297),(531,1878140139814559797),(532,103914654621847),(540,7969916788280344584325),(548,1396185707164516383),(549,9335065931624211980497),(555,187470759501860),(562,981902380739747986),(564,423386198426517526),(567,74357498236005666696560806),(568,1531279404817883141),(580,1878060425221546037),(589,999917878962077846),(592,1013428127551529110),(604,1121515617716781152),(605,1052373858783932617113202999300),(609,487301963811353673864738312059618219671556),(610,1139538264443166921),(615,1040455223679312073),(616,3514711),(618,127007486189734),(622,129757876101316),(625,119311441764478),(627,76468395468285329530978312),(629,106115691282591),(631,1130507972356915350),(632,9298230997419579277484),(636,76473118285205137123434641),(642,9298230997419579539660),(643,544992731664138248),(651,1121513960731312182),(653,1071984270166769830),(656,9334921800490532847776),(658,1139538263033880752),(667,139101174472878),(669,1139531116745236680),(671,15436906723),(673,139100905971886),(674,1121520016837476404),(675,136904701649097),(682,139102516584605),(693,1062976519612530855),(696,1044962121103048879),(701,1612349146651205687),(703,118761551470739),(711,9150598493085333971064),(715,136904701550793),(722,12953534641),(725,12618144956902162350135),(726,8302003224201131188381),(727,32947139744644019507281964),(728,4685936921012873895984),(732,9150598489234090483832),(733,1639378441399271468),(742,9224480046622218576019),(743,1135037413527748780),(748,1648386740299874350),(753,131407076245678),(761,1071984268623061157),(765,1117015861414002753),(771,1139547607808778304),(778,1139536614974365892),(796,1396172513025081366),(797,31435797993673398306619428),(798,9150598492536249680032),(802,138555311210682),(804,16979435581),(807,11363757359288130379812),(814,10957937993567776989237),(815,468410098595954705),(816,1013429776953188487),(830,1134975282328625239),(831,1265559329550417942),(832,1769950938648330244),(834,981897982156111924),(835,4564081967968275707289125445165120),(836,1823994134176776196),(837,972894630655074437),(838,7748447747163028619411),(839,8560320698775210991749),(840,3514653),(841,3547445),(845,1873633794092630113),(846,1535786853541388341),(849,3449113),(851,3514649),(852,3547417),(853,3416349),(854,9076816013242291151026),(857,3383583),(858,100066162040855),(862,1139536613296578748),(866,1139536614907257008),(867,3547433),(868,1769972931565568044),(869,1603340847884836900),(871,123709957595281),(872,1819512527466643500),(873,1842030525603495980),(874,1878067572315562037),(875,32038895664264827462058000),(876,1044962122311065775),(879,423386199433150486),(880,11363613213309903577117),(881,1040457422299799716),(883,67103463635411935085936775),(887,238047958835236),(888,1121531562515243209),(892,3547447),(893,1135026966690889852),(894,9298172442926567202940),(896,626473529124141192270933729400),(897,74961702837346158496710815),(899,8301827554674377588872),(900,18790662151),(901,120410819035284),(902,13422764129),(904,139101979844796),(907,3252551),(908,1013429776953188478),(909,1076487319165960318),(911,14610298737421724516418),(913,1035947774888738918),(915,14905446626656480772125),(916,9076653871010919268502),(918,139103590269085),(920,1135012667737473121),(921,37783433354946641343717405),(923,3514709),(927,74961259836229473207877752),(931,15638257784),(932,1026900988382969956),(933,1071984268623224977),(934,109960961769604),(935,1040449725718405270),(936,66527433064470),(937,8301899612812734611484),(938,954843394345042004),(940,70126220906306276918108296),(942,3514721),(943,864771401797632064),(945,1134987379439861884),(947,981902380337037398),(948,3481957),(950,3383655),(951,8523368657784785150088),(952,3481959),(955,1135013221117165622),(956,80273342496894),(958,117655865139286),(960,963850593599782998),(962,1652857348336697348),(963,819735405523927094),(964,9335124485015967522982),(965,1035908187637710950),(966,1265563178176593975),(967,1008886589873487968),(968,13134550211474074664996),(969,123709488275589),(973,614085362838499057492575682680),(976,125357748330601),(978,3416445),(980,9664708617),(982,3383679),(983,544994935452770340),(991,75264118746180302954217619),(995,25233924197),(996,1117012568181407864),(1003,153937466613789),(1004,981897982155816976),(1009,123709488226505),(1019,1396185707164639279),(1023,125907840344228),(1027,1139534415481462938),(1028,711649014467035166),(1039,3800484180133618679816),(1041,126459139006569),(1042,8560329705973257527462),(1043,1603338098971279413),(1044,1139538264174731440),(1045,32040297760945562395926534),(1047,68916741670855888527229060),(1048,544992186539212853),(1049,4464580486932766097461),(1050,153937466810376),(1051,1013428676904353937),(1052,123709958037705),(1056,626467785877943291241995747504),(1063,1387164214594297909),(1064,1013428677374386321),(1069,229254952820786),(1070,8302034751047320469649),(1083,16912425025),(1091,262474420603564631530274086916),(1096,123709958062287),(1098,11400574283493642354724),(1100,959376134184804486),(1102,7969961829224622252167),(1103,609133602681357536394053042308),(1105,9076798003793396162710),(1106,138555109081185),(1107,841831266974935055394060419076),(1108,70126220906302428560302276),(1109,1878047778421571637),(1111,1116972980930379896),(1113,7674638256168252833801),(1115,139104060145851),(1122,13134550210374361849861),(1131,981901280825409620),(1152,123709488275652),(1162,98967590576277),(1171,1540282755446382614),(1172,3416421),(1173,170980836548658),(1176,169328817659957),(1177,3383639),(1178,3383607),(1179,1117012568382709880),(1180,571987392802848799),(1181,544992183452082198),(1182,131407076188334),(1184,153937466810400),(1186,65892360838755939798630540),(1187,1396163716931960851),(1189,8302039248048467902494),(1191,1139540462594072724),(1193,1531292599292977237),(1194,56826191963905616159858828),(1195,7969952822025367494789),(1197,16980566252),(1198,9297884160865784561694),(1200,13208364209916567396422),(1203,423388948346871830),(1204,9150310206077084893214),(1205,972895731307806868),(1206,123709958062281),(1207,8560320698773868544132),(1209,136904701575369),(1211,2548021),(1212,3416405),(1214,123709555335328),(1215,8523368657784919367830),(1216,972894631594926281),(1217,8191327264457543114887),(1219,106115691372716),(1220,9261373529272213880982),(1221,123709555286176),(1222,169328482099236),(1223,136905774579798),(1224,16980418748),(1225,968384434159108228),(1226,139104999710901),(1228,118761685950612),(1230,13422796897),(1231,3416373),(1232,16980222140),(1233,981897982155661433),(1235,74962182511230070920511590),(1236,31435797993682746101760036),(1238,9076770979995400429718),(1241,1139541563179573456),(1244,136904768676053),(1245,1071984268623323333),(1246,16980566204),(1247,1391646373409366038),(1248,186923621195844),(1249,86869808193566),(1250,123709353959584),(1253,8560320698775009566884),(1254,9076816018191502762162),(1257,136904768807128),(1258,138546787590241),(1259,1135043454063018081),(1261,1387141674270367780),(1264,1396149973036736550),(1265,16912425057),(1269,1044961022799618244),(1270,869291495843684413),(1272,130857454665901),(1273,11437373174605322436639),(1274,123709957988512),(1276,117656133574742),(1277,238048294379556),(1278,1531292598621872157),(1280,1531292598487629853),(1281,6936718953624775065733),(1282,105561573007457),(1283,12885925985),(1284,869299194305134752),(1285,116556621946964),(1287,186923151433779),(1288,1697907642758242340),(1289,8302003217603390636168),(1290,869298093920936096),(1291,1008923974879395935),(1292,67102393593621030745907350),(1294,9076816018191838306482),(1296,314470321470415540720478142508),(1297,123153691910240),(1298,1121523316177813670),(1299,414377900465455126),(1300,1139538264443338916),(1301,2531609),(1302,103915929772164),(1304,572010482681421855),(1305,9335097462319832539309),(1306,1396172513494884383),(1307,74357239914028594649227462),(1308,8560320690527531335812),(1309,68010047270111171421732997),(1310,123709957972128),(1311,3837138961006569111560),(1314,1026938368556441637),(1315,9076811514592278274246),(1316,972895730301067411),(1317,125352782274665),(1318,9150553435095270719608),(1319,13422952457),(1320,153933574184968),(1321,8560302678878136598664),(1323,1013428677173125280),(1325,85837127803408787548921885),(1326,8302007728900270194847),(1327,1013428677844263072),(1328,123709555318944),(1329,1013430327178879136),(1332,1135024764445753439),(1334,75564874335441879278280861),(1335,126457259958377),(1337,9076843046387410083975),(1338,1071982620496699568),(1339,544994935519879221),(1340,8302021240249378193558),(1341,959377234770362533),(1342,1044961022799618249),(1345,1139540463466348708),(1347,125355399684228),(1348,15302172813),(1349,7932901679850289528979),(1352,70126220757663846895968406),(1353,16980082861),(1354,105565330874422),(1355,9150598490336890331256),(1358,869299739899117598),(1361,1261038134381240328),(1362,999917878961578119),(1363,123709554925713),(1364,13208337187768711561271),(1366,9150589481488032718968),(1368,869299194304913553),(1369,136904701649111),(1370,119860593524862),(1371,62871559003799854343397511),(1373,7932924193449842868350),(1375,564565040962561218607280554141),(1376,1612345298226110519),(1377,1121514519011147972),(1378,136903627808964),(1379,136903627808916),(1380,139101979713693),(1382,11437553330685045162015),(1383,968391031363379333),(1384,4612077878328575844381),(1386,74357498236005667501949062),(1387,8523395679932775022793),(1389,65289853509024612403519621),(1390,18790744069),(1391,8560262142083443769477),(1393,1396146124343336982),(1394,574473094970082798742581878982),(1395,1067476821644779680),(1396,7969952822025031950483),(1400,2576128491667288936085707345477676),(1401,93997893635188841955999766),(1403,136903694934217),(1404,16711868617),(1405,8191327264457543311495),(1406,8523395679932774531204),(1408,117654254436417),(1411,136904768676041),(1412,169328817692725),(1414,1067478469435760772),(1416,8302034751047723458720),(1417,8302007724501753921695),(1418,1035950524204638342),(1419,16980590821),(1420,16980418779),(1421,1044961021591658672),(1422,4990042280206309504225034221305990),(1423,124808865546388),(1424,12617996332616766644255),(1425,1044961022799421613),(1426,8486529194685113376822),(1428,9076770979996407218326),(1429,7932955736241568268438),(1431,1031443076219551945),(1432,1031448024021876937),(1433,123709488275604),(1434,126455716831366),(1435,1062977070509400240),(1437,1013428677844263113),(1438,1121520017173192864),(1439,1013431976379097248),(1440,1540278906820018231),(1441,3088695),(1443,118761551708293),(1444,1121531562515169481),(1445,118211795853513),(1448,70126147164364328548991125),(1450,1044961022799356068),(1453,123709958054089),(1454,972894630990553221),(1457,1013428677843878047),(1458,136905774579814),(1459,130304208838788),(1460,139104060186781),(1461,586853704731496090487578239174),(1462,139104999710877),(1463,8449581680390569533588),(1464,70126220946839223790018693),(1465,70125630596977422077821064),(1470,9076770979996205965462),(1471,4501446951832616607794),(1472,1396185707164639263),(1473,1400686560898859058),(1474,1121520016569286804),(1477,16711999704),(1478,1008926177124515936),(1479,1013431975909269661),(1480,136905708314840),(1481,9076798002144061571207),(1482,1387177408398270493),(1483,25233924199),(1484,136904768757975),(1487,1139541011276013700),(1488,1387177408264028189),(1489,986407079945396372),(1490,16980222013),(1491,9335178488075764588690),(1492,1130525566757953671),(1493,8301904127413720400020),(1494,591805464962424588981524570308),(1496,1121531562716569813),(1502,123709957578897),(1504,1860038328989499447),(1505,153933708501014),(1506,4685864854622742945823),(1507,1116998269227999352),(1509,7121298999746992775313),(1510,1022632168259496368033604354070),(1512,999917878961954963),(1513,1139538264443191472),(1514,169331569106994),(1517,1013428677374386333),(1519,1013427027637182621),(1520,3394583760612807065617),(1521,86871887847441),(1522,549710667369995835210221011076),(1523,423386199433150495),(1525,864795044384989340),(1526,7969952820925856006277),(1527,1396163717401862197),(1528,1540300897388216351),(1529,1387164214594281522),(1530,1026919679208005684),(1531,18791194631),(1536,1396172513494884405),(1537,153935319138335),(1538,74961702832839809687953528),(1540,123153691705409),(1542,1062977069167222960),(1543,109964048719997),(1544,136904298799264),(1547,85770296107036),(1548,1044961021591421101),(1549,138546787393601),(1562,136904834859108),(1564,1139547607807819828),(1565,423386199433338933),(1575,136902150111284),(1577,136902621012020),(1578,572004987136368669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755148 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66409a80051175 0x111c4b681550a5e 0xaac2bc444f8a56 0xf4432c85e90bca) (w 0x2e4c05e84290202 0x201c0ac86251146 0x56631f83dd08be 0x14bc0ca81550a56)) (q (w 0x25b4002844f1176 0x14ac0ac852e8853 0x233209ac13502aa 0x14ac2258155802e) (w 0x14ac22081350852 0x56658b88e0826b 0x4d446684b11175 0x129445c4429802e))) (q (q (w 0x10a609a84290956 0x112e02f8177047d 0x822227c63f174d 0x2a4a106c987041a) (w 0xe74106845385f6 0x2f409080bf0946 0x65405fc44f001e 0x18a440383dd031e)) (q (w 0x142409a84ab08be 0x18a41ee80be8243 0x4d4255880708be 0x98429040bf8a12) (w 0x1e24595408f811e 0xe74047809d083e 0x3f40b284a30096 0x18a41ee811f0652)))) (q (q (q (w 0x261c1a3404b88be 0x2da408d85a50b8a 0x201c02580bf05fa 0x142429881350956) (w 0xd0432b404b8242 0xb5400e408f8c7e 0x1e7c02b86930cae 0x211c44b862d047e)) (q (w 0x162c0ac401d932a 0x203c28583aa817f 0x740bb816b0f9e 0x18fc47480bf08ce) (w 0x203c0b5801c8243 0x2fc09084290a16 0xa740a782b311d2 0x12c3f7804b0c7e))) (q (q (w 0x2db200ec017011e 0x126200ec01d0c7e 0x29241a9404b8716 0x91c5a5889d030a) (w 0x116425289010f26 0xccc474408f803a 0xacc047884711c2 0x236419988d0811f)) (q (w 0xabc159808f108a 0xbec014408f802e 0x17241fe86591506 0x235a014c43506d2) (w 0x7425580291676 0x4860b4823e817f 0xabc46680bf1171 0x76205fc08f002e))))) (q (q (q (q (w 0x12943c9879b0a1a 0x227a0a7c8e908b2 0x76428682d717a2 0x18a422c84a50f26) (w 0x49e09388ba82b3 0x1f3c17e821b0e59 0x8fc0b581710fde 0x203c159814f0242)) (q (w 0x48600e81590a22 0x22ea0a7c5830119 0x76602f87cf03e2 0x7640a78121024d) (w 0x772090c01d02b2 0x194c32c86110c26 0x4841b987670b92 0xabc04780bf02b2))) (q (q (w 0x1af2047c017003a 0x22ec47188e10616 0x1e7431685890b16 0x2f4a05fc0050d4e) (w 0x160c2c588e104ce 0x49e13382e88243 0x53e19f88b704c1 0x1f3c45d8443024d)) (q (w 0xabc05f810d00be 0x23c00282b311d2 0x56644a8bd4824f 0x484093815111c1) (w 0x17c3e788bb0886 0xacc47480bf021a 0x23c00282af108e 0x1a4c3708a10817f)))) (q (q (q (w 0x77c45541278f3e 0x29140a7834705aa 0x18b43cb81270346 0x140bb87cf02d2) (w 0x49c2238120824f 0x203c19482b311d2 0x1fbc0bb816b0f9e 0x14157884716d2)) (q (w 0x238205fc0bf011e 0x49e2c581218b7a 0x211c3cb86d50241 0x1405f85b3055e) (w 0x14093862d011e 0x23a205fc0bf011e 0x23c00280bf0566 0x4861938088817f))) (q (q (w 0x12e28684ab0095 0x109c481899f057d 0x11b41ad83c2824f 0x25e44cf81270c0a) (w 0xabc42984271206 0x13ba093c08f0566 0x59432b8413013a 0x1fe428782fd0a62)) (q (w 0x5c40bb80d71032 0x1a84086810902d2 0x1f6c090805f024e 0x231a093c0bf0566) (w 0x2a5c0cb85350956 0x2fc1598127003a 0x53e1a18658824f 0x12ac29a8b6b1082)))))) (q (q (q (q (q (w 0x243446389370722 0x2342c189030b0e 0x2b7c1ab41d98b06 0xe2c0258afb17a2) (w 0x143431484ab0856 0x740ec812683bb 0x2fc159808f08ce 0x1e5c2138842824f)) (q (w 0x18b409387a1055e 0x76645f81270f42 0x2f8c3dd8bc30f79 0x18b43cf86a90ea2) (w 0x7c6527823e83bf 0x1e7c1ad869306c9 0x40c2c1862d1066 0x16f432c82d505f6))) (q (q (w 0x23c0ec82af024e 0x202a047c2af1086 0x40e3a887eb02d6 0xa43f183c50fb1) (w 0x23c05f801d055e 0xa60cb8169024e 0xf143e981510f81 0x5a40cb8029055e)) (q (w 0x14345884029824e 0x17c1ef41d98956 0x83441b8014841b 0x143c06b86a91012) (w 0x18b424c849f0f3e 0x4c006818506ae 0xa452b81d90022 0x23c2558629003a)))) (q (q (q (w 0x6ba014c127017e 0x343918353030a 0x86e25580110026 0x295c2e1814f1051) (w 0x160c25585890436 0x49c00e858303ba 0x7601480bf011e 0xa6474858b11c1)) (q (w 0x23e3b3800511ad 0x2fe20680110739 0x4d2093c3531201 0x63c59f41358a12) (w 0x402123c50f029f 0x25fc24c82618a1e 0x28d215fc4ab0c4a 0x1e1c2878809063a))) (q (q (w 0x53c08042d7803a 0x1e2c25582d70936 0x5220a7c01d057e 0x24d43ca862d0b06) (w 0x127a0a4c4ab029e 0x188424c814f84c2 0x1de41ed81490f92 0x4d40c2801d06a6)) (q (w 0x166c1bf41498956 0x98655283b50776 0x4d40a48b3b0021 0x143413041498956) (w 0x11641ab86610022 0x12ac09a81850292 0xed41a087108293 0x12ac52b84350082))))) (q (q (q (q (w 0x18244c442618726 0x170c16bc653057f 0xf54255839304c2 0x526009800d0292) (w 0xd4a130c01713ad 0x229a174c0ff01ee 0x11c4083810d006e 0xbee1b98472806f)) (q (w 0x2cca145c2e50515 0x19b43bc4333819e 0x218c002886086cb 0x9de13682768757) (w 0x25ba1e1c017108d 0x8cc36443c58b32 0x5a459e42338e2a 0x104e336875e87bf))) (q (q (w 0x1baa20fc66b115d 0x10a613686e50976 0x1262215c18f14b9 0x2e4a221c621095a) (w 0x14245c9444f8a1a 0x11e600b891e88e3 0x102223fc44710a1 0x164c2fb440985ce)) (q (w 0x5c33a89228917 0xad4249c88d091b 0x12a447684b311f6 0xbce1cb82f28933) (w 0x80c38d842d0be5 0xef422287de8977 0x232a25fc05500be 0x88420844c784de)))) (q (q (q (w 0x232a26bc1ff042e 0x18bc23b84d714f6 0xa64263860d0c3e 0x248446e88570932) (w 0xc42a981bc88ef 0x136e0c78b128933 0x1a2a103c1c7040d 0x274c26b44ef8062)) (q (w 0x13bc0de81b70b32 0x232a26bc921050e 0x19d447d44f5896a 0x13fe2cc89ea89fb) (w 0x135e49084f509ad 0x3ee07a80fb0ef1 0x11de46e84d708ed 0x1164286850905f5))) (q (q (w 0x13d61a888dc89af 0x1466446899110ed 0x148633889911245 0x59c007842f17c9) (w 0x14bc295819501a6 0x148447d84a509ae 0xb4516802d0a32 0x13d423b88dd0532)) (q (w 0x13d633888fa89af 0x146626b899911b9 0x248c315808d01b9 0x129447d84770ce2) (w 0x36a28cc8dd0a32 0x135c46e85190aa6 0x146607b8aba89af 0x232a026c04d15a9))))))) (q (q (q (q (q (q (w 0x14640fa802316e6 0x15f402681d301ee 0xb458f404d8c4a 0x11f401e81bd0062) (w 0xf427781bc8a43 0x11f4290804d091e 0x138c016896a809b 0x11f401e81bd0932)) (q (w 0xe5c51b404d809a 0xccc081448f8c4a 0x129406b84591302 0x2ad4267882e8207) (w 0x13bc07d81bd0206 0x13447d84a5091e 0x1de2026ca4b08b2 0xccc05a81230dce))) (q (q (w 0x129422c850908ea 0x2a43ef412381f6 0x1c64552804700be 0xd6c1bd8779103e) (w 0x116423a8473016a 0x146443984a5120e 0x40c0918ab50a1a 0x6f40dd8201042e)) (q (w 0x292c54481a301f6 0x1294277804d1222 0x40e27184ee809b 0x40c091c03d0379) (w 0x13623e804d11f6 0x40e26b847d0245 0x40c018802d01b5 0xe4c46540db91ba)))) (q (q (q (w 0x260446541038936 0x40c28685090406 0x129422c80c90ef2 0x23ec4808031037a) (w 0x135c23b804d01b6 0x23ec252847511ba 0x13646e845901b6 0x18ea06dc1751805)) (q (w 0x21dc44641038a72 0x6f625884f48247 0xa42100c53d1049 0x2f7c465420385ce) (w 0x8c1e588ca842f 0x6e610e81b9036e 0x14f40118a7300c9 0x2ac452583cb0c4e))) (q (q (w 0x2a7446585830762 0x1e5c3eb862d103a 0x80c376899f0d4e 0xa7400b89230346) (w 0x87410b87fc843b 0x19c447d81b910ae 0xabc47680171246 0x6e6026847711ba)) (q (w 0x2d9a10bc45d15d1 0xdb41e584dd0046 0x19c44658a4b11f6 0x2444377879f0c5a) (w 0x248c0d188571276 0x1c2a10ec0e9002e 0xe341ca8ab51132 0xdb42ab81af0b7e))))) (q (q (q (q (w 0x23ec465853d0962 0x19c42c183b11496 0x123e00b89230c5a 0x5a440e83cf1569) (w 0x6bc0858223071a 0x12c422087fd097e 0x248c33888fb17be 0x1841db4499802e)) (q (w 0x16fc24c4061872a 0x14f41b685570933 0x160c1d88a4b1196 0x123c3cf86a901d2) (w 0x6f457443b1843a 0x5c49181bd88ba 0x176225fc36d11da 0x8dc571805d0f0a))) (q (q (w 0xe0c4a381eb03da 0xfe074803f038e 0x13720f5c44500c1 0xd401f89110932) (w 0x166c1b684bf0ef2 0x3a40d188b5036a 0x12c40d7423791da 0x7ac3ef824f11f6)) (q (w 0x20aa0f5c3950b2a 0x120c2428383880a 0x18042da84c10933 0xd9c2a685510976) (w 0xd40dd81eb06b6 0x241c0d1891b0012 0x126201ac5950ac2 0x18042da84c101de)))) (q (q (q (w 0x15342a884bb0c06 0x68c1ad8a7b06ce 0x1de20f5c5950ac2 0x5c49181b1037a) (w 0x62c50b84868363 0xef405783810962 0x1f7c0788445076e 0x12c452940af91da)) (q (w 0x8c057824f11f6 0xd40f581b10376 0x5c491891b0b2a 0x2a24483892901d2) (w 0x1e5449983b1046e 0x1be435486c70f2e 0x23b410e848f0f3e 0x24440e4803e806b))) (q (q (w 0x22d411b8907006a 0x1b1c35486f90346 0x123c3ca876d0f3e 0x232c47683b1043a) (w 0x13446e81b910e6 0x12c4296403588ee 0x5c01a8122807f 0xd623b804d11da)) (q (w 0x228a026c1ab0205 0x19cc49040af8a12 0x6c61c881ae8207 0x6e62ff86050e65) (w 0x320dec5c71819 0x252a0c2c1850716 0x72629785350876 0x7ae21e84310d09)))))) (q (q (q (q (q (w 0x215210ec66910ad 0x11545c14237802e 0x26e2127c275128e 0x8dc42343678b32) (w 0xe044d682ac846f 0xec62b38565037e 0x8da22ac185093d 0x149211bc84315f2)) (q (w 0x240694477887e 0x18842568b90890f 0x12660c98534891f 0x7ac40081710f81) (w 0x5a429785350a1e 0x87441e41eb826a 0x5ac551421d846e 0x12ee1c08960893f))) (q (q (w 0x18cc25fc59f1085 0x722260c4ad0c42 0x71c0a18801031e 0x211422684b7189e) (w 0x27c448a44d79086 0x21142e889cb16de 0x13443da89270cc6 0x140422486f70df2)) (q (w 0x13fa271c0e9063a 0x63c59e894b06d2 0x18dc22084e31002 0x182c25b8c4f046e) (w 0x210c0e386f10c1a 0x211c42684bf189e 0x135c42344e38982 0x252c0c78b3c89af)))) (q (q (q (w 0x1dd437c8acd1002 0x260428285d10af6 0x212c306844109ae 0x210c25b84e30c66) (w 0x211c25f8c4f038e 0x213411b86470982 0x17bc12e85e2897f 0x135e27989668983)) (q (w 0x702271c2ed068d 0x199c11b44ef84e6 0x17e2279c85710a6 0x177427844c18982) (w 0x72217cc2ed05f2 0x13cc42488530a8a 0x313c42941c9828e 0x122c220884289e3))) (q (q (w 0x13c418e86630ba2 0x38c49384d10f66 0x211431b81c91002 0x187c11b85931762) (w 0x21244298857097e 0x3a41ec41c989e6 0x187c2c98bb1108a 0x99c3e0805f097e)) (q (w 0x214c0e484f31092 0x7264298c4f10ae 0x63c3f28c551001 0x2ec442281c9032a) (w 0x212425f861f0b26 0x726429885709e6 0x13cc4248ab3097d 0x210a245c85310ae))))) (q (q (q (q (w 0x1404400818f167a 0x122c42381c909da 0x214c42b84f31092 0x122e21b8b1a8393) (w 0x12fe31483230e51 0x95612e853704a9 0x2e424e84cb0c39 0x189417940b9816a)) (q (w 0x12762df84dc85e7 0x214a26ec5370d79 0x13c6323823717ea 0x122c0fd8b190d09) (w 0x13c42c1825509ba 0x13c4362834c89bb 0x20f4323823710a6 0x14f4426434d89ba))) (q (q (w 0x82e2c1820b0b12 0xf0c42484ab0269 0x13c42de820a89bb 0xd34323823710a6) (w 0xd361c085648417 0x10d421581571001 0x20ec25581eb0416 0x8dc42983c3003a)) (q (w 0x1dc1fe41eb8c8e 0x7ac096420b86d6 0x191c11b88531092 0x4b459d8684825b) (w 0xf0c42484ab09ba 0x99c5e5412d90ae 0x8dc001885283d7 0xbca001c12d0c8e)))) (q (q (q (w 0xc175412d8b1a 0xbae00784868007 0x2de23980b709a5 0xbce1b782e90e9d) (w 0x57a1e1c4610201 0xa0408b82ad013a 0x121e5278108813b 0x8ba1b1c01906c5)) (q (w 0x8be236846b07da 0xfb63138395041d 0x134e2c8853d1645 0x1bec10484631399) (w 0x1376313803b0db2 0x1372278c2ab0d19 0xdc43b1827b0b7e 0x134c2c8853d07da))) (q (q (w 0x68412282ac89a7 0xe6a26ec62703a2 0x105c279c01314fa 0x1184007853d104a) (w 0xec00944f588c6 0x15641fb837909ff 0x189c06082950ab6 0x1174309800b0a7a)) (q (w 0x15e2005c46308c2 0x189c00582a909ea 0x3dc279400b8a7a 0x20942bc82ad082e) (w 0x18741668643001e 0x189c29e827b0016 0x15641fb84fe8183 0x32414c8b510ab6)))))))) (q (q (q (q (q (q (q (w 0x35432180c109e2 0x14f4313800b0c3a 0x2c8c104400b84f6 0x306005853d03a2) (w 0x1374104829916a9 0x14f4005827b016a 0x1564112829a81ab 0x35423782258366)) (q (w 0x14f4313800b0182 0x8ac491400b84f6 0x119435640c1923e 0x17041ee829b0412) (w 0xdc42ac839b16a2 0x23b206ac009036a 0xb1c32b42998cca 0x209402784dd0a86))) (q (q (w 0x28cc13d862703a6 0x143c042a98a7a 0xaa600582a90eaa 0x23aa231c66511b9) (w 0x19943bc42998532 0x19a4333887e88df 0x13ce323822a89e3 0x13cc27ac66711ed)) (q (w 0xdc43bc44f3855e 0x14f427988cb07da 0xe6c41244f38016 0x150c0e881a10bc2) (w 0x6d41b88b510536 0x9ec29e82a90012 0xabc27980c10553 0x74c06a83548183)))) (q (q (q (w 0x189c2bc85770342 0x356005827b0a7a 0xbc5a883ed06a5 0x14f40d982250ab6) (w 0x14aa017c00b04f6 0xf5c1bc85570bca 0xb3430e84650992 0xac415684bd0182)) (q (w 0xfb40e98825009e 0x2c13d853d0c4e 0x199445741a181aa 0xde63b182b1044b) (w 0xaa400581a10ef2 0x14aa0d0c02f0412 0x179430e800d0992 0x30425e82cb0bb6))) (q (q (w 0x2d4415883750536 0x6d41b8855b0ab2 0x14f431382090342 0x30601780d504f6) (w 0x13c1aa83710735 0x7442f084dd104a 0x2c13d853d0182 0x27ac00840c181aa)) (q (w 0xb3430e845b06e6 0x15d41cd804f055a 0x1b64591820904f6 0x176c31380c10a7a) (w 0xd41128762809f 0xd4a06ac1d3036a 0x3520d0c55b0832 0x68423385bd0562))))) (q (q (q (q (w 0x2c027857d03a6 0x155c31380c10a7a 0x15f40e981a103ea 0x304005853d009e) (w 0x6d40d0404f8c4e 0x15e42bb81d306aa 0x189c060800b0a7a 0x12c4333878e81ab)) (q (w 0x16f42f284d30766 0x1b8c01a83550aae 0x13c1f6837106da 0x14f4060846701aa) (w 0xde438d404f8016 0xf541f082c70aee 0x6840da81b306aa 0x13c22c861d0016))) (q (q (w 0x306313853d04f6 0x3563138399041d 0xd4c1ba85db0019 0x1c6c2de83788343) (w 0x156c2ab81b507aa 0xbc1048a1d0342 0x189c2be857703a2 0x354060800b04f6)) (q (w 0x9e20d0c53d009e 0x156c1ba800d143a 0x189c0178355036a 0x354060800b04f6) (w 0x13c0d083970a7a 0x14474400b8b1a 0x102c1fe402f91b2 0x3a416882a4809f)))) (q (q (q (w 0x9040ea40c1889a 0x146c21086270092 0x45c0b140498aee 0x58e337848c81ab) (w 0x11c20d0c4b11301 0x12cc23941b388be 0x74e2cd848a836b 0x8d20d8c4ab0361)) (q (w 0x161c02641d584da 0x7d612b865e809b 0x21aa107c6290761 0x8562d485a7042a) (w 0x435081e11069 0x24c4326846a844b 0xa8c112899f12f2 0x3a4226826d15e6))) (q (q (w 0x8d61158122844b 0x246c491822510e5 0x896053800510ae 0x9061368af30545) (w 0x13b4280895d0c79 0x14233847d0a3e 0x16fc02787fe84f3 0x5a40f28218809f)) (q (w 0xab406b84690212 0x179c10489870502 0x11b41ad85570b82 0x9e424087430d52) (w 0x160c226899f12f2 0x306210cc00510aa 0x35c5348a9104c6 0x86439e84850902)))))) (q (q (q (q (q (w 0xe04115866d0cca 0x11f431582010af2 0x2c220844d000a 0x189c00085830db2) (w 0x27440d42018a7a 0x294408487fb01c6 0x1f74313834500be 0x261c35082ab000a)) (q (w 0x157c01180648433 0x25e4236835b076e 0x98c13385a50432 0x8ac2f7856b0486) (w 0x160c1f68441089a 0x14f4313803b0002 0x8aa011c0050402 0x1c0c40d4201800a))) (q (q (w 0x8a210cc51f12ba 0x46e32182ed0236 0xb5414881a30ab5 0x267c321858305a6) (w 0x25e4226846d06b6 0x47c62a881a8347 0x261c08d87fb0346 0x1bec00588550402)) (q (w 0x189c01d80050b7e 0x8c2e082090502 0x42c1853d0db2 0x1fec3eb8218823f) (w 0x1a84115866d0236 0x170437d8209023e 0x119c23e80230b7e 0x160c36c862b000a)))) (q (q (q (w 0x14f4313803b0002 0x99c53a40238cca 0x198c3ee811f8ba2 0x134434f87b3041a) (w 0x222c49385ff1782 0x19b428081fd063a 0x1220d1c0e9000a 0x11042ed8511071a)) (q (w 0x8061b4849c83fb 0x119c23e88770431 0x7f410086fb0c56 0x160c29e81a31036) (w 0x1401188710002 0x83407840238cca 0x1aa44f9888d14ea 0x2c8407687430df2))) (q (q (w 0x21cc0df84ed103a 0xe3426a804903fa 0x42c1871b156a 0x804011853d0882) (w 0x11ac17384568093 0x3b649188570ffa 0xec55a8369009d 0x1104024800b0c4e)) (q (w 0x1022024c0230a7a 0x169460c41a38372 0x40c446811b0412 0x1449184410c56) (w 0x42c1853d0db2 0x3c2081c0230092 0x1aa40f28b3714a2 0x223439c80ed0b66))))) (q (q (q (q (w 0x19cc50084e90346 0x2c42b81030ffa 0x248c0008583089a 0x22ca076c0050046) (w 0x20d444687df01e2 0x5a40bc817700f6 0x289c59183710d52 0x27f407482250e72)) (q (w 0x15040008583089a 0x1ff427488730a7a 0xf5c22080051246 0x1ee01180ed0092) (w 0x182078c50b04a1 0x1f7c236877906b6 0x25e45d5820d018a 0x1d0c39e888d0d52))) (q (q (w 0x13b4266892710ee 0x42c1844d000a 0x48a030c0e90882 0x3c440e8061171e) (w 0x21cc03d822506e2 0x14f4011804901da 0x11040008583000a 0x199448840238a82)) (q (w 0x8c2c4890e8093 0x2e3a030c0050002 0x8c488407b89da 0x18433280010b12) (w 0x1862c589048047 0x2076c9bb0a09 0x1472081c0231496 0xbe45c7834709d6)))) (q (q (q (w 0x17e42e383d7032a 0x40c33280608247 0x8e0118001000a 0x1401186651191) (w 0x86a081c0231196 0x6c409684cf06d2 0x209c483412d8ac2 0x3a412d41799222)) (q (w 0x21ec081887c8373 0x10f408e41e59112 0x6431d41fd8862 0x19744ed81ed0852) (w 0x6ac29c826d038e 0x13640e383828033 0xa8c5a0848309ca 0x24d4499846b01de))) (q (q (w 0x1134350869f12f2 0x229a077c26d01d2 0x1c5c45f8737066a 0x26341c48a250dda) (w 0x76c1c084051182 0x2d0424181bf038e 0x223c49a89330546 0x1745fb826d089a)) (q (w 0x1446480ef0212 0x251a10cc0e91186 0x2f5411781db15e6 0x864372872f131a) (w 0x3bc5fb810900ba 0x113444788c304da 0x76e00288c901d2 0x314a10cc05d0211))))))) (q (q (q (q (q (q (w 0x21e408188c703b6 0x12b41f2890c83b7 0x89600288e3154e 0x896112819d1105) (w 0x894391850d1779 0x2ef2112c00511c6 0x1447182250a12 0x234c2528aa6844b)) (q (w 0x5c4714225844a 0x110a112c2250453 0x14343f1852b017e 0x184c2e180bf8e46) (w 0x4d409b86570cb2 0x1c8a115c229095a 0x8ac29a897d0876 0x8ae11484ad026a))) (q (q (w 0x251409e80bd0f7d 0x2f6256850f0a52 0x2f45d4839d0885 0xfd421a86530c26) (w 0xf4c256813507e6 0x30d40d5812a817b 0x62440a8911062a 0x8943ea853502d2)) (q (w 0x8a425686210c66 0x213417e888305aa 0x1434448412b8602 0x2f4112c723027b) (w 0x8a425681350256 0x12b405f40bd8456 0x195c32c86130b86 0x8a42568135017a)))) (q (q (q (w 0xbf43368882817b 0x2f448689111342 0x2f61148135044a 0x2f411484ab1181) (w 0x2fe2cf8b98817b 0x15042bd85d10a09 0x4ac59889048257 0x68415286f50ee2)) (q (w 0x243c3068311038e 0x9bc2cf84411246 0x232425980e91716 0x4ac05f88ea8257) (w 0x5f451f412b9192 0xf7c085417d80be 0xeec493805509da 0x1bdc1c086a709a2))) (q (q (w 0x71c07482a50182 0x248c48788eb0622 0x2e2c2cf80bf0882 0x232409588db096e) (w 0x1743b881d48183 0x197415181ed0dea 0x241413685870356 0xad4378892310aa)) (q (w 0x71c060888b0c42 0xad411b405d9192 0x4ac13682ee8257 0x30444586f1120a) (w 0x4aa0eac8c9038e 0x30444582a304da 0x841e2412b838e 0x236c1f18b6f06da))))) (q (q (q (q (w 0x24ac57989051192 0x4ac15a885504da 0x23ac0ea860b0c1a 0x147c458891700ba) (w 0x232425b80c11116 0x2bc37e842a80bb 0x384475881b0c42 0x12dc02e80d701d2)) (q (w 0x176060888b1192 0x232402e8547121d 0x3060c4853480bb 0x21c425b86230c65) (w 0x176464859f00ba 0x206a095c45b1661 0x40c48f41d5863a 0x19ac48f422580ba))) (q (q (w 0x8a6491822511f2 0x8ae07481c70481 0x8be1128c1b11f1 0x23e211bc3610851) (w 0x215461d82250cfa 0xad460d888a8483 0x8a4120822511f2 0x8941598870844b)) (q (w 0x896117888b0452 0x4b4114c9d511f1 0x1104114422f91d6 0x22a437d42419192) (w 0x275447c812b0962 0x236c1b682010482 0x23240308583044a 0x243c1178589121e)))) (q (q (q (w 0x18603088c90b12 0x89e11383fb0b9d 0x872059c2650165 0x27120e4c62b0392) (w 0x111455b421d831e 0xc421422f84ce 0xe42b81c910a6 0x2e5a0e4ca3511c5)) (q (w 0x29ba120ca351686 0x18b4014830b00c6 0xb54498899f0f2e 0x7443182870c56) (w 0xfc43cf42439322 0x9b412188e10f8e 0x1682121c01d10c6 0x27d42fb84150b02))) (q (q (w 0x28243b38245085e 0x182431f825d142a 0xf441bb823b0b86 0x19644e289951322) (w 0x724407425185ee 0x2854195808f09aa 0x19641bb863f0b86 0xbdc00e8863132a)) (q (w 0x22ec17b83470612 0x72411d85a48393 0x23843e3879f0df2 0xbdc4c8862b04a2) (w 0x237c47582430006 0x19b4335866510fa 0x264401441c991da 0x24e4001862b05ee)))))) (q (q (q (q (q (w 0x3840b4875111da 0x218c0e4818f101e 0x1df446f41c9803a 0x90e14c81c98392) (w 0x21f2128c2870579 0xa12dc2430592 0x113c008426585ee 0x13ac53442798366)) (q (w 0xa84135829b043e 0x1e7c3ca86f91782 0x18b418488eb01d2 0xccc0ca80cf028a) (w 0xa0608b85a4843f 0x206c10682670fb9 0x65409f83470502 0x23ac074821f079a))) (q (q (w 0x1fec06782290666 0x87e3bb806106be 0x206a114c4a514c5 0x18440d816b02ae) (w 0x2202030c21f0eee 0x5c45d421f8cd2 0x9d613a84ee8553 0xaae475822511b5)) (q (w 0x13215ec2b50005 0x1361368bd5046e 0x8c211bc05f0dad 0xa8c24182130296) (w 0x3a45f782e509ae 0x113426f826d1262 0x1ce434986a90df2 0x52e4a9872f1266)))) (q (q (q (w 0xcc40a5866710e5 0x1f3a118c2b313f2 0x2e040bf880f09f2 0x1b9437689350d4e) (w 0x1435e8a45131a 0x15404887ce858f 0x4340bf80d7101e 0x5ec35381071272)) (q (w 0xbf414687ef0dda 0xb5419f83390a6e 0x1413688ed058e 0x147c11882ab0756) (w 0xaaa048c2b30b3e 0x23744668667002e 0x241a048c0910463 0x71c4e582a31256))) (q (q (w 0x244401a826d01d2 0xa36233887311da 0xb2633380171209 0x2dbc1e280210771) (w 0xb2e25a859f06da 0xb22166c667121d 0x16ac1c082cb17aa 0x1bcc37b899f09a2)) (q (w 0x9bc306860b050e 0x2db416642c984da 0x3a413682c30fea 0x272c01683c48597) (w 0x12d42cf836d16de 0xb261648638805b 0x219c47e81b904da 0x182c306802d0b2e))))) (q (q (q (q (w 0xb22166c28704de 0x21c2164c26d01d2 0xa341648667002e 0x167c2cb826f0c16) (w 0xb2615e82b30122 0xb3416482cb0631 0x9bc305828d0c12 0x167c15980910b2e)) (q (w 0x27b400c42c9857a 0x161c49589e10496 0x238c13681c70b62 0xb416488e10a2e) (w 0x9bc305860d051a 0xa1c19880910b2e 0x24615e82b30b3e 0x8443fb82c1046d))) (q (q (w 0x24ac00c81ed0b46 0x161c0b785b10cba 0x8460e3826d0356 0x8de136892b1801) (w 0x1042048caf90121 0xcec275832b0b82 0xb2619f82f88583 0xb2e5d08a2b14a1)) (q (w 0x222168c0911339 0x13dc29342d38bba 0x1fac0bd84e1006e 0x4742fb81190846) (w 0x1f2c23b82d302da 0x1d745c0817f1016 0x1bb449a86a70e6e 0x8445ea88c10dca)))) (q (q (q (w 0x26e445c808d117e 0x232c13688c30662 0xb4446480171176 0x24415e82b310be) (w 0x230410888be82db 0x1bb2169c5930b32 0x99c5ea87cb084a 0xb4c046816d117e)) (q (w 0x9b416888c91196 0xcc404882b310be 0x262c47d4091857a 0x5b604888cb0972) (w 0xacc43283131315 0x8ac46742d18122 0x2e44305860d005a 0x71c151892b11de))) (q (q (w 0x3a4479826d050e 0x8ac5c588f08457 0x8ae0538af711be 0x1ae43c780b10d01) (w 0x99c222822f00de 0x42402f87d10306 0x1fc410c894117ee 0x204447c840901de)) (q (w 0x3a45e28005089a 0x12bc25a88df119e 0x9b460888f30456 0xcc415980a705a2) (w 0x1be0b682bd0122 0x12b445c81db1175 0x202a058c3310966 0xbec082850b02e2))))))))) (q (q (q (q (q (q (q (q (w 0x11fc4be87cb149e 0x1a9c5d087eb065e 0x1bcc37b88bf133e 0x23240e382a30422) (w 0x2e2c00b860d1182 0x3a40ed88b91762 0x22f405882d304da 0xaf4048806f02da)) (q (w 0x2d8c40541838662 0x2f5437289351702 0x60c45d848f117e 0x5b415e826d0162) (w 0x246048806f117a 0xa4a058c1ab0405 0x232a037c06f0122 0xacc42f833105a6))) (q (q (w 0x24d45c088ca8123 0x5a407081070d3e 0x1f2c52782ca82db 0x202c0c3818b0fd6) (w 0xacc42f826d02da 0x216c45f416d80de 0x5fc04681838d42 0x232c45e87cb05a6)) (q (w 0x9b4198818f0316 0x76e037816d1192 0x9b40468183020d 0x76c40580e10122) (w 0x5b4464806f02d2 0x5b63028a268123 0x237a048c0910525 0x151c1a088ed058e)))) (q (q (q (w 0xeac470804d11c6 0x2be42cf8467000a 0xd044de404d8566 0x2be4026815504de) (w 0x1341a086bc809b 0x5fc0c587c2809b 0x1ce451386a90d6a 0x52c26f8953089a)) (q (w 0x282c0aac1690662 0x76e13782b30307 0x23cc43280ef1281 0xacc0b481db119e) (w 0x203a0edc6f104de 0x11440e0818700a6 0x11ac16c81a90fde 0x24c44c68ba10516))) (q (q (w 0x1a7c4cf8979126a 0x14e13688e50d42 0x3843e7818b101d 0x137c029810702fe) (w 0x76c43188cd11be 0x1bc431984af0556 0x29c2cf816904de 0x16cc1ff40538566)) (q (w 0x237c0ca8b370fde 0x263c13686370cce 0x18842cf8863119a 0x3bc28088728353) (w 0x1a8427482150072 0x113436f8107144e 0xe60ae828702d2 0x2034173831d04ed))))) (q (q (q (q (w 0x23740ca818f0fda 0xe601c88cf10c2 0xb415581a90306 0x14c305860d0c42) (w 0xb61598287068a 0x1bc01c81550461 0x14e33388de8073 0x1bc048804d0059)) (q (w 0x203c0c78052805b 0x1b9449a88ed1702 0x218c522826d051e 0x250410980ee80a7) (w 0x250434f826d089a 0xaac01c805282ab 0x1bc0168091009a 0x16cc16282028073))) (q (q (w 0x6ac0ca8b370fce 0x167c583803880a7 0x219201cc2b30122 0x8443fa415d8456) (w 0x5720c1c7f30fce 0x60c0ca81a98cce 0xa3425a833105ce 0xacc4dc85970a7e)) (q (w 0x84443841838b3e 0x5720e0c905121e 0x2e0440a8667031e 0x8445f986e5126a) (w 0x2e820edc26d0662 0x65437987f3133e 0xb340e3815d0546 0x76c47081b911fa)))) (q (q (q (w 0x14fc14684b504da 0x167c15989b90b2e 0x14c0d4415d8306 0x12d40ae886710d2) (w 0x165c29f828d068a 0x7042cf82b31372 0x26e4159853f051a 0x13401680390b2e)) (q (w 0x2442cf806f0662 0xe3c1d9402d857a 0x58420e815e8073 0x14e1578002809b) (w 0x14602880430769 0x1be2ca839115bd 0x11040ee85e30bed 0x5763f185e28123))) (q (q (w 0x1104255833d0a69 0x28ec02a850682bf 0x82425f80d7092a 0x14240b4800d0b8e) (w 0x75c5ad87e30a6a 0x12ac03785830012 0x5742fa41838882 0x12ac03780910306)) (q (w 0x12ec48340918882 0x7c3328a131222 0xdac2fa83fd0ba2 0x12ac03781d31046) (w 0x1224483401f8882 0x7c2d9866502bb 0x18b43ca876d0f2e 0x12ac03781d31046)))))) (q (q (q (q (q (w 0x17c528401f8882 0x7c3fd87dd0307 0x208c316879f0d52 0x2d6c284800d03a6) (w 0xd1c0cb806f0006 0x11042558bdb060e 0x57c157801d0122 0x2461a28534803f)) (q (w 0x110425587e3003e 0x57e13181bc803f 0x199447680230069 0x40c2c588d0806b) (w 0xa601a87ff0052 0xb9c0d4c1ab13f5 0x18b43f688d10f3e 0xd43ff41b98206))) (q (q (w 0xa6014825b0372 0x238201aca7711a1 0x8e01a802314ee 0x48c0a082810a39) (w 0x8c2c188230592 0x28f4105804f0b66 0x1104014819500ee 0xaac1b583d707a6)) (q (w 0x8e143801d003e 0xa612d810308c5 0x1472011c02300a5 0x8c01ac1f3043a) (w 0x8e00f83d307ae 0xe7c010859514a5 0x242208bed08f6 0x6ba010c36f0962)))) (q (q (q (w 0x199440d404f871a 0x1e5c071815d00ef 0xc14c862d03be 0x173c110803301a2) (w 0x160c1d685b3044e 0xd142fb85f514ea 0x105c299818f032e 0x2d740048441162a)) (q (w 0xdbc010804f003a 0x2f8c3dd40338962 0x13e07182230216 0x1aa402780771039) (w 0x96c02a862d0f3e 0xed42c184db003a 0x840198adf15b6 0x11042588b5d06de))) (q (q (w 0xa601482aa8043 0x8c0108033803a 0x1fb200fc02d003e 0x2cda010c7ef0206) (w 0x268c37d40238b36 0x88c4e1404f803a 0x1dc33287fc80ef 0x1de316879f0d52)) (q (w 0x1dc40d87d70ff5 0x154316879f0d52 0x741d983b50b06 0x1de5ef84b10882) (w 0x243c48288310005 0x19940bc406180c2 0x1e5c494806100a6 0x3b42c185950c5a))))) (q (q (q (q (w 0x105403b835b06da 0x742998b130836 0x8fa030c4b10882 0x1e7c3548107081e) (w 0x5a42c180778c5a 0x14142ed88228217 0xecc1c780648247 0x1dc091836d0796)) (q (w 0x5a42588441003a 0x13c0c781970216 0x13e019804f00c2 0x19400782af0159) (w 0x17341f040618776 0x2f7c03083950ade 0x189c41c84cb08b6 0x11fc095801d0a0a))) (q (q (w 0x173a030c4410962 0x1842f184c103fe 0xf74220801d0a0a 0x87423f810b0256) (w 0x12c4220804f0a6a 0x13e00f825b0066 0x3dc17483550765 0x16243a8406181fe)) (q (w 0x1de237876280cb 0x3dc52480af0309 0x42056c6290956 0x12ac07f81b30942) (w 0x2b403b410b8c52 0x2d6a03bc10b003a 0x1dc027410b8a12 0xd142fa404f803e)))) (q (q (q (w 0x1442f183f70a6a 0xf4c2208b2b039e 0x12ac44e861b01fe 0x16942e383a080a3) (w 0x1de1918987064e 0x1461e9844100a2 0x187203bc3d300ed 0x8140e986450a7e)) (q (w 0xf5c00e81d7166a 0x110423080771656 0x1441ea828301ee 0x243a028c6290ac2) (w 0x742ca80498092 0x12600e804880ef 0x186c1a980431655 0x25fc0d8876f1492))) (q (q (w 0x57c4c380490722 0x10e255844100ee 0x10c07f80f707a9 0xd4019404380a2) (w 0x13c1e983d70086 0x1994465401f803e 0x7c00e80339192 0x16f412a85f8803f)) (q (w 0x28c29b40358b1a 0x7c38688bc8087 0x13e00b81c88093 0x26a028c01711bd) (w 0xab40ad8047088a 0x16430c82490bee 0x189c36c85dd03a2 0x19ac0ae40778b2a))))))) (q (q (q (q (q (q (w 0x208c029862d0f2e 0x9741028a0900ee 0x12435e81210112 0x7c04286590b66) (w 0x814504807700a6 0x1af4090808904ba 0x1de32c85b30092 0x8b431681a90f3d)) (q (w 0x13a042c2d51046 0x17740e8851b0722 0x13e29b80850b2a 0x13a042c01711c1) (w 0x14c03b8049003e 0x13c2cd808c809f 0x19a442c40498092 0x1de333888a809f))) (q (q (w 0x23e2044c4ad0269 0x1446f408d80ba 0x28e33488dc8137 0xfb207bc43d0a69) (w 0xf400140ff8c2e 0x486604808c807b 0x2be445e4123802e 0x21fc09188df0257)) (q (w 0x232091c8650566 0xac400141418cd2 0x5762268be082b7 0x232a0afc02d056d) (w 0xad40af41798a8e 0x5e40d4c04f02bf 0x164c5d883ab00ba 0x164c5cc81230c3e)))) (q (q (q (w 0x303c0bc41af8246 0xaa402e85470566 0x6bc2c98b990a8e 0x19a402e41238246) (w 0x48c0af8a9482f3 0x21e403a812282bf 0x145a0d7c15f0566 0xaac00b88ed0cde)) (q (w 0x187c0d7826f095e 0x199c0d7cb8b0246 0xacc0918a050246 0x25fa091c1af02be) (w 0x19d40a5406180c2 0x13f20a5c005044a 0x23b40028225096e 0x57e1d18b8b1196))) (q (q (w 0x5a402f885d0fbd 0x3bc0aa84b70212 0x30ec47d84ed1196 0x89448d80e90296) (w 0x57c00188ed000a 0x12bc4b940ef8246 0x2372077c0ef1196 0x3be46580ef0b2e)) (q (w 0x52e476816311f5 0x233a0aac66901dd 0x9d4152409b8136 0x57e14e80a70542) (w 0x2b7a042c0851209 0x341ab4007800e 0x3de0c980f682c7 0x5565c58155054d))))) (q (q (q (q (w 0x237c0d7c4b71175 0x12b425788bc8373 0x55404680170372 0x55600182b51716) (w 0x554001860700ed 0x58a0dcc2bd01de 0x19bc0dc41638022 0x21f2077c15501de)) (q (w 0x25c0914155805a 0x25e01680ef050e 0x303a077c02d10f1 0x173c59b4123805a) (w 0x141449e823d03fe 0x8920dcc44115ca 0x291a0dec00513fa 0x2dc23a41c18c42))) (q (q (w 0xbd400141c98c7e 0x9f41928a6c839f 0x12ac29a41d185ea 0x33e067800283af) (w 0xa0edc8ab0d41 0xa6c00141df84fe 0x8164aa800283e7 0xa069c28701a5)) (q (w 0x31400140cb8196 0x3260648002818b 0xa105c2970005 0x9ec00140d181a2) (w 0x84e13e80028423 0x6da10ac2f10005 0xa5400141b7850e 0x8b618080028457)))) (q (q (q (w 0xa117c5430005 0x2b240014231957e 0x9d62bf80028493 0xa13bc9570005) (w 0xa1c51c427b932a 0x9fe567800284fb 0xa140c2ff0005 0x226400142838aaa)) (q (w 0xa361438bea8517 0xa094c1290005 0x8ec001428f86e2 0xa4e1bb80028477) (w 0x59a14ac2870789 0x85c0014167850e 0x2e0058002842f 0xa143c28705d5))) (q (q (w 0x96c474400383a2 0x236404b88d283a3 0x3960728708852f 0x18ca0d2c1a50521) (w 0x12ac3ac40ab8156 0xa6e0ca87f88533 0x12ac5318c050a69 0x116417d42a783b2)) (q (w 0x2d7439f42a9894a 0xabe22c81a0855b 0x14244b640ad815a 0x18a402584ab001a) (w 0x22740938b4b08b2 0x12e05684ab08b2 0x4a040c08110e1 0x34c250849b016e)))))) (q (q (q (q (q (w 0x12ac3048b4702ce 0x1152056c2af08b2 0x12ac13c8101015e 0x128453c8010816f) (w 0x20e2080c3930956 0xd4c080c101092e 0x12ac05b8b4708e6 0x49e157804b08b2)) (q (w 0x4c28480ad1145 0x3c13a80b50942 0x20e2007c2af0956 0x3e00781270a1e) (w 0x104a056c2af0201 0x2b4457877917be 0x31c2558b5d0c42 0x11042d640ad801e))) (q (q (w 0x3c06380ad016e 0x11d4157804b08b2 0x2aa2007c4590956 0x9944c8404b870e) (w 0x1e4c5cf8900815b 0x23e205ac00f0cb2 0x2de43f88bd03d2 0x21e2063c0050449)) (q (w 0x97c2fa4101801e 0x198c14985c30ba2 0x10f41508b810bfe 0x1e543e286f90f5a) (w 0x18b4445820d0f3e 0xc740708665079a 0x4b44404127911a 0x25c444858b10f2)))) (q (q (q (w 0x18407f875e83d3 0x1654255806f1492 0x216421d88790722 0x201428481f9024e) (w 0x14340f484ed0a1e 0x2d6a030c0971112 0x1124402806f8a1e 0x1e7c37c81c7111a)) (q (w 0x1fe207fc5890c5a 0x98449040218042 0x267c4bc829e824f 0x16fc2cd855683d3) (w 0xb4474422586d2 0x90c474427584b6 0x14cc05285f684f3 0x117434780d2853f))) (q (q (w 0xdb4239847b0c2e 0x33413e42af8b36 0xabc2cd836d08e6 0x442168038819b) (w 0x85c1ab84728073 0x7da13ec36d019a 0x9da01cc039086e 0x9f213bc28f0c2e)) (q (w 0x33413b836d0072 0x288c47c40398b36 0x116c59740cd93c6 0x12c406640398072) (w 0x5c12d42778072 0xe4253827704fb 0x117422d816284ef 0x12c409388f682c7))))) (q (q (q (q (w 0x9dc25384b511d2 0x49c47440398072 0x6fc0e389a6824f 0x9de00b88e8837f) (w 0x284201fc441007d 0xabe3cf86930c9e 0x12b40e081b30739 0xff40c241b38c42)) (q (w 0xf740d941c18752 0x2b4406341b3812e 0x7c40bb87ca8563 0x76452b8ab482ef) (w 0x90a0ecc4ab026a 0xd0c38841f1800a 0x16540d885c3166e 0x12ac09a81488487))) (q (q (w 0xad62e187e30293 0x1f8c0a483a714ad 0x9d215ac4ab056a 0x1f2213ac2b5002e) (w 0xb404f42b58a12 0xade5738658813f 0x9e2162c2751171 0x264407c84b3002e)) (q (w 0x196413a80b50b86 0x27c13d861304ca 0xaf44634279858a 0x1faa163c275013e) (w 0x6540cb817782ee 0x128c20680108593 0x202c28782b70a62 0x121c3a6817101ae)))) (q (q (q (w 0x4a406580c5021a 0x1aa452781770f96 0x4a63d0862d0f3e 0x14c428685c30239) (w 0x1e84164812903fa 0x184c30482650cb2 0x19642de827b0c7e 0x27c1328275058e)) (q (w 0x7c415e802e8253 0x27c13c84670252 0x4a613e802e813f 0x5de46e800511d9) (w 0x2194430810310c5 0x241bf81f683e3 0x14ac2e18b6b162a 0x182422080970ca6))) (q (q (w 0x22ec2cf84b70c66 0x167c45d41fd8512 0x11d4105865684eb 0x18cc304860d03fa) (w 0x238445d8237096e 0xa2413a809711c6 0x23b404f887d0622 0x188c0d7863283fb)) (q (w 0x6be13a81fd10c6 0x6be0d78b0111bd 0x5520fec22b0609 0x162400041af835e) (w 0x8ae338878e8003 0x17e432a86410b49 0x9d63018bd4846f 0x12e29c8ac10095)))))))) (q (q (q (q (q (q (w 0x9e628a85131719 0x11645a581c90309 0x1c0432b41c98726 0x1f6c08187cc84fb) (w 0x31409f42898f9e 0x1104033413f822a 0xb5c2e8834c80cf 0x2ad429c85c30bea)) (q (w 0x2cc3b784a11222 0x12ac0ec81350332 0xf448388fb0882 0x85610a822d08fa) (w 0x1de215bc3650ebd 0x27c3c342c78cd2 0x5c3c042c9803a 0xb36335878e8597))) (q (q (w 0xb263bc87630592 0x1f241a98ac50595 0xf541ed83e10592 0x19dc45742c98ec6) (w 0xb4600b87628597 0x1e3c1ab8ac30595 0xd4c164875f1202 0x104a164c2d10f02)) (q (w 0x47457c88af0092 0xf541f082c9011e 0xb32165c76307b6 0x23c57c88af0436) (w 0xf6c08e87630592 0x107a10dc3e107aa 0xf84164808f15f2 0xb363b183db07aa)))) (q (q (q (w 0x2024166806f0f1d 0x18b43cf86f91702 0xb2c3c3821b0b0a 0xd641a986150e92) (w 0x23c08e8af9115e 0xf6c1ea83e10592 0x1de2037c7790ec6 0x53c221411d8cd6)) (q (w 0x56c01e878f095a 0x23c1ab83550c42 0xf6c1ea876307c2 0x1bc1648755018e) (w 0x53e00b81ae811f 0x9e210dc66b04c1 0x12c452b42618a1e 0xb262d185ae84f3))) (q (q (w 0x2e2165c00f1081 0x168c20040b98176 0x276196809c8177 0xa7a00cc5870031) (w 0xe940e0429f888e 0x1de4047841e8383 0x1e3c04f82b6859b 0x23c4578763059a)) (q (w 0x23c1b288ae859b 0x23c029875e811f 0x23e03782cd0f0e 0xadc03780ad0ec5) (w 0x16f42ab8599115e 0x23c3b1835906a6 0x22bc047c46f00df 0x1ba166c599056f))))) (q (q (q (q (w 0x19d43af42d18cca 0x18842578b4885a7 0x6dc15e82d285d3 0x155c2ad8b8d0442) (w 0xd6404788af091e 0xf841ea806f06a6 0x22ba110c2cd07b6 0x4743c742cd8ce6)) (q (w 0xb4163875e823b 0x18b445742d380de 0xb4e4cf879705a6 0x22bc31682af0f5d) (w 0xa4416f875f005a 0x1bc2c381ab05a6 0xabc1108748855f 0x1d340d880cc8443))) (q (q (w 0x22bc037864706a6 0x6c6110878b012e 0x6c60d889b90ea9 0x6c60d8859f0e99) (w 0x1de40d882d1115d 0x88601682b68363 0x6d4306826f0e99 0x8843af82cd06a6)) (q (w 0x47608e81b580de 0x1d7c08e802d115d 0x6d43c7806f0cea 0x1bc081822a823b) (w 0x4743aa81b10f02 0xecc58a829e8207 0x110425b83bd175a 0x19d40fa878f002a)))) (q (q (q (w 0x1d34016859f0ebe 0xa543a481ab0b0e 0x40c45780970f16 0xd641a9806f0362) (w 0x1d7c163806e802b 0x5600a88af057a 0x64c383406f811e 0x17c42887dc811f)) (q (w 0x1bea081c4410962 0x257458983cf14c2 0x1aa408182231036 0x24143fd87c70f3e) (w 0xe42588bdf0882 0x247c198847d0556 0x23ac46488f9011a 0x47622082988207))) (q (q (w 0x22120c9ca5b0ff1 0x21e20d8c913005a 0x6d6016887d15f2 0x11ac302860102b1) (w 0xad20acc1ab0d3a 0x227415642218a1a 0x88e22c84a708ea 0x213a115c4ad0279)) (q (w 0x18942bb83d105aa 0x196214ac5950722 0xa542ee85e50a6e 0x1e3a14ac66d10fe) (w 0x2e3210bc27f042e 0x15c0f74299885a 0xa7e58e8b2883df 0x1e3a126c24d0be9)))))) (q (q (q (q (q (w 0x3d64c1849b01ea 0x77c5458ba300b5 0x1e3c10b838b0516 0x16e13f898301ea) (w 0x2ca207ac459053d 0x52020c041008a 0x59408a8117012a 0x13c447c401582c2)) (q (w 0x25616c8b08808b 0x2dfc13888870985 0x11ac2db84d90c96 0x1db43b487370d96) (w 0xd8437286eb0dda 0x6ac4d4829106ba 0x31c22685390b0e 0xe1433f8bf6822b))) (q (q (w 0xd406640e781ce 0x16242c588f111de 0x185201ac2b910fe 0x23c447780cd0a7a) (w 0xa520b0c5890b16 0x9ec18e88ef137e 0x35c1308811162e 0x18fc47d897f15ae)) (q (w 0x10dc5c6805108be 0x3340248865085a 0x59458b833682cb 0x10dc5c680cd0c7e) (w 0xd40b083af085a 0xd645e82b910fe 0x18b43cf86f91469 0xe442ca832082c3)))) (q (q (q (w 0x23c431288bd02cb 0x994028831d02c2 0x169412688f082c3 0x195411b86410b2a) (w 0x9943238331016e 0x18fc21b829883bf 0x9943128164842f 0x195410b81de82cb)) (q (w 0x175411941df84ca 0x2b042bd804b069e 0xd8407281a7038e 0x14e43d7825906ba) (w 0x5c479816511e2 0x191c19880b700a2 0x24a43cf86a904ca 0x1db40ef85b30f2e))) (q (q (w 0x16a025c62d0f2a 0x98402588cf094e 0x1e543b681df0b86 0x58440880510c5a) (w 0x2f54477404b917a 0x1e7c349826d0b7a 0xb5432c804b0c5a 0x18b43cf86931262)) (q (w 0xd601a88fb0096 0x33401a804910c9 0x264401e403585b6 0x124043404b84ca) (w 0x19dc446862b0096 0x33401a866b002e 0x12633688ca806b 0x1c07d80a50331))))) (q (w 0x24f439684a10776 0x4d44d9823d0bc6 0x4b42cd86c503b2 0xd402484ab0882) (w 0x19b4198801704b6 0xf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527366406229),(1,9224241334397867106356),(2,16979255381),(3,139103589834817),(5,127008962437172),(6,119860593524869),(7,123709488275657),(8,119860593524871),(9,119860593524883),(10,4503165401215313196312055503683704),(11,2072663),(12,4685936921013209456693),(14,139103321989303),(15,123708011634809),(16,9150598488138068492316),(17,1062975421241958576),(19,846764701413228677),(20,1135030815518523513),(21,108313439338637),(22,2040001),(23,1139547059529613432),(25,16913072249),(26,1835129),(27,841883855432596268745663037472),(28,15369674953),(29,1108012517094449353),(30,125350835830836),(31,1013431976244879520),(32,9076770979996406718599),(33,626460531142316860569103245448),(34,1135030264285618272),(36,13422764097),(38,7637807818416556556438),(39,864791192537112630),(41,12953509940),(44,127007486189744),(46,138555177050236),(48,8523409194579947683904),(49,1139536614907257025),(50,66527365955606),(51,1139541562978214089),(53,153935990202390),(55,9798992004),(57,4219219100147671792618166002262152),(58,13422567489),(59,1135012667737251904),(61,1013424278320947295),(62,389300641935207681905832873525591345864708),(63,4683326650489069047411050351887272877389692945),(64,138550679904310),(66,125358687879268),(67,16644489269),(68,1139547610023682263),(70,138555176222816),(71,8301827553025110147208),(72,1013428677374386353),(73,1013430327178428575),(74,169333179768885),(75,2040039),(76,123709958062285),(77,1139533865390080096),(78,4989982850318530796942535959953552),(79,139103321989175),(80,1265541735216627734),(81,116556621840449),(83,1491011),(85,76473745614134475029651656),(86,139103590424628),(87,9076811514592278274198),(88,1387177411485278237),(89,12483698833),(90,1139534415213011132),(92,74357276821028091041325203),(93,32946918338680239438708780),(94,1139537164662710374),(95,136904298913993),(96,1013428677374107805),(98,86321663205428),(99,8322211925),(100,117107988783156),(101,86321663090740),(103,117108525670452),(104,117107988668468),(105,702643465285042229),(106,67102393593621030745907342),(108,153933775626259),(109,153938137899039),(110,16644571233),(111,1788082988123422751),(115,56630687973383),(117,76471642491625597658448016),(118,9298230997419579539653),(119,16711745600),(120,1013430326641549469),(121,9150409306713055330424),(122,609136020532996767301737037958),(123,1013428677172764817),(124,8412688192243150454984),(127,557138004857681285309807460407),(128,1013428127954108480),(129,1135024766794563680),(133,123709756727497),(138,262474421894989857770447536181),(140,1139531116677685405),(141,8080543201829485658269),(142,8560329705424642711688),(143,8449622206189004791919),(144,1135044010328195137),(145,136902620471421),(147,136353804124257),(148,139104865665236),(149,136904231805024),(150,1040457423105220809),(151,103366958029716177836752903),(154,1139534415481471191),(157,56825601668094157741260933),(158,123709555400911),(159,6936696435076882391092),(160,1135044003818635329),(161,4685864852973475381279),(164,76472860093845647872565441),(165,123159664640065),(167,16980582614),(168,1139477233158365237),(169,1139541561568633005),(170,136903559659584),(171,544992733207724063),(172,3984965149814021595189),(173,16711606324),(174,3394592769461329248273),(175,93695662009130803884376068),(177,117112150016204),(179,702644564997996597),(182,414377898385080342),(183,486445391383289909),(187,139102583947390),(188,1135044010395557953),(190,3837215527698195202065),(191,18791276561),(192,16979968157),(193,18790719505),(194,981902929958609095),(198,103916332499085),(201,5760818392849094546946794960715807),(205,6247244621162532862840330510188548),(206,139101979811997),(207,8486529200182671515712),(208,1013427028241260745),(209,4612172453921891459101),(210,169328817643565),(212,1121496371297230902),(215,139104932773974),(216,8053940288),(217,1121520016971981000),(218,16710811712),(219,94569074032693),(220,5111741693820096719849727261769929),(222,186922815889437),(223,74962182511230067832971303),(224,71335220521904399715983500),(225,487302628465918862921509003409571105095684),(226,139101174227101),(228,76472749417889753648931015),(229,3468379732013882802198),(230,1035953267077488745),(231,106115556941876),(232,16644751446),(233,125907840344240),(234,9297870651718048931895),(235,1013428127618637984),(236,9335065929424181657726),(237,1265558229099184181),(238,8560302678328783478967),(241,1121520015763038241),(242,9150598488138068787264),(244,1878051627853119541),(245,869299194304897169),(247,1333122667527847943),(248,7896161326732369723446),(249,846774597487591476),(250,57178967015441),(251,8560262142083443753095),(252,981897982156210240),(253,1044948926493753519),(254,76473745600614878980382772),(256,127008962617545),(257,1387177408263913501),(258,56825417196149820548546612),(259,1396172513025105942),(260,12483674284),(261,12684795956),(262,153933708443665),(263,59487334344221021694586083048166318178),(264,12282388532),(265,12550823988),(266,32703920489919812630157207129716419147248488480820),(268,18790662149),(269,136347965464663),(270,1013427027637182623),(271,1026926276680589412),(272,9150598493086072537208),(273,74961333875435937769693304),(274,125909249663177),(275,138554371768461),(276,1013430327111753888),(277,136904298913999),(278,139100905775156),(279,139100905914420),(280,564565040962561218605871243316),(282,16913006713),(284,125732343802867218601263118),(285,16980074548),(287,66527433064456),(288,544992183921860639),(289,626467483646488383736411332769),(291,1013428127148810399),(292,139101979516980),(295,4501446954581060010003),(296,16644571189),(298,139103590424753),(300,13134568226422474448964),(301,14362288214),(311,136905708183753),(314,169331569483829),(315,139104865665144),(316,1013427027905683616),(318,626472621249171345934132936824),(320,16979959860),(321,139102516387892),(322,9335079440773625217212),(323,85771907293237),(324,9150598488138068394000),(326,864795044049289269),(327,8560320698774203703348),(329,16979968052),(331,116556286443604),(333,9150598476589773553692),(339,9150598488687086141560),(340,8449622215536330580174),(341,138552828133500),(344,391859901187940381),(350,16711688244),(351,1130522268155822230),(352,8560325204022562119839),(353,3726679181193598181398),(354,1139534415011520596),(356,4021840609816753848364),(357,76473118393303623680966832),(359,7084252354570109820981),(363,9335115469570778382486),(368,96716463925149484414402589),(372,136904567349449),(377,8523364153085176357047),(385,74961702787801061547827320),(386,9335174023512558469308),(420,12886392885),(421,1139538264443338925),(424,125908511531209),(433,1459212463857246217),(435,136904567349461),(445,1026932878649892996),(446,1026937276696404100),(462,1035941177416278150),(463,1035945575865442438),(469,1139528367697477686),(480,184724061036560),(481,7933050311282644934790),(483,118211795820692),(484,14093884489946221928510),(488,16980402364),(492,423386199433068552),(503,9113547359708362563741),(515,196266852524068),(531,1878140139814559797),(540,7969916788280344584325),(548,1396185707164516383),(549,66527433039889),(553,16980123821),(572,136347764326487),(575,123709555220625),(583,136904567431383),(585,105561572778071),(588,1013428677374091409),(589,999917878962077846),(591,1261038134314115080),(592,1013428127551529110),(608,8707908164362255843521),(610,1139538264443166921),(611,136905708183678),(616,3514711),(625,7121298993149788815517),(627,76468395468285329530978312),(629,106115691282591),(632,123158188253309),(634,1117015861414043768),(642,9298230997419579539660),(643,544992731664138248),(669,1139531116745236680),(671,15436906723),(696,1044962121103048879),(701,1612349146651205687),(711,9150598493085333971064),(722,12953534641),(732,9150598489234090483832),(733,1639378441399271468),(753,131407076245678),(765,1117015861414002753),(804,16979435581),(835,4564081967968275707289125445165120),(836,1823994134176776196),(840,3514653),(841,3547445),(845,1873633794092630113),(849,3449113),(851,3514649),(852,3547417),(853,3416349),(857,3383583),(862,1139536613296578748),(866,1139536614907257008),(869,1603340847884836900),(871,123709957595281),(872,1819512527466643500),(873,1842030525603495980),(876,1044962122311065775),(888,1121531562515243209),(892,3547447),(911,14610298737421724516418),(915,14905446626656480772125),(920,1135012667737473121),(923,3514709),(931,15638257784),(933,1071984268623224977),(936,66527433064470),(937,8301899612812734611484),(948,3481957),(950,3383655),(966,1265563178176593975),(968,13134550211474074664996),(969,123709488275589),(978,3416445),(980,9664708617),(996,1117012568181407864),(1003,153937466613789),(1009,123709488226505),(1043,1603338098971279413),(1044,1139538264174731440),(1106,138555109081185),(1122,13134550210374361849861),(1152,123709488275652),(1171,1540282755446382614),(1172,3416421),(1178,3383607),(1187,1396163716931960851),(1191,1139540462594072724),(1197,16980566252),(1198,9297884160865784561694),(1203,423388948346871830),(1204,9150310206077084893214),(1211,2548021),(1212,3416405),(1219,106115691372716),(1221,123709555286176),(1223,136905774579798),(1224,16980418748),(1225,968384434159108228),(1231,3416373),(1232,16980222140),(1248,186923621195844),(1250,123709353959584),(1281,6936718953624775065733),(1283,12885925985),(1284,869299194305134752),(1287,186923151433779),(1292,67102393593621030745907350),(1296,314470321470415540720478142508),(1300,1139538264443338916),(1304,572010482681421855),(1306,1396172513494884383),(1318,9150553435095270719608),(1319,13422952457),(1327,1013428677844263072),(1328,123709555318944),(1347,125355399684228),(1362,999917878961578119),(1366,9150589481488032718968),(1368,869299194304913553),(1370,119860593524862),(1378,136903627808964),(1379,136903627808916),(1387,8523395679932775022793),(1390,18790744069),(1394,574473094970082798742581878982),(1400,2576128491667288936085707345477676),(1401,93997893635188841955999766),(1404,16711868617),(1406,8523395679932774531204),(1414,1067478469435760772),(1417,8302007724501753921695),(1419,16980590821),(1426,8486529194685113376822),(1433,123709488275604),(1435,1062977070509400240),(1443,118761551708293),(1445,118211795853513),(1453,123709958054089),(1458,136905774579814),(1460,139104060186781),(1461,586853704731496090487578239174),(1464,70126220946839223790018693),(1470,9076770979996205965462),(1474,1121520016569286804),(1482,1387177408398270493),(1484,136904768757975),(1490,16980222013),(1494,591805464962424588981524570308),(1504,1860038328989499447),(1506,4685864854622742945823),(1507,1116998269227999352),(1510,1022632168259496368033604354070),(1514,169331569106994),(1519,1013427027637182621),(1523,423386199433150495),(1528,1540300897388216351),(1540,123153691705409),(1547,85770296107036),(1564,1139547607807819828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755148 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x178c0a982690be9 0x109c3b682148097 0x1e5c3ca80d700aa 0x26843168065047e) (w 0x2d6c3f1850f156a 0x5a425581350662 0x5c12d804903b2 0x241c48881cd006a)) (q (w 0x3aa028c66d000e 0x17bc04c85dd0a1e 0x17e457280a50cb2 0x16541c8811d16d6) (w 0x12ac22081d900a2 0xcc433680070092 0x1e00b825b006a 0x21e2028c2c510f5))) (q (q (w 0x7442f405b800e 0xd402d8065813e 0xc601881b680b7 0x542052c59b0989) (w 0x29444088830b12 0x12ac09a87e303f2 0x16c01a801704b6 0x1845ad40b7800e)) (q (w 0x1744122820e80c3 0x1d442fa876d01ae 0x18b442c825f0f2a 0xa4c11680ff0332) (w 0x67c44180b70a72 0x170c052888100c2 0x4d400381f91342 0x5a45ad850f0fc6)))) (q (q (q (w 0x5c12d84ab0a6a 0x1e01a805b0882 0x90c3e18b250895 0x52423f81950fce) (w 0x1c04f801d00c6 0x96c25587e30a6a 0xd402d8441002e 0x1c0078048800f)) (q (w 0x40401a801704b6 0xd400b825b000e 0x96c003800f00ca 0x8d4003c035002e) (w 0x16e0ab895c8093 0x243c43882411035 0x18e0ca84e280c3 0x4c008800d00dd))) (q (q (w 0x17d2008c42f001b 0xd2009c43b0b8e 0xca014c0070052 0x29840064033800e) (w 0x206003808080cb 0x29633281571039 0x18649181d500c1 0x129452f822900c9)) (q (w 0x24c288800c80cb 0xcc428f805a8127 0x5a4003801f0102 0x91c0528049006a) (w 0xcc00f80810052 0x75c024803502d2 0x18433289110b12 0x20401482470882))))) (q (q (q (q (w 0xcc01a8007003e 0xd142fc405b8092 0x4b41c88b6b0a6a 0x1104255805b0b2a) (w 0x12401980350052 0x65c3d485068053 0x3a42c5853502d2 0x7c3328081120e)) (q (w 0x96c22080390206 0xcc014800f0962 0xd428f80070092 0x7e24a8438800f) (w 0xa60658a0303e5 0x7aa019c2df059d 0x45c026403585fa 0x4640ce8a09001a))) (q (q (w 0x372024c18705fa 0x14fc05c405b8662 0x2df45a58351001a 0x59c14380d301ea) (w 0x101c413406188b2 0xc42ab40818356 0xc658b86111452 0x12a45638b4700c1)) (q (w 0x296310809708b2 0x1844320834b0411 0xc142cc8b17051a 0x2de57c80a511a2) (w 0xe4143816701e9 0x11642548ac7168e 0x25c05b88db120a 0x16f401840b78c42)))) (q (q (q (w 0x2be403a40318b32 0x4dc05a40b980b6 0x23bc4688b3300ca 0xdec5d28080819b) (w 0x2b142548b4706b6 0x7fc0188af908b2 0x33457c88b90302 0xc60c081ff0062)) (q (w 0x25c01880bd11e1 0x123c48340318172 0x230205ec66911f6 0x2f404088f1017e) (w 0xb7c04b8ac506b6 0x33608581b2817b 0xc404680bd0145 0x76c08240318172))) (q (q (w 0x241ce82bf01ae 0x4e41fe835b06fa 0xb5429a8a4f02d2 0x268421d80f70ca6) (w 0x8ac044800d0b86 0x2be4095848f095a 0xc405c809708ce 0xc605c81210013)) (q (w 0x1f7c2c381ab03e9 0x3dc3348911120e 0x123c11580cd001a 0x2404684ad012e) (w 0x632004c0310172 0x194c14683fd0c82 0x170c21d89a106b6 0x8ac05b800d0102)))))) (q (q (q (q (q (w 0x1fb416e83310112 0x29414b88cf014a 0xc605280a3011a 0x8242f180b30025) (w 0x194c146804b0c82 0x342e1843b1342 0x4e04480970456 0x12e0958331011a)) (q (w 0xc402584e9182d 0x942004c0090172 0x4f400640318662 0xc2025c099026a) (w 0x11f40da40098012 0x192400c40818012 0xb940d2401982de 0x28e11188c68113))) (q (q (w 0x182052c039118d 0xf1c2398b4705e6 0x28c4638061894e 0x21c04084590c52) (w 0x116403040a38102 0x46c3e440618c52 0x243436c803b0412 0x24a421386cb0b06)) (q (w 0xd43ed817f0d42 0x28c44378629130e 0x6ac46381c51032 0x26441e885b31206) (w 0xbf42298b69033a 0x28c46c84e10ff2 0x24040888911ee 0x247a01dc0811242)))) (q (q (q (w 0x2484040803b09ea 0x74437403b8102 0x1434154401d813e 0x13a414d40818a12) (w 0x12ac22088d90a6a 0x231c00e891f001e 0x28e01d80091112 0x2fc43c40b3805a)) (q (w 0x2401d80a30166 0x2ab40e4849a8013 0x28c4161881901ae 0xe448184a704da) (w 0x283c5ea403b9696 0x21a051c99f12f2 0x2432059cab10652 0x6413e825d00b2))) (q (q (w 0x88c17e886f0302 0xe448184a71112 0x3f402440199242 0x21ba024c0870652) (w 0x23dc490803b00c2 0x111434d403b8ff2 0x95416a85f903d2 0x16635e859b0b7a)) (q (w 0x10e059818b0085 0x11ac0a684030791 0x1a4439b8131006e 0x153a030c2910dda) (w 0xfa4349876904ea 0x1c7c39c873507d6 0x28c35081ab006e 0x79c0f08238806f))))) (q (q (q (q (w 0x100c04185bb02b2 0x1c9c18f8037077e 0x149c1e0806105c6 0x1ee4344867909f6) (w 0x37c06c872b0ef6 0x15c22280431032 0x5fc08687db00aa 0x1d6c3d88add020e)) (q (w 0x240c0d580a30d42 0x191c01d88d900b2 0x5ec45689130012 0x23dc3fc8889118e) (w 0xde01888f7114a 0xd200cc0191149 0x1114133819100e6 0x36c3ed805510de))) (q (q (w 0x28c350817f021a 0x16440c890302ea 0x236444480090092 0x23dc01b88c70032) (w 0x23dc02d88f7114a 0x1284057800c8033 0x140c03e40358956 0x1b416480bb063e)) (q (w 0x254328811300d2 0x1acc09881330112 0x1a7c355899f0f4a 0x18dc17381050d42) (w 0x2e544bb8206806f 0x17c01b403b81c2 0x65c01a87db01ae 0x2426081d70b7e)))) (q (q (q (w 0x5ac22088ad1226 0x21bc0ee86290a82 0x2064096890d0076 0x222400e891f048e) (w 0x2484463859b0032 0x288400d81c2806f 0x6e41385870a72 0x24343a38091166d)) (q (w 0x16cc2db85b50036 0x244c00486370ca2 0xb9c22084ab115a 0x240c00e891f0ff2) (w 0x64c088810f1242 0x1a443d581310266 0x1bb4349876d0ed2 0x6ac10186e50dd6))) (q (q (w 0xb9c0b580371206 0x7448f80090ff2 0x231c44482471032 0x65415340098032) (w 0x222446380090037 0x20402540098032 0x6141654019894a 0xde25581351052)) (q (w 0xb4004c0310011 0x123c095403190f2 0x19bc018403b80ea 0x126400940439196) (w 0x4e2568331088e 0x293c3e5825709cd 0x22fc0d585870026 0xec04b88c1117a))))))) (q (q (q (q (q (q (w 0x2402188cb0282 0x260048af90062 0x4e004847911d1 0x272018c009024d) (w 0x99c2d28117009a 0x1f6a01dc1870652 0x8c021c2670306 0x16cc08a86a91206)) (q (w 0x6f40d182e70e72 0x7448f8913115a 0x8e00488e9089a 0x166c0e981fb0f91) (w 0x18c16a81151206 0x23a448988ad068e 0x9c07940498012 0x45c1f7803b004f))) (q (q (w 0x3c402485a5067e 0xca422080230ff2 0x2cda024c21d11b2 0x1ce42d986a90086) (w 0x7448f81bd0346 0x10e00488e9089a 0x9a026c57100c5 0x169401d833f022e)) (q (w 0x189c02187f9009a 0x2364024890d0e8e 0x23dc4b48441043a 0x231c04383290062) (w 0x261a013c889028e 0x163402685f90b82 0x267c05889028077 0x1f5c46c86a10072)))) (q (q (q (w 0x206400488e90046 0x23dc00e891f004e 0x243446388890062 0x193418f819a8047) (w 0x22404a8a210cc6 0x1aa434987b30432 0x139426c874309a2 0x18dc280896717e2)) (q (w 0x10e22680e701c6 0x1fe45ef88d91242 0x244c456890d0046 0x9c40c800911d2) (w 0xc447b801d123e 0x72a011c8c71112 0x126071816b05ce 0xec02a8227011d))) (q (q (w 0x1aa41338109166e 0x21bc0b887430fb6 0x23645e28be7124e 0x140402487f917be) (w 0x110401187471242 0x9c40c80e3118e 0x7448f800911d2 0x8e444803111ee)) (q (w 0x248401186690025 0x5627580148027 0x8e2d2833b1431 0x9e444866908f1) (w 0x1bc2018c1af11d5 0xc201dc8e1131e 0x240aa40498cd2 0x2400980490026))))) (q (q (q (q (w 0x53a024c00911da 0x28a2026c0130012 0x17202bcb170c22 0x1340a04059829e) (w 0x4c016834880c3 0x18c159801280c7 0x32026c04d00ee 0x1840094069887e)) (q (w 0x9bc43c406d8cde 0x4c01680630c46 0x1cc030866f00e7 0x19bc02640618026) (w 0x14028809a809b 0x4540608032800b 0x12dc37888051102 0x21ec43f84410086))) (q (q (w 0x21e40d8888310ea 0x18c3118097005a 0x13400282ab0026 0x1b403080090092) (w 0x18c159888c8013 0x131a019c0130012 0x4c03186230012 0x241a021c00911ba)) (q (w 0x23ec46581150de2 0x25c488891b116a 0x2400980630c46 0x124063867505be) (w 0xe7a004c0430066 0x22009c3b303ee 0x10ec0084009800e 0x5e00b88f88023)))) (q (q (q (w 0xce45d80c71171 0x12c401f82790125 0x3f43148034807f 0x12611e85e28087) (w 0xd9c48f404d83ba 0x6447b4051800e 0xd9c028800701ba 0x18600480ac8033)) (q (w 0x9dc00cc01900a2 0x2322028c007123e 0x640a740638072 0x66334806300a2) (w 0xc74280878d093d 0x18e00380a480a3 0x232a029c00900a5 0x21fa00cc0190072))) (q (q (w 0x2f32036c009057a 0xe40774073926a 0x56a00cc01900c6 0x5b405040398012) (w 0x1844524063820e 0x16e003805b1112 0x236c174866f02ed 0x186016801910f6)) (q (w 0x18406382e90061 0x7f402b406180b6 0x242cc80191246 0x30e444540758cde) (w 0x18400482bd00ea 0x16c0168a0700b6 0xc6063803080b7 0x7ca030c00711b1)))))) (q (q (q (q (q (w 0x2410240758012 0x1f600480ce80ef 0x82a040c0090191 0x2406840838012) (w 0x2260048210810f 0x8b2047c0090425 0x2411740918012 0x25600482308127)) (q (w 0xf204dc0090491 0x24140403d8012 0x2860048282813b 0xa3a051c0091871) (w 0x2411d40a58012 0x2be0048292815b 0x312005c0090015 0x2400140b18012))) (q (q (w 0x2ce00481ce8007 0x7f205bc0090195 0x2409f40b98012 0x2600480288177) (w 0x2482014c00711ed 0x2e402b40bd800e 0x1142cc801915f2 0x16c00388f7005a)) (q (w 0xa92022c05b11f6 0x16c604405795e6 0x23dc022803100da 0x16c00c88cf000e) (w 0x1b605b806e808b 0xcc4022848f0575 0xaac0a7802e816f 0x2dc00386690032)))) (q (q (q (w 0x15e0748056805f 0x6240788b131569 0x1ff402b830f103a 0x246c11281c70562) (w 0xec46e860b16ca 0x110449084b70de2 0xbc46580190a82 0x11405380b7000e)) (q (w 0x1f6c0cb898a805f 0x112437b86a7041a 0x243440c81c701c2 0x123c09684ab048e) (w 0x1c0178889118e 0x1c4908045091e 0x1a1a01dc045091e 0x20143f4875301e2))) (q (q (w 0x18c0f1896680af 0x182c112805709d2 0x3bc22084b70de2 0xc407481c70286) (w 0x21ec0f2887d089a 0x11c03740578032 0x163c03b801501aa 0x1844052822500f2)) (q (w 0x2ac42d282630006 0xe2cd80b3068e 0x259c3ed84ed0d9d 0x8400ac4e902ba) (w 0x20644b482c10006 0x2364074844d0286 0x1c2cd802d11d2 0xe00c809f0556))))) (q (q (q (q (w 0xc010c02d118d 0x16c2b08057038e 0x114017803b000e 0x220c04b81e48007) (w 0x198c08f87da80af 0x134434f87b3041a 0xc742808bf11782 0x25a4181406381d2)) (q (w 0x113410080631032 0x110401688e9121a 0x15c04f82ab0c6e 0x18e0038019052e) (w 0x1f6c2e884470e95 0x1a7c3d9820d0cc6 0x14045f88bc109a2 0x8203bc0e9063a))) (q (q (w 0x64001805700c6 0xbc01d800700b6 0xb44904003808a 0xbc0018007111a) (w 0x123c003886e8007 0x8602d800310ca 0x7c443881a910dd 0xc00c80210756)) (q (w 0xe001887300b6 0x2432010c08d123d 0x1ba017c883005a 0x1c2fd403b8176) (w 0x166c0264045817a 0xc00580670d8a 0x114003891f118e 0x10cc03440458cd2)))) (q (q (q (w 0x114490404d8152 0xe40014045800e 0x44904045808a 0x184001800b1222) (w 0x4a415540018032 0x2e33480450032 0x114005800103a1 0x2222000c0030072)) (q (w 0x4001800700a6 0x1ba000c0030072 0x1b2001c081010e 0x2704462400b8162) (w 0xf447b401986c2 0xf2022c001000e 0x4ac02240578002 0xf446f404580ae))) (q (q (w 0x86c022c001008a 0x11423e814e80af 0x16e33380570e62 0x1824030c0830cad) (w 0xb402b406384de 0x4042405780b6 0x19e09d81ba80b7 0x13c402b80170089)) (q (w 0xb402b8028802f 0x2fc45f4017802e 0x5c47080071206 0x11f402d40298002) (w 0xb410f40298052 0x401480071206 0x26c115800c8053 0x10a006c0bf0366)))))))) (q (q (q (q (q (q (w 0x8845ad40438132 0xaea022c0911342 0x8404f829d017e 0x16e00b80578a3e) (w 0x27c14e800d0575 0x22c12f804c801b 0xc0cc895b0082 0x3e40498b0d07f2)) (q (w 0x1e4c4808b3300ca 0x409a8459016a 0x94c1704003894a 0x1c1400c88c302be) (w 0x1a9c4bc8929126a 0x1fac03586a10d3e 0x38402d80031172 0x3404f814702e6))) (q (q (w 0x5c28f80210622 0x231c256804a8007 0xc02b880b0a1e 0x147c00380210052) (w 0x28c4444003802e 0x8404f8003001b 0xe00b851f000e 0x30c0e080711325)) (q (w 0x4942488083006e 0x2bc05682d704be 0xd44d080990b86 0x18a404484ab026a) (w 0x2d6c00f82208033 0x1140cc8019149a 0x2fc25584410a6a 0x10a00cc51f0042)))) (q (q (q (w 0x12ac43780190a1e 0xe442f4019817e 0x5c1988019118e 0x2fc00e8018803f) (w 0x7200cc51f0042 0xc00f800d005a 0x5c28f80070042 0x7e0d788e88007)) (q (w 0x160c5cc8057118d 0x644634035802e 0xc2c18b99006a 0x5c28f8021003e) (w 0x2a941e14003800e 0x75a00ccad715fa 0x1a9c10687db032e 0x3842208a350dee))) (q (q (w 0x1fa00fc2471032 0x41427687db0d46 0x15400c83e708fe 0x2dc41c8811d15ca) (w 0xc7400f802f0e8e 0x2064274816b01c2 0x222400d82470ff2 0x12ac22088d90cd2)) (q (w 0xa740538017001e 0xa00cc0011226 0x64463401b8cd2 0xa00cc0070006) (w 0x5c00c80bf0246 0xc0298bc68033 0x7e003801910de 0x7c0168039009d))))) (q (q (q (q (w 0x552001c0190006 0xc00388e90036 0x7b41b187908007 0x1b443898689035a) (w 0x2a1c03a40198da6 0x403e81450012 0x7e19882ba8037 0x2f7c04a861b0035)) (q (w 0x6e00081950166 0x142010c9c5002d 0x840cb87db00be 0x1fe440c886f0006) (w 0x5c00f88890036 0x6e00388c7000e 0x50c0e387471219 0x6c46c844d00ee))) (q (q (w 0x18dc43780031032 0x7c444801d123e 0x231a00dc007002e 0x222400d818f007e) (w 0x8600b8007003e 0x6fc00483950075 0x71c2e8890d0b2a 0xa84152866304d6)) (q (w 0x1d0c26886f90f66 0x247c31b80e9124e 0x2cc00b818f003a 0x2224437800300f6) (w 0x8446c801b003e 0x2600b8441000e 0xbe000806700e9 0x13b4011804701a9)))) (q (q (q (w 0x45c017800b07b2 0x1694131805f011e 0x11f455883470512 0x16e2005c0b3031e) (w 0x2c1848009097a 0x63c43780e908fa 0x5c00f88890036 0xc003802111b2)) (q (w 0x2400a87f88013 0x247c00d802111b2 0x3a400f8889003a 0x1c001801710de) (w 0x2402980268013 0x2e12004c003000e 0x9bc306817900c6 0x2e12005c0170012))) (q (q (w 0x1340cc401580c2 0xac288841d004a 0x170c2f5816306f6 0x14ac4a7847508f6) (w 0x27400880830a6a 0x28429d82850156 0x2c0bc80010966 0x2e19880170012)) (q (w 0x5c001847d00b1 0x12459b40118012 0xf4c00983f701da 0x4432380138372) (w 0x11f425b84410b3e 0x5c00480970006 0xca008c0010016 0x11f400580110cd2)))))) (q (q (q (q (w 0x4bc00c400b8006 0xc6c18b860515e2 0xa9415181a70b6a 0x1be4268879104b2) (w 0x1dd43b986bf0eca 0x2eb42bd807306b6 0x141431b824f0ba2 0x14e42c381c701d2)) (q (w 0x220c42c81a100ba 0xb40d8860d001a 0xa4220859f04de 0x18ac04b800308fa) (w 0x12cc233800b014e 0x3bc00080170012 0x4a006c00b0012 0x25c25b84410b3e))) (q (q (w 0x140778001002e 0x11f400680170a3e 0xe400180090016 0x1605e80038012) (w 0x1c490802d0925 0x260008003007a 0x62005c25702f9 0x9cc186824b03de)) (q (w 0x251c15182a50bf2 0x1be40d385b30b6a 0x1afc3b287910a92 0x15ec039835b0eea) (w 0x17428285d1175a 0x14e40e380150342 0x2234304860d0b0e 0xb4263859f1222)))) (q (q (q (w 0x3a40038921012e 0x241c45a891b10e6 0x3c47684410962 0x4465800911f6) (w 0xe449040098006 0x23740018009000e 0x11f401e40078006 0x3601c88728013)) (q (w 0x22007c467000d 0x2fc46540098002 0x14001800911f6 0x2234001814b0013) (w 0x2447640118006 0x448340138006 0x3dc3ef40158006 0x3a4158800b0ffa))) (q (q (w 0x25c25b859f0372 0x4c00480310c8e 0x1400a8587038e 0x3c00380030022) (w 0x244400188cb0002 0x60018005012e 0x4001800d0009 0x140168003111a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h10 h12 h20 h28 h36 h44 h58 h59 h64 h81 h92 h110 h120 h122 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755148 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3964,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1062 85),(R u37 Z1959 37),(R u57 Z2926 57)⟩,⟨⟨Z309,Z4071,Z309,Z309⟩,(R u121 Z1274 121),(R (R Z2191 u44 44) u59 59),Z3319⟩,⟨⟨(R Z559 u76 76),Z4143,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1545,Z2401,Z3613⟩,⟨(R u12 Z796 12),Z1765,Z2646,Z3818⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3985,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),Z2009,(R u121 Z3028 121)⟩,⟨⟨Z379,Z4088,Z379,Z379⟩,(R (R Z1364 u28 28) u59 59),Z2221,Z3433⟩,⟨⟨Z663,(R Z4166 u127 127),Z663,Z663⟩,Z1577,Z2439,Z3666⟩,⟨(R u21 (R u1 Z849 1) 21),Z1845,(R Z2697 u84 84),Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4037,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1167 85),(R u120 Z2054 120),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z450 65),(R Z4107 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1449 21),Z2276,Z3509⟩,⟨(R Z721 u110 110),(R u92 Z1644 92),Z2541,Z3722⟩,⟨(R u20 Z941 20),(R u37 Z1874 37),(R u120 Z2792 120),Z3901⟩⟩,⟨⟨⟨Z174,Z4054,Z174,Z174⟩,Z1222,(R u121 Z2106 121),Z3227⟩,⟨⟨(R u12 Z518 12),Z4125,(R u12 Z518 12),(R u12 Z518 12)⟩,Z1514,Z2342,Z3559⟩,⟨Z773,Z1732,Z2594,Z3764⟩,⟨(R u20 Z999 20),(R u101 Z1898 101),Z2851,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3968,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1971 37),(R u121 Z2935 121)⟩,⟨⟨Z331,Z4076,Z331,Z331⟩,Z1293,(R Z2196 u59 59),Z3325⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z4148,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,Z1553,Z2409,Z3620⟩,⟨Z807,(R Z1788 u36 36),(R u20 Z2656 20),Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3995,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,(R (R Z2034 u36 36) u56 56),(R u121 Z3041 121)⟩,⟨⟨Z402,Z4092,Z402,Z402⟩,(R u92 Z1372 92),Z2252,Z3439⟩,⟨(R Z670 u69 69),Z1585,Z2470,Z3690⟩,⟨(R u20 Z897 20),Z1850,(R u37 (R u21 Z2720 21) 37),Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1180,Z2059,(R u64 Z3161 64)⟩,⟨⟨Z495,(R Z4112 u36 36),Z495,Z495⟩,(R u85 Z1481 85),(R u101 Z2313 101),Z3517⟩,⟨Z731,Z1659,(R Z2562 u58 58),Z3747⟩,⟨(R u20 Z946 20),(R u37 Z1879 37),Z2796,Z3905⟩⟩,⟨⟨⟨Z258,Z4058,Z258,Z258⟩,(R Z1229 u84 84),(R (R Z2138 u44 44) u58 58),(R u64 Z3268 64)⟩,⟨⟨(R u12 Z522 12),Z4130,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1520,Z2348,Z3566⟩,⟨Z777,Z1750,(R Z2618 u59 59),Z3780⟩,⟨(R (R u20 Z1010 20) u28 28),(R u37 Z1906 37),(R u120 Z2897 120),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3972,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R u101 Z1987 101),(R u121 Z2939 121)⟩,⟨⟨Z335,(R Z4080 u36 36),Z335,Z335⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2207,Z3337⟩,⟨⟨Z621,(R Z4153 u127 127),Z621,Z621⟩,Z1560,Z2417,Z3639⟩,⟨Z817,Z1799,Z2676,Z3841⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4003,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),Z2046,(R u92 Z3088 92)⟩,⟨⟨Z406,Z4099,Z406,Z406⟩,(R u92 Z1424 92),Z2260,Z3458⟩,⟨(R Z694 u10 10),Z1606,(R (R Z2485 u110 110) u128 128),Z3708⟩,⟨Z926,Z1858,(R u101 (R u85 Z2746 85) 101),Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4045,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1190,(R u57 Z2074 57),(R Z3183 u58 58)⟩,⟨⟨Z505,Z4116,Z505,Z505⟩,(R u85 Z1493 85),(R u101 Z2322 101),Z3524⟩,⟨Z747,(R u37 (R u1 Z1678 1) 37),(R Z2567 u58 58),Z3753⟩,⟨Z980,(R u37 (R Z1888 u5 5) 37),Z2806,Z3909⟩⟩,⟨⟨⟨Z286,Z4063,Z286,Z286⟩,(R u57 Z1245 57),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u64 Z3276 64)⟩,⟨⟨Z538,Z4134,Z538,Z538⟩,Z1533,Z2387,Z3572⟩,⟨(R u12 Z782 12),Z1754,Z2636,Z3789⟩,⟨(R (R u20 Z1015 20) u28 28),(R u37 Z1913 37),(R (R u120 Z2907 120) u128 128),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3978,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1104 85),(R u101 Z1997 101),(R u121 Z2943 121)⟩,⟨⟨Z346,Z4084,Z346,Z346⟩,(R u92 Z1328 92),Z2217,Z3388⟩,⟨⟨Z648,Z4159,Z648,Z648⟩,Z1570,(R Z2431 u127 127),Z3651⟩,⟨(R Z824 u76 76),Z1811,(R u120 Z2684 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4015 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1154,Z2050,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z440 65),(R Z4103 u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 (R (R Z1444 u76 76) u84 84) 92),(R Z2271 u76 76),Z3470⟩,⟨Z711,(R u92 Z1633 92),(R u57 Z2490 57),Z3715⟩,⟨(R (R Z931 u81 81) u84 84),Z1868,(R Z2776 u56 56),Z3889⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4050,(R u12 Z152 12),(R u12 Z152 12)⟩,(R Z1206 u56 56),(R u121 Z2093 121),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R u12 Z513 12),Z4121,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1507,Z2335,Z3546⟩,⟨Z753,(R u101 (R u65 Z1704 65) 101),(R Z2589 u122 122),Z3758⟩,⟨(R u20 Z990 20),(R u101 Z1892 101),(R Z2830 u56 56),Z3913⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4067 u36 36),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1256,(R (R Z2168 u110 110) u122 122),(R u64 (R Z3286 u56 56) 64)⟩,⟨⟨Z555,Z4139,Z555,Z555⟩,Z1540,Z2391,Z3579⟩,⟨(R u12 Z789 12),Z1760,Z2642,Z3811⟩,⟨(R u21 Z1052 21),(R u101 Z1938 101),(R (R u120 Z2911 120) u128 128),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3965,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1064 85),(R u37 Z1961 37),(R u57 Z2927 57)⟩,⟨⟨Z320,Z4072,Z320,Z320⟩,(R u121 Z1277 121),(R (R Z2193 u44 44) u59 59),Z3321⟩,⟨⟨(R u12 Z570 12),Z4145,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1546,Z2402,Z3616⟩,⟨Z801,Z1782,Z2647,Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3987,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1110 85),Z2011,(R u121 Z3029 121)⟩,⟨⟨Z393,Z4089,Z393,Z393⟩,(R (R Z1365 u28 28) u59 59),Z2222,Z3434⟩,⟨⟨(R Z665 u69 69),(R Z4167 u127 127),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1580,(R u64 Z2445 64),Z3668⟩,⟨Z883,Z1846,(R u37 (R u21 Z2710 21) 37),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4038 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),Z2055,(R u121 Z3150 121)⟩,⟨⟨Z455,(R Z4108 u36 36),Z455,Z455⟩,(R u21 Z1452 21),(R u37 Z2278 37),Z3512⟩,⟨(R Z722 u110 110),Z1646,Z2547,Z3724⟩,⟨(R u20 Z943 20),(R u37 Z1875 37),(R u120 Z2793 120),Z3902⟩⟩,⟨⟨⟨Z180,Z4055,Z180,Z180⟩,(R u120 Z1223 120),(R u121 Z2109 121),(R Z3237 u59 59)⟩,⟨⟨(R u12 Z519 12),Z4126,(R u12 Z519 12),(R u12 Z519 12)⟩,Z1517,Z2344,Z3560⟩,⟨Z774,(R Z1734 u36 36),Z2613,Z3774⟩,⟨(R u20 Z1001 20),(R u101 Z1901 101),(R Z2858 u127 127),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3969 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R u37 Z1972 37),(R u121 Z2936 121)⟩,⟨⟨Z332,Z4077,Z332,Z332⟩,(R (R Z1310 u28 28) u58 58),Z2198,Z3327⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z4149,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,Z1557,Z2412,Z3632⟩,⟨Z811,Z1796,(R u20 Z2662 20),Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3997,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1130 21),Z2042,Z3052⟩,⟨⟨Z403,Z4093,Z403,Z403⟩,(R u92 Z1375 92),Z2254,Z3452⟩,⟨Z671,Z1587,(R (R Z2482 u110 110) u128 128),Z3691⟩,⟨(R u20 Z898 20),Z1853,(R u101 (R u85 Z2736 85) 101),Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,Z2064,Z3166⟩,⟨⟨Z502,(R (R Z4113 u36 36) u127 127),Z502,Z502⟩,(R u85 Z1482 85),(R u101 Z2316 101),Z3519⟩,⟨Z734,(R u37 (R u1 Z1666 1) 37),(R Z2563 u58 58),Z3749⟩,⟨Z956,(R u37 Z1880 37),Z2797,(R Z3906 u36 36)⟩⟩,⟨⟨⟨Z261,Z4059,Z261,Z261⟩,Z1235,(R (R (R Z2140 u10 10) u44 44) u58 58),(R u64 Z3270 64)⟩,⟨⟨Z528,Z4131,Z528,Z528⟩,Z1524,Z2353,Z3568⟩,⟨(R u12 Z778 12),Z1751,Z2627,Z3783⟩,⟨(R (R u20 Z1011 20) u28 28),(R u37 Z1908 37),(R u120 Z2898 120),(R Z3949 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1081 21),(R u101 Z1988 101),(R u121 Z2940 121)⟩,⟨⟨Z336,Z4081,Z336,Z336⟩,(R u92 Z1315 92),Z2211,Z3339⟩,⟨⟨Z622,Z4156,Z622,Z622⟩,Z1562,Z2421,Z3641⟩,⟨Z818,Z1800,(R u120 Z2678 120),Z3854⟩⟩,⟨⟨⟨Z87,Z4006,Z87,Z87⟩,(R u21 Z1143 21),(R u120 Z2047 120),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4100,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 Z1427 92),Z2261,Z3460⟩,⟨(R Z697 u10 10),(R u64 Z1615 64),(R Z2486 u128 128),Z3710⟩,⟨Z927,Z1865,Z2753,Z3885⟩⟩,⟨⟨⟨Z139,Z4047,Z139,Z139⟩,(R u20 Z1193 20),(R u57 Z2076 57),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨(R Z506 u76 76),Z4117,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1496,(R Z2325 u110 110),Z3525⟩,⟨Z749,(R u101 (R u65 Z1692 65) 101),Z2583,Z3754⟩,⟨Z982,(R u101 Z1889 101),Z2823,Z3910⟩⟩,⟨⟨⟨Z287,(R Z4064 u127 127),Z287,Z287⟩,(R u57 Z1248 57),(R (R Z2164 u110 110) u122 122),(R u64 Z3277 64)⟩,⟨⟨Z550,Z4135,Z550,Z550⟩,Z1536,Z2388,Z3574⟩,⟨(R u12 Z783 12),Z1755,Z2637,Z3791⟩,⟨(R u21 Z1046 21),(R u101 Z1934 101),(R u120 Z2908 120),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3979,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1106 85),(R u101 Z1998 101),(R u121 Z2944 121)⟩,⟨⟨(R Z348 u69 69),Z4085,(R Z348 u69 69),(R Z348 u69 69)⟩,(R Z1339 u122 122),Z2218,Z3395⟩,⟨⟨Z654,(R Z4160 u127 127),Z654,Z654⟩,Z1571,(R Z2433 u127 127),Z3661⟩,⟨(R u21 (R u1 Z836 1) 21),Z1813,(R u120 Z2685 120),Z3862⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4034,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1156 85),(R u120 Z2051 120),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z441 65),(R Z4104 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 (R (R Z1445 u76 76) u84 84) 92),(R Z2272 u76 76),Z3500⟩,⟨Z718,(R u92 Z1637 92),Z2511,Z3716⟩,⟨(R (R Z932 u81 81) u84 84),Z1869,(R Z2777 u56 56),Z3896⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4051,(R u20 Z153 20),(R u20 Z153 20)⟩,Z1216,(R u121 Z2096 121),(R u64 Z3219 64)⟩,⟨⟨(R u12 Z515 12),Z4122,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1511,Z2336,Z3547⟩,⟨Z755,Z1712,(R Z2591 u122 122),Z3759⟩,⟨(R u20 Z992 20),(R u101 Z1894 101),(R u120 Z2838 120),Z3915⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4068,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1265 121),(R (R Z2169 u110 110) u122 122),(R u64 (R Z3288 u56 56) 64)⟩,⟨⟨Z556,(R Z4140 u127 127),Z556,Z556⟩,Z1541,Z2392,Z3598⟩,⟨(R u12 Z790 12),Z1761,Z2643,Z3813⟩,⟨(R u21 Z1057 21),(R u101 Z1941 101),(R u57 Z2923 57),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3966,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),(R u37 Z1969 37),(R u57 Z2928 57)⟩,⟨⟨(R Z323 u5 5),Z4073,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1282 u81 81),(R (R Z2194 u44 44) u59 59),Z3322⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u28 28),Z4146,(R (R u12 (R Z586 u10 10) 12) u28 28),(R (R u12 (R Z586 u10 10) 12) u28 28)⟩,Z1547,Z2406,Z3618⟩,⟨Z805,Z1785,Z2649,Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3990,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),Z2026,(R u121 Z3039 121)⟩,⟨⟨Z396,Z4090,Z396,Z396⟩,(R (R Z1366 u28 28) u59 59),Z2250,Z3436⟩,⟨(R Z668 u69 69),Z1582,(R u64 Z2451 64),Z3670⟩,⟨(R u20 Z894 20),Z1847,(R u37 (R u21 Z2716 21) 37),Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),(R u120 Z2056 120),(R Z3155 u127 127)⟩,⟨⟨Z491,(R Z4109 u36 36),Z491,Z491⟩,(R u21 Z1458 21),(R u37 Z2284 37),Z3514⟩,⟨(R Z723 u110 110),(R u92 Z1649 92),Z2557,Z3742⟩,⟨(R u20 Z944 20),(R u37 Z1876 37),(R u120 Z2794 120),Z3903⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4056,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u120 Z1224 120),Z2112,(R u64 Z3265 64)⟩,⟨⟨(R u12 Z520 12),Z4127,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1518,Z2346,Z3563⟩,⟨Z775,(R Z1735 u36 36),(R Z2615 u59 59),Z3775⟩,⟨(R u20 Z1005 20),(R u101 (R Z1904 u69 69) 101),(R u120 Z2888 120),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3970,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),(R u101 Z1985 101),(R u121 Z2937 121)⟩,⟨⟨Z333,(R Z4078 u127 127),Z333,Z333⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2201,Z3328⟩,⟨⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),Z4151,(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44)⟩,Z1558,Z2413,Z3633⟩,⟨Z812,Z1797,(R u120 Z2674 120),Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3999,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1131 21),(R u120 Z2043 120),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z404,Z4097,Z404,Z404⟩,Z1393,Z2255,Z3454⟩,⟨Z687,Z1591,(R Z2483 u110 110),Z3696⟩,⟨(R u20 Z899 20),Z1854,(R u101 (R u85 Z2742 85) 101),Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u20 Z1187 20),(R u57 Z2067 57),(R u64 Z3174 64)⟩,⟨⟨Z503,Z4114,Z503,Z503⟩,(R u85 Z1488 85),(R u101 Z2317 101),Z3521⟩,⟨Z736,(R u37 (R u1 Z1672 1) 37),(R Z2565 u58 58),Z3750⟩,⟨Z962,(R u37 Z1882 37),Z2799,Z3907⟩⟩,⟨⟨⟨Z262,Z4060,Z262,Z262⟩,(R u57 Z1239 57),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u64 Z3271 64)⟩,⟨⟨Z531,(R Z4132 u127 127),Z531,Z531⟩,Z1529,Z2382,Z3569⟩,⟨Z779,Z1752,Z2630,Z3784⟩,⟨(R (R u20 Z1013 20) u28 28),(R u37 Z1910 37),(R u120 Z2901 120),Z3950⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3974,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R u121 Z2941 121)⟩,⟨⟨Z343,Z4082,Z343,Z343⟩,(R u92 Z1325 92),Z2214,Z3341⟩,⟨⟨Z645,Z4157,Z645,Z645⟩,Z1563,Z2426,Z3644⟩,⟨Z819,Z1801,(R u120 Z2679 120),Z3858⟩⟩,⟨⟨⟨Z88,Z4011,Z88,Z88⟩,(R u21 Z1144 21),Z2048,Z3105⟩,⟨⟨(R u65 Z434 65),(R Z4101 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1433 92),Z2263,Z3463⟩,⟨Z700,(R u64 Z1626 64),(R (R Z2487 u110 110) u128 128),Z3712⟩,⟨Z929,Z1866,Z2770,Z3886⟩⟩,⟨⟨⟨Z141,Z4048,Z141,Z141⟩,(R u20 Z1194 20),(R u57 Z2080 57),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z508 u76 76),Z4118,(R Z508 u76 76),(R Z508 u76 76)⟩,Z1500,Z2330,Z3538⟩,⟨Z751,(R u101 (R u65 Z1698 65) 101),Z2586,Z3756⟩,⟨(R (R Z983 u81 81) u84 84),(R u101 Z1890 101),Z2824,Z3911⟩⟩,⟨⟨⟨Z289,Z4065,Z289,Z289⟩,(R u57 Z1251 57),(R (R Z2166 u110 110) u122 122),(R u64 Z3280 64)⟩,⟨⟨Z551,Z4136,Z551,Z551⟩,Z1538,Z2389,Z3577⟩,⟨(R u12 Z784 12),Z1757,Z2639,Z3792⟩,⟨(R u21 Z1048 21),(R u101 Z1935 101),(R (R u120 Z2909 120) u128 128),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3980 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1107 85),(R u101 Z1999 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z349 u69 69),Z4086,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1341,Z2219,Z3427⟩,⟨⟨Z656,(R Z4161 u127 127),Z656,Z656⟩,Z1572,(R Z2434 u127 127),Z3663⟩,⟨(R u21 (R u1 Z842 1) 21),Z1814,Z2687,Z3863⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4035,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),Z2052,(R u57 Z3124 57)⟩,⟨⟨(R u65 Z443 65),(R Z4105 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 (R (R Z1446 u76 76) u84 84) 92),(R Z2273 u76 76),Z3501⟩,⟨(R Z719 u110 110),(R u92 Z1638 92),(R u121 Z2516 121),Z3718⟩,⟨(R (R Z933 u81 81) u84 84),Z1870,(R u120 Z2790 120),Z3897⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4052,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,(R u120 Z1217 120),(R u121 Z2100 121),(R u64 Z3220 64)⟩,⟨⟨(R u12 Z516 12),(R Z4123 u127 127),(R u12 Z516 12),(R u12 Z516 12)⟩,Z1512,Z2340,Z3548⟩,⟨Z763,Z1729,(R Z2592 u122 122),Z3762⟩,⟨(R u20 Z993 20),(R u101 Z1895 101),(R u120 Z2839 120),Z3916⟩⟩,⟨⟨⟨Z305,Z4069,Z305,Z305⟩,(R u121 Z1268 121),Z2170,Z3317⟩,⟨⟨Z557,Z4141,Z557,Z557⟩,Z1542,Z2394,Z3603⟩,⟨(R u12 Z794 12),Z1762,Z2644,Z3816⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z1957 u110 110),(R u57 Z2924 57),(R Z3960 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3967,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),(R u37 Z1970 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z326 u5 5),Z4074,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1288,(R (R Z2195 u44 44) u59 59),Z3323⟩,⟨⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R Z4147 u127 127),(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44)⟩,Z1551,Z2408,Z3619⟩,⟨Z806,(R Z1787 u36 36),(R u20 Z2651 20),Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3993 u36 36),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1112 85),(R (R Z2032 u36 36) u56 56),(R u121 Z3040 121)⟩,⟨⟨Z400,Z4091,Z400,Z400⟩,(R u92 Z1369 92),Z2251,Z3437⟩,⟨(R Z669 u69 69),Z1584,(R Z2457 u44 44),Z3689⟩,⟨(R u20 Z896 20),Z1849,(R u37 (R u21 Z2719 21) 37),Z3875⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4040,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1171 85),(R u120 Z2057 120),Z3158⟩,⟨⟨Z492,(R Z4111 u36 36),Z492,Z492⟩,(R u21 Z1462 21),(R u37 Z2287 37),Z3515⟩,⟨Z724,(R Z1656 u128 128),Z2560,Z3746⟩,⟨(R u20 Z945 20),(R u37 Z1878 37),(R u120 Z2795 120),Z3904⟩⟩,⟨⟨⟨Z247,Z4057,Z247,Z247⟩,(R u120 Z1228 120),Z2117,(R u64 Z3267 64)⟩,⟨⟨(R u12 Z521 12),Z4128,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1519,Z2347,Z3564⟩,⟨Z776,Z1749,(R Z2616 u59 59),Z3776⟩,⟨(R u20 Z1008 20),Z1905,(R u120 Z2889 120),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3971,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),(R u101 Z1986 101),(R u121 Z2938 121)⟩,⟨⟨Z334,(R Z4079 u36 36),Z334,Z334⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2205,Z3331⟩,⟨⟨Z619,Z4152,Z619,Z619⟩,Z1559,Z2415,Z3635⟩,⟨Z813,Z1798,Z2675,Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4001,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),(R u120 Z2045 120),(R u92 Z3087 92)⟩,⟨⟨Z405,Z4098,Z405,Z405⟩,(R u92 Z1421 92),Z2257,Z3456⟩,⟨Z691,Z1596,(R (R Z2484 u110 110) u128 128),Z3707⟩,⟨Z901,Z1855,(R u101 (R u85 Z2745 85) 101),Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u20 Z1188 20),(R u57 Z2070 57),Z3178⟩,⟨⟨Z504,Z4115,Z504,Z504⟩,(R u85 Z1490 85),(R u101 Z2320 101),Z3522⟩,⟨Z743,(R u37 (R u1 Z1677 1) 37),(R Z2566 u58 58),Z3752⟩,⟨Z979,(R u37 Z1885 37),Z2804,Z3908⟩⟩,⟨⟨⟨Z284,Z4062,Z284,Z284⟩,(R u57 Z1242 57),(R (R Z2142 u10 10) u58 58),(R u64 Z3274 64)⟩,⟨⟨Z532,Z4133,Z532,Z532⟩,Z1530,Z2383,Z3570⟩,⟨Z781,Z1753,Z2632,Z3786⟩,⟨(R (R u20 Z1014 20) u28 28),(R u37 Z1911 37),(R (R u120 Z2906 120) u128 128),Z3951⟩⟩⟩,⟨⟨⟨⟨Z35,Z3975,Z35,Z35⟩,(R u85 Z1103 85),(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨⟨Z345,Z4083,Z345,Z345⟩,(R u92 Z1326 92),Z2215,Z3384⟩,⟨⟨Z647,Z4158,Z647,Z647⟩,Z1566,(R Z2429 u127 127),Z3645⟩,⟨Z823,Z1808,Z2681,Z3859⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4013,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1145 21),(R u120 Z2049 120),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z437 65),(R Z4102 u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 (R (R Z1441 u76 76) u84 84) 92),Z2266,Z3465⟩,⟨Z709,(R Z1627 u28 28),Z2488,Z3713⟩,⟨(R (R Z930 u81 81) u84 84),Z1867,Z2771,Z3887⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),(R Z4049 u127 127),(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,(R u20 Z1199 20),(R u57 Z2083 57),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z512,Z4119,Z512,Z512⟩,Z1506,Z2333,Z3545⟩,⟨Z752,(R u101 (R u65 Z1703 65) 101),(R Z2588 u122 122),Z3757⟩,⟨(R (R Z985 u81 81) u84 84),(R u101 Z1891 101),(R Z2829 u56 56),Z3912⟩⟩,⟨⟨⟨Z291,Z4066,Z291,Z291⟩,(R u57 Z1254 57),(R Z2167 u122 122),(R u64 Z3283 64)⟩,⟨⟨Z554,Z4138,Z554,Z554⟩,Z1539,Z2390,Z3578⟩,⟨(R u12 Z788 12),Z1758,Z2641,Z3810⟩,⟨(R u21 Z1049 21),(R u101 Z1937 101),(R (R u120 Z2910 120) u128 128),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3983,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),(R u101 Z2000 101),(R u121 Z3027 121)⟩,⟨⟨Z375,Z4087,Z375,Z375⟩,(R (R Z1363 u28 28) u59 59),Z2220,Z3432⟩,⟨⟨Z660,Z4165,Z660,Z660⟩,Z1573,Z2435,Z3665⟩,⟨(R u21 (R u1 Z847 1) 21),Z1817,(R u120 Z2690 120),Z3864⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1166 85),(R u120 Z2053 120),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z449 65),(R Z4106 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1447,(R Z2274 u76 76),Z3508⟩,⟨(R Z720 u110 110),(R u92 Z1643 92),(R Z2537 u81 81),Z3721⟩,⟨Z936,(R u37 Z1873 37),(R u120 Z2791 120),Z3898⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z4053 u36 36),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,(R u120 Z1218 120),(R u121 Z2102 121),(R u64 Z3221 64)⟩,⟨⟨(R u12 Z517 12),Z4124,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1513,Z2341,Z3551⟩,⟨Z771,Z1731,(R Z2593 u122 122),Z3763⟩,⟨(R u20 Z995 20),(R u101 Z1896 101),(R u120 Z2842 120),(R Z3917 u127 127)⟩⟩,⟨⟨⟨Z308,Z4070,Z308,Z308⟩,(R u121 Z1271 121),Z2188,Z3318⟩,⟨⟨Z558,Z4142,Z558,Z558⟩,Z1544,Z2399,Z3610⟩,⟨(R u12 Z795 12),Z1763,Z2645,Z3817⟩,⟨(R u85 Z1060 85),Z1958,(R u57 Z2925 57),Z3961⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
