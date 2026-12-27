import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2695858 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551351017536) (lf 57349) (lf 57349)) (lf 22542538801160) (lf 7315628109) (lf 2056439)) (node (lf 110512261243017) (lf 91882494582086001678942224) (lf 14295916691) (lf 3318163)) (node (lf 84023517546408279781031942) (lf 35738221977645) (lf 712783) (lf 3293511)) (node (lf 123705863954585) (lf 117111478853765) (lf 132506789388489) (lf 1376296))) (node (node (node (lf 13221568645) (lf 123159664394326) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 14027448519) (lf 16577650871)) (node (lf 927828394321764486) (lf 3691421747) (lf 47834326425623) (lf 3227927)) (node (lf 118209782145159) (lf 1135012671898730668) (lf 140752589553824) (lf 3293533)) (node (lf 55528088969221) (lf 56630687948871) (lf 68727060930637) (lf 105563719991326))) (node (node (node (lf 10134610055) (lf 136354877866086) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 53331750363153) (lf 68726725247036)) (node (lf 3422740499) (lf 4094074917) (lf 1810525) (lf 3211559)) (node (lf 10738671752) (lf 11732417493144888000542) (lf 130307766132901) (lf 3219847)) (node (lf 1026915284316102788) (lf 1035941177416278150) (lf 1135039063399366828) (lf 123156577386536))) (node (node (lf 40133852274697) (lf 16040452239) (lf 132506252353737) (lf 141303956250849)) (node (lf 17044108140563) (lf 1107986125593821334) (lf 139103322218701) (lf 3162419)) (node (lf 87971601760398) (lf 1153027620096835744) (lf 9076870068535266394278) (lf 1245208)) (node (lf 127005338443943) (lf 936859236700815496) (lf 62129655382064) (lf 116560447045686)))) (node (node (node (node (lf 1106053) (lf 125357748158536) (lf 1106053) (lf 1106053)) (lf 92919941079177) (lf 15906513101) (lf 2056419)) (node (lf 7379454317793297612932) (lf 132503030849705) (lf 6241820755) (lf 3211529)) (node (lf 87421443301511) (lf 11658630518499585720364) (lf 12913153246644708950046) (lf 3244363)) (node (lf 106113677861009) (lf 125907840311429) (lf 128108474212521) (lf 1638472))) (node (node (node (lf 882795696314450053) (lf 136353804124246) (lf 882795696314450053) (lf 882795696314450053)) (lf 1532077) (lf 13893165199) (lf 17181909238)) (node (lf 44533509529617) (lf 3691405331) (lf 118211594469526) (lf 3178785)) (node (lf 7896026205551422750854) (lf 4362526767) (lf 194620404039779) (lf 3162467)) (node (lf 10773348927599370608644) (lf 12027736550504854511622) (lf 68726792429613) (lf 123155906297886))) (node (node (lf 13355901063) (lf 11611185293) (lf 101553901283135817486237712) (lf 139104127525053)) (node (lf 945853788618670227) (lf 12617949362) (lf 53332555767885) (lf 3162411)) (node (lf 102265185853586) (lf 4362477601) (lf 1062977070778040484) (lf 92368640737296)) (node (lf 25841275035655) (lf 44535120453641) (lf 132507192058063) (lf 138549740404776))) (node (node (lf 84122371432583) (lf 26941189333009) (lf 8855446076609906966728) (lf 1157563659344281824)) (node (lf 30238650343447) (lf 4094124083) (lf 1135028616763703500) (lf 3326269)) (node (lf 35736342749209) (lf 55531042054213) (lf 9076870067985174806694) (lf 100065759117336)) (node (lf 127005875364007) (lf 745551) (lf 141303419347121) (lf 126456051843126)))) (node (node (node (node (lf 1089541) (lf 138551887888456) (lf 1089541) (lf 1089541)) (lf 128104447385737) (lf 13758931085) (lf 1859763)) (node (lf 9961593105864873598982) (lf 132503030833321) (lf 121510330785989) (lf 3260685)) (node (lf 118207768879239) (lf 106115557187765) (lf 6510223393) (lf 3211601)) (node (lf 864779649745617040) (lf 1026937276964839556) (lf 136904835670185) (lf 1867876))) (node (node (node (lf 4764803079) (lf 131956428636256) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 53331750412361) (lf 16980598971)) (node (lf 7674566190327676371080) (lf 12550840499) (lf 1108003719927611542) (lf 3326241)) (node (lf 2214797321) (lf 532511) (lf 59930162520101) (lf 3342691)) (node (lf 99517145063557) (lf 127008023060679) (lf 139104396091621) (lf 136350046027806))) (node (node (lf 13745036271623) (lf 1433647) (lf 114912858284177) (lf 1139548160517701820)) (node (lf 3556974597) (lf 1499191) (lf 12839366271999406669900) (lf 3309867)) (node (lf 1302559) (lf 141300197728433) (lf 1892455) (lf 109960827043856)) (node (lf 56627600613383) (lf 43985364631560) (lf 131957436235982) (lf 116560312827956))) (node (node (lf 110512261111943) (lf 26941055115281) (lf 5839167571) (lf 1157561459784024256)) (node (lf 47832447000599) (lf 16845873339) (lf 6510272591) (lf 3178821)) (node (lf 35736342700049) (lf 55531042021381) (lf 128108608659625) (lf 117657945423896)) (node (lf 1035923583082487942) (lf 1794255) (lf 9445818464107210014896) (lf 109964048269376)))) (node (node (node (node (lf 565253) (lf 126458065109076) (lf 565253) (lf 565253)) (lf 8560081976655523119240) (lf 1695823) (lf 16712130775)) (node (lf 113810124972175) (lf 132504104607913) (lf 120960574963908) (lf 3227925)) (node (lf 118209782145171) (lf 139101174472885) (lf 140752589652176) (lf 3162451)) (node (lf 24741763391493) (lf 43435608825863) (lf 1941613) (lf 2064508))) (node (node (node (lf 4765048839) (lf 131956697071716) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 62127843418185) (lf 68726792364093)) (node (lf 7674638256168252833928) (lf 12550824083) (lf 16846135515) (lf 3260709)) (node (lf 87971199107208) (lf 3691372575) (lf 59380406698020) (lf 3342701)) (node (lf 125906229502117) (lf 118211393151111) (lf 139104396091565) (lf 105564391079976))) (node (node (lf 22541666164741) (lf 11879702695) (lf 132505178579145) (lf 141304224751809)) (node (lf 1243022086067339268) (lf 30239925518358) (lf 139103322218715) (lf 3244337)) (node (lf 88521357615247) (lf 140750441906352) (lf 56631426072614) (lf 125353990062096)) (node (lf 10847144907794660253702) (lf 128107132035271) (lf 62129722499121) (lf 131953475846196))) (node (node (lf 110511187370117) (lf 62126769446953) (lf 5839151123) (lf 3227907)) (node (lf 47832447049751) (lf 1548349) (lf 794655) (lf 3342661)) (node (lf 10625756950164884619280) (lf 117111747322053) (lf 136904835915977) (lf 131951596797976)) (node (lf 22542605918217) (lf 6241787981) (lf 811091) (lf 125357211287616))))) (node (node (node (node (node (lf 155653) (lf 116561655005256) (lf 155653) (lf 155653)) (lf 26391030841352) (lf 6241755149) (lf 2023651)) (node (lf 6198790635083801870468) (lf 91882494649641645491191824) (lf 14698602707) (lf 3326211)) (node (lf 87421443301523) (lf 68723839311925) (lf 5839118367) (lf 3342663)) (node (lf 106113677910161) (lf 125907571875973) (lf 132506789388457) (lf 1474612))) (node (node (node (lf 11074117765) (lf 125358687682646) (lf 11074117765) (lf 11074117765)) (lf 483373) (lf 16040730831) (lf 2039929)) (node (lf 927837190414786694) (lf 3959857203) (lf 5839052823) (lf 3277079)) (node (lf 6715326495144419672198) (lf 1135011022429913260) (lf 1153045214430625952) (lf 3342685)) (node (lf 55528894341157) (lf 56630687883271) (lf 68727060930605) (lf 109961766567966))) (node (node (node (lf 11208351879) (lf 138553901154406) (lf 11208351879) (lf 11208351879)) (lf 11879686285) (lf 62127843385361) (lf 68726725247036)) (node (lf 10403111059) (lf 32988906012708) (lf 53332555817045) (lf 3227943)) (node (lf 102815008776339) (lf 1581121) (lf 128108474179749) (lf 83572547584016)) (node (lf 1026919682631049348) (lf 1035945575865442438) (lf 1080994217999302828) (lf 125355600674856))) (node (node (lf 40134926016521) (lf 1071953480082833550) (lf 123709085524113) (lf 141303956250817)) (node (lf 30238247673875) (lf 135252212498582) (lf 139103053717709) (lf 3277107)) (node (lf 87421510402190) (lf 1613893) (lf 8781695141208057757862) (lf 86871619387416)) (node (lf 100616656707719) (lf 1044945627757707400) (lf 132507192107217) (lf 117659958689846)))) (node (node (node (node (lf 1204357) (lf 126457259802696) (lf 1204357) (lf 1204357)) (lf 128104447402149) (lf 14027432077) (lf 2056403)) (node (lf 1207006484530044932) (lf 106114751783057) (lf 5704933445) (lf 3293449)) (node (lf 100615985504407) (lf 11658900736126696767540) (lf 1843297) (lf 3260747)) (node (lf 123705863905425) (lf 125908377182341) (lf 136905372803273) (lf 1736788))) (node (node (node (lf 1105927) (lf 138552827412566) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 16040714383) (lf 16712122600)) (node (lf 1771031555610981269512) (lf 3959840787) (lf 135254360342678) (lf 3211553)) (node (lf 1253401) (lf 4362526751) (lf 15504023779) (lf 3195235)) (node (lf 99517413531813) (lf 118211393167559) (lf 13429734148748914294828) (lf 125354929586206))) (node (node (lf 13356032135) (lf 15906218149) (lf 101553901350691461298487312) (lf 1153060609606910172)) (node (lf 3556974611) (lf 12148162724) (lf 68725987057749) (lf 3195179)) (node (lf 119857371898002) (lf 35738221944865) (lf 1044961022799544484) (lf 98965710602256)) (node (lf 56628003282983) (lf 44535120437257) (lf 132507192058031) (lf 100067638165556))) (node (node (lf 92918464454791) (lf 62125695688745) (lf 8855378520966094717072) (lf 1157563659344281792)) (node (lf 47830836387863) (lf 483379) (lf 1135030266232471756) (lf 3211583)) (node (lf 53328528793625) (lf 46734143692805) (lf 132506789404901) (lf 105563317338136)) (node (lf 127005338427527) (lf 181425459019852) (lf 132507057660081) (lf 131953610063926)))) (node (node (node (node (lf 73733) (lf 117661971955796) (lf 73733) (lf 73733)) (lf 128104984289417) (lf 15906611405) (lf 1728691)) (node (lf 87420906365063) (lf 106114751766673) (lf 120960574963908) (lf 3211535)) (node (lf 118209782161559) (lf 139101174472891) (lf 53332488618016) (lf 3244369)) (node (lf 1008911880453030032) (lf 1630279) (lf 8855486620552901755048) (lf 1884262))) (node (node (node (lf 1543626759) (lf 136354475212896) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 62127843434569) (lf 16846119099)) (node (lf 7674638247921714299016) (lf 12148170899) (lf 761947) (lf 3178789)) (node (lf 17593863946248) (lf 3959873567) (lf 55531981545509) (lf 3178861)) (node (lf 125906229469349) (lf 118210990497927) (lf 132507057823949) (lf 138549069316126))) (node (node (lf 22541666164743) (lf 3288719399) (lf 132506252353743) (lf 1153060608667254972)) (node (lf 5704458245) (lf 3691405351) (lf 12839492374438441861196) (lf 3326251)) (node (lf 270367) (lf 141300197728417) (lf 56631493189671) (lf 116557896908816)) (node (lf 56628003266567) (lf 43985364615176) (lf 131957436039342) (lf 123157382692916))) (node (node (lf 84122371432581) (lf 62125695672361) (lf 6107603027) (lf 3162371)) (node (lf 47832446984211) (lf 12550824091) (lf 794711) (lf 3195205)) (node (lf 53328528744465) (lf 11953868503918762827780) (lf 136905372803303) (lf 123155503644696)) (node (lf 1035927981531652230) (lf 14631420108) (lf 9445818464107209818288) (lf 116561118134336)))) (node (node (node (node (lf 4630814725) (lf 131955623329876) (lf 4630814725) (lf 4630814725)) (lf 1044928033423917192) (lf 5436465223) (lf 16712130743)) (node (lf 113811198713999) (lf 132504104607889) (lf 14765695172) (lf 3277077)) (node (lf 100615985488007) (lf 139101174472877) (lf 123709823778976) (lf 3277139)) (node (lf 55528357437477) (lf 56630687899719) (lf 68727060930661) (lf 92369580261406))) (node (node (node (lf 10134560903) (lf 136354743648356) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 62128917192781) (lf 8389492828)) (node (lf 1204243) (lf 1482805) (lf 14832853147) (lf 3309861)) (node (lf 10738671766) (lf 450607) (lf 55531914428452) (lf 3285391)) (node (lf 125905692565637) (lf 127007486173319) (lf 132507057627309) (lf 109962437656616))) (node (node (lf 40133852209157) (lf 16040468655) (lf 132506252353741) (lf 141304224686305)) (node (lf 1243039678253383684) (lf 100617260679318) (lf 139103053766869) (lf 3260721)) (node (lf 88521357582479) (lf 140750441906336) (lf 6912786470) (lf 126453501706256)) (node (lf 10847144912193109417990) (lf 114912455614601) (lf 7584186448) (lf 138550545711156))) (node (node (lf 110512261111941) (lf 62125695639569) (lf 12470404365078758055954) (lf 3252619)) (node (lf 47832446984199) (lf 35738222026805) (lf 745559) (lf 3162439)) (node (lf 10625756967207516225552) (lf 125907840344261) (lf 136904835915945) (lf 136349643374616)) (node (lf 26940786663433) (lf 7315529805) (lf 811059) (lf 126456722931776))))) (node (node (node (node (node (lf 155655) (lf 117661166649416) (lf 155655) (lf 155655)) (lf 26391030824968) (lf 14027432133) (lf 2023635)) (node (lf 7379382255801213173892) (lf 106114751783081) (lf 14430134419) (lf 3350935)) (node (lf 100615582834835) (lf 68723839311917) (lf 712735) (lf 3162443)) (node (lf 123705863954577) (lf 125908377247941) (lf 136904835899593) (lf 1490998))) (node (node (node (lf 13221601413) (lf 126458199326806) (lf 13221601413) (lf 13221601413)) (lf 163831125229612) (lf 14027448463) (lf 140754200477928)) (node (lf 26940249612297) (lf 3557187603) (lf 47834259308566) (lf 3293463)) (node (lf 7895918115861830975622) (lf 4362559543) (lf 1859683) (lf 3211615)) (node (lf 10773132750418941878276) (lf 12027664488512367419398) (lf 62129722466349) (lf 116558836432926))) (node (node (node (lf 13355835527) (lf 138554572243056) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 62128917192721) (lf 141304224768221)) (node (lf 12013723795) (lf 103915996995749) (lf 68725987057755) (lf 3309863)) (node (lf 120407194820755) (lf 4362575921) (lf 130307497435301) (lf 1179664)) (node (lf 1368103) (lf 1646665) (lf 1135039063399170220) (lf 126455112319016))) (node (node (lf 40134926082057) (lf 1450033) (lf 132505178546321) (lf 141303956119745)) (node (lf 47830433718291) (lf 1107986125593821334) (lf 1135030266232520916) (lf 3309875)) (node (lf 1318945) (lf 46734412161093) (lf 9076843046387410583718) (lf 92369177608216)) (node (lf 127005875314855) (lf 1044949476249747592) (lf 132507057856721) (lf 123157516910646)))) (node (node (node (node (lf 1204359) (lf 131954818023496) (lf 1204359) (lf 1204359)) (lf 97318121824393) (lf 14832738501) (lf 2056371)) (node (lf 112161729937549) (lf 132504104607919) (lf 6241820741) (lf 3326217)) (node (lf 118208171548823) (lf 11658900736126696767532) (lf 6510321745) (lf 3293515)) (node (lf 123708011454617) (lf 954875284611965060) (lf 136905372803241) (lf 1753174))) (node (node (node (lf 1543577607) (lf 125359358771296) (lf 1543577607) (lf 1543577607)) (lf 12483674284) (lf 1071971074416623758) (lf 17181909224)) (node (lf 2951623176328392572936) (lf 11289668611578937106450) (lf 1108003719927611542) (lf 3244321)) (node (lf 2214797335) (lf 532535) (lf 1876069) (lf 3228003)) (node (lf 95119098552453) (lf 127007486189767) (lf 13429788193594314162220) (lf 126454441230366))) (node (node (lf 7305658333200028598407) (lf 15906349229) (lf 123709085573321) (lf 1153060609606910140)) (node (lf 5704458259) (lf 103366241173668) (lf 68725987057741) (lf 3244331)) (node (lf 119859250970779) (lf 35738154827808) (lf 1062975421309026468) (lf 100065222246416)) (node (lf 30239321546759) (lf 43985364631620) (lf 132507191861423) (lf 105565196386356))) (node (node (lf 92919001325703) (lf 62126769446959) (lf 8855446076609906966672) (lf 1157563659344150720)) (node (lf 30238247673863) (lf 12685107379) (lf 6510305367) (lf 3277119)) (node (lf 35736342749201) (lf 55530236715013) (lf 136904835916005) (lf 109961363914776)) (node (lf 127005875298439) (lf 1695949) (lf 141303419314385) (lf 136351656640566)))) (node (node (node (node (lf 4630585349) (lf 123159530176596) (lf 4630585349) (lf 4630585349)) (lf 792726454291169416) (lf 15906480269) (lf 1126035161941164210)) (node (lf 113809185431687) (lf 132504104607917) (lf 14765695186) (lf 3178773)) (node (lf 100615985488019) (lf 139100906021045) (lf 141302345474257) (lf 3293521)) (node (lf 1351717) (lf 47834058006599) (lf 9150634525732254580904) (lf 1966192))) (node (node (node (lf 2617434119) (lf 138553498501216) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 62128917192783) (lf 138555311210682)) (node (lf 7674638256168252850316) (lf 12550856883) (lf 6241869907) (lf 3195173)) (node (lf 88520954929289) (lf 483383) (lf 59930162274341) (lf 3195245)) (node (lf 125905424130181) (lf 127007083520135) (lf 132507057823917) (lf 98967321215016))) (node (node (lf 40133852209159) (lf 401455) (lf 123709085573265) (lf 141304224751857)) (node (lf 5704687641) (lf 30239992635415) (lf 12839492372788973043788) (lf 3178801)) (node (lf 253975) (lf 141300197630113) (lf 6913015878) (lf 117657408552976)) (node (lf 56628540137479) (lf 114912455614661) (lf 131407076245678) (lf 125356405981236))) (node (node (lf 110510650499205) (lf 62126769446957) (lf 5704933395) (lf 3187075)) (node (lf 30238650327047) (lf 16845856923) (lf 6510272543) (lf 3227973)) (node (lf 53330676293657) (lf 11953940561512800755716) (lf 132506789404873) (lf 125354526933016)) (node (lf 1384489) (lf 1679437) (lf 9445818464106941382832) (lf 117660629778496)))) (node (node (node (node (lf 9463472261) (lf 136353669906516) (lf 9463472261) (lf 9463472261)) (lf 1044931881915957384) (lf 663631) (lf 16577781975)) (node (lf 96217938911367) (lf 8855301943827497320616) (lf 1761367) (lf 3293461)) (node (lf 118208171532423) (lf 139100905971885) (lf 140752589652128) (lf 3178845)) (node (lf 29139809902597) (lf 47833655336967) (lf 62129722662989) (lf 98966650126366))) (node (node (node (lf 11208302727) (lf 138553766936676) (lf 11208302727) (lf 11208302727)) (lf 3984766962290204639244) (lf 53331750395921) (lf 8389492796)) (node (lf 188435) (lf 4094074931) (lf 16846119067) (lf 3326245)) (node (lf 10268885128) (lf 450591) (lf 59380406452260) (lf 3252619)) (node (lf 125906229436549) (lf 127008023044231) (lf 139104127590605) (lf 116559507521576))) (node (node (lf 40134925950981) (lf 11745419407) (lf 123709085556881) (lf 141304224686273)) (node (lf 1243039680132431876) (lf 135252212596902) (lf 123709890928845) (lf 3309873)) (node (lf 87971601793174) (lf 1153027620096835744) (lf 128108608413863) (lf 131951059927056)) (node (lf 100617059377319) (lf 128106595147913) (lf 7584186416) (lf 105565330604086))) (node (node (lf 92919001391241) (lf 62126769446929) (lf 14430150867) (lf 3260675)) (node (lf 84022336846697872777953286) (lf 68723839311931) (lf 6107619359) (lf 3211591)) (node (lf 88521357598865) (lf 112713432342661) (lf 128108608430249) (lf 138548666662936)) (node (lf 26940786647049) (lf 6241755205) (lf 679987) (lf 131954281152576))))) (node (node (node (node (node (lf 141838207991812) (lf 123158724870216) (lf 141838207991812) (lf 141838207991812)) (lf 97318121824421) (lf 14832771277) (lf 2023603)) (node (lf 7379454313395251101828) (lf 97318524493969) (lf 1744981) (lf 3178761)) (node (lf 118207768879251) (lf 68723570810925) (lf 647199) (lf 3195211)) (node (lf 123708011454623) (lf 117111747289221) (lf 136904835899561) (lf 1572928))) (node (node (node (lf 13221798021) (lf 131955757547606) (lf 13221798021) (lf 13221798021)) (lf 1433773) (lf 16040714439) (lf 140754200477928)) (node (lf 44532435656713) (lf 3959873587) (lf 135254360342726) (lf 3326231)) (node (lf 7896026202252887867526) (lf 532539) (lf 6913040483) (lf 3318163)) (node (lf 10773348923201055662084) (lf 12027736546106405347334) (lf 68726792429645) (lf 117658348077086))) (node (node (lf 11208417415) (lf 12684992677) (lf 101553310987325458780586000) (lf 141304224522429)) (node (lf 14161207443) (lf 103366241173668) (lf 68725718605909) (lf 3326247)) (node (lf 120409073901723) (lf 4362575905) (lf 1062977070778040516) (lf 86871082516496)) (node (lf 30239724216359) (lf 40136939708425) (lf 1135037413527748780) (lf 131952670539816))) (node (node (lf 79791760533807327459983364) (lf 35737416622121) (lf 132506252353681) (lf 141303419248833)) (node (lf 17044108140551) (lf 499771) (lf 1135030266232520908) (lf 3178813)) (node (lf 18144022437905) (lf 55530505183301) (lf 9076870068535266164902) (lf 98966247473176)) (node (lf 127004935774343) (lf 1044949476249731208) (lf 132507057856689) (lf 125356540198966)))) (node (node (node (node (lf 9798992004) (lf 136352864600136) (lf 9798992004) (lf 9798992004)) (lf 97318121808009) (lf 15906480325) (lf 1859795)) (node (lf 112161729912964) (lf 106114751766697) (lf 50583239802948) (lf 3178765)) (node (lf 100615582834823) (lf 11658900734477227950124) (lf 6510321697) (lf 3342667)) (node (lf 123708011454609) (lf 1026932878649892996) (lf 132506789159081) (lf 1835104))) (node (node (node (lf 2617319431) (lf 126458870415456) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 1712209) (lf 16980599003)) (node (lf 6493974569610265067656) (lf 12282405043) (lf 135254360244374) (lf 3293473)) (node (lf 1677910025) (lf 532527) (lf 59930162520133) (lf 3309923)) (node (lf 125905692598437) (lf 113812943986823) (lf 13429788191944442740780) (lf 131951999451166))) (node (node (lf 1122313) (lf 15906218125) (lf 132505178595529) (lf 1153060609606779068)) (node (lf 5704687635) (lf 12617949348) (lf 68725718556749) (lf 3260715)) (node (lf 119859250946194) (lf 106115557105825) (lf 1062977070777794724) (lf 105562780467216)) (node (lf 56628540153895) (lf 40136872591368) (lf 131407143362735) (lf 109963242962996))) (node (node (lf 110511187370119) (lf 35737416605737) (lf 1728595) (lf 1157563658807279808)) (node (lf 47830433718279) (lf 12685107355) (lf 794715) (lf 3350935)) (node (lf 53330676293663) (lf 55531042086981) (lf 128108608659657) (lf 116558433779736)) (node (lf 819750800968704134) (lf 1794253) (lf 9445818464107210014928) (lf 138550679928886)))) (node (node (node (node (lf 303109) (lf 125358553464916) (lf 303109) (lf 303109)) (lf 1044931881915957412) (lf 8707854109071898083468) (lf 16712130791)) (node (lf 96217938927759) (lf 106114751733905) (lf 14295908548) (lf 3195157)) (node (lf 118208171532435) (lf 106115557138605) (lf 141302345474209) (lf 3342673)) (node (lf 29140078370853) (lf 56630151028807) (lf 9150666052579047833768) (lf 2031736))) (node (node (node (lf 4764917767) (lf 126459138850916) (lf 4764917767) (lf 4764917767)) (lf 4094009381) (lf 53331750395977) (lf 2072701)) (node (lf 7674638256168252850312) (lf 12282388627) (lf 745555) (lf 3227941)) (node (lf 87971199107208) (lf 483359) (lf 59380406698052) (lf 3309933)) (node (lf 99517413499013) (lf 127008023109831) (lf 139104396091597) (lf 100066832859176))) (node (node (lf 40134925950983) (lf 385063) (lf 123709085556937) (lf 141304224751841)) (node (lf 5704687621) (lf 3691307031) (lf 123709890978005) (lf 3211569)) (node (lf 88521357615255) (lf 106115489988768) (lf 6913015846) (lf 123154966773776)) (node (lf 10846928735012546469894) (lf 128106595147973) (lf 1974385) (lf 126455917625396))) (node (node (lf 92919001325701) (lf 35737416572945) (lf 6107619411) (lf 3195139)) (node (lf 47830836371463) (lf 1126003273486450842) (lf 794703) (lf 3293509)) (node (lf 53330676293649) (lf 11953940565911115702276) (lf 132506789404841) (lf 126454038577176)) (node (lf 26940786663461) (lf 5436448837) (lf 9445818463007429755056) (lf 123158187999296)))) (node (node (node (node (lf 11074084997) (lf 138552693194836) (lf 11074084997) (lf 11074084997)) (lf 1044931881915941000) (lf 647239) (lf 16577781943)) (node (lf 113810124955783) (lf 1466419) (lf 5839151175) (lf 3326229)) (node (lf 118209782210711) (lf 864795044787683500) (lf 1153045214430625952) (lf 3277149)) (node (lf 55528894308389) (lf 56629748359175) (lf 62129722662957) (lf 100066161770526))) (node (node (node (lf 13355786375) (lf 131956831289446) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 62128917192777) (lf 8389361724)) (node (lf 417811) (lf 3557187621) (lf 1126020867820241050) (lf 3162407)) (node (lf 87971199107208) (lf 385055) (lf 130307766132933) (lf 3187075)) (node (lf 810742502202318980) (lf 963883583378350214) (lf 139104127590573) (lf 117659019165736))) (node (node (lf 22541666230281) (lf 16040452263) (lf 132505178579089) (lf 141304224555201)) (node (lf 1237015) (lf 135252212596886) (lf 139103322218709) (lf 3326257)) (node (lf 87971601793166) (lf 140750441808032) (lf 9076870068535266394310) (lf 138548129792016)) (node (lf 96218610196615) (lf 1044949476249747652) (lf 7583957040) (lf 109963377180726))) (node (node (lf 110511187435657) (lf 91880723694654925561987088) (lf 14698586323) (lf 3293443)) (node (lf 84023517438318590189256710) (lf 68723570860085) (lf 745503) (lf 3227975)) (node (lf 106113677910169) (lf 125908377215173) (lf 136905372803301) (lf 1294366)) (node (lf 26391030841380) (lf 7315497029) (lf 6577340466) (lf 136352327729216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb6e16d860705c5 0x3a171c2af05bd 0x2126037884780f2 0x212e2ac85fb05b1) (w 0x19ec366833b0449 0x2ca426c0070cf2 0x2561f9808f012a 0x4ca427c47f0929)) (q (w 0x182c24a485180c2 0x3a42ac64b10a7 0x12ba42bc1030212 0xeac254c4a90c0a) (w 0x21661c08496895f 0x216e32c86570fed 0x216c41a86651001 0x20040c387b290b7))) (q (q (w 0x5fc09f485d906a 0x2186293855490bf 0x1ea2431c7410e0d 0x4fc432c18d02fe) (w 0x21a63a086ca90cf 0x14ea435c5910c59 0x16143bd486d8bf2 0x151a437c76d0eea)) (q (w 0xec42b248718b12 0x21d61d884ac90e7 0x12a243bc3790925 0x162c31648798766) (w 0x21f60d5822c90f7 0x8b243fc6070591 0xde424d4881851e 0x221614c83609107)))) (q (q (q (w 0x194a443c4610a45 0x1a0435248898b62 0x1a96306864c8d03 0xfac36887270e19) (w 0x1864314488b844a 0x223e30d8628911b 0x18aa448c2b30591 0xa641ac48938b22)) (q (w 0x225e1d9800e912b 0x1b4a44cc3190c9d 0x1252369c2250d0a 0x17ec29d489b88fa) (w 0x227e318822c913b 0xb22350c73d0d41 0x10141f248a1855e 0x1a1435348a387c6))) (q (q (w 0x22961d984ac8d4f 0x176a453c1dd05b5 0x6343e648a98b36 0x6343fa48ab8fa6) (w 0xa6410f48ad9042 0x22c6293853a915f 0xb82459c5990ca5 0x12fa45ac6050c26)) (q (w 0x138428c48b78c5e 0x1b4636882249173 0xfca45dc4270ba9 0x41c00748bd881a) (w 0xb82460c111117f 0x41400748c38c42 0x872463c10f118b 0x4e2464c58f0532))))) (q (q (q (q (w 0x5941a648cb80fe 0x130431f48cd84ca 0x2346181863e919f 0xfca469c37f0a95) (w 0x18cc30a48d588fe 0x235e1b183cc8c67 0x19e246cc0630e85 0x92c2e248db8e7a)) (q (w 0x8b246ec5470a96 0x1c2246fc315063a 0x236e1f5800711b6 0xb0a470c38b11b9) (w 0x1cf438448e38542 0x239e15782ca91cb 0x14ea474c5bd0a8d 0x1a1434148eb833e))) (q (q (w 0x1a3c39f87048d07 0x14da342c08b07d6 0x362476c48f0bf2 0x12f431a48ef8002) (w 0x1d41f344bd8c2a 0x23ce0cf81fe91e3 0x185247ac2b50459 0x67c29e48f78c5e)) (q (w 0x1f9c2cd87ea91f3 0x23f621f851291f7 0x10fc47fc06507a1 0x240e2d1863c9203) (w 0x24162fa82650699 0x123a483c0df0265 0x166431d490986d2 0x243626588d09217)))) (q (q (q (w 0x19ec366c6cd0449 0x1a487c0070cf2 0xd6233cc67b0cf2 0x1943c4467b84b2) (w 0x17d420485c69223 0x166c40649138be2 0x13e43d349159012 0x18ca48cc4f3122f)) (q (w 0x9c0df46338906 0x247603283ce9237 0x247e3f383690fbd 0x1e02490c3ff0c75) (w 0x23d416f49239222 0xb1a492c1e911eb 0x1941014927855e 0x24ae0f0822c9253))) (q (q (w 0x1f7a496c43f07a1 0xfaa497c7bb03ca 0xc4411647098e12 0x24ce013838c9263) (w 0x18aa49ac2470591 0x24e62ae89378c2e 0x1e1a49dc6550c4d 0x3543c1493d82ea)) (q (w 0x10fc2228750927f 0x250e14f82cc9283 0x123a4a2c5bf0a91 0x19cc00349478992) (w 0x19d607686738cea 0x4ca4a4c4f30f19 0x60c1ab494b81da 0x253e15082d8929b)))))) (q (q (q (q (q (w 0x12524a8c4f90f49 0x136c1f949538982 0x125c24a840d12ab 0x2556271895492af) (w 0xb624acc481001d 0x152a4adc4a50bfa 0x9c007495d8716 0x2586032813292bf)) (q (w 0x8024b1c59b0c75 0xe2c24d4965833e 0x25a6032896492cf 0x25ae24082b70c29) (w 0x151a4b6c2790f29 0x102c234491b9236 0x1dfa205c0b7015e 0x5f409f496f89f2))) (q (q (w 0x37c16c407f80fe 0x25ce08684aa92e3 0x8924bac4cb0c7d 0x1e2a365c7410d96) (w 0x11f425549778996 0xbd4179861492f3 0x168c183863c85e7 0xfac431872485eb)) (q (w 0x28e12e80a28e4b 0x1292431c0810281 0x9dc1a6497b81be 0x24c618b893092fb) (w 0x25fe113822b0641 0x17724c0c3630935 0x16642a449838b32 0x261e23e8496930b)))) (q (q (q (w 0x262625285f90aa9 0xd7c1ad828b1261 0x19342a082c69317 0x18b431486010c0e) (w 0x183411f82c68a83 0x1b0211fc2450c9a 0x76c434c22510d2 0x15cc3308626931b)) (q (w 0x14ac2b2498f8c2e 0x4924c8c6170ada 0x2232092c00b0012 0x120c25349938cca) (w 0x46424284ac932b 0x46400749978c42 0x19402f87509333 0x267629385569337))) (q (q (w 0x1bce38887410de5 0x267e024804b05c1 0x174a4d0c195059d 0x17e42ac49a3884e) (w 0x269e2bc862a934b 0x156a4d4c61305bd 0x7c16549ab839e 0x115c29149ad8282)) (q (w 0x114c29049af89c2 0x26ce2cd863c9363 0x1eca4dac59b0a79 0x26e641589b78a0a) (w 0x18aa4ddc4c10935 0x18b24dec6170ada 0x110c1e949bf8ae6 0xd7a4e1c0631383))))) (q (q (q (q (w 0x25c13149c584b2 0x272630682c8938f 0x12924e5c1e905b9 0xe4c2ac49a5934a) (w 0x273e00f82ce939b 0x19324e8c04703dd 0xe6c25249d38b62 0x275e01f856493ab)) (q (w 0xb1a4ecc9a10a79 0x184416549db8c22 0x160423085f493bb 0x1a0e341800693bf) (w 0x14ac2b5861d0ac9 0x278e03183d293c3 0xb824f2c28d1261 0x44c4dc49e783da))) (q (q (w 0xe6c2ad49e98216 0x1ec628287b093d7 0xb724f6c1bd0595 0x180417149ef84be) (w 0x27ce22185de93e3 0xb8a4e5c61f1395 0xed41f249f58c3e 0x24d649a82ca93ef)) (q (w 0x27e600580090251 0x27ee13c82770eb9 0x27f616d825d02c1 0x15624ffc4430bc1) (w 0x280e1cd8a018a4e 0x125c502c37f0381 0x19944474a078596 0x1d7c13d88449413)))) (q (q (q (w 0x1d4c13d881a8ebf 0x11842ba83e49417 0x283e2cd87ae941b 0xb72508c18706bd) (w 0x110c3a14a13808e 0x285e26f8494942b 0x286618d83130459 0x286e113822b0645)) (q (w 0x125a50ec52b0abd 0x9ec3fe4a1f8042 0x42c09d4a218e9e 0x28361da8a0c9447) (w 0x1bd2512c39307c1 0x23961ba83eb11ca 0x289e1af89e506b5 0x193a514c31906b5))) (q (q (w 0xda441e4a2b913e 0xacc0944a2d9022 0x9240e04a2f855e 0x10c05140238046) (w 0x92630d82e28147 0x18aa518c6190c49 0x198443d4a338c32 0x269e30b89a690f7)) (q (w 0x249211fc31d047d 0x60c1ad49258c3e 0x28de30289a8946b 0x1a33fc67f000d) (w 0x19f400346778cee 0x19f63648224800f 0xab2112c6cf0449 0x1b9415646c98dc6))))))) (q (q (q (q (q (q (w 0xab637082ac8d9f 0xfaa370c70507d5 0x1c2c1f546e38e0e 0x1c1638683ea8dcb) (w 0x11ea1f5c70f07d5 0x1c6423d47078e36 0x1c2e396852888f7 0x14a2386c7310a51)) (q (w 0x1cbc294470f8e56 0x14a639485288e33 0x1bea35fc73f0d7d 0x1cfc33e46fb8e7e) (w 0xab639f82ac8cfb 0x11ea370c73f0dc1 0x1cfc294447b8e7e 0x1a5e3a086968a53))) (q (q (w 0x1cd235ac7410d69 0x1d0433b471b8e82 0x1b8e3a086e28cef 0x1a62387c7410e1d) (w 0x1cf435b46998e7a 0x1b0e39e86c28d6f 0x1bfa37ac73d0de9 0x1cf438546ff8e7a)) (q (w 0x1ae639d86b88e17 0x1b6a348c73b0d21 0x1cec00346db8e76 0x89639d8224800f) (w 0x1a2a372c73b0dc9 0x1c9c34e468b8e4e 0x1abe39386ae8d3b 0x1c0237bc7270ded)))) (q (q (q (w 0x1c9c38a47018e4e 0x1c8639387208e2b 0x1c1233fc7270cfd 0x1bbc35e47058e4e) (w 0x1b1e37786c68d7b 0x1a7a346c6ef0d19 0x1bbc374469f8dde 0x1ac637786b08dd3)) (q (w 0xb6a36fc6ef0dbd 0x2404a46ef924a 0x67c44e82c2812b 0x1ca61c0800e8e4f) (w 0x137c24a849b0902 0x1cb618187988e57 0x11842c0837f07cd 0x24d400f81c08e5f))) (q (q (w 0xe0c1f347318596 0x159239ac58108c2 0x1cf60f2873b8c3e 0x17dc3188291063d) (w 0x160c2d886530c96 0x170c126864e8e7f 0x126c207860b0e83 0x227626f8855092a)) (q (w 0x24960d982b30595 0x28e6230858f07c9 0x14ec11a83ff1115 0xe7433c4a3b8a72) (w 0x28fe0d882ca947b 0x1d043254a41855e 0x25664ac84948e83 0xd7a521c19f0585))))) (q (q (q (q (w 0x29161ad8a190516 0x23f2523c3630931 0x9e41a64a4982ea 0x11d423988da9497) (w 0x293e21f83d2949b 0x207c516881100ca 0x294e18c878694a3 0x1e244918369149d)) (q (w 0x10ec28949238f16 0xb3c0ca853a94ab 0x170a52bc48f0bf2 0xb1c2098a598496) (w 0x1804303864d0c9e 0x193c122889e94b7 0x74448742458ca6 0x2724327489f8396))) (q (q (w 0x6540e281fe9393 0xabc4938a5d85ba 0x298615882c894bf 0xa2e149828b0459) (w 0x8c102804f0171 0x19e2531c1f5032a 0x73c2ab4a6581c6 0x10ec1f54a678a4e)) (q (w 0x14442ef4a69886a 0x29b62ce85da94d7 0x144427b84ef0e0a 0x12b2537c3350da2) (w 0x13bc5344a718c16 0x13bc53683ea94e7 0xcd43698a7309ee 0x29de07188da94eb)))) (q (q (q (w 0xc3e33e86e7061d 0x6840e680cd121d 0x29e610282030336 0x1c2252fc62114bd) (w 0x14c33c8a7b89de 0xcec53c80d3019a 0x177c21d8435066a 0xa2a53fc79114fb)) (q (w 0x60c3ac4a8194c2 0x1c3514a838f56 0x33401a8a858202 0x2a1e099820301a6) (w 0x1e2c53f8a5f0f09 0x1c1439b85ae94bf 0x334076868294ff 0x1a0a544c13301a6))) (q (q (w 0x334544805900a6 0x132427b83ea9517 0x13bc5458a690a26 0x2a3e08f82de951b) (w 0x2a4e3108a91855e 0x1f8a54ac52f0bfd 0x297c4118a7d1142 0x130c2474a5f8f16)) (q (w 0x2a5e0ed81fe94fb 0x1772459c4c11165 0xa2c1ab4a998b3e 0x2a7608b800e9537) (w 0x299c3c94a9f823a 0x2a8e003869a9543 0xcec19a8a990da5 0x295421a84ef07d6)))))) (q (q (q (q (q (w 0x1e4424a84c10a26 0x474007443588fa 0x2a6630382b30956 0x1352552c411011d) (w 0x12cc553c6e10e3a 0x228421a87849553 0x1e1a21aca5f14d6 0x9c1c74a5f865a)) (q (w 0x2aae11d830e94d7 0x1e32556c1cf0ab1 0x138c43b4435886a 0xbe41a68786955f) (w 0x10d418c893d1563 0x2ace1d88792886b 0x2ad6139826b14dd 0x2ade032836907a5))) (q (q (w 0x1e4255cc1cd05b1 0x16642ed4ab5956a 0x2af654987849577 0x2ad455fc16b0efe) (w 0xd5a55ac4350f1a 0x9e43c38ac184ca 0x14c07381329587 0x60c549874c958b)) (q (w 0x9ec564c96f158f 0x2b2c13c87869597 0x1e2c21a8a8d1586 0x9e4529878d156a) (w 0x3b45324ab5886a 0x24f2561c2d914cb 0x10d4132816506ae 0x25e408f87a09597)))) (q (q (q (w 0x2b36310827909f2 0x226a559cab30f11 0x2b462898acf8982 0x2b4453983350da5) (w 0x1f72539c27304d6 0x29cc566c279159a 0x10d43c68ac115a7 0x2b32560cacb156a)) (q (w 0x29ce539827b1592 0x1fd43aa8183122d 0x9ec5658ac114e6 0x245e55a843504f2) (w 0xc643fa893d15a5 0x10d413c8ab5122e 0x21e608e8878886b 0x23ec48bc4cb0c75))) (q (q (w 0x14da539c7e10fde 0x5941b04ab58b36 0x175c33482651583 0x2b241b04acb8a16) (w 0x29d440b4acd84ca 0x9ec5658acd151a 0x175c334827304d6 0x132c2894a758a16)) (q (w 0x2b24132835e9597 0x26cc40b4ac984f6 0x29bc3c84acd903e 0xbe45668ac9151a) (w 0x19a4139826b14ea 0x245a537c50b0bae 0x1fe43f98a758b36 0x29be13c8a6f1002))))) (q (q (q (q (w 0x19f4564c6e70611 0x29be21a8a6e959b 0x10d43cc8a750f21 0x1784286863a95a7) (w 0x2b4c40f88170b36 0x1772537ca6f086a 0x143c31d4ad38b36 0x2b4256ac7990b36)) (q (w 0x1e642cd863b0a1a 0xb9c3684ad195aa 0x2b443c84ad58e0a 0x229221aca6f086a) (w 0x10d43c648a5823a 0x26660908998886b 0x24f432e831906b9 0x994537c1650f2a))) (q (q (w 0x80401a867295a3 0x34c06685350266 0x11cc224848f00be 0x1ccc39b86e10e2a) (w 0x144c1fd841d0b5a 0x2b5c568879895af 0x802568c3c5046a 0x2b660298133006a)) (q (w 0xfac3bf8a8b1579 0x2af620e84ef09f2 0x112456dc6e30e21 0x29bc55e851295bb) (w 0x2b44476836f04ca 0x1b5a55ec799086a 0xfec14185ad0e36 0x144455b471b846a)))) (q (q (q (w 0x1ccc2d64ad18f12 0x8d41fd85ad8dc2 0x2b5c239890895bf 0x144c20e823515be) (w 0x23b41b4878895af 0x10d455e8ad115ae 0x2b4632e835c957b 0x16b256bca6f0f31)) (q (w 0xe41d44ae1846a 0x8c451d82010a4e 0x1bf412a82830446 0x107c27786e30dae) (w 0x2b8e33e86d49477 0x6429e4ae58506 0x99421a8ad695cf 0x2ba656887ea95af))) (q (q (w 0x8c4575c33515c9 0x2b741fb853d15db 0x1c6e12a871b15df 0x2bc61a1826515d2) (w 0x2a4c578871b158d 0x129a38dc3190686 0x1eb4578c61d0762 0x2b741fb85370a4e)) (q (w 0x1c6c3d2847d15be 0xf1420e84f909de 0x2bd61d583f295e7 0x2abc24a84a909b6) (w 0x1be257bc7e108fa 0x2be600c83730d06 0x2be429e81a111b5 0x13bc05e80ed0b5a)))))))) (q (q (q (q (q (q (q (w 0x37c4508af715f7 0x17c138843d0266 0x144c20e831915e6 0x271c3d24af3878a) (w 0x206411685cb03d2 0x18844bc87531036 0x2bdc1968aea938f 0xb3c18e8315138e)) (q (w 0x7f412a813301be 0x14f429381950462 0x2b741fb83fb0a6e 0x2bda4e3c3c504ca) (w 0x37c57d89790c42 0x9c421e81330fe6 0x13bc4e3805f04ee 0x271e1e2841d09f2))) (q (q (w 0x2bae09981fb05b1 0x271a573c1a115cd 0x144c55e843515e6 0x2b1c57449c795ae) (w 0x2472574c3190f3e 0xfac51d868306da 0x19409980bd01da 0xdb6277841d15ba)) (q (w 0xdb421b871b0f45 0xd0c20e826515d2 0xc6427c88a109de 0x4cc57d87de8e37) (w 0x17c2208271087a 0xc6420e88a10e36 0x250e0ca89428e37 0xfca38dc71b0a25)))) (q (q (q (w 0x1854405862f076e 0x14dc25885250a4e 0xfd41fb8621055e 0x1f7c56f847d023e) (w 0x28ee40187a315ba 0x2b6408086a707d5 0xfac19386d295e7 0xa0a57ec26715ef)) (q (w 0x1b8411686d504a2 0xb3c18e831515fa 0x2f457981950462 0x28ec03284370266) (w 0x13bc27c841d086a 0x2bf619687f09477 0x2bf421b832d06d9 0x1fc251dc4351476))) (q (q (w 0x1c6c51d82770882 0x144c55e8435138e 0x2bec099471b95ae 0x2bbc02f8271087a) (w 0xdb221ec4ef083a 0x95421e8441086e 0x1ecc1a18a930fde 0x10742778adf09f2)) (q (w 0x188408f897886db 0x1ecc4e3c7ef087b 0x13e41b68801065a 0x21644cc436d903e) (w 0xdb251dc47d12f2 0x2af456b85130e36 0x1b7c1f5436d886a 0x8cc2d382830e37))))) (q (q (q (q (w 0x13bc27b863b04aa 0x2af60ba81730c7e 0x2b56119825515a9 0x18ec2d384ef0c7e) (w 0x17fa56bc513083a 0xdbc4764adf8a4e 0xbf431f4aef8b4e 0x2bfe2d3863a95f7)) (q (w 0x1122580c6f70db9 0x2a8c06e46f38de6 0x10d455e8ad69547 0xdc2ac436d86da) (w 0x2b5e129899c957b 0xb3a581c5270a71 0xc643cc4b059262 0x2c2618c88a0960f))) (q (q (w 0x1b6255ec0351579 0xfdc1b946d98cf2 0x2c2e293853686e7 0x2004586c8df0599) (w 0x2c161578b05161f 0x1fbc3ee865d0fd5 0x1b8c26480dc9623 0x2f414186d70d2e)) (q (w 0x684582813304a2 0xaec0ca823103fa 0xff4200853c8d2f 0x1c7c06684d4960b) (w 0x135638486e50cf2 0x95414182230681 0x1b941f586ed0dbe 0x12cc2878697160a)))) (q (q (q (w 0x100c342469789ee 0x6845428033015a 0x2c145794685817a 0x9c409980bd0d0a) (w 0x13e427b869700be 0x1a16287850d0966 0x1a5e21a836d1622 0x1b5c07680e30ced)) (q (w 0x7f40d082830266 0x29dc57546ed8462 0x14e429e85fb0032 0x29de56c8b0515c2) (w 0x24405684030115 0x19dc33986930d1e 0x1bb409980ed01c6 0x29dc11881fd0342))) (q (q (w 0x143425984f909ee 0x1a5c376c2550a1e 0xdb234bc36d086a 0x2b1c1ae4a778a1e) (w 0x1fbc3ee879f0632 0x2b1e27c82650d0a 0xb34542819515b1 0x2f42cc860d15ce)) (q (w 0xc6409986530c9e 0x2b1c3f787dd00be 0x130427c86ed0d0a 0xb34306864e8d0b) (w 0x10d434246ed8632 0x1a1653b869706da 0x894264869b01b9 0x4cc05e83271116)))))) (q (q (q (q (q (w 0x5d415d81fd0342 0x13dc259826f04ce 0x1a5e5828af6844b 0xdb425984f7044a) (w 0x896342826f04ce 0x14da342cb07059d 0xec42af4a778802 0x2b862938abc958f)) (q (w 0x2b2573c47d0931 0x1b6c04582830a1a 0x374019869b0d22 0x143c09980bd1546) (w 0x132c11881fd0342 0x1b8a019c255099a 0x149c0ed86c109ee 0x2f455180190a76))) (q (q (w 0x2b6412a82010266 0x1a462d4853c815b 0x1b6e2d482330c79 0x80409982d70159) (w 0x1b8436a828300be 0xaec019850f09ee 0x95426284cd0996 0x1b8434a40338db6)) (q (w 0x68409980bd01ba 0x5d427b869703fa 0x133426582bb0066 0xce36d8255098a) (w 0x2a8a056c5310bfd 0x11041e941fd817a 0xdb401982248a63 0x252a019c791086a)))) (q (q (q (w 0x5c100422580a6 0x1a5e27b888a86db 0x1660d080590409 0x188440f8a3b1021) (w 0x4cc01a81fc8db7 0x2a4c4b74a3b8406 0x18841714ad98f0a 0x2bce44d878a95d7)) (q (w 0x13dc3844af78982 0x26864d082049623 0x33411286791621 0x13242618ad901a6) (w 0xb9256cc50f15ee 0xcbc3654b11823e 0x2c5627786e29627 0x1c4a58bc1950a79))) (q (q (w 0x17c22480cd0cf2 0xbe431f471380a6 0x23b258dc9a11633 0x268258ec3f707f6) (w 0x2c7406987131562 0x2ac621a8513083a 0x37c58fc3930951 0xda409983cf1643)) (q (w 0x2b640198ab100ca 0x14d431d4ab195e6 0xd45268b23891e 0x1c4c09982050406) (w 0x1a12592c41d01a6 0x2c943898205032a 0x34c2898b1d083a 0x2bcc56c8033086a))))) (q (q (q (q (w 0xd45264ab19562 0x10c40998203091e 0xda406983d3163a 0x2bcc5588b2580ca) (w 0xf4a558cad90066 0x81431d85350a22 0xb9c53c4b2780ca 0x2ca610181c70c7e)) (q (w 0x2afc0e3833514f1 0x2ac457981310406 0xc145894a798066 0xcc3c3834d15f6) (w 0x107457f84490e22 0x17c21a8ad90a26 0x2b640198b1b00ca 0xdcc1fb86f29563))) (q (q (w 0x14f412b8aaa86e7 0xc3a379c2e703fe 0xb9c379819b065e 0xbe44d0805f06e6) (w 0x107402c82bb069a 0x2a7c25446f38a26 0x136c1f988590756 0x200423e84e31343)) (q (w 0x1bcc3f987f10f42 0x29e4019843509f2 0x28ea271cab115b2 0xaec27186f380ca) (w 0x1c42271c03300b2 0x17c53cc449162a 0x2aae2898aff083a 0x2aac51dc2bb1475)))) (q (q (q (w 0x107453c4aab80b2 0x7e409782d894f3 0xfec29b853d0bf6 0x107402f837314f2) (w 0xa6c574437380b2 0xdcc3f787eb0e9a 0x1fba53cc8a100be 0x29e418c86db06e6)) (q (w 0xdcc02c8a3a86e7 0x1bcc2898aab09f2 0x10d415d805909c6 0x139a02ccad90066) (w 0x2aa1b9c497081a 0x66c0e380910116 0x4cc102820301d2 0x1124349868f00be))) (q (q (w 0x33438b86770ce6 0x22e0698a8b044a 0x22c27c8713150d 0x34c2898b1d083a) (w 0x2b640198435164a 0x22e49e805980b2 0x298c23e8a990599 0x1d14540846510b2)) (q (w 0x11f4334877f0f12 0x1d1414d835c8123 0x24631b80910f2a 0x1e543a2829b14dd) (w 0x142c04880ab8f32 0x2460b9816b02ca 0x112617c863f160d 0x2afc3c581311651))))))) (q (q (q (q (q (q (w 0x11240b980910156 0xa6c56887988123 0x1e540b9874502ca 0x22c2248091164e) (w 0xcc21a8ad900b2 0x1c1439b85aa8067 0x1e42045c23b00b3 0x9bc36840338066)) (q (w 0x7a42b0409184ce 0xcc3c640ab8b96 0xacc49a8a068067 0x484256443590b2) (w 0x123a224c6210766 0x73c10044e388e6 0x1a4e31783f28d1f 0x149c07683a50ab1))) (q (q (w 0xcd436846db839e 0x1bfc36d81328de7 0x60c1ae46db8e12 0x11bc247429b8536) (w 0x1c5e23e8af08e27 0x281e05c815b0165 0x28ee227845907e5 0x125424b840d071d)) (q (w 0x139a537c00b14c7 0x18c43264a7987e2 0x2a1e54583ea9503 0xb8a545c4f90f65) (w 0x2aae30c8a99920e 0x2b1406680d30cf1 0x2b161b183ce9563 0x186423e89070955)))) (q (q (q (w 0x1a460cd8690920f 0xcc4888aab0f09 0x125445e84969557 0x13dc2778704917b) (w 0x29ee27b8a7a95a3 0x241c3f94ad994ca 0x2aac4888033065a 0x29f62398a7c95d3)) (q (w 0x2c4e26484370a25 0xf4c2188437150d 0x1e443c4836909de 0x2446555891115d2) (w 0x11a2543c1550265 0x60c4c544698842 0xa54146822c9557 0x2c560e7879295d3))) (q (q (w 0x223258dc4410ea5 0x2c9601989110cc6 0x37c593c3930961 0x2cae1b48a569653) (w 0x245444d84c10c75 0x241a596c6591022 0x245a483cb2d00ca 0x24564018811122a)) (q (w 0x2cac2658a511089 0x294621f8aca922f 0x245448b8839107a 0x2c1c5288794922f) (w 0x241c48a878b122e 0x2c9448880330cb2 0x22a621f88a8920f 0xb22488c88d0065))))) (q (q (q (q (w 0x241c48849158c26 0x244658c8a56920f 0x23b6265859b11d9 0x9401080b90e89) (w 0xb3c1c7846906a2 0x125c44d895f081a 0x11f45378663077a 0x11f45198593094e)) (q (w 0x1e42234c6630c32 0x198c23487951246 0xcc0fa850b127a 0x2234483817302ca) (w 0xcac3c244698066 0x11f442c432b8f0e 0xdf61be83e6920f 0x25e248bc3ab094d))) (q (q (w 0x22940074923822e 0x294623e89071246 0x295e451839107c5 0x248c565c907001d) (w 0x186423e88a50c32 0x157c12f81ee914b 0x2a343ca49238aca 0xf94451846c964b)) (q (w 0xcae195877e88db 0x2cb61f2802107bd 0x3a597c39107bd 0x241c23e8449086a) (w 0x2cce27c879e9663 0x229423481f51662 0xcaa598c4690066 0xcc59882d1114a)))) (q (q (q (w 0xcc43bf432b88d2 0x702598c787114b 0x2a4459841c1926a 0x1faa548c0330c32) (w 0xcac548881b164a 0xcc30c862b0b16 0x105c57a4b2588d2 0x299c40c441787b2)) (q (w 0x2a442bc8785151a 0xcc30c862b0656 0x1f9a195cb2508d2 0xcae548832b065a) (w 0x1fe43ee8a670ff5 0x18ac2bc8a910656 0xcae01984690c32 0xf5e23e83d7092d))) (q (q (w 0x18d2546c47d094e 0x265c00746358972 0x241c23e844907ae 0x26740fb85dc87af) (w 0x294459941f78a72 0x121400743d787ae 0x2a4627c87ac94a3 0x15e416e81c5133a)) (q (w 0x2a4c15786190c56 0x2cc627c87aa964b 0xf5c5398a93164a 0x18ac31486590cc6) (w 0x11a401986190656 0x1864546862a87af 0x1b6c02f8adc94e7 0x144c27784f715fe)))))) (q (q (q (q (q (w 0x206c41f88450996 0x29d440c46db9072 0x12a2546ca671086 0x156c2fd839312e2) (w 0x20dc4b8c1cf0aae 0xf5c53986db151a 0x18ac33186590af2 0xf1430c832b0c52)) (q (w 0x2afa195c03308d2 0x18ac2bc87911542 0xcc30c84690656 0x24c05740338f1a) (w 0xf5e07487a68657 0x174a0fbc52703ed 0x18429844698846 0x15e620f83cc8a63))) (q (q (w 0xe4c25344318862 0x1e9e207838e8db7 0xb62539c0390749 0x19fc5328a8d83aa) (w 0xf32550c6d10d9a 0x77416e4abf8726 0x2c9611c81a495bb 0xfca59ac3030c79)) (q (w 0xfbc2724b3789ae 0x1ccc2d544e589d6 0x1a8c07e44eb8cfa 0x198c3164b39800e) (w 0x740474b3b8b16 0xb6a00ec0b5016e 0x113429040b581be 0x2cfe32b8628967b)))) (q (q (q (w 0x28a25a0c0790281 0x196c3254b438cbe 0x2d1e30d8b3e968b 0x192a5a4c4df0935) (w 0x28641ad4b4b8b62 0xc4c574835e969b 0xda44884b4f86b6 0x279e30f89e69223)) (q (w 0x233a5a8c1130275 0xf44eb4b5385f2 0xb8401e813c93af 0x2d5e2cc853696ab) (w 0x2d3a5acc1130955 0x1cc0a04b4f8cba 0x2d7632c862896b7 0x17825afc6550c51))) (q (q (w 0x16143154b61888a 0x2d96222851296c7 0x18645b3c4850955 0x5f4084813e96d3) (w 0xe5c2aa4b6b80d2 0x2dbe081800e96db 0x2dc609d803b0281 0x9c0a08353059d)) (q (w 0xe045024b738042 0x19cc3788374940b 0x7060e082ca96eb 0x1522149c29306ad) (w 0x15222dac5b50372 0x15fc3134b778a56 0x15b4295854696f3 0x45408d800e96f7))))) (q (q (q (q (w 0x2dfe23e84ac96fb 0x922502ca050935 0x284e157861b1426 0x189a5c0c04703e1) (w 0x22325c1c6170ada 0x3bc3414b858cb2 0x149c55a4b8781ca 0x2e260c18a9a956b)) (q (w 0x27025c5c37f0925 0x28141654b8d80c2 0xb6c12c81f0940b 0x2e4626f8652971f) (w 0x5825c9c4610bed 0x29125cac2db0086 0x237c3264a45831e 0x2e660908b7e972f))) (q (q (w 0x12925cdc4610a41 0x14ac30a4b9d81e2 0x2e8618189b2973f 0xb3c16482b312bd) (w 0x14725d2c4991747 0x9840b04ba78302 0x2ea6230851884c3 0x2eae32d84670a3d)) (q (w 0x146a5d6c1b3059d 0x18745634baf885e 0x2ece0bf814a9763 0x6fa5dac61d0959) (w 0x5fc09d4bb78496 0x2eee040813c9773 0x125a43ac61d10e9 0x2cb45974bbd86fe)))) (q (q (q (w 0x2efe1bf854e965f 0x4ea5e0c4550a41 0x18642554bc3831a 0x5f403e8136978b) (w 0x12542068496978f 0xdce1b984949793 0x17fa5e5c6650c59 0x137424d4bcd8542)) (q (w 0x129c02484aa979f 0x2f4e1dc84a897a3 0x11f45e84bd5823a 0x4742584bd78c32) (w 0x2f6e2d8854897b3 0x2d24302853f0c49 0x1b410e4bdd90aa 0x2f8623e8aae97bf))) (q (q (w 0x193a5f1c3b90961 0x182c5e84be58c16 0x63428e4be78c02 0xb2a5f5c65f17d3) (w 0xdfc24d4bed8366 0xacc24280c897df 0x16c45404bf1820e 0x2f4e0888bd29503)) (q (w 0x2ef239ac0790e69 0x197c44c4bf38902 0x2fde305864a97eb 0x240a5fcc18d0a41) (w 0x9f44f94903860a 0x2ff612685c497f7 0x18aa5ffc48317a1 0x9e42ef4c018af6))))))))) (q (q (q (q (q (q (q (q (w 0x301624288749807 0xf7a603c0810e61 0xeac227858106fe 0x302e2e685f09813) (w 0xfc4606c3c1094d 0x123a607cbc909ce 0xdfc5734c118996 0x305624184aa9827)) (q (w 0x151a60bc60f0a8d 0x2ede307854b176e 0x4fa60cc46107cd 0x30760878c1b80de) (w 0x147a5aac10f16a9 0x196c4444c1f885e 0x308e26f84929843 0x18aa612c1e505c1))) (q (q (w 0x18844bc4c278c36 0x30ae2b9893a9853 0x4fa616c61b16c5 0x59409f4c2f8102) (w 0x301e603813c9863 0x239a619c14305ed 0x1d41f04c358366 0x2cb4207839080eb)) (q (w 0xef45284c3787be 0x30e630e84a90956 0xb1a12dc25b0ba5 0x220261dc1b30562) (w 0x187c16e4881850a 0x30fe23884a4987b 0xf9c213803f0785 0x12cc1f54c4187be)))) (q (q (q (w 0x222a622c4011887 0x1cf2623c3350676 0x5bc3a34c498a56 0x35c3414c4b82ee) (w 0x120c45b4c4d819e 0x115c1f948b789b2 0x1a0c6224c4f889a 0xb0c31f863d002e)) (q (w 0x10408580a098a3 0x18fa020c0a305b6 0x15c462440a1860e 0x21de26e88768147) (w 0x1004056823909d5 0x69a624c63f0c7a 0x19fc35b80fb1572 0x190a629c6d10d9a))) (q (q (w 0x315618382c30472 0x3ec16c80390949 0x31662cc853898af 0xb2a62dc4df1135) (w 0x170c3264c5d8c26 0x5fc1ad4c5f89c2 0x318e23e8bbc98c3 0xf32563c52b158d)) (q (w 0x1b943834c6587fe 0x31a60c6835e98cf 0x10d2635c5ab0c79 0x5fc1ab44358902) (w 0x30ee1888c3a98db 0x1584637c427077d 0x31ce036813698e3 0x31c439e4c75821e))))) (q (q (q (q (w 0x6b60d6821e98e3 0x32263bc4090a8d 0x2f9450b41438286 0xfe42f04be589be) (w 0x1dc0a04c798802 0x22ce17c88b298f7 0x17da602c1071809 0x2f1263ec5b708b6)) (q (w 0x185c5cf4c7f88fa 0x2e663108b98973f 0x2bba427c4db109d 0x197c5224aef899e) (w 0x29e61f68a78948b 0x159a502c9351409 0x29ba2b1c5630c06 0xfe458e45678902))) (q (q (w 0x2bfe1fc8afe94df 0x2c7626184c907d5 0x1db2475c52711d5 0x23e246cc99b11b2) (w 0x22ce39389091166 0xb9c05e8abd121d 0xb640ff82c304aa 0xb0a640c1cf0542)) (q (w 0xa8464081ff0466 0x2b5c0ff4c81839e 0x8040098c809907 0x32060cf8527039e) (w 0x802642c70d0bfd 0x24ea643c1d100a6 0x103c3294c898b1a 0x24ce20689329917)))) (q (q (q (w 0x323623c80e50949 0x150c1c74c8f8736 0x1b40074543804e 0x324e1cd85549923) (w 0x11bc5234c958a4e 0x16e418e8652992f 0x129401a855a9933 0x1c143418719073a)) (q (w 0x326e2fc850107d6 0x2dd41f584c7091d 0xaa416c4c9d8d06 0x24842474c9f81e6) (w 0x1a5406c4ca1899e 0x8c40d44ca38ce6 0x329e083813a994b 0x303a654c18d0281))) (q (q (w 0x27e410a893103c2 0x125409e817f069e 0x181c03b80090282 0x6c41678319055e) (w 0x303e51f861310b2 0x3a655c88106bd 0x77c10a4bdf97be 0x24964928566995b)) (q (w 0x32be5b88863001e 0xbe418c863f1069 0xacc4ac82c90982 0x1ea2658cc0f001a) (w 0x32bc0bf8cb38a0a 0x1b409e81111042 0x32be6078cb1001e 0x5025efcc0f17bd)))))) (q (q (q (q (q (w 0x159a658c34f041e 0x6cc10e8bdf0102 0xf0c2364bdf9962 0x7841b9891307e2) (w 0x12042b3810704be 0x8b21b9c00f045a 0x3c0368881195a 0xb2c18b83110566)) (q (w 0xdca489cc0f059e 0x303c18c831106a6 0x82c10381ab0366 0x4f402381410312) (w 0x28ba103c9130412 0x81c1648ba3130e 0x50409e817f008e 0x2462103c9130412))) (q (q (w 0x258c413420b82fe 0x13d4507863a86e7 0x82c657437386e6 0x1b409e811116e2) (w 0xb24159800f0417 0xdcc4154919981e 0x11143d743739046 0xdcc28984f50e8e)) (q (w 0x13042b381071192 0x5fc1058959001e 0x50409e81650312 0x246418c8bdf0422) (w 0x32bc48981b3040e 0x11044064207981e 0x3ec651420b888a 0x177a108c0f101e6)))) (q (q (q (w 0x8d453f437384a6 0x1c1a464c5db0bbe 0xc1431f4707896e 0x11c02584a89227) (w 0xec01f84a89233 0xffc2cf888a941f 0x26525efc53b0a72 0x1d24cac61d0762)) (q (w 0x1c0c1d340758702 0x14044454c0f8d06 0x11541f94cad89f6 0x16fc325445d88ba) (w 0x183c24c4caf8e82 0x24ee30c893a9963 0x1d6a65ac61916bd 0x76265bc77700fa))) (q (q (w 0x2b1a65cc67f0d8a 0x16446134ac78ade 0x7942b885609977 0x19cc3434cbd8a56) (w 0x69c33f86ba997f 0x1b3436181d69983 0x331621f85de9987 0x331e16c85fb0aad)) (q (w 0x85a206c40d1915 0x192a645c21d003e 0x28543b64cc98c1a 0x59c3bf4a158ef2) (w 0x333606a878a9997 0x1342614c1131851 0x3302667c6e10e3a 0x176a660c2c3002e))))) (q (q (q (q (w 0xb0429e4cd1883a 0x74c2ad4cd386d2 0x1c24626870b073a 0xc7a0e9c88b07d6) (w 0xb0a66ac2270456 0x2f46514cd78346 0x13c4276870899b3 0x3376127808c99b7)) (q (w 0x50266fc36511b5 0x338e1c68ce18042 0x126a612c61f1849 0x184417b4ce58702) (w 0xfc1df4ce78c12 0x33ae0cf820499d3 0xb245d18613092d 0x12c2af4ced96e2))) (q (q (w 0x1bfc1d34cef8ac2 0xef45ec4cf18e12 0x33ce0b9851297b3 0x2d8a67ac1670265) (w 0x11f46064cf78c32 0x156a606c61917ae 0x168c4454cf9963e 0x33f60e7820299f7)) (q (w 0x1b4267fc39310c1 0x2e0416f4d0185fe 0x1e46544b8185ba 0x34160c785229a07) (w 0x2e72683c2f91365 0x1522684c2d90bfa 0x11e42ff491b9236 0x3436089813e9a17)))) (q (q (q (w 0x12aa687c2af0381 0x42c16d4d11916a 0x345615782dc9a27 0x345e11b823b0a71) (w 0x346617d83010da5 0x29ea68dc1cf11e5 0x1a0c3814d1d8cf2 0xbf4182888a9a3f)) (q (w 0x348e1b488ea9a43 0x19a692c19d0409 0x3ec4d24cbf997e 0x1adc36649a58746) (w 0x34a6263863a9a4f 0x812695c607058d 0x8340f84d2d80ca 0x12c1e0420d807a))) (q (q (w 0x34c6160834c9a5f 0x166c699c19f1605 0x34de0ca82049a6b 0x34e62cf859d1115) (w 0x60469dc10d0275 0x34fe02283c09a7b 0x350606880cb1541 0x14da6a1c4cb1221)) (q (w 0x236a6a2c53b164a 0xa8c1614d478196 0x7f600c81fc9a93 0x352e34186f906ed) (w 0x138e1b484c709c5 0x35360cd826f0409 0x155256dcadb0895 0x14ea6a7c5270946))))))) (q (q (q (q (q (q (w 0x28020d0c1a106e2 0xfaa500c1d10746 0xff42894d518a02 0x144a6a9c43707a6) (w 0x355621b836714ee 0xa0402d80550db1 0x1b6620e85de8503 0x80a6abc06507a5)) (q (w 0x73433c4d5984ae 0x19469b4d5b8d9a 0x3576259863a9a6f 0x222c6afc2ff0c79) (w 0x358e1fd85ae9ac3 0x176a6b2c5a3188d 0x134a6b3c5df046a 0x34226b4c6e50e3e))) (q (q (w 0x35ae0788031005e 0x168431d83f90bb5 0x15e620e85789adb 0x1b42434c86903b1) (w 0x32826b7c32f064e 0x65c6b74d7188e2 0x9dc03182051ae7 0x35de30e89789aeb)) (q (w 0xc326bcc1c50ab5 0x19e2186c67d0dce 0x95c2ab46e781f6 0x35f611d85e09af7) (w 0x19e2436c36910d9 0xe41014d7f81ae 0x360e1d380311b03 0x1b426c2c41f0949)))) (q (q (q (w 0x19fc12b82e7046e 0x3bc1a68203040a 0xd326c3c12d025e 0x7fc09881a9046e) (w 0xe8c2524d898406 0x30fa6c5cb870d06 0x7441d18203005a 0x363617586ce987f)) (q (w 0x34c238867f0bfe 0x363e2938c3f019a 0x29de1b78a77091d 0x17fa6c8c4fb07d5) (w 0x11c433f86d105d6 0x15526c9c0cd01a6 0x11c46c583eb0742 0x365e12b81fe9b2b))) (q (q (w 0x364a6ccc41f0dc1 0x28046c7826f04ce 0x36026c7c2bb0a4e 0x2e1c34184a500a6) (w 0x129420f8d829b03 0x36043818d8708e2 0x364e06680d308e2 0x29bc48e83951885)) (q (w 0x364c55b83691212 0x33406984711b02 0x34c33f8d6e9887 0x4ca6c9c26f019a) (w 0x364c07780530692 0x131c31f4c439886 0x29bc25984d49b27 0x11c455b8909073a))))) (q (q (q (q (w 0x310a26ac41f01a6 0x138c1d34c439b1e 0x363e341870307d6 0x1e026cdc5a90c79) (w 0xdbc2474c439886 0x13545378d8e9b3b 0x34c20f8c0f156e 0xcb462144d5819a)) (q (w 0x210c4fa87ee94df 0x81412981da9887 0x294c1674d8f8402 0x33427d8d949b3f) (w 0x11c429381a114ee 0x368601c82009b2b 0x368e0778053094a 0x1294360812f1b1d))) (q (q (w 0x11c46d184d50cee 0x2b226d2c0cd01a6 0x19042ff82e9055a 0x12cc24785350a66) (w 0xb9c056863c855b 0x66c12a86d11b1a 0xfac3828d811593 0x66c1568aef01a6)) (q (w 0x11c415d80cd1b4a 0x6546cf88010a02 0xab66ca8a6f1b4a 0x134a537cb090f09) (w 0x1c146c0871d1592 0x13ec28083eb0dc2 0x369406680d308e2 0x2bbc6d284711646)))) (q (q (q (w 0xaec6d281950d0a 0xab66ca82ad09e6 0x66c12a8a771959 0x368c2fd82a70406) (w 0x13540e68c5700a6 0xab42388b9d14ce 0x197c4e442ad8f02 0x345c6cd44d58632)) (q (w 0x134a342c4fb188e 0x1ccc63549c98e3a 0x76a564c4c70dc2 0x32940d482030442) (w 0x10741f541db9b1e 0x3945c38b7511fe 0x2b244e44b238946 0xc9c04849c98dc2))) (q (q (w 0x19fc3c38d871593 0x31ae07780d3019a 0x3542591c4fb1645 0x2c8c2474d178966) (w 0x2c8e07784711a2e 0x3284537ca6f0f31 0x1a0c6358b2308e2 0x3c406680d3055a)) (q (w 0x32946d14b2381de 0x31ae35e8d810d06 0x17fa68bc1bd001d 0x80c6c0cd8d0aa6) (w 0x107c33f8c0f0692 0xe8c1a48d829b0f 0x129420f81331b0e 0x36226c3cc6b0e06)))))) (q (q (q (q (q (w 0x303c35d8ac91b02 0x36066c380530cfe 0xfac1fc8d570f0e 0xab406980cd18d6) (w 0x2c8c252841f0576 0x297c24684b308e2 0x1b0435d81da9b0f 0x36026c4c6770cfe)) (q (w 0x107c27d83eb06ca 0x34c0668c6b094a 0x2c8c3c3832d08e2 0x361c24782bb055a) (w 0x22843c24d8188e2 0xfac2678a6e9b0f 0x12cc23882bb18d6 0x315c4a18da29b1b))) (q (q (w 0x331e0e78cc69287 0x2c1c4a1c943181e 0x12cc6c683eb099e 0xaec63584a5083e) (w 0xfe41f54d8d88e2 0x12342598d8d1aae 0x33463584a5083e 0x363623882bb01a6)) (q (w 0x18ec583894314dd 0x129420f837507fe 0x123c15d8c6b0df2 0xd946c8494388e2) (w 0x107c6c6848f1286 0x34c0668c6b094a 0x80a4a1c4710576 0x3602537c201194a)))) (q (q (q (w 0x1e041568b231286 0x250e119830c855b 0xfaa591c4fb1aa1 0x31ae27d85011ae2) (w 0x366a156c2ad127d 0x2b7c1d34d51860a 0x15d423083de9b03 0x1acc36381da9b1b)) (q (w 0x27226c8c5290e1a 0x2726263888b05fa 0x36561b5839511b5 0x367e18c865f06c1) (w 0x368e1d081cb1115 0xdb26d2c1ed0ac9 0x5c102436d8026 0x62c3a34da78026))) (q (q (w 0x1b046c74da98302 0x106e20d85da9b57 0x1da43f2818d1685 0x9a43664dad9612) (w 0x36be11a820484d3 0x36226d8c5cb0ad1 0xfca6c4c01906d2 0x20e26d9cb3d09b2)) (q (w 0xe6c6c74db5969e 0xda44594db7878e 0x21360cb884c9167 0x36e6229845b07e5) (w 0xe6c6ddc7050e31 0x9ac3664dbd872a 0x131c3844dbf84e6 0x9c41344dc1899e))))) (q (q (q (q (w 0x94c65f820084d3 0x9c633c86cd04d2 0x362265fc2ff1a91 0x7fa6a4c39b078e) (w 0x1fe2138c89f04e2 0x2c3c3e64d899b6a 0xd941ce8d94961f 0x36d60c0877e9b2b)) (q (w 0x12946d0c0311b41 0x13f41f58c4d01ee 0x80207bc4710a06 0x36842528035005a) (w 0xf446ba844a89fb 0x31343888d9500ae 0xfac38286e311ca 0x1e226bac0cf01ae))) (q (q (w 0x1e3c6da865b1736 0x370e1b28da18ec2 0x1a4c5a54d759aea 0x2eac28f875908a6) (w 0x36826e2c65b1b52 0x13041568dc513c6 0x1d843c78471091e 0x123c6b483f507f2)) (q (w 0x13ec28085051aea 0x1e5423882ad09e6 0x2c146ce4d758f32 0x33c3418da187d6) (w 0x35d40cf84fd01ae 0x35d623884fb0a02 0x371e32d865d0fed 0x1a4a020c04102c1)))) (q (q (q (w 0x2d2c349c45b08a6 0x1d840c08d890a3e 0x1e4a6c4c77f0f1e 0x1534292852b157a) (w 0x313425284fd032a 0x16c41f588e51b2a 0x33c06b84710f22 0x13042478dc306c6)) (q (w 0x1e542388dc71b12 0x141427d85010f32 0x14046d04d8989e6 0x67c27e8c4d09f6) (w 0xab42388d751b12 0x36261ff85e09aeb 0x370e4728da187ee 0x1b642598c791ad1))) (q (q (w 0x29a46c483ea98f3 0x17841ff8a7e9b13 0x65c160834d0a22 0x1b646c48c4d09fa) (w 0x3726276847104f2 0x31341a682c109f9 0x37242478b1d0a1e 0x372623882790db2)) (q (w 0x1c146268d7309f9 0x13ec60183f707d6 0x1b646e48c79091e 0x35ce6ba847104f2) (w 0x313427e82bf0bfd 0x11c44728c9b07d6 0x33c06b850109f6 0x197c51187a89b93)))))))) (q (q (q (q (q (q (q (w 0x9943c2886506be 0xfdc1ff85e11b97 0x372628284f31b92 0x37242478dcb18f1) (w 0xab423887870ec2 0x35d428284f31ae6 0x1cc3af82029b93 0xadc0078137009e)) (q (w 0x9740f8861f05be 0xb6c0b081c50086 0x1fbc4dc89e910ba 0x13cc2828dc90efa) (w 0x175c156849d1ae6 0xa8c138475f9aea 0x2c0c2ff859f04e3 0x129420f8c0f0a4e))) (q (q (w 0xda41b780f71672 0x67c27e80cf01ae 0x336c26949e988e2 0x27a42478b050966) (w 0x33c62686790e46 0x1d7c0cf84fd01ae 0x1d7e15684711aea 0x32124f4c9ab1909)) (q (w 0x27a26b9c2d9039e 0x315c6268d730946 0x27a63af84710542 0x134e58284b309a5) (w 0x134c247836f1645 0x3134391819f08e2 0x336c58e8d9c89a7 0x313433c84d309e2)))) (q (q (q (w 0x35c62b89e9019e 0x134e238875f0542 0x2dd459c8db70949 0x123432083ff01ee) (w 0x13f433b86c1057a 0x33c06b8471057e 0x370459c8d848c83 0x11c427e867901ee)) (q (w 0x1c8e26780cf01ae 0x11c415f8641091e 0x1d7e6268c6a8c83 0x1d7c27e82c10c7d) (w 0x27a62698471091a 0x140c591c0fd0949 0x1c1f586a3083e 0x33c06b8471189a))) (q (q (w 0xe7402b83ce8a07 0x7441d1855a96eb 0x11c46e085ff0e16 0x12cc26785030a02) (w 0xab432089e9091e 0x9c2320c47109a6 0x149c58185ff0b52 0x24241f484a5181e)) (q (w 0x3dc39185031672 0x2bbc27e80d7019e 0xab42388641033e 0x1d7c26940f789a6) (w 0x3dc23882a118ae 0x27541e381da81ef 0x196c3ec41db894a 0x1bdc35d42718fa6))))) (q (q (q (q (w 0xf44537837509a7 0x1074252802d006a 0x1292320c001083e 0xe7402b8a6f006a) (w 0x190438288e50d76 0x1b140ed47238002 0x12920edc0bd0d76 0x642388b391a92)) (q (w 0x1c8c38281db0ebf 0x76e238801906ca 0x2eac21789e30e95 0x76c24784c10a3e) (w 0x1f641388b9b0f9e 0x1e743b3818108e2 0x76c6e142718fa6 0x31e424749e99b4e))) (q (q (w 0x9c44f4c27913d2 0x140427d850508e2 0x640ed88e484e3 0x1e240c08b9a9a93) (w 0x151a6bac77f0f2a 0x2d2c2c08d9d8c12 0x1dd43bc876d0b62 0x35d26dbc3631aea)) (q (w 0x18245cb4dc38a0a 0x11842f785470b9a 0x1db41f985b10b02 0x13646e187750ef2) (w 0xfd40ed83631b6e 0x141427d85011a92 0xb8c3018546972f 0x201c2d8810b0b02)))) (q (q (q (w 0x1dcc41688310f52 0x14140ed8b971b6f 0x2e5e1b1850109f6 0x76c0c08b9b0fbd) (w 0x1da43f287eb0f3e 0x140427d8505172e 0x42c0c0813a972f 0x196c3bc87af1b87)) (q (w 0x36de1b181db1b6e 0x36dc3f2865b0fd5 0x140427d8505172e 0x37144f18d74972f) (w 0x35a43ca83f507f2 0x9dc3a14d758982 0x5940c282f9069a 0x1dd43bc851d1842))) (q (q (w 0x123c2608d750ec6 0x42c4f84d7588e2 0x20b441887a91696 0x123c2608d750ee6) (w 0x1e524f8c78508e2 0x2e5c4f8878f0cb6 0x9c428084fb0a0a 0x13ec282847113d2)) (q (w 0x22ac51142718a02 0x27a63b387cb0f3a 0x1fdc4f8cdc30f41 0x27a46d687dd0ed6) (w 0x1eca138c50504e2 0x1df43f788351b86 0x3dc156850504e2 0x15ac2a3427189e6)))))) (q (q (q (q (q (w 0x35d615485fe972f 0x36de00c8d95181d 0x29ba6e2c01307a5 0x372e0e68dc98062) (w 0x3ec0e68dc90949 0x6fa35ac6b50cee 0xd941d341bf8b7e 0x373619682709b93)) (q (w 0x2b925cbc52b172d 0x1adc12a82690462 0x13f46e58d83054e 0x1bf46db8d9518ae) (w 0x9a600c84710d6a 0x1c643808dc90e09 0x11c413480051aea 0x36fa134c50109f6))) (q (q (w 0x372c6c182a70d6e 0x36dc6ca86fd18ae 0x36de00c84710d6a 0x36fc38285a50bb9) (w 0xcd438c870b0d9a 0x36dc64f8d75038e 0x140427d847104d2 0x16961fc8dc484d3)) (q (w 0x4c00b82d70401 0x9c407b84a50422 0x36de23881f50c6e 0x328a6e2c2a70bfd) (w 0x16965ba8d690b4a 0x1c3c6e4c2d30bfd 0x5c1d382010dfa 0x1b326e7c0010026)))) (q (q (q (w 0xa9c35b82550462 0x315c27e8dcb1b06 0x373c35a8c0f0dfa 0x123c28084fb0b4a) (w 0x18dc1388db708e2 0x16960fa82ad01ee 0xf4c0fd81f90479 0x1b4c380830b074e)) (q (w 0x100c20083f90dd2 0x35cc0e383350e32 0x2fc64f8d751ad2 0x3dc6e685a5000a) (w 0x9c4247850109f6 0x36dc25184710c6e 0x84425241f983ea 0x11c40fc801904d2))) (q (q (w 0x18dc6e680f704e2 0xdb465141f983ea 0x7e40e78c9f134a 0x18dc13882ad01ee) (w 0xdb406c41f983ea 0x13cc0fc423d993e 0x9a611c81a883f3 0x14a42ff82e90d91)) (q (w 0x364c13486b30d72 0x9c41568d491aba 0x190427e80050032 0xba623881f501ee) (w 0x12942ff83c71b21 0x11c43af80bd017e 0x640fa80f7055a 0x1bc429485fe8617))))) (q (q (q (q (w 0xc2c64e8375017e 0x640fa827108e2 0x2f459c430b85d2 0xba41858d8506eb) (w 0x11c40fa82ad0032 0xd40168a6e85d3 0x2484174430b894a 0x141424681f504e2)) (q (w 0x1ae420f830a85d3 0x36434a869b0dc2 0x17fa185c0050002 0x2fc20f8cf11b7a) (w 0x100e1ba8ca3094a 0x1b8c340841f1645 0x5c6c786c10d8a 0xc2c20180030026))) (q (q (w 0x100e08589f48007 0x12cc26785050005 0x11c413882e9091e 0xba60fa82ad01ee) (w 0x35d22d2c68318d5 0xfac38486830e16 0x11c427d85010e46 0x6417481f501ee)) (q (w 0x1a065b7813a8c83 0x1b265a086b596e2 0x26e43be885d1022 0x19041b283ff0c76) (w 0x7e40fa82ad093a 0x1906282848d09e6 0x1a7c11e870b1b91 0x3dc2388c6b1b82)))) (q (q (q (w 0x7e43cc81f5055a 0x11c41748641091e 0x2f406c423d8a02 0xfac472869f13aa) (w 0x1ae465242e98032 0x328c34d84fd187e 0xab407b847101b2 0x61c3b1464183ea)) (q (w 0x1e3a34dc8650ee6 0x199c51346b9831a 0x27f23afc7950e47 0x2284498877f0216) (w 0x1e1c34d87610f0a 0x288e511879c944f 0xab42828a2713d1 0x27a627981f501ee))) (q (q (w 0x327c4d2836d0b49 0x27a611e89e9039e 0x1acc537804f0281 0x327c1b689a50ce6) (w 0x1df4282885d039e 0x8f427989e904e2 0x7e40fa82ad01ee 0x8f608d82da83f3)) (q (w 0x1bec138c1cb1b05 0x129434486870d96 0x7fc102837500ce 0x9c4101468789fa) (w 0x1405e8067094a 0x19f4345869d01b2 0x6a435986bb0df6 0x5dc182834b0d0e))))))) (q (q (q (q (q (q (w 0xfdc1ff85130c86 0x3dc1568d4903b6 0x2bec27684f109ea 0x640fc81f50996) (w 0x190a0d4c4711822 0xf1c182820504d2 0x239444586b70122 0x13b42788cdb0e0a)) (q (w 0xd1c32141db95f6 0x76c1fb83ff0a26 0x6a410884a50652 0x11c42658c110032) (w 0x6a60fc81f501ee 0x7fa0edc2790bc1 0x9dc18289031892 0x19c19783271ade))) (q (q (w 0x27542ff855314de 0x190466c80bf094a 0xc28087050616 0x3dc27d8d710a0a) (w 0x31ac34686bd08e2 0xe0fa81f9055a 0x99c13782791391 0x352424780031b4e)) (q (w 0x6a415680f708e2 0x35c428084fb0a0a 0x7e419681f503f2 0x19e19486d08007) (w 0x7d40fc80031b99 0x80c01684a48007 0x7e66d18c828353 0x13f42ff80bf1945)))) (q (q (q (w 0x99e6ae85350a5e 0x9c606c80bf0bfd 0x31ac31d869f0a5e 0x3dc238848f06e2) (w 0xc2e00181f5055a 0x365a1a3c283152d 0x18c1a3834b84aa 0x26cc2d480ad1b1e)) (q (w 0xb9c18443478c7a 0xd1c31c853d0336 0x12942ff852719e2 0xc2600280bd017e) (w 0x5c0d085271b1d 0x68606c80010026 0x1a7c37486df0612 0x11c42808c6b0d8e))) (q (q (w 0x3dc00184cf0966 0xc2c24681f5055a 0xaac0fc86d08613 0x149c29c85a90bfe) (w 0x107c0e481a883f3 0x1a74370867d0122 0x24606c8ca30d2a 0x24405f8a950c75)) (q (w 0x18fc1b8830504ce 0xab4238848f15f6 0x7d40018aef01ee 0x1a6436181a08123) (w 0x1c140fc8cf08343 0x348431e41a9800a 0x6a425280c1152a 0x66c6b741a98696))))) (q (q (q (q (w 0x11c41b481a903f3 0xc57785010e0a 0x16a46b741a98966 0x12cc28087050a7a) (w 0x140438281a903f2 0x244259800315de 0x140438481a10612 0xab407b80910966)) (q (w 0x7d4184800315de 0x6a627d8cf08123 0x33c41b48691188d 0x327c25281cf083e) (w 0x2bbc238800501e6 0x7e625980030122 0x7e423884fd0b49 0x99e00183710616))) (q (q (w 0xdc418581f90b49 0x107c34242ab8006 0x14cc15580fb094a 0x244577847104ce) (w 0x2bbc62342678006 0x1292155c0030122 0xdb4155841f05ae 0x14f427e85a91946)) (q (w 0x7d425982ad01ee 0x11c4133830b03f2 0x1a52133c0030122 0x84406c84a51b32) (w 0x12cc0fc8267002e 0xab407b84710616 0xc0488aef03ea 0x13ec56f8cf08123)))) (q (q (q (w 0x2fc05e84a5083e 0xdbc1b48471000a 0x42c62141f98006 0x36b43be87ef1372) (w 0x1d9c51187ca8423 0x1fea108c69b0422 0x1dac3ee87a10806 0x19e450082110f9a)) (q (w 0x141427d85010e12 0xdc41b781f909e6 0x7d415680f7093a 0x11c424780910006) (w 0x73c20f81a883f3 0x140798c9f094a 0xcec65641a988e2 0x315c27e82a70336))) (q (q (w 0x13ec28087090cf2 0x123c1b8836f0352 0xc23881f91212 0x1d9c5f587da8353) (w 0x2443cc41f98fa6 0x99e279878e8423 0x6a4260821109aa 0x24415680f703f2)) (q (w 0x7d427981a90982 0x42c60341a98f0e 0x7d4156876083f3 0x1dfc0fc87888423) (w 0x14142968785055e 0x84400184711212 0x3c05d81a083f3 0x60409c806f00f2)))))) (q (q (q (q (q (w 0x1f2c3ce87cf0216 0x1c2410881f90fa6 0xdbc28284fb0a02 0x3dc2388909091e) (w 0x13cc0fa8003055a 0x654473878480df 0x2440018d69160a 0x140403784b309e6)) (q (w 0xcb40fa80f70f06 0x60c3a240038352 0xa8462b406f8f0e 0x199c14c8a108123) (w 0x1e3c0c3877e8177 0x6860bf877e81ef 0x91461d863118bd 0x2214142823f1102))) (q (q (w 0x32aa0d4c3191b3e 0x5820fcc35b0626 0x1da204fc109013e 0x8463e5810981aa) (w 0x76211fc6d30e19 0xc0436842458aa6 0x45400742a785f6 0x1dcc06a87d28557)) (q (w 0xc260b88744855b 0xc2e2c185b10a9d 0x218a1a3c39d0949 0xd2e3bf87890302) (w 0xdbe3bc80d50fb1 0xd1a1b8c93f0ec1 0x36d43c7434781f6 0x1dfc0be8744878f)))) (q (q (q (w 0x13f62c78b928807 0x1e3a2d2c4711739 0x25c05746418696 0xa24148822c815f) (w 0x1a1e0c3879e8c87 0x17fa344c18d0f0d 0x35c1ba4245848a 0x77c04e804c86eb)) (q (w 0x1a2e1238652813b 0x1a36230858f0be9 0x3092348c30119ad 0xc3c0469d855e) (w 0x76612b81d88dbf 0x258c17c848d13b1 0x1dd43bc859b1366 0x1da43b18c350176))) (q (q (w 0x15f439e46e98ee6 0x1e760f28c3c8df7 0x1f663c282af0f26 0x3342388c6b1b16) (w 0x13cc36f86e901a6 0x26d2374c7870a0a 0x2fb43c847db891a 0x315c14f85fb0d0a)) (q (w 0x1d8406680d30d06 0x1ba463586df08e2 0x1a163c18d710a02 0x3dc3c78b430f31) (w 0x1a1c3f246e98f0e 0x6a632f81a88d0f 0x13cc28286850dd1 0x7745be82da8d0b))))) (q (q (q (q (w 0x290445088df0dd3 0x8f60f1823c90bb 0x912342c68506e1 0x7e2122c2d90676) (w 0xb7a442c65f030e 0xb3c43f81b1118a 0x166c3af48c5855e 0xbe431e878f0f22)) (q (w 0x219463a8c35118a 0x219a3afc4f30a0a 0x6c4636820f10ae 0x1e52107c77f059e) (w 0x1dfc3c780bb1aca 0x35c410782f90c7a 0x1d7c3c2850109f6 0x1e62107c4f30a0a))) (q (q (w 0x220410f475f8352 0x219e0d98c3b0b12 0x13cc28288650ebd 0x1a1436f8267041e) (w 0x794106420f8f0e 0x344c1ab813703ba 0x83c3c1420d8216 0xc4c4408a10841f)) (q (w 0x1a0a342c65f18c2 0x237c49340118022 0xdac00983ce8ebf 0x24261b58cde918b) (w 0x269606680d30d05 0x14bc2ff80bf0d9d 0x12344728afb0c76 0x1e4a367c7050032)))) (q (q (q (w 0x277437dc7890df6 0x34c6c5800f0362 0xe4c2388761019a 0x11c42528c6b0dbe) (w 0x23963c2811b022a 0x23941ce89a50ec1 0x239623884a518d6 0x14ec29b80171649)) (q (w 0x14ee3ba87770a4e 0x14ec4d283a30f25 0x13ec00184710d9e 0x31ac35e8d710a02) (w 0x1b7c34e8c35041e 0x1e144728471094a 0xe744d287768a77 0x1e1434e853b13aa))) (q (q (w 0x129463586df11ca 0x1e743d6453b88e2 0x129463589a50746 0xabc282879f08e2) (w 0x1b7c29d87630f3e 0x21743be453b8a0a 0x45434e87928d7b 0x26946c5802b001e)) (q (w 0x1b3e52080cd08e2 0x29dc29285270df5 0x1e4406986cf07d6 0x140427d84710d7a) (w 0x14143bf8c350726 0x1af635e87628d9f 0x4c411b82310699 0xfe458283d3034a)))))))))) (q (q (w 0x19cc24783eb0d66 0xe746ca8791134a 0x11c436780cd01a6 0x30d428084fb0006) (w 0x83c36f85050d7a 0x11c4252853b0f0a 0x1e446a78792834b 0x37c3c28c350d3a)) (q (w 0x83c19686df034a 0x12344898d6e834b 0x1f7a29dcd710e0a 0x218c404469d90c6) (w 0x1405f8d808d7b 0x5c45883a6800b 0x1af400280d90002 0x16095869d186a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,5839167529),(2,29781173609847061022128385313160113373412564844596),(3,220453289377796),(8,224859053506566),(14,62871669684270893737582734),(17,125355601207437),(25,8412530502476195242009),(32,62266431939147742015832208),(44,33853944789827131569438764),(51,1819489987478347820),(55,88521356869648),(58,7859249834636969386117),(63,905310946544763025),(69,33853944789827131569438781),(72,391858251249393671),(74,539804728798110070748749037703),(78,59848285192545700758487175),(79,932333094467477639),(80,68725651185709),(81,1040457421293019305),(85,74357830281905344559374511),(86,490947890223923237),(87,53199193144132843315757192),(90,12282282007),(93,1085491218207809695),(123,106113677393950),(132,819738700769837109),(146,963857191877664901),(161,7748474781955536371859),(208,106113677860894),(210,815235101276938292),(212,9335065917328211648672),(214,8560081978854747472005),(223,76473302878739515617616004),(224,1026920232789540996),(233,136129397790455515307314723108239717081132),(236,1324114368224616454),(237,508966136890007593),(251,508966138433806377),(252,1153060605781156000),(254,378340305340129286),(259,8265100717857529208985),(261,1080973868241920017),(262,58337607596429223751049369),(263,47834460586036),(264,819754098429173814),(274,247720521641435143),(286,100616656642183),(287,3763586205429203845164),(290,727933528698791085475503456262),(292,136901480063126),(301,131957436039345),(304,1076456528947699862),(307,1835095),(308,10773389486384832880644),(312,10183044126534621396996),(320,18610672678221916912980718385530798089),(325,106115355779217),(329,869298093786661009),(333,9445818439364976566417),(339,1819489987679658030),(341,824246153117745284),(342,1008905282778824789),(365,12282282134),(369,135252212621462),(372,17115838909546661264241328938004414488),(377,1108009767241474203),(378,68727060471853),(388,79169199546393),(389,9335137994714465509540),(390,4575080794195117850668),(391,4575067281746565644332),(405,53198639737299335484866695),(419,391858252457369607),(421,1013402835159154718),(438,2751774725),(439,1080962876816883797),(440,12080840789),(441,62127776063527),(442,25691666153878105129934854),(446,8560226111637156855941),(483,88520954478622),(491,7895918079571503816727),(501,224306412503116),(513,88520953937936),(517,4868332964281059952614886513688712),(518,1153060606586691772),(523,4787225613019065034864830428250252),(525,62129655373895),(536,53331616145476),(538,959377233696587923),(542,118211795673247),(548,968389382095954055),(558,123709689569425),(564,131957436063918),(566,594281344819589377503037358216),(573,14351972260597132320786),(596,14430027926),(599,118211393167510),(606,76171403451734880096239771),(617,2662693),(618,1139534415548391605),(625,563005484866117705),(626,138553499295956),(629,33853944789819433645621292),(638,77380144848953015792959657),(641,222855504344233863459067068422),(660,213861857525859),(664,436889300592959505),(669,37782252668750331489329217),(672,9445872513349582291125),(673,1049450876786745509),(689,1071984270166769830),(691,125358621393043),(700,5302198340),(722,391859901523484697),(726,37480832969667857997201452),(730,8892375604550803300525),(793,9076816018191838306482),(794,138555311235258),(800,761192456108179486),(801,132503634845865),(825,213856219611140),(826,14351814601070975533060),(827,216055242866692),(828,218254266122244),(829,1153027620096827559),(830,213858904293420),(831,222652312633348),(832,720663361822441604),(833,224851335888900),(834,9335065917327406260377),(835,7121262956101197283358),(836,123705863905344),(837,9445872506202152607909),(838,77380144857960215047700649),(839,463901000940683272),(840,454899300049502253),(841,1139548710609101009),(843,3579073716051450904620),(844,3252501),(845,869283245211238424),(846,6715376039138500870198),(847,3350805),(848,3252503),(850,1153060608666992819),(851,3350807),(855,3318049),(856,3350817),(858,87971601784964),(859,3252517),(860,106113677860960),(863,3186983),(865,3252519),(867,3350823),(868,110511657312409),(869,216057927548972),(870,217707194990636),(872,222105241501740),(873,224854020571180),(876,7583948848),(877,135254360342599),(879,11275001941),(880,213861052039244),(881,216060075294796),(882,220458121805900),(883,14647106637931078631428),(884,824254950418931844),(886,9445872497404247711908),(887,127005875339414),(889,222105040175148),(890,3252549),(891,3318085),(895,3252551),(896,3318087),(898,222657145061452),(899,1801487135586017298),(900,217709342736460),(901,218259904036963),(902,224307217989731),(903,216060880781411),(905,116004651442244),(906,3318097),(907,127008023158985),(908,222108194734179),(909,167681563672652),(912,3318109),(913,1085491218207908000),(914,192970331111500),(915,454900949786730537),(916,959377234770149510),(917,1139534415078695046),(918,138542827675701),(919,8892362091552025682056),(920,1026920232789541001),(922,8892362091551219982469),(925,8560329705973257527462),(926,8560329705973257527465),(927,5192923329040936262423042153939113),(928,77380587633869427754893516),(943,1139511323186806948),(979,1067478469435760772),(984,136350046027863),(1004,99517144547382),(1005,4612194980716859793444),(1059,905307647540011142),(1060,110511187443849),(1061,463909248217432086),(1062,143617669242663352779558404100),(1063,16980336853),(1064,328780366661992465),(1065,16846127317),(1066,1153060608667254997),(1067,87421443301508),(1068,117112082866309),(1069,1157562001754161216),(1071,869282149525799048),(1072,6913040454),(1073,110512261300377),(1074,869283249036984350),(1075,8449514115399096279176),(1076,30829748429675369062522886),(1077,140754200109225),(1078,454910297179234340),(1079,8596867351469420511256),(1080,8707894651363880632489),(1081,74357498236005668642955430),(1082,1040449725517078678),(1083,1013427028241260745),(1084,118210990170247),(1085,136905372737737),(1086,837769048171552933),(1087,16577429685),(1088,106115355779241),(1089,120960574922953),(1090,1139534413736255647),(1091,9445818456959310438560),(1092,9445872508951536042172),(1093,3320765255823988736044),(1094,17181909207),(1095,17181909175),(1096,12617949331),(1097,136905708085417),(1098,1153054008711545001),(1099,968384434159108228),(1100,9445872513898734166197),(1101,14765711573),(1102,9445872508401713160405),(1103,31131979875570177766735876),(1104,12617965749),(1105,1044947826982305928),(1106,1294401),(1107,100617059377302),(1108,563012082607071305),(1109,6641553030194527731764),(1110,7895931627206777421888),(1111,8892375584755768656008),(1112,56631627382820),(1113,633901768398830479986183807017),(1114,116010759012502),(1115,1139534415481462938),(1116,1153060607928959181),(1117,131407076188334),(1118,119861063336142),(1119,968358042658717828),(1120,118207768879236),(1121,968374537145335958),(1122,46734143700997),(1123,100615582834820),(1124,37480869822623608904204364),(1125,905311496300576913),(1126,97317584117820),(1127,14832083004),(1128,68725651284021),(1129,8560320698775009566884),(1130,117112150016204),(1131,108307264643142),(1132,900803498021822473),(1133,3320765255821304053764),(1134,76171182117838041390874820),(1135,139100905971886),(1136,623994323909329235074650570885),(1137,32989040255012),(1139,12282405028),(1140,9335097462319832735940),(1141,463926291520200745),(1142,4612194980717128228932),(1143,1243022086067339271),(1144,8560226109437798129797),(1145,454892702644117542),(1146,1107986125325435030),(1147,9335160511064878760114),(1148,486444289657053225),(1149,8855464076159572877366),(1150,508960090381426720),(1151,360328107062009881),(1152,4169401049959085973529),(1153,68727060570157),(1154,633898146676441610708996030496),(1155,118211795820677),(1156,27203967239142594794635270),(1157,15905824860),(1158,563003285440045109),(1159,2140029502323630850052),(1160,6678284360167790911561),(1162,14161510581),(1163,1108003719927685321),(1164,14429773959),(1165,71335183677961894102401192),(1166,328801260268757017),(1167,8412616117598292582454),(1168,68725651382341),(1169,609136625549358428175966994566),(1170,959376683940782227),(1171,103366375415972),(1172,328789163828887577),(1173,1040433780048076967),(1174,508960089106333704),(1175,8523296573793340145704),(1176,106115557138606),(1177,995412079304810661),(1178,12148162733),(1179,16712007911),(1180,136904701436071),(1181,1139547611097530583),(1182,105559626096665),(1183,12080291865),(1184,900799097895395409),(1185,4575080794195117875246),(1186,9335097462319832473764),(1187,436895898602676292),(1188,1753185),(1189,247715573369208839),(1190,869298093987979409),(1191,30240126844950),(1192,116558836539476),(1193,14295908445),(1194,139103053717710),(1195,139102516822222),(1196,120960574341252),(1197,391851654179504150),(1198,8560320698775009263749),(1199,108312969494662),(1200,328785314934104086),(1201,68727060865116),(1202,454892702174330888),(1203,125908847075461),(1204,3726571094801937383449),(1205,9224480046622218576019),(1206,131945757810729),(1207,1294433),(1208,118204412649513),(1209,1108003719927292057),(1210,68725986992188),(1211,116556621946973),(1212,135254360367254),(1213,83018967040070),(1214,292766963879641105),(1215,138551351550127),(1216,14765695045),(1217,15905726512),(1218,1044961022799282285),(1219,14430150852),(1220,56630687875094),(1221,1153027619626942609),(1222,30829748465705265861550086),(1223,136905372786913),(1224,1121523316177813670),(1225,136904298913985),(1226,127008291610825),(1227,118210789040275),(1228,118209782145156),(1229,900799093062967305),(1230,6913040422),(1231,1107994922022486151),(1232,626464460962995461239009255583),(1233,131957435981998),(1234,224855832338438),(1235,16711999689),(1236,135254091686038),(1237,56629546901545),(1238,815249399827603589),(1239,9445872500153832251552),(1240,1153054010859184288),(1241,68727060865084),(1242,563012082606833700),(1243,138549069316183),(1245,14295793757),(1246,16711999717),(1247,140754200436967),(1248,508946894630821896),(1249,508946894631018513),(1250,1153027619224346784),(1251,9298127404178158354486),(1253,127005875388591),(1254,109408319979558),(1255,103366240837765),(1256,819750800968704151),(1257,9445872513900143747260),(1258,463918595878494230),(1259,9076843046387410083975),(1261,124807187701924),(1262,15235195044),(1263,77380144857962415681773744),(1264,8892371100950437871782),(1265,360328106927792145),(1266,1085473625753428145),(1267,1040432131183132807),(1269,56630687899686),(1270,125906229543045),(1271,1108016912255041711),(1272,8301899624913335484446),(1273,62127306309649),(1274,127005875413142),(1275,8560329696077853819015),(1276,963870386419851397),(1277,1080943079768596521),(1278,824254949814952086),(1279,508966136420106257),(1281,463926292795432998),(1282,8117526769665899380904),(1283,62870636590030026458628232),(1284,136904298733751),(1285,8855391997672062066729),(1286,8892371098750474584199),(1287,14429528199),(1288,1153045212618424479),(1289,136901480063111),(1290,8855337958878606925848),(1291,139103322153170),(1292,139101174472878),(1293,138551150149807),(1294,9076870068535266418886),(1295,117112082342021),(1296,8855301925678172479529),(1298,936859236566106183),(1300,1153060605781254304),(1301,9445872497403912110252),(1302,9298185943824139460677),(1303,7896021713497137275014),(1304,140754200363223),(1305,16712007895),(1306,1153027620096696465),(1307,14161469590),(1308,8892344063958369771656),(1309,132505782591689),(1310,14647106647829904506884),(1311,99517749076101),(1312,100617462030469),(1313,454896551270432809),(1314,139103321989265),(1315,120960574963781),(1316,4169401060404647960601),(1317,508942496047636512),(1318,3136320334185749331972),(1319,508960089106317320),(1320,118211661054084),(1321,139100905971776),(1322,508960090381459488),(1323,70126110207819738898301060),(1324,1080994217999302821),(1325,77380587620358628872519861),(1326,9076622340864516423721),(1327,1572919),(1328,12617998517),(1329,1026937827123331204),(1330,1787959290313760772),(1331,56631627276329),(1332,1837530776884428881),(1333,1026932878649893029),(1334,62129185620045),(1335,88255274414892394825711620),(1336,1130538760830238870),(1337,12027664488512367419431),(1338,563012082607071317),(1340,138553499295951),(1341,26575904844),(1342,53332421550148),(1343,37480722248671019093557292),(1344,9445872508951535780027),(1345,8412584580857035210768),(1346,25993897505195122300600324),(1347,17594266624008),(1348,15089819488501457166344),(1349,138549069316193),(1350,463901001544548359),(1351,1108003718115508383),(1352,126454441230433),(1353,118209782390943),(1356,9076622342504858198024),(1357,869298094659076241),(1358,968361341193601156),(1359,118208171532420),(1360,2089231806845254059076751080964100),(1361,378330957209452548),(1362,108313439215748),(1363,4575211414528975290444),(1364,558497486722416716),(1365,1153027619626934417),(1366,463924642386993193),(1367,1139527817807634633),(1368,14647097623035846582297),(1369,118210855485512),(1370,563012082741321796),(1371,3726625152843020312601),(1372,247725470047715335),(1373,15905726544),(1374,56631425687559),(1375,109406776270916),(1376,1153027620096835617),(1377,14646962519995230396420),(1378,108306794856456),(1379,9076870067985376272585),(1380,222105711288361),(1381,968391031363092614),(1382,2361457992901419450412),(1383,14430150749),(1384,27179884620),(1385,68727060865072),(1386,405366852517601329),(1387,56631627227183),(1388,3579010654109580845060),(1389,33853465129440271045066768),(1390,1107986125593895081),(1392,56631627014151),(1393,167679415926828),(1394,33852284393686771224117264),(1395,120960709206212),(1396,132504104681649),(1397,118209782390934),(1398,33852284380175972341948432),(1399,68726255427661),(1400,127008023134409),(1401,14765711444),(1402,981902929958609095),(1403,14429167700),(1404,3099395317541934088198),(1406,109964048269367),(1407,68726255394893),(1408,2662705),(1409,59380540940324),(1410,55531578957860),(1411,106115557138556),(1412,139101174423733),(1413,59380540940356),(1414,1139510223473852580),(1415,58035007166108944424239156),(1416,9076766458802244731039),(1417,436895898267099168),(1418,126447528517671),(1419,90716957876292),(1420,12684599388),(1421,7822068058931142991945),(1422,1837521980522930254),(1423,14429634631),(1424,14428987415),(1427,1108003719927218247),(1428,1108003719926571031),(1429,6936790978778857381961),(1430,1044949476249747589),(1431,70126110207823587592184006),(1432,125354929586273),(1433,100066162122806),(1434,68726725025845),(1435,1013431426489106636),(1437,136905372541121),(1438,1153045213558153376),(1439,139104933036257),(1440,110511657263237),(1442,9335178533710866424028),(1443,139104932864183),(1444,139103322153156),(1445,9445872513900143747292),(1446,1153060605781196960),(1447,139104395731104),(1448,118209782218905),(1449,14832607357),(1450,1107986125593714823),(1451,130298906689604),(1452,1108003719927488665),(1453,87971199066245),(1454,139104933036225),(1455,139104933036273),(1456,508966138030718993),(1457,136905708314825),(1458,508960090381090833),(1459,135254359851155),(1460,136903627292819),(1461,87421443252359),(1462,56631426146377),(1464,10738671751),(1465,9482513769128321556613),(1466,391853304319385607),(1467,1062977070912282788),(1468,1153058410315260133),(1469,1121526065091354820),(1470,100615985488004),(1471,1108003720128938134),(1472,9076834012796655354024),(1473,140754200355045),(1474,139104932782273),(1475,1842020078028251140),(1476,869298094659068049),(1477,1031445275242807497),(1478,508946894630887441),(1479,8486326529956257120390),(1480,9445872506202488479932),(1481,77380144848956865694474416),(1482,824246703410561159),(1483,1085497268072390852),(1484,968391031162069127),(1485,1153054010859135136),(1486,391858252256043033),(1487,9224493560170953719986),(1488,563012082606809141),(1489,108314513285254),(1490,8117526774614171492486),(1491,1153045214430224537),(1492,1153054010859290825),(1493,9335137992517052792977),(1494,125906699329705),(1495,123709823385681),(1496,8781695141208057897161),(1497,8043649699386536173714),(1498,1040449725517054102),(1499,70126147096801536703266948),(1500,106113543643286),(1501,110512261243030),(1502,125908377288905),(1503,8707908163812835532964),(1504,1153045213557817489),(1505,123708011389078),(1506,136903627784342),(1507,761195758468907153),(1508,14295908557),(1509,136904768757953),(1510,53881573138485),(1511,123709353992388),(1512,135254360342663),(1513,118211392774279),(1514,118211392823431),(1515,136903627808903),(1516,9076838533990616129671),(1517,9335137996365948010660),(1518,633901773859715322775500136659),(1519,279804977871408416812245041188),(1520,1139528917520589001),(1521,9076766473647597731975),(1522,1153060607929000124),(1523,16846086279),(1524,1153045214430503065),(1525,1139534415548391577),(1527,125908847075529),(1528,968373436022988947),(1529,125908377215123),(1530,9335178524913699397813),(1531,1153060608667254995),(1532,1153045213625196697),(1533,62127306448913),(1534,1135039063399170237),(1535,135254628819079),(1536,136905708331177),(1537,62127776210985),(1538,1040449724912705683),(1540,8892362086054467592393),(1541,77380144848956864486310063),(1542,9187514494833447780552),(1543,30830486416546749686530052),(1545,1031445275377049801),(1546,135254628819094),(1547,1062977070777917636),(1548,8892375602350102446216),(1549,905311496300576903),(1550,905324141154082951),(1551,1153045214430232657),(1552,9335137994716412084412),(1553,1139534415078768836),(1555,16712007863),(1556,118211795673241),(1557,1139547611433148647),(1558,136904567234743),(1559,905316444572688534),(1560,84122706968609),(1561,9224218816401005338771),(1562,125906363785385),(1563,71637415128354257066598598),(1564,127008022642820),(1566,127005875388582),(1568,72241878047169870420320452),(1570,224307687694414),(1571,405366852517552172),(1573,711647912471830561),(1574,224855832567814),(1575,123709689569481),(1576,37781809825277778455576582),(1577,16617114660564635238629881849370001412),(1578,563000534513369133),(1580,130298906689572),(1581,139103322169557),(1582,14161453220),(1584,1153027620096696473),(1585,125908511531209),(1586,490936345016475718),(1587,27204004159657838140555282),(1588,1153045212618424473),(1589,224308761387093),(1590,869298093987979417),(1591,1076477972109123718),(1592,40878466961410820634091620507504132230),(1593,761196308224721031),(1595,8560320698774741164228),(1596,558508482644123696),(1597,92919471218821),(1598,77380587593332632860598448),(1599,136903627808918),(1600,463926290647785513),(1602,1837524729771737138),(1603,463893304023654407),(1604,1139547611433148585),(1605,1044931881915957381),(1606,47833453633555),(1607,463918595274121235),(1608,761192459464155268),(1609,56631426211913),(1610,56631627538505),(1611,120960573923397),(1612,9445872508950931742893),(1613,247617932091917305273540296708),(1616,68725181661261),(1617,234200375970807812),(1619,118208238657683),(1620,123708011389064),(1622,391854952915779628),(1623,77380587633869427217891501),(1624,124809335447748),(1625,123155906297943),(1626,139104932995287),(1627,8486263457566811160592),(1628,30829305680793252013326340),(1629,136902688039081),(1630,9076870067985376010409),(1631,68723436593188),(1632,247606143699950350403966746630),(1633,17531416839961858464342022),(1634,62128917127216),(1635,56628540153878),(1636,1153060608667254963),(1637,86863633391633),(1638,14227513369),(1639,3542193746401240399948),(1640,7584186447),(1641,3984951630217771196469),(1642,105565801316527),(1643,454896551270432813),(1646,130305819279501),(1648,108312634007685),(1649,7822338331541218001049),(1650,120960574890117),(1651,124807187751066),(1652,963883583378350217),(1653,454892702644117512),(1654,959370086870941849),(1655,9076870068535266394247),(1657,436899746758729745),(1658,139625333820366856),(1659,136904567349449),(1660,118207567159334),(1661,309519165997544756920166334510),(1662,463901001410486280),(1663,13355507813),(1664,14905532195049400811564),(1665,1013420430030217349),(1666,9445746396615688069265),(1667,103912238358629),(1668,3210048751038498021398),(1669,53881908641811),(1670,968374535937269896),(1671,1026921332502495364),(1672,1108003718115410070),(1673,100616455315609),(1674,135252212621478),(1675,1031423831544316038),(1676,1842007985816510510),(1677,3800484172986658979881),(1678,436890946504802308),(1679,179771359150084),(1681,3800484189480675614761),(1682,238717171281231877),(1683,161082346160172),(1684,68726725238869),(1685,135802303979684),(1686,328789163828871193),(1687,1035941177416278183),(1688,292763116058746912),(1689,486445391383273513),(1690,4612194981816908029993),(1691,743134073912107033),(1692,34156176249234388490338350),(1693,118208238706841),(1694,123709487833241),(1695,1035941177416278159),(1696,255033179546553315131432206361),(1697,6678284360168126455881),(1698,88255311515560969450618884),(1699,27203708975707365537005572),(1701,30226244885681618611650564),(1702,454899299512557576),(1704,68726255263789),(1705,436891499951816712),(1706,3726683708984293662752),(1707,360328106927792153),(1708,26391433519112),(1709,143617668984422448746939432964),(1710,8389492827),(1711,68726724976693),(1712,309517654139239919536151314476),(1713,13429788191944442781740),(1715,7583957037),(1716,4575224926977527496780),(1717,391843405828792327),(1718,8389533773),(1719,27112513580),(1720,68725315903565),(1723,127008023158934),(1724,11208024134),(1725,6913015855),(1726,508950742452011053),(1727,1787975784867184646),(1730,47834259382294),(1731,12617949238),(1732,123314603001751481291939888),(1733,123616465476733266517180420),(1734,8892371098750475092164),(1735,88859811120683203371794438),(1738,27204041057644087159070738),(1739,26391433519140),(1741,68726255222829),(1742,1130533264413204676),(1744,62127574917168),(1745,2089311044680134223620899460161575),(1746,74357498236005667501957255),(1747,3221561349),(1748,1013398437112299536),(1749,118478493701241618152095750),(1751,490917101146767368),(1752,74357830277398994273820838),(1753,77380587521268990099398816),(1756,132506252427473),(1757,3763586205431351590988),(1759,1783487578738401321),(1760,1783494178157273166),(1761,123707340349593),(1762,53881573171255),(1763,1157564208629153856),(1764,53881573138471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695858,get4 s2695858 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695858 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129400289d50fb1 0x13ec28086e30dfa 0x162798505078e 0x1405e88ef01f9) (w 0x141436f84710a76 0x1a7c6b8850109f6 0x6940958c6b0d4e 0x42c3bf4005841e)) (q (w 0x13c09b8785017f 0x35a41fc864107a6 0xb41e740d9878e 0x36207ec39d094a) (w 0x13ec28284f3091a 0x140d286df0a02 0x1c6434a8270800b 0xda438286e105d2))) (q (q (w 0x4ac28084fb06ca 0x142478019034a 0x2fc09d400588e2 0x13cc1e380050d3a) (w 0x1636f81a50a0a 0x2fe1e38c2f0f11 0x16107832d0009 0x1e0a06cc3f907a5)) (q (w 0x268c65e4005800a 0x1eba0d2c61f0146 0x8542bb826518f2 0x1eac58281950436) (w 0x42c3d681e50146 0xf4c1c9804f026e 0x31ac1fc84a513aa 0x31342818375078e)))) (q (q (q (w 0x13cc002847101fa 0x3f609584fb0a0a 0x14107c2bb06e1 0xba62f1856284e3) (w 0x123c13880fd0f09 0x14141a540fd88e2 0xf1c09b437581fa 0x1ea4040810b0a07)) (q (w 0x14142798375100e 0x8e4161437581fa 0x190617a8d6e8a77 0x1a721bac37504e1) (w 0x1e7c10887e50302 0x1415d80fd06ea 0x147a07ec50509e6 0x1e02108c65b08a6))) (q (q (w 0x200207ec00301fa 0x3f21bac6670cb6 0x14143bf469d891a 0x1fc429781d28d3f) (w 0x17fc6b8820d0c76 0xaf4181830705fe 0x14238863f05f2 0xc2c1048d1283a7)) (q (w 0xd8c3cc87910f2a 0x1d640d28cb68413 0x175c64d8443157a 0x13c25283d10412) (w 0x140c6268bc71b2a 0x4ac0028471019e 0xdac0c0810b13fa 0xd941f5836906ca))))) (q (q (q (q (w 0x30bc0e9850509e6 0x3f434e81810216 0x14141a584fb0a02 0x13cc3c785050efe) (w 0x3f6002820f0f0a 0x1cf42b082611345 0xc07e878083a7 0x160c2d88d9c81fb)) (q (w 0x19741ac42099696 0x75c3618708841b 0x1c346698cd684c3 0xcd43658c450bfe) (w 0xb6436086c704ae 0x11c4251839b048a 0xf3215ec5010542 0x24241f5830b87f2))) (q (q (w 0x129446280f30d06 0x11c40488003057a 0x140427d800501fa 0x17fc2a983a6857b) (w 0x91416c86c50e02 0x2fa122c5010946 0x91425280df0a16 0x2441508003057a)) (q (w 0x3f4002833d08e2 0x20428140bf84e2 0x1694252877301be 0x13cc15e8807048a) (w 0x11c404882a10006 0x2fc07e8005067a 0x9c61e3813a817f 0x91425280df06e2)))) (q (q (q (w 0x13cc27d85011212 0xcf415082bb0006 0x2fc0678091091e 0x1b7c00280fd08e2) (w 0x164d185608007 0x300205fc23b1599 0x6bc4a240fd8c36 0xaf62e58560848b)) (q (w 0x2d2a0aec14502b9 0x1984316434b8cb6 0x20b2238c58d07f3 0x102428c450389e6) (w 0x169659f878e8a5f 0x300234ec2550bb9 0x181c16546a78c2e 0xb3c158887c8d7b))) (q (q (w 0x168467d46c38592 0x1b1e00481c28d8b 0x34aa367c42f157d 0x13841f946df8366) (w 0x9b42ee46fb89b2 0xf9c21083c28e7b 0xe7446d479d87c6 0x217619687848fb3)) (q (w 0x3a43ec6030a95 0x9640f948c5933e 0x133c263888a91cb 0x244e2c3862a91df) (w 0x148a4d1c17316c9 0x11642fb452388b6 0x27262c6862c9373 0xfca4ecc0f706b5)))))) (q (q (q (q (q (w 0x349c0d349e98b7a 0x20ce279883293fb 0x26be4d78db30a39 0x8b2033c32500cd) (w 0xb9430882b5057a 0x1a4c39f43258c3e 0x161c5e546938696 0x21360ce884c8e7f)) (q (w 0x582500c6170c51 0x186c5ae4a238856 0x29de22089e2944f 0x248a54ac3190f05) (w 0x1a1c4d74a9798de 0x2b7e5848782957f 0x2bee16e867b1701 0x1e6a591c5850c49))) (q (q (w 0x17242fa4b25830e 0x151c0df854a9673 0xe0c0de854a837f 0x2d9602385649687) (w 0xdec1f9844f0bed 0x2dbe2a3862f15d2 0x2dba440c8810439 0x16c44e98a810c12)) (q (w 0x2f1e002856496df 0xfca5b7c58116dd 0x172c50c4bed8b6e 0x2a045744c018be2) (w 0x23a61bd88e8980f 0x8b259cc44f1671 0x2ac32985b98b72 0x304632786090c62)))) (q (q (q (w 0x182431880ab0459 0x2dde2b58b76984b 0x4fa617c44d0a31 0x1c146b74c3b8216) (w 0x192c304891a987f 0x312661687849887 0x4ca62bc3fb14fd 0x10243a04c5f80a6)) (q (w 0x1a2c4a24c6b8c96 0x15c496468b8b7e 0x25160cb82c2925b 0x31be27d83271b45) (w 0x2a9263ac0570405 0x105466e4aa5804a 0x320e30c8b3e98f3 0x27b2563c61d158d))) (q (q (w 0x196c63e4c9b855e 0x2ae30f80aa98fb 0x2afa64ec6211a21 0x181424a4abf8a16) (w 0x327e32b862909be 0x30aa55fc65f157d 0x10842af4c2b8c2e 0x10e402e88da994b)) (q (w 0x315e62b85de91b7 0x193c32986310b71 0x79430f81d28b73 0x158c21285d283a7) (w 0x79c026809d07ca 0x8ec2ee404d876a 0x300c21c8cac813b 0xf3446d83ce876b))))) (q (q (q (q (w 0x236e0ba8760884b 0x32ae02f81710265 0x1e1265bc31514c1 0x60435a4cbd968e) (w 0x28a60c68a2899a7 0x246a361c8df0d85 0x91e2958b77048e 0x193a48dc8df1455)) (q (w 0xbec6604a2b8c12 0xc3c54cd78446 0x336e26f851c99b3 0x2d223a0c62f0e81) (w 0x91c6104cdd86fe 0x146a123c56b0b62 0x172c2fa4cdf88aa 0x304450c834f19e3))) (q (q (w 0x187c23088870aea 0x8b2443c65f09be 0x6746c74cfb83d2 0x1aac35486770d7e) (w 0x1e2466e87908d53 0x26604c81608d7f 0x344611c82310bc1 0x31c2690c6af02f1)) (q (w 0x176a638c1e50c3e 0x13cc3fb4d498872 0x359613a8d6e9a9f 0x14746b4c4df0f15) (w 0x35966b2834c9ae3 0x13ec1f5859d1a91 0x359411082a69a93 0x35ce33f8d659ade)))) (q (q (q (w 0x15f408d80710099 0x35d632f89ae809b 0x1e2a002c0051321 0x1a6c4d74991993e) (w 0x142c34d851c9b03 0x1a2c6214d8389be 0xc9c3698d489b1f 0x1e54280832f1a93)) (q (w 0x1e12348c7870d22 0x33a42b14d9183ca 0x8442f585e30432 0x31f210cc5770a3e) (w 0x15842e483f30c86 0x180430486310c5e 0x37c4284c7d8aee 0x1dfc0c283250e8a))) (q (q (w 0x864674c1650f0a 0xbe412682c3032a 0x364463e864f0c96 0x141424e86910aee) (w 0x1e52348c3c509be 0x13ec3c3832f17be 0x1b1c1df4d938a02 0x147c17482110432)) (q (w 0x192c1268ce90aee 0x15dc6c88c7d0c9e 0x17ec15182bf1b26 0x137c282849d0d22) (w 0x1e2210cc3c50a5a 0x14b410c889d1752 0x10841f9421989be 0x1e1466a81a485d3))))))) (q (q (q (q (q (q (w 0x31c402481d2834b 0x28e2b8852b0146 0xfca0d2c1a50c9d 0xe142b28561084e) (w 0x18c431784991256 0x15c429586010c16 0x14ac2b8868b034a 0x1e420d2c4df0f22)) (q (w 0x86426f81a50d26 0x9f41a641a58f1e 0x86621c85de83a7 0x8140cb8d6f0e0a) (w 0x227429686bf00ca 0x1e043c3879504f2 0x2eaa13ec50109f6 0x81413b8745030a))) (q (q (w 0x1e443c4819f00ca 0x1a2e3c087870efe 0x1a2a348c2770409 0x141413e82471752) (w 0xe141f9427d89be 0x4c40298d728d17 0x1e3a349c0cb01a2 0xc3c581a504fa)) (q (w 0x13439541a589e6 0x3bc0968d72809b 0x1f6213ec0cb01a2 0x1afe1e983d106ce) (w 0xe742528c97079d 0x1afc21c83eb0d06 0x59409880a30f22 0x1e5406580d1093a)))) (q (q (q (w 0x15433f40a38f12 0x13ec0518d650266 0x1343c4850104fa 0x1e1c3ca85050efe) (w 0xc6b480cb01a2 0x1360d286710f0a 0x65c19783270769 0x1e2413c8693040a)) (q (w 0x28e3c387810f2a 0x7b4607897b1169 0x106423785510056 0xde423f872b07e6) (w 0x28c1e2849b142e 0x19c46b480cb01a2 0x368465640a38006 0x337433f87df16ea))) (q (q (w 0x1f9c19783271ade 0x1a4c102819f032e 0x1f743f587b704f2 0x19c406580d10146) (w 0x13666c804d034a 0x694026865b0f1d 0x141407b404d89e6 0x9ec4ff40a383f2)) (q (w 0x1aa4384817b07fe 0x128c1ce81330cf2 0x147c2178d5711fe 0xd0c27d850501ee) (w 0x1e246b4850100ca 0xc3c0878f0f2a 0x22720d2c0a30aa2 0x3440d2878f19ba))))) (q (q (q (q (w 0x1afa0d2c04d0196 0x141428080f7183e 0x19dc6d5427d89f6 0x1e44032827c873b) (w 0x35a444382470f12 0x34400187810f1e 0x1340d280a30196 0xc3c584f30f0a)) (q (w 0x28c32f878e8147 0x4c41e9404d809a 0x69637883768147 0x1363c184f30099) (w 0x132123c0ef18bd 0x197c6b8427d94be 0x4cc27981650f1e 0xc0fa8cb9005e))) (q (q (w 0xcec15080f105b2 0x67c0cb8c52876b 0xbe416187810d27 0x197c4ec46a98542) (w 0x1aa4279878f0a16 0xcf419d8335076a 0x9f42a880cb01a2 0x2272026c783009a)) (q (w 0x81213ec6571706 0x9f43c743b59a62 0x1360268c2b009a 0x13213ec9d7001d) (w 0xbe4482404d89e6 0xc026878a8d53 0x1afe564834c809b 0x1a4a363c47f0d15)))) (q (q (q (w 0x8405846938542 0x1343b047d9804a 0x19cc34a80da910f 0x1c246df821881b7) (w 0x36c00b82c28433 0x24161fa83f28d2b 0x146a4bdcdc30d3d 0x276624a847f08ba)) (q (w 0x221c4bdc97b0f1d 0x2b2630f8b5493ff 0x2fac5bac5050f41 0x4ec0c0869e9757) (w 0x6045ba4c0f910e 0x3a629c18d183f 0x1274094818119c2 0x221c50b84811692))) (q (q (w 0x101421183f28253 0x31c628283c698bf 0x11c2b48c5f0a36 0x183c23f81290092) (w 0x27fc50b8b490c0a 0x4a6607888709be 0x213207dc0fb1571 0xa8407d89ff866a)) (q (w 0x4a6094878e9573 0x2d3a607c65b19b5 0x14143cf4c5f831a 0x291e523872698fb) (w 0x1a524c0c9810e4d 0x4a43c546958542 0xa8452141298006 0x310e18d8c42992f)))))) (q (q (q (q (q (w 0xdfc2c08c171779 0x11fc2494c178b62 0x73c16c4cd589b6 0xb72670c2a119b7) (w 0x3382674c6050c26 0x18046d84d3181e2 0x226464c8a2b1236 0x11143ac4a2b8632)) (q (w 0x3e40788762888b 0x35ce2c586249ae3 0x1a2a6c8c39b07a1 0x8265a582090c5e) (w 0x23e26c9c18d181d 0x166424c88f986c6 0x31645a24d958c16 0x291c521860b0bf6))) (q (q (w 0x193a523c19f09be 0x291c17c8b911b2a 0x31663c88a4789be 0x1f3c3ea8c950fad) (w 0x124e30584929b2b 0x286262ccc590f01 0x2ba422985f30b9a 0x73c5014d998626)) (q (w 0x135626f84d49407 0x343c5a480270595 0x29ac1654d0f855e 0x2d2430985b7140a) (w 0x16de26f8a1710aa 0x8b22dcca190b71 0x18c412286431816 0x9162c185b10c12)))) (q (q (q (w 0x137c4278bed10a9 0x184c51f838e8c87 0xe3e26f84951692 0x3422104c2450411) (w 0xc6436f424581e2 0x28fe0e782448dbf 0x9160e7839b0489 0x173c0f583bb0ad1)) (q (w 0x29ae44287ae83d7 0x22640d9860d058d 0x137c5f44bed8632 0x342622b85189817) (w 0x17ca6cec60b142d 0x2f7450b4d9f8baa 0x2fdc6114bdd89be 0x27a626f868b13d2))) (q (q (w 0x290a5fbcc991235 0x1a426d0c2f9053e 0x15d459c469180c6 0x294e52987829673) (w 0x151a6d5c2410539 0x124c3274dad8b32 0x36c60f583f28927 0x177a6d9c56f0f11)) (q (w 0x19a6b1c5dd1ac6 0x1e1a6dac34d04ea 0x8a45c44db78cba 0x2e261d088608453) (w 0x165a114c2290ddd 0x6542a6854f0a56 0x178410283630b32 0xf1413d806313c6))))) (q (q (q (q (w 0x36f633c86ac93c7 0x1e0a6dfc8c70279 0x16241f34bad975a 0x1f7a6e5c37f0102) (w 0x3cc3734c35986a 0xf3400a837681e7 0x127c2ff401587a2 0x373630788e88dcf)) (q (w 0x373e06880cb0d05 0xaaa361c8a70d85 0x1b0c2828763047a 0x127c2aa46c39482) (w 0xe4c2ad449f8bf2 0x37462c488d2914f 0x101620484050a8d 0x10841f98dcd155d))) (q (q (w 0x2046e58cd507c6 0xa246784aaf86fe 0x291c3fc428997ee 0x303c6c988ab0f72) (w 0x291c3b348ab9b8e 0x371c45587650eea 0x303c6c98c1e9157 0x307c26a876a983f)) (q (w 0x307e27982671156 0x371c1338c591b29 0x367444c4c5989e6 0x9143f84cd589be) (w 0x33543dc87dd0ff6 0x371c1338c1f18b2 0x32043e94cf189e6 0x20bc3e087e5105a)))) (q (q (q (w 0x303c2798c708fa7 0x1f5450187ce98e3 0x1f2e3da87cb0fae 0x196c3b28a470ee9) (w 0x1eec52388088fab 0xcb43db4c818cb6 0x20dc69887e69b27 0x31c43ea8d93148e)) (q (w 0x13cc3e9865b0f96 0x13cc19687e48f97 0x2f940b286a898e3 0x190c60784530b9a) (w 0x196c5fb8c710cb6 0x33c43e58c7109be 0x1aa626f8ba88c87 0x190c2798dc704ce))) (q (q (w 0x33c632d86a88f97 0x1f4a3eac7d50ecd 0x16da3e9c4f319e2 0x1f4c6388d938cb6) (w 0x99a321c6430f96 0x188c321859519e2 0xcb4198879e8c87 0x1a2c24c47cb8302)) (q (w 0x214c5a247d39b32 0x99c26f86430b62 0x214e1cd891c8c87 0x112c1bb82771a49) (w 0x1b8c38487110dea 0x13ec1e783d107ee 0x16c442a4c718a02 0x137c09588ab1a4b)))))))) (q (q (q (q (q (q (q (w 0x18bc3e94d998cb6 0x16c4610834b0c16 0x137c27988ab0ed6 0x196c3e948ab8cb6) (w 0x18bc3058c210b62 0x12623e9c4df0696 0x1fc41cd8065158a 0x31641a5860b0fa6)) (q (w 0x13cc6cc88ab0f02 0x2152455c26709be 0xb2c5a485b70a8a 0x16de157865b09be) (w 0x190c4558b090f0d 0x1fec3e98c5890ab 0xd623e9c26710aa 0x16e414687d30632))) (q (q (w 0x196c26f88550ff6 0x291c3ac45b984ce 0x2f923a5c65b0e96 0x1d2c13b834d05f2) (w 0x62c0b2865b0f02 0x196c26f8d25181e 0xe6c0328c708317 0x13cc0018a471902)) (q (w 0x1d2e6ca865b0bae 0x196c3eb8a47106d 0x62c3c087d50e96 0x1d223a5c2670b72) (w 0xf3c1088061030a 0xe6c24c83630d16 0x1f143dd87650f36 0x137c1a5862f0c16)))) (q (q (q (w 0x8440c288d88e93 0x12641cd8c710d16 0x1d9c3b687770ec6 0x14b42eb84f30006) (w 0xd2c282862f0c16 0x9dc3a8475989be 0x8440b28185069a 0xd8c34588530f46)) (q (w 0xd2c3178c2105f2 0x1d6424c879309be 0xd2c30585050e92 0x99c26f818b0e96) (w 0x99c32185b70b72 0x84659287b88317 0x99c32d86a90315 0x9de64a87c28317))) (q (q (w 0x363a2dbc65f1815 0x147c292842f1576 0x141464982110b73 0x1ee43e3865f04ee) (w 0x62c2cb87c50f76 0x84613384df0c46 0x9de6058c950ee9 0x147a321cc950ff1)) (q (w 0x110c64a85051506 0x9dc47f842f0f2a 0x1e2426f839b0c86 0x844133818b0f26) (w 0x324c34d85b884ef 0x13cc60587790a0a 0x2fa43b645b989be 0x6fa2dcc4df0b72))))) (q (q (q (q (w 0x14940e883eb0022 0xfdc2808c930ab6 0x214c64788ff06c6 0x2e42008c4fb0736) (w 0x10bc2ed85991886 0x14143d181870a3e 0x137c2dc87950022 0x137c5d38baa8b73)) (q (w 0x190c008876a8c87 0x9dc3c985b90fe2 0x99c311818b0b2e 0x235c0df42778422) (w 0x60428d8967085e 0x1fe429280110ed6 0x14143d08c951926 0x197c3fd87f10736))) (q (q (w 0x62c2cb821104ee 0x4613384df0c46 0x460088cd504cd 0x14143d081850a3d) (w 0x23fc21784430e9e 0x1fc41cd86430ed6 0x443dc87fb0ffa 0x4613384df0316)) (q (w 0x156c06f81c505b5 0x26ac3ee81bf9312 0x1ee43fd87f10736 0x4613380110cbe) (w 0x1a0c37c8c9506ed 0x84610281d10036 0x1f0a13bcb870df1 0x325441c45b990c2)))) (q (q (q (w 0x1dd40c08bae8c87 0x141464a87ab1806 0x24a2354c4df0c86 0x190c1fb82790422) (w 0x323c032885311fe 0xc1cd85b90d52 0x846133818b0022 0x16744308c6f0aad)) (q (w 0x16e629381f70b3e 0x8443dd880d1012 0x1b8a108c0110316 0x1b042ee85df07f6) (w 0x190e66181d704ea 0xd4193832f065a 0x14044c4855b09f6 0x352a354c39b0f8e))) (q (q (w 0x81421c81d10036 0x19442988ff1252 0xd323a4c39b191e 0x29fc358823b02f2) (w 0x13ec60183fb07d6 0x14042ee874917f6 0x1aa4282879504f2 0x14b427980030c6e)) (q (w 0xd34053820482f3 0x1c4411d8239088e 0xfec20e86e314fe 0x9e427d85dd1806) (w 0x5e43dd880d014f 0x13cc31b82110a5a 0x463c980110316 0x16746d182eb0dcd)))))) (q (q (q (q (q (w 0x21844ce84fb0b3e 0x1de20bcc52703ee 0x99a0fbc7fd0b6e 0x1fe2108c18b113a) (w 0x84432f87fd02f2 0x5e613387810316 0x8461f3803f07bd 0x16e40c5c18b0f29)) (q (w 0x62c053878102f2 0xf14279863702f2 0xb92053c7810022 0x337405341798236) (w 0x463c9801104ce 0x184c3028add1431 0x62e2828762814f 0x147a053c0a70925))) (q (q (w 0x2ec3bf42eb81ee 0x1e1c13380110a0a 0x1b0415286768177 0x111e6bd81d70bfe) (w 0x2ec133865f1139 0xdcc2ce82608177 0x2ec3c342618bb6 0xdce0e289cc8177)) (q (w 0x2ea249cc950f45 0x36e428c45b9865a 0x1aa632d84df109e 0x8c42ee46e784ce) (w 0x34e45ef8cc30e93 0x2e244ce84fb0746 0x1d2e29387eb10c2 0x13ec1d18baf04c1)))) (q (q (q (w 0x21845c48181133a 0x124a130c7eb0f3e 0x33946df44939b86 0x141413084930102) (w 0x9863c884df03ea 0x330c5ef81a30ecd 0x7d4193832f0d86 0x267427d83a30ed2)) (q (w 0x124e29388611712 0x330c69c82750bb9 0x2e244ce84fb0746 0x1b0e197832710c2) (w 0x9843ba84930ef1 0x2ec00885b90dce 0x344223426184ce 0x2674430849f0746))) (q (q (w 0x246a223c32d0a4e 0x1f7c3d18a410dd2 0x16e664a87ce8927 0x16e464c8c950925) (w 0x7d422384df0cb6 0x2ec1338505065a 0x137c5d4801104c2 0x9863c882670cb6)) (q (w 0x1ebc406823d0e55 0x32543a586c31062 0x7d42798327065e 0x262211ec32d0a0a) (w 0x1e42077c0ef0746 0x98405d8011047a 0x137c104834a8177 0x8f62c48aae8413))))) (q (q (q (q (w 0x9864c482d70ab5 0x201c0dfc39b037d 0x9843f243a389e6 0x8f4403839b0746) (w 0x2ec00884f30ee6 0x1fc434287a28747 0x124e1cd8260888f 0x4405d823d088e)) (q (w 0x197c6c145b9867a 0xe8c19e85b90ed6 0x2eac0e28d128b73 0xe6c2db87dd0ab6) (w 0x141422345b789be 0x4405d823d0b6e 0x1dac442818a888f 0x441d185b9088e))) (q (q (w 0x82632d82088317 0x11bc4ea80df027d 0xf3402783631846 0xe6c28d842f07a2) (w 0x370c3ef413f89be 0x14141e3813f0f46 0x62c11e84f3065a 0x4fe00880bb04ce)) (q (w 0x26242ad80350c85 0xc9c27d839b0a02 0x33743b6823d865e 0x82409f8779065a) (w 0x440fa818b04ce 0x197c5f6413f8176 0x2e2c3078dd08317 0xe6c07889888747)))) (q (q (q (w 0x16de53587fc888f 0x19dc21c805b07a1 0x95c0eb86c10dc6 0x140407784fb0ab6) (w 0x323c28284470b6e 0x99c10481f50736 0x154c24f8dc883af 0x3c415082d904c2)) (q (w 0x127e55f87de84c3 0x2e2a2dbc8850f45 0x127c2db837f014e 0x5e2053c4df0cbe) (w 0x12040da800f03c6 0x2e2c1d186050c26 0x29c3f887dd0f42 0x137c0eb82610a0a))) (q (q (w 0x6cc1d140a784ce 0x1f3a0bcc7cd0fe2 0x75c0bc818b19ba 0x4fc13384df014e) (w 0x335a053c0110176 0xd146b141798546 0x5e433e8cc10e66 0xc0429d85dc8317)) (q (w 0x17ec0c581d784ea 0x62e0bc86430aae 0x8841368c570e79 0xe84065818b8316) (w 0xcb40fa852d1312 0x62a0f1c4fb01de 0x190a0c5c4fb0742 0x62c2ad8501065e))))))) (q (q (q (q (q (q (w 0x13ec0f180e502f2 0x18dc196879501de 0x99c104852d03ea 0x4fc05380110176) (w 0x2fbc61a87ce827f 0x4fc1968795047a 0x99c10484df03ea 0x4605380110176)) (q (w 0x10ac0af40a78f26 0xb640a781c50ad2 0xa7c30882b30562 0x2c5c16640bb8c0e) (w 0x126c2cc861306c6 0x29a09fc651092a 0x2762094c4f30252 0x7dc4e1874f18a6))) (q (q (w 0xd8c09587f1183e 0x182c5fa87b91692 0x99c09484df092a 0xde46d8872a82bf) (w 0x1fe409f88df02be 0x183c3028b49014e 0x12543058bf508fe 0x4fe133812909be)) (q (w 0x4a468787cb181d 0x4fa0afc13f04ce 0x36a44ec413f865a 0x1f7c28289c30e9a) (w 0x57c09f87eb0f6e 0x2d241b184df1a1e 0xb3209fc2670252 0x237a0afc65114b2)))) (q (q (q (w 0x57e0af872b1b62 0x11fc09f837919e2 0x181430586130c1e 0x137c05384951692) (w 0x1e1a09fc2670252 0x5e6094826709aa 0x4fc3b0418b865a 0x17d4466851e827f)) (q (w 0x1e9c00483bf08a6 0x158c5a28cb105f2 0x127461280ab1822 0x172c30f865b09be) (w 0x1943d140ab83d2 0x98c06f815b0266 0x1e0428f816505ca 0x196c5a285e50bce))) (q (q (w 0x14140f485cb0c3e 0x1e0448e878882b7 0x15a424c839306c6 0x2ac0ad86090c16) (w 0x2fdc2e581e9027e 0xabc053861f1932 0x196c0bc818b0f0a 0x2ae094826709be)) (q (w 0x182c2e1840d0931 0x1bb45fa86530496 0x1e1c26f865f0632 0x237c1288d4882b7) (w 0x1e443ca8d4d0a02 0x8120c5c78900ca 0x6543c4806512da 0x4fc3c0818b059e))))) (q (q (q (q (w 0x2ae0bc80ab0252 0x183c23f837902bd 0x2d24302860b0c26 0x4a209fc4df142e) (w 0x29c09f82671b26 0x2ae13380ab0252 0xe1c0078c5316e1 0x99c1c785671692)) (q (w 0x1a6a0afc0ab0252 0x1dac0d481798a0a 0x4a413384f302be 0x8ac5fb415f8156) (w 0x322c01f80848317 0xa644408a2b031e 0x62c49587870352 0x29c2bb865b1932))) (q (q (w 0x2ac094826709be 0x4a40ad815f0256 0x1184144415b84ce 0x56c09f857d0cb6) (w 0x4a413384df014e 0x345209fc32d0156 0x24ac3c2815b8c3e 0x4fc6c3831d062a)) (q (w 0x2ae0558129014e 0x4fe32885450599 0x237a0afc38b0a99 0x1a2c09f800f03d6) (w 0x184c240847f0716 0x12545a486050c16 0x99c09484df0a56 0x57a053c0a70156)))) (q (q (q (w 0x29c3cb40ab837a 0xe6c51f87848253 0x57e64f8128827f 0x14d4102418b84ce) (w 0x10fc13c8a4f03b6 0x78e0bb874483b7 0x21d20fbc36911d9 0x1e409e42098226)) (q (w 0x8f623e84a68443 0x3a130c5c91439 0x34433c426d965a 0xa260e38d5a84eb) (w 0x3a172c4d70a35 0xa24561437996d2 0xe1e15080cb01a2 0x15842af804b03dd))) (q (q (w 0xd6c4f28a10871f 0x30c17781488743 0xe8e32780c382ae 0xf646358b43001d) (w 0x32bc18f846110f2 0x305425486030c9e 0x22dc1d18145028e 0x14740c3862f07de)) (q (w 0x127e26c851908c2 0x2d5a26ac84f1039 0x192c42083690a4e 0x30541a5861d1076) (w 0x127c0ab880f08d6 0x13540018829116e 0x146431783ef07e2 0xd2e26c851d030a)))))) (q (q (q (q (q (w 0x11ac2f2893b0f19 0x136432583ef07e2 0xcb43f1449f8c5e 0x2c8c30c861b0fea) (w 0x136424f846118d6 0x364440c449f8c5e 0x30ac3b7875300c2 0xfc4235884f1006)) (q (w 0x1fca26ac42f07de 0x186c42787e1065a 0x13542308c6b1646 0x18bc1a5849f0006) (w 0x6140c081870a32 0x1e2a1a5c4d90a3a 0x1356001849f814e 0x21f20e9c1d3104d))) (q (q (w 0xf541ec8c151a2e 0x1d521eac8790952 0x31ac1ea87f503a6 0x5941a584d508c2) (w 0x51417c8519030a 0x61c0a3831f02ae 0x193c325824d0a3a 0x8b20a2c62f09b2)) (q (w 0x12a430e8d2f04c6 0x178c3c683f1182a 0x5640a2846b0bd6 0xfbc1f8814702ae) (w 0x14740c2834b09aa 0x192c327824d0a32 0x1e320a2c62f09b2 0xd2c26a8145116e)))) (q (q (q (w 0x14642318190828b 0x51426c851d0686 0x12a41ed813c828f 0x146431788b70746) (w 0x1e320abc4d90a3a 0x51c0ab81598006 0x142c0ab88ac828f 0xdc20abc4d90a3a)) (q (w 0x118c28e81911132 0x18bc0a381570a32 0x51e26c8003028a 0x524254800d0781) (w 0x30e32782ef0186 0x30c30e83a31829 0xfc40a38159116e 0x51426c851d0c5e))) (q (q (w 0x516427878a8187 0x51e3f980a70fe9 0xf42061c0c30289 0x1e320a2c1331652) (w 0x57c3c54157893e 0x2594129820482bf 0x1e320c8c19f00ca 0x57c3c581d398b6)) (q (w 0x108420483f282bf 0xc7e1b48b0a85df 0xd2e0af8b09127d 0x1d821d1c4270be5) (w 0x5640af434b8696 0x1026665874487ab 0x11ae2958cfb0ad1 0x35d224fc05f19e9))))) (q (q (q (q (w 0x147228fc34b031a 0x2fac1a5453b8cbe 0xda44f188228a8b 0x201422180631382) (w 0xc3df88270eaa 0x291462f851f168e 0xd2c0c6865f03f2 0x282c4f987528b6f)) (q (w 0xc401881b0f7a 0x16e42db88128b73 0x317c32f81f9148a 0x63428f854509be) (w 0xd2c0c68b510696 0xd2e043814083f3 0x15a228fc9c513a1 0x151630e84a70c1e))) (q (q (w 0x152c43e860f094d 0x206468d87e08b6f 0x205c3de8a0b0fa2 0x170e47587808b73) (w 0xda42e18cc70f69 0x1e143c487910f26 0x50400f85b70b72 0x108c28f85450b2e)) (q (w 0xfcc4d885210842 0x4ec06f81110696 0x7e432f8c8319c6 0xd2e26c84e1031a) (w 0x177a26cc111001d 0xd2c28e451f84f6 0x1bec5e0865f031a 0x14740c6865f09be)))) (q (q (q (w 0x197c514818d0cbe 0x4ec5b888be8697 0x63463d818d0a8b 0x197c0c689af0696) (w 0x16de06183f28697 0x193418c83711ad1 0xf841f283910a7e 0x30bc26f8be7141e)) (q (w 0x2bd40078c4f07e6 0x16e632f80c30696 0xc641b8c3710f15 0xd2c01d83e1081a) (w 0xecc32f845717c2 0x170e3008a70881b 0x170c5fa834b06e1 0x10341d984e117c2))) (q (q (w 0x16da1b8c5b9001e 0x2409143b38cbe 0x16de0098132881b 0x16e613783050699) (w 0x170e18282fd1959 0x172e31883131865 0x25722f1c3071289 0x15622f2c1bd13ba)) (q (w 0x2b84099802f0062 0xadc08c80c88bcf 0x184c25340c9890a 0x140466745eb8c0e) (w 0x1f8c00187e08c63 0x192e00187f48c87 0x16ba327c44313c5 0x29b22d7c6d30e72))))))))) (q (q (q (q (q (q (q (q (w 0x198444746518876 0x1b0e2b6854a8d0b 0xd7c373c2b515d1 0x198c44746e99702) (w 0xc05388148ddb 0x1d2e18182c28df7 0x123a8c0330f7d 0x16c45bb40058ada)) (q (w 0xc2e1fe830a8eb3 0x17662cd85d90029 0x14223b2c401199d 0x16f42a645098e4a) (w 0x1c9620f888a8b7b 0x156a3b3c0cf1afd 0xf020eac1d5073e 0x2d44c447a78842))) (q (q (w 0x1ed6571827e816b 0x15523dbc5a10c75 0x21aa3e2c55714e6 0x61c29047cb8cca) (w 0x1630b80048f9b 0x13423e7c4070a39 0x1f4639080d509f6 0x12a23e9c6211621)) (q (w 0x133c3db47d5821a 0x334069867e8f6f 0x157c12f85d28faf 0x161446e455f8aca) (w 0x20ee33286289073 0x156c6b682571959 0x27e0c0809e9083 0x3412427cc7711b9)))) (q (q (q (w 0x19da42ac66708ce 0x150c24b48758196 0x220616785439792 0x123a0bbc17712f9) (w 0xe54382488590da 0x22762668512872b 0xedc13048ab886e 0x22b60c38b3c84c3)) (q (w 0x2eda45bc0270935 0x198c5bc48bf86fe 0x22fe45f8bbc919b 0x235e23e8027092d) (w 0x148426b84dd05d1 0x109c25448ed8a3a 0x1a3e032868e9237 0xd602a80350265))) (q (q (w 0x248a13ac0cb04e9 0xedc253492b96ca 0x135c24a49458c3a 0x148a4bec47d12cb) (w 0x8d41a6452389ba 0x1544a549c18476 0x2716295873a9297 0xa224e6c481092d)) (q (w 0x32c06889d185fe 0xfdc1bb49d98bc6 0x19842bf862c93cb 0x1b0e29586c2943b) (w 0x24ea514c31917f9 0x16ec4dc458b8b16 0x28ae08384ac9373 0x2cda51fc385179d))))) (q (q (q (q (w 0x1484522c51d08a6 0xbe431e4a478a46 0x166c569826506c2 0x19840c08a4694b3) (w 0x21dc1bf883894d7 0x29ea41cc6050c06 0x2a7c61c46ff8dfe 0x70e14781c290ef)) (q (w 0x29b636284d10c75 0x142438f833f066e 0x16c1e946e58dca 0x29c651e8dc08e3f) (w 0x2b32373c6e706b1 0x176a539c3350676 0x198c4df4a83887e 0x2a3e30d8a8e937f))) (q (q (w 0x178237fc6ff0f89 0xbcc25e4a9f84e6 0xa3450c8c0685e7 0x30e40628614897b) (w 0x187423e84950972 0x187413040c58a56 0x12e62d98b9684c3 0x12c2062c00b0189)) (q (w 0x19e2557c11f0c42 0x2d6255dc05b00aa 0xcb45394abf8c42 0x2b0e30c823c94e7) (w 0x2a32562c6f50029 0x197425e4a8d957a 0x15bc12f8564897b 0x174c30e83b10a56)))) (q (q (q (w 0x257c1f1425f8ba2 0xa4e14986ee8ba7 0x9824a3c365128d 0xc41d442618ad6) (w 0x86a1d4c3cd07a6 0x2ed20e1c21d0386 0x4641704abd877a 0x14f2170c621056e)) (q (w 0x5cc428453d846e 0x2b5c2f3890e90a3 0x10441c6490f8a4e 0x34443a4411804a) (w 0x30141d885d290eb 0x2b5e086885e8ba7 0x2b7623b84790849 0x184c1c98d791621))) (q (q (w 0x2b8608f84ab0952 0x38607080e70cf1 0x2282063c0c713e9 0x187c063861505e2) (w 0xb32063c2af0a56 0x18560dc8549049a 0xabc29581e9045a 0x27bc11649f5818e)) (q (w 0x31c4fa85610c2a 0x31e157852b0c3e 0x187c0f6899f0e75 0x31c00782af0a56) (w 0x3a063c2af13da 0x1cee00781bd12ba 0xef630f83bd1b49 0x27d6063856b0f29)))))) (q (q (q (q (q (w 0x16f2241c48311ed 0x16f60de83f30712 0x153247bc2e1001d 0x56a1c4c1bd0712) (w 0x20120adc0c70aba 0xc3df87711a5a 0x6e418e82cc8abb 0x11ae4f7846a863b)) (q (w 0x228449a83111262 0x20160ad82af0c3e 0x24d4178846b0459 0x25ac0ad82af1122) (w 0x1dfa178c52b0c3e 0x7b468a416982d2 0x326c007446b8c3e 0x279a178c2f108d6))) (q (q (w 0xbcc064446b8242 0xabc30f878d090a 0x3a064c52b0006 0xbce1578c9b1592) (w 0x65400781210ab9 0x15bc15782cb13da 0x31c2b889f504f2 0x1d822aec0c905e6)) (q (w 0xabc46181c51252 0xbcc2ae815904f2 0x31a064c9f50192 0x1e02064c0c91b66) (w 0x32406382f38ae2 0x1e1a063c2f10f16 0x1d7a063c0c7100a 0x173c58640c983d2)))) (q (q (q (w 0x6f42de80c90ad2 0x187c2418121001e 0x31c0ad82af0a56 0x3260ac878a818f) (w 0x322063c2f1018e 0x31e17880c70232 0xbc406384a90191 0x27ec51040c782b6)) (q (w 0x7a6396878682b7 0xbc63ab816d0f51 0xb92241c47f092d 0xb9c05f42e58302) (w 0x256a05fc63b0c7e 0x1e922aec031005e 0x63c5e045718a0a 0x2e5c49987588b7b))) (q (q (w 0x17f41a3472d8b62 0x7660ec82d8868f 0x319222ecc1508b9 0xc2e185863b07f6) (w 0x3422008c5510021 0x195c5ee475789ba 0x1d7e2428a2a8caf 0x2dba402c17f1875)) (q (w 0x42c11449338cba 0x1629580048453 0x22121d0c6670741 0xfc405d488586d2) (w 0x193e0fa864e8177 0x2e6a4adc299042d 0x12e24f3c667031a 0x36ec2ff44b986f6))))) (q (q (q (q (w 0x18f411c88e293eb 0x1c7453649fb860e 0x18644494a218dc2 0x189e33186269457) (w 0x12cc31f4a6d8b1a 0x2b2632587f28967 0x5e2571c25503fd 0x15bc43941798256)) (q (w 0x1482439c61d0a56 0x29c40c47cf8f9e 0x115c1e04b098006 0xfb428c8be7094e) (w 0xd32586c60b0c02 0x443cc4b118606 0x29c3de40118f16 0x95c2ad4b178f92))) (q (q (w 0xf444f283ce964b 0x11fc26b8b8a9653 0x6b603d81ac966f 0x19ea59ec1b5043d) (w 0x184c4d6467b9436 0xb42ae4b45943e 0x2d5e6278b2c8abb 0x31724b2c47f12c9)) (q (w 0x306a50fca1f003e 0x7c0074b598222 0x19be337888c96cb 0x13b41f58a691139) (w 0x10542e344f189e2 0x6244654415849e 0x232e0b38ab0913b 0x2ac61b38aff07a5)))) (q (q (q (w 0xdf24f7c9ef1701 0x7c469437d80f6 0x2ab2469c60f176e 0x242a556ccdb0bf6) (w 0x1ec59e490b8982 0x10dc1b28d5695ff 0x2a7e2d18a9e967b 0x7ca5b7c4ef0d89)) (q (w 0x18467a41f3807a 0x177c11a87b4970f 0x10a469f47b58bb6 0xc645308ae89713) (w 0x21c417783e294c3 0x71c57142ef8b12 0x2b8e498878290e3 0x1e62490c3fd1241))) (q (q (w 0x12740194ae9814e 0x2e461b68aa29717 0x16d6295856b0b69 0x22e21a3c34701f5) (w 0x1814171465b8cb6 0x2eae55e800e974f 0x2d125d7c1111579 0x2cec3ca4135826a)) (q (w 0x150452d4b3b8f12 0x15065ae83190cb2 0xc6618c8a6106c1 0x80419d805f15c9) (w 0x325c68d82e70476 0x17e0e7819f1a66 0x3b4426812f0401 0x73c670833501c6))))))) (q (q (q (q (q (q (w 0x213617f863e86c3 0x130431c88f90935 0x220e26e88828c73 0x2d046538b59001d) (w 0x296e1d783de91f3 0x2eea5a2cba3130d 0xa946854b59820e 0x12c01e83e0854b)) (q (w 0xdf40d685c68097 0xa642c78b9315fe 0x6b6230866703f2 0x2bac16d867b11e9) (w 0xbb45c0437d8c42 0x2bea176ca1b0646 0x104c2e343238dce 0x27bc15782ec8cf7))) (q (q (w 0xd3c5c985f30aea 0x1b9e230866703f2 0x27be2ba83b11659 0xfc4617823d09d1) (w 0x8f62ea88bb07da 0xa36146834f0dd1 0x17cc37382270479 0xd7c310846103f2)) (q (w 0x19ec5d4423d8cce 0x13a60fc8667049a 0x1884333828d0479 0x13a464d82ec847b) (w 0x7e4191823d049a 0x6b423089ef0c42 0x1d5c064823d8cce 0x135c672428d8cce)))) (q (q (q (w 0xeb46c642ed87e6 0x171c12580288647 0x17cc4ef83dd082a 0x61c0928b8f0bea) (w 0x199c21389e70a42 0x6b40fc800908c2 0x4961c082ed0646 0x3ac0d6c4090265)) (q (w 0x1e343b0804f0efe 0x1d41f08079115a 0x199c1c082ed024a 0x8f414680c908c2) (w 0x1c8c3c140758f2a 0x11843338520824b 0x3ac24f8780847b 0x163c075c0f70e8a))) (q (q (w 0xf401d82da851b 0x142c0c780ea85db 0x171c12683588647 0x13f459c8c4106fe) (w 0xa3419182990d1a 0x118433381f90a16 0x32411e818f07e6 0x14840c68760849b)) (q (w 0x93612684610cce 0x92c2ea81e512b5 0x1a3427e85c7044e 0x199c0fc82990b1e) (w 0x142c07587608497 0xfc459b824b0a42 0x199c4f384d710aa 0x1e34064824d08c2))))) (q (q (q (q (w 0x30541f940eb8f2a 0x265c60a8af48497 0xfca126c6210232 0x18840908bff095e) (w 0xa34126800e851b 0x367a075c07501d6 0xa544dc85bb0aea 0x199c0fc837d044e)) (q (w 0xa364cc83ed08c2 0x3ac14687570191 0x1e243ca866700ea 0x1bbc14a835680eb) (w 0x2a4c3c640eb8216 0x1e0c27c84f30efe 0xcdc19f888a851b 0x6de0db82ce852b))) (q (q (w 0xa3603a828d0f1d 0x2082191cb091049 0x13543c643ad8df6 0x10261ff8af887bb) (w 0x105636586eb0681 0x1b0c2a483850b89 0x351a24fc56d0a56 0xa9c35f44e981a2)) (q (w 0x104c5bd42a7865e 0x14ac4b388e10716 0x32c66044138ada 0x16ee13c8d2c89fb) (w 0x1e122e3c3030f0d 0x2b446b240fd81fa 0x1a364a283f28cf7 0x2af231cc6390c75)))) (q (q (q (w 0x3f43c046bf823a 0xc1618286d28d87 0x1e1a373c9bd0f21 0x239a374c7851412) (w 0x1ba413c82af14ba 0x3f43c087850c2e 0x1e445d0878681fb 0x1e144de8a090dd3)) (q (w 0x32207ec0fd0f06 0x327c07e87991906 0x333a07ec0fd0f32 0x233c4c04723960a) (w 0x3f607e87948eaf 0xf4242ac9991755 0x10fc36dc0650db6 0x184c49c84ac915b))) (q (q (w 0x7b445a44ad85b6 0x12a20f6c855001e 0x21563c28c9d1272 0x1e1442a81130ec1) (w 0x22ee031840290ab 0x47c30b84ad151d 0x1e8c0fb87b2895b 0x12b44d3879109f2)) (q (w 0x31fc4a8861716ba 0x26f43ca8785095a 0x1940ed87f2895b 0x200a470c61712f2) (w 0x269c30b88e112f2 0x24e6019878291c3 0x205c404847d1159 0x23864d3861711c2)))))) (q (q (q (q (q (w 0x238449fc033127d 0x26f442a849d0f2a 0x1b6a256c4ad0d86 0x16ec3f988e188fa) (w 0x205a2ddc43f033e 0x1e2421f85bb11c2 0x1e5430b8b8b0f06 0x1b0c4de89a710aa)) (q (w 0x26f442a849d127e 0x272c49845bb8d86 0x207a498c2af1142 0x204421f80d511c2) (w 0x94c01c898c91c3 0x1941e88969040a 0x15443c4819f087e 0x23844d982ff060e))) (q (q (w 0x1b0c42a89a7170a 0x24c43c186170f2a 0x47c59887850b76 0x12b63c289bd095a) (w 0x16ee15182fb1485 0x25220c5c18b0f19 0x3f43c744ad895a 0xd41ce40fd895a)) (q (w 0xe7638282a6806b 0x12b62e483b70ac5 0x1e1407e8573184d 0x17262b9893681fb) (w 0x22f2166c2b30599 0x1e0a361c4d7128a 0xbd46b0485596e6 0x1e3c3328a00917b)))) (q (q (q (w 0x1ff44e1874e91c3 0x24fe52f80fc9263 0x2d143c148e191c2 0x260618389d092b7) (w 0x258a4dcc17f1a75 0x7dc3d2889b0982 0x269c4dc87af0f46 0x23824dfc8e1137e)) (q (w 0x26f43c889bf09f2 0x270e5c28798937f 0x26fe5c289bf0f31 0x27463c684f311c1) (w 0x26fe3b08787137e 0x26ca4efc3b71585 0x27da4f7c59b0c72 0x2d6c34049f793ae))) (q (q (w 0x19ba340c17d16d6 0xd0c4708a018a16 0x286e4e88637137e 0x274450d85731465) (w 0x286e279881293a3 0x5024e8c9d10f31 0x30ac3ca48bb9176 0x13c45d49d193a2)) (q (w 0x1b9c470833103b6 0x1a9c3c089d1137e 0x76e4d387610f12 0x7ba1ebc0f107ad) (w 0x10b62b1842d0136 0xcb43d085050fe9 0x201a2b1c5171446 0x317245dc7c1123a))))) (q (q (q (q (w 0x702470c495116e 0x26fe53181c18c26 0x1d3c4cd827b0409 0x25419687b90ffa) (w 0x15a44bf81ee812b 0x208c4d98826840b 0x238435389be8ad3 0x23864d38783137a)) (q (w 0x125a4cdc4911101 0x18ac17c899b122a 0x11f4361499b8c2e 0x298c00481c08d87) (w 0x1fc20e0c6a70012 0x2202498c32d1262 0x10a4216809b1b56 0x1f6435380fd05a2))) (q (q (w 0x8401289310172 0x3c07e849706c6 0x81448a40258ace 0x183c07e82d10c2e) (w 0x5841968b748173 0x158c01280b90852 0xfcc3618569024e 0x159c3c0899b0382)) (q (w 0x76c09580fd05a2 0x137426b898f0d4e 0x137c3cc85170a2a 0x2e7c1158634804b) (w 0x3c54b82b3071e 0x14ac07e82d10c2e 0x65404a40b98ada 0x76c07e829d093e)))) (q (q (q (w 0x185c2b6852b13ae 0xa7c1eb82d8812b 0x71451180950c2a 0x33bc1dd80051256) (w 0x1a2c4a280b903d6 0x15b420988dd0922 0x145428b80250a56 0x76c07e82d10c2e)) (q (w 0x137426b898f0d4e 0x258c3fe400589be 0x90c04740258ff2 0x9204ac0b70162) (w 0x1e644c780fd065a 0x1426f84c11706 0x2082002c6171076 0x143c740258ea2))) (q (q (w 0x2c401987808163 0x1a9c0ed89bd04ce 0x1e0c4d388e1000a 0x1f240fb87c6800b) (w 0xcc3dd87bd0f86 0x1a9c0ed878f093a 0x18a433289bd0a82 0x29c44b140338c2e)) (q (w 0x140406980cd1176 0x20b440a883106d2 0x1e6401284f3100e 0x26f431486650066) (w 0x76c30b893f0a82 0x144d387830d4e 0x29d43d940058b92 0x29d43ca40258f5e)))))))) (q (q (q (q (q (q (q (w 0x2c62cd8b608067 0x255205cc20b0eb9 0x1e3423e849513be 0x76c00282bb009a) (w 0x354002404d8f16 0xb62026c1db009a 0x49e15082c31302 0x1e420e0cb3b0fe1)) (q (w 0x943d541eb92c6 0x269c3c440258f16 0x81619e877e83ef 0x71c105c3870d99) (w 0x90e15080f105b2 0x1e020d2c6e10349 0x25a214ec9370af6 0x1b9c14e89b313b2))) (q (q (w 0x1407e81db0542 0x16026879903ee 0x13615085e30485 0x3f615085e30415) (w 0x1449b85730f29 0x192a0edc793000b 0x45c25541f79456 0x21743c3420b890a)) (q (w 0x1e243e58cbb0487 0x1e2c67b8158853b 0x7de0fb87f2870f 0x29d443586590f31) (w 0xc5198820871f 0x2cec2c8829d071e 0x23bc4b1438f83ee 0x258c26686fe8777)))) (q (q (q (w 0x20541ebc52709ee 0x13cc0028819053a 0xa741c78815103e 0x7dc43586591676) (w 0x26720fbc3870f22 0x68c5814387838a 0x23b4561438f8b3e 0xfbe1f787408827)) (q (w 0x10a62cd85a10029 0x10b60dc8317058d 0x2b5c086807306f1 0x33b43c1437996d6) (w 0xfbe26d83ee8923 0x1f52164c2c90f05 0x333c4b1449f8756 0x1506627851a8a2f))) (q (q (w 0xc2c4ba808b0c75 0x22e27b84ef0996 0x196a2b1c003162d 0x1a2c5cb445b88b6) (w 0x44c51b8abe8ad3 0x92612487828adb 0x177a159c2b30f05 0x26cc27e457384aa)) (q (w 0x15ee17a82ff0546 0x222c510843f153d 0x248421c83d28b93 0x27d406084a48c2b) (w 0xf2c33c8b2515ba 0x8646b68ad30792 0x15c28082550ae6 0x35b42e440c180ba))))) (q (q (q (q (w 0x30627d85010182 0x1e0a0d5c1ab0f05 0xb2c3c14219858e 0xb2e1718782858f) (w 0x1e0a171c3110f05 0xb3c3c14311862e 0x6c60d88782859f 0x1e0a157c2af0f05)) (q (w 0xac43c142c5858a 0xc5618a87828563 0x1e0a0d9c1b30f05 0x6f43c141b98372) (w 0xc5e4938782837b 0x1e0a1e5c8e70f05 0x24d43c145c9939e 0x18d646f87828c2f))) (q (q (w 0x1e0a325c9ad0f05 0x262c3c1465b93da 0x1b0e4ed87828d4f 0x1e0a370c9dd0f05) (w 0x1cc43c146e7945e 0x1cc657587828dff 0x1e0a3a0c8a10f05 0x2c1c3c14435886a)) (q (w 0x1d7655587828ea3 0x1e0a3ddca130f05 0x28143c147bd974a 0x1f1e5d187828f87) (w 0x1e0a3e4c8990f05 0x81c3c147cb97e2 0x1f664888782840f 0x1e0a41dc9250f05)))) (q (q (q (w 0x34ac3c1486b9482 0x226664d87829103 0xab2450cd430f05 0x219c3c142ad8576) (w 0xdbe15d836e90cf 0x1e0a0d4c1a90f05 0x1af43c1487f90fe 0x22ee65b87828d7b)) (q (w 0x1e0a46ecb430f05 0x2ec3c146df8dbe 0x2ae05587828177 0x1e0a46fca990f05) (w 0xe843c145e58bca 0x221e15d88868743 0x1e0a470ca290f05 0xe243c148919122))) (q (q (w 0x1cee39d87828713 0x1e0a0e1c2bb0385 0x31c3c1431d863a 0x234e15d88d2818f) (w 0x1e0a473cc5d0f05 0xc643c148ed943e 0x24465d387828633 0x1e0a166c2cd0f05)) (q (w 0x4d43c141b7836e 0x24565308782826b 0x1e0a15dc2bb117d 0x2cac3c145b58b6a) (w 0x24964df8782917f 0x2062216c42d0f05 0x1f123c1c81d000a 0x1a7445e47c58a4e)))))) (q (q (q (q (q (w 0x20762cd8cd11a52 0xa5628384ff0529 0xf42493caef1039 0x1b42495c41d083e) (w 0x1a8c07f83330672 0x193a07fc0070cfe 0x2c8a199c5d70c46 0x357456a46a38cca)) (q (w 0x35b431e8cd10bba 0x13fc28386e49263 0x1e0c00188248dcb 0x53625d814c8f07) (w 0xfc39d860f1779 0xfe4e683df07ce 0xc1225dc6e10a95 0x349c134430585fa))) (q (q (w 0x24c2134c59b0b46 0x1bf43e2473b8b36 0x13fc585859d0dc6 0x8143c247c58a0e) (w 0xfcc2578117126b 0x226c26e824d09ae 0x20dc4b1883e849b 0x2ad43f749379086)) (q (w 0x1eaa49fc7e70fd6 0x166c3ca498b867a 0x1f14422498f9616 0x24fc4c5898f0f66) (w 0xd8c63183c5093a 0x21e449b847d092e 0x318c24b8381001e 0xfcc4a289170c42)))) (q (q (q (w 0x135c26f84c108fa 0x1f16126889b09ba 0x3c43c833d0f59 0x9343f484970702) (w 0x11f448b8621128a 0xcf4533879a926f 0xec51c87851316 0x1f14604824d0246)) (q (w 0x245c31083ab095e 0x2b2a01dc93708fa 0xee126803b10f2 0x93401d8bd31595) (w 0x226c26b84dd07e6 0x118433387cc8077 0x31e41c4808c8247 0xa437081890622))) (q (q (w 0x2d0403c8383059e 0x183410c4079837a 0x23654a865d13a6 0x29c32181f9028d) (w 0x20aa126c49d0df6 0xe2640f87b3138e 0x1fcc3d0843d028d 0x61c29d414783f2)) (q (w 0x1f843cf87dd09be 0x51e1c4878f028e 0x51e0a3824d0f31 0x7e432f86871699) (w 0x13c40282ac849b 0x1f0408f87310406 0x93441087a90fca 0x3dc1ab424d8006))))) (q (q (q (q (w 0x188408f88f5051e 0x20843d487e51432 0x26bc4f987de8a77 0xa6414b87eb0e9a) (w 0x197c3438a1906ba 0xc126853b03f2 0x12aa126c1470f32 0x188429dc11f1352)) (q (w 0x1e843ee8ac90f37 0x95c0a38487049a 0xcbc19f833b04aa 0x97c563414784a2) (w 0x9462f582c6849b 0x1f0655f81131221 0xb623e2c19f1109 0x36ba07ac1cd01ea))) (q (q (w 0x16042a34937832e 0x125a1bdc37b0b66 0x10042d545b38c0a 0x24fe13c8cc48b57) (w 0xb1a4c5c57316dd 0x1204531498f853e 0x5be0b785129337 0x177a4cec6631391)) (q (w 0x19242e249a784d6 0x357c0cf85aa9353 0x10222d5c223197e 0x35429c88b10196) (w 0x61c1d044098a4e 0x153412780288743 0x2ab43f140298376 0x253a0ddc0a70646)))) (q (q (q (w 0x284420424f962a 0x1f8c3f487ef197e 0x139a127c47d049e 0x93c06f8139031a) (w 0x11fc2e2854d032a 0x4e630780290982 0x20a2127c0a70f19 0x4e4395824f1066)) (q (w 0x11f41c987810f2a 0xf841d7800f17de 0x16142c0856f07da 0x2fcc4248dcb07ce) (w 0xcb43ff413986fe 0x6ec3df472b8fda 0x60453c872b014e 0x8840a080df13f2))) (q (q (w 0x3c5f783930272 0xf9c2c2856f075e 0x21246e5837f07c2 0x158a09cc47d17e6) (w 0x6ee3df87b911a2 0xb0c42185fb0aa9 0x17142a681950c7e 0x75c2d74221814e)) (q (w 0x17ec2ee832f07f6 0x9e431f8c03064e 0x209441387f50aaa 0x7a20ebc52d0442) (w 0x13040eb878d014e 0x16043cb84c10376 0xa45f783ed0726 0x15bc1d7800f0c1e))))))) (q (q (q (q (q (q (w 0xdfc1f083e70b0a 0x11f45f988491b96 0x29e405387b08377 0x6ec402878d1a06) (w 0xf9c2c2847d0272 0xf841d7800f17de 0x4e61bf8bf31092 0x6f405589a90431)) (q (w 0x3c5f780290272 0x183c30983ed075e 0x21241f3858107c2 0x4f2014c37f17e6) (w 0x11f401483c30092 0xdfc1f083e70ade 0x253a014cbf31092 0x139a055c1cf01f2))) (q (q (w 0x11fc0148c4f080e 0xdfc17740f997de 0x2fcc424847f0c1e 0x23a417441398052) (w 0x126a0ddc60f07c6 0x147c3aa41d792aa 0x1e5c05387bf104e 0x16040eb845108fa)) (q (w 0xdfc07c81bb0b0a 0x11fc014842f1092 0xa65de813917e6 0x1e3c3b08cf30e89) (w 0x1194230842f0052 0x13042c0837f07be 0x4e623f8bbc81f3 0x29e41e184b909ce)))) (q (q (q (w 0x142c07c849d014e 0x6ec631878c8377 0x234c5de41bb8f1e 0x7a65f9800e83af) (w 0x7a41bf807b03ad 0x6ee2c081bb0e5e 0x1e5a0ebc03b0f1d 0x16cc6b941bb8376)) (q (w 0x17ba110c37f0cc2 0x88453c85b10caa 0x1e741e183db084e 0x3e463181bb000a) (w 0x139a07cc58106fe 0x183c038837b0e5e 0x120c5de8c170576 0x16041bf80f90012))) (q (q (w 0x296a07cc37f0936 0x8420ddc3f3089e 0x21620ddc1bb08b2 0x7a2108c8dd0c1e) (w 0x3e4108837f0376 0x331a07cc1390b02 0x1b14498413981e2 0x7a601886828377)) (q (w 0x131411a83270d2d 0x5d4197834d099a 0x846181863f166a 0xea2110c8ef0c7d) (w 0x10dc1e642358dfa 0x2c3417442bb86ca 0xba630584a70a32 0x4c433f8d011945))))) (q (q (q (q (w 0x2c4c1e984750026 0x1641b284371942 0x22c31d839f0476 0x13bc27b84cb12ea) (w 0xbbe3108ae08117 0xdee27f850707d5 0x11d401880d71a3d 0x251c15d8a4f0752)) (q (w 0x8d21d7c43f06ca 0x8ec29e42358dc6 0x1bf428683a88787 0x13242d686e3063e) (w 0xcf46c0431f89ee 0x129a1edc65f0a16 0xf7e32686010c16 0x101e32f84571171))) (q (q (w 0xf84041821306b1 0x16f41b88391001a 0x30dc32f8c2f0c92 0xec1d9844d0756) (w 0xe46005840c8427 0xf92206cccd0dbd 0x103404183e10a7e 0x84c0068485122e)) (q (w 0x16f43e6839106e2 0xecc1d5844d095e 0x4ac32f82d1080e 0x2a52006c03b07b6) (w 0xeac1ef8083999a 0x3401d83db0cbe 0x138404186528427 0xec00682130766)))) (q (q (q (w 0x3606483db0cbe 0x197c00684df185d 0x84e59b89e88107 0x197c1f78c4f0a31) (w 0x20c1098ba909be 0x3600684df0cbe 0x11f464f81290f19 0x322041c4df092a)) (q (w 0x1d84041c0830696 0x4a406a815e8253 0x3334107876e8253 0xdc62118ca48427) (w 0x182c300894505d1 0x194c29783f285d3 0xba40948a950cbe 0x197c06181290f92))) (q (q (w 0xacc54a82c885d3 0xb221d9c1290757 0xecc00783b90bd6 0x13841f98129152a) (w 0xece32f80c305d2 0x16521dcc1b1059d 0x17d42f985b1112a 0x12a448d83b7122a)) (q (w 0xfcc22983b30722 0x20c54a800d05a2 0x197c06181291326 0xfca1c8c2e909c2) (w 0x30c1c881871362 0xe4617484e10cbe 0x86455b81bd0f21 0xda43ba43b38f12)))))) (q (q (q (w 0x1d0c1edc3d30c9e 0xecc1efc76d0ef2 0x12a408b800f11b2 0x10bc21087810bd6) (w 0x61c3e68bd50352 0x57c0948993152a 0xfcc2de800d0106 0xba427080c30722)) (q (w 0x6b41ef41a98cbe 0x10bc21084a901be 0x28541ed41ad91b2 0x23643b687790e86) (w 0x4cc074877e8767 0x14840b288d90766 0x20c0068781035a 0xfcc2de899302be))) (q (q (w 0xba427080c30722 0x1d120d6c1a90cbe 0x1dfc3c480e9170e 0x22fc5d6877481d3) (w 0x6a40d680e90eda 0x130427083f30b7a 0x2a5432f80c305d2 0x34041815f0252)) (w 0x7404d822c801b 0x1a3c3c9401d87da 0x121c00680c88107 0xd82be)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,2040039),(3,220453289377796),(6,139103321989175),(8,558512881160347732),(10,97926681115946059326627910),(14,62871780409773532097282193),(17,125355601207437),(18,76171182099814292468277278),(20,125908377215129),(25,1080932636824445013),(26,138847336004556071919163742092154506379268),(29,123709488275657),(31,70126147105815334437290036),(32,62266431939147742015832208),(37,936859236566360199),(38,37782141857665005685907481),(44,33853944789827131569438764),(47,277329702366310821784260517913),(51,222105711337516),(55,88521356869648),(58,1013416031312281672),(60,8449514115397216935988),(63,905310946544763025),(65,8485831066918513311769),(69,309518863544773970820596310062),(70,9335137994714264141876),(72,391858251249393671),(74,62871669612198455084646532),(76,932333094467453073),(78,62126501003309),(79,1013423726283399303),(80,68725651185709),(81,360328106927726617),(83,139102516093015),(85,3800421122591875735583),(86,490947890223923237),(87,53199193144132843315757192),(88,4612194980717127925777),(90,824249998186831942),(92,8855337954478413062225),(93,4685749185468232741331510697033750),(95,563000535251583022),(96,309519165185860993329194672137),(98,8523427206779434082451),(99,127008962437172),(100,1753300),(108,418877101442629640),(109,378315564046663684),(112,1787946096174227460),(117,596756921522926027134102397081),(119,56630687506439),(121,1787976884513071108),(122,247725470047789063),(123,106113677393950),(124,132506520821961),(125,391843407506776071),(126,37781071932996831668412441),(127,212942311110526685956890738692),(132,819738700769837109),(145,1085491218744877215),(146,1085491218207735860),(147,309501634506904309066553769988),(148,139103321989173),(154,7859002109165579575348),(156,463918594066292761),(159,6715078761425551040537),(161,7748474781955536371859),(162,609131486839204220631032995848),(163,68177841881135),(166,121508518412443),(171,139102583201876),(172,1753173),(173,1080969473349263401),(174,986376289995899027),(180,86865780940825),(183,436899746759057439),(187,436884902009708561),(188,869283249036984407),(197,16980295893),(200,3726571094802340061209),(208,106113677860894),(210,30226466282644251840389124),(213,95119098552372),(216,92919806599220),(217,125905424130100),(219,103365703934004),(220,125905692565556),(221,4612194974668538986542),(222,125905155432500),(223,100612226867273),(224,1121506265894813760),(225,574473094121338893473657421877),(233,139103322153046),(234,56629748228103),(235,118211795820640),(236,88859811125191751070040070),(237,2039910),(241,79171347292193),(244,1842011281465352196),(245,125352715100252),(246,8523364136589078970500),(249,1035927981531652233),(251,9187433422340619829312),(252,139103321989303),(254,378340305340129286),(258,1294391),(259,8265100717856723771444),(260,8523364151435908800665),(261,135254359924883),(262,1139543209829433520),(263,10201243701),(264,563003284097769497),(265,14228324405),(268,103366039732276),(272,37782068160763452509765676),(274,247720521641435143),(276,69822587372734632657363089),(282,252566972018359216770139103300),(286,1085491218744877216),(287,3763586205429203845164),(289,1573046),(290,3800421132487614603289),(291,391835709717291015),(292,136901479809076),(293,1108003719659225238),(294,8855477612803018834121),(295,139102583955577),(296,118210788884532),(301,131957436039345),(303,8855513641600037798089),(304,1085494519158989007),(307,1835095),(308,309519165997400627436425879556),(310,8560226109437932355718),(312,84122706640926),(314,218256615088134),(315,1463717709329129476),(318,74357498236005664011919492),(320,18610672678221916912980718385530798089),(324,17531453724441157293981700),(325,106115355779217),(326,869295340913229876),(329,69822587372734632724447377),(330,5100634143),(333,9445818439364976566417),(334,136904298537032),(338,53881908666387),(339,1819489987142688800),(341,824246153117745284),(342,1008889885857849397),(343,12282388532),(344,12550823988),(345,12013690932),(349,436895898267099206),(350,74357830281905344559308966),(354,103915862663220),(355,11946721332),(356,12617924660),(357,135252212367412),(358,103365100068916),(359,12617809972),(365,12282282134),(368,118209782268051),(369,106115557187636),(370,8302021238599640670361),(373,77379554481075716663017502),(374,12282044551),(375,118209782210663),(376,8264852992934283845665),(377,128108608659496),(378,68727060471853),(386,1842040971433844782),(388,79169199546393),(389,68724644716614),(390,4575080794195117850668),(391,4575067281746565644332),(392,106115557072948),(394,139100906020916),(395,103366375276596),(396,9445872508949119631412),(398,1139536611752910900),(399,168798665233490025147340642506701896450092),(401,1139537163924217958),(402,72846340961463739788607638),(405,53198639737299335484866695),(409,8449153783441192722449),(419,391853303446970375),(421,1139534415212847257),(432,463901001746030617),(438,2751774725),(439,1080947480969519157),(440,9076843046387410673871),(441,109412614987874),(442,1157557610485874752),(444,9187446928740785004689),(445,27381039135),(446,77380550582729451834278038),(451,11208024165),(452,9297717506788045537310),(455,508963389520125997),(458,14942268071505056833607),(462,27203708975713964486107168),(464,1085491218207727668),(465,77380144848943670346965168),(468,98531217821736868141146180),(469,139101174128692),(470,1139533865389334624),(471,2292164854300277323966408794120245),(474,2398315446753523138568),(476,103365435498548),(477,309519165702374333741468598316),(478,8560329705974398378119),(481,55529901105197),(483,88520954478622),(485,12282265652),(490,16980386006),(491,37783101291044113534861384),(494,16980295801),(501,224306412503116),(508,136905372795105),(513,88520953937936),(514,1044961022799651021),(516,31133566421667903223046150),(517,4868332964281059952614886513688712),(520,116561655931021),(521,9445854485755993956512),(522,2361444479903111413790),(523,4787225613019065034864830428250252),(525,62129655373895),(530,2292135137996457148764911801876486),(532,802222928558244474498941788230),(534,1031430429486719028),(536,53331616145476),(538,959377232824000564),(542,118211795673247),(546,8412363878087015538769),(547,463918595274367001),(548,968389382095954055),(557,139104395993293),(558,9076811512392784724113),(564,131957436063918),(565,1040449723704950919),(566,594281344819589377503037358216),(568,136905372737705),(573,14351972260597132320786),(584,959370085461598260),(585,56630687899703),(591,968387732828315801),(596,14430027926),(598,8892375605649576943782),(599,118211393167510),(601,8389353532),(605,1044961020786016308),(606,1139543212245393585),(617,2662693),(618,16979533911),(620,968358042658816132),(625,563005484866117705),(626,138553499295956),(628,3320765255823653019654),(629,33853944789819433645621292),(632,15053106176229332672544),(638,247606143699950350403966803974),(641,125359358771287),(644,3542180233402932363294),(651,309519165702423879936184533068),(657,9445818456958840709280),(660,213861857525859),(664,436889300592959505),(669,135254360121503),(672,1013430877068796064),(673,1049455825260183717),(674,118208238657668),(686,47832446869511),(687,74357793388417197140459718),(691,125358621393043),(692,72846488535441621319852238),(694,14429905049),(696,116558836457556),(697,7583957039),(700,5302198340),(701,37783101092859337825787910),(709,1139547611097391305),(722,139104933036128),(725,110016861775403971802210345),(730,1085494519158644788),(731,17593863946245),(732,562985690569449504),(733,454899300452180009),(737,4612077873380773568558),(739,105561505374261),(740,103363288014900),(741,9334921798841399500947),(745,574474001627504458328219648134),(748,6571810230749138735093132105924657),(753,562979093835259945),(754,1044961021926613044),(755,3800484196624749502471),(757,14430027955),(778,563012080996261896),(779,11946795060),(787,1121531563320606913),(792,3542193746401441775692),(793,9076816018191838306482),(794,139100905914420),(796,64379912066941720128299049),(800,1819522976518250549),(801,117661972742198),(805,801728704870916148),(807,74962256284648831390654481),(808,62129185759309),(811,1139547610292166869),(813,125906027847732),(823,9298280541413258748096),(825,213856219611140),(826,14351814601070975533060),(827,216055242866692),(828,218254266122244),(829,4169401051608017969184),(830,213858904293420),(831,222652312633348),(832,10671562897),(833,224851335888900),(834,136905372737719),(835,7121262956101197283358),(836,123705863905344),(837,1031444175731146949),(838,1040451375120138444),(839,3800358072196287201305),(840,328798509677707281),(841,1764713253186938012756388855562244),(842,25389656068923175989297158),(844,3252501),(845,869283245211238424),(846,7584186415),(847,1294423),(848,3252503),(849,9187586560124872368321),(850,1153060608666992819),(851,1153027618217533492),(852,139104395993301),(855,3318049),(856,3350817),(858,87971601784964),(859,3252517),(860,106113677860960),(862,16577232948),(863,1040449725516734599),(865,124807187562548),(866,37783101318059662709833774),(867,1031441426817859781),(868,110511657312409),(869,216057927548972),(870,217707194990636),(871,114912320364612),(872,222105241501740),(873,224854020571180),(876,7583948848),(877,74356870952051296463822873),(880,15235055668),(881,216060075294796),(882,37783101259510668933562399),(883,7896012694752540540980),(884,1026926276546273333),(886,136905372475575),(887,127005875339414),(889,222105040175148),(890,3252549),(891,3318085),(893,1139533859148005463),(895,1026918582850756660),(896,3318087),(898,222657145061452),(899,1801487135586017298),(900,217709342736460),(901,218259904036963),(902,224307217989731),(903,216060880781411),(905,116004651442244),(906,3318097),(907,127008023158985),(908,222108194734179),(909,167681563672652),(911,360328106927661061),(912,3318109),(913,30528919139015787901730852),(914,3320756245875954925612),(915,454900949786730537),(916,959377234770149510),(918,76473450461726246140805320),(920,118209782136884),(922,8892362091551219982469),(925,8389533797),(926,62129655259183),(927,1121522216397709481),(928,12617965620),(932,62129655095333),(933,562985691106394148),(936,106115556671540),(939,7858875980883054469161),(940,1139543212379906212),(942,1153027618150424628),(943,1108003719121936531),(946,4021822604766240997454),(947,218258762801158),(961,1035945576267448422),(973,14429905055),(979,1035942826683719814),(984,136350046027863),(986,34155106171427332789960720),(987,68727060734029),(989,136901479686196),(990,8117526774614171107380),(992,118209782161460),(993,8117526769665697972276),(994,3726656680789191073833),(995,108314512900148),(997,968358592548855860),(999,140752589529248),(1000,122407281429725955374882841),(1001,968374537145335967),(1002,118210788843673),(1003,222656809082886),(1004,4612140932572992053300),(1005,4612194980716859793444),(1038,4612194980716322848821),(1052,623997044545875231447554105545),(1053,959376683135295540),(1059,905307647540011142),(1060,110511187443849),(1061,463909248217432086),(1062,68725651234869),(1063,76171182117838041390915780),(1064,436889297707253777),(1065,3800421132488487018521),(1066,9482513769126442344500),(1067,87421443301508),(1068,117112082866309),(1069,1157562001754161216),(1070,1491009),(1071,869282149525799048),(1072,6913040454),(1073,110512261300377),(1074,869283249036984350),(1075,8449514115398290702388),(1076,30829748429675369062522886),(1077,100616656429108),(1078,454910297179234340),(1079,8596867351469420511256),(1080,30239724216356),(1081,1040457422434017446),(1082,216057591832582),(1083,127008022716548),(1084,118210990170247),(1085,136905372737737),(1086,1112516666678870180),(1087,16577429556),(1088,135802303840308),(1089,123709353992393),(1090,454914145604149284),(1091,1139537709519003701),(1092,9445872508951536042172),(1093,3320765255823988736044),(1094,17181909207),(1095,17181909175),(1096,12617670708),(1097,136905708085417),(1099,968384434159108228),(1100,125906363392052),(1101,14765711573),(1102,905329638242435217),(1103,31131979875570177766735876),(1104,4612140935321771122740),(1105,1044947826982305928),(1106,1294401),(1107,13355507750),(1108,563012082607071305),(1109,563003284903239712),(1110,609131486839352852615627350041),(1111,8892375584755768656008),(1113,633901768398830479986183807017),(1114,116010759012502),(1115,120960574595205),(1117,16980074548),(1118,309519165960651268772747190318),(1120,118207768879236),(1121,968374537145335958),(1122,9076694401208206639236),(1123,100615582834820),(1124,37480869822623608904204364),(1125,14647097623035779424273),(1126,1121531563320582337),(1127,14832083004),(1128,68725651284021),(1130,117112150016204),(1131,118211795525765),(1133,83569393803297),(1134,8560320698774203703348),(1135,9076622271586358206472),(1136,8855504620655411175476),(1137,32989040255012),(1138,1035927981732978822),(1139,14161313844),(1140,9335097462319832735945),(1141,463926291520200745),(1142,117107183362100),(1143,37782363340203724858834988),(1144,8560226109437798129797),(1145,454892702644117542),(1146,1107986125325435030),(1147,968374536339767428),(1148,118210990178457),(1149,8855464076159572877366),(1150,508960090381426720),(1151,360328107062009881),(1152,4169401049959085973529),(1153,68727060570157),(1154,14631419981),(1155,118211795820677),(1156,27203967239142594794635270),(1157,15906611325),(1158,563003285440045109),(1159,2089338270595290063989420543066116),(1160,116010758881332),(1161,136905708314793),(1162,1139543209829343284),(1163,1108003719927685321),(1164,14429773959),(1166,328801260268757017),(1167,8412616117598292582454),(1168,8389238853),(1169,609136625549358428175966994566),(1170,8412674674294623600692),(1171,563012082606972981),(1172,328789163828887577),(1173,5302198280),(1174,4169401049959085973511),(1175,8523296573793340145704),(1176,8389533804),(1177,9335137994714801250492),(1178,1491102),(1179,490921499461754888),(1180,8412152194057900466201),(1181,1139547611097530583),(1182,105559626096665),(1183,508960089106292777),(1184,900799097895395409),(1185,4575080794195117875246),(1186,127008023134415),(1188,1753185),(1189,328793011515498503),(1190,869298093987979409),(1191,30240126844950),(1192,116558836539476),(1193,14295908445),(1194,139103053717710),(1195,139102516822222),(1196,120960574341252),(1197,968391030490578996),(1198,8560320698775009263749),(1199,108312969494662),(1200,328785314934104086),(1201,68727060865116),(1202,15101288661),(1203,125908847075461),(1204,3726571094801937383449),(1205,9224480046622218576019),(1206,131945757810729),(1207,1294433),(1208,118204412649513),(1209,1108003719927292057),(1210,68725986992188),(1211,116556621946973),(1212,135254360367254),(1213,100615582384215),(1214,123709756727509),(1215,138551351550127),(1216,309503447969474753250602401796),(1217,15905726512),(1218,1044961022799282285),(1219,14430150852),(1220,56630687875094),(1221,37783101318063511134912570),(1222,30829748465705265861550086),(1223,11006279731),(1224,139104932864084),(1225,136904298913985),(1226,127008291610825),(1227,118210789040275),(1228,118209782145156),(1229,1026937826451808388),(1230,136905372475561),(1231,1107994922022486151),(1232,626464460962995461239009255583),(1233,508960090381033489),(1234,224855832338438),(1235,62127776063529),(1237,56629546901545),(1241,68727060865084),(1242,563012082606833700),(1243,138549069316183),(1244,118210453299353),(1245,14295793757),(1248,59927746158624),(1249,136903627645052),(1250,8560329707622524969126),(1253,127005875388591),(1254,14295793811),(1258,463918595878494230),(1264,8892371100950437871782),(1265,5030631862141673035567899817091089),(1266,11953940565911451246596),(1267,1085491218744877209),(1269,56630687899686),(1271,7858875987482875699241),(1272,8301899624913335484446),(1273,62127306309649),(1274,30831298154356837540528178),(1275,74357498236005668173193351),(1277,68723168157741),(1278,30225285519868054475153412),(1279,2029380561430772858886),(1280,9298280541412654579809),(1281,3800484190580187258921),(1283,62870636590030026458628232),(1284,136904298733751),(1285,8855391997672062066729),(1286,8892371098750474584199),(1287,14429528199),(1288,1153045212618424479),(1291,139103322153170),(1292,139101174472878),(1293,117661972045908),(1294,136905372770529),(1296,2535581003922877761965156278419502),(1298,936859236566106183),(1299,139104932602039),(1302,9298185943824139460677),(1304,140754200363223),(1305,16712007895),(1306,1153027620096696465),(1307,14161469590),(1309,132505782591689),(1310,14647106647829904506884),(1311,125909182619853),(1313,454896551270432809),(1314,77380144799406823359217824),(1315,1153054010859233440),(1316,4169401060404647960601),(1317,508942496047636512),(1318,3136320334185749331972),(1319,508960089106317320),(1320,118211661054084),(1321,139100905013300),(1322,508960090381459488),(1323,70126110207819738898301060),(1324,9445602248436692688997),(1327,1572919),(1329,1026937827123331204),(1330,1787959290313760772),(1331,56631627276329),(1332,1837530776884428881),(1333,9187564039926906609817),(1334,1121531563320287401),(1335,88255274414892394825711620),(1337,33538796060716),(1338,563012082607071317),(1339,436889300593090577),(1340,138553499295951),(1341,26575904844),(1342,53332421550148),(1343,37480722248671019093557292),(1344,9445872508951535780027),(1345,62129655521353),(1346,25993897505195122300600324),(1347,17594266624008),(1348,15089819488501457166344),(1349,138549069316193),(1350,463924641380319239),(1352,126454441230433),(1354,139101174472756),(1357,869298094659076241),(1358,968361341193601156),(1360,2089231806845254059076751080964100),(1361,378330957209452548),(1362,13221855373),(1363,4575211414528975290444),(1364,558497486722416716),(1367,968389381894627487),(1368,563005483926495240),(1369,118210855485512),(1370,563012082741321796),(1371,3726625152843020312601),(1372,3209981195944777261074),(1373,1787969185918369801),(1376,1153027620096835617),(1377,136903627808966),(1378,119989577323913041765015622),(1379,1071983720276877513),(1380,117661972824128),(1382,2361457992901419450412),(1383,14430150749),(1384,27179884620),(1385,68727060865072),(1387,968380033428299912),(1388,3579010654109580845060),(1389,33853465129440271045066768),(1391,139101174423604),(1393,106115557081140),(1394,33852284393686771224117264),(1395,120960709206212),(1396,117106310848599),(1398,33852284380175972341948432),(1399,68726255427661),(1400,127008023134409),(1401,14765711444),(1403,14429167700),(1406,109964048269367),(1408,2662705),(1409,59380540940324),(1410,55531578957860),(1413,59380540940356),(1415,58035007166108944424239156),(1416,562985691106377760),(1417,436895898267099168),(1418,126447528517671),(1420,12684599388),(1421,7822068058931142991945),(1422,1837521980522930254),(1423,14429634631),(1424,14428987415),(1425,1153058410315161801),(1426,6912786479),(1427,1108003719927218247),(1428,97926681115942210632744964),(1430,1044949476249747589),(1431,70126110207823587592184006),(1432,125354929586273),(1433,100066162122806),(1434,68726725025845),(1435,1031448024424554697),(1437,136902150586440),(1438,3579051198604076458009),(1439,139104933036257),(1440,110511657263237),(1443,139104932864183),(1444,139103322153156),(1445,9445872513900143747292),(1447,139104395731104),(1448,118209782218905),(1449,14832607357),(1450,1107986125593714823),(1451,8560302679977648242821),(1452,968384432145899667),(1453,87971199066245),(1455,139104933036273),(1457,136905708314825),(1458,90719508308102),(1459,135254359851155),(1460,136903627292819),(1462,56631426146377),(1463,37783101318063511000530990),(1464,10738671751),(1467,1085497268072390820),(1468,1153058410315260133),(1470,100615985488004),(1471,1108003720128938134),(1472,9076834012796655354024),(1474,139104932782273),(1475,328779816906178577),(1476,126457260597391),(1478,508946894630887441),(1480,3099287214106366590982),(1482,824246703410561159),(1483,1085497268072390852),(1484,968391031162069127),(1485,1153054010859135136),(1486,391858252256043033),(1488,563012082606809141),(1495,1040449725516685447),(1496,8781695141208057897161),(1497,8043649699386536173714),(1500,106113543643286),(1501,110512261243030),(1503,8707908163812835532964),(1505,123708011389078),(1506,136903627784342),(1507,74357793388417197140197542),(1509,136904768757953),(1510,53881573138485),(1512,135254360342663),(1513,118211392774279),(1515,136903627808903),(1516,9076838533990616129671),(1517,9335137996365948010660),(1520,1139528917520589001),(1521,9076766473647597731975),(1523,16846086279),(1527,125908847075529),(1532,1153045213625196697),(1534,1135039063399170237),(1535,135254628819079),(1536,5192923329041194570895914067009712),(1537,62127776210985),(1538,1040449724912705683),(1542,9187514494833447780552),(1545,1031445275377049801),(1546,135254628819094),(1548,8892375602350102446216),(1550,905324141154082951),(1555,16712007863),(1556,118211795673241),(1558,136904567234743),(1560,84122706968609),(1566,127005875388582),(1567,405366852517634092),(1570,224307687694414),(1571,405366852517552172),(1572,136904567234614),(1573,711647912471830561),(1574,224855832567814),(1575,123709689569481),(1576,37781809825277778455576582),(1578,563000534513369133),(1581,139103322169557),(1584,1153027620096696473),(1585,125908511531209),(1587,27204004159657838140555282),(1588,1153045212618424473),(1590,869298093987979417),(1593,761196308224721031),(1594,328789163828887559),(1597,92919471218821),(1598,100066162040886),(1599,136903627808918),(1601,139104932864215),(1602,1837524729771737138),(1603,463893304023654407),(1604,1139547611433148585),(1606,47833453633555),(1607,463918595274121235),(1608,761192459464155268),(1609,56631426211913),(1610,56631627538505),(1611,454896551404675113),(1614,118209782268054),(1615,139104932864213),(1619,118208238657683),(1620,123708011389064),(1621,292756517445353489),(1622,391854952915779628),(1624,124809335447748),(1625,123155906297943),(1626,139104932995287),(1628,30829305680793252013326340),(1630,139104932864054),(1631,68723436593188),(1634,62128917127216),(1635,56628540153878),(1636,1153060608667254963),(1638,14227513369),(1639,3542193746401240399948),(1640,7584186447),(1641,123705729687684),(1644,1736791),(1645,463901001544704022),(1647,1013430876330262673),(1648,463901001746030614),(1651,124807187751066),(1652,14161469606),(1653,454892702644117512),(1659,136904567349449),(1660,118207567159334),(1662,463901001410486280),(1663,13355507813),(1665,1013420430030217349),(1667,103912238358629),(1670,968374535937269896),(1672,62127776047141),(1676,1842007985816510510),(1678,436890946504802308),(1680,14942295063412919697424),(1681,3800484189480675614761),(1686,328789163828871193),(1688,3800421122591875735577),(1689,486445391383273513),(1690,4612194981816908029993),(1691,743134073912107033),(1693,118208238706841),(1694,123709487833241),(1696,255033179546553315131432206361),(1698,88255311515560969450618884),(1703,123158187925568),(1704,68726255263789),(1705,436891499951816712),(1706,3726683708984293662752),(1707,360328106927792153),(1708,26391433519112),(1710,8389492827),(1711,68726724976693),(1714,1819516376227160096),(1715,7583957037),(1717,391843405828792327),(1718,8389533773),(1719,27112513580),(1720,711652309847171095),(1723,127008023158934),(1725,6913015855),(1726,508950742452011053),(1730,47834259382294),(1732,123314603001751481291939888),(1733,123616465476733266517180420),(1739,26391433519140),(1741,68726255222829),(1744,851278742642139177),(1747,3221561349),(1748,1013398437112299536),(1750,1044961022799544429),(1754,14905478154053365456928),(1755,141304224686144),(1758,158880638222340),(1760,1783494178157273166),(1761,123707340349593),(1762,53881573171255),(1767,224853684854790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695858 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244204dcc9f0191 0xf2c24a88b7118e 0x34433f82a68187 0x7d431189e281d3) (w 0x6a61978cac82bf 0x6b64818d6d064e 0xba63848adb1589 0x18fa1c8cd511add)) (q (w 0x4c0f443b392a6 0x19d20f4c3d3079a 0x27ec37943db81c6 0x25dc3cc43df8676) (w 0xfbe01b8a8487cb 0xd7a074cc8701d1 0x1f8a145c28b0306 0x19ea1afc00d03f2))) (q (q (w 0x2182203c5df0876 0x5343e5440d874a 0x226c3e3800f05c6 0x4f20a6c9b9130e) (w 0x1e0221dc111141e 0xcf43c2421f843e 0x2d444dc8934889b 0x113e3c6878f031a)) (q (w 0x532228c1b30f01 0x25dc31f414d91da 0x53400785c905f2 0x6820a6cca7141e) (w 0x5360a6845789f2 0x1e3222cc4f90e8d 0xb3a0a6c44f029a 0xacc16344659632)))) (q (q (q (w 0x1e34089813c88eb 0x6de18881b688ff 0x41c128895f07c1 0xe4c289842f0222) (w 0x2b5c54881cf1096 0x1e045a0816501be 0x205a128c90712ee 0x2c63a98a0b0162)) (q (w 0x2c453a84450a25 0x1e12058c7810f2a 0x1e340a6847f04a2 0x444083800f089e) (w 0x174c37042518f1a 0x11161d8861d1246 0x62422285750161 0x1e45a0897702ca))) (q (q (w 0x444128800f120e 0x113c0a6847f020e 0x225c25440798f1a 0x53403c813c8163) (w 0x256c4a98b1880f3 0x144a128c47d0876 0x11160b281891636 0x111409b810d12a1)) (q (w 0x18dc128880307ca 0x2cc40de846484a3 0x111626588a1001e 0x111423fc4f90f45) (w 0x4dc08681070222 0x250405c444584a2 0x1164220847e8173 0x5940bf81890a26))))) (q (q (q (q (w 0x1e412884cb088a 0x1e6227878d029a 0x1e241b48a770e89 0x53622787810f22) (w 0x1e243a2815f0f29 0x113c05c814d0f02 0x197448a8358829b 0x1e43cc8a95029a)) (q (w 0x57e32e8318829b 0x2a6a128c1bd059d 0x5340c48a951176 0x256a0a6c0790f32) (w 0x1e3454a878b0876 0x23e203cc0790f32 0x113c03c814d08ae 0x2e428940798f1a))) (q (q (w 0x6c444b8a568173 0x2042c788af10ce 0x1f643c8414d96b2 0x81c4bb84648633) (w 0x10ee227850b00f2 0x31b43c4831912a1 0x6cc4bb863f05f2 0x81c0a682990876)) (q (w 0x113c03c878d0a16 0x113c22b815f0f32 0x3c0888c72829b 0x57e1d58a950772) (w 0x6ce285820707ca 0xc661dc84d91775 0xc620d9c4570365 0x2e218cc3ab152a)))) (q (q (q (w 0xc640d981650312 0x31844b740b982be 0x19a40d9863f05f2 0x2e43cc86230a16) (w 0x113c3c68079029a 0x141eb880a80f3 0x9205cc80f1012 0x81c31b84f91372)) (q (w 0x963c6844f0a16 0x1e5c0a6c6191225 0x963c68079004a 0x943cc8b850f2d) (w 0x29b2012c78d00f2 0x1e3401287970c32 0x1e43cb402580f2 0x57e15882f680f3))) (q (q (w 0x114131842d0459 0x17445d9861302be 0x2f4448c8be70952 0x1430c8bd317fe) (w 0x2244007811106aa 0x11644683530cc6 0x44402280b10b25 0x15141a98891001e)) (q (w 0x223433180051466 0x17ac25f8416808b 0x164c2e080230292 0xb3c30686130562) (w 0x1451982c904a2 0x13944dc81b70016 0x198c5c28855130e 0xf042f5400b911a)))))) (q (q (q (q (q (w 0xb142a685c507da 0x23e432585930c22 0x6dc42a800b06a6 0x28cc33180450012) (w 0x1e40028b85111a 0x113c285878d004a 0x1e02012c4f30017 0x943c740459226)) (q (w 0x4ec37382c8804b 0x634005849d16e2 0x33640054079804a 0x2dc45b281408163) (w 0x57e13d89f28293 0x5fc16482b30291 0x2c203cc2cf00f2 0x2dc4681800f086a))) (q (q (w 0x1a9a058c18d10c6 0x2dc40434149831a 0x3240c68ca911da 0x12740588149010f) (w 0x127404341498016 0xfca043c0b10016 0x256451f8515003a 0x25940398069124a)) (q (w 0x1a0400185711952 0x2c0a48351010e 0x63403c82e30622 0x23b4648401d8162) (w 0x12740648ca91076 0x2e00e80b10016 0x7640a80f9100d 0x6ea005c00b0049)))) (q (q (q (w 0x13ec19a85010676 0x1a60368780804b 0x1b61508cdb0f01 0x1e4203cc88f0f09) (w 0x1994133408794b2 0x21c3ca407980f2 0x11c433284f302f2 0x13cc3c78bcb0b0e)) (q (w 0x1b406f8bc28163 0x2c413380050f26 0x201a036c00b00f2 0x121c31181f70172) (w 0x1e341a1814d053a 0x1e4203ccb3b00da 0x1e8a058c7931a6a 0x2e640384f91372))) (q (q (w 0x1e0405c8cf70161 0x1e34002800b00f2 0x1e344c98b3b00da 0x21843c8407980da) (w 0x1469187928163 0x1e44ce87810016 0x1e3430c88cd0f22 0xce01980b980da)) (q (w 0x1e52083c10716d1 0x199404340b98172 0x20ba043c52d031a 0xcc05c8087156a) (w 0xce03c8369000a 0x1e045dc815f0e8d 0x1e7c67087ac810f 0x15b404380df021a))))) (q (q (q (q (w 0x21e002800b0f02 0x5260a689b90f55 0x52404383790efd 0x2e4019806d0f1a) (w 0x1f92019c4f900f2 0xcc5a8833d1326 0xcc35c806d0f1a 0x199469d87a880f3)) (q (w 0xcc03c88650c52 0xce036878d0c32 0xcc00189c30f19 0x1b630c89728067) (w 0x1e2c4e1818b0f31 0xcc3c540798066 0x21641c381c28067 0x2042c888930c0a))) (q (q (w 0x1e4400580330052 0x298a043c0330052 0x40c24087a90e7e 0x31ec5b8813b001e) (w 0x2e6019812b0d36 0x52423e8cff094d 0x2e4279878d0c32 0x1f92043c0870066)) (q (w 0xcf43c689931852 0xcc04384f90a0a 0x1e3c5048784810f 0x11f403687a88173) (w 0x201a0a4c0331326 0x73c416802913d6 0xbe430283b2829b 0x534332862906b6)))) (q (q (q (w 0xcf434d81490f1a 0x2c09580b91a6a 0x21c3c080790066 0x1e34036877e80f3) (w 0x1b603c84f909e6 0xcc036847d1291 0xa43c8403380f2 0xce01981da80db)) (q (w 0x15fc3c28a030f21 0x223431687810f1a 0x2cec33186ed133a 0xcc3ca81db0066) (w 0x1e610d87808067 0x1092043cc05001d 0x253c21989e50942 0x19cc4c089a70de2))) (q (q (w 0x3ec0ce819f0d26 0xbfc23b84790542 0x18541ca83ce8173 0x36c368805d0032) (w 0x1a5417f80b910e2 0x178c07d847908ee 0x26d464240b98542 0x36e1b68019039e)) (q (w 0x166c4b18d5d0e45 0x275420f85ff0e1a 0x1b4c06d80f3094a 0x178c4388cbf0d9a) (w 0x9bc36940db8542 0xcbc68c834d064e 0x3ee2d085da81e7 0xabc164897f1701))))))) (q (q (q (q (q (q (w 0x5360b487608293 0x1d120afc8db0f1d 0x1dfc0b6800f00e6 0x4ec5b88141020a) (w 0xbc2039cdc302ca 0x4140078b5b1896 0x1cc0b2810b021e 0x2e52039c1650276)) (q (w 0x1cc0a681650236 0x3244bf87bc8237 0xb6c51b862103e2 0x34dc3c441698596) (w 0x3243e181490d7a 0x18fc2608169023e 0x18dc1a182af03ea 0x454435800e82d3))) (q (q (w 0x3c0a1832082db 0x1814435861710fe 0x50e157816d0596 0xb6c0f8897f10fd) (w 0x9940b4416d8596 0x8c17c8467140e 0x1e540a486bd0dfe 0x3c0d6865b0592)) (q (w 0x5b408f81150f1a 0x18dc0a18781055e 0xd240ff40238686 0x30f40e282c7032a) (w 0x18dc0a187810046 0x57c0a68343055e 0x8e184811b00e6 0x188408ac11f0595)))) (q (q (q (w 0x534011879907ba 0x8e039876100e6 0x186c00283430291 0x218448987908237) (w 0x26c08d829d0736 0x143c9861b0f1a 0x8c3cb861b022a 0x8e039814d02be)) (q (w 0x1ce3f180a70c85 0x1e0208ac9550931 0x32243c0411b8b1e 0x52615c85ca8287) (w 0x30320a6c3230f05 0x2c3c3415f800a 0x46001801082d3 0x26a0b6c18519bd))) (q (q (w 0x3e441c409b9906 0x62e15782dc82f3 0x2d52075c17f01d5 0x26640f6419d8c36) (w 0x6ce2d085d8835b 0x1d5a0dbc5270bcd 0x16343c041bb8c72 0x7b614787808387)) (q (w 0x1e020fbc2910f01 0xa143c041ab8356 0x86e14b8780840f 0x1e02128c2990f01) (w 0x16443c042638b0e 0xa162c1878084cb 0x1e02147c5890f01 0x15f43c042918aee))))) (q (q (q (q (w 0xa1e1438780852f 0x1e0203ec07d0f01 0x1dc3c040818102 0x1ae035878080ef) (w 0x1e02038c0710f01 0x7743c041b18362 0x77e0ef878083bb 0x1e020f0c1e10f01)) (q (w 0x7943c041e783ce 0x6be0d7878083cb 0x1e020dac1b50f01 0x85c3c0407b80f6) (w 0x85610a8780842f 0x7ba10ec21d0f01 0x7d40f841ef83ea 0xa660fa859683e3))) (q (q (w 0x22214ec1f50b25 0x175c327408983ea 0xc1c49b863c83eb 0xb16228854a8573) (w 0x1592178c2510439 0x2041f142f783ca 0x1fc401487f28613 0xa1416243118ff2)) (q (w 0x221416089748633 0x187c17b43498996 0xd4e0e183f885ef 0x23da1aac1e505b5) (w 0x1dc47b435b803e 0x1ddc01987fa86f3 0x1243774387800a 0x2ca2024c2f7077e)))) (q (q (q (w 0x10cc00a43958df2 0x2aec34187090df2 0x253a00ac05b00aa 0x17e40788b9d0aa6) (w 0xee603b8ca88757 0x15321e0c1050275 0x29c0a643dd9962 0x1e640a6c49d110e)) (q (w 0x504034800e87c7 0x85a1f6c3b90782 0x35b437243f9836a 0x108c4fb826c882f) (w 0x2b1c2b7852b04be 0x17a12fc3b10c3a 0xc0c3ab426d865a 0x10b61318a32884b))) (q (q (w 0x10d606a8c631029 0x184c240819d001d 0x14ac0da895c833b 0x99431541b585e6) (w 0xfc301884e84cb 0x10ee1bf858516c6 0xb22222c38b130d 0x28ca227c49516a6)) (q (w 0x115e00286ed053a 0x116664e81c519f1 0x11962548b8902c1 0x81c11682b51879) (w 0xa5c0f2821d03da 0x8240f288b488e3 0x70c31642098226 0x11fe1318c2688ef)))))) (q (q (q (q (q (w 0x150a240c1b1059d 0x67661383cb033a 0x120e4628b99001d 0x261a24cc8d70795) (w 0x7941bc449b8042 0xacc22882c686f3 0x46416f44a18ace 0x22640ce4119856e)) (q (w 0x87c4728078833b 0x12960fb821e856f 0xf2a253c3f715b5 0x9ac56943cb88a2) (w 0x2e605c80da8973 0x271206dc475001d 0xcaa25fc1e505e6 0x186c132432b80d6))) (q (q (w 0x13866478aba89b3 0x149c4308d7b0e49 0x16a40d1853889cb 0xe8e21083a289cf) (w 0x62e57181dd0315 0xf411681ab043d 0x24cc396442183be 0x14562d88c011112)) (q (w 0x14660cf886d1165 0x145625e856b0a29 0x12c228fca95059d 0x78415e43a38746) (w 0x2a5432642bd8522 0x340fc87de8a5f 0x340fc87e08a73 0x77c042453d8fe6)))) (q (q (q (w 0x108621082168a7f 0x6345fc85231489 0x150e0c38a468a47 0x2121f6c18d07d9) (w 0x87c10b802103ce 0xa4429584510632 0x147426b8c4e810b 0x6bc2a444d78a42)) (q (w 0x1dc00741af8b7e 0x12340f4454580d2 0x8cc6be454d819e 0x158e25a85fe8aab) (w 0x4e00c8013149d 0x15220d5c1ab0949 0x2612252c5990d86 0xbe425245658a4a))) (q (q (w 0x79408982da894b 0xc241c180868acf 0x21cc0f383b1052e 0x103c47082ce810f) (w 0xbcc22885490a96 0x103c5fe41e78a56 0x15c60e88c748ad7 0x3fa2bbc39f1259)) (q (w 0x15f667085770026 0x7c22c0c32d1001 0xe641e8425d84ba 0x25d21ccc43300ae) (w 0x1c346e2458385fe 0x1d9c62684890d9a 0x19e442686cc8913 0x67c3ed4587819e))))) (q (q (q (q (w 0x3d419c85870912 0xce615085e301ae 0x1226295856f11d1 0x18ca2c4c0570401) (w 0x133452a458d8562 0x4bc3598a6e8b1f 0x22f21edc36d07b6 0x106e25c859b0836)) (q (w 0x1da2021c04304b9 0xb2a12ec7dd0016 0x35407f45918226 0x178c06780d7005a) (w 0xa244a782030542 0xa842c180cf0bc6 0x2f416c402d81ae 0x15c48440ff8552))) (q (q (w 0x164e15085e28553 0x8ee31f823b0c75 0xa0208ec11d17c5 0x2aec1e7428180c2) (w 0x165e55485128b2b 0x16b611180591abd 0x19a1dac0650769 0x89413780e30cfe)) (q (w 0x3440ba83b512c2 0x18ec050805880cf 0x10fc2a68b1c81c7 0x10fc28984f70f16) (w 0xe4c4cb45af8f2a 0x16ce027854507a2 0x1e222dec54d0a25 0x16f41f545af8b5e)))) (q (q (q (w 0x16f658984ef09ee 0x1d14201807d1a19 0x13e419687850ec2 0x16fe0bf8b4e80fb) (w 0x17062018b4f0f0d 0x13bc27b834901c5 0x13e42e0879881c7 0x143403e80e30ec2)) (q (w 0x2c4c2eb85bd0882 0x1e243c580d50b5e 0x16be2d98d0c80fb 0x311c0528365149d) (w 0xcec6b385df0f6a 0x122c4fa40a5866a 0x7a40ea836506d2 0xea2245c2a1189a))) (q (q (w 0xf7c04583650e02 0xcec27b80e30692 0x38e0ee8a188117 0x1e140b285af041d) (w 0xd263c4807d0a22 0x143c03e45af865a 0x2a2c5a787ae8b67 0x1e542df87988b7b)) (q (w 0x1274052808b0b7a 0x13bc27b851102ca 0x16cc3c3878909f2 0x1d8403e83490b5e) (w 0x123a03ec78b199a 0x17452683eb0a9a 0xf341e983f5072e 0x9c1b1838d14fa)))))))) (q (q (q (q (q (q (q (w 0x29fa02ec5490a8e 0x7ec1e9836509de 0x1742928b6d0aae 0x33145418d670b32) (w 0x17621f852d0aee 0xdba045c43f1315 0x22c3fe87af18c2 0x18ec27c890d09ee)) (q (w 0x132c31f82f90b06 0x7ee173830c814b 0x1e6202ec63700b9 0x188c02e8669014a) (w 0x188c14c87930a16 0x17603e87890f2a 0x1e4c3c48d230f21 0xfaa02ec07d00ba))) (q (q (w 0x3543b143498d62 0x9ec662436f823e 0x123e49f878684f7 0x13e418d82290efd) (w 0x19a405242298f32 0x29628586230c6e 0x8a608982290ddd 0x13e4480836f163d)) (q (w 0x1d1424782290ec2 0x17405287850666 0x8a4338433380fa 0x9ec3b085190e8a) (w 0x1e6419980d50f22 0x142c3118785014a 0x1e243ca805d00fa 0x5dc160869080bb)))) (q (q (q (w 0x143c0798b1c82ef 0xe7c48440f389ee 0x4dc02783d307a2 0x14441ce4137819e) (w 0xf42114c4ef086e 0x1c4a154c3cd0552 0x8a409b43339212 0x13e420184f709de)) (q (w 0x744100413782ee 0xccc258405780ae 0xa0a0bbc393073e 0x15c402b823104aa) (w 0x29ec22086dd0ece 0x5dc15d82a915a2 0x15e06784f709de 0xda418f83c30e4d))) (q (q (w 0xb7a0bbc4c30996 0x332410786210226 0x16c407987870cba 0xf943c281770f22) (w 0x175c24e807d0982 0x8a40f440f380ba 0x29f41c683f507d6 0x2e5c3ac8363004e)) (q (w 0x16c408f81370f26 0x1e143c8877f0ec2 0x13e448680d50f32 0x17427b87c5019e) (w 0x2d3a09bc07d01e6 0x5de27c87870342 0xbe402b80eb0f25 0x13e431f87870efe))))) (q (q (q (q (w 0x175c08981770f32 0x4dc10787850c42 0x1e2403e805d01e6 0x1a0c0e6858880af) (w 0x130c6238b1d032e 0x33c24684310992 0x23242be83ae80bb 0x1f1406780d51ace)) (q (w 0x3ae21f84ef09ee 0x3ac31d884d0115 0x122c1f5408b89ee 0x11041b284f709de) (w 0x35c02e40eb94ee 0x1e5202ec07d00ae 0x2b9463a40f38116 0x238c0e7819713fe))) (q (q (w 0xa6c28a82f90f26 0xcd43c3833b0cba 0x2b9401641378e8a 0x3ac09b879913f6) (w 0x22c3e28791066a 0xcb427c80f30efe 0x127402e833b019e 0xb63c4807d00ae)) (q (w 0x16202bc26b1989 0x357c17f8a4309ee 0x131426682230546 0x173420283f280bb) (w 0x22e2fb85f10c12 0x35ba075c6190285 0x1e441c7813795a2 0x143c984c9085a)))) (q (q (q (w 0x1e5c3c580eb0f2a 0x1522075c4c11136 0xd0c500417785e6 0x28ca075c0eb0f2e) (w 0x3ac3cb81a18386 0x8a60ed879681d7 0x16ec1c7889f11e5 0x29a4601429b84f2)) (q (w 0xe3c47981cb0da6 0x1e42154c2790b76 0xaa419687891892 0x2bdc2618795127e) (w 0x3ae114879701d6 0x217215dc57f1275 0x121c1f28655111e 0x3ae3cb80eb15ee))) (q (q (w 0x1d8a16fc6190231 0x83c579431f8662 0x2d1c42e420f8982 0x44c19882708667) (w 0x3ae075820f10ba 0x22a107c3e50f1d 0x2ba045cb4b0b62 0x2e143c340af850e)) (q (w 0x34cc3bb427181d6 0x83a143c775000a 0x13a2107c271159e 0x205a138c397073e) (w 0x1e5a1b2c81f1a6a 0x18bc045420f841e 0x2f640da800e8117 0xdda1b7c47d0c3a)))))) (q (q (q (q (q (w 0x96c1fc439d81a2 0xb842b083b7001e 0x14ac0f282f7077a 0xdac38f42e18c42) (w 0xb8617982e086d7 0xebe0fc800d0f09 0x61c3bf888f0899 0x1e5c26086650a3a)) (q (w 0x260c2a7420f841e 0x7e1c183e7003e 0x161400f842f0bbd 0x3ac1078786803f) (w 0x83e3338a4681d7 0x102a1e6c0330f0d 0x52404c822d012e 0x14ac0da81af001e))) (q (q (w 0xd6204bc21b05e6 0x38e08f82db01c6 0xf420a4cae50405 0x10c46143d38072) (w 0x10e5c48aaf0c26 0x5821f3c4af0495 0xcd43da41618086 0x5d413c840687f3)) (q (w 0x58608f81608807 0x10160e582550405 0x1e42203c1d10ab5 0x270c30c80451152) (w 0x23f2205c7970f2a 0x1e5420580eb127a 0x186436d440b8ec2 0x1e54666847d087e)))) (q (q (q (w 0x1e243cb840b0ec2 0x102c641878e8817 0xc0c1d9444d8f2e 0x1fe2245c47d0f0e) (w 0x10f43d5448d92c6 0x1236468848c891f 0x7aa257c963106d 0x3ac3cc8619008a)) (q (w 0x11363ca8797089a 0x145623e8a170f1d 0xcf433280f70825 0x2662209c48b0f2e) (w 0x31fc2098785088a 0x102c28a87990f1e 0xa74315440b8f2e 0x1422686190816))) (q (q (w 0xab440a429d8f2e 0xa7614e8ccc855b 0x1d82205c0d51031 0x43409e429d853a) (w 0x113627c87a10827 0x1e7c289810d1861 0xcc226816f065a 0x5be21f81070a8a)) (q (w 0x5bc68681650a25 0x3ac21f81070a8a 0x1eba0b7c797053a 0x15140b784f90826) (w 0x41e3cb829d020e 0x1f940b7c11308b1 0x41c41787f7065a 0x1e5c14e8033000a))))) (q (q (q (q (w 0xcc2468794820f 0x186459f8799085a 0xa743cb80eb020e 0x5f423241078f12) (w 0x9ec3d0874f021a 0x444255427b867a 0x5bc3ee4111801e 0x143fd827b0827)) (q (w 0x9ee3c7893f0066 0x434216c18108c9 0x1fec209833d0f42 0xcb4226c033000a) (w 0x1e62245c797053a 0x122c65e848d91a2 0xa74083827b089a 0x9ee3ca80eb0f2e))) (q (q (w 0x25043d1817d0275 0x2344408444d89f2 0x177c2268807168e 0x9e419687df0226) (w 0x9ec40680330fe2 0x1e5c075829d020e 0x99630c8264820f 0x226a13dc3d70ee9)) (q (w 0x11f430c891712aa 0x1e5c1328106853b 0x299c06a881687af 0x18ac2c2829d03b6) (w 0xc32226c7990c32 0xcec1438c970b3e 0x18ac591886f066a 0x11343b5877d0cb2)))) (q (q (q (w 0xf143ca87970c32 0xe92143c3d7020e 0x29a407d40ed81da 0x1b4436984ef15a2) (w 0x1e542f1833b066a 0x113614383d70542 0xd92205c0050815 0x35440a87f30d46)) (q (w 0x1e5430c81d70816 0x33dc3ba43658c6e 0x11341b287771a6a 0xf5c3cb8005050e) (w 0x12ba143c1070f2a 0x1fa4513884319ee 0x1fe21b2c0050ff6 0x102e41e87e7144e))) (q (q (w 0xf821ecc3d91585 0x126c1c083d919fe 0x112431582df001e 0x11f430c829d0fde) (w 0x1fca1c0ccf70816 0x35440f87e1144e 0xe063ca83650702 0xf663ca8cf703d5)) (q (w 0x33dc13d43818702 0x1dac3b48a270efa 0xd941c0849d078a 0xebc3f2427b8f2a) (w 0x216c44787990fba 0x118c478427b84f6 0x16141c1801f02b6 0xa1c1ec827a803f))))))) (q (q (q (q (q (q (w 0x56e083879701d6 0x1fbc14e81090fc1 0xbbc3b1410991a2 0x4240ed84f90806) (w 0xfa42064109865a 0x74436586fd0552 0x16ec1c788f30396 0x3ac084879484f7)) (q (w 0x56c3cb810707ae 0x23ac00c829a8213 0x143c987910196 0x41c1eb815b19ee) (w 0x21e452842878f2e 0x7c4cc831f178a 0x1d9c366401f8686 0xe3c47981cb03a2))) (q (q (w 0x1dbc00f87750b76 0x1ddc3b987690076 0xcb40028279050e 0x1e5c08383d702b6) (w 0x104a00fc7950212 0xe1c67b87f914ce 0x42601982650256 0x7c0848c2d10b9)) (q (w 0x1f9a0adc797020e 0x127413c83c504f6 0x43422c41cb865a 0x9940ed81cb03a3) (w 0x5bc59941cb8212 0x4240ed832d0396 0x2e8419987988397 0x42419687e70fca)))) (q (q (q (w 0x41c00f815b0396 0x16943cc427b8f2e 0x2d440b28a4b0606 0x99430c81cb04f6) (w 0x41c00f815b0212 0x68400fc7950f2e 0x7cc10f41078f2e 0x175c02f4109842e)) (q (w 0x41c00f87910ec2 0x7c3cb857f03b6 0x41c22b878480bf 0x17c00f87970afe) (w 0x17c3318a3080bf 0x17e3c38797003e 0x41e3cb8cb5003d 0x17c08380eb0919))) (q (q (w 0xf1459d878680bf 0x1e5c00f85d7020f 0x162c3cc415b80be 0x17c075815b11a2) (w 0x123202fc797003e 0x56e1e6861916be 0x17a0e5c32d0fd1 0x3ac3cb801f02b6)) (q (w 0x89c2e78048803f 0x187c0f28bc70ac2 0x5da024c52b05e6 0xbcc2b0405f8a56) (w 0x2a82075c52b03ca 0x1ec5be415b854a 0x76e0d188e282ef 0x7ce31f87650c79))))) (q (q (q (q (w 0x8b2113c1e50649 0x1554186427b83da 0x4160828544850f 0x10214dc8d50929) (w 0x7b42e240418216 0x252214ec21f0a92 0xaa63c782a5803e 0x1e120bcc1791645)) (q (w 0x3dc52c430d83f2 0x18b4131833d0f22 0x28243c286650a16 0x1e240bc8790863f) (w 0x1e1418f82451a6a 0x199400287931412 0x84c3cc80330ec2 0x7c3c6803307aa))) (q (q (w 0x26c3cc41798f2e 0x2c204dc2a90f2e 0x2174002879308fe 0x1e4c00f878d0736) (w 0x1e5c0bc8787000a 0x1e2426c885c8163 0x5e43c387970162 0x1772058c7950552)) (q (w 0xc9c28084fb0d8a 0x2c43ca8279065e 0x1e540bc87870136 0x26e00f82a90f1a) (w 0x9c42ed86f50851 0x10fc07d84ef14f6 0x1ec038800e8163 0x1ee277827080e3)))) (q (q (q (w 0x5e63b680330fe1 0x1fa218fc01f0f19 0xcce00287fb1412 0x2ac6b880330f41) (w 0x1da2055c2a119b6 0x26a019c0331412 0x2d2a1b2c79708ee 0x1984154408b8116)) (q (w 0xaa63cb809b06ca 0x1418f813f0f25 0x1f7209fc2a90f2e 0x4fc59d87fb1a62) (w 0x26c2eb8797000a 0x72a1b2c2a9063e 0x3a20e5c797000a 0x20b2074c19f0196))) (q (q (w 0x1f94403826d01f2 0xcb43ef426d8bae 0x9b41c1c87b0703 0xd9409f82a50396) (w 0x72e3cb809b0552 0x72c1c180d51029 0x1e5c1b2813f054a 0x28243c7413f8136)) (q (w 0x1e1c3cb82a5027e 0x4fc30d8b788397 0x1e4404d87970caa 0x72c11482a901d2) (w 0x594523878e81d3 0x1e5c04d865501d2 0x7ca074c31f09e6 0x4fe18184fb0a02)))))) (q (q (q (q (q (w 0x13cc24380e90f32 0x291a074c31f0396 0x3a43c541cb830a 0x20ba074c31f0006) (w 0x3a0f9c0050666 0xd4c04d42299336 0x1e62136c7970f1e 0xaa600f878f07aa)) (q (w 0x291c0c081870ed5 0x3a43c683870156 0x26c3cb8661003e 0x223c3ee40ab865a) (w 0x15fc3ab8774863f 0xc0c3b4861b0c4a 0x26c3308033063e 0x31f2019c79701d2))) (q (q (w 0x2ac019888f14d6 0x26c330878d0552 0xa943c7826d0f2e 0x1e34001878b003e) (w 0x45c04b401f803e 0x1afc0378745009e 0xd8c2988a4f06de 0xbcc295877f0a96)) (q (w 0x1e543c3879309f2 0x23f2019c47d078a 0xcc4228a4f0262 0x261c24a83630982) (w 0xce3c8878f08fa 0x1ddc3be894512ad 0x6543c6847d0066 0xcec4fe403391c6)))) (q (q (q (w 0x5c019833513f6 0x13cc41a403391c6 0x32e4048846f0766 0x53407882d904ae) (w 0x238c00b852d0066 0x13e00f82a10196 0xce02785030065 0x2aec33c83d305b1)) (q (w 0x10fc19d86cd14ca 0x1e54027c2a1066a 0x68c06588e3002e 0x1d843c7803311c6) (w 0x10fc2aa804e8067 0x13e3ca80cb01a2 0x2ca2048c7070bfd 0x13c3c740978072))) (q (q (w 0x13146688704809f 0x258c2cd86d1099a 0x13c3b0409b85fe 0x35450d40338066) (w 0xab401983c500fa 0xb43b8404f8066 0x13c3b9876f0006 0xcb41e2801f0066)) (q (w 0xcd46b38aa08067 0x238c00b833b087e 0x13e3ca82a10196 0x2c421f8335050d) (w 0xc2c56840ab8676 0x29946a98a7a8163 0x121c055879481d3 0x564409404f809e))))) (q (q (q (q (w 0xf14223804f00fa 0x8e43a4404f865a 0x238c00b80cb1542 0x9d436640ab8542) (w 0x56619a81d50676 0x1e3a04ec2330139 0xce3b08033009e 0x293c0b9827f1b11)) (q (w 0x1c140658abb1aa6 0x19f436a84ef09ee 0x13e36686d10da6 0x14d4428827f0bc1) (w 0x1b5c21f83a9150a 0x5c27e86770dfa 0x11ea119c0cb0586 0x1acc29485ff096e))) (q (q (w 0x12dc38d4239834e 0x14cc2f085ff04fe 0xdc42883670a6a 0x8cc02a8a4f07a2) (w 0x5c065823909f2 0x13c15180d50586 0x8ce27b84f3087e 0x1a0c27e865107d5)) (q (w 0x5e06582c3002e 0x8ce21f85730465 0x8ca075c61f01d5 0x293a119c43f1ace) (w 0x105202dc05b0036 0x8cc2aa82e70ae6 0xcc3ca843f09f2 0x8e617080488467)))) (q (q (q (w 0x13dc38083fd0751 0x29242798d650cf6 0x8cc3ca8175087e 0xe7c02a83d08467) (w 0x13dc277801684db 0x359c2b9804f0546 0x105200bc43f04da 0x15cc6b3801705ce)) (q (w 0x5e3ca843f09f2 0x292454184010cf5 0x8cc00b879502ea 0x105a00bc78f0066) (w 0x5c3b0403381aa 0x1940748960802f 0x28d4189828a809f 0x32c6b3828881d3))) (q (q (w 0x12c406f82d9066a 0x143c079878b08fa 0xa844808393087e 0x1e4c30e8013009e) (w 0x13543c6801f09aa 0x4e00b8799003e 0x4c079c33501f9 0x4e3c2801700ae)) (q (w 0x35427784f7154d 0x15e03288fd1aa6 0x7c016c02d0f15 0x1bbc18d829281fb) (w 0x1e4c3bf8745023e 0x15c0b9816509f2 0x1e6400f814d0f1a 0x692009c013002e))))))))) (q (q (q (q (q (q (q (q (w 0x107c277841b01a2 0x240400980a50c2a 0x7c00b8065149e 0x34402740138f0e) (w 0x4e0098794809f 0x4c0ba896d0769 0xb9c5214013802e 0x13bc4458a7f0546)) (q (w 0x293c5418d6707fe 0xe5c032843f134e 0x3ec03d40579202 0x4c02b843f1202) (w 0x4e3c78795002e 0x1bdc33f80970401 0x213431f86d10582 0x15e1358d58802f))) (q (q (w 0x1c0a009c0130ec1 0x210a04bc3a903d2 0x93c3cc40a58646 0x5364dd884c81f7) (w 0x1e620f4cdbd02f5 0x9d6009823398b6 0x333213fc0d5103d 0xc343cc427584ea)) (q (w 0x1e32144c787050f 0xd7c3fa427584ea 0x74e0e98ccc8517 0xa4e3c2843d0efd) (w 0x6cc369841f1889 0xc9c197863f0dee 0xc0c3208b351622 0x1a343c941b385ea)))) (q (q (q (w 0x11f44be889b09ba 0x27fa154cccd054b 0x4b44a78127039a 0x4a093c0d10196) (w 0xafc2b142a98552 0x2ca401c84d10402 0x1bd438586790e42 0x32c03286cd0da2)) (q (w 0x19430a82f5002e 0xaa43c642ad8196 0xb861198ccc8553 0x2ca2186c53d103d) (w 0x4c433f839f10c2 0x1bdc06a80d10196 0x20aa189c3270da2 0x541e8428b8516))) (q (q (w 0x35b42848271083a 0x32c06a89310b36 0xf2454281328637 0x10542b98b25073e) (w 0x56418d84b305fe 0x35406880cb0366 0xcbc18941b385ea 0xc4e01981b305ea)) (q (w 0x2c94221839f03d1 0x12cc17f84150ae6 0x56406880cb0636 0xbd401981b30626) (w 0xaa4009850b04ea 0x5661cf84068067 0x6ce1458c5b0619 0x7a600f83e30065))))) (q (q (q (q (w 0xd5c15a820704f5 0xd240bd427585ba 0x373c097839484f7 0xe6c64a80ef1312) (w 0x344019800303d2 0x1c2451e83ce83d3 0xc30a82a9834a 0x1b342d0869c856b)) (q (w 0x15455d857b0e12 0x145c15a405585ea 0xc27d80550c2a 0x1c642b140558a02) (w 0xad415687d10546 0x32c0688003002e 0x185402b82f50a02 0x357445e42ad80ca))) (q (q (w 0x15c30a82ad0b36 0x32c068805500ca 0x7a4009850b0a02 0x5415a40138066) (w 0x140464a84fb0616 0x2ca200ac39b0006 0x54009405584ee 0xcc06880cb03d2)) (q (w 0x5609780548027 0x3a009c0130f29 0x1ce42d540338d7e 0xd1c0268dcf109a) (w 0xafc0e48c50809b 0x140469682030582 0x156065806504aa 0x16ac20087d10e6d)))) (q (q (q (w 0x141420a412f9abe 0x1340328017025e 0x5e02a80cb01a2 0x67c5588cbf1959) (w 0x19402a82b9002e 0x213462a84e4802f 0x362c66782a90bfa 0x1c241f580d109c2)) (q (w 0xe6c28084fb0616 0x4c3b04055991e 0x11e427d89f48027 0x18f447185a11572) (w 0xb0405c412f8542 0x2e44d9812e8173 0x15c65640b98a02 0x30617a80c10c2a))) (q (q (w 0x512097cd210c81 0x18740a2c1730882 0x1843c6878f08fa 0x1dfc32e80e88393) (w 0xcf40e487450f32 0x3a652f80130f26 0x35440a807d1025 0x3a63c283c501d2)) (q (w 0x199c09485430f65 0x3a4119878c8393 0x184423540e98426 0xbc410b835b077a) (w 0x7a60f2829104a2 0xfbc1e742338f0e 0x2aec53d42778266 0x10c404b843704ee)))))) (q (q (q (q (q (w 0x344065811506c6 0x8cc3c782d102ea 0xa440f284ad08fa 0x45627c878e812f) (w 0x4c3cc8793012e 0x1f43c7409781d2 0xb843c683c5012e 0x25e00f83e30f1a)) (q (w 0x24740e2839313c1 0x2e5c0ca83630402 0x3a603285b10eb2 0x325c67582e71285) (w 0x19c0b28b4f0ff2 0x1e1419d8065009e 0x13e04b80130f1e 0x25a403280d10069))) (q (q (w 0x28d201ac19f0196 0x1dfc3a287d31b42 0x5ac0b9893d0cba 0x1e444b481c5006a) (w 0x1e3c168801301d2 0x25c00980e9009e 0x1e640e9878d0f26 0x311a01ac01f07c6)) (q (w 0x27ec45584f709de 0x21a401c80b0809f 0x4b44a7833507be 0x1e3c19d89fb009e) (w 0x319c0564039806a 0x25e1838d9a80cf 0x1e3201cc0390f09 0x2b610887930466)))) (q (q (q (w 0x13ac2fb85350d9d 0x8bc0fb874b05ee 0x1f4c113829f0c22 0x1ea42cc8401023e) (w 0xcbc1938b350c7e 0x19b43fb83030662 0x208414881e503d2 0x188c01c80ad105e)) (q (w 0xd431b80130bae 0x49c0274039803e 0x2b665f8414809f 0x19415c819f0322) (w 0xd40278784824f 0x3562027c78f0072 0x174426412d84aa 0xae427c8211082a))) (q (q (w 0x2dda02ec065025a 0x32fc6af81950b32 0xae40938415105a 0x1744178065025a) (w 0x1743c741278bae 0x175c01c804f05a2 0x134201cc0350026 0xa94109404f8966)) (q (w 0x99c01cc0390f1a 0x944508877e82d7 0x64628287870cce 0x74e6af87651099) (w 0x4c01c819102d5 0x1414026812682d7 0xc00b404d8bae 0xd40b5804d0a16))))) (q (q (q (q (w 0x5e00985d70072 0x2df2026c2110fc9 0x3544192882d036a 0x35bc14881e5045e) (w 0x1f4441787a9102a 0xc0c31f84010422 0x1414196804d166a 0x142c09f404d81aa)) (q (w 0x4fa026c0d5009a 0x13402e81278006 0x175c01c8017065a 0x51200bc0350026) (w 0x22c2ea403580c2 0x17c42fb842312aa 0x347201cc2850b62 0x2a340688d550196))) (q (q (w 0x76a026c2a10a4e 0xcd41ae8aa105f2 0x1340b280d10196 0x1e6432e80390f22) (w 0x944150833b0aa2 0x4c1e2807d0f0e 0xe63c7878d002e 0x94432e80e30f09)) (q (w 0x4c3bf878d0f32 0xe608a80390f0e 0xcf409481c904fd 0x1e1c01c8013050e) (w 0x1361508d408073 0x1b4433f839f0161 0x22ac49080a280bb 0x1ec5924061886e)))) (q (q (q (w 0x19c2d6407b80c2 0x32fc6af884d098a 0x6942ca40678546 0x28426282710e12) (w 0x34406a84f7012e 0x19c02e80610196 0x34406a84f700f6 0xe402ec0610196)) (q (w 0x18600985d7002e 0x2e1c185841d0895 0x19fc070839f04da 0xcfc36886cd0e2a) (w 0x12cc28381d280cf 0x1843c7407b85fe 0x32c19a8aa080c3 0xa8419d89fb01a2))) (q (q (w 0x8bc06f837c8117 0x1ec3a28067170e 0x291c07b818f0f0a 0x35406880cb0f16) (w 0x142c3c686670116 0x5c00985d700c2 0xe63c380390c6e 0x2aec1cf81b71651)) (q (w 0x18636686f70cfe 0x19fc033c39f1651 0xa04487807b8dee 0xd340a383271ade) (w 0x18603086d08143 0x28e17d801f028e 0xcc43c682930f15 0xe601c80d5065a))))))) (q (q (q (q (q (q (w 0x20d2058c2930425 0x2ba418640e38df6 0x13cc02a801f01c6 0x1cc3f740e38006) (w 0x7c05180a080e7 0x17f400a89d48143 0xd3411882c31606 0x323c05083011382)) (q (w 0xc279805501a2 0x140425340a18736 0x5c409883cf07a2 0x13ec07184f30142) (w 0x4c01c839b0bae 0x144447f4039802e 0xe7458082828143 0x9dc2208571036e))) (q (q (w 0x354c27c8597150a 0xd84032840512c2 0x227c0a440a389ee 0x80c2a9809081c7) (w 0x21d400386d70506 0x38c15180d5073e 0x19406880cb080a 0x28c0b980a1000f)) (q (w 0x32c06880d500ba 0xe7c19b8a8480bb 0x4cc0ac8a848123 0x373c1bd40a180ca) (w 0x24741fb80a101ce 0x4cc030809111fe 0x101406580d101aa 0x1ea030c36100ca)))) (q (q (q (w 0x19444f86d112d2 0x1ee06580d101aa 0x2461c481b30f1d 0x141c47f84a71239) (w 0x2440b3800709fe 0x175c02e80d500c2 0x1bdc033400786c2 0x16ac39987370ce6)) (q (w 0x1c17f884d1486 0x3542eb807b0546 0x19420280cb01a2 0xd040a98a86800f) (w 0x65c64388750dd6 0x10141b080070446 0x9bc696400780ca 0x1c193807b032e))) (q (q (w 0x5c0098065080a 0x15400840078072 0x1c00f800309e6 0x462003c761002e) (w 0x149c27340138c42 0x95412b88f2802f 0xc9c2008cac8073 0x15631e863f065e)) (q (w 0x16b403184051115 0x139202ec30b05d2 0x13cc02e819f197e 0xc27d85010616) (w 0x18c174405d8736 0x17400b82b909e6 0xc27d85010616 0xa2c41040178736))))) (q (q (q (q (w 0x186186881480bb 0x1c3c687170f11 0x182031c2130f26 0x12fc3f0406781aa) (w 0xf8c031407b902e 0x2740fd4091803e 0x27619d83350156 0x10240d183350099)) (q (w 0xa8419d8527151a 0x2743ca80f90f22 0x10f44b7404d8f12 0x244026809d8f0a) (w 0x13543c68213000e 0xcb404e404d803e 0x7a026c213009a 0x13602680c9049e))) (q (q (w 0x2463f88539100d 0xc32033c06703ae 0xeb402e8003014e 0x19e00f806700bb) (w 0x10d4416409d865a 0xcc405840a1900e 0x1c0268067013a 0x3540ab801e809b)) (q (w 0xec3c5404d809a 0x136026879880cf 0x2efa031c4f300c5 0xdcc5bf409d851e) (w 0x47c310852705b6 0x1e343c2877f0f22 0x4ca051c79501f2 0x2c9428880370062)))) (q (q (q (w 0x69c65f84150ae6 0x29ec2cd86bb0cf2 0xbd46b6893115a2 0x22c06880cb0146) (w 0x1c02680630f12 0x134108821309f2 0x61c26b403189e6 0x1fcc09187a480c7)) (q (w 0x22e3c787890076 0x1e245cd86670f0d 0x282051c1650f1e 0x84c3c4878d0076) (w 0x13401889310b36 0x22c3c640a1800e 0x1c06a80a10f2a 0x5dc238408b8062))) (q (q (w 0x1ea43f280a186aa 0x2ae41788070fee 0x8e413a8d071011 0x24bc3ef81870c3e) (w 0x175c40587f10d3e 0x1fc403a87de8163 0x1d4343823c81c7 0x2ae01280aa81cf)) (q (w 0x1e4c3bf80a10f09 0x2ac01280b10f0e 0x1c02680310116 0xbc05181328143) (w 0xcd419d894f10d2 0x1e1a017c0f113f6 0x1e3c071879501ce 0x2843ca802f0147)))))) (q (q (q (q (q (w 0x22c018804d000e 0xcd4068815a805f 0xa841d5833b13f6 0x35b407784e88143) (w 0x2c2a055c50109f6 0x28a058c9210b4e 0x22c01780a10156 0xbe018804d000e)) (q (w 0x6b2045c03b0f19 0x26541d88b57132e 0x1f8c01d87e08143 0x35b417a82948147) (w 0x39e19e80e28157 0x1d43fa803b0fe5 0xcf406a80a38146 0x1c055878f01ce))) (q (q (w 0x14140178031009a 0x1f441c8402f805e 0x10042608bef0f22 0x2ae181863f0c7a) (w 0x1340178031024d 0x39e045878a805f 0x1c3c4802f01aa 0x1e22017c0310f1e)) (q (w 0xc666680070116 0x2b2045c2110f1d 0x67c056c039012e 0x169c56840d59046) (w 0xe40dd8cbf0da2 0x10f43d58039833e 0x46604b879081df 0xe607780390fcd)))) (q (q (q (w 0x3e406a878f0232 0x26a06ac08b0f2a 0x26e17a89b30972 0x13040ca859907b9) (w 0x3be4268cbf1abe 0x4b40298d6d1a39 0x208c1bf80ef082a 0x26e17a88210136)) (q (w 0x26c63180390f1d 0x34406580d505ea 0xcec07940398116 0x333408a80390117) (w 0x1e24018804d005e 0x10940564031800e 0x1d43fc4039833e 0x2ac3ca80f90fce))) (q (q (w 0x365a01cc50b0072 0x18ec36282c104d6 0x130427d84190c7e 0x2cdc5f780ef07e6) (w 0x27bc441879106fe 0x3364282808b0072 0x13401780310f12 0x1d840188267000e)) (q (w 0x11f44d0889a800f 0x47c31083e6805f 0x2cb41b8855e8063 0x187457888770c1e) (w 0x283439440398762 0x13608d80711832 0x93412f8485122d 0x2c844d5408b8c3a))))) (q (q (q (q (w 0x1cd41df409b99c2 0x2ae1aa88c7021e 0x2b6040825b0439 0x32e128866718d1) (w 0x1a068c6670a45 0x81206ac7850ace 0x35400380ef9a7a 0x3563c787930f1a)) (q (w 0x1e62079c33d0f5d 0x33a424a410f8696 0x25c02a411983ca 0x18fc26081190fce) (w 0x26da04bc0d50606 0x1e3c04b87ef1b86 0x7c06a80a7000e 0x42c19887a4812f))) (q (q (w 0x127404b864306aa 0x25e06a80070006 0x1e445b85c7119d 0xfb4463880100ee) (w 0x7c05381e506aa 0x1de14880070f1e 0x1e3c03b80d10fb9 0xfb43fe4077800e)) (q (w 0x1c3c780770fd6 0xd5408282f080ef 0x190c564829103ca 0x127404b80771036) (w 0x1de06a80070006 0x60402681030275 0x1c4f387a1000e 0x157425181d8809b)))) (q (q (q (w 0x1b046568ab10616 0x27ec19d82a10d96 0x3543fc87f1066a 0x344003409780ee) (w 0x141402680968207 0x1e3c19681031002 0x7c06a80a700ee 0x32c564404d8f2a)) (q (w 0x1dc026881b065a 0x1c3c78003093a 0x370c3d5404d81aa 0x18f42cd88fb0662) (w 0x175c003878f0606 0x370c19887b280ef 0x1e3c05380770fde 0xcb400f800701aa))) (q (q (w 0x1c1f689f080ef 0x32e1dc86b4812f 0x25c3ee879f031a 0x54434f4097800e) (w 0x40e3c78097812e 0x1e3c0c080cb0f0d 0xcf43bf8077000e 0x13406a80770206)) (q (w 0x13606a849d0192 0x1340da8cd30d3d 0x1de00380d50f1e 0x1a065c13b000d) (w 0x2ae07584270156 0x109c05580ad0091 0x190c03d81e501d6 0x126179852d000e)))))))) (q (q (q (q (q (q (q (w 0xc0268077065a 0x1ee06a849d0f1e 0x2ae12886671421 0x1e9405580251035) (w 0x1ec0308ac90a0a 0x127402680770092 0x1e4c06a878f0006 0x44c1bc813c8093)) (q (w 0x13e44b9879e809b 0x187423e8baf009a 0x154402480070f1a 0x15442798048809b) (w 0x1e1c196804d00ef 0x1ee4dc877e809b 0x154402484f90f1a 0x136003804d00ee))) (q (q (w 0x1e32055c17f0281 0xcb4564407780ee 0x265451d40ad809a 0x21c04088a3165e) (w 0x1f414b80070762 0x1544024804d015a 0xe427c87a081d7 0x1f414b80eb065a)) (q (w 0x1342a88049015a 0xfc40a58ce68073 0x11a4236822d1762 0x78412881ed069e) (w 0x9c0c48079043e 0x2cbc1848a570282 0x30141d88ad71146 0x1f40438081052e)))) (q (q (q (w 0x142c003803900ee 0x9e02685510092 0xe6086849f0495 0x1dc03e82090f09) (w 0x1544024804d004e 0x2ba400f4027800e 0x1f7424987f0809b 0x1de2798049024e)) (q (w 0x29c03b858100e5 0x124c3d14077803e 0x32c42b80970a0a 0x1243c7818d0772) (w 0x1c03b834309e6 0x121c09f87868093 0x1a7a03cc4f300ef 0x12404080790156))) (q (q (w 0x25ea024c04d000e 0x1e34003804909e6 0x13626a87988093 0x1e3a024c0490191) (w 0x12203cc007021e 0x90c19e800700f6 0x7443c9407b8f0a 0x1ec00380270efe)) (q (w 0x1e1a013c4f90092 0x343401383c70662 0x124003807b0102 0x1ec614807c8103) (w 0x151203ec049000e 0x1ec089862116ce 0x1ea043c049000e 0x127406a800702de))))) (q (q (q (q (w 0x1f6040807d0092 0x3432013c0270f1d 0x124003818d010e 0x9e013807d00f6) (w 0x1261218c29000d 0x1fc0f18ad1054d 0xe41fa80270226 0x90c4b780070c42)) (q (w 0x1e3c02480fd0f0e 0xe469e88a48073 0x9a01cc787000e 0x1dfa024c7930136) (w 0x6345a8407b822a 0x24d403d8039000e 0xbe5f0802e80f7 0xe2024c0490f09))) (q (q (w 0x3014086884910be 0x1f6024800700f6 0x127c03e889d0081 0x1c03d810d02fe) (w 0x1ee07e80418072 0x124102810d1aed 0xedc3ea407d800e 0x1ee03e807a80ff)) (q (w 0x1ea203cc03900f2 0x13042c34081867a 0x1dfc19d80f50a3a 0x1e2c06b80f30cce) (w 0x63401385930542 0x1ec03c80810072 0x1e92040c00700fa 0x311a043c07d067a)))) (q (q (q (w 0x1c2c1cc8bcd08e6 0xcd41ef86cd0cfe 0xce43d187b7019e 0x1242a88041124e) (w 0x21c06b80810b26 0x20603c80270676 0x187460a807f07e5 0x1e3a03fc007021a)) (q (w 0x199c3ca407b80f6 0x12403d807f0f9e 0xe4003808102fe 0x2f3419a823e80f7) (w 0x11bc1fa881d0676 0x1ec3c5897300fe 0x1f403c85930102 0x18742a88027000e))) (q (q (w 0xb2024c7850092 0x10400f80071852 0xe45e1878f0092 0xb600380490226) (w 0x1e3201cc01f01f6 0xcb43fa4041805a 0x1e62798049805a 0xb403c84f30fc5)) (q (w 0xe403b804880f3 0x102024c78500f2 0x3443ca407789e6 0x1dc3c7800700f3) (w 0x1b6036878880f7 0x4ac03684930171 0x1c01389ef090e 0xe4020807700f6)))))) (q (q (q (q (q (w 0xa6a024c7850092 0x534260838502da 0x322036c0c1109a 0x285a024c02d0092) (w 0x10203bcb490d8e 0x65c02a407b84ce 0xc0c02080270d22 0x1c01487890072)) (q (w 0x5b4172856880ab 0x13043bf85990f26 0x18fc198863d002e 0x1e2402a874508ce) (w 0x10401380290f2a 0x1c03d80390606 0xe401384250f22 0xc0c0a98a4a802f))) (q (q (w 0x1e240fa812f004e 0x5c52586e90052 0xe4181807b0a16 0x1c09586230686) (w 0x211a00bc01f004e 0xe61e08141183a 0x5c03d80790f0d 0x1b43a24055800e)) (q (w 0x27bc3c881f50d3e 0x3ec01c878900aa 0x188c00b807b0d12 0xc024802d000e) (w 0x1e2c00f80270082 0x90a003c0410006 0x44200bc0070016 0xa422884a10d7a)))) (q (q (q (w 0x7e003844508fa 0x2ebc1db875f001d 0x1f0400b40278c3a 0xe607d802d800e) (w 0x10600380290339 0x259c4ac809f0f61 0x1e3c26f865700ee 0xb401c878d1292)) (q (w 0x1c2c6402d8f32 0xaf418c868b045a 0x187429585b504c2 0x213c01f4039800e) (w 0x1c295837f0ade 0x4cc00c80148093 0x5603288530736 0x2ff414e889104f9))) (q (q (w 0x17c0da82c5081e 0x114430e852b05e6 0x29e41264019800e 0x1d8202ac03b1826) (w 0x318c3c4406d805a 0x1e6003821880ef 0x184403c832d14a5 0x1c228828517b6)) (q (w 0xcec21f83f880f3 0x2a5444080350f2a 0x1c23e84510f0e 0x1c228851e80f7) (w 0x343c3407d8fee 0x1e6403c807b00fa 0x1e6196806d00ee 0x1e1403dc0070795))))) (q (q (q (q (w 0x29c3c6807980f2 0x3e43c4407d8f32 0x20656c8cc680ff 0xce23e838b0065) (w 0x21e04c86bf1539 0x96455280b30325 0x267c3d3808903e2 0xe2c55781610086)) (q (w 0x1f4c08f862108fa 0x25aa021c007055e 0x14940a783a30c8a 0x15640b1822b04b2) (w 0x4741c98b8903e2 0x2b9c26d8955155e 0xc743e981c50086 0x16c4157862108fa))) (q (q (w 0x10e3bf8007023e 0x5d44b08b1507b5 0x6540414089800e 0x197454a86a50432) (w 0x16c429680890f0e 0xb40214083800e 0x1e64074850b078a 0x1f403b806d0686)) (q (w 0x20c27c87850f26 0x1f403b806d01d2 0x2a541ac40438f32 0x20e003865d097a) (w 0x1e6404180430f0d 0x2a0c1ff80808087 0x1a3c3ca8a4f00b6 0x2ec10c405b80ca)))) (q (q (q (w 0x21c04c81bd01be 0x1c23e8ae712aa 0x293c0c1839306c6 0x1e543bf87451202) (w 0x16c3c9861d006a 0x13e4196878714a6 0xd6003806508fa 0x188402dc8ad0f29)) (q (w 0x10c01a847d0f0a 0x1f403b806d0f32 0x247408b8b26806b 0x187423e83630066) (w 0xd428a87988087 0xb7c241403581f6 0x1f6157849900db 0x1de449f8c5b0ee5))) (q (q (w 0x1dac631876d0576 0x1e6401a802d0ef6 0xd43cb402d80f2 0x1e8c1778380806b) (w 0x143f8880b09f2 0x11f430c805b18c6 0x1f43f2405b8576 0x16c62d87f7065a)) (q (w 0x1e6401680350c32 0xd2016c00700f2 0xb63cc802d170a 0x16e00383151501) (w 0xb43c68c9f04cd 0x14fa016c799006a 0x85c084821f031e 0x9443338a470bca))))))) (q (w 0x318c2288039050a 0x4f200fc007003e 0x3c0348215008e 0xac4190838b0482) (w 0x239c1638475092e 0x11440168637059e 0x1ac761000e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,2040039),(3,53),(5,12953264180),(6,139103321989175),(8,68177841938519),(9,14429905043),(10,255045874448390513687674486809),(11,1491097),(12,623994323872435740879917424680),(14,8892362090994417172552),(15,596756318240729454221754548264),(17,100609676443681),(18,68727060750391),(19,8523364151436311208068),(20,125908377215129),(22,15369674876),(23,1139528917520556191),(24,968386083561070751),(25,69823915659921624908685458),(26,1031441425541431320),(28,8892371100950437994536),(29,123709488275657),(31,70126147105815334437290036),(32,1121522215592321177),(33,4685803659969150576655979921088537),(34,136905708314664),(36,9298240004069145616585),(37,936859236566360199),(38,8322490455),(39,105181158424887862743367740),(42,76171182113334441025380553),(43,62125561421832),(44,33853944789827131569438764),(45,1153060609002873019),(46,9335016339795132284992),(47,1062976521021718568),(48,954831297166606400),(49,9445746392766927610015),(51,123709488177236),(53,79723788034088),(54,75264709037485961380249732),(55,88521356869648),(56,110510717607976),(57,963870384137904182),(58,1013416031312281672),(59,125908511531080),(61,15369429032),(63,132506520821832),(66,4888632711996585081142401992917032),(69,1080990919531618505),(70,9335137994714264141876),(72,1139520663330553920),(74,62871669612198455084646532),(78,8707894644217054789672),(80,8560329705424642711735),(81,557133770333314787083849039926),(82,1035945570361876582),(87,52896408282395678191190056),(88,68726389776461),(90,824249998186831942),(95,563000535251583022),(97,990909028292042804),(98,8523427206779434082451),(99,127008962437172),(100,1753300),(108,418877101442629640),(109,90168947146804),(112,1787946096174227460),(113,8301935614672255844406),(115,123708547711060),(118,807162900397206027469699883031),(119,123709487783991),(123,106113677393950),(124,132506520821961),(127,3691298835),(131,136902687457344),(132,70126183859674299409661992),(141,132506789158952),(145,1085491218744877215),(146,1085491218207735860),(154,7859002109165579575348),(155,53331414753324),(156,463918594066292761),(161,1139547611433148456),(174,986376289995899027),(175,1121514519011115208),(180,10268180532),(188,1121506263210393624),(197,9076667382909312073768),(208,136905372655656),(212,391854953385639980),(213,8892375573758436868136),(215,9335097462319832473640),(216,90718635196456),(219,463926289104052231),(220,125905692565556),(223,100612226867273),(224,1121506265894813760),(225,136905372803112),(229,9445818456958840332433),(234,56629748228103),(238,100617059360808),(239,96218475716648),(242,127005875298344),(243,8855477612801541177384),(245,125352715100252),(247,819750800901324841),(249,1121452388751245366),(250,9150616447001911697425),(252,139103321989303),(254,378340305340129286),(258,1294391),(259,106114751782952),(261,135254359924883),(262,1139543209829433520),(263,1085491219550183584),(266,792724804889280552),(267,1044931881714614312),(269,106114751537192),(272,37782068160763452509765676),(274,247720521641435143),(276,1026937826451701892),(282,252566972018359216770139103300),(285,8389361709),(289,1573046),(290,3800421132487614603289),(291,391835709717291015),(292,136901479809076),(294,8855477612803018834121),(296,132504104607784),(302,819690320177823768),(305,136904835899432),(306,136903627710504),(308,309519165997400627436425879556),(310,463914746983424007),(315,14290681738965079227760131378832801796),(317,237711691251768726194019876880),(322,132506789388328),(324,123703380148278),(326,869295340913229876),(327,128108474212392),(329,118211794616350),(332,9150666052579047833641),(341,824246153117745284),(343,12282388532),(344,12550823988),(345,12013690932),(347,70126183859667699789512744),(354,8560320698773867495464),(355,11946721332),(356,12617924660),(357,135252212367412),(358,103365100068916),(359,12617809972),(365,12282282134),(369,106115557187636),(373,77379554481075716663017502),(374,12282044551),(377,128108608659496),(386,1842040971433844782),(391,4575067281746565644332),(392,7084238830028674629696),(395,103366375276596),(405,53198639737299335484858408),(425,136905372737576),(437,382849953690755077),(438,2751774725),(442,1157557610485874752),(451,136896043286552),(452,9297717506788045537310),(464,1085491218207727668),(477,309519165702374333741468598316),(481,55529901105197),(493,30225174866423560580309015),(498,138552692973661),(501,224306412503116),(514,56628003282952),(520,116561655931021),(528,70124560519167615516966952),(534,69521536631058228562829462),(541,76171514195260164309327924),(542,118211795673247),(546,125908511531141),(547,463918595274367001),(551,959382181297233972),(552,125905154768936),(557,139104395993293),(558,9076811512392784724113),(562,8486470657788179898518),(570,11007057972),(576,103363018915880),(580,1139537714687353033),(583,8412683688641710293022),(584,959370085461598260),(594,8560320664683168636980),(596,14430027926),(605,1044961020786016308),(606,1139543212245393585),(617,2662693),(625,563005484866117705),(632,15053106176229332672544),(644,3542180233402932363294),(663,9445872513899807907892),(664,436889300592959505),(669,135254360121503),(672,1013430877068796064),(673,9445818456958840610975),(690,1044961018638082147),(693,1135039063399112893),(694,14429905049),(697,7583957039),(700,5302198340),(711,563012082338471968),(712,1108003718115303476),(731,17593863946245),(732,562985690569449504),(737,4612077873380773568558),(754,1044961021926613044),(778,563012080996261896),(787,1121531563320606913),(792,3542193746401441775692),(794,139100905914420),(813,125906027847732),(823,9298280541413258748096),(827,216055242866692),(828,218254266122244),(830,213858904293420),(834,136905372737719),(835,7121262956101197283358),(837,1031444175731146949),(839,3800358072196287201305),(844,3252501),(846,7584186415),(847,1294423),(848,3252503),(852,139104395993301),(855,3318049),(859,3252517),(862,16577232948),(868,110511657312409),(869,216057927548972),(870,217707194990636),(872,222105241501740),(873,224854020571180),(876,7583948848),(881,216060075294796),(898,222657145061452),(900,217709342736460),(903,216060880781411),(908,222108194734179),(920,118209782136884),(925,8389533797),(926,62129655259183),(928,12617965620),(936,106115556671540),(942,1153027618150424628),(973,14429905055),(986,34155106171427332789960720),(989,136901479686196),(1001,968374537145335967),(1002,118210788843673),(1003,222656809082886),(1004,4612140932572992053300),(1064,436889297707253777),(1065,3800421132488487018521),(1070,1491009),(1081,1040457422434017446),(1083,127008022716548),(1084,118210990170247),(1085,136905372737737),(1086,1112516666678870180),(1088,135802303840308),(1092,9445872508951536042172),(1093,3320765255823988736044),(1094,17181909207),(1096,12617670708),(1101,14765711573),(1104,4612140935321771122740),(1107,13355507750),(1120,118207768879236),(1124,37480869822623608904204364),(1125,14647097623035779424273),(1134,8560320698774203703348),(1135,9076622271586358206472),(1143,37782363340203724858834988),(1146,1107986125325435030),(1153,68727060570157),(1154,14631419981),(1155,118211795820677),(1157,15906611325),(1164,14429773959),(1166,328801260268757017),(1167,8412616117598292582454),(1168,8389238853),(1172,328789163828887577),(1173,5302198280),(1176,8389533804),(1180,8412152194057900466201),(1189,328793011515498503),(1190,869298093987979409),(1201,68727060865116),(1202,15101288661),(1207,1294433),(1208,118204412649513),(1210,68725986992188),(1211,116556621946973),(1212,135254360367254),(1215,138551351550127),(1219,14430150852),(1222,30829748465705265861550086),(1223,11006279731),(1224,139104932864084),(1228,118209782145156),(1233,508960090381033489),(1234,224855832338438),(1237,56629546901545),(1253,127005875388591),(1254,14295793811),(1281,3800484190580187258921),(1284,136904298733751),(1287,14429528199),(1294,136905372770529),(1296,2535581003922877761965156278419502),(1298,936859236566106183),(1302,9298185943824139460677),(1311,125909182619853),(1315,1153054010859233440),(1317,508942496047636512),(1318,3136320334185749331972),(1321,139100905013300),(1327,1572919),(1335,88255274414892394825711620),(1337,33538796060716),(1339,436889300593090577),(1340,138553499295951),(1348,15089819488501457166344),(1354,139101174472756),(1358,968361341193601156),(1361,378330957209452548),(1368,563005483926495240),(1369,118210855485512),(1371,3726625152843020312601),(1376,1153027620096835617),(1379,1071983720276877513),(1382,2361457992901419450412),(1383,14430150749),(1389,33853465129440271045066768),(1391,139101174423604),(1393,106115557081140),(1395,120960709206212),(1398,33852284380175972341948432),(1399,68726255427661),(1406,109964048269367),(1410,55531578957860),(1415,58035007166108944424239156),(1422,1837521980522930254),(1423,14429634631),(1433,100066162122806),(1435,1031448024424554697),(1438,3579051198604076458009),(1449,14832607357),(1463,37783101318063511000530990),(1464,10738671751),(1470,100615985488004),(1474,139104932782273),(1475,328779816906178577),(1478,508946894630887441),(1480,3099287214106366590982),(1483,1085497268072390852),(1495,1040449725516685447),(1512,135254360342663),(1515,136903627808903),(1534,1135039063399170237),(1555,16712007863),(1567,405366852517634092),(1571,405366852517552172),(1575,123709689569481),(1581,139103322169557),(1585,125908511531209),(1606,47833453633555),(1609,56631426211913),(1621,292756517445353489),(1622,391854952915779628),(1625,123155906297943),(1635,56628540153878),(1639,3542193746401240399948),(1640,7584186447),(1644,1736791),(1662,463901001410486280),(1672,62127776047141),(1686,328789163828871193),(1698,88255311515560969450618884),(1703,123158187925568),(1704,68726255263789),(1707,360328106927792153),(1717,391843405828792327),(1718,8389533773),(1730,47834259382294),(1747,3221561349),(1748,1013398437112299536),(1750,1044961022799544429),(1754,14905478154053365456928),(1755,141304224686144),(1760,1783494178157273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695858 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xfe59b8c4f007d 0xd4023c00b0ec1 0x21dc2324035800e 0x23043d0874f02fa) (w 0x11141b184f914ee 0xcb418887f5130e 0xa401a84870a5a 0x314013868a80d3)) (q (w 0x261c23e8baf001e 0x10b43d04027888a 0x1114013833d1182 0x1a419687f50fee) (w 0xbe424840278052 0x114c28d84c10c7e 0x14143d08181005a 0x1c51f896507e6))) (q (q (w 0x7d422a874e8053 0xa433587fd0a42 0xc4428287a10302 0x259451f83f3065a) (w 0x14b401384f30f1e 0xd40168637090e 0x1c02340278ec2 0x152a013c0270053)) (q (w 0x18dc179805f0ad6 0xd60038451005a 0x220410a820715c5 0x1c5e88a0f1232) (w 0x209c631880c808f 0x13dc5b7406980fe 0x24c203cc8071262 0xcec03c809d0b32)))) (q (q (q (w 0x1c228802d066a 0xb34019406980d2 0x4240ef80da8067 0x297c12885e5042e) (w 0x1c22882d1050a 0x1e4a03cc5510f2a 0x1ff201cc0790072 0xe441f832d0032)) (q (w 0x1e3403c802d0c6e 0x14c40fe88508073 0xcd43da8079800e 0x10fc2b9826d065a) (w 0xb1401987a080fb 0x14ac00c82f3006a 0x13e403e832d0f26 0xb42288637090e))) (q (q (w 0x1a43c780070bae 0x6601380390f1a 0x94417c894d0109 0xcb42cc87f70c7a) (w 0x74223882f00be 0x13cc41887a901f2 0x114409584870a0a 0xb6200ec007005a)) (q (w 0x94410b81c5131e 0x1c0788451050a 0x6400e80268067 0x1c141828db4803b) (w 0x2a8c23c8d8509e2 0x163c09985b71ad6 0x3c427681750652 0xa3c25d4035800e))))) (q (q (q (q (w 0x1c228878906fe 0x1d14334875c8073 0x214427a8d4f0efe 0x18dc24380350072) (w 0x9c00c80f1005a 0x1e3c003801d0bae 0x1c35e89788033 0x45c222800e803b)) (q (w 0xcf43d78047003a 0x297c3c6847d003e 0x1c00c845105a2 0x1e540198a5e8033) (w 0x2fa00cc0270032 0xcec003878d159e 0xb200ec32d005a 0x6600c801d004a))) (q (q (w 0xf6a00ec00708e9 0x19400fc13305ae 0xce1228792804b 0x9201ac07f0f29) (w 0x10145764025800e 0xe6032868f19fa 0x248453784d306ed 0xe40548d570036)) (q (w 0x1940e7868f19fa 0xd40128793000e 0x6e2968487005a 0xd4032852d003d) (w 0x242c573401f800e 0xb43bf8043172e 0x1e3a01cc4f90f1a 0x59401c8787041e)))) (q (q (q (w 0x1e5401a801b003e 0xb6437e80ec8037 0x168c20f85fb0d96 0xcec498855b0aae) (w 0x1dc41281cf066a 0x1e2200fc02d0036 0x7c00d85d700aa 0x21da00fc02d0c6e)) (q (w 0x7c3c64039888a 0x7e0138019065a 0x65449885650aad 0x6c3c981cf0d1e) (w 0xf142eb8299005a 0x64196801b003e 0xe43bf401b804e 0x6e00d878d067a))) (q (q (w 0x7e667892101b1 0x1641fd89211aad 0x13cc00f863b0476 0x14b401a80651256) (w 0x7e01684fb090e 0x18dc3c980490f11 0xb409c801f0bae 0x1854279827a806b)) (q (w 0xd403281f50266 0x141427d801f0a02 0x6c078832d0032 0x2e4200cc02d004e) (w 0x484007401b800e 0x9e00c8784803f 0x1c3a08b530185 0xd601680270ec2)))))) (q (q (q (q (q (w 0xd8c49885251b59 0x15444298c930532 0x5540804039878a 0x1a6435080dd0002) (w 0xc9c09986cd017a 0x19401185b9065e 0x196c00f4001800e 0xabc3c687310026)) (q (w 0x2d2009c027000e 0x3c02582ed144a 0x2cdc4e68c4f0cb6 0x1e243c9878f06fe) (w 0x13cc00382af018e 0x263200fc0270026 0x6c6d38253064e 0x5407280071546))) (q (q (w 0x8c12385b90266 0x4a021c00700ca 0x594092404789e6 0x1e3c3c38795002a) (w 0x121c29680070f26 0x1e4a00ac007018e 0x1c2eb80c70072 0x121c0218047002a)) (q (w 0x1ec009801f0a5a 0xb401a80270032 0x2f5c54e84aa8027 0x2ff42f48108802b) (w 0x21f42a4838512fe 0x114440862d0c06 0xb431b845104c6 0x660038013000a)))) (q (q (q (w 0x22041a882e30841 0x7e003862b0c5a 0x11f419e80150efd 0x1e1400984450c32) (w 0x9143c440158f1a 0xdfc2c2803e804f 0x5201ac0070026 0x10ec0bc403989e6)) (q (w 0x1c009802d0c6e 0x3c00f8018807f 0x98c2f28451003a 0x10ea00cc0070026) (w 0x1c009802d0c6e 0x4c50e878e803b 0xe1c1cd89aa803f 0x7c00c8013007e))) (q (q (w 0x1fc401a87f6805b 0x91400e8788806b 0x6400a802d003e 0x143c9885d0072) (w 0x309a00ac7850026 0x6600a80130afe 0x196c30d806d0f19 0x540038013055e)) (q (w 0x237a016c4f3003f 0xaac124403980ca 0x14143d1803f8f76 0xfc3b14043800e) (w 0x10c01c80070a0a 0x196c00f80230c36 0x10400c801d055e 0x1c00a807b0026))))) (q (q (q (q (w 0x7cc0df80348033 0xb440168019003e 0x32ca00cc013002a 0x6450482cb16fa) (w 0xabc32d801f0c36 0x1c0098015005a 0x56252863a8027 0x1e2a00cc0070c7e)) (q (w 0x544ba401d8026 0x7e0038168802b 0x232200bc0170ec1 0x19da016c4f70a1a) (w 0xe9437e836d01fe 0x331c4d584f7006e 0x4c66c4035839e 0xe600983e4806f))) (q (q (w 0xfe3cc808d0f0d 0x114442e801d0996 0x1c00a4041800e 0x11441428041007e) (w 0x56003885d003a 0xe45298db71111 0xe6003885d0982 0x25d401fc23b14e5)) (q (w 0x1c01c801d0f32 0x173448283ea8083 0x13dc21785f3134a 0x10e2778513044a) (w 0x1c32e8a951581 0x14bc116862f0086 0x12f432e81b900b6 0x1042d88243011a)))) (q (q (q (w 0x5c00e80150072 0x18fa00ac785000e 0x4c3cc8977007e 0x294c1674039800e) (w 0x1e5201fc00708a2 0x14b426184c9005a 0xf40f7402d8c6e 0x108c2e788dd012a)) (q (w 0x21cc244856f0856 0x1e4c2958ac7049a 0xc3c680350f12 0x13bc4644035800e) (w 0xd421f84f7167a 0x18dc296874500de 0x1e544d184f90efe 0x7401c803f005a))) (q (q (w 0x1e1400b885d002a 0x5e01b878c802b 0x1d4200ec66f0f19 0x1c163402d800e) (w 0xde00382ca806b 0xaba01cc0070565 0x1c158403d800e 0x1060038a94807f)) (q (w 0x2b8a021c007062d 0x1c31a4045800e 0x126003865a808f 0x1d02025c00715bd) (w 0x1c1874055800e 0x16e003893880b3 0x1f6202fc0070591 0x1c4504069800e))))))) (q (q (q (q (q (q (w 0x1de0038b0e80db 0x2b3203dc0070249 0x1c539407d800e 0x206003889080ff) (w 0x2fa041c0071a89 0x1c1464085800e 0x2260038134810f 0xe82046c0070eb9)) (q (w 0x1c1344095800e 0x26600382c4812f 0x2a04dc00708a1 0x1c0d8400b800e) (w 0x8e0038022813b 0x6aa04fc0070901 0x1c22740a7800e 0x2ae003818a8153))) (q (q (w 0x972056c00703cd 0x1c1ed40b3800e 0x1e0038590816b 0x1e1a05cc0150f1d) (w 0xcb410280bb812a 0x343d040bd8172 0x130417540bf8f66 0x3600687988183)) (q (w 0x142205ec0bd0f29 0x30e04284cf098e 0x331a05ec0bd0f09 0x2e205ac1cf016a) (w 0x1e1a062c76101de 0x31e05c832d001a 0x1504038811702b9 0x1dfc43c8187056e)))) (q (q (q (w 0xcf43c380190982 0xa3c063832d0172 0x1c7402740198136 0x168c33e807f010a) (w 0x35b419a80151262 0x1f5a027c0bd0676 0x168c3c486d103aa 0x13c19d83351262)) (q (w 0x6405e832d018e 0x1da00cc793018a 0x6bc057822d007e 0x2fc400874f030a) (w 0x2bf45c6833d065a 0x10441b180ad018a 0x1524207838d0042 0x2e404580130136))) (q (q (w 0xbcc04c80bd0bae 0x311a010c0190a56 0x1fcc26784c719a2 0x2f4009832d0c76) (w 0x8431b85c5045e 0x152404c8599081e 0x6429582f3015a 0x6605e85d70136)) (q (w 0x2042010c08b0f11 0x10cc2ef403f8122 0x5ec4a587d6809f 0x9ac36840778d5e) (w 0xb54099408b84e6 0x2934356817b0bfe 0x34440cc84390cf2 0x24a40e681c70da2))))) (q (q (q (q (w 0x194045804f1a5a 0x1e5a027c33d00ee 0x229c3ea4091800a 0x2c3fd87a1039e) (w 0x26e4b887768133 0x14b404d80b50f25 0x64196833d0132 0x1dc38c804e8133)) (q (w 0x262027c0cd066a 0x8605e85d70042 0x22c2ff82d30405 0x12d435586af0e1e) (w 0xcd402b808502f6 0x24ac19e83351442 0x19401280570c2a 0x1fcc005876f03ea))) (q (q (w 0xcb400a80130a5a 0x154400c80c70c46 0x4e01080bd0132 0x1d3c290810d08b9) (w 0x2c6d4866b0f42 0x188c30e833d0ec2 0xcf402785d70c6e 0x1544010801303ea)) (q (w 0x5429686230132 0x2f406380b90032 0x24404c400b865a 0x2e3c280170016) (w 0x124009c999006d 0x2e0058621007a 0x16200ac0530fad 0x7140ff8237064e)))) (q (q (q (w 0x2c00b40198fa6 0x5e0fc87988017 0x25ba010c621006d 0x27401a40258f36) (w 0x9412140138026 0xf400940258f1a 0x943c740138c42 0xd60058790804b)) (q (w 0xde31f823b00fd 0x83200ac0150405 0x3a024c04104a2 0x2ac02f404f813e) (w 0x1e62029c03d0c42 0x86c1ab402f805e 0x1e402bc06f0e8a 0x13c3c483430056))) (q (q (w 0x25bc017802d0102 0xb63c580250052 0x21e400780390151 0x23a007c47d120e) (w 0x2dc2f6845f014e 0x24c035832b0cd2 0x1bc3a2808d0436 0xd0c004802b00f2)) (q (w 0xae040804e8013 0x13342d484f7188d 0xbe431f863d098a 0x3c3c480090056) (w 0x25bc02987910f0a 0xb43c5800b0c6e 0x263c780250052 0x94007c05b0051)))))) (q (q (q (q (q (w 0xbe02d8760805b 0x1e3c005802d0011 0xb601480248013 0xe63cc84cb006d) (w 0x2c7454480511349 0x15c0b989a309ee 0x10402487950686 0xb4012896f0072)) (q (w 0x21c599402d8012 0x1eac4b187b28073 0xf9401c800b09f2 0x1b43d94039890e) (w 0xe427c800b0f56 0xe402587848073 0xe43cd87848073 0x1e3c0128009005a))) (q (q (w 0x1e3c005800e8013 0x263c68009004a 0x2400e878d0342 0x226c323802a801f) (w 0x3c3c6888d17ae 0x9943c4401d8012 0x4da012c0090f1a 0xda429b859d0b3e)) (q (w 0x50c3ca85270f16 0x7401a80250c32 0x1e4c004800f0f1a 0x1e3c3c38009000a) (w 0x760e18626801f 0x9644d8a7902bd 0x7630c801d0f29 0x9600482650049)))) (q (q (q (w 0x941f281eb0f31 0x2c004800f003a 0x3c0048b850f1e 0x1c3c2400f8f1a) (w 0x1e3c38619065a 0x3c003800b005d 0x3c02d80290012 0x13cc3c6878f0016)) (q (w 0x260ee82da800f 0x3e1e280870f09 0xe9a003c0070f1d 0x32340998d8500ca) (w 0x7612380e508f2 0x1e12012c0d301c1 0x1e3419687610ada 0xae3b0801f0053))) (q (q (w 0x116c3c280310efd 0xb600383310f32 0x11a017c6a90fc1 0x1dfc02a87d303ba) (w 0x1e643c28031807a 0x9da01cc32d0662 0x34c0328041819a 0xe244088023145a)) (q (w 0x1e2a023c00b0fde 0x11c017877f087a 0x1941b48040805f 0x1e1401180d30f12) (w 0xb401c8331005e 0xcb401a802b000e 0xbe0338006805b 0x2403880a711e9))))) (q (q (q (q (w 0x18843bf811f0416 0x1f82004c11b0f0a 0x4c19880398526 0x138c2bc8c3e8083) (w 0x2bbc6a887df123e 0x15e444540478016 0x1e8c1b484e3065e 0x14ec024caef1aa2)) (q (w 0x1040238621064e 0xb419880350012 0x6dc3eb4009865a 0x12e2ba80a08083) (w 0x2aca027c0410f59 0x13c08f84a90082 0xc9c19786d10096 0xf1401787850046))) (q (q (w 0x200a017cd51000e 0xe43bf843d0002 0x1e2201cc02b0662 0xd14110841d156e) (w 0x1243e981c5002a 0xf4193832f0da2 0x240178039008e 0xd40158d510662)) (q (w 0x1e1a004c02d065a 0xcf405f80158246 0xda016c0070012 0x142c3d086670182) (w 0xbe19e800708c2 0xb40178015000d 0x2ec05f40158012 0xb60048007067a)))) (q (q (q (w 0x1e1c33385430f15 0x1c004833d0efe 0x1fc404a87a2805f 0xcec2bc80c2806f) (w 0x1c285803706d2 0xb40178035067a 0x18200ac009002a 0xb6285803f0076)) (q (w 0x1fba017c0130fb9 0xde017805318b6 0x37c62d80210fdd 0x59401b80650266) (w 0xdd4030802d148e 0x28a010c0070a16 0x181c4bc402d878a 0x1d345c380df0152))) (q (q (w 0x291c029818f0d0e 0x1c333850b08fa 0xdc02987e0806f 0x2472010c021005e) (w 0x37c4c38363163e 0x19452381650266 0x843c386670f16 0xac003802d01c6)) (q (w 0x1a010c0150012 0xb600a80090512 0xdac11a85270105 0xde0048786805f) (w 0xe601b8015001d 0x112c3bf8025170d 0x1b8c35b8711005e 0x138c03485791b82)))))))) (q (q (q (q (q (w 0x25401c80e306d2 0x5400480070a16 0xd4015802d15de 0x1ea012c021006e) (w 0x1c2456d88cb01ee 0xda42718ab70af2 0xdc012800f01c6 0x142c010802d15de)) (q (w 0x2401a802b000e 0xb72004c78d002a 0x3e01e861f03ca 0x1a7c004c0090f29) (w 0x12741968072802b 0x3c00880a48043 0x46004849d0042 0xc9c6a880b10351))) (q (q (w 0x3c3c980350012 0x1e62007c01110ba 0x4624e850b00ba 0x14143d08c9300e9) (w 0xd42938009000e 0x9628280088043 0x3c00380bb0029 0x134004400f8f2e)) (q (w 0x4ec04482288057 0x6040a08b710d92 0x1c00a87610016 0xb6004849d0192) (w 0x2401a80b11959 0x744c6801a805f 0xc3698703005e 0xcbc1938009048e)))) (q (q (q (w 0xcb401a8d510046 0xac016832d0f0a 0x44003401b801e 0x1d82008c01b0012) (w 0x311a00ec01b003e 0x1e240328ab11256 0x1c3c3866700c6 0x2401a84fb002a)) (q (w 0x8ec5828630802b 0xc28580150336 0x2401a84fb000e 0x11402a40158f0a) (w 0x943d087ad1396 0x2ec00a803d0042 0x4400e80c9000e 0x3c004849d0036))) (q (q (w 0x1c1a9800f8f2e 0x1c43d800e8023 0x21ec5018788802b 0x1c42e83870166) (w 0x440078009006a 0x14013880a8037 0x1d6c0e587ac803b 0x741228cab0a0a)) (q (w 0x1c330800501e2 0x3c00480150f0a 0x2200ac01b0022 0x41c00ac01519b2) (w 0x14019401d801e 0x2400e81c10f0a 0x5400d8011001e 0x3c3428006800b))))) (q (q (q (q (w 0xc2002c795000a 0x1dfa004c7990662 0xcc41978a4b0032 0xf4002800904f2) (w 0x39a004c85d0046 0x258c668873d11de 0xc9c48180350b36 0x3e0048005000e)) (q (w 0x34b2008c01310b9 0x20242ee80d3012e 0x2c002848f102e 0xeec00087888027) (w 0xbf4197800f0026 0xcc436c834d1206 0xa4002801104f2 0x2442e82d10046))) (q (q (w 0x343c380018f1a 0x1e1a004c785000e 0x40038009002e 0x1439d80348003) (w 0x2602680018002 0x166c34e8b050b85 0x3600280010012 0xbe400681950085)) (q (w 0xd42cd863b0c7a 0x3642e8009000a 0x288403e89210785 0x334400380030a16) (w 0x4004859b0d3a 0x3427d82e7000a 0x24002859b0c7a 0x263cb80350002)))) (q (w 0x1c00189910f31 0x12000c0090002 0x2c3c880010e76 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h28 h31 h44 h47 h52 h58 h59 h63 h64 h78 h92 h108 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u47 (R u31 Z3227 31) 47) 63)
  have u55 := (R u63 (R u47 (R u31 Z3231 31) 47) 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695858 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4077,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1913 37),(R u121 Z2935 121)⟩,⟨Z187,Z1205,(R u121 Z2100 121),Z3326⟩,⟨Z538,Z1511,(R u63 (R u47 Z2399 47) 63),Z3649⟩,⟨Z810,Z1753,Z2685,(R (R Z3943 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4124,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),(R u101 Z1985 101),(R u121 Z3041 121)⟩,⟨(R Z348 u69 69),(R u57 Z1239 57),Z2185,Z3425⟩,⟨Z558,(R Z1550 u78 78),(R (R Z2486 u108 108) u111 111),Z3747⟩,⟨Z899,Z1782,Z2767,Z3966⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4151,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1104 85),Z2029,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R u1 Z420 1),(R u10 Z1305 10),Z2329,Z3500⟩,⟨(R (R (R Z617 u74 74) u92 92) u108 108),(R u31 Z1574 31),Z2580,Z3868⟩,⟨(R Z932 u81 81),(R Z1814 u97 97),(R Z2801 u117 117),Z4025⟩⟩,⟨⟨Z159,(R u85 Z1171 85),Z2054,Z3307⟩,⟨Z513,(R Z1391 u92 92),Z2369,Z3553⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1658 u92 92),Z2642,(R (R Z3918 u14 14) u78 78)⟩,⟨Z969,(R Z1866 u108 108),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4106,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1018,(R u101 Z1934 101),(R u121 Z2939 121)⟩,⟨Z191,Z1215,(R u10 Z2124 10),Z3352⟩,⟨Z543,(R Z1521 u14 14),(R u47 Z2404 47),Z3665⟩,⟨Z820,Z1757,Z2689,(R (R Z3949 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4130,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1062 85),(R u101 Z1997 101),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨Z373,(R u57 Z1251 57),(R (R Z2218 u108 108) u111 111),Z3469⟩,⟨Z564,(R u31 Z1558 31),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3765⟩,⟨(R Z908 u17 17),(R Z1791 u33 33),Z2771,Z3972⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1108 85),Z2034,Z3204⟩,⟨(R Z455 u74 74),(R (R (R Z1337 u74 74) u92 92) u122 122),Z2340,Z3517⟩,⟨(R (R Z665 u69 69) u78 78),(R u31 Z1614 31),(R Z2589 u122 122),Z3900⟩,⟨Z942,Z1825,Z2838,Z4032⟩⟩,⟨⟨Z172,Z1188,Z2058,(R Z3311 u127 127)⟩,⟨Z518,(R u21 Z1452 21),(R Z2380 u78 78),Z3604⟩,⟨Z783,Z1726,Z2646,Z3924⟩,⟨Z980,(R u37 Z1879 37),Z2900,Z4058⟩⟩⟩,⟨⟨⟨⟨Z35,Z4112,Z35,Z35⟩,Z1031,(R u101 Z1938 101),(R u121 Z2943 121)⟩,⟨(R Z326 u5 5),Z1221,Z2148,Z3376⟩,⟨Z547,Z1527,(R u47 Z2444 47),Z3690⟩,⟨(R Z824 u78 78),(R Z1763 u97 97),Z2693,(R (R Z3953 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4137,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),Z2016,(R u121 Z3138 121)⟩,⟨Z401,(R u121 Z1268 121),(R Z2222 u111 111),Z3475⟩,⟨(R u10 Z576 10),(R u63 (R u31 Z1563 31) 63),Z2548,Z3774⟩,⟨Z923,Z1799,Z2790,Z3978⟩⟩,⟨⟨Z146,Z1129,Z2044,(R Z3209 u122 122)⟩,⟨(R u10 Z473 10),Z1341,(R Z2351 u14 14),Z3524⟩,⟨Z724,Z1647,Z2594,Z3906⟩,⟨Z946,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z2853 u117 117) u127 127),Z4039⟩⟩,⟨⟨Z177,Z1194,(R u57 Z2067 57),(R Z3315 u127 127)⟩,⟨Z522,(R u85 Z1482 85),(R u47 Z2387 47),Z3632⟩,⟨Z794,Z1732,Z2677,Z3930⟩,⟨(R Z985 u81 81),(R u101 Z1895 101),Z2907,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4117,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1038,Z1958,(R u121 Z3028 121)⟩,⟨Z335,Z1226,(R (R Z2168 u74 74) u122 122),Z3415⟩,⟨Z554,Z1539,(R (R Z2482 u108 108) u111 111),Z3697⟩,⟨Z895,Z1772,Z2753,(R (R Z3959 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4144,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),Z2023,Z3178⟩,⟨Z405,(R u121 Z1280 121),(R u101 Z2310 101),Z3493⟩,⟨(R (R Z613 u74 74) u108 108),(R u31 Z1570 31),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3817⟩,⟨Z927,Z1809,Z2794,Z4019⟩⟩,⟨⟨Z155,(R u85 Z1156 85),Z2049,Z3303⟩,⟨(R (R u10 Z480 10) u14 14),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2358,Z3547⟩,⟨Z752,(R (R Z1654 u92 92) u95 95),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3910⟩,⟨(R Z959 u17 17),Z1850,Z2875,Z4046⟩⟩,⟨⟨Z182,Z1200,(R u57 Z2080 57),Z3321⟩,⟨Z531,Z1500,(R u63 (R u47 Z2392 47) 63),Z3641⟩,⟨(R Z799 u14 14),Z1749,Z2681,Z3936⟩,⟨Z992,(R u37 Z1907 37),(R u57 Z2926 57),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4103,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1914 37),(R u121 Z2936 121)⟩,⟨Z188,Z1206,(R u121 Z2102 121),Z3327⟩,⟨Z539,Z1513,(R u47 Z2400 47),Z3651⟩,⟨Z811,Z1754,Z2686,(R (R Z3944 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4125,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1046 21),(R u101 Z1987 101),Z3052⟩,⟨(R Z349 u69 69),(R u57 Z1242 57),(R u47 Z2188 47),Z3427⟩,⟨Z559,(R Z1551 u78 78),(R Z2487 u108 108),Z3749⟩,⟨Z901,Z1785,Z2768,Z3969⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4152,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1105 85),Z2030,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z443 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2330,Z3501⟩,⟨Z656,Z1606,Z2583,Z3895⟩,⟨(R Z934 u81 81),(R Z1817 u97 97),(R Z2802 u117 117),Z4026⟩⟩,⟨⟨Z160,(R Z1180 u95 95),Z2055,Z3308⟩,⟨Z515,(R (R Z1392 u92 92) u95 95),Z2372,Z3559⟩,⟨(R (R Z776 u95 95) u111 111),Z1712,Z2643,Z3919⟩,⟨Z970,(R Z1868 u108 108),Z2888,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4107,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1019,(R u101 Z1935 101),(R u121 Z2940 121)⟩,⟨(R (R Z272 u5 5) u14 14),Z1216,(R u10 Z2126 10),Z3357⟩,⟨Z544,(R Z1523 u14 14),Z2435,Z3666⟩,⟨Z821,Z1758,Z2690,(R (R Z3950 u14 14) u78 78)⟩⟩,⟨⟨⟨Z88,Z4131,Z88,Z88⟩,(R u85 Z1066 85),(R u101 Z2000 101),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨(R Z374 u136 136),(R u57 Z1254 57),(R (R Z2219 u108 108) u111 111),Z3470⟩,⟨Z565,(R u31 Z1559 31),(R u121 Z2516 121),Z3767⟩,⟨Z920,Z1796,(R Z2776 u53 53),Z3973⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1109 85),Z2035,(R Z3205 u122 122)⟩,⟨(R u10 Z462 10),(R (R (R Z1338 u74 74) u92 92) u122 122),Z2341,Z3519⟩,⟨(R (R Z666 u69 69) u78 78),Z1620,(R Z2591 u122 122),Z3901⟩,⟨Z943,Z1831,Z2839,Z4034⟩⟩,⟨⟨Z173,Z1189,Z2060,(R Z3312 u127 127)⟩,⟨Z519,(R u31 (R u21 Z1458 21) 31),(R Z2381 u78 78),Z3608⟩,⟨Z784,Z1727,Z2674,Z3925⟩,⟨Z981,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2901,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4114,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1034,(R u101 Z1939 101),(R u121 Z2944 121)⟩,⟨Z331,Z1222,(R (R Z2164 u108 108) u122 122),Z3384⟩,⟨Z548,Z1530,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3691⟩,⟨(R Z829 u78 78),Z1765,Z2696,(R (R Z3954 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4138,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1078 21),Z2017,(R u121 Z3150 121)⟩,⟨Z402,(R u121 Z1271 121),(R u47 (R u37 Z2278 37) 47),Z3488⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u31 Z1565 31),Z2551,Z3810⟩,⟨Z924,Z1800,Z2791,Z3979⟩⟩,⟨⟨Z149,(R u21 Z1130 21),Z2045,(R Z3210 u122 122)⟩,⟨(R u10 Z474 10),(R u31 Z1352 31),(R Z2353 u14 14),Z3525⟩,⟨(R u47 (R u31 Z734 31) 47),Z1648,Z2610,Z3907⟩,⟨Z955,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z2856 u117 117) u127 127),Z4041⟩⟩,⟨⟨Z178,Z1195,(R u57 Z2070 57),Z3317⟩,⟨Z528,(R u85 Z1490 85),(R u63 (R u47 Z2388 47) 63),Z3633⟩,⟨Z795,(R Z1734 u33 33),Z2678,Z3931⟩,⟨(R Z988 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2909,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4120,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1039 u92 92),(R u37 Z1959 37),(R u121 Z3029 121)⟩,⟨Z336,Z1228,(R (R (R Z2169 u74 74) u108 108) u122 122),Z3417⟩,⟨Z555,Z1541,(R (R Z2483 u108 108) u111 111),Z3703⟩,⟨Z896,Z1773,Z2764,Z3963⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4145,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1085 21),Z2025,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z406,Z1288,(R u101 Z2311 101),Z3495⟩,⟨(R (R (R Z614 u74 74) u92 92) u108 108),(R u63 (R u31 Z1571 31) 63),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3823⟩,⟨Z928,Z1810,Z2795,Z4022⟩⟩,⟨⟨Z156,(R u85 Z1159 85),Z2051,Z3304⟩,⟨(R (R u10 Z481 10) u14 14),(R (R Z1388 u92 92) u95 95),Z2361,Z3548⟩,⟨Z755,(R (R Z1655 u92 92) u95 95),(R (R (R (R Z2619 u52 52) u55 55) u59 59) u179 179),Z3911⟩,⟨(R Z962 u17 17),Z1851,(R (R (R (R Z2880 u52 52) u55 55) u64 64) u184 184),Z4048⟩⟩,⟨⟨Z183,Z1201,(R Z2086 u33 33),Z3322⟩,⟨Z532,Z1501,(R u63 (R u47 Z2394 47) 63),Z3642⟩,⟨(R Z801 u14 14),Z1750,Z2682,Z3937⟩,⟨Z995,(R u37 Z1908 37),(R u57 Z2927 57),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4104,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1932 101),(R u121 Z2937 121)⟩,⟨Z189,Z1213,(R u121 Z2106 121),Z3328⟩,⟨Z541,Z1515,(R u63 (R u47 Z2401 47) 63),Z3661⟩,⟨Z812,Z1755,Z2687,(R (R Z3945 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4126,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1988 101),(R (R Z3099 u108 108) u122 122)⟩,⟨Z370,(R u57 Z1245 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3428⟩,⟨Z560,(R u31 Z1554 31),Z2488,Z3752⟩,⟨(R Z904 u17 17),(R Z1787 u33 33),Z2769,Z3970⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4163,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1106 85),Z2031,Z3187⟩,⟨(R u65 Z446 65),Z1319,Z2332,Z3505⟩,⟨Z657,(R u31 Z1608 31),Z2586,(R (R Z3896 u14 14) u78 78)⟩,⟨Z936,Z1818,(R Z2803 u117 117),Z4027⟩⟩,⟨⟨Z161,Z1182,Z2056,Z3309⟩,⟨Z516,(R Z1393 u95 95),(R Z2378 u78 78),Z3560⟩,⟨Z777,Z1723,Z2644,Z3922⟩,⟨Z971,(R Z1869 u108 108),Z2897,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4110,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,(R u101 Z1936 101),(R u121 Z2941 121)⟩,⟨(R (R Z297 u69 69) u78 78),Z1217,(R u10 Z2135 10),Z3359⟩,⟨Z545,(R Z1524 u14 14),(R u47 Z2437 47),Z3668⟩,⟨Z822,(R Z1760 u97 97),Z2691,(R (R Z3951 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4133,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2009 u111 111),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨(R Z375 u136 136),(R Z1256 u17 17),(R Z2220 u108 108),Z3471⟩,⟨(R u10 Z566 10),(R u63 (R u31 Z1560 31) 63),Z2541,Z3769⟩,⟨Z921,Z1797,(R Z2777 u53 53),Z3974⟩⟩,⟨⟨Z139,(R u85 Z1111 85),Z2042,(R Z3206 u122 122)⟩,⟨(R u10 Z463 10),(R (R Z1339 u74 74) u122 122),Z2343,Z3521⟩,⟨(R (R Z668 u69 69) u78 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3902⟩,⟨Z944,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2842,Z4035⟩⟩,⟨⟨Z175,Z1191,Z2061,(R Z3313 u127 127)⟩,⟨Z520,(R u85 Z1478 85),(R u47 Z2383 47),Z3610⟩,⟨Z785,Z1728,Z2675,Z3928⟩,⟨Z982,(R u101 Z1889 101),Z2902,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4115,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1036 u92 92),(R u101 Z1941 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z333,Z1223,(R (R (R Z2166 u74 74) u108 108) u122 122),Z3412⟩,⟨Z550,Z1533,Z2475,Z3694⟩,⟨Z883,Z1770,Z2697,(R (R Z3957 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4139,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1080 21),Z2019,(R (R Z3155 u117 117) u127 127)⟩,⟨Z403,(R u121 Z1274 121),(R u37 Z2281 37),Z3489⟩,⟨Z596,(R u63 (R u31 Z1566 31) 63),Z2560,Z3811⟩,⟨Z925,Z1801,Z2792,Z4017⟩⟩,⟨⟨Z150,(R u31 (R u21 Z1131 21) 31),Z2046,Z3301⟩,⟨(R u10 Z475 10),Z1355,(R Z2354 u14 14),Z3545⟩,⟨(R u47 (R u31 Z743 31) 47),Z1652,(R (R (R (R Z2615 u52 52) u55 55) u59 59) u179 179),Z3908⟩,⟨Z956,Z1845,(R (R Z2858 u117 117) u127 127),Z4042⟩⟩,⟨⟨Z180,Z1197,(R u57 Z2074 57),Z3318⟩,⟨Z529,(R u85 Z1493 85),(R u47 Z2389 47),Z3635⟩,⟨Z796,(R Z1735 u33 33),Z2679,Z3932⟩,⟨Z989,Z1905,Z2910,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4121,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1040 u92 92),(R u47 (R u37 Z1960 37) 47),(R u121 Z3039 121)⟩,⟨Z343,Z1230,Z2170,Z3418⟩,⟨Z556,Z1544,(R (R Z2484 u108 108) u111 111),Z3742⟩,⟨Z897,Z1774,Z2765,Z3964⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4146,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1102 u150 150),Z2026,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u10 (R u1 Z408 1) 10),(R u10 Z1294 10),(R u101 Z2322 101),Z3496⟩,⟨(R (R (R Z615 u74 74) u92 92) u108 108),(R u63 (R u31 Z1572 31) 63),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3854⟩,⟨Z929,Z1811,Z2796,Z4023⟩⟩,⟨⟨Z157,(R u85 Z1167 85),Z2052,Z3305⟩,⟨(R (R u10 Z484 10) u14 14),(R (R Z1389 u92 92) u95 95),Z2366,Z3550⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1656 u95 95),Z2630,Z3914⟩,⟨Z967,Z1854,(R (R (R (R Z2881 u52 52) u55 55) u64 64) u184 184),Z4050⟩⟩,⟨⟨Z184,Z1202,(R u121 Z2093 121),Z3323⟩,⟨Z533,Z1504,(R u47 Z2395 47),Z3644⟩,⟨Z808,Z1751,Z2683,Z3938⟩,⟨Z1001,(R u37 Z1910 37),(R u57 Z2928 57),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4105,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1016,(R u101 Z1933 101),(R u121 Z2938 121)⟩,⟨Z190,Z1214,Z2117,Z3351⟩,⟨Z542,Z1518,(R u63 (R u47 Z2402 47) 63),Z3663⟩,⟨Z813,Z1756,Z2688,(R (R Z3946 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4129,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1060 85),(R u101 Z1996 101),(R (R Z3100 u92 92) u122 122)⟩,⟨Z371,(R u57 Z1248 57),(R (R Z2217 u108 108) u111 111),Z3430⟩,⟨Z562,(R u63 (R u31 Z1557 31) 63),(R u57 Z2490 57),Z3756⟩,⟨(R Z906 u17 17),(R Z1788 u33 33),Z2770,Z3971⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1107 85),Z2033,Z3200⟩,⟨(R u65 Z447 65),(R (R Z1336 u92 92) u122 122),Z2335,Z3506⟩,⟨Z660,(R u31 Z1609 31),(R Z2588 u122 122),Z3897⟩,⟨Z941,Z1822,(R Z2804 u117 117),Z4030⟩⟩,⟨⟨Z163,Z1187,Z2057,Z3310⟩,⟨Z517,(R u31 (R u21 Z1449 21) 31),(R Z2379 u78 78),Z3598⟩,⟨Z782,Z1724,Z2645,Z3923⟩,⟨Z972,(R Z1870 u108 108),Z2898,Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4111,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1027,(R u101 Z1937 101),(R u121 Z2942 121)⟩,⟨(R (R Z298 u69 69) u78 78),Z1219,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3372⟩,⟨Z546,(R Z1525 u14 14),(R u47 Z2439 47),Z3670⟩,⟨Z823,(R Z1761 u97 97),Z2692,(R (R Z3952 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4134,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,Z2011,(R u121 Z3137 121)⟩,⟨Z400,(R u121 Z1265 121),(R (R Z2221 u108 108) u111 111),Z3473⟩,⟨(R u10 Z567 10),(R u63 (R u31 Z1562 31) 63),Z2547,Z3773⟩,⟨Z922,Z1798,(R Z2778 u53 53),Z3977⟩⟩,⟨⟨Z141,(R u85 Z1112 85),Z2043,(R Z3207 u122 122)⟩,⟨(R u10 Z469 10),(R (R (R Z1340 u74 74) u92 92) u122 122),Z2346,Z3522⟩,⟨(R (R Z669 u69 69) u78 78),Z1646,(R Z2593 u122 122),Z3903⟩,⟨Z945,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2851,Z4038⟩⟩,⟨⟨Z176,Z1193,Z2064,(R Z3314 u127 127)⟩,⟨Z521,(R u85 Z1481 85),(R u63 (R u47 Z2385 47) 63),Z3613⟩,⟨Z787,Z1729,Z2676,Z3929⟩,⟨(R Z983 u81 81),(R u101 Z1891 101),Z2906,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4116,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R Z1037 u92 92),Z1957,(R u121 Z3027 121)⟩,⟨Z334,Z1225,(R (R (R Z2167 u74 74) u108 108) u122 122),Z3413⟩,⟨Z551,Z1537,Z2477,Z3696⟩,⟨Z894,Z1771,Z2698,(R (R Z3958 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4141,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1081 21),Z2022,Z3158⟩,⟨Z404,(R u121 Z1277 121),(R u47 (R u37 Z2287 37) 47),Z3491⟩,⟨(R (R Z612 u74 74) u92 92),(R u63 (R u31 Z1569 31) 63),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3816⟩,⟨Z926,Z1808,Z2793,Z4018⟩⟩,⟨⟨Z151,(R u31 (R u21 Z1140 21) 31),Z2048,Z3302⟩,⟨(R u10 Z479 10),(R u31 Z1358 31),Z2356,Z3546⟩,⟨Z751,(R (R Z1653 u92 92) u95 95),(R (R (R (R Z2616 u52 52) u55 55) u59 59) u179 179),Z3909⟩,⟨(R Z957 u17 17),Z1847,Z2859,Z4043⟩⟩,⟨⟨Z181,Z1199,(R u57 Z2076 57),Z3319⟩,⟨Z530,(R Z1496 u95 95),(R u63 (R u47 Z2390 47) 63),Z3639⟩,⟨Z797,(R Z1737 u33 33),Z2680,Z3933⟩,⟨Z990,(R u37 Z1906 37),Z2911,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4122,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1041 u92 92),(R u47 (R u37 Z1969 37) 47),(R u121 Z3040 121)⟩,⟨Z344,Z1235,(R u47 Z2181 47),Z3420⟩,⟨Z557,(R Z1547 u78 78),(R Z2485 u111 111),Z3746⟩,⟨Z898,Z1775,Z2766,Z3965⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4150,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),Z2028,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u10 (R u1 Z414 1) 10),(R u10 Z1296 10),(R Z2325 u111 111),Z3498⟩,⟨(R (R Z616 u92 92) u108 108),(R u63 (R u31 Z1573 31) 63),Z2579,Z3866⟩,⟨(R Z930 u81 81),(R Z1813 u97 97),Z2797,Z4024⟩⟩,⟨⟨Z158,(R u85 Z1168 85),Z2053,Z3306⟩,⟨Z512,(R (R Z1390 u92 92) u95 95),Z2367,Z3551⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1657 u92 92) u95 95),Z2641,Z3916⟩,⟨Z968,(R Z1865 u108 108),(R (R (R (R Z2884 u52 52) u55 55) u64 64) u184 184),Z4053⟩⟩,⟨⟨Z185,Z1203,(R u121 Z2096 121),Z3325⟩,⟨Z534,Z1507,(R u63 (R u47 Z2398 47) 63),Z3645⟩,⟨Z809,Z1752,Z2684,(R (R Z3940 u14 14) u78 78)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
