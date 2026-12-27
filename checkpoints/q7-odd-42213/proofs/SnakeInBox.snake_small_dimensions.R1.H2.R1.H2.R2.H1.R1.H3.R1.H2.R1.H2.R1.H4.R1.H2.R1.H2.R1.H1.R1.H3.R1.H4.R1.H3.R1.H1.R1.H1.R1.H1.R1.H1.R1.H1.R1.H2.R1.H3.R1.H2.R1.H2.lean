import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2510315 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033172020) (lf 57349) (lf 57349)) (lf 30239724216359) (lf 7969930299079227113608) (lf 132507192058063)) (node (node (lf 40133852209157) (lf 15772467302) (lf 40133852209157) (lf 40133852209157)) (lf 7315234853) (lf 62128917192781) (lf 17248952545)) (node (lf 10403094675) (lf 32988906012692) (lf 8255152219) (lf 3342667)) (node (lf 119307817394325) (lf 105015844192430) (lf 9445746397715736690848) (lf 10201423896))) (node (node (node (lf 873787397950718084) (lf 131953610063926) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 1794255) (lf 62129789829168)) (node (lf 84122371432581) (lf 3154436111) (lf 132505178579145) (lf 3162383)) (node (lf 46732801187861) (lf 104465954168982) (lf 12839352759550854397980) (lf 3195245)) (node (lf 119859250946194) (lf 55530236715013) (lf 56631426072614) (lf 10469859356))) (node (node (node (lf 13221666949) (lf 126457259802696) (lf 13221666949) (lf 13221666949)) (lf 128104984289447) (lf 15906513101) (lf 1007667)) (node (lf 918828891648401540) (lf 3288719377) (lf 5839151123) (lf 3227943)) (node (lf 30238247673863) (lf 12685107355) (lf 6510338127) (lf 3342715)) (node (lf 34086605471758) (lf 56629748359175) (lf 128108541313192) (lf 14362632278))) (node (node (node (lf 13355786375) (lf 14362173526) (lf 13355786375) (lf 13355786375)) (lf 10994736881380318609442) (lf 14027448519) (lf 69827176546398)) (node (lf 114910844690577) (lf 132503030833297) (lf 122060287959238) (lf 3309885)) (node (lf 118209782145171) (lf 516155) (lf 1008928926708973774) (lf 15771762704)) (node (lf 1351843) (lf 8486466157489704943750) (lf 132507057627309) (lf 13087604776)))) (node (node (node (node (lf 286727) (lf 1925172) (lf 286727) (lf 286727)) (lf 56627600613383) (lf 8560262142083443753096) (lf 140203773452495)) (node (node (lf 40134926016521) (lf 16108052592) (lf 40134926016521) (lf 40134926016521)) (lf 12685025453) (lf 62127843385361) (lf 3195139)) (node (lf 15944596496403) (lf 34638307680279) (lf 4501428942933745877018) (lf 3342673)) (node (lf 6789122479188201341064) (lf 4161241136) (lf 59930162520133) (lf 10469269532))) (node (node (node (lf 4630585349) (lf 14362894422) (lf 4630585349) (lf 4630585349)) (lf 8486322024707295297670) (lf 1053962173398220994) (lf 132507192107217)) (node (lf 110511187370117) (lf 4058562945784431820814) (lf 132505178579089) (lf 3277077)) (node (lf 83418980840616371454885892) (lf 12416630952) (lf 15101305037) (lf 3342701)) (node (lf 51131384569883) (lf 11953868503918762827780) (lf 130857454854342) (lf 11274616867))) (node (node (node (lf 1006706695) (lf 139651399532616) (lf 1006706695) (lf 1006706695)) (lf 6789194545579406164104) (lf 15906480269) (lf 67076786634802)) (node (lf 9961593105863934074886) (lf 3288702993) (lf 50583239802900) (lf 3195179)) (node (lf 5838659603) (lf 4094124061) (lf 8523604059) (lf 10939924496)) (node (lf 51681207435278) (lf 12027736546106405347334) (lf 909419) (lf 1335396))) (node (node (node (lf 11208417415) (lf 15033204832) (lf 11208417415) (lf 11208417415)) (lf 1925293) (lf 14966972615) (lf 572024230268092478)) (node (lf 7674638256168252850316) (lf 1080961229026328720) (lf 122060220711062) (lf 3227973)) (node (lf 13745439023113) (lf 8523341879) (lf 53332622934096) (lf 10200834072)) (node (lf 55528357437477) (lf 44535120453641) (lf 69826572574823) (lf 123156577386536)))) (node (node (node (node (lf 1204357) (lf 109963377180726) (lf 1204357) (lf 1204357)) (lf 88858040197222780681601030) (lf 876623) (lf 9372026984762365821102)) (node (lf 79791760605864921497911300) (lf 15906349229) (lf 101553901350691461298487312) (lf 3293443)) (node (lf 46732801122323) (lf 34088551858198) (lf 53332555817045) (lf 3277149)) (node (lf 7969822190145161576584) (lf 491568) (lf 59380406698020) (lf 100066027552796))) (node (node (node (lf 4630814725) (lf 1597547) (lf 4630814725) (lf 4630814725)) (lf 26940786663433) (lf 7315529805) (lf 9445818464107210014928)) (node (lf 110512261177481) (lf 11745419407) (lf 132506252353681) (lf 3293467)) (node (lf 85771907383428) (lf 4228358203) (lf 1826911) (lf 3309935)) (node (lf 103914654638235) (lf 112163609419970) (lf 1071984270166769830) (lf 12214255651))) (node (node (node (lf 1543626759) (lf 15435874388) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 6376005711) (lf 13946306040904549089338)) (node (lf 1187857) (lf 62125695639569) (lf 52232641372183) (lf 3326251)) (node (lf 5838921751) (lf 4094009373) (lf 8523604047) (lf 13087408144)) (node (lf 123705863905425) (lf 127008023060679) (lf 1958123) (lf 1335403))) (node (node (node (lf 1122313) (lf 131956428636256) (lf 1122313) (lf 1122313)) (lf 1532067) (lf 8781650092566125265038) (lf 140203773386943)) (node (lf 1543675923) (lf 3959873587) (lf 123709622395033) (lf 3227975)) (node (lf 1677885448) (lf 4228341815) (lf 123710025113761) (lf 100065759117336)) (node (lf 55528894341157) (lf 43985364631560) (lf 69826572574767) (lf 15771959336)))) (node (node (node (node (lf 1335431) (lf 12214632502) (lf 1335431) (lf 1335431)) (lf 127005338443943) (lf 1679555) (lf 62129856946225)) (node (lf 110510650499207) (lf 4228259887) (lf 132506252353743) (lf 3211529)) (node (lf 29138736029701) (lf 105015777091735) (lf 53332555767837) (lf 3162467)) (node (lf 102814874558611) (lf 46734412161093) (lf 56631493189671) (lf 117658213859356))) (node (node (node (lf 13221568645) (lf 13422461000) (lf 13221568645) (lf 13221568645)) (lf 22542538801160) (lf 7315628109) (lf 9445818464106941382832)) (node (lf 86321394720901) (lf 16040452239) (lf 5839167571) (lf 3227941)) (node (lf 47830433718291) (lf 4228341811) (lf 53332690001999) (lf 3187075)) (node (lf 8117414157133615890572) (lf 56630151028807) (lf 128108608430249) (lf 13423108168))) (node (node (node (lf 4765048839) (lf 17046683732) (lf 4765048839) (lf 4765048839)) (lf 483375) (lf 7449731143) (lf 1941725)) (node (lf 360314359609671688) (lf 132503030849705) (lf 51682885550102) (lf 3309875)) (node (lf 118207768879251) (lf 12684992669) (lf 140202833862871) (lf 123154966773776)) (node (lf 303139) (lf 118211393151111) (lf 13429734148749316948012) (lf 17046683683))) (node (node (node (lf 40133852209159) (lf 1925220) (lf 40133852209159) (lf 40133852209159)) (lf 3288703013) (lf 62128917192783) (lf 140203706269886)) (node (lf 3422740499) (lf 33538661834773) (lf 123159866572952) (lf 3195211)) (node (lf 101715094462601) (lf 8523341879) (lf 9445746397716005191888) (lf 117657945423896)) (node (lf 88255274414894044026257412) (lf 114912455614601) (lf 110620845065368920025317422) (lf 1597492))))) (node (node (node (node (node (lf 155653) (lf 819252) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 8560226109437932765320) (lf 132507192058031)) (node (node (lf 40134925950981) (lf 131956831289446) (lf 40134925950981) (lf 40134925950981)) (lf 7315365933) (lf 62127843418129) (lf 141304291786976)) (node (lf 10403111059) (lf 29140413874196) (lf 6241869851) (lf 3178833)) (node (lf 101715094446217) (lf 139650796044462) (lf 9445746396616225063072) (lf 15771828248))) (node (node (node (lf 1089541) (lf 139650191573046) (lf 1089541) (lf 1089541)) (lf 127005875298439) (lf 1925327) (lf 62129789599792)) (node (lf 92918464454789) (lf 7449468967) (lf 114912724066449) (lf 3244303)) (node (lf 46732801122309) (lf 101167352037526) (lf 15101305051) (lf 3244397)) (node (lf 1286173) (lf 55531042086981) (lf 60480052314150) (lf 15771861020))) (node (node (node (lf 13221798021) (lf 13422649416) (lf 13221798021) (lf 13221798021)) (lf 128105521160359) (lf 14832738501) (lf 811091)) (node (lf 1140973575) (lf 7583703087) (lf 51132995624981) (lf 3309863)) (node (lf 47830433718279) (lf 12819325083) (lf 8523620447) (lf 83572547584016)) (node (lf 51678791516174) (lf 56630687948871) (lf 131957033337000) (lf 15033172003))) (node (node (node (lf 10134610055) (lf 15772336214) (lf 10134610055) (lf 10134610055)) (lf 1433773) (lf 14966989007) (lf 69827176546366)) (node (lf 6493974569610265067656) (lf 132503030800529) (lf 999917878962077846) (lf 3350935)) (node (lf 118209782145159) (lf 8523341883) (lf 1144037465621479630) (lf 131951059927056)) (node (lf 1368227) (lf 1646665) (lf 15906480301) (lf 109962437656616)))) (node (node (node (node (lf 286739) (lf 16107044916) (lf 286739) (lf 286739)) (lf 56628540203047) (lf 647245) (lf 140203773452463)) (node (node (lf 40134926082057) (lf 17046683755) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 62128917192721) (lf 3227907)) (node (lf 29138736029715) (lf 30239992635415) (lf 14967087323) (lf 3178845)) (node (lf 7969714099905612644488) (lf 507964) (lf 55531981545509) (lf 10940022812))) (node (node (node (lf 1409392645) (lf 15033983072) (lf 1409392645) (lf 1409392645)) (lf 1384489) (lf 1679437) (lf 132507057856721)) (node (lf 110512261111941) (lf 12819243183) (lf 132506252353737) (lf 3227927)) (node (lf 86321931657363) (lf 12416630936) (lf 123709890863261) (lf 3211631)) (node (lf 33537050976269) (lf 11953940561512800755716) (lf 130857454854310) (lf 11275624488))) (node (node (node (lf 1543577607) (lf 14362001492) (lf 1543577607) (lf 1543577607)) (lf 8560118009301034123428) (lf 8707854109071898083468) (lf 8523833435)) (node (lf 96216999387271) (lf 7583703085) (lf 46734747664404) (lf 3244331)) (node (lf 47832446984211) (lf 33539064504349) (lf 69825364418639) (lf 92368640737296)) (node (lf 88521223381137) (lf 12027736550504854511622) (lf 876643) (lf 15435874339))) (node (node (node (lf 13355901063) (lf 126458870415456) (lf 13355901063) (lf 13355901063)) (lf 1433763) (lf 16040714439) (lf 141304358887647)) (node (lf 7674638256168252850312) (lf 3691421747) (lf 123709622509769) (lf 3293509)) (node (lf 1677901844) (lf 516143) (lf 6510329948) (lf 10939990040)) (node (lf 29139809902597) (lf 44535120437257) (lf 62129856897103) (lf 11275108392)))) (node (node (node (node (lf 1335429) (lf 12214501430) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 876635) (lf 9372022478413690945710)) (node (lf 79791760605869319544422404) (lf 15906218125) (lf 123709085573321) (lf 3326211)) (node (lf 15944596496389) (lf 30239925518358) (lf 53332555816989) (lf 3293533)) (node (lf 7969822190145161560200) (lf 1614019) (lf 55531914428452) (lf 13087506460))) (node (node (node (lf 9463472261) (lf 1925315) (lf 9463472261) (lf 9463472261)) (lf 26940786647049) (lf 6241755205) (lf 9445818464107210014896)) (node (lf 110512261243017) (lf 16040452263) (lf 8855446076609906966728) (lf 3326235)) (node (lf 1237015) (lf 4094124083) (lf 53332690034775) (lf 3342703)) (node (lf 86322065875085) (lf 112163408068740) (lf 130857387475110) (lf 12215148598))) (node (node (node (lf 2617368583) (lf 876628) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034107016) (lf 7449747535) (lf 2105565)) (node (lf 44533509398543) (lf 7583703057) (lf 51682885648454) (lf 3178801)) (node (lf 47832446984199) (lf 33538661785629) (lf 123710025195735) (lf 109960827043856)) (node (lf 88521156264080) (lf 118210990497927) (lf 1941613) (lf 1925283))) (node (node (node (lf 13745036271623) (lf 139653010145376) (lf 13745036271623) (lf 13745036271623)) (lf 1925307) (lf 1712209) (lf 140754603065566)) (node (lf 1812111379) (lf 3691405331) (lf 123159866687688) (lf 3293511)) (node (lf 88520954929301) (lf 69823216705591) (lf 123709890961617) (lf 13087473688)) (node (lf 55528894275589) (lf 43985364615176) (lf 69826438291535) (lf 131952670539816)))) (node (node (node (node (lf 1597575) (lf 126456051843126) (lf 1597575) (lf 1597575)) (lf 100616656707719) (lf 1794253) (lf 62129856716849)) (node (lf 92919001325703) (lf 3288719375) (lf 123709085573265) (lf 3227913)) (node (lf 46730922074117) (lf 105015642742935) (lf 53332555702301) (lf 3309923)) (node (lf 120407060603027) (lf 55530505183301) (lf 61029808136231) (lf 123155772080156))) (node (node (node (lf 10000375941) (lf 117661166649416) (lf 10000375941) (lf 10000375941)) (lf 26391030841352) (lf 6241755149) (lf 9445818463007429755056)) (node (lf 95118293082253) (lf 1450033) (lf 6107603027) (lf 3309861)) (node (lf 1677910023) (lf 8254906427) (lf 69825498701911) (lf 3219847)) (node (lf 4228079639) (lf 43435608825863) (lf 132506789159081) (lf 688163))) (node (node (node (lf 9597689991) (lf 123159664394326) (lf 9597689991) (lf 9597689991)) (lf 876591) (lf 5302181903) (lf 140753327849660)) (node (lf 360314359609655304) (lf 132503030849681) (lf 122610110881991) (lf 3178813)) (node (lf 100615582834823) (lf 103916332482716) (lf 140202833862863) (lf 9664495632)) (node (lf 319523) (lf 127008023044231) (lf 13429720636300764741676) (lf 17046986878))) (node (node (node (lf 40134925950983) (lf 16107044964) (lf 40134925950983) (lf 40134925950983)) (lf 4094042157) (lf 53331750412305) (lf 17249067249)) (node (lf 5570224147) (lf 29140480991253) (lf 1794139) (lf 3244363)) (node (lf 119307280507017) (lf 8523341871) (lf 8302034753247350751392) (lf 123155503644696)) (node (lf 95119098552453) (lf 128107668906183) (lf 110621361578709332567638062) (lf 13422362676))))) (node (node (node (node (node (lf 286725) (lf 15435874356) (lf 286725) (lf 286725)) (lf 30239321546759) (lf 8560262138234951729288) (lf 140203907735759)) (node (node (lf 22541666230281) (lf 139653412798566) (lf 22541666230281) (lf 22541666230281)) (lf 3984766962290204639244) (lf 62128917192777) (lf 3162371)) (node (lf 84672462880915) (lf 32988905898004) (lf 6376087635) (lf 3211601)) (node (lf 119307280490633) (lf 4228358193) (lf 6913040483) (lf 131951596797976))) (node (node (node (lf 1409359877) (lf 13423370312) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 1794243) (lf 62129655382064)) (node (lf 110510650499205) (lf 4228243471) (lf 132506252353741) (lf 3293455)) (node (lf 83417800140907063963435012) (lf 104465886920854) (lf 123709890977949) (lf 3260781)) (node (lf 33537051025429) (lf 46734412128261) (lf 131407277777095) (lf 131951865233436))) (node (node (node (lf 7231862348606289805445) (lf 15772221512) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128105521160357) (lf 15906480325) (lf 811059)) (node (lf 3154255887) (lf 3288703017) (lf 51132995510293) (lf 3326247)) (node (lf 47832447000599) (lf 1548349) (lf 69825364451415) (lf 85771570872336)) (node (lf 51681207468054) (lf 56630687883271) (lf 1925227) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 131955757547606) (lf 11208351879) (lf 11208351879)) (lf 1417379) (lf 16040730831) (lf 69827176415294)) (node (lf 7674566190327676371080) (lf 797232803100295312) (lf 122060287959190) (lf 3178821)) (node (lf 819738705199775878) (lf 4228309039) (lf 1843297) (lf 139647641436176)) (node (lf 1351717) (lf 44535120453701) (lf 1080994218401956012) (lf 11274977320)))) (node (node (node (node (lf 1161947396767268868) (lf 17046683700) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 56628003266567) (lf 876621) (lf 140203773255855)) (node (node (lf 79790579942186610048679940) (lf 17047576702) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11611185293) (lf 101553310987325458780586000) (lf 3252619)) (node (lf 46730922074131) (lf 34638307581975) (lf 122060556427418) (lf 3195229)) (node (lf 7969822190145161576596) (lf 4161241136) (lf 59930162274341) (lf 92369446043676))) (node (node (node (lf 2483200005) (lf 1597540) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 5436448837) (lf 141303419314353)) (node (lf 92919001391241) (lf 11879702671) (lf 123709085524113) (lf 3244315)) (node (lf 86321931657349) (lf 12416516248) (lf 15101304989) (lf 3244399)) (node (lf 51131384569877) (lf 11953940565911115702276) (lf 1071984270166769830) (lf 426019))) (node (node (node (lf 2617319431) (lf 15033172052) (lf 2617319431) (lf 2617319431)) (lf 8560081976655523119240) (lf 1695823) (lf 8523833403)) (node (lf 113809185431687) (lf 3288670225) (lf 50583239688212) (lf 3260715)) (node (lf 3691175943) (lf 4094074925) (lf 6376054863) (lf 9664102416)) (node (lf 123705863938201) (lf 118211393167559) (lf 1007723) (lf 15436374118))) (node (node (node (lf 13356032135) (lf 15033262176) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 16040845519) (lf 141304358887615)) (node (lf 7674638256168252833928) (lf 3959857203) (lf 123709622509721) (lf 3342661)) (node (lf 13745371906056) (lf 8523341871) (lf 6510329936) (lf 92369177608216)) (node (lf 55528894308389) (lf 43985364631620) (lf 62129856897071) (lf 126455112319016)))) (node (node (node (node (lf 1597573) (lf 117659958689846) (lf 1597573) (lf 1597573)) (lf 88859811120685952352403462) (lf 1486246157188972620) (lf 1974385)) (node (lf 84122371432583) (lf 8707709976289488437388) (lf 132505178595529) (lf 3350935)) (node (lf 29139004497941) (lf 34088551759894) (lf 51133398294557) (lf 3342685)) (node (lf 1269787) (lf 1630403) (lf 59380406452260) (lf 109961632350236))) (node (node (node (lf 10000343173) (lf 16107724912) (lf 10000343173) (lf 10000343173)) (lf 216195324652584968) (lf 7315497029) (lf 8892402629997261095088)) (node (lf 7379454313395251101828) (lf 12819226767) (lf 8265082710607389065360) (lf 3178789)) (node (lf 1677910035) (lf 4094124059) (lf 69825498701915) (lf 3252619)) (node (lf 8117288054694580748428) (lf 1630279) (lf 132506789404873) (lf 1597603))) (node (node (node (lf 2617434119) (lf 1925204) (lf 2617434119) (lf 2617434119)) (lf 385069) (lf 5436465167) (lf 2105533)) (node (lf 216182128902242312) (lf 91882494582086001678942224) (lf 51682885648406) (lf 3211569)) (node (lf 84023517546404981246148614) (lf 11658617006051033448476) (lf 140202833862875) (lf 9664364560)) (node (lf 123156108116112) (lf 127007083520135) (lf 62129722662989) (lf 16107044899))) (node (node (node (lf 40133315338247) (lf 15435874404) (lf 40133315338247) (lf 40133315338247)) (lf 1053944579064430754) (lf 53331750412361) (lf 140754603065534)) (node (lf 3422724115) (lf 92484965266054652776169490) (lf 123159866687640) (lf 3342663)) (node (lf 101715094462613) (lf 4228309039) (lf 141302345474257) (lf 109961363914776)) (node (lf 88253503491431971867082756) (lf 114912455614661) (lf 69826438291503) (lf 139649252048936)))) (node (node (node (node (lf 1335443) (lf 12214689846) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 1925325) (lf 62129722499121)) (node (lf 110511187370119) (lf 7449485359) (lf 132505178595473) (lf 3326217)) (node (lf 46732801155093) (lf 855785096552431766) (lf 51132995575837) (lf 3342691)) (node (lf 120409073885339) (lf 55531042054213) (lf 60480052543558) (lf 10469802012))) (node (node (node (lf 13221601413) (lf 123158724870216) (lf 13221601413) (lf 13221601413)) (lf 26391030824968) (lf 14027432133) (lf 1007715)) (node (lf 112710479126669) (lf 3288719401) (lf 5704933395) (lf 3326245)) (node (lf 3691192343) (lf 4501284810151336230938) (lf 6510338135) (lf 3277179)) (node (lf 4228046863) (lf 56630687899719) (lf 131957033582792) (lf 1335380))) (node (node (node (lf 10134560903) (lf 14362116182) (lf 10134560903) (lf 10134560903)) (lf 483363) (lf 7449862223) (lf 2089087)) (node (lf 88520417992841) (lf 97318390276241) (lf 122610110881943) (lf 3195197)) (node (lf 118207768879239) (lf 1564735) (lf 140202699612375) (lf 126453501706256)) (node (lf 417827) (lf 7896134315035445444742) (lf 16175177933) (lf 11274715176))) (node (node (node (lf 13745036271621) (lf 17046683748) (lf 13745036271621) (lf 13745036271621)) (lf 7315267629) (lf 53331750395977) (lf 17249067233)) (node (lf 3025491222364862709779) (lf 33538661720085) (lf 6376104027) (lf 3260747)) (node (lf 88520954912905) (lf 140200551866551) (lf 9445746397716005191840) (lf 10201366552)) (node (lf 94569074278532) (lf 128107668971721) (lf 110621361574202983892762670) (lf 688180))))) (node (node (node (node (node (lf 155655) (lf 876596) (lf 155655) (lf 155655)) (lf 56628540153895) (lf 8560262142083443769480) (lf 140203907735727)) (node (node (lf 40133852274697) (lf 16107044971) (lf 40133852274697) (lf 40133852274697)) (lf 11879686309) (lf 53331750363153) (lf 3187075)) (node (lf 1220629) (lf 1499191) (lf 8255168603) (lf 3293521)) (node (lf 119307817394313) (lf 4161241136) (lf 13060772241828668530722) (lf 139648178307096))) (node (node (node (lf 2483101701) (lf 1597524) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 1925339) (lf 132507192107241)) (node (lf 92919001325701) (lf 7449600047) (lf 123709085556881) (lf 3178773)) (node (lf 83418980732527781374738436) (lf 101717107875993) (lf 14832853149) (lf 3309933)) (node (lf 51129237069845) (lf 55531042021381) (lf 131407143297191) (lf 139648446742556))) (node (node (node (lf 1105927) (lf 131954818023496) (lf 1105927) (lf 1105927)) (lf 128105521225897) (lf 13758931085) (lf 679987)) (node (lf 3154239495) (lf 26941055115281) (lf 50583239802948) (lf 3162411)) (node (lf 3691175955) (lf 4094124085) (lf 6376087639) (lf 9663963152)) (node (lf 51681207468046) (lf 12027664488512367419398) (lf 893035) (lf 819235))) (node (node (node (lf 13355835527) (lf 139652339056726) (lf 13355835527) (lf 13355835527)) (lf 1532077) (lf 14027448463) (lf 69826371108926)) (node (lf 7674638247921714299016) (lf 1080961229026328744) (lf 118761685827734) (lf 3195205)) (node (lf 1253401) (lf 516151) (lf 53332690051153) (lf 85772107743256)) (node (lf 29140078370853) (lf 40136939708425) (lf 1957999) (lf 117659019165736)))) (node (node (node (node (lf 1106053) (lf 13087719478) (lf 1106053) (lf 1106053)) (lf 56628540137479) (lf 745551) (lf 8855513644349823500462)) (node (node (lf 79791760533807327459983364) (lf 139654083887216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906218149) (lf 101553901283135817486237712) (lf 3260675)) (node (lf 46731190509587) (lf 34088551858214) (lf 1810525) (lf 3244381)) (node (lf 7969822186296669536392) (lf 507952) (lf 59380406698052) (lf 10469408796))) (node (node (node (lf 4630683653) (lf 15436636262) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 6241787981) (lf 141303419117745)) (node (lf 110511187435657) (lf 16040468655) (lf 132505178546321) (lf 3277083)) (node (lf 83572884127876) (lf 1531963) (lf 14832738461) (lf 3285391)) (node (lf 88521223397525) (lf 112713432342661) (lf 127558852591782) (lf 1335348))) (node (node (node (lf 4764803079) (lf 819284) (lf 4764803079) (lf 4764803079)) (lf 8560118005452542083208) (lf 5436465223) (lf 8255135803)) (node (lf 113261375774854) (lf 7583703081) (lf 1761367) (lf 3309867)) (node (lf 5838659591) (lf 4094074909) (lf 8523604055) (lf 100065222246416)) (node (lf 123705863938193) (lf 127007486189767) (lf 1941739) (lf 876579))) (node (node (node (lf 7305658333200028598407) (lf 15772418144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925295) (lf 16040714383) (lf 141304358756543)) (node (lf 1204243) (lf 3557187603) (lf 119311441666201) (lf 3211591)) (node (lf 1677901832) (lf 1040447) (lf 6510313552) (lf 10200973336)) (node (lf 55528088969221) (lf 40136872591368) (lf 69826572574799) (lf 11275165736)))) (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 1695949) (lf 62129856946257)) (node (lf 92918464454791) (lf 3288719399) (lf 114912858284177) (lf 3178761)) (node (lf 46731190542357) (lf 105015777091751) (lf 53332555767885) (lf 3318163)) (node (lf 10404369013426366930962) (lf 1613893) (lf 1892455) (lf 10469670940))) (node (node (node (lf 11074084997) (lf 17047249022) (lf 11074084997) (lf 11074084997)) (lf 26391030841380) (lf 5167947789) (lf 9445818464107209818288)) (node (lf 9887797121271134789636) (lf 16040583343) (lf 8855378520966094717072) (lf 3195173)) (node (lf 30238247673875) (lf 8254890043) (lf 6510338139) (lf 3162491)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 132506789404841) (lf 13422362659))) (node (node (node (lf 4764917767) (lf 16107044948) (lf 4764917767) (lf 4764917767)) (lf 368675) (lf 6375989319) (lf 17248919741)) (node (lf 360297316978098184) (lf 97318524493969) (lf 47834259308566) (lf 3277107)) (node (lf 100615582834835) (lf 12685107357) (lf 123710025162959) (lf 117657408552976)) (node (lf 123156108083344) (lf 127008023109831) (lf 62129722662957) (lf 16107462768))) (node (node (node (lf 22541666164743) (lf 876644) (lf 22541666164743) (lf 22541666164743)) (lf 1417261) (lf 62127843434569) (lf 140754602934462)) (node (lf 5570207763) (lf 33538661834789) (lf 119311374549144) (lf 3162443)) (node (lf 119307280507029) (lf 69823216672815) (lf 123709890896033) (lf 10201235480)) (node (lf 88255274378863047984037892) (lf 128107132035271) (lf 69826438094895) (lf 12214255668)))) (node (node (node (node (lf 1597587) (lf 15772074038) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 1695939) (lf 62129789829200)) (node (lf 110512261111943) (lf 4228243495) (lf 123709085556937) (lf 3293453)) (node (lf 46731190509573) (lf 104465954168998) (lf 12839366271999406604316) (lf 3178861)) (node (lf 102265051635858) (lf 46734143692805) (lf 60480052543526) (lf 126454307012636))) (node (node (node (lf 11074183301) (lf 13422592072) (lf 11074183301) (lf 11074183301)) (lf 97318121824393) (lf 14832771277) (lf 1007699)) (node (lf 112710479093893) (lf 26941189333009) (lf 6107619411) (lf 3211559)) (node (lf 5838675991) (lf 12819341499) (lf 69825498701903) (lf 3309947)) (node (lf 6375858199) (lf 47833655336967) (lf 131957033582760) (lf 14362001443))) (node (node (node (lf 11208302727) (lf 126458199326806) (lf 11208302727) (lf 11208302727)) (lf 876603) (lf 7449731087) (lf 69826438225983)) (node (lf 114910844559501) (lf 132503030833321) (lf 122609976533143) (lf 3277117)) (node (lf 118209782161559) (lf 4228341815) (lf 140202699579599) (lf 9664552976)) (node (lf 811043) (lf 8486430125394151096454) (lf 16175177901) (lf 100066832859176))) (node (node (node (lf 22541666164741) (lf 15435915366) (lf 22541666164741) (lf 22541666164741)) (lf 4094009381) (lf 62127843418185) (lf 141304358904033)) (node (lf 10134659219) (lf 32988906012708) (lf 6241869907) (lf 3293515)) (node (lf 101715631349909) (lf 140200551833775) (lf 9445746397716005126304) (lf 126454038577176)) (node (lf 1368103) (lf 8560262142083443769540) (lf 140203907735783) (lf 14362001460))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe2a328c5cd0ca1 0xef4269489186ce 0xf0c29c84d29127 0x225e08e816a912b) (w 0x131a44cc4b909a9 0x18fc332489b8c7e 0x227e2dc8402913b 0xc02450c53d09b1)) (q (w 0x229617588a3823a 0xc92453c55f09c1 0x9d41bf86750566 0x22a632d835706b2) (w 0x9841bb8201061d 0x1a3435a86cb03ee 0x34342868b0d0e 0x22b60a2816a9157))) (q (q (w 0x67a457c5e90cc5 0x682080c1af0202 0x6be0da81b90682 0xc420dac08702dd) (w 0x22ce33288b18c82 0xc4245ac64709a9 0x22e60a888b785d6 0x135a45dc4b90991)) (q (w 0x138a45ec4b902a2 0x228245fc557079a 0x16142ce48c1827e 0x1c4439787249187) (w 0x213427888388e4b 0x20f4277885a918b 0x13b4278883a918f 0x17fc33a48c7918e)))) (q (q (q (w 0x232e32185929193 0xf44466c21d0b5d 0x23461e884e6919f 0x21ca469c63f0cc1) (w 0x199246ac84909e2 0xa8418748d786d2 0x12ac2c142a5854a 0x1e54278879a91b3)) (q (w 0x2376175830291b7 0x105436787170dfd 0x86c19148df84c2 0x238e1e9802091c3) (w 0x1b4613086950da1 0xc72472c3d309cd 0x19142c948e78436 0x23ae1ae838e91d3))) (q (q (w 0x1fda355c7350d55 0x1e42476c7dd064e 0x101a477c78d064e 0x9d221ec405087a) (w 0xc9c40e48f1850e 0x177432d48f38fde 0x16c247bc52f11eb 0xdf413a48f9843a)) (q (w 0x238e1ca88e291f7 0x23f60f081e3049d 0x132a47fc5d30cb5 0x192c33249018972) (w 0x23f42dd87d69207 0x2416294857891fb 0x191c2654907894a 0x1b3e36782609213))))) (q (q (q (q (w 0x10a2485c21d0645 0x160c234850b0886 0x66c286490d8b02 0x24463208302921f) (w 0x244e2ef82df0c75 0x1eca48ac89d09a9 0x8248bc1e30646 0x20dc411815b02ae)) (q (w 0xf5c1e7883a9233 0x246e0f68304879f 0xe3a48ec0af0315 0xda4187491f859e) (w 0x248e0f682fe9243 0x64a492c2d30721 0x191c1804927825a 0x24ae1b7838e9253))) (q (q (w 0x1a2a496c0890e85 0x34365892f8e6a 0x3449786fa9263 0xc411c492f882a) (w 0x24d617582fe9267 0x134a49bc7350df5 0xda41c749398a76 0x24f61a2838c9277)) (q (w 0xc3a49fc645061d 0xd6413a494185d6 0xac4067494386ae 0x25160f685928563) (w 0x1a4a4a3c5430ad9 0x190c2c746938d2a 0xfb24a4c4c70d2b 0x12e4269494b873a)))) (q (q (q (w 0x253e0f68236929b 0x25024a8c53b1299 0x484264495386d2 0x79418149558a32) (w 0x2566242856c92af 0x20444adc39d0999 0x12142b7495d9032 0x258609f889692bf)) (q (w 0x15b24b1c2eb0625 0x4fc0b749658c2e 0x25a615d839092cf 0x15b24b5c08b07e1) (w 0x33c075496d8916 0x25c61ce84c692df 0x15ba4b9c1170f1d 0x1a2c006497588e6))) (q (q (w 0xe743ca468b8d1a 0x191c264468d8f3a 0x22c0b849778606 0x25ee1ce83ee92f3) (w 0xfba4bec53109c9 0xe74401497f8116 0x1b4439949818ff6 0x2616099816a9307)) (q (w 0x261e40c839d1021 0x9d24c4c2bb071d 0x47446e498b8432 0x24c64988260931b) (w 0x19e2365c6cb04c1 0x18f42c7498f86ba 0x1bee37d84149323 0x202a4c9c5310cf1)))))) (q (q (q (q (q (w 0x12144a5499592be 0x266609984e4932f 0x253a4cdc07102e1 0x2424181499d859e) (w 0x268608e8302933f 0x25ca4d1c13d112d 0x122c3a94973823a 0x2e40dc49a5890a)) (q (w 0x26a609e8314934f 0x24844d5c6410cc9 0x26be28b84c6935b 0x1a1634386850019) (w 0x5aa343c11d02e1 0x14642b549b1827e 0x26d60a284d69367 0x26de0ec81dd1341))) (q (q (w 0xc524dcc2cf1255 0xd8c4c149bb86ce 0x198433282a70bf2 0x26f60f682389307) (w 0xc4a4dfc07102dd 0xe3a4e0c4d70c8e 0x5144e049c386ce 0x271616783909383)) (q (w 0x15b24e3c11902e1 0xb7407649c98a62 0x42c0b549cb8176 0x273e04589bc939b) (w 0x38c07580bd0965 0x6641c144b38396 0x274e166892a93a3 0x208c4eac3671281)))) (q (q (q (w 0x2766090830093af 0x19924edc39d1289 0x1c40c449dd86de 0x2786059819293bf) (w 0xe424f1c13309ad 0x57c27249e5859a 0x275e4eb880c93cf 0x26d24f4c2eb1245)) (q (w 0x156433949eb8972 0x27be31f84ca93db 0x27724f8c4610af5 0x19142c849dd8a9e) (w 0x18ca4fac30313e7 0x8ea4fbc6390882 0x18f433449f98116 0x153c26c46698b3a))) (q (q (w 0x190c2ce49fb877a 0x19824ffc4d713fb 0x12ac2df4a018bd2 0x280e2758401080a) (w 0x1382502c60b04e9 0x154c2704a078aae 0x282e0b084e69413 0x283604580850ea5)) (q (w 0x167a507c5ff1015 0x1cec3734a118b0a 0x284e23586108dcf 0x28562f985f511bd) (w 0x64250bc6430b41 0x18f42ce4a1980be 0x14a424f85829437 0x287e1f284c6943b))))) (q (q (q (q (w 0xf8c25c89810995 0x288e0af89169443 0x289624c85570b01 0x16ca513c0a9124d) (w 0x28ae2f38a29876a 0xc8a516c3eb0b29 0xd40c64a2f8266 0x12241f940358322)) (q (w 0x1362519c0891463 0xe5c2254a35877a 0x28de1de84d68897 0x2262478c2ab11e1) (w 0x11042c14a398a9e 0x1a4e349800c9477 0x218a51ec55909c5 0x28e6099815f1472))) (q (q (w 0x1d9251fc2230645 0x23ea168c88f05a2 0xacc18f48fb86fe 0x188a520c37f0cea) (w 0x1392521c4890bd2 0xdbc1c64a458ab2 0x29261ae831c948f 0x1882525c66703fe)) (q (w 0x179c33c4a4d8bd2 0xb343b14a4f86ba 0xd7418f4a51859e 0x295647d832094a7) (w 0xef452bc5850b41 0x288e1838a2294b3 0x1ba252dc35d0ced 0x24de1d58415126e)))) (q (q (q (w 0x184a032c0650561 0xe541f042b18ba2 0x183e2e8860e87c3 0xf721efc39507bd) (w 0xe4c1d843dd872a 0xece1c983b28763 0x892309c4eb117d 0x78c114422583c6)) (q (w 0x89e0f182268453 0x1792308c5d10c21 0x7840fe45e58b9e 0x22fe0f088f083fb) (w 0x176a478c5d11425 0x171c2ec45db8b8e 0x8460ed82108bb3 0x84a10ac1db0429))) (q (q (w 0x77417a421383b6 0x7d60ec81f485eb 0x17f22fdc5c90bf5 0x17242fc45fd8b92) (w 0x161e2e585868bf3 0x7e20fbc1d903ed 0x1f6c48c41f983b2 0x27ee09f89fa9233)) (q (w 0x24324ddc1511375 0x172450a490d8726 0x22ae0ec88aa9427 0x32348c6910019) (w 0x1a3c00646898d12 0x1a3e3638260801b 0x982363c6c904c1 0x1b5c17a42618d9a))))))) (q (q (q (q (q (q (w 0xbd636c82f48d93 0x1052366c6f70829 0x1bf420a46d78df2 0x1bde37f84148db3) (w 0x161a20ac7010829 0x1c6c2c346f98e3a 0x161e38c85868dfb 0x194237fc73d0ca1)) (q (w 0x1cfc32847018e82 0x194639b86508e33 0x1a3a350c7390d41 0x1ce4366468f8e72) (w 0x161e39c85868d9b 0x1ada328c7390ca1 0x1cec36e46b78e76 0x1c3639d870c8dbb))) (q (q (w 0x1a2238dc73b0e41 0x1cec36346898e76 0x1b5e39d86d68d8f 0x1ae234dc7350d35) (w 0x1cd436046b98e6a 0x1ba639a86e88d83 0x32378c7350de1 0x1cbc130400d8e5e)) (q (w 0x1b6639786d884c3 0x1a9234fc7170d3d 0x1c5c35846a58e2e 0x1bae38b86ea8d63) (w 0x1c1a379c7170de5 0x1c5c38947078e2e 0x1a4638b86908e27 0x1af237bc7170ded)))) (q (q (q (w 0x1b8c35946bd8dc6 0x1b1637186c48d67 0x8234ec6e30d39 0x107c01046e39066) (w 0xe4e1c98020883f 0x8238bc8310041 0x10640104395872a 0x109621280208833)) (q (w 0x8238ec7e10041 0x20940104721905a 0x1cd641380208e5f 0x8239bc8370041) (w 0x20a40104739906a 0x1cf640780208e77 0x8239fc82f0041 0x20ac01047418ee6))) (q (q (w 0x1f863fc80208ee7 0x823a8c7510041 0x7c21440218f26 0x1e4e3da8428803f) (w 0x10a200ac0150851 0x1f4c3c9401b8036 0x1b8e3e986e28853 0x1be238bc7d10e2d)) (q (w 0x77c37e46f983be 0x161e0ef85868dfb 0x1c8238ec7ab0e39 0x1ee439747218f92) (w 0x1cd63de87348e5f 0x1ce239bc7db0e6d 0x1f0439d47398fae 0x1cf63d9873c8e77))))) (q (q (q (q (w 0x1d0239fc7cd0e7d 0x1f143b947418ed6 0x1e4e3d787e08ee7 0x823a4c7490ea1) (w 0x191418140218f16 0x1ed60f689f48ea3 0x16523f0c3671171 0x23a417f47f983da)) (q (w 0x24c2412c1ed101f 0x7ac413c2ef05da 0xe42414c3050602 0x544188482b869e) (w 0x292c508482d86ce 0xde445c482f8bd2 0x20ce17583009063 0x132a41ac36f0715))) (q (q (w 0x16ec20348378242 0xd3c41a49f58956 0x9f421a88de942b 0x292e2c885930b8e) (w 0x29763fd83bd1009 0x297e2db85ff0c65 0x19cc33b82b70701 0x13041df868a94c3)) (q (w 0x1bda531c4d509b2 0x2012532c54d0a8e 0x2122533c80b0bd2 0x208a534c87d073a) (w 0xe3a535c36f06ce 0x12642bc4a6d85a6 0x29c61b3881094df 0x93c18f837d117d)))) (q (q (q (w 0x22fe10e85b704a2 0x29ce0ad81570e39 0x29d60ad81570f25 0x17fc53bc21d0b55) (w 0x29ee32688d694f3 0x38a53ec13309cd 0x24ba53fc2ab056a 0xfca497c4bd0976)) (q (w 0x12042b74a81890a 0x2a160f285929507 0xc02543c53109d1 0x8244984a899212) (w 0x4dc3454a8b8406 0x2a3e29a8902951b 0x2a4623c84810829 0x2842549c5d50c3d))) (q (q (w 0x14dc2b54a95840e 0x2a662988672952f 0x4f44594a9b8bce 0x17243104a9d86f2) (w 0x76411b4a9f8b8e 0x144420a4aa183b6 0x1bdc39385da9547 0x2a9e1798310954b)) (q (w 0x14442634aa9826e 0x2ab629a856a9557 0x143c47f4aaf8a22 0x2a5e2888a969563) (w 0x2ace086813502d5 0x188a55ac13d02d5 0x175c3104ab78bce 0x98436f4ab98bce)))))) (q (q (q (q (q (w 0x145c541426186aa 0x1aa600686a88dbf 0x1682541c5131559 0x150c3334aad840e) (w 0x22ca55ec3791577 0x138427385310266 0x2b061e688a6957f 0x1672561c1090d21)) (q (w 0x1892562c5850bd2 0xc3a563c23d0b1a 0xe741f94ac98c82 0x6c39b4acb8116) (w 0x3b2566c88d002a 0x3b2567c0b9014a 0x2e40528015092e 0x1dc09d816e814b))) (q (q (w 0x77c2c887c695a3 0x5045464ad383b2 0x2b56045816e951b 0x6da56bc13d0621) (w 0xa743314ad98342 0xa743334adb8532 0x41c0b84add8532 0x1c1454b86d695bf)) (q (w 0x1c7c2ec4ae1891e 0x9f42188ae38d9a 0x171c5714ae58b8e 0x2b6a573c27d15c7) (w 0x2b2614c82971592 0x18f42c285f90cc1 0x2bae017859495d3 0x123c576c6cd0e05)))) (q (q (q (w 0x2bc61e884e095df 0x1bb2579c27d0bb1 0x2bd601783a90d26 0x19ca57bc67b0ce5) (w 0x6fc1c54af98bfe 0x2bf62e5859095f7 0x168257fc67b0ced 0xa5c18a4b018c8a)) (q (w 0xa641874b038532 0x76c0ec8238960b 0x2c26383848e960f 0x1682094c6a90251) (w 0xa5c50846a980ae 0x46c0b84b0b853a 0x16142c84b0d80fe 0x13341d1892e961f))) (q (q (w 0x11742ce4b118992 0x1aa258ac4571627 0x17fc31c46a980aa 0x2c662c2858e962f) (w 0x2baa58dc197038d 0x10e42ca4aeb83de 0x4242904b1d8866 0x1b643458711021a)) (q (w 0x1b4439441098df6 0x198258fc5c715e6 0x1992590c5cd0b92 0x163a591c3630c9a) (w 0x10e42c74b258c8a 0x2ca61e885a8964f 0x1aa2595c5ff0b6a 0xcd40e34b2d8b0a))))) (q (q (q (q (w 0xf442578402965f 0x212444287650b6a 0x4f40b74b31911e 0x2bf62e38afc9667) (w 0x4a259ac3630715 0x11542b6412981e2 0x10e021839288ab 0x70258dc29b1635)) (q (w 0x8e214dc2990536 0x6c3904b37805a 0x8f259cc015003e 0xe3a59dc1ef00fe) (w 0x17fc2d84b3d86d6 0x10e0f08042967f 0x25225a0c53109c5 0x2d025a1c42d0862))) (q (q (w 0x172c2c74b41876a 0x19343314b458b8e 0x2d2609e8312968f 0xc925a5c6050ce5) (w 0x7c1ca4b4d83fe 0x2ec2ef8294969f 0x19e418d84e896a3 0x2d561ae867496a7)) (q (w 0x16d45abc5ff0b55 0xaf416286ce96b3 0x2d761b6838e96b7 0x88630182210b55) (w 0x7c00a801b0e75 0xf442744b5f90c6 0x26a61b389a896c3 0x2d8e1e9816309cd)))) (q (q (q (w 0x237a5b2c8fb0ced 0x12ec2634b679646 0x2dae2c2859296d3 0xc425b6c2070471) (w 0x11642d04b6f85e2 0x2dc61038585152a 0x2dce2da85ff13ed 0x15aa5bac3d1080d)) (q (w 0x2c343454b7788a2 0x1bda568cad11566 0x1bea5bcc53f0a6a 0x16c25bdc53f0a6a) (w 0x2aaa5bec601079e 0x7c5664aab8976 0x17f43104acd911a 0x1744339888c96ff))) (q (q (w 0x2e0e1da84e89703 0x2d3a5c2c3db09cd 0x1ce25a7c3cd07a6 0x2e1e444801f0036) (w 0x10125c4c3d109c5 0x22ca5c5c43d0766 0xacc11248b386d2 0xffa5c6c5af0b52)) (q (w 0xffa01cc4070072 0xadc3074b8f8766 0x28425c8c6770ce6 0xecc2004b938bce) (w 0x2e5e05e81b8972b 0x11d41f684570ad9 0x2e6e1608b3c9733 0x2c4a5cecb0b071d)))))))) (q (q (q (q (q (q (q (w 0xd9c1884b138772 0x2c542b64b9f827a 0x2e8602c83c6962b 0xc3a5bbcb770add) (w 0xc4a5d1c3650416 0x1a445468ba5841e 0x16725d3c6cf0d96 0x2c545d4c453089e)) (q (w 0x2eae15d8250962b 0x15b25d6c72b0bf5 0x15742704baf8a82 0x2ece14081f49763) (w 0x133253cc5b714f1 0xf7a5dac3a70236 0xf722d2c5a508d6 0x2ede035846909be))) (q (q (w 0xe2a5dcc4870ad9 0x124c2c04bbb86d2 0x2efe3078674977b 0xf7a5e0c09d0e39) (w 0x139c2ab8bc380c2 0x18fc26a4bc589ca 0x16142e9858e978f 0x4b405081929793)) (q (w 0x2f360af84e69797 0x15aa5e7c48b0c49 0xee42ce4bd18a7a 0x17a43334bd38bd6) (w 0x2f5e1b7854317ab 0x64a5ecc1511131 0xeaa5edc18d00ba 0x3b25eec6850dca)))) (q (q (q (w 0x285c4494bdf8176 0xfcc08389de942f 0x4b438e49df8996 0x14f42b64be18256) (w 0x2f96239863697c7 0x2b8a5f3c5ef0cc1 0x50c3494be98502 0x1bec20a8a630272)) (q (w 0x2fb61ce859297d7 0x12ac31d4bef8b0a 0x2fce169862297e3 0x160234ac6950995) (w 0x14142644bf58956 0x774187450589fa 0xd9c45b4bf783b6 0xe3a5fdc13317f3))) (q (q (w 0x29c4934bfd859a 0x45c28c84cc97ff 0x300e08a816a9803 0x301625584eb0af1) (w 0x301e34084b10afd 0x6ba4f8c55713e1 0x124c2bd40bf817e 0x2cc0c74c098aae)) (q (w 0x2e3e01c8b8e9817 0x2fc425584eb0bba 0x6e4019818a981b 0x11a42734033825a) (w 0xbac56b4c0f89ca 0x304610389d495af 0x19da609c5e70b39 0xda43314c158686))))) (q (q (q (q (w 0x30661bc8ad6982f 0x1ae270806b09c9 0x138a60dc0c9038d 0xb3c4e14c1d87b2) (w 0x308603484e6983f 0x199c2d8c5e70b61 0x30961b483109847 0xd3c1804c2785d6)) (q (w 0x196a615c2eb1853 0x127c2bd4a3b9476 0x30be1b38bfc985b 0x18da618c5590af1) (w 0x57460e4c338556 0x154c2864c1d8aae 0x30de1b38a6c986b 0x100261cc3690711))) (q (q (w 0x12243114c3b8152 0xb3c3114c3d85a6 0x12a405e80ec987f 0x310e24a86389883) (w 0x20ca622c3450715 0xd741c54c47820e 0x312e1ef84e09893 0x1022626c35d0649)) (q (w 0xd3c1c54c4f8956 0x314e04e819098a3 0xb3c1c64c5582b6 0x3166475867898af) (w 0x8f462dc2fd0721 0x317e33f8af898bb 0x1922630c2a30bf5 0x2cc2044c6385f6)))) (q (q (q (w 0x319e166823c98cb 0x2f32634c33f0cb5 0x106c2b14c6b80c2 0x31be15d838898db) (w 0x2342638c35d0641 0x6b41c54c7389de 0x31d60598190835b 0x2d2a63bc35d1311)) (q (w 0xcec1c44b4b8ab6 0x31ee2768a4498f3 0x41263ec6c10429 0x1c1c361419b8336) (w 0xa042ec47078922 0x16e4055824e98ff 0x5400f87349903 0x1cd2641c8550036))) (q (q (w 0x2542642c12b025a 0x13f420a49518786 0xa8c1084c878872 0x1a4a644c59d0b42) (w 0x1d02645c1110246 0x1e0c00a801b003e 0x323e0f685da991b 0x19d261ac5231869)) (q (w 0x22d41884c9191f6 0x2e1a64ac1451927 0xc025c3c889002a 0x4fc26a4827904e) (w 0xb741264c978972 0x138a64cc0a303f6 0x183a64dc15f09da 0x135a64ec2b908de)))))) (q (q (q (q (q (w 0x327e0a9831300b2 0x2262650c44f0791 0x1bdc38c4ca38a7a 0x65c06981c6994b) (w 0x1abc3a3892b06de 0x1bdc36c81cb0e32 0x2a5c227842f0f12 0x134c5f1856b1366)) (q (w 0x2c0ee84b90c92 0x14f43e7825d03be 0x153c1b789148017 0x1d1e1678aa081a7) (w 0x259a653c21d063d 0xef42d04ca98116 0x2382655c1df03b6 0x156464d4cad82c6))) (q (q (w 0x77c0ec8bec995f 0x176438d86989963 0x164c6588435011e 0x2400287c715a6) (w 0x1612b81df03b2 0x20d2004c13f01a5 0x174c2c84257868a 0x234e46984d48e37)) (q (w 0x1f2a659c4eb0811 0x76c1da83d114ae 0x32de0428170996b 0x15b265cc36717ed) (w 0x174c5694cbb88e6 0x1edc2dd8cbb0c62 0x168465585e709a2 0x2b4e0ef81db0b3e)))) (q (q (q (w 0x15ba655ccb90f61 0xf942b44cb9890e 0x56c04d8188997b 0x310e3028c42997f) (w 0x1eb24f1c3b513c5 0x13c446c49b7936e 0x1e241a782fe91b3 0x1eb40ec81dd039a)) (q (w 0x1f1c65887b69983 0x1a0466088d91987 0x13240908788998b 0x331e3d6850f0a5a) (w 0xc0a664c34511fd 0x1eb40ee81d90242 0x33361b786669997 0x1b342f78ccf8a96))) (q (q (w 0x10cc28f870b0ca2 0x97426484cb0a02 0x33143ea85650f9e 0x19244db8769198e) (w 0x332c25c81df03ba 0x112414985e48ca3 0x334632d84498372 0x7640ee82ff068a)) (q (w 0x13c44f04cd38f5a 0x335665887c693c3 0x1ea419389e11985 0x1f644a987b10e8e) (w 0x19440838cd30cfa 0x33143ea8ccb0f12 0x1eb40ed8cc1198e 0x19464db87690972))))) (q (q (q (q (w 0x1e260c481331945 0x328e66a87b70166 0x6340c480b309e5 0x328e65187c29983) (w 0x7640ed80710471 0x1f0c65187a90f12 0x2a8416680048f13 0x1ea44db8747160e)) (q (w 0x145c23c8ca4800b 0x9742b5856d0a02 0x1b7c36c47478f9e 0x1d1c29c85330dfe) (w 0x1f2a12ec7cf04ba 0x1f5433d88c915a6 0x254c1ae87d904ba 0xc9c3d88bf70626))) (q (q (w 0x19240ed8789000a 0x26dc3b481df03ba 0x12e43d686510f86 0x7640ee8302800b) (w 0x1408381d98f5a 0x1da432887c30016 0x62a002c7bb136e 0x118c2c1400b8166)) (q (w 0x776325864883b7 0x32ea0efc42f0a41 0x32d43db425d8a62 0x139c00287bf1962) (w 0x143df8cab02be 0x2ac2328c7bb0f8e 0x56446846ff868a 0x1e26287856e8e8f)))) (q (q (q (w 0x13bc3db8cd50f75 0x1632880050f7e 0x1eb40ec811d0f75 0x196a002c0050ed2) (w 0x129431d41d98bbe 0xc9c19146518bba 0x14a451d4769843a 0x74425885808f53)) (q (w 0x1ec612b865a8f5b 0x1c41f947b78bba 0x1efe0af8c0e8f77 0x1f0e272866f0641) (w 0x1d1a3e3c67b1191 0x13ac604474789de 0x1f3e2e38c868f97 0x2b923eac327197d))) (q (q (w 0x171c55247d98c3a 0x26de13f8c8e9193 0x2d0a51dc6811819 0x1045c54aa1885e) (w 0x7b446e4aa5880a 0x322c55184c69563 0x11f423a807b125e 0x1409183ed07de)) (q (w 0x144428b84149547 0x2b962c2894495a7 0x44e00281131585 0x24b6506892d0ee9) (w 0x24bc3258c630995 0xa04013804d15c6 0x295c1f683ef0862 0x16142c78593158a))))))) (q (q (q (q (q (q (w 0x1bfc3fc4a0d800a 0x24c2561c82512e2 0xa6419880f10d52 0xc4c11b830305fe) (w 0x1410382eb1282 0x8dc13d82fe9263 0x24c610382eb1262 0xbac49880250605)) (q (w 0x7b42c282070472 0xc0a498ca950b92 0x1dc11c4b0783e6 0x145ee4b438412) (w 0x2fde33e867297bb 0x2b4a222c4450cb5 0x144b884cb1916 0x130409c84d69813))) (q (q (w 0x24fc2cf4c0d877a 0x167249fc29d0532 0x321e2c28c63877a 0x1eb259cc8791671) (w 0x8423d6c55909da 0x288c52a4c8f809a 0x1352651c32702be 0x86c1274cab8272)) (q (w 0x56439b4cb18136 0x3c0984cb582ba 0x17542c74017802e 0x32fe321839b0263) (w 0x330e0a582f30625 0x1434286a70249 0x331e13c81f8998b 0x332e2a1853d10cd)))) (q (q (q (w 0x21aa669c53d12b1 0xde448a4cd58b0a 0x281248ac1510a9e 0x335e2d98a058ba2) (w 0x33662458487108d 0x190c2c98c7f0b1d 0x76e0ed857c98ff 0x188a66dc55909d1)) (q (w 0x2f9a66ec2970546 0x156c2bf4be78c7e 0x9f44644cdf8926 0x138a670c61f0c46) (w 0x138a671c06900da 0x237a02ec05d00c2 0x164c2c884350bae 0xf445044ce5800a))) (q (q (w 0x3c04c8b949413 0x192c2a286608133 0x4fc2a384d4972b 0x33a6458866299cf) (w 0x237a675c6f50791 0x33b600285450a96 0x15aa451c2ed1145 0x260a677c56d085e)) (q (w 0x145094983800a 0x20a600288289427 0x292a545c0051515 0x143424a4b800a) (w 0x36002800c8d0b 0x24ba344c0050d11 0x14349492f800a 0x1a2e002868a8d27))))) (q (q (q (q (w 0x1b3a348c0050d21 0x1436846cf800a 0x1b2e00286ca8da3 0x1b1a347c0050d1d) (w 0x1453146c7800a 0x2c460028b1094c7 0x237a5b3c00516cd 0x145ad48df800a)) (q (w 0x986002826096b7 0x422568c00515a1 0x140944109800a 0x2bd60028af48253) (w 0x2a3258fc005163d 0x145d34a8d800a 0x2fae0028bea974f 0x322a413c005104d))) (q (q (w 0xe6c2c74005800a 0x17bc2f988829917 0x1a44361821299e3 0x33d636c871099e7) (w 0x1a4436741df83be 0x3c407981c499ef 0x2bbc16488de99f3 0x33f62b68cef19f7)) (q (w 0x1f9a67fc14f09a9 0x18d2680c85d03da 0x1a5a681c28f050e 0x341e0488d058d0a) (w 0x34261818b0703da 0x342e0fb86910d75 0x26846848233004e 0x1ab458d4d09823a)))) (q (q (q (w 0x1ab6348868b0d9e 0x2c6e0e580ad0321 0x343636586c10421 0x188a687c54b0ccd) (w 0x14046524d11890a 0x1dca652c6491622 0x21bc00f80150036 0x177425086309a27)) (q (w 0x345e34984149a2b 0x346629785271919 0x111268dc16109c9 0x7b418144458886) (w 0x94401b824a9a3b 0x47408a8796806f 0xa4c14881b88497 0x262e0f1898a8523))) (q (q (w 0x347e0ae805d0315 0xbfc180802d1a15 0x152c1db84d29a43 0xefc00286f89a47) (w 0x9b41ad4d25877a 0x7c417f426d84c6 0x34a6277891c9a4f 0x1bea662c0f11989)) (q (w 0x19e2695c5390a66 0xd3c4ec4d2d91f6 0x34be1cc8d1693b3 0x18c2698c21d0b65) (w 0x34ce2e785d10956 0x16aa69ac1ff0b65 0x143c32d4d3783fe 0x41c46e4d398b9e)))))) (q (q (q (q (q (w 0x4cc11781891a77 0x1c417583111282 0x34f60f6823c845f 0xf2269fc5311701) (w 0xc8a6a0c6fb0de2 0x3fc0c94d4382be 0x56c37140ff8322 0x81c4a04d4582ae)) (q (w 0x2ce40f689769a8f 0x108c20e865b0a1e 0x5b26a4c5cf084e 0x2bb42464d4b823a) (w 0x2e5429d854b0862 0x17a452688d30c46 0x174433a44318b8a 0x3536103823a8a97))) (q (q (w 0x2154404811d1a91 0x353e08e89009a93 0x33aa6a8c5d10b51 0x191c4da4ceb8d26) (w 0x270440f49b58626 0x16a40ff821d076a 0x174459488630b56 0x2ce40448d3c9383)) (q (w 0x108c20e85b5108a 0x34dc11d4b39884e 0x19e44464d378ba2 0x35166a283209aa7) (w 0x2862112c0690449 0x57c0c8406980d2 0xaec495888c9433 0x4b409583949aab)))) (q (q (q (w 0x1f1a6abc1cb0316 0xaec6aa838f06ba 0x3566137826905ce 0x29da62ccc591119) (w 0x252c42a4d5b8ba2 0x357e15d892a9abb 0x316615d85d118b2 0x339435f827f0d8d)) (q (w 0x17c431e864b0426 0x199c46b80550bde 0x26b44598c391646 0x165c15d85c506d2) (w 0x21e462c85310456 0x35866ac85b71112 0xc726b1c2bb1385 0x8746ad824711d6))) (q (q (w 0xaec5db8d63103e 0x34c26b2cc591ab2 0x35844464d678ba2 0x174413485ad19ae) (w 0x359c40f82730fa6 0x9042d447d39ab2 0x1f4e6ac85d10fa6 0xed4298894d10a9)) (q (w 0x359462c83d110c6 0x134421847d38fa6 0x199c31e8c630b3a 0xb8c44485e9115e) (w 0x1f4c44082bb0ec2 0x25361b3881e8863 0x11cc31786251111 0x2cb44974c598576))))) (q (q (q (q (w 0x335e3c1816b162a 0x21ba6acc2fd0999 0x171427584ef19ae 0x335e3e988810b0a) (w 0x35863e98b151101 0x2b8c2f6820d1421 0x12ec2e288df125e 0x1a3c1b688ae841b)) (q (w 0x1a04385888d1112 0x3584437851f0cfa 0x143c21c865b041a 0x132c266863f0976) (w 0x164c2c782fd03e6 0x22042c285cf0b8a 0xd341a783450fa6 0x1022106c855068e))) (q (q (w 0x1a0417484ad0162 0x9a429684eb0cb6 0x25da6b0c5cf04de 0x17b40838ce50a22) (w 0x188c2c681b90bd6 0x11cc62c80e101be 0x222417480b10812 0xaec2e2826f04d2)) (q (w 0xe5c3e988810b0a 0x167206fc39d108a 0xffc55783b51426 0x37c33d862f111a) (w 0x22042c285cf0cb6 0x21141d183970fa6 0x25d431840df873a 0x34fa070c5cf0ba2)))) (q (q (q (w 0x11cc1da8569158a 0xba40588409080a 0x143c32980e11112 0x2204137826901be) (w 0xe7442283970fa6 0x207c1b288de81bf 0x13241ae83250a22 0x335c1c78b150266)) (q (w 0x13bc3c1811d02d6 0x21146b0886f01be 0xe5c1ce83a70746 0xd1c3d18855041a) (w 0x17141a2834f069a 0x220443c85850576 0x156433c40df8fa6 0xdbc446462f8ba2))) (q (q (w 0x37c1c84cd78c5e 0x19f433a40df8576 0x17441ae836f111a 0xba406884309a7f) (w 0x196c33e8681111a 0xd141a787a30a5a 0x9bc1348d3f0712 0x19e2218c2bb0b9e)) (q (w 0xdbc4468d618ac2 0x218c218898906ba 0x109c21185d101be 0xa0c2c840df9012) (w 0x270c40f443184fe 0xf402081ae9acb 0x1062e889ec807b 0x6be1a3834d0da1))))))))) (q (q (q (q (q (q (q (q (w 0x2a2a6b4c0af080d 0x2dea6b5c2ed05de 0x1ac6254d6d8d16 0x81c58089209897) (w 0xf1c34986f49adf 0x35ce1c183249ae3 0x35d6139826f02c2 0x2b926b4c4ef1ad1)) (q (w 0x4cc1924d77873a 0xe3c0b78d7986ba 0x37c3f882bb0116 0x108c0af85609af7) (w 0x31dc33c8325084e 0x17442b28d7b0f06 0x18c26bdcd5f111a 0x173c2e884b10cfe))) (q (q (w 0x285e1de8a169afb 0x21bc15d8d7b1ac9 0xb9c6af888d1afa 0x9bc13480df05ca) (w 0x3416682808e9acb 0x173c257867b0c61 0x22346b288450ba2 0x37c17282e71abe)) (q (w 0x19d206fc26f04d2 0x35ee2e88d6598ee 0x26226bec12b0dc5 0x9bc173824714a6) (w 0x37c6bd862d04d2 0x1b2a06fc989129a 0x25360fa862d8d72 0x8f2529c5d116a9)))) (q (q (q (w 0x2f0c0c54b558116 0x37c6aa4bc389ce 0x3556545823681bf 0x17e02f823f044d) (w 0x8a211fc06d1841 0x35ea610cce30636 0x89a6bdc2e70cfe 0xed44fa82e50132)) (q (w 0x220420e826914ae 0x1f4c06f805f03fe 0xf7a172c4ab04de 0x353c3c14d7f80da) (w 0xec427584f110c6 0x353e42a841d072e 0x1e8c29686810cb5 0x173c1c8882b068a))) (q (q (w 0xef44224d818576 0x360e27684f110c6 0x17a44448d811011 0x37c0ff88791422) (w 0x101a6c0c7d31102 0xba417384ad0482 0x9bc02f826905ca 0x1f4c4408a57076a)) (q (w 0x8a2172c0df03fe 0x218c2ac8ce31936 0x360c1728845077a 0x9bc43c8a57076a) (w 0x1f4c44080df03fe 0x18ba114cd81111a 0x223415d84f711d6 0x35ea114c2291b02))))) (q (q (q (q (w 0x37c13782690482 0x34ca671cd81111a 0x353c4044d338cfe 0x34cc17484ad0806) (w 0x21e452b83b519c6 0x17c0ff82690452 0x1f4c440826f01be 0x8a64378d81111a)) (q (w 0x15643178c211479 0x21146bf83bd10c6 0x108c13782e514ae 0x1f4c44080df03fe) (w 0x8a44378d81111a 0x83443c422990f2 0x222469c80e0841b 0x8a415d862518b2))) (q (q (w 0x17b446f40e188e6 0xba62e28ae305cb 0x38417485110add 0xe5c1d1840308e6) (w 0xd142188347041a 0x161442a826f00be 0x295c1da8a1108b2 0x1f4c44088790452)) (q (w 0xaec1c880df03fe 0xe74106839080bf 0x215415d805f108a 0x253c3f8824110f2) (w 0x21e406f81ff0576 0x2a64446405f9012 0x38641a888c81bf 0x2c3a106c52d0f45)))) (q (q (q (w 0xa7c46f422983da 0x18be29d89588483 0x1b0a3e1c15f0f85 0x14ec33247d38d22) (w 0x190c6314a3d86d2 0xe742c74a999126 0x316608e8a889843 0x237a671c0ad0ec1)) (q (w 0x132a699c5d70baa 0x42c5d34d4f873a 0x14ec27188629af7 0x5bc2b681330a62) (w 0x12bc3f88761010a 0x18cc2dd83f707fa 0x173c2e8863708e6 0x9fc36543f780be))) (q (q (w 0x5a454688dd0602 0xff617585c50102 0x28426c0c13702d5 0x2ecc2c74d8583fe) (w 0xe745444bb38b26 0x15142694d87823a 0x1c7a2a2c3bd097e 0xb1411e4d898d1e)) (q (w 0x2bb42484d8b83d2 0x7bc1d3859295db 0x8241e28a569b1b 0x5ac07c868a8413) (w 0x2abc08e89a10df6 0x10d442a85c5161a 0x7b45728b0f1686 0x22042c28b151012)))))) (q (q (q (q (q (w 0x174431a85b510f2 0x22343f8805f0b9e 0x1a0443788450cf6 0x4226c7c7831112) (w 0x5c4029802b0876 0x21406c80db0476 0x1d8427e853f059a 0x11cc257856f0ada)) (q (w 0x22343f885c51b1e 0x2224340886f0cf6 0x15ba015c8450f06 0x363e23e83f30866) (w 0xac1f185970b81 0x1a2c02a89bc9b23 0x2dec5718aeb1012 0x22c2e285350a7e))) (q (q (w 0x2d7229ac87901e2 0x192c37b8b6716b6 0x2c8c2b684751306 0x364443c8d8b0a6a) (w 0x5bc33d888d0b8a 0x1fc40458d8f02e2 0x1a0443787830056 0xbc6b645359112)) (q (w 0x25ac1f9856d00ae 0x363c29a863508e6 0x22c0b7817101e2 0x1a04446886f0056) (w 0x173c2e285d10cf6 0x1fc43c1888900be 0xbf40d582608057 0x36c198827f06da)))) (q (q (q (w 0xe441c78171047a 0x352206dc2cd0b8a 0x36c4468a53127a 0x12c43b0892d059a) (w 0x18dc23987f10956 0x17c2e785d10056 0x211206dc7831112 0x21545658b8107ee)) (q (w 0x21bc2b6853110f2 0xac31b847301b6 0x17c2e785d10fe2 0x2022015c7831112) (w 0x5c442a80db823a 0xeac26588548357 0x3ec09b8c890b0a 0x1bc4345816b078e))) (q (q (w 0x2dec08486c10dd2 0x14ec29f84fd0b8a 0x3ec28b885481f7 0x22040d5807d00e6) (w 0x1d8429d88631652 0x11cc257856f0ada 0x174442285bb0c6a 0x3ee115805f0b9e)) (q (w 0x1a2c1d0802d0b25 0x5bc0b88b2d01e2 0x43426541ab8b0a 0x21542e2892f073a) (w 0x6ac04080790d16 0x15ba1fbc5c516f6 0xe6e23e839b164e 0x5aa29acaaf10a9))))) (q (q (q (q (w 0xfa40848c89151a 0x1b0c0d5808100f2 0x15ac29a86f70df6 0x2c541cd83f70ada) (w 0x1b520d5c5c50b0a 0xb5404080790d12 0x2b2413d83f107ef 0xe3c1c58aa9076a)) (q (w 0x12d41b48d5101a2 0x356c31a881f08e6 0x21e40d588810b6e 0x10742e880fb07c6) (w 0x8ac02f85cf0846 0x1a04437867b111a 0xe7442a40fb9112 0x12c43b0808707e6))) (q (q (w 0x37c2b644b588e6 0x21e425a886f0356 0x16dc23988451102 0x3ec31986370b76) (w 0x1744444802b0456 0xae3c1805f0b9e 0x1fc206fc363168d 0xfca07dc02b1372)) (q (w 0x12b42bd41ab8116 0x14d63688a90896b 0x24b636582050d15 0x315a49ec2cf0c49) (w 0x35241a2854b06ba 0x1e0c3f8802b0cfa 0x152e43780fb111a 0x3ec44685d1131d)))) (q (q (q (w 0x144412040fb8a62 0x202442a834d129e 0x33bc23c833110f2 0x17142b5856d0722) (w 0x906015854b0fe2 0x152e09c81430d25 0xe3c07d8241071d 0x3ee01587f1059e)) (q (w 0x294a120c34d1011 0x325c42a49bd8cfa 0xd7466b4a538f06 0x35261a2865a99af) (w 0x294c4318cd7071d 0x322c4224d5190de 0x237c6ad85b910f2 0x17a42f786191102))) (q (q (w 0x199c591863d0c96 0xb2c07d85c50cca 0x102645c02b0586 0x15410940418cfa) (w 0x322c40f89ad1162 0x2c8c2f486c70d7e 0x8ac2e286650cce 0xac16182cb01f6)) (q (w 0x218c020888d1a7e 0x1064378d5114a6 0xe22458c5b91381 0x9041c849c18596) (w 0x2a5c42a4a538596 0xd845298c8b91be 0x15b4677847906d6 0x34fe020802b0b8a))))))) (q (q (q (q (q (q (w 0xed443c89971089 0xac07d8d671162 0xd1c40440fb8f06 0xb0c288847911be) (w 0x15b4677838b0596 0xac2e2838f0ad6 0x10642a8d3f0082 0x109c21185611701)) (q (w 0x22c61618cec8ac3 0x22324cbc5d117ed 0x10429889970a9e 0x11fc37b499790de) (w 0xed44228d5d08a2 0x1394274887909d6 0xb0c40483470d9e 0x335c1c5838f0482))) (q (q (w 0x1414298802b0b8a 0x36c0b581330082 0x21bc4cb88630f06 0xff61fe8d0881b7) (w 0x1b3a06dc0db10a9 0x2de41a282c31146 0x145c69c8a530c46 0x1e0c02085c50ace)) (q (w 0xac30a865d0d06 0xc449746838aca 0x132426689770902 0x14fc2f486830ade) (w 0x10407d88810b8a 0x4740b581710096 0x3ee3c1802b1012 0x237a341c5170add)))) (q (q (q (w 0x15041a683470586 0x14141ae838b071e 0x2024446811d0cf2 0x14c42e285d101f6) (w 0xac3c186df0082 0x5c402a83fc8083 0xbac4a08897068e 0xb0c5368809023a)) (q (w 0xe2c1c78aa90596 0x1e0c020881f06ce 0x26d2015c0db0056 0x1060a2804f009a) (w 0x13da015c02b10a9 0x36e2bf857d095a 0x1afa07dc0590d25 0x10bc31243fd8d8e))) (q (q (w 0xff61fe82128f07 0xd8c36749978be2 0x286c45749b586da 0x7fc2d5888094a7) (w 0x21e42e1894f1aee 0x18543f885d119af 0x267443c4ced908a 0x21e2684c32503fe)) (q (w 0x4b43d1834f1236 0x220269fc02b020e 0x22459c83f1077a 0x12c44228761059a) (w 0x18cc31b84730956 0x17c2e785d10d02 0x211466b88549aa3 0x1fc401585d109e2))))) (q (q (q (q (w 0x198c22e87ce99af 0x190417789ab0d26 0x22ec4808303074e 0x335c0c581070f6a) (w 0x7b411e8071009a 0xdbc42a8879129e 0x1fc46a88889059e 0x21bc404802b064e)) (q (w 0x8ac1678cd69ab7 0x22ba66bc6151012 0x168c31e81ff1492 0x21142f48d8318c6) (w 0x1fc2524c02b09e2 0x29244408d6719ae 0xac21184f107ba 0x22c44d54d5d899e))) (q (q (w 0x21e41ae81f10712 0xc14176851d1a8a 0x21541a789d91176 0x1b8c083812b0f46) (w 0x17146ae8035031a 0x2832458c8090056 0xe746318a590b36 0x12e444085851a46)) (q (w 0x21542db8879108a 0x18cc31b87f10956 0x17142e886811aa2 0x2836404805f0b9e) (w 0x356c51cca3910a9 0x7f41244d518056 0x22043f882230136 0x17c1348a4919ae)))) (q (q (q (w 0x22020fec00f0056 0x1fc41668a430b66 0x18404a809b0ec2 0x31540c88069108a) (w 0xac2e888b103fa 0x22240158d511472 0x24aa034c86f141a 0x7443b081fd85a6)) (q (w 0x338c0c548b18056 0x20cc61c810705a6 0xda418881330056 0x245440f4a3985d6) (w 0x283444488b100d2 0xc5c684406990de 0xc9c3f8815f1aea 0x2a467643178056))) (q (q (w 0x1b8c69f88550316 0x1fc4167802b09da 0x9bc11f8d72941b 0xac0af84ed04e6) (w 0x19741938317141a 0x22c4015815f1012 0xd41c18d44862f 0x9cc13788b1062e)) (q (w 0xac0af84ed0cba 0xb3459c85c0806b 0x2f140c843178fe2 0x1706015815f09da) (w 0x7342bb835b0cb5 0xc5c19385b70b82 0x18dc25584b10ec2 0xd444486810c66)))))) (q (q (q (q (q (w 0x173c13985d104d2 0xd6404802b00be 0x14c456289970ccd 0x2afc2728879076a) (w 0x8ac51c8241068e 0x4cc01584ed0b8a 0xbac1b4831100aa 0x906458880912a6)) (q (w 0x34dc2d983d10b85 0x351c167822f1102 0x22c412087f10652 0x7fc01585d10c2a) (w 0xd440f836912a6 0xd14623422f9012 0x14b42db865b1786 0x27643d18317039a))) (q (q (w 0x12ac25888550ec2 0x222434086330c6e 0xda41888133045e 0x13b401a881f05d6) (w 0x108c2e8806910c6 0x2024015805f0b9e 0x3040dc403590de 0x1a622c841480bf)) (q (w 0x196a117c1331849 0x173c1a2834f041a 0x202433e89bd0716 0xd601a888d10de) (w 0x1d82106c4ed13cd 0x167a120c56d090e 0x17a450083178c7a 0x170622988de86b7)))) (q (q (q (w 0x2a3c1a68add19de 0x20d44958be30cce 0x14ec2e28b2306de 0x173e4048035111a) (w 0x108c2e8835d1ac1 0x15942e784cf084e 0x19ec4444427806a 0x322a437c38f059e)) (q (w 0x11e413d82c3068e 0x2f8c1c7838b19de 0x14f42e2867b1112 0x173c32e84cf0ac2) (w 0xd440484270aca 0x15863218b14884f 0x14f40a888b51059 0xe2411689408b9f))) (q (q (w 0xa7c153859e9163 0x1fc41938320932f 0x218c015815f138a 0x26f6444835d084e) (w 0x1744070867b0ce9 0x3861c589bd06ba 0x3860708891103d 0x19e444084df0b65)) (q (w 0x8bc189888d040e 0x9bc2e88133044a 0x302a112c81f0fe2 0x2c54174422f89de) (w 0x7b42c28b0f0b3a 0x31cc43c83b51102 0x15ac677851109ce 0x109c431802b09de))))) (q (q (q (q (w 0x38442a8347069a 0x2c7a174c809006a 0x7fc11b899d057a 0x2a8c28b83b50b66) (w 0x22043218751098e 0xe746bb89450b2a 0xd42e285d103da 0x21541a3834d10f2)) (q (w 0x22063f8880901c2 0x220442282e90fe1 0x207c175822485d3 0x9bc174815f0702) (w 0x109c431802b04e6 0x13bc47242259012 0xc9c65642e98056 0x33742ec48818056))) (q (q (w 0x1a2c23a87230d96 0x190c25e892f0b1e 0x256c58384cb0a2e 0xbac4a08879073a) (w 0x2114440881f06ce 0x4ac371804705d2 0xac2e28107025a 0xd1c1a6842710c6)) (q (w 0xd442a834f0f46 0x2e6c23d88de85d3 0x72c288876110f3 0x62c2b5856d19de) (w 0xac2e284ef0166 0xc9c6a248e5806a 0x34e42b549458056 0x27441ef8b530cde)))) (q (q (q (w 0x1b8c082890b0646 0xd4211826f0ba2 0x22044a2802b064e 0xac0e582408847) (w 0x29c0c44241806a 0x90401583270846 0xa5c46f4241908a 0x33bc1c7851108ea)) (q (w 0xd42e2856b0ada 0x90440f83671282 0x218c17488e5108a 0xd1c1a68345084e) (w 0x38442a834f0f46 0x207a070c2251012 0x384099815f17f2 0x109c431802b1012))) (q (q (w 0x896239840081c3 0x232a120c4ef09c9 0x150c6a942e9873a 0x9bc2e883810847) (w 0x384298803504e6 0x17441ae842284df 0x9ce01a80e10a62 0x108e015812d1af9)) (q (w 0x150c446886f1701 0x9cc01a80e10a62 0x191c4aa42738fe2 0x174433c45c593b2) (w 0x108a2e8c0e10a62 0x121c3c444239102 0x2b406087610372 0x10741348189014e)))))))) (q (q (q (q (q (q (q (w 0x2222060c0350056 0xd741c7867b05a6 0x150c4468b810ba2 0x14c401581cb0ec2) (w 0x3512070c03501c2 0x29c1a2838b06ba 0x211407081890182 0xac1938423045e)) (q (w 0x306139842710c6 0x9ba070c4ef0015 0x171440440c18182 0x215401a80c10f46) (w 0xd40af826e806b 0xae015842710c6 0x1b3a01ac1230d15 0x8ea060c6f703d2))) (q (q (w 0x8be1e4804f00b2 0x9a622e84510c45 0x9be1c883511369 0x226426980571989) (w 0x7bc11e42738972 0x19f433b441d804a 0x1a4c1e284d68847 0x26d468744278a96)) (q (w 0x17461d589370dd6 0xbd419c83330711 0xe8c59384c68673 0x97c36486488dc7) (w 0x11642fd425f8b9a 0x2c3c1168a1114ae 0x2c2c394873315e6 0x1d8628086488d93)))) (q (q (q (w 0x284411b81e91425 0x1b64388851e8f13 0x141438a851e8f47 0x10cc26b84d30a96) (w 0x1fc625c84c90996 0x242404c40f0a3d 0xd541c3481f8d3a 0x97a42ac29f108b)) (q (w 0x1dc0b748638b96 0x422440c14310df 0xefc5508b4509fa 0x12e4565839d12e2) (w 0x1bea444c4570236 0x33bc2b5844f0a22 0x223625c856d09a6 0x2b4c465caa10add))) (q (q (w 0x10541d184c691cb 0x345a4a2c69315a6 0x81c54a8cc30b92 0x115c4448cea92b7) (w 0x852444c10d0236 0x26f611c823d052e 0x1fc438584570d99 0x132c21985050a3e)) (q (w 0x2b4a3f8c4b90992 0x132429c816b0a96 0x16411c49d18972 0x28e6385851e941b) (w 0x7e411d82550429 0x221a521c9bd198e 0x34ac28f4a498c3e 0x2afe38c86489547))))) (q (q (q (q (w 0x1a4435f86bb1485 0x331c11d4acb8d12 0xf9c5ee4af38472 0xa40b84b398052) (w 0x12e426589d116a7 0x2e06169862493a3 0xe3a5e2c42d0add 0x9be5918b5b04de)) (q (w 0x7b4605c34f0609 0x315659c8170988f 0x147a645c59b0ccd 0x22043494cad8826) (w 0x330e6738807082a 0x1b8c2c2886f1111 0x4fc26b84571986 0x200c08e810d0972))) (q (q (w 0x2c344d88c97023a 0x2226227856c90df 0x7c41824b0d95a6 0x14040344cc3869a) (w 0x1a444da86650cce 0xe9c661854b00d3 0x50c09c8433023a 0x21bc4b087dc8287)) (q (w 0x335e28089dc998f 0x1b3451c86f704dd 0x338e34088d89473 0x335c51c8459199d) (w 0x132c26984c90866 0xb3c3644a398972 0x3e434886930672 0x215219cc5850c92)))) (q (q (q (w 0x8dc10a825904aa 0x162c4de808f059a 0x192436e86c50d3a 0xf2407c86ef0dea) (w 0x23e02b833919d6 0x211212cc43309a6 0xbc45ad823703d2 0x161410386490612)) (q (w 0x52c3488ceb0dc2 0x1454269805704b2 0x331c25c840f0a02 0x9661ce83a71132) (w 0x2842184ccc70edd 0x17ec19ccb0f045a 0xffa364c2cf15ce 0xe1a36ec5b50956))) (q (q (w 0x30fc40546e196b6 0xf0c40286dd108b 0x21561da844f08b2 0x1054667c1490d25) (w 0x20044c084f110aa 0x134c02b8433072e 0x28e412c83a71132 0xc2425c84c90996)) (q (w 0x97c4ad8cea84b3 0x172c32480f9001a 0x9642e684110826 0x132c21983a7073a) (w 0x12e426980570992 0x1b0452142599132 0x97e36686fb0d6a 0xc26324830b15e5)))))) (q (q (q (q (q (w 0x1be435a86c51485 0x140412f430b8b0e 0x2b2c07c830b0c92 0x1aec280830884bf) (w 0x24cc5ee43098df2 0xc2e59c83bd040e 0x161e1cf83b71a2d 0x187a12cc2591005)) (q (w 0x1a4418448558bb6 0x12e41cf85870d26 0x15c0a5830b1672 0xb3c54f43098866) (w 0x1a634980688617 0x2c8c15e888911bd 0xf0c10188de9267 0x28e663e86ca92b7))) (q (q (w 0xe42499c2c51265 0x16143c4895b0862 0x22246a047898a22 0x2c8c49987891487) (w 0x226425c84d300ae 0x1e261ce84330a22 0x1bdc6a087310d91 0x113c5f146c9857a)) (q (w 0x31e2364c6c91267 0x1bdc0478719066e 0x23e02b86c91266 0x2232364c3370c91) (w 0x23c0a587198d16 0x12e426980570866 0xe9c28c85111132 0x23e6638789073a)))) (q (q (q (w 0xedc1f3830904bd 0x10cc25c8893073e 0xb3c247425f80ae 0xc45f1823d059a) (w 0x1b3449b87030052 0x24cc184c5110866 0x12e4269808f04be 0x132c12c88071132)) (q (w 0x345a047c4b90992 0x47e08f85150a3a 0x8f212cc025166d 0x322a12fc025005a) (w 0x1b2c36089bd06de 0x97c11c82bd058a 0x123e02b8025005a 0x1c0e2e685cb0c91))) (q (q (w 0x187a3c4c6bf1379 0x1b2a499c44f08b2 0xd3418242bf857e 0xe144d54af383ce) (w 0xc41818305047a 0xa8c3654b378052 0x199c17e834d046e 0x1a445ad836f0712)) (q (w 0x322e09181110d16 0x2bcc2198b3700d1 0x1a4413740698996 0x3c402b848f198a) (w 0x23c4038bd91646 0x226425c84d3198e 0x79c13d830484df 0x123c56e86ca891f))))) (q (q (q (q (w 0x11643258414891f 0x2ce259bc6670cca 0xc1411e86450862 0xdec36581e70606) (w 0xdee591848f166e 0xaf41c286d1166d 0x192c22c87a2891f 0x8ea59cc6650cce)) (q (w 0xeac1f383bd042a 0x26d436586eb0d82 0x123e2478b3906da 0x22ac2c383731205) (w 0x23740f681e717ba 0x134c02b82eb0296 0x132426584331132 0x7b42474cd78972))) (q (q (w 0xbbc181830113b2 0x335c5918af300d2 0x2c8444c84d300ae 0x12e426484cb0866) (w 0x123c0018068891f 0x12e426980570992 0x322a247cb211132 0x34940ee4c8b9646)) (q (w 0x12e41ce83990b0e 0x322c24741dd8222 0x134c02b826f1642 0x2b2a247c8990972) (w 0x1762565c02f073a 0x7b43da83050506 0x132c219837a9917 0x15c349868b0992)))) (q (q (q (w 0xdee44c84b909a6 0x131c3fc86ff1049 0x335e2f886668dff 0x33b61f383bd1379) (w 0x22ae17581e71155 0xe9c18182ef06f5 0x342625c84cb03da 0x1a2455c1ed1155)) (q (w 0x26f2034c30305de 0x8e4365895b0d82 0x2254449893692b7 0x19341988664912b) (w 0x26d415186669a1f 0x237c1f38add0476 0x14445908d410dee 0x1742695cd0f0a2e))) (q (q (w 0x22546958459076e 0x79c1bd82ef0602 0x2264269805703d6 0x342428b85110996) (w 0x1a459084b90992 0x134c02b8b210992 0x2c32034c8990972 0x142b5837b9642)) (q (w 0x12e4269805700d2 0x1a6247826f1132 0x1b2c5ad836b0711 0x192417682f704df) (w 0xef42c386fd0a02 0x7b4345869117ba 0x15c21984b903d6 0x33b4682823c891f))))))) (q (q (q (q (q (q (w 0x1b2c35f8b5b1736 0x15c34586890d22 0x103c2818c1a8ba3 0xb341c2895b0d4a) (w 0x8e411e829716b6 0xc1417685d10052 0x10cc579848f0606 0x134c26484cb00ae)) (q (w 0x1bf2207c8990972 0x123e1db83bd0dee 0xedc24786f7157d 0x22640a4840e8d4b) (w 0x171c3da8876881f 0x103e663808f081e 0x9be348868b04dd 0x140c13783610679))) (q (q (w 0x79c09181110a02 0x236237ec2fd05f6 0x14043804895839a 0x236617f8649068e) (w 0x176a4adc40d1959 0xb1c15f4c1b8872 0x21a4296879c857f 0x20f42968794995b)) (q (w 0x2d6c142826e9a13 0x9be34882ed05f2 0xafc14b8d050471 0x1b2a142c68b0d96) (w 0x8ea15fc36106d6 0x71c06282a11a0a 0xe1c1a481a50d96 0x2b2a062c68b057e)))) (q (q (q (w 0xfca565c3bd07ce 0x147c1c4842f0466 0x79c17e86fd057e 0x131400287150242) (w 0xe241b582148467 0xbb417c8b5b046e 0x12e411988d90dfb 0x256c69283bd000a)) (q (w 0x8ce09080050e2a 0xbf446cc2bf0715 0x48c695c68b03ce 0x1438a895b01e2) (w 0x202269bc12100ae 0xbe41c8440b8816 0x202611b85990c92 0xafc1a382ed0679))) (q (q (w 0x140c40482c516b6 0x34e6348868b0a02 0xd341a38b5b1aa9 0x10ec21c826f05fe) (w 0x256c3488d390a3e 0x34dc4adc40b19d6 0x1a2c09084b90466 0x1afc00287150d22)) (q (w 0x3c402b81230d12 0xfa466e899c8467 0xd1c4ad85d90d96 0x209458e89bd069a) (w 0x7b45a287f915ca 0x48425c84c50466 0x1439487150d16 0x15c09186890d7e))))) (q (q (q (q (w 0x193c370423381e2 0x1c0c3248587057e 0x33b40f382fb05fa 0x1a2c25c8d250732) (w 0x48c34486bf0d22 0x193e0788d2a87d3 0x17461a683470ba1 0x10dc327826f05fe)) (q (w 0xfa45ee840d086a 0x9be02b80f10246 0xbb437e8b5b1011 0x2bf42e882ff0c82) (w 0x8cc263826f03da 0x1a2435f86910972 0x8ce07880570246 0x9be14f82a1038d))) (q (q (w 0xa865458285046d 0x103c0348cc70465 0x1a644c84b909a6 0xb34167842f0e0d) (w 0xb412f83f3137a 0x201c08f8273004a 0xedc1de8acb098e 0xd241c542338972)) (q (w 0x31415f8b5b07d3 0xe42062c6910d16 0x31421bc2c506a2 0x3c4139800d10c6) (w 0x226425c84d300ae 0x13c40e8891c801b 0x20043b787fb0e9a 0x8cc006825f059a)))) (q (q (q (w 0x3c40998107198e 0x12e42698057081e 0x2f72006c0691132 0x1a626484cb0866) (w 0x31628083370e01 0x8ce09181eb11b9 0x97e187833b0c91 0x2b4a006cbd90019)) (q (w 0xcee265800510ee 0x12e419d83e50ad9 0x131a19dc3b700ae 0xcee25c833b197a) (w 0xbbc35286c90601 0x132c25c848f0b0e 0x144428b8ad3000a 0x134a207c3b70972))) (q (q (w 0xcee25c88990676 0x12e426988890611 0x1c62184c33b10ee 0x15c078848f8246) (w 0x22642e8c4b909a6 0x226443b85d08c9f 0xc2625c83090996 0x48c5ee842d0ad1)) (q (w 0xc2426484c701e2 0x226425c84d300ae 0xc26401800d0676 0x253c6508cdd1915) (w 0x1b3c14286f50e52 0xbb434986910542 0xe9c1ce828305de 0x1ed418183050a2e)))))) (q (q (q (q (q (w 0x7b457e84c90996 0x134c44c80570c9e 0x331c00681ed15fa 0x2b9a142c3090972) (w 0x107457582cf1112 0x144428b851904e6 0x23c184800d198e 0x23e25c84d3050a)) (q (w 0x36047856b0019 0x1c440f58c0b0a3d 0x53c20a86d90d26 0x23e43b854d0292) (w 0x9ce33e867b10e1 0x27641c382ed16b5 0x19dc28f835d069e 0x19f437b86d90e22))) (q (q (w 0x135c22b886910ee 0x10cc2828531011e 0x14f425c84cb0992 0x250c32d408f90fa) (w 0x2fdc2bf86070c52 0x21ec3ce8cad039a 0x9cc434877d0f92 0x14b43d042858056)) (q (w 0xefc2c342a190da 0x14c414243098732 0x1219dc53d0242 0xc2420a84d7029e) (w 0x107608884b90732 0x10722c3c4f117e9 0x23a20ec54d0a8e 0x21f4663800d0676)))) (q (q (q (w 0x14e4389840a811f 0x1764571834f0e4e 0x14145798305163a 0x7b425c84c90f6a) (w 0x193e29688948677 0x53c26b804f1419 0x151c20a80050d4b 0x1b261d184b90a9a)) (q (w 0x2bf425c82730dfe 0x3419d853d03da 0x1bfc3278a688dc3 0x1a944a246fd8d02) (w 0x1bf443985390a66 0x1b843c3888f0f4e 0xcec09081230222 0x12e404781ed15fa))) (q (q (w 0xe2a047c00d198e 0x153c006433b936a 0x20ac3d1408f811e 0x10cc46486250ace) (w 0x1324265850515e6 0x1b8616782690616 0x10b437ec4350c49 0x48c134841d126e)) (q (w 0x10e43c146ff8a8e 0x1bfc26387038f46 0x48413484b90a8e 0x9a427e87028dff) (w 0x1c1e16786fe8e07 0x1bf654886fd0829 0x1c460028c5b0d49 0xb3c134830b0dfa))))) (q (q (q (q (w 0x1c6629984b90dc2 0x1c64263871115a5 0x1b8416782690616 0xc2c37087070972) (w 0x23e047800d0972 0x15f2370c14f09ad 0xbbc34947078a5a 0x1ed418183a70f9e)) (q (w 0x15340f684c90996 0x2bf436447118972 0x12e40f686a50e22 0x2c7427e8aa28d93) (w 0x1a2c38a86c9098e 0x4840918111000a 0x7b457e86a50e22 0x23e00684b9011e))) (q (q (w 0x105207ec14b01f9 0xfba352c0050a9a 0x221a364c3bf00f6 0x1a04405430b8616) (w 0xefc37047119002 0x205c34088208dc3 0x47e087811e8e33 0x2fda3c1c08f1005)) (q (w 0x52c55348098c16 0x222601283f290c7 0x22a213ac02b04e9 0xac48648958056) (w 0x243601589429153 0x295247dc02b11f5 0xac45f49378056 0x560158014917f)))) (q (q (q (w 0x7a00dc02b0035 0xac052401f8056 0x250e0158b4e814b 0x32424a2c02b16c9) (w 0xac651495b8056 0x28360158d2c937b 0x97a015c02b1315 0xa742fe425f85e2)) (q (w 0x6960d281c09317 0xe4252ac0150f25 0xd943674aa3858a 0x1e0e1158782954f) (w 0x69426b8299045d 0x1a2c0638209029e 0x31e37d88df0de2 0x320d2c11f0995))) (q (q (w 0x1cf2117c22b0a7a 0x2112565c015003e 0x31a422c4730956 0x43c1c383510692) (w 0x7343a6878f059a 0xd74422858103a2 0x13c45fb86770bce 0x1fec33e854d0a8e)) (q (w 0x23c400876f101a 0x8bc006853110de 0xe8c1d389710992 0x1e0c25c822b098e) (w 0x2b9e2f48c3e818f 0x8ac006854f018d 0x30fc5078804818f 0x179c3718aa10b0a)))))))))) (q (w 0x13c44228578941f 0x1b2408f8a20908b 0x1e8c42287fb1302 0x15345fb85e7141e) (w 0x1dbc400880d0cfa 0x14c4437808f0972 0x13f4287822f0f06 0x31e115800d018e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1842018980395655174),(4,8523538457),(5,65289410611503914898604180),(6,756656420283916329),(10,119860593524869),(11,10470203527),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(21,1040433780048076967),(25,544758906216522944908151144581),(26,14647097629632178044934),(27,8560118009301034123397),(28,8560262142083443769477),(30,66498963746517840032841861),(32,391843405828792327),(33,108312969494662),(46,999917878961578119),(47,4462635249165255850931743397904516),(50,13825794191),(52,247613700556333164107648778244),(53,122060287959175),(71,756652571858739241),(76,65289669023569476798521479),(82,539803519761609985081052635269),(95,544759511306622050728527675525),(96,2150185509078721687464053985058853),(98,1837537925454864445),(99,567511833004122153),(105,8523538454),(109,633893310382813301942974087313),(111,8523726907),(112,64987179156600257604927636),(125,1842011282874712068),(126,26297162090371741957390355),(127,7969822190145161552008),(128,102265387180181),(132,2150165702038093121361511979204612),(137,1823973793681547270),(143,32039965697034234332618758),(148,25389360799404313821626372),(152,508962289807368260),(161,1416241616613679270966477313500772559673827351),(205,986374640124461203),(210,262471398990122488992511533062),(213,360328106927792153),(214,51131451678741),(215,1842030525804879918),(218,40133852315665),(236,1153054010523484333),(237,9445746396616225054880),(238,172881056431560996964600073951994576019462),(239,262471399174598938578800705564),(250,10773132750418941878276),(251,10773348923201055662084),(252,10773348927599370608644),(254,8523751441),(260,463926292795170823),(262,1013431976378949785),(264,10846928735012546469894),(265,10847144907794660253702),(266,10847144912193109417990),(272,1085495069048758447),(274,7969898772232433369169),(275,1035923583082487942),(276,486445391383273513),(281,382836208453361669),(287,118761685573767),(288,999917328266371222),(293,85765463941141),(299,1548415),(300,22542538678277),(302,14966988897),(303,441397847418920998),(304,32038784983802034472189980),(308,62128782958640),(310,12685009052),(311,51680200941594),(313,141304357847136),(314,102266259734690),(322,77077211859259477218000920),(328,8744747577974843482260),(333,26941189210134),(336,121503216304156),(338,30239925592079),(344,1144045712428351662),(351,217710416355372),(360,9372026932528314458153),(370,2292187139941694766760776815820844),(372,454910297179234340),(378,14905230450026009223186),(388,262470492369558262365773406226),(389,16107003945),(395,67627347927078),(412,4058770141607484596265),(413,1819524075560075308),(429,572019281996005414),(445,123315119510587745189404743),(457,887298196832829572),(458,896305396087570564),(461,454917444944371785),(472,13691846853),(473,13691822212),(487,1040445326731427912),(494,963883583378350214),(495,1035941177416278150),(496,1035945575865442438),(500,4161232925),(507,18610672678221916912980718385530798089),(510,262474118076930293647676858374),(517,1567305453124837404),(519,171519927227578284564380606112274491809798),(522,1837526928123871308),(524,923326993851793540),(526,262472003526832780652107440149),(527,932334193106534532),(529,140202833854654),(530,986377388634980484),(531,123616465476733266517180420),(532,119860593524899),(536,55531914371117),(539,3020234781),(542,8560262140434176327816),(546,140751247286460),(548,72544293924463971663061140),(549,8707854109071897624645),(554,53332622827535),(583,2150175606767665305959456928055302),(601,39881383643390443131807643919503704200),(602,68010268698602296885641361),(642,52232909922324),(666,279806488991789448600561762348),(674,572013783632502857),(677,1842020078028251140),(688,56631359070287),(707,77380144799411770624311449),(722,1076488417469587590),(728,1044962120431878255),(736,274854728576352975323606138924),(738,53332018634781),(743,6510272567),(744,262472608248006018793879035925),(748,1639371844329504812),(749,1639370194458083372),(754,131957301805228),(764,13503521126143398363182),(765,13503584177088541343790),(766,13503584176538181550126),(775,1080995317645164718),(776,1144046262788145326),(777,1013428127551529110),(790,1319612968828518444),(791,572019281593294921),(807,9445818456958035009689),(808,9445818460807936712880),(820,4685968447312394502206),(833,53332018856013),(834,213856219611140),(835,46732801155080),(836,216055242866692),(837,218254266122244),(838,900805693085884444),(839,1751958533056086060),(840,222652312633348),(841,224851335888900),(842,486444290798026772),(845,3252489),(846,3350793),(847,3318029),(848,3186959),(850,2150170653798582344836374688079878),(852,56631425687559),(853,3252503),(854,144295343828998767694731542098492667248644),(856,3318043),(857,3350811),(859,3219749),(860,3252517),(862,3350821),(864,3252519),(866,3350823),(867,1769972931565568044),(869,1783483730447679532),(870,1751958535203831884),(871,1819512527466643500),(872,1842030525603495980),(875,1769972933713313868),(876,1806001730732277836),(878,72846304040972138493558980),(879,62128917225549),(880,47834259333127),(881,454917444139106381),(883,3219781),(884,3252549),(885,3318085),(888,3252551),(889,3318087),(891,1824016129241759820),(892,224307217989731),(893,1783483732595425356),(894,1010193228122421059865409003568),(895,18777495623496949363851253120311361557),(896,1837537925454839866),(897,34156065546254697881796636),(899,9445746397715736297629),(902,3219805),(904,141294761148468),(905,3318109),(907,80273342496875),(908,1157525167309324342),(909,130298906689572),(910,756685010740740136),(912,80273342496868),(914,2990429),(919,900800198816596040),(922,80273342496852),(923,1143994578694602878),(924,1080944183911415920),(925,963850593599782998),(926,819735405523927094),(927,1035908187637710950),(928,684627416702812184),(931,1040449724912705683),(932,657604719426961424),(936,54429382639636),(944,441403896880578610),(948,1040432130579177622),(953,1008886589873487968),(964,118478493701241618152095750),(969,80273342496820),(977,32040076413534073967443996),(980,9445746394416463446176),(982,77380661380305078736593041),(984,140753327849599),(986,486444288650321940),(987,1153054010523623551),(989,75321915809860),(991,972895730905047193),(993,77682892722613245707739289),(995,140203907670206),(997,8302025743298712903840),(999,1837528577726980174),(1001,162179173105668),(1002,6752269527285920596103),(1004,490941842843090993),(1008,5838921781),(1016,2150173131189818190088820796588036),(1020,486444289657053225),(1028,1148544913673797807),(1031,454900949786730532),(1039,123615321566895229081010180),(1042,454900949786730537),(1043,262461424171356899302904479748),(1044,262461424171356899304313880582),(1045,3557163037),(1046,5838921778),(1047,455617248347862551842482069598),(1048,69824827285557),(1049,32989040254996),(1050,1040444),(1051,382851052867067933),(1066,110016419044542853218402348),(1073,47832917008403),(1084,262472608100405039658971791377),(1088,47831507476487),(1092,360328106927628293),(1094,14610298741271089045589),(1096,491575),(1097,463922444504809545),(1098,633902377842969228683355857046),(1099,46732801155094),(1100,51682885672982),(1101,67626139820100),(1102,69825297276990),(1103,69823140833611887920095368),(1104,53332152991766),(1105,382838957635182617),(1106,382838957366747161),(1107,1148536666665377990),(1108,77379554463061318557016224),(1109,21103644512121195802076228270145191940),(1110,47832447000596),(1111,572024230469492798),(1112,2287666511357753499685),(1113,69825297047574),(1114,51682885394454),(1115,34088551882774),(1116,47832917008437),(1117,50583374045204),(1118,47834460635191),(1119,77077913371508819166044296),(1120,53332152991769),(1121,60480052568134),(1122,977365238222061640),(1123,977365238222078024),(1124,4021840617514677665836),(1125,454916894853079117),(1126,1044962120432017577),(1127,8560329699926144901289),(1128,1040450275608436886),(1129,572017632124526614),(1130,9371923354684687646792),(1131,69827176415287),(1132,217710416330796),(1133,8006589573650897764380),(1134,30240126828564),(1135,32039854985043497118449708),(1136,828762948092739719),(1137,7933005284632488460420),(1138,123314344765352696628232269),(1139,7010591510957722353799),(1140,55529901023268),(1141,1564720),(1142,833250047327371304),(1143,6825997952930667626524),(1144,1144046262788087982),(1145,833250050884157480),(1146,1153054010523623612),(1147,1153054009516851357),(1148,8781695141206178586793),(1149,1148522920622260386),(1150,7416419872882348327024),(1151,140752253845613),(1152,47834460618772),(1153,69825297342526),(1154,9445746397715736690893),(1155,9445818456959444779213),(1156,46733808001044),(1157,1040432681274646678),(1158,103915527094429),(1159,999920078253432979),(1160,67623522172948),(1161,9445818460806795600041),(1162,8523538487),(1163,101166009729078),(1164,9371635123209427206198),(1165,454896551270359060),(1166,65289410570967669760229521),(1167,7583809577),(1168,69822679760934),(1169,454896551270432809),(1170,7583793169),(1171,65288783381671362859958405),(1172,45633759518740),(1173,1040432),(1174,2150079035656061487387155575750660),(1175,32039670540121858879045636),(1176,463926290647785513),(1177,62129655373895),(1178,32989040255012),(1179,9408668240540165488790),(1180,572010484829143110),(1181,8523276336),(1182,62129655382057),(1183,463901001477644326),(1184,34088551882790),(1185,65894390187793823386845316),(1186,9445881505702342918306),(1187,8523620432),(1188,486444291267928132),(1189,454910296977907782),(1190,262460819671553603842240454660),(1191,454892702644117542),(1192,4685936918815998386255),(1193,69822679785510),(1194,436895898602479645),(1195,90713266470932),(1196,62128917299273),(1197,9445881514498435940514),(1198,7379517335199241650196),(1199,62128917282889),(1200,47834460495897),(1201,30240126844950),(1202,508967788103868510),(1203,5838675976),(1204,1450044),(1205,360328107062009881),(1206,62128917299217),(1207,515045322516465976012119801990),(1208,454914145604223049),(1209,85767611424789),(1210,14026547292),(1211,414377898519330836),(1212,40134926082068),(1213,454910296508121096),(1214,118761685434463),(1215,328801260268757017),(1216,109956867596340),(1217,314473646348532946167048814636),(1218,10133643284),(1219,900819986737045558),(1220,1450046),(1221,13503584176538181550129),(1222,382836208453320729),(1223,140203706269759),(1224,67627213692996),(1225,140203706007647),(1226,1080917243057479732),(1227,56631426015279),(1228,122060287959063),(1229,9194119188),(1230,508962286787174438),(1231,382843355278901268),(1232,382835108740366361),(1233,46732935602201),(1234,900799097895395409),(1235,66497856775238581375606917),(1236,3691298841),(1237,69825297104947),(1238,572008833883758630),(1239,436895898602676292),(1240,5838675988),(1241,53332622876701),(1242,1819524075560099884),(1243,110016271317446433922424869),(1244,8523751465),(1245,5838921766),(1246,9408807852128614031513),(1247,9194119190),(1248,62126568210477),(1249,450608),(1250,7583793193),(1251,29138735923205),(1252,14966071376),(1253,62870525954606529082695816),(1254,29138736037907),(1255,3726571094801937383449),(1256,32040113316027771843190804),(1257,8523161617),(1258,3691421734),(1259,139650191573030),(1260,46732801359901),(1261,3726683702386955296809),(1262,8523825239),(1263,3732359554131425686026994426912836),(1264,68009493773195773224362132),(1265,109411541114962),(1266,4026867729),(1267,999917878961954969),(1268,454896551404675113),(1269,391859901523484697),(1270,1153061708313141463),(1271,67625669918740),(1272,68010194893611054185111712),(1273,59380406312996),(1274,72846082639502610793832584),(1275,9445818464106941358256),(1276,328789163828887577),(1277,572013783363952665),(1278,60480052420678),(1279,495452589698629654),(1280,572024230469492830),(1281,569520428081633533429688893576),(1282,9408915964908889538722),(1283,1013428677844263110),(1284,8523409192380991725769),(1285,972895730301067411),(1286,9408911456361258516642),(1288,60480052568102),(1289,38387490413869084560539692),(1290,8523259933),(1291,463922444504735782),(1292,65289927187904618030112904),(1293,67627347927110),(1294,9445746394416463552672),(1295,3394583760616297144391),(1296,391859901724786708),(1297,968375087236669593),(1298,77380144799408473029337248),(1299,65289410679057909577621637),(1300,130857387212871),(1301,127004733988935),(1302,3984951628018747736073),(1303,101167352037399),(1304,508946894630821896),(1305,508946894631018513),(1306,463922444504735766),(1307,463918595878494230),(1308,262474118076966323544475885574),(1309,72846340934459736156848304),(1310,572024229395619895),(1311,1040432681274491015),(1312,1153061704688918703),(1313,2150187987075010801420855677607942),(1314,1148541614534877334),(1315,8523317296),(1316,1080924390957080656),(1317,250093509938992619872183500836),(1318,572019282331623472),(1319,140202631618623),(1320,131951059410985),(1321,4685981961960171290686),(1322,8043708269820587851828),(1323,56631627399206),(1324,463926292795432998),(1325,140754602934335),(1326,1035937871297044532),(1327,77380661380311127124476073),(1328,1153061707239080118),(1329,14647138180724011745284),(1330,1824016129577377868),(1331,1080990362929848372),(1332,1144024264971296837),(1333,17047142463),(1334,7583809553),(1335,77380144799411771899838671),(1336,109963377180735),(1337,6752265019837868179496),(1338,824242854582845492),(1339,1071984270166646953),(1340,1148550411634270377),(1341,69825297080375),(1342,118761685827607),(1343,7047444454062500708488),(1344,508960089106317320),(1345,69825498669085),(1346,90716488089668),(1347,118210788769887),(1348,382843355748802580),(1349,262474420308376188456381071364),(1350,1787959290313760772),(1351,69825498669118),(1352,15053052129185513554001),(1353,508967237811044429),(1354,495452590638030889),(1355,6510305365),(1356,495452590168531017),(1357,140754602025055),(1358,69825297047577),(1359,7584178224),(1360,55531042119757),(1361,4026900521),(1362,8560262138234951344264),(1363,14905446627756328017964),(1364,34088551653395),(1365,53332421550148),(1366,463924642386993193),(1367,69825498669141),(1368,454893802491289620),(1369,5704458259),(1370,3691192340),(1371,131399223476272),(1372,1076422440126906413),(1373,69826371133502),(1374,69826371133495),(1375,122106156801986368461291570),(1376,1148536666665377993),(1377,633855828627375797971819339817),(1378,572019281996062790),(1379,34155881006742070077235208),(1380,69822679752751),(1381,8043708269823003770934),(1382,1144034165945630846),(1383,62871559003799854209179781),(1384,218258762702873),(1385,15053020599040051159118),(1386,40134926082070),(1387,34088551882777),(1388,544759510679549847462585974924),(1389,69827176046639),(1390,69825296998447),(1391,9999425544),(1392,2271892348216903025082114740125712),(1393,4132561614353581309996),(1394,463926291520200745),(1395,572019281995890729),(1396,906210496284196716207894282286),(1398,277330608876325199904686833680),(1399,277330608654923736974124187664),(1400,1040453574210543817),(1401,29140078370836),(1402,25390246441303524251942918),(1403,140203907727582),(1404,1153061708514517214),(1405,6375833623),(1406,7181475876),(1407,140203907596478),(1408,56629546868774),(1409,30239858483222),(1410,247725470584791078),(1411,454892702778163205),(1412,122407871671488170749919248),(1413,56631627227183),(1414,123314344747336649388236871),(1415,59380540940324),(1416,262473817100029646078455365636),(1417,463924644064911433),(1418,56631426293839),(1419,77380661380308928101482672),(1420,59380540940356),(1421,65288783422203759506407569),(1422,55531578957860),(1423,33853944681723146380099628),(1424,8523702366),(1425,8523595835),(1426,59380406452275),(1427,454917444675936324),(1428,1071984270166909129),(1429,1148550411634532553),(1430,56631627014151),(1431,423372453927411726),(1432,5152264412786800244220819554238480),(1433,3691192328),(1434,8523317307),(1435,123315119551120140694773822),(1436,2576128491969778721973088668860444),(1437,454889953395154949),(1438,393263),(1439,9408924972660920205478),(1440,972895727079120967),(1441,463893304023654407),(1442,7181475908),(1443,69826370846779),(1444,30239925518361),(1445,1153061708514468047),(1446,104465886789671),(1448,72844717400281775747604625),(1449,37934829043717),(1450,328789163828871193),(1451,1148550411701772454),(1452,1148550411634417830),(1453,1819512527466668073),(1454,8523218991),(1455,981902380337037398),(1456,1040453574143320214),(1457,972895730502393991),(1459,314468809981099630207420448812),(1460,50583642480708),(1461,56631627382820),(1462,463901000940683272),(1463,34088820334614),(1464,463926292258414633),(1465,77380661380308376600780976),(1466,70126220906306276918108296),(1467,6510313551),(1468,14942434715138039472204),(1469,14610393321811267543116),(1470,72846340961476933524832328),(1471,906210194089666827543604756526),(1472,62129655382033),(1473,122060220317767),(1474,1040450275608019079),(1475,1080983771162443888),(1476,8523395679932774949014),(1477,8560262138234951237764),(1478,8560329690579020873862),(1479,8560262142083645120710),(1480,9445881515601102094542),(1481,131398552559654),(1482,69826371084375),(1483,66498484090639526938181777),(1484,53331616145476),(1485,385041),(1486,56631627333679),(1487,3691397145),(1488,12027664488512367419431),(1489,56628540227631),(1490,463901001544548359),(1491,17614360175956980570034520299795529732),(1492,56631426162767),(1493,8560118005452541853745),(1494,14462814868921438027822),(1495,6510215247),(1496,1148538315999994054),(1497,88255311515560969450618884),(1498,454914145603756037),(1499,122608969900183),(1500,53332622778385),(1501,8523317303),(1502,77379554490087314904653984),(1503,77380661375804227284615342),(1504,60754721230774898969837608),(1505,4665489063924219245439207366377620),(1506,53332488593477),(1507,67626274054166),(1508,130299040931908),(1509,65288783381671362860032133),(1510,972895730301067417),(1511,508966138030718993),(1512,6510313559),(1513,508963389319012425),(1514,572019281996005438),(1515,69826572509281),(1516,51682885673015),(1517,7969822190145161560199),(1519,62870636653085369849487496),(1520,6198813158030546354216),(1521,6510272592),(1522,9445818464107209556049),(1523,572019281391935567),(1524,4132561614353581309989),(1525,2150168177918503742550628840448004),(1526,454917444139032612),(1527,463926292661215268),(1528,77380144848956865694474416),(1529,62129789599761),(1531,140203706294494),(1532,3691421718),(1533,10133889077),(1534,4161085457),(1535,65288783422205409042309253),(1536,436895897662758937),(1537,29139004497942),(1538,77380144799411771899830473),(1539,8892344075504718184593),(1540,17614319707706164455336195417526673414),(1541,29139474292756),(1542,463918595274121235),(1543,118761685901462),(1544,56628540252201),(1545,131398552535110),(1546,1153061707239088283),(1547,69827176546359),(1548,69822679785497),(1549,1639370194458222636),(1550,8302007728900203028615),(1551,7583752233),(1552,486444291670581321),(1553,70126220825214540153864254),(1554,69822679760918),(1555,69822679785494),(1556,29140413816852),(1557,30240126771220),(1558,68010268698602297154412704),(1559,3691323409),(1560,77380661308244735987212496),(1561,77380144857966262831538351),(1562,123709756727450),(1563,7583752209),(1564,69823015346224),(1565,65289669010057028514816133),(1566,62129789542417),(1567,62129789599785),(1568,72845344589573134576918664),(1569,77380661380308926490812592),(1570,1548350),(1571,454892702174257172),(1572,1564732),(1573,8486502191785355886792),(1574,100616455241791),(1575,72846340934460285912645768),(1576,4161183773),(1577,65289410679057909309161607),(1578,247610980067397153520426827782),(1579,62126568210473),(1580,382843355748802585),(1582,238717171281338376),(1583,1148550411634614494),(1584,13503584177088541343783),(1585,495452590436966473),(1586,70125667467947571225632921),(1587,22542404427784),(1588,1153051261744439483),(1589,7969961814377993674887),(1590,1144037465621381325),(1591,11878776892),(1592,101167351906367),(1593,1040449724912705686),(1594,65289410679062857581273238),(1595,1564849),(1596,67623992123440),(1597,1148541614467260566),(1598,14647174191377277050886),(1599,13429734144349726933060),(1600,69822882502617717389164677),(1601,119860593524820),(1602,707149264137011284),(1603,495452590638293065),(1604,88859848212345678522023942),(1606,981897982155882520),(1607,10846928735012546469897),(1609,423386197889835030),(1610,423386197889835033),(1611,51682885672985),(1612,8560068465856640852101),(1613,8302034750497363517593),(1614,131957436235919),(1615,391858251249369095),(1618,11510507470966743607095885963048029403213172097028),(1619,1040435979876753577),(1620,47833655091225),(1621,423386199231766547),(1623,9408852905718818726041),(1624,70124486763719268796407943),(1625,70125999540869944015618184),(1626,9371914347487110922366),(1627,22541666254865),(1628,53332488560657),(1629,14026547294),(1631,508962288800735305),(1632,554661821920362761248994148500),(1633,55528894341140),(1634,15717068780757343856017412),(1635,92364815900697),(1636,140752253198397),(1637,139652338819167),(1638,8523726942),(1639,1842020077893894148),(1640,77380107883386930619195540),(1641,62128917241929),(1642,1035951066376331360),(1643,572019281391763503),(1644,1080973868241920017),(1645,1148541614467629206),(1646,62127776063527),(1647,77380661308244735383117984),(1648,34156213138218936416452684),(1649,8892344074403931488409),(1650,2292174759029960170999003052621860),(1651,50033618206745),(1652,572017629976780822),(1655,6510329933),(1656,1080990362929848399),(1657,30829305680793252013326340),(1658,1571814550109012044),(1659,32038674249289996760563716),(1660,51681207427091),(1661,18611342099260499994968271631872827438),(1662,18611342116595589996608207993562341422),(1663,51682885648391),(1664,963862685005815845),(1665,8892402627796626940069),(1666,21761550277852453192908804),(1667,21762140573662811898560516),(1668,995405475254698012),(1669,30224768984008543076139012),(1670,262460819745340580137078677510),(1671,69825297096763),(1672,508967237542551600),(1673,1008926177124515936),(1674,9445818464106941358281),(1675,32039854985043494433767428),(1676,995408777883877400),(1677,999917878961954963),(1678,454892702778335252),(1679,67103352950413652806238343),(1680,247606143699950350403966746630),(1681,572004986935435337),(1683,454896551270432813),(1684,64987179116064012466552977),(1687,2150158272886700121074966288449540),(1688,1071983718196240553),(1689,279807396018245097444260397102),(1690,130857387474983),(1693,81917307691044),(1694,454892702644117512),(1696,262474119257666047147497807878),(1697,968375087236694169),(1699,463904850171043881),(1700,140753327849533),(1701,382835107062530056),(1702,463901001410486280),(1703,454910297112125460),(1707,4381493223491685054086858595696774),(1708,3394583752918373408805),(1711,1450111),(1713,1450039),(1714,140754603065521),(1716,70125630574459423940616337),(1717,262474420123940274566078980100),(1719,572013782222954537),(1720,25994783138088232987705348),(1723,3800484189480675614761),(1724,100616454529047),(1725,144296838561439585736564737977131622113284),(1727,1035941177416278183),(1728,30238247649299),(1730,91816603738213),(1731,3726625148993857298457),(1732,1643872141999194156),(1733,55528357437448),(1734,454917444138770437)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510315,get4 s2510315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31a117c7bb0311 0x36115800d0a9e 0x1cfa063c4f10e0d 0x1b2600a801f0036) (w 0x34115808f100d 0x34663876c801b 0x1c1e2dc83fe811f 0x2cfa3c1c1ff1725)) (q (w 0x13223ddc21d0b6e 0x20343c38845823a 0x283e1758c9e90df 0x2bae22b845107d9) (w 0x313a59fca0f0009 0x63a5a7c0b30b76 0x13c405989f513c6 0x7c00d8a5493c7))) (q (q (w 0x5400f871c94ab 0x2fdc3148cd096cb 0x183a5c9c57f0cb6 0x119431481771216) (w 0x5de2bf857d0cb6 0x2f763fb811d0ee1 0x322259fc4b9167d 0x2e40224bf58d52)) (q (w 0x1a4c02784d6989f 0x12e4086854b02de 0x322e056875298b7 0x26ec43180fb09ad) (w 0x3ee20a836702a2 0x2a431c54d0a8e 0x9e41c4400b89e2 0x84a4ddc2ff1a42)))) (q (q (q (w 0x9e41c845998b32 0xd1c1a686ce9923 0x1dec08e8800993f 0x328e08388ba9943) (w 0x27d627880b313e9 0x2d3a656c3bf09ad 0x4744054b4f89e2 0x4843b74cbd8f0a)) (q (w 0x218a675c9730ece 0xbc25c88638746 0x349608e877c99db 0x131c6768d2b9006) (w 0x33b625c84c917ba 0x15f4278841d1021 0x19f43c881cd0a5a 0x14c43fb88170242))) (q (q (w 0x33b425c84c9098e 0x7340634ced8a7a 0x31e3f487e30cfa 0x200a696caf910d5) (w 0xbc3f084b910c6 0x33b425c84c9098e 0x54e0a98cac90c7 0x218c40687e11045)) (q (w 0x32b647d831e90c7 0x14b4676c90d0cb5 0x4fc2ef816b19d6 0x1ebc3b7880b11f6) (w 0x34de1bf82731002 0x1dac47d890d03b1 0x328465e811d0a5a 0xdfc69b84c919d6))))) (q (q (q (q (w 0x34e625c82730cee 0x29b45c981cf0e99 0x19f429687af121a 0x73c53687429a7f) (w 0x1dac4868b931a8b 0xd741bf8d3f023a 0x3284296867d0cee 0x34e445d810719d6)) (q (w 0x12e44c084c69a73 0x2fc62dd8bf09aa3 0x23ec2ef82df1aa2 0x1f7440087af1016) (w 0x1e526a9c273001a 0x23bc3c687a513c6 0x36141284d55839a 0x16ec16f886b10d2))) (q (q (w 0xc9c47d85ff0166 0x1fa43e28871107a 0xc1c25c841d1aaa 0x9cc33985e70cee) (w 0x356e09081070a62 0x23dc32d85271a25 0x23ec302890d0bbe 0x9cc3e288710f36)) (q (w 0xc9c4f04d5d86fe 0x1a926b0c7f3108e 0xa141d188c3078a 0x35842ff85871082) (w 0x356c6ae8547083a 0x132426381070242 0x19cc33b85e71aa6 0x59c00684b904e6)))) (q (q (q (w 0x14c4431853d1a72 0x299417a8abe8b0f 0x10b446485890692 0xb4c3118621071a) (w 0x7443c7874d021e 0x131c45d8d39039a 0x151c2a684b90b0e 0xd745fb85e7060e)) (q (w 0x19f433b88fb04ee 0x1ebc298853d1002 0x27844c0410f90c6 0x1f7440088ed021e) (w 0x14f469c8307001a 0x22ec083853110c6 0x237a087c4b9098e 0x1bfc1c883a3069a))) (q (q (w 0x29b41698b9b06c2 0x4843cd81cb0eb2 0x2ada17ac5470a9a 0xdc2d684730576) (w 0xde10e85b9113e 0xf1435283a310d1 0x1dcc1da803710d6 0x624099815709ae)) (q (w 0x20f405982f50faa 0x1fa41938547083a 0xe5c083800d0972 0x7445368744806f) (w 0x31c3c642f5839a 0x74009872e818f 0x1e545c9890d0a8f 0xc9c3ea89e11a12)))))) (q (q (q (q (q (w 0xdfc20e82f5018e 0xdc33e867706ba 0x41c263810f0242 0x14f469c85871176) (w 0x218c298800d0972 0x278420e8848806f 0x1e9c6658873039a 0x132426381070242)) (q (w 0x1fd4437880d064e 0x12e42678863006e 0x1040844037801a 0x316a020c11b02de) (w 0x174c30f410f8236 0x2cc278818e883b 0x145c02089d08b0f 0x27ac22b814509fa))) (q (q (w 0x191437188028083 0x22b408b87a3173e 0x27ac22b84fd0972 0x10601b876f0082) (w 0x27d2352c53d1001 0x2be426b8a5d076a 0x5441b38a6d1016 0x1f7425c81d10e9a)) (q (w 0x297445e46ff801a 0x24345c948639012 0xe7c265486f8cfa 0x54c27e80fb023e) (w 0x1e3c2a6851d0972 0x1bfc2be84f10ff6 0xdc28785310cfa 0x288207dc6a50082)))) (q (q (q (w 0x218c07d886f020e 0x1bfc2be84f10ff6 0x14c402086a50cfa 0x1063d780370a1e) (w 0x29d407dc8e10f25 0x54e193812b025a 0x26c40838d3f19d5 0xdfc1ae876f1a6e)) (q (w 0x1a96400867d0cee 0x69c0a780c30381 0x11cc5f941a7823e 0x13c44f185791016) (w 0x12e40d384cb1302 0x1e3c00687dd0a1e 0x1bfe0e8874d039a 0x69c5108bf10ff5))) (q (q (w 0x1f7440585df05be 0x15e20d3c67d001a 0x1bfc0c0862308e6 0x1e3c3a681a705a6) (w 0x143c29881cd03a2 0x21ba0d3c54d0cfa 0xdfc5fb890d02ee 0x5de193867d0cee)) (q (w 0x132c1f683bf023d 0x26040bb878f0972 0x15fc27884730ff6 0x1a9419381a70afa) (w 0x19dc2f3835d11f6 0x200433e8bf70a9a 0x1ebc02087f70a7a 0x143c298800d0fba))))) (q (q (q (q (w 0xd8446f4041806e 0x69e0ad88e6823f 0xefe095812d0ee5 0x1a9616c82df04e9) (w 0x1bfe2658b530fe1 0x4fc60147f18972 0x1dec65087f110c7 0x32923f8c0410a7a)) (q (w 0x1a2c1778301068e 0x22b626583a70b0a 0x30c26b804f01ad 0x284469640d7829e) (w 0x21c414282730bf6 0x22f41698702917b 0x1a2439986bf0422 0x1d645cd80d7000a))) (q (q (w 0x1e6c217843b0396 0x12e426581110246 0x342a687a30866 0x59c29e84fd0a62) (w 0x35e02080370fe2 0x9cc3718af919a9 0x6e221dc871050a 0x1d6450680bb06b2)) (q (w 0x1c0c30f82d30bce 0x132c08380d70876 0x10e43e2850f0972 0x15343d18433085e) (w 0xdc0b384fd0a62 0x1fc429e88170f36 0x9e41b588de81af 0xc141c8838b05da)))) (q (q (q (w 0x6e61a7812113b2 0x153406b843b8a3a 0x1f84020803709fa 0x47437f40d78082) (w 0x35c2b280410972 0x1d0c53687848dff 0x21bc32d81cf0bbe 0xdfc47d8107121a)) (q (w 0x19f433b84cb06ba 0x1d9c3b887a30866 0x12e42a686ff0ed6 0xdc27e850f0a62) (w 0x6e237fc0d70aca 0x1fc628e81b98a9a 0x10401b84fd0dfe 0x29e4643879e8dff))) (q (q (w 0x29b414287a51aaa 0x132c2f3835d020e 0x10cc33e8bf70cee 0x1e343a2854d0f46) (w 0x12e40e681d10f22 0x159427e8531001a 0x202440d428582ce 0xfb408383bd10de)) (q (w 0x11cc40889870996 0x19f42be857f09e2 0x143c29884b90f66 0xdc06b86ff050a) (w 0x1f8c27884b4917b 0xdfc43748c98e96 0x23863d5867d0cee 0x12da2a3c54702ed))))))) (q (q (q (q (q (q (w 0x15fc23287cd14f2 0x34433e8bf702ee 0x1a241de8699011a 0x151c37083ed07e6) (w 0x238419387d513c2 0x132c08381230222 0x1e8c215842f0866 0x3425c88bd0a9a)) (q (w 0x159427e850f0a62 0x35c37f828502ce 0x12da2a3c0370082 0x87457c824905ba) (w 0x321c03881e50f3e 0x10cc3ce83f3163a 0x11cc2a687a30856 0x119447d84f111b6))) (q (q (w 0x19dc2be857f0bce 0x1e2c477867d17ee 0xa142a387910f1a 0x13f42878531001a) (w 0x1bfc06b8565006e 0x10427e81b8850b 0x6e601b82850a3a 0x1c0435f85990c91)) (q (w 0x48c0888b3f0d12 0xdd41b884330996 0x22e43d1831309ae 0x13f4006854d02a2) (w 0x283c06b8565006e 0x1040dc82eb0972 0x19242c581f681af 0x1a4c34287010d6a)))) (q (q (q (w 0xd2c0d4835301fa 0x237418084cb0062 0x283c17580d70242 0x3425c80410372) (w 0x642020c03709fa 0x21245ff80b31232 0x258440640d791aa 0x332a07ec0410f0e)) (q (w 0x1e9a0d4c041099e 0x21cc27e81cd0fe2 0x10407e880d0352 0x31bc12441b9806e) (w 0x7c40f282fd057e 0x874345887d163a 0x1b8426588850222 0x1e8c06b8433146e))) (q (q (w 0x6a419384fd0f4e 0x246405380230372 0x3f440681331046 0xdc020800d0fea) (w 0x203427e843b0972 0x277a142c0370082 0x1e8c06b842f0866 0x10ec41183270f4e)) (q (w 0x6a427e84b9050a 0x343fa80fd101a 0xde0dc80370082 0xda06bc90b1109) (w 0x1f8440640378a9a 0x132a01bc041006e 0x12e4087854b16a6 0x134c3b78041961a))))) (q (q (q (q (w 0xdc25c856b1132 0x15b4038822481fb 0x22b43be410f82e2 0x1448083e51a82) (w 0x15b4446844f15a6 0x145c28884b909a6 0x6e61ce840e8353 0x134c02b81a90ad5)) (q (w 0xdc07e88990972 0x6a402088448353 0x12e407e889909a6 0x11ac3394041806e) (w 0x6a62ef889481fb 0x1922112c5bb0809 0x316349858b018a 0x3022142c03100d2))) (q (q (w 0x12e420783b70372 0x132c14288dc8373 0x312142c2eb1066 0x132c1818301160e) (w 0x19ec2dd8912818b 0x122c5dc880b0ff6 0x72c2b6874d08e6 0x6a633d81a88697)) (q (w 0x3304096812b01f5 0x1fdc3d789370696 0x1e3c0998565099e 0x14640a888ed0fba) (w 0x10401b88990ad6 0x6c01040fb801a 0x28421a5c015003e 0x1f1c2f387ed169a)))) (q (q (q (w 0x6a43f588fb12b6 0x167a1a9c7ab0cf6 0x237c0cb826f0bda 0x1d4418282ed069a) (w 0x1426580310606 0x2a443458d410d66 0x2f8c0a4888d089e 0x4cc3ef83530fe6)) (q (w 0x226425c84d300ae 0x1e3428b85110a1e 0x544006856b0a32 0x134c44c80570372) (w 0xdc2b580fb0972 0xe5c65d840284df 0x204441085bb0166 0x3504456887a86e3))) (q (q (w 0x134c2b6888d089e 0x23f449b81a90972 0x3502207c3270166 0x15b4446844f115a) (w 0x132c1b8840f107e 0x15c1da81330ba2 0xa121b8c4b909a6 0xdc4142c14b091e)) (q (w 0x6e428b85110a1e 0x12e4269889900ae 0x10401b856b01f6 0x22b440c437184de) (w 0x15b4446844f1a82 0x24da207c4b909a6 0x1d6c3e481cb1396 0x11cc059840f064e)))))) (q (q (q (q (q (w 0x113c4468d41115a 0x103e25c84d30ada 0x13cc3a983271635 0x133c2e8840f1022) (w 0x145c28881330aca 0x134c44c80570372 0x1042b580fb0972 0xdc1b8896d04de)) (q (w 0x226402b81b9050a 0x15ac07d84b909a6 0xa2c32d4041806e 0x16ec16f85df04a6) (w 0x22b43ce426f8cf6 0x15b4446844f1a82 0x10428b85110ba2 0x226402b81b90a32))) (q (q (w 0x15ac07d84b909a6 0x7942c84041806e 0x6e609f877a81f7 0x2262142cb0b0719) (w 0x325c3b741b98372 0xef43cf428b806e 0x29721b8c90b0f2a 0x1fdc0a985871216)) (q (w 0x161a0a9c7dd11da 0x22640998d511946 0x200400687dd11da 0xdc020828b17b2) (w 0x12ac2dd8638881f 0x123e059826e8877 0x12e41db83090349 0x183c33941a58a2a)))) (q (q (q (w 0x10042dc85710926 0x6442658397080a 0x2cc2c384f1020e 0x54c3c781a50ff6) (w 0x98c25c84d3076a 0x1f743d787f7126e 0x1fea0a9c00d11da 0x7fc247880514b2)) (q (w 0xb7c4018a5f0646 0x53c0a481530bbe 0x1f7447687f7126e 0x200433e87af001a) (w 0x103c28788990266 0x54401b80410516 0x1a20a9c0371132 0xe74434428b8062))) (q (q (w 0xdc0dc440f907a 0x1a2c46c41b98082 0x20f42dd8c42891f 0x143c29389711a26) (w 0x6a416f88f710d2 0x1d64536887104e6 0x1a2c15f81cb06b2 0x4840918cc10f36)) (q (w 0x12e4267810701e2 0x4cc3e2893704ee 0x343f48817064e 0xc0c062828a84e7) (w 0x21a2145c4cb0992 0x167c2f686cb115a 0xc8c43581ff0786 0xa2c32282ed1216))))) (q (q (q (q (w 0xf8c059826f10e2 0x4cc3e2893704ee 0x10cc2878817064e 0x9cc26484cb0292) (w 0x1fa425c84d300ae 0x1040dc8899001a 0x132c207803702a6 0x12e4269805704e6)) (q (w 0x54c0dc80371132 0xd3469341b98082 0x34841a386ce84df 0x103e2f38c3c84e7) (w 0xdc44c81510371 0x187c169848c8373 0x179c31089711266 0x17744ad87851a56))) (q (q (w 0x1554646842b0bc6 0x1dac25c8d390ab6 0x1e1226bc5d30cfa 0x6a414882bf1a8a) (w 0x14b433e889504ee 0xcf436745478ed6 0xb0c17e82fb057e 0x140c31085950596)) (q (w 0x147c3c28d2b0a02 0x1554646842b0bba 0x256c33b85e70ab6 0x135c262854711f6) (w 0x14b433e88950ba6 0x1a4434587090e2a 0x145ee8ceb0ed6 0x47407881210246)))) (q (q (q (w 0x15c09981b9020e 0xdc44c84b909a6 0x1dfa19ec04102a6 0x179c0ff821d0b3e) (w 0x1dac47d895b064a 0xb0c1c444d78c8a 0x1a2c17b86cf057e 0x1df41d385910d22)) (q (w 0x135c13b81a90f0a 0x22542e9864505da 0x3143be45478ed6 0xc424745718992) (w 0x9dc3b3834f060a 0x5242b884d70a8e 0x23c0dc87710cfa 0x226426980570266))) (q (q (w 0x132c264850f006e 0x325c0a984b9067a 0xcf601b8bd9006e 0xafa247c80910dd) (w 0x135e1c8838b0592 0x1d2c0e684f11239 0x1d122a3c78d0fc6 0x1fb22b8c1cd03a2)) (q (w 0x1b3c1de832f140a 0xb4c16182cb0a8e 0x1fcc4ad85e70c42 0x22541a985d30522) (w 0x1e3433e852d039a 0x1e922ccc7ab0fbe 0xef417a879f0f76 0x161c13b8795057e)))))))) (q (q (q (q (q (q (q (w 0x23bc3c8878b126e 0x135a307c3b5039a 0x16ca26bcb9b193e 0x24341ac802b0c16) (w 0x124430a8cd106ae 0x59c04683f3085e 0x261c4b884d70f66 0xef41db881b1032)) (q (w 0x1e44408867d0a5a 0x41c1da800d0972 0x1c2434586910242 0x48c3448699000a) (w 0xa4444a402b8222 0xdc4148c67d0a5a 0xac1938917126e 0x342cc860f0016))) (q (q (w 0x1a4409081070266 0x44402b81230d16 0xd5e296848e8057 0x12e426981510055) (w 0x6e419e80371132 0x362015c04102a6 0x113c22d86cf0582 0x1a6437d8cc30126)) (q (w 0x1a24348868b00d2 0x69417683050062 0x5244ec834f0a2a 0x10cc02b878d0e96) (w 0x24e25c84cb0992 0xbd43d28b4f0d19 0x34477879118e2 0x12e426583970266)))) (q (q (q (w 0x330c46c42f5839a 0xc24018868b00d2 0xd3c28a82ef060a 0x74404982f513b2) (w 0x15c0b3800d039a 0x1a625c84cb0992 0x287417ac01b16c9 0x31c3f1855b09e2)) (q (w 0x1cac4c540c78cfa 0xf94344861f0c4a 0x13ec06383bd073e 0x1fcc2e989330f46) (w 0x4cc3c68353112a 0x1324219850f00ae 0x19f43d5802b0996 0x226425c84d3001a))) (q (q (w 0x6e4020833d006e 0x12b427884008083 0x69404987e3015e 0x1f7c0a480410346) (w 0x15c1da8167001a 0x1a426583970992 0x226425c84d30056 0x54c0dc833d006e)) (q (w 0x24e00d8aca8083 0x64450e8555064e 0x2cc2788cdf0afa 0x4ac56c40c78cfa) (w 0xa441ac82930aaa 0xc841be889502ee 0xc9c48b89370cfa 0x132428780c71022))))) (q (q (q (q (w 0x31c3ca81330972 0x12e4264850f0266 0xc9c48588748523 0xf8c1de839d130e) (w 0x12e426581330522 0xc9c48588408523 0x31c37d88110786 0xc1418480310d16)) (q (w 0x27641a7851505de 0x4cc03480410522 0xdc44c84d300ae 0x10cc28781b9067a) (w 0x12e401584cb0992 0xd34685404182a6 0xc0406280698062 0x104175814b11ba))) (q (q (w 0x15c01584c90996 0x12e40a9889909a6 0x1e9a015c037001a 0x31d442440418a32) (w 0x325c3c340c591aa 0x2f62063c02b006e 0xb0c1c74153806e 0x35a148c3650373)) (q (w 0x21cc2c38849077a 0x54c41185d1064e 0x31c00687f5020e 0x203426988990266) (w 0x35e01b84b90056 0xf0c37d88ad10f9 0x1444265843300ae 0x221406b84b90992)))) (q (q (q (w 0x208c06383271216 0x226409984b909a6 0x343fa8037101a 0xb4c41541538056) (w 0x223c3d38765067b 0x3144fa81cd03a2 0x208c193815310e6 0x4cc063800d0fea)) (q (w 0x203426983b51132 0xac42480370972 0xbac0a5828a818b 0x12e42698057018a) (w 0xdc015880d1132 0xf8c534403781ae 0xac06b84cb006e 0x79438d402b8972))) (q (q (w 0x3161cf8d2e806f 0x17e4265847f1111 0x1bcc39983a50792 0x1b0c36286d70d12) (w 0x166c15182130d7e 0x199c4d6864b08b2 0x341b488d70296 0x226425c84d300ae)) (q (w 0x46c34940c78056 0x153c01540d7821a 0x54e13f8c908297 0xfca145c5f10cc5) (w 0x10c41c64353885e 0x17d45098cfd06e3 0x1b8a1d2c5850cce 0x192c3d143b78b0a)))))) (q (q (q (q (q (w 0x199222dc3c31402 0xc742c9835d0c7a 0x331410e8803005a 0x1f741f181a514ba) (w 0x134c02b81330fee 0x12e426580f1098e 0x59c015814b1132 0x200a0d2c00d11da)) (q (w 0x14441b78bd7074a 0x201440089510a2e 0x6943fd890b0b0e 0x1fdc00687dd11da) (w 0x132c08381331646 0x12e401584c71132 0x243b741a58296 0x69601581a5074b))) (q (q (w 0x13142c3856b1001 0x4cc00687dd020e 0x11cc670448f9132 0x299c200882f172a) (w 0x2cc4fa84f11016 0x333a248c90b100a 0x20045698057074e 0xf0c1cb84330922)) (q (w 0x4cc1da890b100a 0x23b424788bb1132 0x1fdc25c84d31302 0x52c0d2800d0fba) (w 0xac1d288030056 0x132a0d2c02b122a 0x17c431043a59942 0x4440918cf6891f)))) (q (q (q (w 0x6241f98c8a8923 0x2cdc0468571085e 0x161c0b3836f09ae 0x1a4434586930d32) (w 0x48409180570d12 0x132c26981070222 0x3425c88990266 0xc9c0a581a50056)) (q (w 0x72c26b87588b33 0x1a2c349837b0f36 0x48c02b8cc10d22 0x134c08381110242) (w 0x133c44c81330996 0x52c0d2802b0972 0xd4a2ccc599064e 0x135c1a9cb37011a))) (q (q (w 0x1a64005881106de 0x1a443458693039a 0x48c02b87910d12 0x134c08381110242) (w 0x12e444c81330996 0x52c0d2802b001a 0x132a307c59902ce 0x183c40b88990ba2)) (q (w 0x52c0d284b90b32 0xd342fa82728b33 0x1b8c1f989bb0792 0x199c59b808d085e) (w 0xdbc26b86410c7a 0x1bbc385840b13ba 0x1a4434586930d32 0x48c02b86890d0a))))) (q (q (q (q (w 0x134c08e81110242 0x3425c88990996 0x15940a581a50056 0x15c349837a84e7) (w 0x132c26981110246 0x69401584b91132 0x9cc1d2437b8296 0x9ce25c859906f6)) (q (w 0x10cc50a836f1671 0x12e42698565074b 0x9cc0a581a50056 0x134c1d2802a8793) (w 0x16660d2814b0972 0x13140a1813918a9 0x16620a1c0570866 0x12e426983e517c6))) (q (q (w 0x174613985998296 0x26d4307ca130ccd 0x1b0e1a688348d1b 0x1a3621986f70d1a) (w 0x1a32370c64b13b9 0x15b4435468d8786 0x199c1ae831d043a 0x1a346a0844f08b2)) (q (w 0xc9c2198b230dc2 0x134c2e880570266 0x69401584b91132 0x1b861e482730296) (w 0x21a42888beb0ef9 0xe7c1ce84b91a46 0x50c3bd46ff8866 0x1a363468a428287)))) (q (q (q (w 0x10cc59181430a22 0x226425c84d300ae 0xf2437081a50dfe 0x50e015814b04e6) (w 0x265c10886c10df5 0x2f541ad85850a2a 0x206c40c83c308b6 0xed402b84050b72)) (q (w 0x2d3c410889909a6 0x3425c856509e2 0x10cc1cb814b0056 0x174440880b304e6) (w 0x2c8c346435b8286 0x116e02b85110866 0xd6c40b889909a6 0x69401584b90ba2))) (q (q (w 0xd6e0a182730296 0x1444184810f1021 0xed41e4881709ea 0x1dc444c813909a6) (w 0xe5c262814306b6 0x52c25c84cf04e6 0x19040dd8508821f 0x348c0ee80c5166e)) (q (w 0x1408884c70732 0x12e426484d300ae 0x62426b8c8a8273 0x1a4409c8795039a) (w 0x161c26980570d16 0x52c01588990266 0x4840888107064e 0x43c25c84c90246))))))) (q (q (q (q (q (q (w 0x1a4426b4143834a 0x15c3ac81bb8d16 0x33043cd84d30396 0x41c08881210246) (w 0x226445d856b0266 0x50c25c81a5099e 0x50e087814b064e 0xdbc59b83a31a55)) (q (w 0x131c2698057000a 0x52c01588991176 0x50c25c81a5021e 0x2e0e6800a8287) (w 0x2044005856b102d 0x41c09087910272 0xac44c88bb0266 0x21140a187710296))) (q (q (w 0x2e25c81a5021e 0xdbc26b869906a5 0x1434586910d12 0x166426581110246) (w 0x15c66381a50056 0x2c44c84b909a6 0x151a087c14b001a 0x41c08881230376)) (q (w 0xe9409984cb106e 0x15c04781a50056 0x52c44c84b909a6 0x2c006810f0aca) (w 0x4e426b8546821f 0x484091868b0d22 0x43c26481070222 0x4cc04781a50056)))) (q (q (q (w 0x226425c84d300ae 0x23e0a5800d0016 0xc0c180827f03ed 0x2b4c17786bd021f) (w 0x348c1cf839d0612 0x116c26285110972 0x2264269802b06f6 0x12e404787e90296)) (q (w 0x15ac006800b034a 0x34005808f0fd2 0x10bc1f6400b8296 0x23e564838e8057) (w 0x52c063413986d2 0xd74653400b8016 0x1734631866310fe 0x21fa063c5cb0b92))) (q (q (w 0x17240ff821d0b3e 0x308443b41438b96 0x2c0a5c5cb0b8e 0x776403800a834b) (w 0x226409981430645 0x50e006800b0fde 0x278444580c71085 0x21b415081cd02ee)) (q (w 0x1e0429e87a10fa2 0x1fbc083811d0242 0x1924175881d001a 0x12e40ee85cb0b9a) (w 0x15e2063c5310016 0x11cc44581778cfa 0x13c4443861f0a9e 0x14c42e485c7169e))))) (q (q (q (q (w 0x9cc4d8878084e7 0x14f443683970fde 0x31c45d84cb0a1e 0x69442184b9001a) (w 0xbac40e81430016 0x172c25c85cd0c92 0x1e02063c00b03ba 0xbac06388f312c2)) (q (w 0x172c2e684b90c92 0x2e0ee800d0016 0x1e8a006c3b51199 0x180c2d540c78866) (w 0x1a0425885828287 0x7762f48a1a834b 0x1892139c51912e1 0x2c9418842a18596))) (q (q (w 0xd4e0e8874c8613 0xd6e292852b003d 0x33821bdc63d19c9 0xa8c2fc43a58bce) (w 0x189422986208793 0x12e60268cf288b7 0x2fda26bc2b71219 0x14c457c44f58c12)) (q (w 0x5bc043874c8a13 0x148c2948a548a8f 0x123e161848e8b0f 0x16822ccc0311511) (w 0x237a2e8c3ef009a 0x162c265468d8bde 0x27d44548b4e8b17 0x1a2c15f46e18956)))) (q (q (q (w 0x1c0625285828dff 0x345a384c1f111bd 0x2f8a385c3c50786 0x11fc20a471b8916) (w 0xb7416b82748f67 0x1f5614b838e8f77 0x1a623f8c62d03ed 0x31c26446b78d6e)) (q (w 0x1a44d0482f8996 0xe3a034c11d0602 0xb4c5e748378582 0x21be5cd86ce908b) (w 0x2f52444c35f154d 0x9c182488d86de 0x226617589d8912b 0x1e8a334ca130cd1))) (q (q (w 0x185c46148a988fe 0x22e609087a6915b 0x351a455c1eb1155 0x7b42c848bb86d2) (w 0x19d42368676917b 0x1fc613f87f091ab 0x23661828cc90f69 0x23ea46dc4790211)) (q (w 0xdea470c7c70bbe 0x199c33285f10bde 0x6c397437b9646 0x18ea473c01f002a) (w 0x9d2477c4a10bba 0x67428648fd8bbe 0xd64303895a9203 0xbbc1814913921a)))))) (q (q (q (q (q (w 0x24662888ae2922f 0xd644ad860b1219 0x24ce3488c9e923b 0x237a4a8c2011339) (w 0x73c075496185da 0x26ee46a8bbe9317 0x243413a85e30cb5 0x274632f86229397)) (q (w 0xafa4efc2c3193d 0xb924f0c36b18fa 0x1344f042e58bd6 0x4b44d349e1869a) (w 0x278e03d823a934f 0x28224f5c1cd06ad 0x157427449f589d6 0x69e19381a6940b))) (q (q (w 0x2d2a504c3271961 0x19fc3d64a0f8cfa 0x194634086508f5b 0x2c7a327c6810c9d) (w 0x12fc6734a1b84fa 0x1b8627886e0943b 0x6a2489c67b1225 0x171c69941a984ca)) (q (w 0xb962e482e49443 0x2e4a49fc20b127d 0x2c844c14a438a5a 0x1c0e54f87029307) (w 0x290a52ecafd19c9 0x2c8459b4a438cfa 0x1bf654f86fc94bf 0x2b8a532c39d1585)))) (q (q (q (w 0x21c0b84a6988fa 0x2ade1418620954f 0x98255fc1eb0605 0xe2c15e82c51a1e) (w 0x179c54a4ac3871e 0x2b6610388829597 0x1e32586c0a10315 0x1fea58dc76d022e)) (q (w 0x22ba58fc7950242 0xb0c3684b25862e 0x48c4994b378596 0x78c5ab87da9673) (w 0x2d2e10e8cac967f 0x5aa5a6c133184d 0x286a5a7c38b1af2 0x7b446c4b53868e))) (q (q (w 0xc140f9882691b3 0x13410a4b579986 0x246c4f0838e842b 0xd1c5ad491b859e) (w 0x2d96005877693c3 0x19ec4394b939362 0x277c1c74b958d02 0x2efe4da89df8716)) (q (w 0x320a145c36d0515 0x9d25e7c5230a52 0xb2c4da42ab8556 0x2f6650d859097af) (w 0x1e5a5a7c34f169d 0xe544664bdd8a5a 0x2fae64f8b56919b 0x2fc61a483510d9d))))) (q (q (q (q (w 0x2f5e1c58bd70721 0x7cc58383a111d1 0x2fce014859291d3 0x2efc5eb8255193d) (w 0x2f5e47d8324977f 0x234a5ffc2ed0601 0xc12469c4d91456 0x237a601c34d1922)) (q (w 0xd344194c098856 0x310e0e78c069843 0x1e2262ac0790d21 0x10b41f747898d12) (w 0x318e48f87dc98b7 0xe441c5836316b5 0x15542538c8298df 0x73c1ab81db0b06))) (q (q (w 0x2f744b380870eaa 0x1e5c42684f70cfa 0x133c1f187bd10b2 0x45400481070016) (w 0x327c1c843579726 0x341c1698b9b18eb 0xd3415f4c7d8d22 0x2e7a648c68b1917)) (q (w 0x73c06d4b9f85d6 0x1cc26c87550a62 0xe3a06dc4cf009e 0x31f416783911916) (w 0x4fc4b380db0d16 0x215c33e8bdd10a6 0xd5c42c8797109a 0x46408a80090016)))) (q (q (q (w 0x23da06dcb930216 0x320c40983579226 0xd742988555192a 0x21343e38af9141e) (w 0x2e543de88590f2e 0x454004800b01b6 0x13c46d40db9726 0x2f440b7856d19de)) (q (w 0x4fc29e88c1143a 0x464005885310ae 0x1ab206dc0db1726 0xe3c0b783350092) (w 0x72450e82770716 0x204c47d813f038a 0x2be41ae8531192a 0x1ef442c867b0f8e))) (q (q (w 0x2400580db10a6 0x2e4c0858119022a 0x135206dc00b0ffa 0x1a9c0934335897e) (w 0x53c53141278d0a 0x36c5b244d58d16 0xddc100894081b7 0xb3c169874a8d5b)) (q (w 0xc9c0ab890a91b7 0x1cf461580209727 0x24e25280929857 0x34a63ec34f1775) (w 0x21643b48c8b8266 0x26e43f24c978016 0x2c42c8857192e 0x18f44ee4c9781b6))))))))) (q (q (q (q (q (q (q (q (w 0x213c2e981ed0b22 0xd141a78bdd0cb6 0x2772651c6810016 0x328c42789230c82) (w 0x322c64b87690fca 0x21643fe884d01b6 0x24544094c8b8016 0x322e00588591916)) (q (w 0x1ea45ee81db1905 0x248a64bc345069e 0xbbc57a4ca3868a 0x81c1894af5860a) (w 0xd3c3c84ca585d6 0x32c62aa8af8995b 0x2962649c1511925 0xe842c94cc1840e))) (q (q (w 0x21c4b34cc583de 0x332e360872c998f 0x322667c4930af1 0x156c27a46a38d46) (w 0x20b43238a3689eb 0xea266fc15119ab 0xc3444e4ce5886a 0xc3650b8a351126)) (q (w 0x146e23e851b0add 0x319a50bc2bd071d 0x161458a40898112 0x319e1b68a16946b) (w 0x9d265dccbb0c6d 0x2bc20042db85b6 0x33f631f889299cf 0xb2c4444d099402)))) (q (q (q (w 0x1352685c3910716 0x148226aca630292 0x2bd44124a6399ea 0x2a0257ac1ed1246) (w 0x152a1d0c0830742 0x1fc4e34cf580fe 0x2c86590888a9a1f 0x345e33082a70bf1)) (q (w 0x348e251849705e9 0x349e2cd81eb046d 0x15b42b585131521 0x1724643887e9a57) (w 0x171c2e48a489a5b 0x1b5c1518bac9493 0x2eb66968c8714b2 0x183630682b90965))) (q (q (w 0x342e37b8c9f1a15 0x1a4a696c43914c5 0x2fca697c1190216 0x1dfa5f9c9c703e6) (w 0x4545a74d3381b6 0x225644a8170969f 0x33f269bc3bd12fd 0x1bb24eec9dd0a9e)) (q (w 0x7442bd454b8a96 0x13062608caa99fb 0x335225ac1cf0969 0xaec61c4cab828a) (w 0x16ac03683dc99ab 0xd8c1f4406d8b52 0xfa61b6838887bb 0x1b4a093c0f1024d))))) (q (q (q (q (w 0x28f2369c2d50d1e 0x28f629d8145178e 0x12141678ac71501 0xdee481837a958f) (w 0x7cc363834705fd 0x9bc1098cf30d7e 0xc3629d830c8427 0x13825e3c15f18e5)) (q (w 0x21fa69cc55909d6 0x34fe445855918be 0x35060b5811d10a5 0x172c2e388bd10ed) (w 0xf442dc85ae917b 0x221c2428a489a8b 0xf4427587069aa3 0x11cc429839d1086))) (q (q (w 0xe5c43f8d3f1492 0x2c444f4d3f968a 0x122c421875f07a2 0x221c5248473090a) (w 0xe5c69f886d14f2 0x222c45e87ef168a 0x21fc43b881d10c2 0x17242ce4d3f900e)) (q (w 0x35044034d538b96 0x36141914d418266 0x17246a08d5590ee 0x132a6adcd3f103a) (w 0x2041f38689097a 0x1c34290811d02e2 0xd3c11582110d7e 0x103412d8807065a)))) (q (q (q (w 0x21da1f3c7810826 0x15bc206c3e51632 0xf042cf85c707ce 0x356c2e585c90b3a) (w 0x15b21f3cd3f0f02 0x354457f8531081a 0x16741f3838b06ba 0x222c2e585c90b8e)) (q (w 0x8ac19643e79a7e 0xf1c37a86c50422 0x10442ce859f00b2 0x34fc2e585c904b6) (w 0x96e1f387811ab6 0x336a114c22910ed 0x172c2e4859d076a 0x1e0412d8d4110da))) (q (q (w 0x96e69f888b10c2 0x171c4798229100d 0x57c2e48d548453 0x31ea114c81d0452) (w 0x8a412d43e782be 0x198a114c8611a7e 0x96e2e485cd06de 0x10362e585c90b3d)) (q (w 0x104e27583cd09c1 0xe4a114c25b0451 0x24a426440398072 0x172e100892c84b7) (w 0x134a362c15f0649 0x1c365d484510c86 0x67a479c67d1721 0xd0608183410362)))))) (q (q (q (q (q (w 0xa4c14781010089 0xfd41fc839504ce 0x196c270806b0bca 0x2192022c1030682) (w 0x11427241019702 0x174c2f282650202 0x106c28681b10cb6 0x74c255800b08e6)) (q (w 0x148c2be8579095a 0x114138819e8203 0x106c61a84e50206 0x15f40e685790956) (w 0x20ac3ff40458a46 0x2c0e687990016 0x404022886505a6 0x15e4255800b0afa))) (q (q (w 0x74c2be41018a46 0x196a147c579095a 0x15f414781b1083a 0x1d743b285e908e6) (w 0x15e425584ad0ec6 0x30d44fa8b91008a 0x12ac25681010eae 0x2c29185790842)) (q (w 0x40603583de808b 0x20d418a8cad0fed 0x16ac0ff89d706de 0x57c32d862b0c52) (w 0x2be427281330682 0x12dc0e68c351896 0x10842bc857d03a2 0xa3e022841b0a46)))) (q (q (q (w 0xa4e090834f1511 0x1e6442e839d0ffe 0x15f40e6828f1076 0xa3e022800b0a46) (w 0x1ffc1fac0870d0d 0xfe63ab87791076 0x16ac11081e304e9 0x1384035816507be)) (q (w 0x177c315862909ca 0x30d40ce81b10cb6 0x243c2bc857d0842 0x2c1fc41658a46) (w 0x1142be81d302ca 0x148c2bc84b1051e 0x314460182be87f3 0x20403c868b0ffe))) (q (q (w 0x1e6408b81711566 0x2c3bc88611076 0x196c13385e4883b 0x13940818341033e) (w 0x12dc0e7841d186a 0x1084022828f07f2 0x148c2be85790836 0x179425881d2808b)) (q (w 0xd040cf865b04ce 0x15f420d84e50206 0x40e61a85230af2 0x40c0e78165096d) (w 0x15e42be841b0842 0x28543fe41038a46 0x12dc57c879710b2 0x40c0e681d11896))))) (q (q (q (q (w 0x15f42bc841b0842 0x2162081c0450a46 0x1ff450a8c5114b6 0x148c2be81cd0f2e) (w 0x331c41c4165808a 0x74e3bb87551096 0x1e5a147c0450ff9 0xd063bb884b10c6)) (q (w 0x5940e981cf051e 0x40c02285230afa 0x6c419e87968207 0x1ff442b87550afa) (w 0x40c25684ab0a1a 0x59602285230af2 0x59432d85d31701 0x12ac256875510ae))) (q (q (w 0x15e423980450206 0x1a5440140458a46 0x2c3ff41039302 0x2c39a41658ffa) (w 0x640e9c7c10363 0x333a147c01d0026 0xe7458c433d8aae 0x107618b866287f3)) (q (w 0x2ef2209c5570825 0x1b7225bc4eb0aae 0x2e1c36483931286 0x13ac00d801f002a) (w 0x2d7c0058c828bcb 0x18ae2a980448c53 0x1a560b181610725 0x218e0b7802502d5)))) (q (q (q (w 0x108a494ca9f110d 0x12c58844238ab2 0x24b65da816b02e2 0x275e3a680af0ff5) (w 0x13240258029125d 0x296e0b58171099a 0x5bc026804f0b41 0x5840824a9f965a)) (q (w 0x2c0e581838e970f 0x5bc178804d19ed 0x2c0c188831510c6 0x241c4734bb59552) (w 0xe5427049078c56 0x17fc3318736977b 0x108c39b4c7b8bce 0x5c2641c35d06d2))) (q (q (w 0x2c40941298252 0x1ca42ed4cad902a 0x120454945db8da2 0x22861de88a09527) (w 0x1362663cc850f2d 0x233254dc9ff1536 0x8741278a09014e 0x2132466cb93064e)) (q (w 0x6ac3ee4a098016 0x2e4e3fe89810ff6 0x333e4ed86431a9d 0x1f041e881e30b5d) (w 0x157c2ae8a549a7f 0xffc11f80389a83 0xe61e8874709de 0x31ec31e8bed0e69))))))) (q (q (q (q (q (q (w 0x78c362835d0b56 0x1bbc12f86c6847f 0x8da12fc3c7125e 0x35560f48b0f04fa) (w 0x1cac18982f10d8d 0x2c12f85fb0d52 0x13c07c8d7084bf 0x265c6a68315061e)) (q (w 0x16ca6adc207127e 0xd9c1c44d6183c6 0x4c00e81b09acf 0x18f46624d6d8032) (w 0x31ec5a380f10b96 0x254c61388dd04de 0x8fc39e82eb06d2 0x64009801d03da))) (q (q (w 0x78c2d585e70fa2 0x1c843ed871d0f5e 0x16ac2d7826b11e2 0x740f181b10e76) (w 0x288a11fc0190026 0x159c3d14a23864e 0x25c437183ed15d6 0x1e4c3de89d9073a)) (q (w 0x141c320863d0c7e 0x1cf41b4866718f6 0x23c4390823f1446 0x1cbc3e8826b0fb6) (w 0x16ac2f385af076a 0x7400981b10e76 0x93211fc1e30032 0x78c0f080ad1312)))) (q (q (q (w 0x4c00e8c3d0e92 0x247c38e45078032 0x6400e80130a0e 0xb2c1cc85da8a0f) (w 0x344430f83ed1296 0x1f141b2835f090a 0xd7436284230e7a 0x17fc3eb87bd0a0e)) (q (w 0x16ac1da85e7047e 0x78c0d8873b0b5e 0x64009872f0fa2 0xd9c39e423f803a) (w 0x23c61ae86c50a0f 0xaa11fc23f0f99 0x4c39a402b8866 0x23c248fc019003a))) (q (q (w 0x4c14788f183c6 0x2d9a63dc01d0032 0xe2c1c78c6704f6 0x1c7463f89710ace) (w 0x1ce437b85b70e4e 0xfb424284751542 0x745478721073a 0x33163e880190026)) (q (w 0x11cc6b8c94b0f91 0xed40e6852d0af6 0x9ec60484289ae7 0x224461a83dd1592) (w 0x35cc010819f1256 0x7429885510a92 0x1f4413880190026 0x84a0cfc4ed07ae))))) (q (q (q (q (w 0x51c3c9872113b6 0x22cc31e82a300aa 0x199433389ab135a 0x1cf466287c5033e) (w 0x78c32e83830d8a 0xed43e8827104d6 0xa3c3e68d61123e 0x64009872f047e)) (q (w 0x2fda0cfcc7b003a 0x157421442138ab2 0x1ce433d8af911ee 0x1f141c58959068a) (w 0x64009801d0426 0x1f124edcd6107ae 0x276c01082131366 0x276e00c8013003a))) (q (q (w 0x19ec1c089bd0b85 0x9ac13286730cf2 0x1cdc4ed853104e2 0xa3c48f8c7b033e) (w 0x64009872f0f9a 0x1cf20cfc23f003a 0x9961ae83690d8a 0x33a21c0c5311999)) (q (w 0x1cf409989bd86d2 0x13b41c08c9b09c6 0xe0600c8013003a 0x1f6c1c08abb0f89) (w 0x67c2f3823f0b4a 0x74132423f8032 0x8fc0f180190026 0x25643e2423f8fb6)))) (q (q (q (w 0x10a2132c5310ab2 0x18ac2c0857d087e 0xe0633e84ed03a2 0x1f444ac8aeb1a15) (w 0x1754511873d0586 0x34443c9861f0e42 0x642428c3f0f56 0xe74555801d0026)) (q (w 0x9941c087c50e42 0x1f5c3de8c3d0e92 0x1cbc11f85ff0c12 0x642f3801d0026) (w 0x740e987cd033e 0x1cea0cfc0190026 0x6400e801311e2 0x740d8838f03a7))) (q (q (w 0x1f5c16780190026 0x34fc6a285b50e3a 0x740f181b10e76 0x67c3e680190026) (w 0x2ea41dc83ec833f 0x9960178d6a847f 0xf34271855f0705 0x2d4a1c0c27104d6)) (q (w 0x2c3c15e85a5859e 0xd740f6838f0716 0x1c84511871d0856 0x1cec0f186c5033e) (w 0x23c600c801d0026 0x10a4272855d0705 0x9ac277838111e2 0x57c0f186c504e2)))))) (q (q (q (q (q (w 0x6400e80130e76 0x15742af84288703 0x1cbc6bb87c891e3 0x1c7448f819f0702) (w 0x64009873b1446 0x304438e4381803a 0x4c1c0873d033e 0x30b24edc01d0032)) (q (w 0x19ec47b4a238a56 0xd9c1a28a6d0e72 0x30ac0e587491066 0x7400c80130e7a) (w 0x297c54786689577 0x1f6c3e2836916f2 0x1f4447b867b0d02 0x115c46f46698856))) (q (q (w 0x2f5431e864b0b3a 0x1f441b488af0bd2 0x29b405e874894bf 0x2aec0d08367036e) (w 0x19a43eb8a5f0e6e 0x1e2c2978c9f0da2 0xd141a78347069a 0x10ac3e882711066)) (q (w 0x1cf41758ba30836 0x19a600e80190026 0x327c348820f13a9 0x2cb41894a5f8fa2) (w 0x1ae434581f7041e 0xe2a55dc7d10d96 0x9e455d8ac986be 0x297c49a89db0456)))) (q (q (q (w 0x2e8c33481110246 0x1cf448f819f05d6 0x1dac6b687af0702 0x359c00e80190026) (w 0x19a4088812314be 0xbac48f819f1746 0x1dac6b683810e7a 0x1ebc00e80190026)) (q (w 0x281427783de8cd3 0x23c400c842909ca 0x634070832893b7 0xe04448873c81c3) (w 0x64009876b1ada 0xc42502c7af003a 0x13b421485531332 0x64009873d1906))) (q (q (w 0x4cc45b4a5f803a 0x155c4f884e31577 0x320c29681cd14be 0x4c39e82eb09da) (w 0x251a4f8c01d0032 0x237c3908a5f9542 0xd1c1a68369151e 0x1e2c4f887c51746)) (q (w 0xbac0cf891f069e 0x28143e883810e7a 0x1dac6b6873b0cd2 0x1ebc00c8013003a) (w 0xd6088803496a7 0x23c40e98999116d 0x1cf42268b530e6e 0x35b439d86690702))))) (q (q (q (q (w 0x4c00e87af0ed6 0x17cc55e41d38032 0x4cc4ed87db16a6 0x1cf42cb8367116e) (w 0xd3c3c589f10f8a 0x67c3d78381140a 0x746b6873b0cd2 0x23c63b580190026)) (q (w 0x2a5c2b7847d11bd 0x1cbc3e886d115a6 0x23c422681d309de 0x1e2c4f887c51746) (w 0x28141a78347069a 0xe0439e82eb0cd2 0x35b439d891f0f5e 0x64009801d033e))) (q (q (w 0xf042d1419f8ed6 0x12f426441d3841e 0x19a629884e08703 0x1f6a1efc46107bd) (w 0x14c42f3865f0cf2 0x1f4408f465f86ba 0x1dac22b8d708ed7 0xb2c4ac84fd0f7a)) (q (w 0x187c21c8d110586 0x256432f895f090a 0x1bdc64f87ae8cbf 0x252c3de476b8fa2) (w 0x4c00e84570e42 0x1cd2478c4850032 0xb0c478876b0a2e 0x25644af84fd071e)))) (q (q (q (w 0x64009801d0716 0x474667465f8cbe 0x1b5c06b85048ed7 0x115c1e386ef0dea) (w 0x230c5498a1100b2 0x1f240cf865f0fa2 0x167c5d0859c91e3 0x247c2c287c8923f)) (q (w 0x197c3e886fb0de2 0x23c42b684790dbe 0x4c00e80190362 0x6c4478856b0a22) (w 0x23c600c801d0026 0xb924edc11d0f5d 0x67c6018c9f1146 0x1f442f586f70bda))) (q (q (w 0x276c52d85110f26 0x67c36f88f10bd6 0x6400e80130fa2 0x267448d817091e3) (w 0x1f444ed87931562 0x34fc39085b90e3a 0x1ee447887cd0362 0x64009801d0cbe)) (q (w 0xea232fc7bd033e 0x27cc58348f18dda 0x35e439e491b83e6 0x27c6448816b0716) (w 0x27c24f9c477125d 0x78c00c8013003a 0xe3c169874893e3 0x108c521835d039e)))))))) (q (q (q (q (q (q (w 0x27c41a2834f0f16 0x67c0b3811d025e 0x1cec2ac87930f7a 0x6400e80131ada) (w 0x5b2502c65f0f8a 0x23fc2c74b53809a 0x5bc0858c549743 0xc94099816b10c6)) (q (w 0xe0c60c873d177e 0x9c413581e30e5e 0x1e4c50287db0fa2 0x6400e8013033e) (w 0x73c3e5896e84e3 0x1eac29684ad0162 0xaec167878b0e92 0x24ac1b78c5114da))) (q (q (w 0x1cec32f87c504d6 0x1e4c50287db1ada 0x9c400c801d0026 0x9c61ae842284d7) (w 0x9c41c583451485 0x5bc0438749039e 0x5ac08381170696 0x1cbc39a84ed0e82)) (q (w 0x336c69c8bbd0266 0x107c1ca84250ab2 0x19a232fc26b0832 0x59c1f1895909f2) (w 0x107c32f8d13072a 0x19a613584250832 0x150439e8b6f11bd 0x4cc0af86df152e)))) (q (q (q (w 0x1c5c4ac853109d2 0x1d023c5c26b072a 0xb0c165878b0cd2 0x107c32f8d13071e) (w 0x19a613584250832 0x976270825d0801 0x1e4a3c5c8970f25 0x11e428888df068e)) (q (w 0x13a4298856d0ad6 0x13bc3a0878b0266 0x239c05886df04ba 0xe541c987170cd2) (w 0xb2c53687490716 0xe3c167871d0586 0x106420f865f1a26 0x19a639a826b084a))) (q (q (w 0x13bc3c5c9590e5d 0x57c27484e70a62 0x1cd23edc26b072a 0x1e4c4b7c133112e) (w 0x15b454b8534940b 0x1c5c39a811d1806 0x106420f865f1a26 0xd842988793084a)) (q (w 0xe5450284e906d6 0x141a29ac66904d6 0x107c32f8d130fb6 0x19a413584250832) (w 0x141c29a87408a0f 0xb2c09e8bb48a0f 0x1c5c29ac369071e 0x34c232fc5070e6e))))) (q (q (q (q (w 0x2f54333873f0bce 0xb3c38e826b072a 0x28142744669871e 0x1f6e13583950a62) (w 0x1cdc3ed836f0cd1 0x197e32f873d0a0e 0x13b4277878b1a25 0x107c20c865f191a)) (q (w 0x1cf2334c26b084a 0x139c099815f1166 0x32342838737072a 0x109420f84190cbe) (w 0x14c4334c66904d6 0x13b42a18d128f17 0x106420f8425177a 0x141c39b878b0cd2))) (q (q (w 0x107c20c865f191a 0x1a42283c26b084a 0x247a32fc10d0236 0x1e2e37d86698de2) (w 0x9723edc54312b1 0x139c099816f00e2 0x141c0d88b5e84bb 0x109420f84191167)) (q (w 0x19f40224a0584d6 0x26d466b86ce9487 0xc0409181f696df 0x30261a382ed05fe) (w 0x30ae0ab815b0e75 0xa12616c39d1095 0x982142c585132e 0x265c5ce4c55866e)))) (q (q (q (w 0x1adc04849978b0a 0x1ade003800303ea 0x2b3624d84a71599 0x38a174c2e9098d) (w 0x138a233c0ed08ce 0x2db25cec46b08da 0x1540b74b6d8116 0x154c2724c7b80f2)) (q (w 0x184615c86109907 0x9f6141827d0721 0xeb2581c3651605 0x190c5d043ad885a) (w 0x2e8662c84cb068a 0x1b72454c4771151 0x9e418246dd87a2 0xbf44174c5984f6))) (q (q (w 0x2c5e33f8b16998b 0x139a685c2bf071d 0xf3400a4d3182b2 0x10fc52a49439286) (w 0x2fa285c50b08c6 0x62a05fc41b0a56 0xae4067441b825a 0x358623286728573)) (q (w 0x359e0ae81590f25 0x1e2a6b6c52714a9 0x1b2a3c5c6df162a 0x1ec1e546698cd2) (w 0x35c6242894b1502 0x28942c3870114a9 0x129452a4d738c56 0x5843c94d758932)))))) (q (q (q (w 0x73c2c14d7982c6 0x293413c8b0e9afb 0x2b144024d838bae 0x25fa6c2c3b507a2) (w 0xed41e887fb1302 0x36466a084e49b1f 0xae2080c1011761 0x1e434542b988de)) (q (w 0x13b40b2446f8102 0x200428789749b27 0x202c0fe874c92eb 0x2fdc6b9849b101a) (w 0x142c2ba85730aee 0x142e4ba846502ca 0x142e285858712e9 0x8ea2b9c4ef13cd))) (q (q (w 0x150c2b445759a6a 0x25d61cc84cc8aef 0x1f72230c461114d 0x17a45294d9595a2) (w 0x365e10389ac94a7 0x2b8c2ec85f71b11 0x36261d187fc8bef 0x1c1c2778a9d0edd)) (q (w 0x11cc3fe89811b0a 0x7a413c87dd0c4a 0x163c1cb8d8911be 0x17c42f78a671442) (w 0x29ec403861506f6 0x1994325863d0cce 0x383c16506f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1842018980395655174),(4,8523538457),(5,712789),(6,1044962119425269831),(10,119860593524869),(11,10470203527),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(21,51132458672198),(25,544758906216522944908151144581),(26,1787975784867209222),(27,130303201681506),(28,574474001627536003317760278681),(30,66498963746517840032841861),(32,9371648620262064889941),(33,108312969494662),(34,1153045214564933848),(46,999917878961578119),(47,4462635249165255850931743397904516),(50,13825794191),(52,2028451431027771525467597734821894),(53,122060287959175),(54,8781695141207252517064),(68,40134926172177),(71,69823149563951),(73,72846082648514208632062006),(76,65289669023569476798521479),(82,539803519761609985081052635269),(95,68009641239055373968752773),(96,2150185509078721687464053985058853),(98,262470492295739760873408970758),(99,32040076413534073967386652),(105,8523538454),(107,1842018978516606982),(109,15503392855),(111,8523726907),(112,534855084150499425809182408852),(125,90716957876322),(126,1153061707239252167),(127,7969822190145161552008),(128,631418941461512557183219908808),(129,900779304806678548),(132,2150165702038093121361511979204612),(135,88255274419400942389723140),(137,1823973793681547270),(143,32039854985043497453994028),(147,25388475337674377253666820),(148,207989643668729147125663842308),(152,508962289807368260),(156,8523276335),(161,1085495069048692902),(165,7181344841),(169,368677),(178,1753140),(187,9408852909568586088656),(205,986374640124461203),(207,1335320),(210,8892344074404938121361),(211,855784545856987271),(212,77077913321968672837968022),(213,360328106927792153),(214,51131451678741),(215,1842030525804879918),(216,80273342496855),(218,40133852315665),(220,7583809583),(221,3910948444303421128708),(233,495452588758982663),(236,1153054010523484333),(237,9445746396616225054880),(238,572024780225306694),(239,262471399174598938578800705564),(250,10773132750418941878276),(251,10773348923201055662084),(252,10773348927599370608644),(254,8523751441),(260,463926292795170823),(262,1013431976378949785),(264,10846928735012546469894),(265,140203706294487),(266,10847144912193109417993),(272,1085495069048758447),(274,72845750530553640209686664),(275,1035923583082487942),(276,7181353014),(279,455610297135183834198324092996),(281,382836208453361669),(287,463924642991120452),(288,999917328266371222),(293,85765463941141),(299,1548415),(300,22542538678277),(301,414377898989232148),(302,65289927264474060448079897),(303,6328005190341826777913994694036177930126347031006283447975940),(304,32038784983802034472189980),(306,2150190454491095826206977335549973),(308,62128782958640),(309,1335409),(310,12685009052),(311,55528894382125),(312,140202833797183),(313,3726679198787932069917),(314,102266259734690),(318,892973),(322,56631627317295),(325,69827176570927),(327,1753251),(328,7583752239),(329,46733808017437),(333,26941189210134),(336,62129655382061),(338,30239925592079),(341,860289795288826018),(344,1144045712428351662),(348,16040190086),(351,217710416355372),(360,9372026932528314458153),(365,8892168410377017901201),(370,34156250045217882449068076),(372,3726656680789191196708),(378,981897982156013608),(388,3984951620871184113686),(389,16107003945),(390,4685936918815998287927),(395,67627347927078),(410,51683154124822),(412,4058770141607484596265),(413,1819524075560075308),(414,77379554481080116186833097),(416,963856092365488181),(421,981897982155915292),(425,1013398437112479760),(427,77380661380294081472905373),(429,1013431426018943123),(440,454917442595323949),(445,38387564214362226802802724),(448,50583239294995),(457,887298196832829572),(458,896305396087570564),(461,454917444944371785),(464,4169419077551936315397),(466,72237487136544197677006924),(470,11953940565911451246596),(472,13691846853),(473,13691822212),(475,463926292661289037),(479,8264848494286016135264),(484,13503521126143398363175),(487,1040445326731427912),(494,8523309085),(495,1035942826683719814),(496,1035945575865442438),(499,1148541614467506329),(500,69823015288879),(506,382846104057880593),(507,18610672678221916912980718385530798089),(508,486445391383535689),(510,262474118076930293647676858374),(517,1567305453124837404),(518,7181492262),(519,131399223418897),(521,123709488226505),(522,1837526928123871308),(524,923326993851793540),(525,65287897924442826694787205),(526,572017632728301606),(527,932334193106534532),(529,140202833797310),(530,986377388634980484),(531,123616465476733266517180420),(532,119860593524899),(536,55531914371117),(539,3020234781),(541,77380144857960215047700649),(542,8560262140434176327816),(546,140751247286460),(548,72544293924463971663061140),(549,8707854109071897624645),(554,53332622827535),(557,62129655373872),(560,1148536666665394383),(563,7637744768020833730696),(567,1787969185918369801),(583,69826572550191),(584,262468980142228457770855866374),(601,39881383643390443131807643919503704200),(602,68010268698602296885616785),(603,9445746393866841956512),(604,30829305680793252013350916),(608,51682885181459),(618,1787980734951661572),(619,1076465326986903709),(634,140203236532431),(642,52232909922324),(643,968354193227153521),(644,1153061708514517087),(645,14832771124),(653,53331481927709),(666,572019282197012505),(674,572013783632502857),(675,648558482005630998),(677,1463717709329129476),(688,56631359070287),(696,1013398437112283152),(697,999917328266616985),(698,8781690619454541864968),(699,69825498677328),(707,123709890871348),(709,3726688205987186515988),(716,3136216737647807332357),(722,32946032764346566479036457),(728,1044962120431878255),(736,274854728576352975323606138924),(738,53332018634781),(741,262460819782225059435908317188),(743,6510272567),(744,3800470672084522532871),(748,1639371844329504812),(749,32947139744644019507281964),(754,4564081967666118052877509807964262),(763,2576143351784275430967950222770220),(764,13503521126143398363182),(765,13503584177088541343790),(766,13503584176538181550126),(774,347127895947281333071963318340421069971592),(775,314467903286734918135088365612),(776,1144046262788145295),(777,1013428127551529110),(788,119861130412236),(789,1153045214363582679),(790,1319612968828518444),(791,572019281593294921),(807,1085491218744582297),(808,1085495068646285488),(815,1824004580007124998),(820,18279035132505850278052481566780014636),(833,53332018856013),(834,213856219611140),(835,46732801155080),(836,216055242866692),(837,218254266122244),(838,2576145827664243249198765936328748),(839,1751958533056086060),(840,222652312633348),(841,224851335888900),(842,7932987261437885997188),(845,3252489),(846,3350793),(847,3318029),(848,3186959),(849,14610172612438741082118),(850,1085469776657326242),(852,56631425687559),(853,3252503),(854,571987392802971689),(856,3318043),(857,3350811),(859,178279083316243392578520743945),(860,3252517),(862,3350821),(864,3252519),(865,8523259949),(866,968378385771577497),(867,1769972931565568044),(868,1035947774888738918),(869,1783483730447679532),(870,1751958535203831884),(871,1819512527466643500),(872,1842030525603495980),(873,277330607474187983474303238160),(875,1769972933713313868),(876,1806001730732277836),(878,72846304040972139433107652),(879,62128917225549),(880,77380144799400223604736153),(881,454917444139106381),(883,3219781),(884,3252549),(885,3318085),(888,3252551),(889,3318087),(891,1824016129241759820),(892,224307217989731),(893,1783483732595425356),(894,123314603001751481291939888),(895,3910993494593413103620),(896,77380144799410672119685280),(897,4169396558455630069788),(899,4685981957011764863028),(900,2150185509078721687464054454861861),(901,262474421489161483201370275844),(902,463918595811434566),(904,141294761148468),(905,3318109),(907,80273342496875),(908,1157525167309324342),(909,62128917241873),(910,756685010740740136),(912,80273342496868),(914,2990429),(919,900800198816596040),(922,80273342496852),(923,1143994578694602878),(924,1080944183911415920),(925,963850593599782998),(926,819735405523927094),(927,1035908187637710950),(928,684627416702812184),(931,1040449724912705683),(932,657604719426961424),(936,54429382639636),(944,441403896880578610),(948,1040432130579177622),(949,3726625148993387438105),(953,1008886589873487968),(961,131402847543397),(964,252556090025577527100190015492),(965,18777576767992760172867340998686711880),(969,80273342496820),(977,32040076413534073967443996),(980,9445746394416463446176),(982,9408924968811555397777),(984,140753327849599),(985,123314603042283878139674697),(986,486444288650321940),(987,1153054010523623551),(989,837766848812695697),(991,972895730905047193),(993,77682892722613245707739289),(995,140203907670206),(997,8302025743298712903840),(999,1837528577726980174),(1001,162179173105668),(1002,4161134631),(1004,490941842843090993),(1005,69826572460105),(1008,5838921781),(1016,262473513724754995070386872324),(1020,486444289657053225),(1028,1148544913673797807),(1031,454900949786730532),(1039,123615321566895229081010180),(1042,454900949786730537),(1043,262461424171356899302904479748),(1044,262461424171356899304313880582),(1045,3557163037),(1046,5838921778),(1047,262472305868968153700064526356),(1048,69824827285557),(1049,32989040254996),(1050,1040444),(1051,4161134609),(1058,62129655521297),(1066,110016419044542853218402348),(1073,1677901829),(1079,1819512527466627089),(1084,262472608100405039658971791377),(1088,47831507476487),(1092,1819512527802261548),(1094,69826572509278),(1096,491575),(1097,463922444504809545),(1098,270245116378251269),(1099,46732801155094),(1100,46732935602205),(1101,67626139820100),(1102,69825297276990),(1103,69823140833611887920095368),(1104,463924093772177430),(1105,382838957635182617),(1106,382838957366747161),(1107,1148536666665377990),(1108,279806488954909476201370820636),(1109,2576128480483544409433133333757958),(1110,4169455109649369538630),(1111,572024230469492798),(1112,2287666511357753499685),(1113,65894058146370255682830449),(1114,51682885394454),(1115,34088551882774),(1116,9371648620261259255829),(1117,572013781216305193),(1118,7181082665),(1119,77077913371508819166044296),(1120,53332152991769),(1121,60480052568134),(1122,977365238222061640),(1123,977365238222078024),(1124,4564091872696187459703615619661840),(1125,454916894853079117),(1126,70126220757662197494333593),(1127,8560329699926144901289),(1128,1040450275608436886),(1129,8523143429417253658646),(1130,140754602811582),(1131,69827176415287),(1132,9445723813186206244884),(1133,92368641335345),(1134,30240126828564),(1135,32039854985043497118449708),(1136,9408924975409699152034),(1137,7933005284632488460420),(1138,123314344765352696628232269),(1139,981897982156275784),(1140,454903698095767557),(1141,1564720),(1142,833250047327371304),(1143,9445818460806594502832),(1144,15052921508301967499268),(1145,9408920467961378750670),(1146,1153054010523623612),(1147,1153054009516851357),(1148,8781695141206178586793),(1149,1148522920622260386),(1150,1085497814807855266),(1151,140752253845613),(1152,999920078253678749),(1153,69825297342526),(1154,9445746397715736690893),(1155,5192893613644031862410346663313480),(1156,46733808001044),(1157,1040432681274646678),(1158,103915527094429),(1159,999920078253432979),(1160,67623522172948),(1161,9408924949018198687901),(1162,8523538487),(1163,29139474219027),(1164,277331515607596912021892333612),(1165,486444288650149893),(1166,77380661335249289106178205),(1167,98531513046213137300832328),(1168,69822679760934),(1169,454896551270432809),(1170,7583793169),(1171,65288783381671362859958405),(1172,16107003952),(1173,1040432),(1174,32040260876468462656102420),(1175,32039670540121858879045636),(1176,463926290647785513),(1177,32038784961280735921094660),(1178,32989040255012),(1179,9408668240540165488790),(1180,572010484829143110),(1181,8523276336),(1182,62129655382057),(1183,56628540219439),(1184,34088551882790),(1185,8043748802220925706402),(1186,9445881505702342918306),(1187,8523620432),(1188,486444291267928132),(1189,454910296977907782),(1190,262460819671553603842240454660),(1191,454892702644117542),(1192,4169419054460850004009),(1193,69822679785510),(1194,436895898602479645),(1195,90713266470932),(1196,62128917299273),(1197,9445881514498435940514),(1198,7379517335199241650196),(1199,62128917282889),(1200,262470492037476325645896499244),(1201,30240126844950),(1202,508967788103868510),(1203,5838675976),(1204,1450044),(1205,360328107062009881),(1206,62128917299217),(1207,5571574309482018545689),(1208,454914145604223049),(1209,85767611424789),(1210,414377900130246676),(1211,414377898519330836),(1212,40134926082068),(1213,454910296508121096),(1214,118761685434463),(1215,328801260268757017),(1216,109956867596340),(1217,38387896282777701094899756),(1218,10133643284),(1219,900819986737045558),(1220,1450046),(1221,68009751991577410062631048),(1222,382836208453320729),(1223,140203706269759),(1224,67627213692996),(1225,140203706007647),(1226,1080917243057479732),(1227,6913040431),(1228,122060287959063),(1229,9194119188),(1230,508962286787174438),(1231,382843355278901268),(1232,382835108740366361),(1233,46732935602201),(1234,900799097895395409),(1235,66497856775238581711151237),(1236,3691298841),(1237,69825297104947),(1238,572008833883758630),(1239,436895898602676292),(1240,5838675988),(1241,53332622876701),(1242,1819524075560099884),(1243,110016271317446433922424869),(1244,8523751465),(1245,9445881515601101832366),(1246,69826370789398),(1247,9194119190),(1248,62126568210477),(1249,450608),(1250,7583793193),(1251,29138735923205),(1252,14966071376),(1253,77379369946068889254510749),(1254,29138736037907),(1255,3726571094801937383449),(1256,4685981953712290521136),(1257,8523161617),(1258,3691421734),(1259,689126064366452752),(1260,46732801359901),(1261,89615902122005),(1262,69825901289545),(1263,1819516378978697269),(1264,14905446626656480796713),(1265,328789163828887559),(1266,4026867729),(1267,999917878961954969),(1268,454896551404675113),(1269,631419243803661406390946308244),(1270,1153061708313141463),(1271,67625669918740),(1272,89614224400404),(1273,2292174754193703449684779915591684),(1274,1040455223679312073),(1275,9445818464106941358256),(1276,328789163828887577),(1277,572013783363952665),(1278,60480052420678),(1279,495452589698629654),(1280,572024230469492830),(1281,569520428081633533429688893576),(1282,80273342496881),(1283,1013428677844263110),(1284,15033172055),(1285,972895730301067411),(1286,9408911456361258516642),(1287,140203907621071),(1288,60480052568102),(1289,38387490413869084560539692),(1290,8523259933),(1291,4161134633),(1292,65289927187904618030112904),(1293,4132561606655657517102),(1294,6107619353),(1295,3394583760616297144391),(1296,34156176249234388490338350),(1297,68010268680581851062206621),(1298,77380144799408473029337248),(1299,65289410679057909577621637),(1300,130857387212871),(1301,127004733988935),(1302,3984951628018747736073),(1303,101167352037399),(1304,508946894630821896),(1305,508946894631018513),(1306,56631627620431),(1307,463918595878494230),(1308,262474118076966323544475885574),(1309,72846340934459736156848304),(1310,572010484828921881),(1311,1040432681274491015),(1312,1153061704688918703),(1313,1148541614937563352),(1314,1148541614534877334),(1315,8523317296),(1316,16107003984),(1317,250093509938992619872183500836),(1318,572019282331623472),(1319,140202631618623),(1320,131951059410985),(1321,572019281995808830),(1322,119860593524788),(1323,56631627399206),(1324,463926292795432998),(1325,32039928803546090067664916),(1326,279804977871408416812245041188),(1327,572012684523511885),(1328,1153061707239080118),(1329,32039965719555534293139484),(1330,77374979080490209713233961),(1331,1080990362929848372),(1332,277331515607583399023986941996),(1333,17047142463),(1334,7583809553),(1335,77380144799411771899838671),(1336,109963377180735),(1337,6752265019837868179496),(1338,824242854582845492),(1339,1071984270166646953),(1340,1148550411634270377),(1341,69825297080375),(1342,118761685827607),(1343,7047444454062500708488),(1344,508960089106317320),(1345,69825498669085),(1346,90716488089668),(1347,118210788769887),(1348,382843355748802580),(1349,262474420308376188456381071364),(1350,1787959290313760772),(1351,69825498669118),(1352,15053052129185513554001),(1353,508967237811183693),(1354,495452590638030889),(1355,6510305365),(1356,495452590168531017),(1357,9445881440274957778966),(1358,69825297047577),(1359,463926293533237255),(1360,55531042119757),(1361,4026900521),(1362,8560262138234951344264),(1363,40133852299281),(1364,34088551653395),(1365,53332421550148),(1366,463924642386993193),(1367,69825498669141),(1368,454893802491289620),(1369,5704458259),(1370,3691192340),(1371,508967235126427693),(1372,1076422440126906413),(1373,83017289097269),(1374,69826371133495),(1375,238718270792957957),(1376,1148536666665377993),(1377,38387305905880556045148188),(1378,572019281996062790),(1379,4169419077551936315400),(1380,4027015223),(1381,1076416942568824873),(1382,9371959419221404950654),(1383,62871559003799854209179781),(1384,218258762702873),(1385,15053020599040051159118),(1386,40134926082070),(1387,34088551882777),(1388,8855473044871222468647),(1389,69827176046639),(1390,69825296998447),(1391,9999425544),(1392,2271892348216903025082114740125712),(1393,4132561614353581309996),(1394,463926291520200745),(1395,572019281995890729),(1396,906210496284196716207894282286),(1397,52232104517700),(1398,277330608876325199904686833680),(1399,277330608654923736974124187664),(1400,1040453574210543817),(1401,29140078370836),(1402,250089278182088114108220383238),(1403,140203907727582),(1404,1153061708514517214),(1405,6375833623),(1406,7181475876),(1407,140203907596478),(1408,56629546868774),(1409,3691372566),(1410,247725470584791078),(1411,454892702778163205),(1412,122407871671488170749919248),(1413,56631627227183),(1414,65287897906426778783719557),(1415,59380540940324),(1416,262473817100029646078455365636),(1417,463924644064911433),(1418,56631426293839),(1419,77077913376038260135559344),(1420,59380540940356),(1421,6198808653876867432469),(1422,55531578957860),(1423,900805693085909013),(1424,17046528094),(1425,8523595835),(1426,4685981961960171225126),(1427,454917444675936324),(1428,1071984270166909129),(1429,1148550411634532553),(1430,56631627014151),(1431,423372453927411726),(1432,5152264412786800244220819554238480),(1433,3691192328),(1434,8523317307),(1435,1842034377115516977),(1436,262468980252908922211569647622),(1437,454889953395154949),(1438,393263),(1439,1085495069048594558),(1440,972895727079120967),(1441,463893304023654407),(1442,7181475908),(1443,69826370846779),(1444,30239925518361),(1445,77077544224957611994587298),(1446,83021651173429),(1447,824249994830913561),(1448,72844717400281775747604625),(1449,175654130839355399),(1450,328789163828871193),(1451,32040260732335680246677510),(1452,1148550411634417830),(1453,1819512527466668073),(1454,8523218991),(1455,981902380337037398),(1456,1040453574143320214),(1457,972895730502393991),(1458,10201260056),(1459,314468809981099630207420448812),(1460,50583642480708),(1461,56631627382820),(1462,3800358072196287201305),(1463,122106193763037307189280812),(1464,463926292258414633),(1465,77380661380308376600780976),(1466,70126220906306276918108296),(1467,6510313551),(1468,14942434715138039472204),(1469,14610393321811267543116),(1470,72846340961476933524832328),(1471,906210194089666827543604756526),(1472,62129655382033),(1473,122060220317767),(1474,1040450275608019079),(1475,968374535534575763),(1476,8523395679932774949014),(1477,8560262138234951237764),(1478,8560329690579020873862),(1479,8560262142083645120710),(1480,9445881515601102094542),(1481,900812289819967513),(1482,141303418437728),(1483,66498484090639526938181777),(1484,53331616145476),(1485,385041),(1486,1076479072627450006),(1487,3691421721),(1488,633891794760818651597568679956),(1489,56628540227631),(1490,463901001544548359),(1491,17614360175956980570034520299795529732),(1492,56631426162767),(1493,8560118005452541853745),(1494,38217860739756093822885803305158148169),(1495,6510215247),(1496,1148538315999994054),(1497,88255311515560969450618884),(1498,3910988997042844672022),(1499,122608969900183),(1500,53332622778385),(1501,8523317303),(1502,67103352950414751847989380),(1503,1819524076030214197),(1504,60754721230774898969837608),(1505,4665489063924219245439207366377620),(1506,53332488593477),(1507,1040449724912951449),(1508,130299040931908),(1509,65288783381671362860032133),(1510,972895730301067417),(1511,123709890871380),(1512,6510313559),(1513,508963389319012425),(1514,572019281996005438),(1515,9408663730892821512342),(1516,277329097792774594871943348260),(1517,7969822190145161560199),(1518,123709889871900),(1519,62870636653085369849487496),(1520,6198813158030546354216),(1521,6510272592),(1522,9445818464107209556049),(1523,572019281391935567),(1524,4132561614353581309989),(1525,122105418945713875579994118),(1526,454917444139032612),(1527,463926292661215268),(1528,1819512527667970077),(1529,454917441991155717),(1530,88859848212345678522023959),(1531,140203706294494),(1532,3691421718),(1533,10133889077),(1534,4161085457),(1535,32989308690452),(1536,436895897662758937),(1537,3557138452),(1538,77380144799411771899830473),(1539,8892344075504718184593),(1540,88255274563521079140515880),(1541,29139474292756),(1542,463918595274121235),(1543,118761685901462),(1544,56628540252201),(1545,131398552535110),(1546,1153061707239088283),(1547,69827176546359),(1548,69822679785497),(1549,1639370194458222636),(1550,8302007728900203028615),(1551,7583752233),(1552,30240126902292),(1553,70126220825214540153864254),(1554,69822679760918),(1555,69822679785494),(1556,29140413816852),(1557,7896030706402270937174),(1558,963825851366449221),(1559,3691323409),(1560,77380661308244735987212496),(1561,77380144857966262831538351),(1562,123709756727450),(1563,7583752209),(1564,69823015346224),(1565,65289669010057028514816133),(1566,62129789542417),(1567,62129789599785),(1568,72845344589573134576918664),(1569,8892344075504718160017),(1570,1548350),(1571,454892702174257172),(1572,1564732),(1573,8486502191785355886792),(1574,100616455241791),(1575,59243416400319521383055493),(1576,4161183773),(1577,65289410679057909309161607),(1578,37178379937641641206448156),(1579,62126568210473),(1580,29140346839060),(1581,364833905914200072),(1582,238717171281338376),(1583,1148550411634614494),(1584,13503584177088541343783),(1585,92366560542772),(1586,70125667467947571225632921),(1587,8523210793),(1588,1153051261744439483),(1589,7969961814377993674887),(1590,1144037465621381325),(1591,1819524075560075305),(1592,101167351906367),(1593,1040449724912705686),(1594,1819512527131115566),(1595,1564849),(1596,67623992123440),(1597,40134791864327),(1598,69822679785501),(1599,13429734144349726933060),(1600,69822882502617717389164677),(1601,1013430327178879126),(1602,707149264137011284),(1603,495452590638293065),(1604,88859848212345678522023942),(1605,139653479661655),(1606,981897982155882520),(1607,10846928735012546469897),(1608,32038858784289676068962308),(1609,51682885484599),(1610,423386197889835033),(1611,633893310235221305262873223221),(1612,8560068465856640852101),(1613,8302034750497363517593),(1614,131957436235919),(1615,1819512527668027438),(1616,1008889885857849365),(1617,851235858467405865),(1618,463901001746030614),(1619,1040435979876753577),(1620,47833655091225),(1621,463918595274367001),(1622,14362787894),(1623,9408852905718818726041),(1624,9445881516150925041883),(1625,70125999540869944015618184),(1626,9371914347487110922366),(1627,22541666254865),(1628,53332488560657),(1629,77380144857966260683284574),(1630,1080947480969519125),(1631,508962288800735305),(1632,3800484190580187258921),(1633,55528894341140),(1634,17614218278326985646988745234605973532),(1635,689132665597231132),(1636,140752253198397),(1637,3006759),(1638,8523726942),(1639,3726625148993387438100),(1640,77380107883386930619195540),(1641,62128917241929),(1642,97315302375479),(1643,572019281391763503),(1644,1080973868241920017),(1645,1148541614467629206),(1646,62127776063527),(1647,56630687899703),(1648,34156213138218936416452684),(1649,8892344074403931488409),(1650,11953981098307493601284),(1651,65289669010057028514816145),(1652,572017629976780822),(1653,85772108210197),(1654,9445795936209307189405),(1655,6510329933),(1656,1080990362929848399),(1657,30829305680793252013326340),(1658,15089828488003660734473),(1659,32038674249289996760563716),(1660,51681207427091),(1661,18611342099260499994968271631872827438),(1662,68010268698602297355346065),(1663,51682885648391),(1664,963862685005815845),(1665,8892402627796626940069),(1666,21761550277852453192908804),(1667,21762140573662811898560516),(1668,4685981958111276752969),(1669,217710416232492),(1670,262460819745340580137078677510),(1671,29139809804293),(1672,508967237542551600),(1673,1008926177124515936),(1674,9445818464106941358281),(1675,906210496653181138927253831743),(1676,995408777883877400),(1677,999917878961954963),(1678,454892702778335252),(1679,67103352950413652806238343),(1680,247606143699950350403966746630),(1681,8043721778971679006760),(1682,684602124646391829),(1683,33551491843369857588731909),(1684,64987179116064012466552977),(1685,15053052129185513586717),(1686,32947139713126520442175516),(1687,1842001386330562566),(1688,972895730300821651),(1689,83569729527832),(1690,130857387474983),(1691,3800421132488487018521),(1692,1148541614467653830),(1693,81917307691044),(1694,454892702644117512),(1695,1044962120633180246),(1696,1148540514956050484),(1697,968375087236694169),(1698,1040449724912836774),(1699,463904850171043881),(1700,140753327849533),(1701,382835107062530056),(1702,463901001410486280),(1703,454910297112125460),(1704,131948576776265),(1705,7181492294),(1706,463926289976598566),(1707,4381493223491685054086858595696774),(1708,3394583752918373408805),(1709,17115798334821213194556887710734557188),(1710,631421661618267547455279857692),(1711,1450111),(1712,1153061707239268559),(1713,1450039),(1714,140754603065521),(1715,968358042658701364),(1716,70125630574459423940616337),(1717,262474420123940274566078980100),(1718,995408781038034996),(1719,572013782222954537),(1720,443746983879400091072975632908191170854953),(1721,77380144799408473028952116),(1722,1085491219885858868),(1723,3800484189480675614761),(1724,968374535333118004),(1725,144296838561439585736564737977131622113284),(1726,77379554481080115716661393),(1727,1035941177416278183),(1728,30238247649299),(1729,572019281996062765),(1730,64987179291690101799428148),(1731,3726625148993857298457),(1732,55530505150516),(1733,55528357437448),(1734,454917444138770437),(1735,69823399078959588527382553),(1736,9408812373322574774324),(1737,123709622001716),(1738,1788021416747499545),(1739,4685936917165052977193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2510315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26b2632c5bb18c9 0x31943ee8d970792 0x11cc22986d70e56 0x13bc2b6880b100e) (w 0x192c3338a9d0ede 0xf260b283790cca 0x284c21882791871 0x200427586dd100a)) (q (w 0x18f453d89810792 0xde433386650c96 0xe5c383880b02ca 0x20146cb87dc98cb) (w 0x13ac31886dd0b76 0x200438885d30956 0x260463283c90b22 0x199431e83970ffa))) (q (q (w 0x5941bc86670bce 0x17da1e4c7071016 0xf242c785930502 0x18f43338a7b100e) (w 0x1c1c1bc86650c96 0xf2437187fc8793 0xde4332863d113a 0x1dbc6758a5a8793)) (q (w 0x1aa45d245f7900e 0x1fec2558cb28dbb 0x3332383c071010e 0x13ac3154a7b8a86) (w 0x2e960b288010e22 0x29ea632c5431001 0x179c48f4cb388a6 0x1e3c28c85f69b33)))) (q (q (q (w 0x36761da859c9b37 0x592200c09d0801 0x13ac6324d9f89c2 0x361429881651b3e) (w 0xcb2632c80302ca 0x319466642438486 0x1f741d180c0865b 0x28842dc87fd0b1e)) (q (w 0x18f432585ad14ba 0x26b459188d703fe 0x17c42f38803100e 0xcb453383d10bde) (w 0x18543fb836902ca 0xcb45b08a668183 0x304298861502ca 0x16b42dc8c628183))) (q (q (w 0x304099831503fe 0xf442f387f706d2 0x59430a832d14ce 0x2ca412185b28183) (w 0x186c1c7835d0642 0x31942f388010ada 0xcb453383d10182 0x139a121c1650c2a)) (q (w 0x299c1e8824309d6 0x90e0b28615065a 0x90c3b489b90fb9 0x18541968a670182) (w 0xb2c167894c8487 0xdbc495837b0046 0x90c0b08163140a 0x17c40608c651646))))) (q (q (q (q (w 0x200c0b28807065a 0x16e446781648183 0x26a2121c2cf0fba 0x1fdc195825103fe) (w 0x16e415d876f0486 0x1d3416787dd0162 0x2ae4130424385a6 0xd741b0836b0cf2)) (q (w 0x5ac08b838f0722 0x203440188070ffa 0xd9c3fb41178182 0xebc34a838f065b) (w 0x350426e880104ba 0x1dbc12181170ab2 0x4cc060880d0f5e 0x101208bc16507a2))) (q (q (w 0x1f742dc824d0086 0x7fc1c782bb059e 0x1fdc0548367062a 0x57c3a38d6702ba) (w 0x5941e8811709de 0xbcc67b40438266 0xc54188820f05e2 0xd9c1c782cb0586)) (q (w 0x57c6b387f70046 0x20140998165100e 0x17541d441178086 0x1a6458785930dce) (w 0x341c04886b71566 0x16140b78863153e 0x2014401813307c6 0xb2c08b876f0086)))) (q (q (q (w 0x982121c2cf05a6 0xcc421886cf0226 0xe444cb816b153e 0x45c3b78243071e) (w 0x4cc02188050b0a 0x1ff2021c803100e 0x17f42dc872d1b2a 0x179c22988051652)) (q (w 0x10c431086250b0a 0x366a089c2550bae 0x9840d18d2b04d2 0xdac36f88070da2) (w 0x44c19881670ffa 0xe3c1ae84231002 0x200c060880d0722 0x3ec126411382ca))) (q (q (w 0x168446181ff0c32 0xed41e888050b0a 0x35046c884e907f6 0x594060880d1006) (w 0x1f7405882bb0086 0x3ee169874d059e 0x1e2c1d386191631 0xccc32484bb125e)) (q (w 0x366c0d18261066e 0x201c2c28b15153e 0x200c1f18165099e 0xb0c16581670ffa) (w 0x19ac59441178226 0x16e444f84e9088a 0x1564479424387a2 0x201408b880104bb)))))) (q (q (q (q (q (w 0x105c21584a30486 0x2034021816501f6 0x1f7405886150182 0x44c169874d059e) (w 0x144408f40fb868a 0x14c42b6856b08f2 0x201208bc6df100e 0xed41e885e71186)) (q (w 0x200408b84e90cf2 0x3ec1c5835d0846 0x200c08982cb0586 0x203402187fd02ca) (w 0x9040b240fb8182 0x44e07d876f0086 0x1e3c3a689d71aad 0xf4c2b689b30916))) (q (q (w 0x1ebc089853109ce 0x13bc02187fd07c6 0x44e0b280fb0ede 0x13bc0898a451001) (w 0x20340b280fb0ede 0x2a72021c0430182 0x105c63640c18a86 0x44e6ca876e81f7)) (q (w 0x12ac27585870af1 0x202c0b288010e22 0x26cc3fe41178086 0x65c0e142418f1e) (w 0x2fd400380c38186 0xe42121c5a10422 0x9040d18243058e 0x1bec21886af0d82)))) (q (q (q (w 0x33bc2fa8a130db2 0x230c58a83c91646 0x201c2b2856309f6 0x20142c283cd076a) (w 0x14c43a6880307a2 0x250a120c65d02ca 0x1c445d285870f6e 0x202c3d782411002)) (q (w 0x9060b283cd0086 0x90e48988910fed 0x26cc3c788f7068a 0x15646a088010ffa) (w 0x14c4120880d0cf6 0x10c40581650f5e 0x284c67d83708483 0x2c8c677856d151e))) (q (q (w 0x2bdc406854306de 0x2c542d085e70546 0x202c1f188071186 0x20142c283b50086) (w 0x90408b880307a2 0x24aa120c165079a 0x16842e98591045a 0x179c57b880d0b0a)) (q (w 0x20141da88031186 0x594021880b07a2 0x8c40b7422d8fba 0x15cc099876f1256) (w 0x18d41fd816509ca 0x35bc3fb8d5f045a 0x168412084af0fba 0x179c57b880d0b0a))))) (q (q (q (q (w 0x200c46180431016 0x5941e88805076a 0x18d401b824c845b 0x8b42dd82e30162) (w 0x230c2d085e703fe 0xf444028585076a 0x904257880302ca 0x93201bc0431016)) (q (w 0x2c417185bb150a 0x8b40ff8a56845b 0x2c420483970b0a 0x20141da88030b76) (w 0x202c12084af07a2 0x59401b84db0086 0x203433d895a845b 0x168410387f71abe))) (q (q (w 0x1ebc170859d0bce 0x16141da80431016 0x200c0b283d1100a 0x8c611687dd0482) (w 0x24ac6778cfb128d 0x1ebc403894309f6 0xdc2988b2307c6 0xed42ce85f30bea)) (q (w 0xf4440288030b0a 0x202c33d880d02ca 0x202c33d80fb0086 0xb1e2b280370086) (w 0x7a427d8b231425 0x2c642c889431b12 0x179c31b85d30bba 0x16141da87af1186)))) (q (q (q (w 0x200c0b283d1100a 0x10c4058241095e 0x8b43ee80370a62 0x18da0f4c2c70462) (w 0x20346a085dd1826 0xed411882c703d2 0x200c1e888050b0a 0x10c4058241095e)) (q (w 0x20320f4c165006e 0x161c52289430f6e 0x7a44008711174a 0xf3401b84df09b6) (w 0x10c40581650f5e 0x177429487b0806f 0x2004021880b0e22 0x1bcc6cc863683d3))) (q (q (w 0x20d44958bf10576 0xe5c06e8a02845b 0x189c3a68b1908e2 0xdbc1168bfd0ba6) (w 0x1f74402858518ce 0x2e3c3c785bb0b6a 0x11342ab833d0a5a 0x133c40381e914aa)) (q (w 0x2e9401b880307c6 0x202c3888d730956 0x59440084eb0086 0x283c2ac811681bb) (w 0x59440080dd101a 0x5aa06ec0431016 0x13bc099876f19d6 0xdc3fe84e109d2))))))) (q (q (q (q (q (q (w 0x240447e411782ca 0x23dc52a85270cb6 0x45c0f4c7af121a 0x19ec57f8af7056e) (w 0x45e021880b101a 0x26cc2878ced0f1d 0x18ec68a82af0ad6 0x1774250867b0f5e)) (q (w 0x3743fe80431016 0x143c6a489e4845b 0x15ac54b856d15de 0x16d43ee8805146a) (w 0x17743fe822d0b76 0x45c2988d410856 0x594403880d0cf6 0x10c405880307c6))) (q (q (w 0x150c06e411781ba 0x1ff42a189b2845b 0x31fc265423181ba 0x27c06b8403072e) (w 0x2ba42184241808e 0x33ea163c35504aa 0x1cac16383910582 0x1b3436b8aef0db6)) (q (w 0xb06659856d1646 0xf8c4038aaf0ada 0x1ff4118822d0856 0x45c06e80431006) (w 0xb1e55085768463 0xbce06e8a5f1005 0x251c11689b30581 0x10c40183e3100e)))) (q (q (q (w 0x1ff417980dd09f6 0xbce4c886648583 0x45c11882c114a9 0x8c63028af6822f) (w 0x45c118822d1019 0x1382116c0431016 0xdc060876f09de 0x202c08b8231101a)) (q (w 0xb0606e81650086 0x132c08680c301ad 0x2ac201839718fe 0x1acc38f81130b76) (w 0x2b4c57786cd0df6 0x15b467789b3155e 0x1ff43c98b230ad6 0x1dbc099816102c6))) (q (q (w 0xb043fb857309d2 0x201c118880d045a 0xdc40183e302ca 0x45c24a844d01ba) (w 0x100a061c0431016 0xf63c980ab007a 0x18e42ef865700bd 0x2e1c0cc86a50c6a)) (q (w 0x100c0388adf0022 0x75c01e80110766 0x1c7c08985bb0482 0x2bbc36686fb01a2) (w 0x26cc5578ad30f1e 0xf8c3d788070ffa 0x105c2b280371006 0x202c24a844d0842))))) (q (q (q (q (w 0x15b40b3846d0086 0x20342b5850f19de 0x14c408b81650abe 0x1efa01ec0c301ba) (w 0x59401e876f09de 0x16ec5c7403d822e 0xdc4028d970fba 0x10c4058495082e)) (q (w 0x1dbc27783790a62 0x203401e87f70182 0x45c06180dd0abe 0xe45be403782ca) (w 0x3043b780370b6a 0x157c406803d0fee 0x59426787af0186 0x45c24a80dd07c6))) (q (q (w 0x2bda01bc0431016 0x132a01cc6050abe 0xf60fc839f005a 0x26ba021cb230c1d) (w 0xdb4368405f8732 0x116433386610c9a 0x14fc23a872907da 0x18544038ae30bb2)) (q (w 0x297c060c0370ff6 0x2aac5f6858f0502 0x1992061c0370ff6 0xfb42b3810d9a2e) (w 0x1cac09280070796 0x1bec36b86a70de2 0x11641f640078d9a 0x44e29f84750cc2)))) (q (q (q (w 0x401283cb07dd 0x44c37d80070de2 0x17c4b88d4f0a32 0x30c31e86430b0a) (w 0x133c40389811556 0x1fec401861502ca 0x59c3fe8007806e 0x18ac3db8a5480bf)) (q (w 0x20043888d930b0e 0x17e30a816500be 0x15645218d750af1 0x19ec0b28d930b0e) (w 0x11d457189488187 0x9d413b856f08fa 0x185427d850d182a 0x181c3d780370ff6))) (q (q (w 0x45e28c867b15ee 0x25241c68aab0fb1 0x196c1a2856f08ea 0x146408b8a550bba) (w 0x181c1ae81e90f1e 0x1fec33d8af715fe 0x14c44d94117806e 0x494121878e824b)) (q (w 0x35042ee865b068a 0x1ebc3fe8981022e 0x30c400867b02ca 0x200c01b805f101a) (w 0xba45558be8824b 0x15bc228847d1292 0x1ff44c081d78ad6 0x30c40081250a1e)))))) (q (q (q (q (q (w 0xdc3fd805f101a 0x1e3a02fc6151006 0x2bdc30381e91802 0x35b2092c76f0cf6) (w 0xa0406089730856 0x25241748aab099a 0x1ff44c08125101a 0x200c28785871002)) (q (w 0xdc3fd805f0ede 0xa0446580c0824b 0xdc3fd894905d2 0x8b602b816e83f3) (w 0x44c084807907de 0x40c2c7811b0c7a 0x200c55588070182 0xdc4c087fb0ede))) (q (q (w 0x159c33040c18a2e 0x1cac03c85f907e6 0x18f408986d70212 0x40c1fc858f0236) (w 0x1fec4018aab100e 0x9f428b80371302 0x2aac0fc80c104aa 0x200c4c08117101a)) (q (w 0xdc02f876f0c2a 0x13c1e540c1824a 0x15a208bc3ed07e6 0x1652092c53f08ea) (w 0x7e613e815382a6 0x8c62c0850b0af9 0x90608d892f098d 0x1fea121c1610645)))) (q (q (q (w 0x5742734255806e 0xcde03084e68583 0x295219ec27f0b29 0x1fda1b8c5530aae) (w 0x9ec5da438d827a 0x2eba1d7c38b071e 0xad406743b388ea 0xf261b48bfc856b)) (q (w 0x734008812d017d 0x35424180b687f7 0x2a7c67b40b781b2 0x1c3206ac5851616) (w 0x55c39a4403889e 0xa24155444582b6 0xaae1248289867e 0x271c08c802711b9))) (q (q (w 0x186c1da8574867f 0x114604581ab07de 0xea2236c5971759 0x4ec37f43a98052) (w 0x5bc1628471826a 0x1a2a241c38b0722 0x1a3a24ac1350276 0x216226dc36b06c2)) (q (w 0x281439c44dd8016 0x158e13587d689bf 0x28fa2b4c4a71315 0x2c3bc457582b6) (w 0xe744a445778eee 0x137c2da84048b03 0x2ed22fcc3950726 0x59c06d435186a2))))) (q (q (q (q (w 0xf7428d88de8c1f 0x1f5c2da8b3e87bb 0x2acc06a451b84d6 0x27c41a3838f17e6) (w 0x1f242c287af1986 0x146c3e687bd13b6 0x67c3e8835d0cba 0x13342878ba08a37)) (q (w 0x1ee43d787c9073a 0x1f5c33d87bd13b6 0x3184461426b84d6 0x146c135461994ae) (w 0x12f46a7451b833e 0x1ad435d86850cbe 0x2012313c0790102 0x11462f384510b36))) (q (q (w 0x201c31acad11a15 0x22c4bd88028d4b 0x18941f284508d4f 0xa0435244518c42) (w 0x27e45aa86a708a2 0x1332228c76f059e 0x288417942418482 0x17bc32589811006)) (q (w 0xdbc33386650be2 0xbce3fe85311646 0x24ac16782c31299 0x2fb46a785d7005a) (w 0x18f431f864d0b1e 0x1a963fe839d100e 0x1f744a5821d1451 0x24ac2f382cf0c36)))) (q (q (q (w 0x1854352866314ce 0x159406e87fb0ffa 0x57c61540dd86de 0x1a9e2aa8a428d4b) (w 0x310a357c1cb134d 0x14bc4e546b38a5a 0x176e2e385da8d6f 0x1792008c011017d)) (q (w 0xe7417440bf8852 0x10a6085891685d3 0x241a0efc42f03bd 0x303c5e145e58d02) (w 0x38627780e08d9b 0x2e82241c08b0905 0x2bf41bd46d9823a 0x39415680ce86f7))) (q (q (w 0x13c420340cf81da 0x12ac58b42ad8166 0x1bfe33f8cb08dcf 0x137a28dc51b11f5) (w 0x2f3439e470d802a 0x2b944354739872a 0x2c427476990d2 0x35a3d8c85d0f17)) (q (w 0x1ede0b8816f0282 0x14fc5bd841508de 0x1a0e23e86828f73 0x1e4546810902d5) (w 0x1bec20a87b70102 0x36023dfc5170a22 0x20403c869301ae 0x154435147b78f6e)))))))) (q (q (q (q (q (q (q (w 0x7140e0807908de 0x29b40b78ab30536 0x2ed20e2c92b06de 0xa6e1b4893b0596) (w 0xc4211bcb05046d 0x15f2199c3330662 0x1b22351c5590cfa 0x2c42847c9894e)) (q (w 0x7140998c828fa3 0x38c3dd8328838b 0x19c68f81910366 0x18627183df00c2) (w 0x18409988b71009 0x7143bf89e71036 0x674256884106de 0x154c61a857b032a))) (q (q (w 0x22140d288830f9a 0x2c42f852d0d46 0x126c3e44061839e 0x1e8c4b88874832b) (w 0x199c44e864b19e2 0xdbc215887f0cca 0x123431241b39082 0x237c51087050596)) (q (w 0x192c2f88cf10dae 0x21fc59186650cce 0xdbc44180d10aca 0x6cc43a83e3110a) (w 0x14c42ab86c90856 0x221403081950af6 0x68c2b281a50d46 0x2c42f81cf0a5a)))) (q (q (q (w 0x3460d181b280c3 0xb2c06f85db0c3d 0x9a4678839d0586 0x20120d9caeb08ee) (w 0x1e8c52d41c5823a 0x221406881b30a0a 0x159443f888304ba 0x105c27588410346)) (q (w 0x13b43bf81c50856 0x346005885f00c2 0x15641a288351109 0x34434086b311ee) (w 0x1b2a068c00b10be 0x4741a3817108de 0x2acc16182cb100a 0x220c43f892b106a))) (q (q (w 0x15fc33e81b3910a 0x34436485570d66 0x21040e7852d032a 0x184276877f09d6) (w 0x6ca068c00b10be 0x10842a986b304ba 0x13b4420877f01a2 0x2c42f806109d6)) (q (w 0x126c2ab857a80c3 0x186030885081a3 0x220a0cac7d110bd 0x1d7447b81b383fa) (w 0x1564442825700c2 0x24ac44241c5832a 0x220c12e82d303fb 0x105c0e28579094a))))) (q (q (q (q (w 0x654030875d0a5a 0x12640d98884838b 0x1b242ab857908c2 0x1d74296862b038a) (w 0x7f20d9c19500c2 0x1a0444182d30cfa 0x6ce030875d0366 0x1dfc42083f51009)) (q (w 0x654275885109da 0x186030875d0366 0x168a0d9c34511ed 0xfba0e2c29f054e) (w 0x353a0fec3f1075a 0x362c2e5429f823a 0xeb6188831505e2 0x2e3a1efc0a90835))) (q (q (w 0xe2a20dc3ff0886 0x2e22221c38f04f6 0x29a42b7446189de 0x9ec130448d8b02) (w 0xe3c581838b0666 0x12f4062433386ce 0x126626684c90976 0x12b60ae84ef18a5)) (q (w 0x14fc633843707b9 0x56452243dd9366 0x37c33444c989da 0x353c21c892e8a0b) (w 0xfe4334c39d099a 0x5ac67a81708d47 0x11bc62d83f08d67 0x17ec395872d0dae)))) (q (q (q (w 0x192462a8c788e0b 0x35c42c285ed05ca 0x1a4c378827301ea 0x19a420a86fb125e) (w 0xe744a58aab08b2 0x1ec2ea85d70ffa 0x2b1c1d0893d187e 0xdc3fd8807090a)) (q (w 0x3d61678165099e 0x1ec0c581070cd1 0x2032139c0710106 0xdc64d8caf05e6) (w 0x41c08143a182ca 0x11dc03882730316 0xe841da83ed12f6 0xe746c9815f03a2))) (q (q (w 0xdc3fd880708a2 0x1ff407a880102ca 0x1ff41ce8a3281eb 0xdc3fd80f50e9a) (w 0x3d460f87f681eb 0x15642758af081eb 0x9ce56882be8207 0x7be0f78d350471)) (q (w 0x202a16dc2e105b5 0x2bc6ab42e181ea 0x11d42b6445987a6 0x14cc25f84d28f77) (w 0x1eee29c87ba8f93 0x32023e6c38d0edd 0x37c46f47d183f6 0x1f66004880c8faf)))))) (q (q (q (q (q (w 0x21d610e8d450ffd 0x200c3ed80dd1001 0x1f6443a87fb1016 0x16dc53b40dd901a) (w 0x163c2c388fe90eb 0xd1440087110c7a 0x20d453d86631302 0x179c300836f006e)) (q (w 0x200c30a87fd10ea 0xf2a06ec80d01ba 0x2aac37d86f1045a 0x260a116caa1089e) (w 0x2ff243ac64b09fa 0x21d437b8aed136a 0x16045b48ae290eb 0x2a841168d8b10ea))) (q (q (w 0x2e4c045897f089e 0x3d401b87fb1302 0x1ff406e87dd1006 0x20342cb88070fb2) (w 0xf5c2ab8c9a81bb 0x200c02f82e0845b 0x3743b78165045a 0x1c17047d99002)) (q (w 0x2a0c1ee42e19006 0x1ff406e82e087bb 0x350a170c7d9101a 0x1f7410e830711da) (w 0x59406e876f05c2 0x28c2a3876e81bb 0x1fec4858133014e 0x1dbc0af816485c3)))) (q (q (q (w 0x92416e874d036a 0x151e4858133043a 0xb8453a816f0edd 0x1fec099854700e2) (w 0x4cc4df42e19216 0x141a2a3ca750ede 0x202c0b2824302c6 0xb840fd8547117e)) (q (w 0x2d2c06e890b043a 0x2eaa170c0dd0f5e 0xd740b7838f00e2 0x1f4453a876f194e) (w 0x4cc17085b91696 0x87406e87af1216 0x1b3c32f87fc85c3 0x141e40382cb0586))) (q (q (w 0x141c68884231001 0x179c3058275065e 0x5bc03c816b0f5e 0x28345db88f8865f) (w 0x23ec1928133065e 0x1dbc10e80dd0f5e 0xb84115830711da 0xe3a197c0370ff6)) (q (w 0x21c16980d9037a 0x1d3406cc489036a 0x1dbc10e832f1932 0xb84115830711da) (w 0x18920dac0370ff6 0xdac2fe85d708ee 0x12541c7872d057e 0x37432e8597100e))))) (q (q (q (q (w 0x8ac18388ed0ede 0x6f601b87fb05c2 0x2004197c8eb0845 0x1fec06e81bd1a22) (w 0xa545eb41bd806e 0x914123821d0f5e 0x4a2122c0dd05c2 0x187c2ca898107d6)) (q (w 0x1e3c05c82450ba6 0xe2c0fa834517e2 0x1a1434882bf0d6a 0x1d3409d8135092a) (w 0x1dbc01b87fb01b2 0x201c183822b11da 0xb0c1658133036a 0xb844018023037a))) (q (q (w 0x117c59741299016 0xafc2fe838b08ba 0x1254094872d0d96 0x201c0de82cb0586) (w 0x1dbc06e865d0b2e 0xb84115830711da 0x4a6401880b0046 0x16542e98c450489)) (q (w 0x260401181f5057e 0x5bc559846f0c4e 0x5ac3fe89730172 0x3643a68129036a) (w 0xdc3fd88031016 0xb8411588ed0ede 0x26040fc8807060e 0x6d640180370ffa)))) (q (q (q (w 0xe44312827f1459 0x3220dec2cb0bae 0x33e416181c115d6 0x136c342838f01e6) (w 0x14dc08440c98d42 0x12142b789591732 0x16542ea84231002 0x201c06486b503ea)) (q (w 0x5bc0de807902d6 0x26043fe40c99006 0x4a40da83190192 0x1fec40580d90046) (w 0x8ac476876f006e 0x3ce18380dd05c2 0xfcc37a844f0795 0x4260b480d707de))) (q (q (w 0x20431386431765 0x422094c1711a9e 0x91400641b58276 0x16542e9861d07da) (w 0x1d3428d80bb071e 0xd741c5834512e6 0x165c26781b50192 0x1ff44c081290236)) (q (w 0x200c06c80f31af2 0x202c01b87fb01ba 0xc1c17088ed0ede 0x6f40fa400d8456) (w 0x6d40b78627001a 0x133c2cb81290236 0x202c3fe89811006 0xb84476876f0ff6))))))) (q (q (q (q (q (q (w 0x29e401b822b060e 0x952006c16501ba 0x1f7440587fd08a2 0x169c33c40c9801a) (w 0x272433c40d989d2 0x9542428c3f0bce 0x343ee880b01ba 0x6d66c98a4481e7)) (q (w 0x3240af80f31002 0x3743e3816501ba 0x196c28586368193 0x202c2ff867b0bbe) (w 0xe2c15d82cf068a 0xd7428d87dd071e 0x3606e800d0192 0x196a064c55918bd))) (q (q (w 0x177c2c3835d188a 0x251433f80390846 0x17da06ec7af0cfe 0x14b42268ceb12ea) (w 0xdc3fd850f0b0e 0x174c4c08b1881e7 0x1c44079865b1006 0x3ce2b28615006e)) (q (w 0x20341068835068a 0x376006880501ba 0x199c13d864b1425 0x24ac41a86651646) (w 0x155c02f41bd86de 0x203421581bc83f3 0x374298855906e2 0x35a06ec00d100a)))) (q (q (q (w 0x11bc0b8816f0276 0x35e55984150df6 0x24ac41a827b0085 0xe402f404386de) (w 0x1dbc021880d037b 0x1a0c54b880701ae 0x201401b87fb0766 0x10e06e8801001a)) (q (w 0x203406b81bd0edd 0x1a0c1d980430a86 0x200401b87fb152e 0x10e0b2880701ba) (w 0x84c1d0846b04b9 0xfb206ec00d1016 0x202c24282459302 0x2e0c01b87fb1002))) (q (q (w 0x202c24289c902be 0x10c0b280dd1002 0x35a06ec0370ff6 0x35e54b86830766) (w 0x16f46bc831b1931 0x11ac61e874d09d2 0x108c12e85e70a36 0x35c40085590426)) (q (w 0x3743b784510fba 0x202c40380370ff6 0x376006804302ca 0x984401851d12e1) (w 0x15242a8863f11be 0x2f544578b470ff6 0x20d416582c3006e 0x202c40288071256))))) (q (q (q (q (w 0x3744068a6706de 0x2c32006c00d0086 0x343fe4043825a 0xa5c14e85a2801b) (w 0x1c2a06ec1c5071e 0x230409f84c110c6 0xe640d541c58a7a 0x91e09f84d88357)) (q (w 0x1ee20d5c47d0355 0x201c56181ab1552 0xda454780370ff6 0xf74003800d0fee) (w 0xdc3fd87fd100e 0x35c3b741ab8fba 0x6ac406803900be 0x201c0b280370ff6))) (q (q (w 0x200a02fc7fd1002 0x1f7402f880b01ea 0xa4018823c80bf 0xdc4ca87fa81eb) (w 0x123214ac8010357 0x1fec40182e90502 0x49454782950c2a 0x200401b87fd0ff6)) (q (w 0xa542c08802852b 0xda401b87fb0ffa 0x1efa14ac00d0fee 0x201c00389811732) (w 0xdc14a87fd0ff6 0x1e00687f71002 0x200400387db1015 0x1fda003c0370ff6)))) (q (q (q (w 0xa56400800d0b9e 0x203414a81bd0ffd 0x256440541bd800e 0x200401b87fb037a) (w 0x1fec23a87be837b 0x201c2b5856d006e 0x1dbc3fe800d0fee 0x3020dec801037a)) (q (w 0x1ffc003880d0072 0x20040de8531052a 0xe7416588548183 0x1efc575826908ba) (w 0x304405895f090a 0x1fec3db86830e52 0x1fdc40387fd006e 0x343b781bd1002))) (q (q (w 0x29b45278c3c85c3 0x1a7413486fc8633 0x12cc1cf808d0576 0xf6403383ed07e2) (w 0x11c2428167076a 0xccc0a680c480cf 0xfb43c980ef0a82 0x359c27483b500ce)) (q (w 0x6f4298822b100e 0x121400687f70f1e 0x2004288880b0ff6 0x2b414a87ff0ffa) (w 0x19e170805f0e9a 0xb5c53f860d0cf1 0x19c35780b9121a 0x143c18c874d015a)))))) (q (q (q (q (q (w 0x1ebc3fd84850ade 0x14c4003880d00be 0x20043c782e1037a 0x1d32003c0371016) (w 0x1c0e5805f986e 0xb8400687f71016 0x1e3fe80c10f1e 0x14640d580c10ff9)) (q (w 0x1e3fe8801000e 0x1c0b280390185 0x200c2e9858080cf 0x1fec00386810c6e) (w 0x4cc67440c1806e 0x161c06085e7173a 0x1146ba85790a1e 0x1c49582bb0d02))) (q (q (w 0x1ff400687f706d2 0x19c40684ed03f2 0x1a022c165000e 0x21d412040679b26) (w 0x7bc1d6814108a6 0x22c1b48aa90bce 0x21d444d86628183 0x2a846c580c1089e)) (q (w 0x26046c78b9312f6 0x159440388051006 0x1ffc3fb83690c2a 0x343fe80070016) (w 0x1143b7808b07c6 0x363401e40c18fba 0x1a3c36586b5151a 0xaf4322864705e2)))) (q (q (q (w 0x3534490831504f2 0x22c060820716da 0x1ff43fb8369100e 0x34022876f0fba) (w 0x32543ff403d84aa 0x343fb85310ab2 0x1dbc0038c5f000e 0xf601e880d008a)) (q (w 0x306003821302c9 0xf4061c00d0659 0x1fdc10389a8807b 0xf4402876f001a) (w 0x4a201ec0450fba 0x1fec3fe89731302 0x1dbc401803703d2 0x19fc01e822b008a))) (q (q (w 0x1c2ac86050c0e 0x201465587fa818b 0x3be00687ff0fee 0x10ea062c0c502c9) (w 0x1143b780ef1312 0x1c33f80c3007a 0x19fc06289ed018a 0x311407940c5800e)) (q (w 0x31440683690ffa 0x3400387f7100a 0x4244f740c5808a 0xda44de86630282) (w 0xfcc383874c81df 0x179c31c84730962 0x357c32883b101de 0x1a043fd87fd1302))))) (q (q (q (q (w 0x1fdc01b860f02ca 0x1143b7800d000e 0xf406285b70b2e 0x30c4c48638808b) (w 0x19fc37f85ff1aea 0x3142db8045101a 0x2e4201ec007007a 0xd441c540458842)) (q (w 0x30e00687f7100e 0x19c11881d100bd 0x1fdc3c780c30ede 0x19f42ac880b001a) (w 0x594211835d007a 0xc2202fc80d000e 0x200c3fe85d3073a 0x17c296890d0cb6))) (q (q (w 0x3043fd835d056e 0x1ebc01b84230cfa 0x2034003800d0fee 0x341c6405f82ca) (w 0x6d43b740c180be 0x59402f81330182 0x1f3202fc007101a 0xbcc27140c1801a)) (q (w 0x202c09980c100ce 0xf401b805f02ca 0x19c17984e08183 0xdc02f81651016) (w 0xa6c3b740c3807a 0x17c40588070186 0x30401e800d0fee 0x202c29a805e8183)))) (q (q (q (w 0x201c00687f7007a 0x31649784ca8187 0x11cc24483530af5 0x19c06083d70b0e) (w 0x17c061876f05e6 0xdc3fd803d1016 0x1ff4122800702ca 0x3041da80370ff6)) (q (w 0x167431e8c16800f 0xed4003880514ce 0x1fdc01e805f0182 0x9ec2e04007801a) (w 0x2a3c5918cef0ada 0xe3c41a8a7b15ba 0x80411b400d86de 0xf63e3885e806f))) (q (q (w 0x2d7a02fc4570b39 0x2d7a033c5230a52 0x2e9a060c5550ab6 0x51456a40c3826e) (w 0x3ce340890481df 0x62c0c680ad0651 0x4a645889348213 0x137a0a2c3750971)) (q (w 0x7745004165970a 0x6d60ae8b848357 0x8d2022c55d0089 0x5a411c41bd85fa) (w 0x4dc0a088ab11ba 0x81c4a08ca506e6 0x82c49f82a883bb 0x7a61bb82a50bea))))))))) (q (q (q (q (q (q (q (q (w 0x215a0f7c33f1519 0x100426f41f98016 0x82e277874707a2 0x24b2118c55d09c9) (w 0x58426f423596ee 0x15644a2423782c6 0x91608e89768483 0x1e5a12ac4dd10cd)) (q (w 0xffa14ac7990016 0x58c0b08695072a 0x7c1c983fe82c3 0x58464189430036) (w 0x34fa0b0c4eb0826 0x16dc466429b8b6a 0xaa6504885a854b 0xea215bc5191095))) (q (q (w 0xb5e5878b6b086a 0x31ba170c3471145 0x2efa178cc67193e 0x129c2c142f396f2) (w 0xc56296865a8613 0x1e220b2c23702c9 0xf5c2d6431998f6 0x14b46be431b8c02)) (q (w 0xcce2998334865b 0xbfc181814d1671 0x13a219ac2eb184e 0x13921a8cc270266) (w 0x57426f435382b2 0x3474102849086e3 0xd1c1a6894f12a2 0x1e721b9c2cf05d6)))) (q (q (q (w 0x22ca1bac84f13b2 0xe3600a801b003e 0xdc427243998a52 0xe743f2437186a6) (w 0x6d438e439f8fc6 0x7c00d870c836b 0xc260e783088743 0xea6304855f0ce5)) (q (w 0xe821d6ccd90ec5 0xff21ecc5270a5e 0xffe1c583dd868e 0xe82200c49f0741) (w 0xc242be81db0aaa 0x138407e8c4a83b7 0x189421782e481fb 0x14ac18442e58c42))) (q (q (w 0x127c2a982f48613 0x12dc27585830afa 0x2b042ac8b908827 0xae615c80e28877) (w 0x1bec34984951399 0x296a228c541082a 0x2c6c6008519178a 0x114e3b687ef0f1a)) (q (w 0x1914321858b1341 0x1cac086445f823a 0x11f623a85670dae 0x207a006c5430019) (w 0xca2246ca910916 0x12460c9818b14e6 0x1c0224fc5b50dcd 0x12ce51282f50a52))))) (q (q (q (q (w 0xbd4079c4a501e5 0x19d225bc5590072 0x40225cc6071866 0xc02080c4210aba) (w 0xe4414c8c0312c2 0x2b6c31144218716 0x27441c744c18be2 0x141e1408a4c89b3)) (q (w 0x2c1a285c1151805 0x26821d3c3a71212 0xa401384cb0c8e 0xc9c35281888a6b) (w 0x155627681008a8f 0x22741bd86e30e11 0x17c42f786650c7a 0x1a44444457d8cce))) (q (q (w 0x48c2cc83048b0f 0x16660968c4e8b17 0x10ea2d1c119157d 0x100221dc67d09d6) (w 0x13ac5ba44018926 0xf4461d820a8b4f 0x172c4f186908417 0x67c39c87408b83)) (q (w 0x2fe1c680be8be3 0x281a1c6c5511441 0x2dac42745f79286 0x18062ae86728bfb) (w 0x12f418786dd0b0d 0x534189430f8c8e 0xc543cc4313840a 0x2fb218ac345069e)))) (q (q (q (w 0xa24319460583ca 0xa9c4a046098cea 0x24bc14f42a78546 0x18362cd8938853f) (w 0x183e35988811a5d 0x134a0e2ca1d0389 0x14e42f583c313fa 0x14e63688d2a8787)) (q (w 0x1a4a2f5ca15000d 0x343fa461d809e 0x1fa43f7800c8c67 0x1a5620085788cbf) (w 0x24aa34ec36718a1 0x1ace0e786a191b6 0xb2c17f82810c41 0x16468646e3869a))) (q (q (w 0x1bf61a38bfe8dcf 0x335a380c4950d95 0x9e449a470786da 0x1c2e37781168e13) (w 0xc5a386c4ed19f9 0x13062f484c119ba 0x1052164c2c9071d 0x247a388c5490aa2)) (q (w 0x198c363863d0dde 0xa5c18b472d968e 0x1a04602474d95b6 0x250402a88b68edf) (w 0x126601a84988f13 0x14ac29285f705e9 0x1fca2fbc4ef0f56 0x23242bd84ab186e)))))) (q (q (q (q (q (w 0x1f7c00882f50aa6 0xf8c0ac815f0e3a 0x7342fb87cb09de 0x1a043f9401197c2) (w 0x1fac20983b5158a 0x13243fa84e70fda 0x441ef871d0e8e 0x462fb81cd09de)) (q (w 0x2e2c3408c730b7d 0x3c1e9815d013a 0x7342fb84130022 0x104e32f801189de) (w 0x13bc2b5853115e1 0xf7c0af83288993 0x6d42fbc4ef144e 0x2e2a0dac74709de))) (q (q (w 0x197e2778d311782 0x197c1da89651185 0x1fa43f687eb0bee 0x6d42df87f30022) (w 0xf4c5f084908f1f 0x1d2c05784050b32 0x2c3c422839703ca 0x1fa427787eb1632)) (q (w 0xd4c38e44058022 0x14c42fb865f07a6 0x1fb427784050f1e 0x6d60da85bf0fe6) (w 0x1574035890f0e39 0x23dc25c890c80d7 0xbd41a9c4a10bba 0xe42fb806b080b)))) (q (q (q (w 0x104c3fa81b50cf6 0x2882035c4ef0f56 0x25b442283610a82 0x15bc2888a6d1736) (w 0x1f943f587f30916 0x2bdc3778d98836b 0x15b428b85310dae 0x2c5426787ef0ade)) (q (w 0x104e3f585850fca 0x1cac248c5fb123d 0x2a842ccc6d70dde 0x2e6c54b8b150826) (w 0x185459587ed0b0a 0x1d2c00687f5036a 0x1f943f7806b0396 0x1fa41f184cf0fd6))) (q (q (w 0x2a5c2cc406b8022 0x15bc550847b1736 0x1fd459587ed0b0a 0x1fac3f287ef001a) (w 0x104e30a83e3099e 0x1fa40e5874b036a 0x6d6035850f0022 0xf641e684ef114d)) (q (w 0x26438e447b80d6 0xaec46d8d23014a 0x34c423d87f51256 0xf64293852f079a) (w 0x1fcc0da806b09de 0x2a845d48ae08133 0x16143f287ef0ade 0x1fd2052c7eb0fda))))) (q (q (q (q (w 0x104c00680a51656 0x29630a83e30fde 0x1fa4035850f0132 0x19ec20240118022) (w 0x6a2035c7ab0072 0x9d4530816b0266 0x14340ce811d0c0e 0x149c2ae80070c02)) (q (w 0x343fa867b00d6 0x1db43f287ab0fde 0x95c47b406b8022 0x15642ab87f505ea) (w 0x14b43b786810aa6 0x106a035c06b0fd2 0x14944a18af10b7e 0x13ac03587ab0a56))) (q (q (w 0x156427581770ab2 0x26435384008133 0x2e3a04cc06b09d6 0xf3420b8af10b7e) (w 0x1234228856c82ef 0x5c411a804b0a22 0x47422f889717e6 0x1b7c1f187eb0fde)) (q (w 0x2643f480070fca 0x443b6806b0fe6 0x2663f786330023 0x15ec46d847309b1) (w 0x6a63598531096a 0x9842f7864b1989 0x199c332837b113a 0x1c1c1b788350886)))) (q (q (q (w 0x13ac29681a91646 0x443fa80990fd2 0x1fac3f7806b0fe6 0x353a008c1a30fca) (w 0xdec44e826105fa 0x1fbc1b788350886 0x1fac3f287071646 0x1ae00887e30346)) (q (w 0x117c0fa802d1a9d 0x2662c785950c86 0xe7c5b484fd00d5 0x6a63f287eb0022) (w 0x6d6510836d0371 0x6d4247862d0131 0x16a41da897a836b 0x1c2a04cc0990c4e))) (q (q (w 0x2642ea86170dae 0xd8c45785e70fda 0x1fbc0da864d01be 0x2663f587e5099e) (w 0x18940dac4851151 0x6e62eb82cb0b02 0x6e404c8aeb00d5 0x170c1cf81a30352)) (q (w 0x1fac00887e30c2a 0x1a035c7ef0fca 0x13c3658d4f006a 0xfcc1f6870717ce) (w 0x17bc23b8aeb01be 0x1f943f587e3073e 0x13f433040998fde 0xb0c510864b16d2))))))) (q (q (q (q (q (q (w 0x6a606f861f0c46 0x179c2f485a90fd9 0x1f941f683b50352 0xdbc48141a98fd6) (w 0x14c4591870711be 0x1fa43a5852d0e1a 0x11cc242847f0912 0xe7c3f780990352)) (q (w 0x443f186150b86 0x1ae035876d0fd6 0xe7c03585d702a5 0x232035c7eb0022) (w 0x1bec34c8aeb1772 0x26608880350d12 0x2620a9cb990cd1 0x17545558153023a))) (q (q (w 0x108c26b865a82a7 0x6a6296867d0426 0x12141f6804f02a5 0x6e609183a682a7) (w 0x6a43f48a8102a6 0x1eac3f785d3000e 0x443f187e5073e 0x7d603587f50fd6)) (q (w 0x145c1f6804f0131 0x2662428aab1502 0x2643f4855913d5 0x1eac3f7845f0eda) (w 0x1fb42c0806b0fea 0x353c016810707f2 0x7d42ca858f0c86 0x443f187e5073e)))) (q (q (q (w 0x1f7a035c0070fd6 0x1eac1a289131122 0x146a04cc06b0fe6 0x196c33b8a610bbe) (w 0x149c2ae850d033a 0xe404c88f705ea 0x26603587f30cf6 0xba20cec2830679)) (q (w 0x18f408941f59ab2 0x9862ca859315c6 0x190c0898ae30b1d 0x98417e84cb0c7e) (w 0x67400381f50a2e 0x11f408b419d9556 0xfe42c786ef0c7a 0x98628b8ae30dae))) (q (q (w 0xeec2ec80350e45 0x11d431e83ed0b1e 0x44e28b82610226 0x252409282c715c5) (w 0x2a2440781f10226 0x1fac55584cf0fde 0xe7c0ce80070fca 0x1f943f1806b0fd6)) (q (w 0x26600880990fea 0x734276862b0965 0x12ec57141138eda 0x2b8a0cec4cb024b) (w 0x49426386490a02 0x496140819d05f6 0x25ea0cec3cb12f5 0x44a130c3f3089e))))) (q (q (q (q (w 0x1c340852d0db2 0x1fcc3f5839f0fca 0x4404c87e900d6 0x4400587e68023) (w 0x2c3f240118fca 0x442f5878c80d7 0x1fd431584b68133 0x1ac3f384eb0132)) (q (w 0x44e14980068133 0x1fac1cf80110f1a 0x75a04cc0990fca 0x14643f587e3073e) (w 0x75e008878d0fca 0x146403580a50fcd 0x75c008878d0fca 0x1fa20ebc615014b))) (q (q (w 0x1a0430a8099014a 0x2640eb87e88133 0xed445689488133 0x16fc2048d69072e) (w 0x1fcc3f587e50fda 0x13bc057809908e6 0x114c264806b0fce 0x122c23c87e30e96)) (q (w 0x1f9428c856f090a 0x1ac3f380110f1a 0x1412052c0990fe6 0x265c56285e908ae) (w 0x1fbc2c2888d1b06 0x2643f9806b0fd6 0xd24161838c83af 0x131c5b48949113a)))) (q (q (q (w 0xe5c1b788351256 0x1fb44fa84010416 0x1e343f287eb03ae 0x13ac1f187f30022) (w 0x1ac3f380a50fd2 0x23443f6420b8132 0x2c6c0b581d70266 0x443f2820b0eda)) (q (w 0x2943f484eb07c6 0x5da105c06b0fce 0x26403587e708ca 0x10041cc857882ef) (w 0x84c33e86a702ee 0x1fcc10587f50ab2 0x1f9c05287e909d6 0x1a520bbc09900d6))) (q (q (w 0x13ac2ac867d0d4e 0x27d40eb87ec8417 0x82c3fa83e30802 0x2943f481770a1e) (w 0xa0603587e70132 0x1fd404c86a10fe5 0x1db458d816a8507 0x138c099828303a2)) (q (w 0x15ec0eb87ed07a2 0x82c3fa84eb07c6 0x5dc28780110fca 0x1f9c04c80a50fd2) (w 0x199a0ebc28100d6 0x1c1c1b784430d1a 0x1fd40eb85311646 0x143c28a851d0416)))))) (q (q (q (q (q (w 0x1e343f287ef02ee 0x1fcc03587e70022 0x1ae05287e90132 0x1e34035839f0225) (w 0x463f287eb0022 0x2f9a035c5230731 0x14a447a409995d6 0x2d14593829e814b)) (q (w 0xe7422f81f303ea 0x92c67587768227 0x52e0a5884282ef 0x1b3a0ebc39d0ef9) (w 0x8fc089424b8b82 0x1b741ce8d87131a 0x212a089c2eb0b0a 0x1b2a140c8610cd2))) (q (q (w 0xbf442580351592 0x2dac11f81f30502 0x2e8c36e8c2d1632 0x1c175826f0b0a) (w 0x25ea140c8610f62 0x1f52141c04d00b2 0x27541418cf306ca 0x33ca163c1b90222)) (q (w 0xb1c42542f58f12 0x2dbc12a42c78456 0x19f4575871310ca 0xc543d1851f0d02) (w 0x12ec2c785d30872 0x212c6a784cd0c86 0xb1c6148301068e 0xbac1378565185a)))) (q (q (q (w 0xa0443087b1000e 0xa0600382eb105a 0x2f3c27a891510b1 0x307c00842c78016) (w 0x14c464942fb8502 0x2ff43aa81d1180e 0xd9c16382fb03f2 0x443d88cc1032a)) (q (w 0x92a163c00b0502 0xdcc1a38b1d1436 0x6e43fc80370222 0x333c13789e903ea) (w 0x218400882eb1a02 0xb1c4258007073a 0x2cca01bc2810f62 0xdc00887790116))) (q (q (w 0x3bc2bb424b8502 0xa0400880370496 0x3be1a385ca806f 0x3582125c69311e1) (w 0x1a44178428188c6 0xaac18f42c79a1e 0xbee2f48b248557 0x340a19ec4eb0969)) (q (w 0x18721a4c5b5095e 0x961f983ed004a 0xdce09b81410d09 0x1d5a1c6c5531201) (w 0x2e021ccc7550016 0x2b42a3439f8912 0x18dc2f38662874f 0x1b846a7883a8777))))) (q (q (q (q (w 0x276418286471a02 0x212c090885d069e 0xf8415643cb8d02 0x235453c81a70b76) (w 0xd7443388150022 0x314441a889113ca 0x1e642558681069e 0x69e0e887570c9e)) (q (w 0xab60e685eb0f31 0xaac19180a70d49 0x7946808327042e 0xc5432d880f121a) (w 0xaae296885d0f82 0x65400881e50549 0x174c1fc87f90b2a 0x1c1e587990556))) (q (q (w 0x1a043e08867055a 0x212c1ce8037102a 0x2512152c85d1076 0xaac47b85df0182) (w 0x1f0414987991226 0xe7401b88150d02 0xa9441d885d1096 0x69c00342a5800e)) (q (w 0x283c152806719c6 0x19c41a886680cf 0x19c1a7800680cf 0x19e152864f0f32) (w 0x137a0d3c2530021 0xeb2129c5f90536 0x238c27342a5934a 0xeb629e884c855b)))) (q (q (q (w 0x4204dc09b0021 0x1d1c129424f849e 0x892129c4ef099e 0x89626f8393072a) (w 0xf2e33a8c7713ed 0x333c26181f51049 0x440faca65073a 0x4dc0a08d06879b)) (q (w 0x8f20a0c16b02e2 0x1b040f6894f042a 0xf8636585db042b 0x18c431d82d90561) (w 0x142c14c88268563 0x5ac1c8804b0716 0x101608a834f02e2 0x1b2a016c02d024d))) (q (q (w 0x1a04052412795a2 0x237c2f38ab6814b 0x15ac29885370cf2 0x104e2b784790902) (w 0x6bc46f8a91175d 0x1444003841b869a 0xdac1c284130a2e 0x205c410881d06c2)) (q (w 0xd9c1ae8cad0846 0x207406b444f94d6 0x1af460444519026 0x144428b8ad311be) (w 0x118e429800c88a7 0x89605984ef0449 0x3223dc5b51719 0xf34397447d8e2e)))))))) (q (q (q (q (q (w 0x1c840d8873b09de 0x81c53e89628917 0xf34473847b0d92 0x137c2458739060e) (w 0x107c1ca81b10e76 0x443908419084a 0x12bc67341b18e6a 0xedc1e4825e879b)) (q (w 0x2ab45b8830f1ab6 0x1cd46aa8d8d152a 0xf8c2678717140a 0xf343a48011040e) (w 0x1c842c2839309de 0xe54183847b0d92 0x1064212841f09be 0xe4e33f8c30861f))) (q (q (w 0x67a1e4cae5000d 0x67c4ed872f12f2 0x846238006879b 0x1c8434084eb065a) (w 0x67c65b8749095e 0x10d448c447b89be 0x8d451a87b51806 0x11ec3b980070792)) (q (w 0x1cec1e6829b0e7e 0x4439a800b13b6 0x1c8438b8a0509be 0x2a3439e43c9833e) (w 0xcc403e86cb064a 0xe3c3a4843106ba 0x93415d82e30722 0x5ac0b8813300e2)))) (q (q (q (w 0x1ef21e6c71709be 0x265c1e6443193b6 0x16ec39f84310b0a 0x78c0f084df0536) (w 0xeea0f0c4cf0e42 0x163c25882e30ba6 0x2a9c31f86430e92 0x1cd44ed839d1a9e)) (q (w 0x1cbc26f868106de 0x1c840f0826b0e6e 0x78c006877283c7 0x78413587370e2e) (w 0x786147819f0792 0x47439087170469 0x1ce20f1c7730e6a 0x18a42778225061e))) (q (q (w 0x78420f8419084a 0x8d62dd8010844b 0x1a04255816111b2 0x474390847d0ee6) (w 0x10820b0c7410e6a 0x582135c6f7193e 0x18a426f88e7044a 0x78420f8419084a)) (q (w 0x58460c873c82c3 0x109447382250e82 0x5860f0841f0832 0x16ec15884ab03c5) (w 0x165c12281ed0022 0x8943a087350e42 0x78420f84df0cba 0x91405f81e2848b))))) (q (q (q (q (w 0x58428786530cb2 0x18a447382250e82 0x78420f8419084a 0xe5469c81e2817f) (w 0x2fc39b82250e82 0x1064212862911ce 0x9aa0b0c1e1083e 0x145c2888b15132e)) (q (w 0x1cfc3b9858502c2 0x2fc39b8b2b1a72 0x1c841128741023a 0xe5438b84df11ce) (w 0x107c20c84250c52 0x139a05fc73503c2 0x1094314839512de 0x13e40f0841f0832))) (q (q (w 0x159405f83e302ce 0x19ec23e873682c3 0x58464684df0362 0x78420f8419084a) (w 0xe2c17e84ca8363 0x1c9c444859518fe 0x1a0c5cc86f715c6 0xbac137839d1556)) (q (w 0x72c1d3873d03c7 0x44401284870e92 0x1c9c63f84cb020e 0xecc34184150dee) (w 0x6c41498aab0042 0x1c5c5028721073a 0x323405f87350016 0x107c20c842502c2)))) (q (q (q (w 0x225c3a0416183c2 0x336c5de813309da 0x109431483950ab2 0x1cd40f0841f0832) (w 0x1b620d8c1610ee6 0x14b43908225873a 0x137c3408a150042 0x5843b981b10e6e)) (q (w 0x309a010c0bf0e6a 0x3234276873914fa 0x1dcc0d887370042 0x1094314839502c2) (w 0x860f0841f0832 0x214a031c0630569 0x12ac20040bf8016 0x7600e81e082c3))) (w 0x10a060c5590181 0x157c57840438396 0x7861ac8b508363 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1842018980395655174),(3,52),(4,8523538457),(5,712789),(6,8523694177),(8,1376296),(10,119860593524869),(11,10470203527),(13,119860593524871),(14,10939842692),(15,119860593524883),(16,80273342496821),(18,15089796980401340850194),(21,51132458672198),(22,25388807397082652425232390),(25,544758906216522944908151144581),(26,1787975784867209222),(27,123709420019767),(28,140203907539151),(30,9408924962762563305558),(32,9371648620262064889941),(33,7969700589106730508421),(34,9445881515601102069975),(46,999917878961578119),(47,495452590437032015),(48,126458937974886),(49,113262516691087),(50,13825794191),(51,1085491219616964694),(52,2028451431027771525467597734821894),(53,123709890871409),(54,8781695141207252517064),(68,40134926172177),(71,69823149563951),(73,72846082648514208632062006),(76,4685981947115153727556),(77,84121834545192),(82,132506252320956),(91,5435965562736259444524163438542852),(95,876631),(96,1148541615004549206),(97,17614360175956980570034520299795570692),(98,262468980880201815603684622340),(99,32040076413534073967386652),(100,1148550411634614487),(103,62871743399174749788635270),(104,68010194893611054184792209),(105,8523538454),(106,2150190464162686841557547500060676),(107,477434892520071193),(108,77077544396111991228653718),(109,15503392855),(110,6912786479),(111,8523726907),(112,64987179215147052760744084),(119,2150086463296555454085836904218628),(121,1085491220154351821),(122,37936372719621),(125,139653010940109),(126,77380661330763833635692744),(127,7969822190145161552008),(128,9408875425917187055816),(129,1148544913673740489),(132,65288709594692868797268113),(134,110621398517234025747955790),(135,88255274419400942389723140),(137,31133566480225694770438169),(139,98531217821736868141146180),(143,32039854985043497453994028),(146,2271899776159370178755522497781797),(147,32039670427514273861541913),(148,279256165937225769),(152,508962289807368260),(156,8523276335),(160,21762694075069163527864324),(161,1085495069048692902),(162,252558810625198520023753236484),(165,13422649429),(169,1260140484443277444373002236983227773513441284),(176,123709689569481),(178,72544072545535533589348484),(187,85772107948053),(202,15436791910),(205,986374640124461203),(206,6612318101087008943881802223779846),(207,1335320),(210,8892344074404938121361),(211,8560118009300698333224),(212,9408902450813418619037),(213,572019281996005446),(214,51131451678741),(215,1842030525804879918),(216,9408879927867479810249),(217,1153054009516597309),(218,34156065532741149415514140),(220,55531041890309),(221,3910948444303421128708),(222,18438074320190232779202568),(226,3911173667720197144601),(233,495452588758982663),(235,684593877504008216),(236,1153054010523484333),(237,5192928280498714375092290679185553),(238,38387305946409104467894297),(239,32039965719555534494482460),(240,8892123372181184028817),(241,277330609060824168037861482549),(244,572013781216280623),(247,1787959292192825367),(250,9445187876035798409257),(251,10773348923201055662084),(252,16107044951),(254,97926681115942210632744964),(260,463926292795170823),(261,9408920465212264079561),(262,1013431976378949785),(264,10846928735012546469894),(265,140203706294487),(266,982955222527477637723346812969),(272,1085495069048758447),(274,77379369477638995891888153),(275,1035923583082487942),(276,7181353014),(278,8523409190181364228249),(279,455610297135183834198324092996),(280,1148538315999994006),(281,382836208453361669),(282,132506789158952),(283,1080982120351064196),(287,463924642991120452),(288,77380661308241984993198242),(289,968375087236694163),(291,51682885550105),(293,25390246441303524050518020),(295,8560118003803140194344),(297,69823399088004176815374468),(298,17047404670),(299,1548415),(300,22542538678277),(301,414377898989232148),(302,9408920467961378693326),(303,6328005190341826777913994694036177930126347031006283447975940),(304,3726625152293264719880),(306,2150190454491095826206977335549973),(308,62128782958640),(310,12685009052),(311,55528894382125),(312,140202833797183),(313,3911092584232320835609),(314,102266259734690),(318,892973),(320,140754602827983),(321,454910296507867143),(322,56631627317295),(324,105016045478050),(325,69827176570927),(328,7583752239),(329,46733808017437),(330,14362574876),(335,17614319677993487670919285338238140420),(336,62129655382061),(338,1080973871396167761),(339,61026586763311),(340,15034138720),(341,42540083070921471689127864083331711029),(342,65289927264454266152173700),(347,963823652813062173),(348,72239811696543703319511174),(351,217710416355372),(352,972895730300821639),(355,38387305721221424638738438),(356,4161118225),(360,9372026932528314458153),(363,97926791872973894003752969),(365,1085469776657268881),(368,46733204037657),(370,279807093676073700546348187692),(372,454914145604149284),(376,1819524075560017961),(377,38387564214360027846770741),(378,2068959300762027352157247196250116),(381,572019281995743270),(388,9445746394416463192209),(389,16107003945),(390,4685936918815998287927),(393,30239925542919),(394,77379960331966627763953717),(395,67627347927078),(396,16949137695868661122944788887098163204),(397,8892375605649576943782),(406,9445746394416664518801),(407,140202833797168),(409,53332421566486),(410,314468809648900597147781857298),(411,972895727079465095),(412,4058770141607484596265),(413,1819524075560075308),(414,68010268698601747129802897),(415,30240126738437),(416,963856092365488181),(420,72846562322402519974977681),(421,981897982155915292),(424,8191322751507100000309),(425,77380661380294082680864925),(427,77380661380294081472905373),(429,1013431426018943123),(440,8855437073259546484868),(441,1751930493294796804),(442,85768618287154),(445,4685981957011764920356),(448,50583239294995),(454,8302025745498272915613),(457,77077913344507014826090704),(460,14362476560),(461,454917444944371785),(463,62129655324689),(464,131956026753228),(466,72237487136544197677006924),(468,1153061707843297487),(470,123151678365780),(471,477415649052925974),(472,13691846853),(473,6510207049),(475,463926292661289037),(479,8264848494286016135264),(481,508963389251969103),(485,9445881516151394861261),(487,1040445326731427912),(492,131956228079773),(494,2150187976193165593699170983927814),(495,65289410570969868984828037),(496,148380726317467284195205936817459234701353),(499,1148541614467506329),(500,69823015288879),(506,382846104057880593),(507,18610672678221916912980718385530798089),(508,486445391383535689),(509,1013422626637553797),(510,262474118076930293647676858374),(511,2150187976495397048602828277604358),(513,56630687965263),(514,477410699505770500),(517,1567305453124837404),(518,7181492262),(519,131399223418897),(521,42372996303275376257987844828880568366),(522,1837526928123871308),(525,2292174757820739140419453893124142),(526,572017632728301606),(528,32039854985043497252724756),(529,140202833797310),(531,123616465476733266517180420),(532,29139474259987),(539,3020234781),(541,9408920467961378693321),(542,8560262140434176327816),(545,507949),(546,824242854582845524),(548,72544293924463971663061140),(549,8707854109071897624645),(551,1080963971831816253),(552,819708463394766873),(553,17614299425298978765985454174289362984),(554,53332622827535),(556,4381532849361518494536726897410193),(557,62129655373872),(559,454917993894682649),(560,8523395679382079217814),(561,8523620436),(563,7637744768020833730696),(566,2555860939762476901350322098241609),(567,1787969185918369801),(568,3910993494593883004932),(577,3911038539387323490308),(584,60818793184685435253243097935101100078),(586,218254736023556),(588,982956431121395484359771201542),(591,9408924972110761762992),(598,7933005276386017091719),(604,9445881516151260446895),(608,572019281995890735),(618,1787980734951661572),(621,213862125658156),(622,17046683735),(634,140203236532431),(643,4685981958108189401125),(644,1153061708514517087),(653,140200551833772),(666,3136185197056112009221),(668,279806488991807450353882202141),(674,572013783632502857),(677,1463717709329129476),(682,77077507516136843392909465),(688,56631359070287),(689,1966243),(692,68009641311112967805321352),(696,1013398437112283152),(697,999917328266616985),(698,1040432681274515591),(699,14362542104),(702,21103786607844569294944987343885910069),(704,486444291267928137),(707,32038858757263130502414340),(709,46733271146501),(721,238718270792998917),(722,32946032764346566479036457),(723,70126220946838673564442760),(728,1044962120431878255),(738,53332018634781),(743,6510272567),(744,3800470672084522532871),(748,1639371844329504812),(749,4021840609816753848364),(754,596755109204233879850334093384),(760,65289927016740892275294232),(766,56630486532132),(768,1153061708313092311),(770,743149470430699593),(772,633902378027517763355500060834),(774,38387490413872933589631015),(775,1842020079907446809),(776,1144046262788145295),(777,1013428127551529110),(780,110621361578704934185582662),(788,119861130412236),(789,1153045214363582679),(791,572019281593294921),(794,3911092575985983627289),(807,1085491218744582297),(808,1085495068646285488),(820,2211045120614873819911350741155844),(833,53332018831433),(834,213856219611140),(835,46732801155080),(837,218254266122244),(839,1751958533056086060),(840,222652312633348),(841,224851335888900),(845,3252489),(846,3691421725),(847,3318029),(849,2150190464163683096357859592552452),(850,824242854582845526),(851,140202833830104),(852,56631425687559),(853,3252503),(854,571987392802971689),(855,8117414155484079988869),(856,3318043),(859,9445656305929161031837),(860,3252517),(864,3252519),(865,8523259949),(866,968378385771577497),(867,1769972931565568044),(869,1783483730447679532),(870,569517707998534876020811677844),(871,1819512527466643500),(872,1842030525603495980),(873,277330607474187983474303238160),(875,1769972933713313868),(876,77379369477638995556343833),(878,463924641380319239),(879,62128917225549),(881,508967234589573165),(883,262464748901864310168371920935),(884,3252549),(885,3318085),(888,3252551),(889,3318087),(891,1824016129241759820),(892,224307217989731),(893,1783483732595425356),(894,3959857172),(895,1148550411634614491),(896,32038674249289997230465028),(897,4169396558455630069788),(898,171520924371703910905134335326792523653138),(899,69826572435503),(900,270246217769164845),(904,1837538474069844044),(908,1157525167309324342),(909,62128917241873),(914,2990429),(918,21103725760616362507641567295012454444),(923,1143994578694602878),(924,534855082711522775972787028022),(925,963850593599782998),(931,1040449724912705683),(934,572017632728195119),(936,54429382639636),(944,441403896880578610),(948,8486511133004046704681),(949,3726625148993387438105),(953,1008886589873487968),(961,131402847543397),(964,34088551882759),(965,819287),(977,32040076413534073967443996),(980,9445746394416463446176),(982,9408924968811555397777),(984,1753188),(985,123314603042283878139674697),(986,486444288650321940),(989,53332153065545),(993,77682892722613245707739289),(995,140203907670206),(996,53332421566534),(999,1837528577726980174),(1001,162179173105668),(1003,314470019349641102605624393772),(1008,5838921781),(1016,262473513724754995070386872324),(1028,1148544913673797807),(1042,454900949786730537),(1043,262461424171356899302904479748),(1044,262461424171356899304313880582),(1045,3557163037),(1046,5838921778),(1047,262472305868968153700064526356),(1048,69824827285557),(1049,32989040254996),(1050,1040444),(1051,4161134609),(1058,62129655521297),(1073,1677901829),(1079,1819512527466627089),(1084,262472608100405039658971791377),(1092,1819512527802261548),(1094,69826572509278),(1096,491575),(1097,463922444504809545),(1098,270245116378251269),(1099,46732801155094),(1100,46732935602205),(1102,69825297276990),(1104,463924093772177430),(1106,382838957366747161),(1111,572024230469492798),(1114,51682885394454),(1115,34088551882774),(1116,9371648620261259255829),(1117,572013781216305193),(1118,7181082665),(1121,60480052568134),(1122,977365238222061640),(1123,977365238222078024),(1128,1040450275608436886),(1129,8523143429417253658646),(1130,140754602811582),(1132,9445723813186206244884),(1134,30240126828564),(1135,32039854985043497118449708),(1136,9408924975409699152034),(1137,7933005284632488460420),(1138,123314344765352696628232269),(1140,454903698095767557),(1143,9445818460806594502832),(1147,1153054009516851357),(1149,1148522920622260386),(1151,140752253845613),(1152,999920078253678749),(1156,46733808001044),(1158,103915527094429),(1159,999920078253432979),(1160,67623522172948),(1161,9408924949018198687901),(1165,486444288650149893),(1166,77380661335249289106178205),(1167,98531513046213137300832328),(1168,69822679760934),(1169,454896551270432809),(1170,7583793169),(1171,65288783381671362859958405),(1172,16107003952),(1173,1040432),(1176,463926290647785513),(1177,32038784961280735921094660),(1179,9408668240540165488790),(1182,62129655382057),(1184,34088551882790),(1185,8043748802220925706402),(1186,9445881505702342918306),(1189,454910296977907782),(1193,69822679785510),(1194,436895898602479645),(1195,90713266470932),(1196,62128917299273),(1197,9445881514498435940514),(1198,7379517335199241650196),(1199,62128917282889),(1203,5838675976),(1204,1450044),(1205,360328107062009881),(1206,62128917299217),(1212,40134926082068),(1213,454910296508121096),(1214,118761685434463),(1218,10133643284),(1219,900819986737045558),(1222,382836208453320729),(1223,140203706269759),(1225,140203706007647),(1227,6913040431),(1228,122060287959063),(1229,9194119188),(1230,508962286787174438),(1231,382843355278901268),(1233,46732935602201),(1237,69825297104947),(1238,572008833883758630),(1240,5838675988),(1241,53332622876701),(1242,1819524075560099884),(1243,110016271317446433922424869),(1244,8523751465),(1245,9445881515601101832366),(1248,62126568210477),(1249,450608),(1250,7583793193),(1254,29138736037907),(1255,3726571094801937383449),(1257,8523161617),(1258,3691421734),(1260,46732801359901),(1262,69825901289545),(1263,1819516378978697269),(1264,14905446626656480796713),(1266,4026867729),(1268,454896551404675113),(1273,2292174754193703449684779915591684),(1274,1040455223679312073),(1277,572013783363952665),(1279,495452589698629654),(1285,972895730301067411),(1287,140203907621071),(1288,60480052568102),(1290,8523259933),(1291,4161134633),(1292,65289927187904618030112904),(1293,4132561606655657517102),(1294,6107619353),(1295,3394583760616297144391),(1296,34156176249234388490338350),(1297,68010268680581851062206621),(1298,77380144799408473029337248),(1299,65289410679057909577621637),(1301,127004733988935),(1303,101167352037399),(1304,508946894630821896),(1306,56631627620431),(1307,463918595878494230),(1308,262474118076966323544475885574),(1309,72846340934459736156848304),(1310,572010484828921881),(1312,1153061704688918703),(1315,8523317296),(1316,16107003984),(1317,250093509938992619872183500836),(1320,131951059410985),(1321,572019281995808830),(1323,56631627399206),(1324,463926292795432998),(1328,1153061707239080118),(1329,32039965719555534293139484),(1333,17047142463),(1334,7583809553),(1335,77380144799411771899838671),(1336,109963377180735),(1341,8523726945),(1344,508960089106317320),(1347,118210788769887),(1348,382843355748802580),(1349,262474420308376188456381071364),(1350,1787959290313760772),(1353,508967237811183693),(1354,495452590638030889),(1355,6510305365),(1356,495452590168531017),(1357,9445881440274957778966),(1359,463926293533237255),(1360,55531042119757),(1361,4026900521),(1362,8560262138234951344264),(1363,40133852299281),(1364,34088551653395),(1365,53332421550148),(1367,69825498669141),(1368,454893802491289620),(1369,5704458259),(1370,3691192340),(1371,508967235126427693),(1373,83017289097269),(1374,69826371133495),(1381,1076416942568824873),(1382,9371959419221404950654),(1383,62871559003799854209179781),(1384,218258762702873),(1385,15053020599040051159118),(1387,34088551882777),(1388,8855473044871222468647),(1389,69827176046639),(1390,69825296998447),(1393,4132561614353581309996),(1394,463926291520200745),(1395,572019281995890729),(1397,52232104517700),(1401,29140078370836),(1402,250089278182088114108220383238),(1403,140203907727582),(1404,1153061708514517214),(1405,6375833623),(1407,140203907596478),(1408,56629546868774),(1411,454892702778163205),(1412,122407871671488170749919248),(1413,56631627227183),(1415,59380540940324),(1416,262473817100029646078455365636),(1417,463924644064911433),(1418,56631426293839),(1420,59380540940356),(1422,55531578957860),(1423,900805693085909013),(1424,17046528094),(1425,8523595835),(1430,56631627014151),(1432,5152264412786800244220819554238480),(1434,8523317307),(1435,1842034377115516977),(1437,454889953395154949),(1438,393263),(1440,972895727079120967),(1441,463893304023654407),(1444,30239925518361),(1446,83021651173429),(1447,824249994830913561),(1449,175654130839355399),(1450,328789163828871193),(1451,32040260732335680246677510),(1452,1148550411634417830),(1453,1819512527466668073),(1454,8523218991),(1457,972895730502393991),(1458,10201260056),(1459,314468809981099630207420448812),(1461,56631627382820),(1464,463926292258414633),(1465,77380661380308376600780976),(1470,72846340961476933524832328),(1471,906210194089666827543604756526),(1482,141303418437728),(1483,66498484090639526938181777),(1484,53331616145476),(1485,385041),(1487,3691421721),(1489,56628540227631),(1491,17614360175956980570034520299795529732),(1495,6510215247),(1496,1148538315999994054),(1500,53332622778385),(1501,8523317303),(1503,1819524076030214197),(1507,1040449724912951449),(1508,130299040931908),(1509,65288783381671362860032133),(1510,972895730301067417),(1511,123709890871380),(1512,6510313559),(1513,508963389319012425),(1514,572019281996005438),(1516,277329097792774594871943348260),(1517,7969822190145161560199),(1518,123709889871900),(1519,62870636653085369849487496),(1521,6510272592),(1522,9445818464107209556049),(1524,4132561614353581309989),(1525,122105418945713875579994118),(1526,454917444139032612),(1527,463926292661215268),(1530,88859848212345678522023959),(1531,140203706294494),(1532,3691421718),(1533,10133889077),(1534,4161085457),(1537,3557138452),(1538,77380144799411771899830473),(1541,29139474292756),(1542,463918595274121235),(1543,118761685901462),(1544,56628540252201),(1547,69827176546359),(1548,69822679785497),(1549,1639370194458222636),(1550,8302007728900203028615),(1551,7583752233),(1552,30240126902292),(1553,70126220825214540153864254),(1554,69822679760918),(1555,69822679785494),(1556,29140413816852),(1559,3691323409),(1562,123709756727450),(1563,7583752209),(1564,69823015346224),(1567,62129789599785),(1568,72845344589573134576918664),(1571,454892702174257172),(1572,1564732),(1574,100616455241791),(1575,59243416400319521383055493),(1576,4161183773),(1579,62126568210473),(1580,29140346839060),(1582,238717171281338376),(1587,8523210793),(1588,1153051261744439483),(1589,7969961814377993674887),(1592,101167351906367),(1594,1819512527131115566),(1598,69822679785501),(1601,1013430327178879126),(1602,707149264137011284),(1603,495452590638293065),(1604,88859848212345678522023942),(1605,139653479661655),(1607,10846928735012546469897),(1608,32038858784289676068962308),(1611,633893310235221305262873223221),(1614,131957436235919),(1615,1819512527668027438),(1616,1008889885857849365),(1617,851235858467405865),(1618,463901001746030614),(1620,47833655091225),(1622,14362787894),(1626,9371914347487110922366),(1627,22541666254865),(1628,53332488560657),(1629,77380144857966260683284574),(1630,1080947480969519125),(1631,508962288800735305),(1633,55528894341140),(1635,689132665597231132),(1636,140752253198397),(1637,3006759),(1639,3726625148993387438100),(1640,77380107883386930619195540),(1641,62128917241929),(1642,97315302375479),(1645,1148541614467629206),(1646,62127776063527),(1647,56630687899703),(1648,34156213138218936416452684),(1650,11953981098307493601284),(1653,85772108210197),(1655,6510329933),(1657,30829305680793252013326340),(1663,51682885648391),(1666,21761550277852453192908804),(1667,21762140573662811898560516),(1668,4685981958111276752969),(1670,262460819745340580137078677510),(1671,29139809804293),(1673,1008926177124515936),(1674,9445818464106941358281),(1676,995408777883877400),(1677,999917878961954963),(1678,454892702778335252),(1680,247606143699950350403966746630),(1682,684602124646391829),(1683,33551491843369857588731909),(1684,64987179116064012466552977),(1686,32947139713126520442175516),(1689,83569729527832),(1691,3800421132488487018521),(1693,81917307691044),(1694,454892702644117512),(1697,968375087236694169),(1699,463904850171043881),(1701,382835107062530056),(1702,463901001410486280),(1703,454910297112125460),(1704,131948576776265),(1705,7181492294),(1706,463926289976598566),(1710,631421661618267547455279857692),(1711,1450111),(1713,1450039),(1714,140754603065521),(1716,70125630574459423940616337),(1717,262474420123940274566078980100),(1723,3800484189480675614761),(1725,144296838561439585736564737977131622113284),(1727,1035941177416278183),(1729,572019281996062765),(1731,3726625148993857298457),(1734,454917444138770437),(1742,109408789782626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2510315 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1162120c67f0481 0x73c0ed424589de 0x9ae0918b0683b7 0x1822147c29d0e99) (w 0x171c334429b8cf6 0x46e08d85348563 0x4215ac585153d 0xb7c00842dd85ba)) (q (w 0x7ee0fd801085bf 0x42187c5b70021 0xb8c00843598b72 0xb6616c801085c7) (w 0x42056c0ad0021 0x2cc00840b18162 0x29e05380108167 0x42051c0a30021))) (q (q (w 0x27c0084097812e 0xc9e1938010813f 0x4210bc2170021 0x87c00842198432) (w 0x87610e8010843f 0x42055c0ab0021 0x924008421b8436 0x94612880108493)) (q (w 0x89a008c24d0021 0x8ac17342278456 0xb9e11585be849b 0xca205ac22b0169) (w 0x4dc4e6422b8456 0xe562e487048653 0x16ba010c021000d 0x86c66343a7843a)))) (q (q (q (w 0x23741828813069e 0x86c19143bb820e 0xd3c3cb8c850793 0xf3608381e5060a) (w 0x5f60be817f034d 0x1b4a0bfc167033d 0x109c399419f95b6 0xef42368619097e)) (q (w 0xdc1544401981a 0xc3c0084419899e 0x90c010441f843a 0x93a212c327014e) (w 0x169a213c3270166 0x1346a544318956 0xc9c6a14459965a 0xee61dc86a288f7))) (q (q (w 0x101223ec551105d 0x45608a834f112a 0x2ca202c21b0041 0x122e0c6818b0456) (w 0x3a21abc67b06ad 0x8202dc0ed00b6 0x3a607f819102b6 0x123626780db0329)) (q (w 0x123e00580090eed 0x153c10e8a2f11a5 0x20c11d44af864e 0x327c1a68a390d22) (w 0xb3c62b8149029e 0x153c1b780d30e0e 0x19742a78b231642 0x32b2041c307095e))))) (q (q (q (q (w 0x123c26780831062 0x34e00588388107 0x20e26781950106 0x153c0058d091071) (w 0x4ac01040838106 0x18f46ce84e2891f 0x2f5433181330a62 0x12be2f48379116e)) (q (w 0x58e10d81630639 0x642259c34d1381 0x31ac24744b5815a 0x123e0af8191031a) (w 0x92a25bca150f35 0x5b2125cb551676 0x89a02bc04f00ae 0x1d1c121832106fe))) (q (q (w 0x2a4059809d0042 0x21a21bfc15f031e 0xdfc19381ff133a 0xd7436244c390e2) (w 0xdfc19382cf071e 0x1d62261c4c310e2 0x122a263c1cb186e 0xb02264c81717f6)) (q (w 0x66408242c187a6 0x66610e847a820b 0x250c689855f09c5 0x196a1e9c2310f8a) (w 0x31443cd443f887e 0x12e411386c489af 0xf4c33d84a10bba 0x2714438422782be)))) (q (q (q (w 0xd745b1822687a7 0x1e6c1a783d309ae 0x16b2113c817000e 0xc7a10fc3d5043e) (w 0x109c12882870a36 0x111c0734287864e 0xb8c128840900ca 0x39e2518417046a)) (q (w 0x752204c23511dd 0x2b2c11a40e781ce 0x2f3220bc63b0c6e 0x30a43cd442791c6) (w 0x2f545a08a52888f 0x41c1df84468947 0x135e0a38932888f 0x35fa26cc47f0bb5))) (q (q (w 0x1614302446988d2 0x874187825089bf 0xc401788dc8a03 0xc658082fe805f) (w 0x141651b8afb1125 0x1774318829b087d 0x2be42ff855d1a26 0x311a14dc3a90f8a)) (q (w 0x1da44918a1104ca 0xd3c435886d10d2 0x205c4a28d5d04ee 0x179c1ae886b1a8e) (w 0x1574300867715f2 0x99615486150f8a 0x48460581ed10d1 0x27a4434443f909a)))))) (q (q (q (q (q (w 0x23dc1ab8345102e 0x994689843f0f36 0xaa401c87c5000e 0xa6e187829a84cb) (w 0x15743008d5d0ced 0x18543e283571a26 0x298221fc79b0072 0x142e2ae85271202)) (q (w 0x12842ec83f91079 0x20cc25c80350e46 0x23dc4268345121a 0x142c689842b0bba) (w 0x205c17586dd04de 0x18543e2879b087e 0xa6c43585850072 0x213221fc2a904ca))) (q (q (w 0xa1437344a19132 0x34542f38a111186 0x3541c34285846a 0x19dc2b9835d0ef6) (w 0x20f41428d130aba 0xe7417782ed1986 0x6e414989d90242 0x10fc1a784a1102e)) (q (w 0x213401c886d10d2 0xaa4132829b10d6 0x4c00c801c850b 0x2dac11f8be88027) (w 0x346a00cc58507f2 0x10940108a0b08d2 0x7604d80a7030e 0x50e18782190285)))) (q (q (q (w 0x5400d801f0041 0x61e2948523003f 0x20643b889870db1 0x132c55480688433) (w 0x230c3218d250efa 0x4cc27483b50b3a 0x86417588b70f12 0xed44c28cda80d3)) (q (w 0x1dd408e829b9186 0x84c2f3883f1082 0x10961668d4c870f 0x138221fc55714dd) (w 0x11a62ab83d709da 0x54530844118d1 0xdc4106862b0af2 0xea40c3842309da))) (q (q (w 0x28c15c40158ab2 0x4bc668400f801e 0x7644a240a3921e 0x7663b5887a825f) (w 0xae625285e10c6d 0x256437b81bf13bd 0xea61d98683152e 0x1bdc298898f13bd)) (q (w 0x1a0c54b83b312b2 0x58c1df879a8883 0x29b4169835d1056 0xfca0b1c3270eb2) (w 0x206458c81b902a6 0x204c4108987090a 0x133c11488171022 0x26c05380208943))))) (q (q (q (q (w 0x1134229884e8137 0x35fc0ff8a5701ba 0x14c4274847b076a 0x24dc13b856f0ada) (w 0xa942b1832702be 0x119c03280e2889b 0xb740d38251051a 0x12241174065815a)) (q (w 0x21a43ac8163073a 0x1134426883d10e2 0x158c0af893700ca 0x103c220422f864e) (w 0x103e250881a851b 0x133c11485bd045d 0x1634525422f881e 0xdac1b081170b12))) (q (q (w 0x1bbc30f862319c2 0x1bdc36b85e713be 0x13f428b85410882 0x2144242856f12b2) (w 0x8bc43588831082 0x1012117c4cf0452 0x213a0fdc32303f6 0x295c43d883f0882)) (q (w 0x19bc33684e9076a 0x57c23d832103fe 0xbf41584405864e 0xaec518839100ea) (w 0x7940e581a70eb2 0xa4c5b58bd30f36 0xe742c283f90372 0x213441e887110d2)))) (q (q (q (w 0x7419385bd080a 0x72c146875c80eb 0x12142b785190f3e 0x21ac441884110a2) (w 0x8a4207822f00ea 0xadc14a4075899e 0xa94095856f17c6 0x6440c680650136)) (q (w 0x1961938563126e 0x69c14a82bb1055 0x840c9803f025a 0x1940ad81570136) (w 0x314201fc5bd064e 0x2284425406598e2 0x72c14a85c51072 0x23a402386a282af))) (q (q (w 0x4ac41d884b0e76 0x7545248be3025a 0xf320adc107054a 0x72c0d382950b8a) (w 0x13cc0c7815b05ba 0x29b20adc2a9064e 0x2f8c190886506ba 0x56c0568399054a)) (q (w 0x24dc3d88585162a 0x56e15483270ac6 0x219441d828d1095 0xe641528a4917c6) (w 0xaa40ad813302ae 0x13cc656803f0b7a 0x1d401fc2a9032a 0x11443b84075800e))))))) (q (q (q (q (q (q (w 0x9220abc8171022 0x277a04bc21b012e 0x64e238815b8d22 0x11041d98a970749) (w 0x1dd43c284850d06 0x54c54041d5912e 0x1e143bf839d07f2 0x5aa0a9c8970eea)) (q (w 0x86e426877b1942 0x8be3ba83a90f09 0x138c53183b50055 0x257c1d985310a6e) (w 0x1ddc42b811512b2 0x6e40a9428d9072 0x1c02117c77d045e 0x210441f811b132e))) (q (q (w 0xb8406b81711806 0xa34117811d112e 0x4ec08d8192845f 0x2acc0b581711806) (w 0x2134438877b1942 0x752117c4f9045e 0xa8415f415382a6 0x1a4434989df0f9e)) (q (w 0xecc03c810b08de 0x5ac4ac895f090a 0x20e43bb885702de 0x8dc011821b02a6) (w 0x133c114822f0266 0x75603a815382ae 0x86e41d80d71095 0xef4299802b14c5)))) (q (q (q (w 0x20e44ac895f022a 0x86c00581f90786 0x8de6a88842845f 0xaa42bb8195045e) (w 0x1c03a81d5045f 0x19dc1ae89de80eb 0x1a0c54b85310dee 0x20840eac3b312b2)) (q (w 0x8a403a88111026 0x2b45ef428d899e 0x2e6c1d087630502 0xecc3d288df0d6e) (w 0x98c2b181d5152e 0xa06341827704ce 0x72c1fc8b9b0eb5 0x1e944418ae311be))) (q (q (w 0x75454b83b30502 0x171413b80450d06 0xe3c15d838b068e 0x75613189bb06ba) (w 0x1b7c1618a970835 0xe3c0ea8347108e 0x98c4dd835d0716 0x72c05d846683ab)) (q (w 0x1adc3aa83a1015a 0xaec42b879714da 0xe2c1c781d5069e 0x98c13389bb06ba) (w 0xa34193815f126e 0x8a403a80450ac6 0x11ac27441d5899e 0x1adc689855f0ce6))))) (q (q (q (q (w 0x26ec1ae8c510f36 0x57c49b826304ce 0x1140ea8817064e 0xfe01f80750ac6) (w 0x1a022c645021d 0x8bc0a9803f807e 0x2cdc20a403f807e 0xfe01f800680eb)) (q (w 0x2a5c1d981af0829 0x1a0c1758ba31122 0x220c1d48bf882a7 0xd1c20d415382a6) (w 0x2e8c36f8a9703ab 0x29c442088470716 0x8dc175830702a6 0x298c2cd802a82a7))) (q (q (w 0x6bc3e785370c3e 0xecc4ac856f069e 0xbac5d189d51122 0x20e44288857090a) (w 0x920a9c23702a6 0xfa117c111098a 0x6d41f9415382a6 0x133426580270976)) (q (w 0xa06091802f11ba 0x83c45b814702b5 0x276414089d506ce 0x20f4438815b85d6) (w 0x54c436884d10d6 0x30a01fc007007e 0xb8419f8897069a 0x21043ba8ba3114a)))) (q (q (q (w 0x2e7c3bb415385d6 0xd9c09e83ae841f 0xa863bd886d051b 0x20644c38aab0031) (w 0x2a1a00cc6151036 0x143c23d856b1afe 0xd741c583450cb6 0x57c49b85df0642)) (q (w 0xe433d817f064e 0x2044341801882ff 0x2c5409242a582fe 0x16141fc839d17da) (w 0x217c41d868310ba 0x1c0058615054a 0xecc46f42a5807e 0x110c1c78297068e))) (q (q (w 0xd740a589410716 0x32e429884fd0cee 0xac6341867b1772 0x2b40e58c41003d) (w 0x1e743ad850b05c6 0xc1c30a814b03c6 0x226415880390cf6 0xd14538838a8563)) (q (w 0x1e54285801f11ee 0x19ec18380390562 0x78c42e42b19132 0x2c30a82b11076) (w 0xa9401f80070296 0xd5c06b8766854b 0x6621580130032 0x4c40883570f29)))))) (q (q (q (q (q (w 0x40400f80190563 0x6600582290072 0x8a400c821b0ef1 0x6cc45240198016) (w 0x52c0f1877d0f3a 0x6ce2e2867b0c2a 0x7a0a9c84302a5 0x54c01c81010366)) (q (w 0x217c089885c8367 0x640a981b30ef2 0x2c27c803f0b8a 0x30a00cc007054a) (w 0x5fc40941539806 0x6ce27f876082ff 0x298c1af81ad17d5 0x9bc0d988df0dee))) (q (q (w 0x286c58c41ad85d6 0xe2c1c783e5068e 0x19dc2f3835d1186 0x15bc2b5853115ee) (w 0x2c541cd86dd035a 0x214c30a884f0b0a 0x6b61758ba30cf6 0x20e401f800702fe)) (q (w 0x204a0bfc01910a2 0x332c10841e39122 0x1e2c52c8619165a 0x185432e87bb01ba) (w 0x212c1de8a9b077a 0x84642585cf0cf6 0x16141cd87c908d9 0x185432e87bb0f16)))) (q (q (q (w 0x173c409421b877a 0xfc0bf8210854b 0x5fe00c883910a2 0x6b43cb83571025) (w 0xe4003801f022a 0x214442987bd1072 0xa3440941018202 0x13e4080803e835b)) (q (w 0x40600c817f0eee 0x2144080821b1095 0x6601f80191072 0x1c080c67b0509) (w 0x3f200cc03f0032 0xfe2ac84ed0cfa 0x2f4c03ac0750721 0x191417684330a2a))) (q (q (w 0x4844ec829304b6 0x174c15540fd869e 0xa543d8839d07f2 0x32b4432867d01fa) (w 0x640058229007e 0x2194430815a81fb 0x6400580fd007e 0x3f401f819481fb)) (q (w 0xc9c50c403f8032 0x1e44296821881fb 0x19f4211835d18a2 0x14b4232857e82b7) (w 0x156433e825d0426 0x1d6c536887a82ff 0xd742e981cf07f2 0x158c21181a902fe))))) (q (q (q (q (w 0xa6c3ce42118032 0x179c1c5834f0ece 0x33ac211821306ba 0x84600c803f0422) (w 0x1843bf81150f3d 0x6400582290422 0x179c0344211807e 0x108c109852d06ba)) (q (w 0x1a618385590cfa 0xb8408982810fe1 0x1d9c3d288dd1066 0x2e8c0348ceb0f42) (w 0x1e7a034c89905d6 0x2264034811380c2 0x1a601f80190422 0x76e33e852d03b5))) (q (q (w 0xe640ed81150529 0x13dc3bc886107ea 0xfc00c800b00d2 0x1d4c0e7817e807f) (w 0x211c6288a6d0f2a 0x2c41d842306ba 0x108a01fc019007e 0xfc00340699892)) (q (w 0x2f406683a0807f 0x1d52066c05b01d6 0x5fc1ae81cf14da 0x1a41a787970846) (w 0xfc00c800710ae 0x2fd40f987d282ff 0x190c13b82ff1a42 0x53c28289370c8e)))) (q (q (q (w 0xc9c54d81330292 0xef433e80371026 0x158c3bb81f39096 0x76c1a0421190a2) (w 0x59c492875509ee 0x84641c88570422 0x321c52c85ed1a19 0xdc54d878b029e)) (q (w 0x8441a683470cfa 0x212c1de885710a6 0x5fc00388511072 0x7a01fc019007e) (w 0x283c276855501e6 0x5fe2ac815b01e7 0xd740d48c510ecd 0x4c12084230bbe))) (q (q (w 0x1e43548d4a8423 0xbbc0fb86b50d0a 0x361c18083050c8a 0x162c1f38211023a) (w 0x846009824104ee 0x1e7c10dc35d18a1 0x84610880610846 0x7a079c55901e5)) (q (w 0x283c0d4850b0bba 0x226445280f30ece 0xfc33f821102fe 0xe1a0bfc0130032) (w 0x5fc50785e509da 0x5fe00c803f0ab2 0x19c2bb8d870f61 0x2c01f817f1076)))))))) (q (q (q (q (q (q (q (w 0x61c32d417f8032 0x84633f80390bbe 0x7c13a83431869 0xe405282110c0e) (w 0x6412ec4230426 0x5fc1a28013007e 0x3044a28cac850b 0xc5405285df006e)) (q (w 0x5fc1a282851076 0x64005803f0cfe 0x19fc33b417f8026 0x5fe0bf8006850b) (w 0x19a142c5590509 0xd14108429b8016 0x204c3de824100d2 0x84600c817f007e))) (q (q (w 0x844079828d0eed 0x5fc4298019007e 0xd1c1518d0c81e7 0x53c6438a59069a) (w 0x1c54d878b03e6 0x212c1de88530f7a 0x53e4258cdf0cfe 0xe520f9c13f1535)) (q (w 0x28744ff80dd0a9a 0xef409f80dd848e 0x53c3bb8211981a 0x20e442880f31096) (w 0xfc30a865d02fe 0x12b401040198032 0xfe2778a2701fe 0xb4c536844f0721)))) (q (q (q (w 0x20840e5874f01e7 0x1d3c23980cc81ff 0x138c298896d0ada 0xf7c095802111c6) (w 0x13bc009848b0462 0x18c4c940cd9042 0x125c071800f0ada 0x8456780b908e6)) (q (w 0x2cc066815d02b2 0xe44227838e80c7 0x3cc3a780630576 0x3fc41085c50f22) (w 0x18e40b85c50f22 0xe42858353003d 0x1e4403180cd8cf6 0x4c00c88170b8a))) (q (q (w 0x4ac096842680c7 0x38e277832706fe 0x3ce27783270f85 0xe3c1c582c303a9) (w 0x3cc4dd835d152e 0x171407187a50dbe 0x57c49b82630032 0x58a079c013064e)) (q (w 0x1943cd40ff8396 0x57c079887101fe 0x2cc07e832706fe 0x250a079c01909de) (w 0x7ec552812b01ce 0x3cc11a82df02fa 0x3f41bf89370462 0x4c031832702be))))) (q (q (q (q (w 0x8a400c84ef0166 0x4b41564063899e 0x13bc0b980e78256 0x3cc5fd818e81e7) (w 0xfe009803f09de 0x122c1ef812b0559 0x4c1b388b70266 0x39a079c30709de)) (q (w 0x39e277801302ea 0x3ce00c80f300c5 0x2a5c1c5875f03a9 0x3fe36f8367186e) (w 0x114a0a7c2eb1746 0x6e426684cb0ac2 0x1b2c3488035005e 0xe2c0a38347193e))) (q (q (w 0xd9c16488b70f12 0x2e8c0a788870ec6 0x18c07981cb05d6 0xc1c5fd80e081e7) (w 0x72c14880fe829f 0x3cc44180e7029e 0x18c00c80b3007e 0x1b7c0ea838a807f)) (q (w 0x2e8c3d08367152e 0xbac44c87a50f3e 0x12b201fc063007e 0x131c264844701ce) (w 0xfc43888990f36 0xbac183801909de 0x4c066403f80c6 0x6e434840f3860e)))) (q (q (q (w 0xe2c1ba8147193e 0x2e8c1b388b70f12 0xbac44c879f0f42 0xfc031801901e6) (w 0x18e23c8bae807f 0xdac1b0841b00e9 0x1b7c03186f713be 0x21bc6834075952e)) (q (w 0x300c09d811b0d22 0xb8444b8ab302e2 0x1d43c28cbd01e7 0x133c1f1822901ff) (w 0x341a0a7c03f0032 0x46c025847114da 0x5c40b58c031566 0x53c4388ca10ef6))) (q (q (w 0x133c114801907c6 0x177c4a2414f807e 0x346400f865b0aba 0xd5c489867b0072) (w 0x2e6c36541638ee2 0x2acc09d84951a0e 0x5d608e80f282e7 0x133c114801302c6)) (q (w 0x33ac079876682c7 0x1714267822902c6 0x640a7810107c6 0x149c097414f807e) (w 0xd5c489801f0aba 0x2c42097c67b0072 0x161436e8b1515a6 0x3fa0b1c2eb021e)))))) (q (q (q (q (q (w 0xa4444140ff8f02 0x58e60186cb02c6 0x58c2e38845110d 0x4dc54686b50d26) (w 0x5ac0a083730096 0x47419f82e102e2 0x3343b3414181fe 0x50444c83070026)) (q (w 0x247c43f416387c6 0xe3c44484110b92 0x43c15d86f508be 0x1ad40d386930d22) (w 0x794038804b026e 0x5c40b58c0306e6 0x58c08e833f131a 0x133c1f18141046a))) (q (q (w 0x64183832b05d6 0x58e0f7816a8283 0x53c0a08b9f0ef5 0xe40c3403f807e) (w 0x156433f8c050283 0xfe00c803f0876 0x57c07180650f2d 0x122a071c013064e)) (q (w 0x39e277819101ce 0x39c0e58c370ea9 0x1a743cb881310ae 0x2cc071881317f6) (w 0x9c09d809081cf 0x2460b8830502d6 0x7dc647804f0061 0x1a4424a80d502de)))) (q (q (q (w 0x1b04048810b0232 0xafc367869b0d72 0x2494165829906c2 0x641f1838b0722) (w 0xc6429885110ae 0xf1c048c7511911 0x11c436086f1004e 0x2420a7c13b057e)) (q (w 0x1b2c01383c70d82 0x277c1618d070de6 0x4ec0a7838f14da 0xd340b8816b026a) (w 0x65a031c063068e 0x1240e481c10a6e 0x1ac4348813b02de 0x140c0e1409193be))) (q (q (w 0x306c31282e50ace 0x1c7c0b782b50092 0x136c23884130d16 0xd741c2836b057e) (w 0x18c08581190122 0xf8c018834d068e 0x45442b84cf0032 0x39c3bb885310a2)) (q (w 0xc601f884d0032 0x20cc1af82cb1af5 0xa44175838b0722 0x42c0b14063867e) (w 0xd341a38ba70d96 0xbac148833f00c6 0x215c07387770062 0xfc42888530032))))) (q (q (q (q (w 0xd3c06687968063 0x18e07181e30026 0x1e5c009812f1025 0x332048c853022a) (w 0x4543cb8091060e 0x214c00980630eee 0xc601f80190062 0x2f74105406380d2)) (q (w 0xfc00c8063069e 0x5041c9403f8062 0xc4275803f0956 0x218403a40318032) (w 0x216c432800b007f 0x1e0c42e40638016 0xd7433d82510cea 0xc9c1c8838b0576))) (q (q (w 0x1a6059800b046a 0x1a603488911959 0x6bc37987330921 0x16144cb8b15193e) (w 0x1974034885d0123 0x64031861507c6 0x2c42d886110be 0x2444cb8b5680d3)) (q (w 0x225c0b8804b10ba 0x21840348779023a 0x1974005885b10be 0x18c30a801907c6) (w 0x289c07440698062 0x1de2071c0b3064e 0x73407140e782ea 0x29044dd40e389e2)))) (q (q (q (w 0x38c14a8c5106ba 0x3a633e8019064e 0x30dc14a81db0731 0x13c40748cad1132) (w 0x39c00588650032 0x2c430801907c6 0x3a414d80e681d3 0x2c430801907c6)) (q (w 0x3432034c03100d2 0xd84508833300aa 0x265c30d81df0596 0x2f8c5e883910716) (w 0xeec19140e78786 0x6cc09982f70312 0x1d540ef81cb0666 0x2f8c38d8bd101ce))) (q (q (w 0x161405988530346 0x39e40983270786 0x214c1d683610a71 0xe444cb82cb109a) (w 0x39c3cb834f0716 0x24da073c7e1109a 0x196c19985df0266 0x2f4458a850f03be)) (q (w 0x214c3cb891317c6 0x942074c3270cf6 0xd7415d86750f06 0x3a41a7838b1056) (w 0x19ec2c28013064e 0x3a43f0881281d3 0x213c0738857046a 0x64059884d10a2))))))) (q (q (q (q (q (q (w 0x39e03480311096 0x2f8c5e8842f0389 0x1ddc425885310a2 0xc4034884d01ce) (w 0xb4c204885681cf 0x18a42c181d10732 0xd7415d88d5179e 0xa541a78c510722)) (q (w 0x5843f0881301c6 0x13c4425867d0d4e 0x39c01880690032 0x42c0dd8d0681d3) (w 0x4fc4d8896710c6 0x19f442981f3078a 0x64074877707c6 0xc4034884b10a2))) (q (q (w 0x25a200cc00701ce 0xe8c0984031868a 0x9f421a8ae280d3 0x212a073cb0f0bfa) (w 0x157400f40e98b9e 0x3b464e80bd0cf2 0x157c33c413181d6 0x3ae0758c9d0262)) (q (w 0x337404684770339 0x1a1467986f50d2e 0xa0c45b81470d26 0x6e44ea8367186e) (w 0x208403a8816811b 0x110c1ee4131903a 0x270c44882970f12 0x165c09fc9d506ce)))) (q (q (q (w 0x50600c8131046e 0x20f4438808d10d1 0x642cb81310282 0x52c146414f899e) (w 0x52e0a7816702ae 0x5060a581410551 0x1e120a5c3270645 0x133c114819900ea)) (q (w 0x1dea0a7c019060e 0x6410e814f08f6 0x8a403a414f8282 0x5f61838157899e) (w 0x1a0c1ce8b99053d 0x12c0be884710f6 0x8a40b8816b0236 0x46e08e8307099e))) (q (q (w 0x1e8c387846f04c1 0x133425e84bb0a3e 0x117c1ce8d4f00d2 0x46c41e887110d2) (w 0x8a400c821d169e 0x53c08e8307099e 0x52034c0630282 0x2343be40158cfa)) (q (w 0x165c00a87750ee2 0x543c2408d8016 0x2360348019011a 0x2340b389a302b5) (w 0xdc41d408d80d2 0x2c0468cad0237 0x6d430f408d80d2 0x7c2e984fb0b02))))) (q (q (q (q (w 0x179c3b386b70352 0x13d4404829306fa 0xe7433e84230426 0xc1c11480150efa) (w 0x1dd43c285590016 0x28a0a0c559041a 0x2ec16e801f001e 0x1d6c48e86b7039e)) (q (w 0xdf447d82250f3a 0x84c27a880900d6 0x834009867d0846 0x4745538b4f0ab2) (w 0x6410e80130282 0x892007c069011a 0xe74266850f0cfa 0x50408e800f10f6))) (q (q (w 0x4c00c8069011a 0x5c40b9816a801f 0x20fc0dc8cc30147 0x50408e82e1001e) (w 0x2c18382290026 0x3e034808d0032 0xc8c224812d0d49 0x1de432d8327039a)) (q (w 0x13d403586d9123a 0xe74149867d052a 0x3c41d886510ba 0x1a4005808d043a) (w 0xe82007c0190026 0x13bc5d881b1087a 0x1a61e883590166 0x1a41f180ff0ef5)))) (q (q (q (w 0x58c49486ca811b 0x7fc15d894106ca 0x7944cd824f034e 0x4c445288dd04fe) (w 0x23408e835905c2 0xd641d380690656 0x23600c800f07a2 0x18a05dc1630d95)) (q (w 0x2cc1434063811a 0x160a046c21d06b2 0x1ac35381cd02c2 0x276414a867d09ea) (w 0x13c40468cad05d6 0x64007810310ca 0x28a07fc0630016 0x330c0dc800b10c2))) (q (q (w 0x1de408e885d05c2 0x3c08183e301fe 0x3e031800b0032 0x19ec30083cb003d) (w 0x18e18785ff0072 0x8742d540a38032 0x28e051800e81ff 0xb8c31c849d00d9)) (q (w 0x19cc2988bb90eae 0x2c42d883b0cf6 0x3c00c830f0bfe 0x8745ac406d8146) (w 0x25040ff8b588207 0x1f1c1ae8103102a 0x3c03680190016 0x129400f406d8146)))))) (q (q (q (q (q (w 0xc3c2ff80fe8147 0x324005811a8207 0x46c6b2849e8237 0x40c40a867f0bfe) (w 0x3c03680c90016 0x2192007c0070032 0x4fc409406d8016 0x4c60cc80188237)) (q (w 0xae5498a2b0055 0x187c237858d0851 0x115c22e870f07e2 0xac531852115d6) (w 0x257c5a7895909fa 0x6410e81310eee 0x20e4242884f10a6 0x46c007884d10ae))) (q (q (w 0x3c42980190b2e 0xf441ac83a68057 0x1ddc0d680190056 0x214c00c802b00d2) (w 0x334c41c402b801e 0xa940078019011a 0x212c42b8597091a 0x64007802b109a)) (q (w 0x5bc08581448057 0x2b5c09e8b4910c6 0xaa034c2eb156a 0xaa08dc0190206) (w 0x212a015c01900c6 0x204c175802b105a 0x3212015c00f0236 0x73448e8cd10aea)))) (q (q (q (w 0x14c426a40638cfa 0xdac16586770d96 0x31441c8835d06c2 0x111418e411b869e) (w 0x314408d835d0046 0x13d40358063052a 0x20e419388530cfa 0x212c42b8013011a)) (q (w 0xac00c821d07ce 0x11dc20a4063801e 0x187c27d86d108fe 0xe3c2e983a10586) (w 0x1e5c1a381a90d6e 0x179c628838b04ee 0x20241ae837d11f6 0x156421182131072))) (q (q (w 0x13d4035884b0416 0x165c009867d091a 0x215c01588530032 0x212a031c00f00c6) (w 0x204c00c80150fc2 0x83c007802b00c6 0x18e00780631026 0x17fc3f080ff1025)) (q (w 0x18c18780c91096 0x1c00780190056 0xc4428488b4801f 0xe2a015c15106ce) (w 0x31d2031c38f13c2 0x18c1b0836b16b6 0x2a5c34183b30dee 0x3fe03a8847011b))))) (q (q (q (q (w 0x179c61f84d90c41 0xd1c1ae836b0cf2 0xb3c4e2838f069a 0x20f46bb88688237) (w 0x2c11480ff10d6 0x24443d4131801e 0x2bc0e580ea827b 0xe2c3b182bb06ba)) (q (w 0x11cc09e89e50722 0x19742b985310ada 0x3ae007888307c6 0x2bcc36582bf142d) (w 0x1e1465e82e115a2 0x20842e287a501d6 0x2c114800f00ea 0xb041df40eb8262))) (q (q (w 0x205c27782270986 0x5065798634827b 0xb3c09e877b1942 0x3c09880eb10e2) (w 0x2192075c00b0452 0x8a4075885b00ea 0x1d456c40eb8016 0x3ac007830b13aa)) (q (w 0x4c4608886a8263 0xe02075c00f01d6 0xb3c19741318222 0x516075800f027b) (w 0x53e2ac820d1041 0x13b40a789991949 0x25e4423414f8ab2 0x53c65e87850876)))) (q (q (q (w 0x516075800f028a 0x220c167832f01d5 0xc520a2c00f028a 0xd743108c570ba6) (w 0xb3c5fb86770bce 0x15a41cc414f8cfa 0x9b44f2832502f2 0x174c32d8315063e)) (q (w 0xabc2f38c9d0c42 0xb3c4dd86750566 0x156c03580c10cfa 0x546432800f029e) (w 0x23ec62b85e30629 0x53c060815106ba 0x3c43280130cfa 0x3ae0a280eb0016))) (q (q (w 0x47457988610c69 0xb3c65680eb0ef2 0x3c0a2800b10ca 0x3ac498885c81d7) (w 0x3c0058145032a 0x5160ab881681d7 0x3a06cc0d90649 0x85408d414f87a6)) (q (w 0x133c114836b057e 0x53c1c7834d059e 0x8a4075859700ea 0x46e00782cf099e) (w 0x8a408d80751079 0x5140af8461099e 0x243447f411b81d6 0x179c305866b0c42))))))))) (q (q (q (q (q (q (q (q (w 0x1ccc22d8b7e829f 0xd3416781af07c2 0x88c2d94151868e 0x2e5a0adc3bf07b6) (w 0x7b42ed41638396 0x1d64044839f1736 0x226215815b02c6 0x53c0448bc71079)) (q (w 0xd1c1a7879b07b2 0x1d44e28345069a 0x133c11480eb0026 0x157c2ae801f028a) (w 0x22600782cf0236 0x46e007830b00e9 0x2674137811101dd 0xbac55889e90372))) (q (q (w 0x3bc08d886881df 0x226044800f0616 0x3c077c2cf0281 0x32843bd84cf0452) (w 0x1d208dc08902ae 0x46c04489a30f02 0x226044811b0542 0x3ac0078bc701fd)) (q (w 0x3fe0448871110e 0x80445b84d70251 0xbac18989d506ce 0x20840a0c2330237) (w 0x224443800f01fe 0x300c15f806281ff 0x4ec03f868b0d22 0x1fe0b58171026a)))) (q (q (q (w 0x3fc65e8785110e 0x1d3a044c089001e 0x3fe11587911796 0xb3c62b8cc90c41) (w 0x108c0c385e706ba 0x3ac33e84f50426 0x211a0a2c00f0112 0x61c3c2820b03b2)) (q (w 0x2240a284f5002a 0x216a00ac0eb001e 0xfe0058015007e 0x1a445cd8c9f13c9) (w 0x8f402681111a0a 0x6e44ce81f511b2 0x2c430885d03da 0x1ac0b3867d059e))) (q (q (w 0xfc07584f5001e 0x474077403f802a 0x218401f877900d7 0x1b400a800f0016) (w 0x104a00ac007002a 0xe3c1ae833106d6 0x544e28856807f 0xb9c6b4406d801e)) (q (w 0x11cc2428839048a 0x4c422893d0eaa 0x226007801510ae 0x15bc13484fd1a59) (w 0x8f2075c48512b2 0x1c7c2ed89b705ae 0x136c1b584390dca 0x3ac1a3834d007e))))) (q (q (q (q (w 0x22401fc2cf069e 0x57c007885710a6 0x54428834f0f2e 0x3c42b82cf071e) (w 0x2f1c41c4089802a 0xd7406c853112b2 0x57c00a8857109a 0x21340368089071e)) (q (w 0x3c00a8857059e 0x317403b868a80db 0xe3c03f82bf0216 0x1de1c8834d1a1e) (w 0x204c429806d0eee 0x3c00a8857059e 0x3c42b813d000e 0x307c42b406d802a))) (q (q (w 0x540368089801e 0x7ac12c88dc80db 0x329410381470b0e 0x36617583131a8e) (w 0xfc3488d270c41 0x54467f84d30292 0xdac25f83330d9e 0x20ac531834d068e)) (q (w 0x11e424089c5071e 0x19741678bd117c6 0x3c42b853d10a6 0x54426806d1096) (w 0xfe00380150112 0x196a044c9c31025 0x174c2eb8d6b1946 0x2b942c285910052)))) (q (q (q (w 0x247442840eb83da 0x8f408380eb19a2 0x213c0f6899d11b2 0x20ac3cb8bdd039a) (w 0xb3c33e88530026 0x5401f800f10ae 0x215c1678089000e 0xe3a044c00f002a)) (q (w 0x46408589c51922 0x12340f983c51362 0x19f4036884b10a6 0x3c42b803f059e) (w 0x1c00a80890eee 0x1a0c1d986f6802b 0x34741d5403f952e 0xc25e80f90996))) (q (q (w 0x1546778155006a 0x1b637486ab037e 0x132c68e85170755 0x44425e813105de) (w 0x14c457f40038006 0x1a4402980898386 0x48c07a899e80a7 0x1b402940eb83d6)) (q (w 0x2c114803f06ba 0x12c024808880a7 0xd7400a80530476 0x1ac44158a97032e) (w 0xfc00180eb0d22 0x1ba41b0836b0d9e 0x3c0058229057e 0x52029c0150202)))))) (q (q (q (q (q (w 0x26cc1aa406d95fe 0x3c00a82650722 0x5433d806d0a62 0xd7426d86db00a6) (w 0x14e1b0800b0452 0x14c003834d0721 0x8a403b800e80a7 0xd9c02980070016)) (q (w 0x35546c6825e80a7 0x2a545b8858514ae 0x9c4029406d840e 0x19c139877880ef) (w 0x8a4007801500ee 0x1de1b380530016 0xd5c42e8ceb1985 0x25140608067000e))) (q (q (w 0x1dc14282770cfe 0x541ae80530016 0xd9c65640778026 0xd74029828500ee) (w 0x992029c38f002a 0xfc03140778cf6 0xfe007800b0452 0x2262a08455038d)) (q (w 0x1e446bb80cd1021 0x1e72060c81b1032 0xe8c5ec40cd825e 0x248c412864505da) (w 0x239437b40eb83da 0x1ac454b81970112 0xe142e2803f0006 0x6bc3768c9f068e)))) (q (q (q (w 0xaf400a861501d6 0x2c1148053001e 0x4c2e280c1019a 0x1dc003800f002a) (w 0x1a001c015001e 0x35dc048403f8b8a 0x1ec400382bd01d6 0x5430a80530cba)) (q (w 0x217c42d800f0016 0xe00582290006 0x21fa044c141001d 0x171c2e488770672) (w 0x1c00780530112 0x1d6a001c0030113 0x18dc15884a903ea 0x180400f85dd16e6))) (q (q (w 0xaec007867b0072 0x171400a85ff00a6 0x14c0078003059a 0xd2441d4091800e) (w 0xfc14a81f503c2 0x1d5c42e88fb0cf6 0x244656803d000e 0xaec0078013059a)) (q (w 0xc2ff859700a6 0x3c03b800b002a 0x177465d403d802a 0x2bdc3008531003e) (w 0x17fc15d867b0072 0xc02980150073 0x21840a080068007 0x3c01e800b0006))))) (q (q (q (q (w 0xe00a800f00ee 0x4c066821b0845 0x200c00a80031032 0x97201ec00b10ba) (w 0xaf430a80eb068a 0x3c00a8013000e 0xf6001803d00a6 0x2b4436582e1000d)) (q (w 0xb1401e80670aee 0x3c00a8053057a 0xf6001800b0452 0x5400180c90112) (w 0x105c1d18bc8807f 0x20ec24f819500da 0xe6401b87b10962 0xb3415e803f10c2))) (q (q (w 0x14c15d86150cba 0xc00a867f0016 0x1e5a001c03d001e 0x4bc0038aff0436) (w 0xc40980150026 0x2c2c51a811e807b 0x20ac62884370a26 0x4bc0038797109e)) (q (w 0x3c42980150026 0x15ac6778003109a 0x2144426803d0a62 0x1a01ec0031026) (w 0xfe007820713aa 0xf60018851007a 0x33bc03184031611 0xd745f18a9917fa)))) (q (q (q (w 0x19cc33b83ad0bce 0x5430a867b000e 0x212c428884d10a6 0x14e007803d0006) (w 0x2bd407382f90365 0x8242c281ed11b2 0x33bc2878403109e 0x3c30a856b0ada)) (q (w 0x2a6400a80030cf6 0x19ec29886750bce 0xb6c5f24063802a 0x2ff42ef875517c6) (w 0xd741be867111f6 0x1a036c67b0026 0x214400a806d00c6 0x204c029800f0006))) (q (q (w 0xf4001884b109a 0x213401e884b0b9e 0x4bc3cb403d8006 0xd74036884b18a2) (w 0x19ec00387c70ce6 0x213400785ff0026 0xc4098015007a 0x5401c89c280a7)) (q (w 0x14c01e8003109a 0x14c001884d01d2 0x20ac15e8a1a8073 0x244c491879705da) (w 0x174c21a865b068a 0x213c57281ed161e 0x18540098a0f179e 0x5401c867f0006))))))) (q (q (q (q (q (q (w 0x1c0018851001e 0xae4144865a807b 0x23844ad8bcf003e 0x17fc33f8a0f0f8e) (w 0x4c409803d0dfe 0xf601c8003002a 0xac425403f807e 0x30bc3bb87550f5a)) (q (w 0xe433f8853051a 0xfc428803d001e 0x1e92001c0150006 0x54c0b5400f8d3a) (w 0xfda015c2eb1746 0x327c4134039810e 0x4ec09a80810d22 0xf6601816b02e2))) (q (q (w 0x300c0b581350325 0x5c409d8081007f 0xd1c015405382d6 0x25e2015c33f1066) (w 0x2162031c08b18ba 0xc4ac854300ea 0x1b4006888e80db 0x1e9a036c0031aa2)) (q (w 0x216203bc8590b8a 0xf041dc40418082 0x4ac0968736810f 0x25543238c288113) (w 0x211c42180748123 0x312036c06d1072 0x3062b6847507d6 0x25c2cf81e50ea1)))) (q (q (q (w 0x6242808089110a 0x250465a8823064e 0xa5c05681cb0d5e 0xe3c3b282bb053a) (w 0x327c1a2836b1736 0xc44586f70842 0x145c569822f012f 0xc445856f0a1e)) (q (w 0x3162b784fd0a82 0xc9c4118a6b0f11 0x11c04480c98312 0x222c29b86fb0932) (w 0xb8c07680b9196a 0x159c3b280ad0396 0x314239848708ea 0x12044c6830006))) (q (q (w 0xc04b81070192 0xb8c07680b9196a 0x1d9456980ad0396 0x121c23a850f0a22) (w 0x2242b6856b08e6 0x222c42c87870d06 0x622044c06d0006 0x22204bc32702be)) (q (w 0x2b741c740ad8a86 0x2e637b8b67136a 0x191408683c10ba1 0x131413c82ff0c82) (w 0xd346018391000a 0x1cc420a856b0172 0x2abc2b684750dee 0x2b405ccb210d06))))) (q (q (q (q (w 0x22403686150006 0x1a2c078810e815b 0x2240568462818b 0xc44580d68113) (w 0x150c59080c0815b 0x5c40408079015a 0x2b6001811d0d06 0x214c001800d10b1)) (q (w 0x32044c089015a 0x22400188491086 0x2b600180768113 0x8a2060c0890a86) (w 0x3262e685c9182e 0xc05680c10171 0x1b6044806d0c2a 0xc42c8a150f2d))) (q (q (w 0x242036c08900da 0x1b441c8795163e 0xa9c333406d8112 0x23c1fe408986ee) (w 0x2462428ae6811f 0x133c056c2290019 0x30662689aa8173 0x1b426782290119)) (q (w 0xc0068848811b 0x2362678229011a 0x8cc001888b0235 0x35e064800c819b) (w 0x23403684cf019a 0x4a43c48932811b 0x324066c6ad06d2 0x3a60a3868a81cf)))) (q (q (q (w 0x3472076c1cb1a51 0x18443540f19212 0x126c253801e80c3 0x3e60e884b481eb) (w 0x13ac3098c83003d 0x43600982748203 0x250a08fc0131219 0x4c39c412f8026)) (q (w 0x4ee00982448263 0x28ea009c01311c5 0x1a043158651025e 0x4ac04d412f89d6) (w 0x139a09ec191031a 0x534074413b8276 0x5062768c1c81d3 0x8ea0a2c2fd05d1))) (q (q (w 0x820a4c203051e 0x53e096814d96c6 0x212442c876b10f9 0x5dc623876682a3) (w 0x2ac04f802082a7 0x2ae13d8ab6813f 0x14fc3798433022d 0x18bc4ac8bbf05e6)) (q (w 0x320aac48512be 0x1b20abc3e3046e 0x55e0ab825507c6 0x1b2c237849502dd) (w 0xd1c16181190216 0x20d449580530966 0x21cc436815b86de 0x320abc15710e2)))))) (q (q (q (q (q (w 0x1e1c3bd81738f02 0x23442c415782ae 0x2194046885682f3 0x18c16783e303f2) (w 0x474426406382ae 0x18e031815712f2 0x1dec3c3878102a9 0x1e1c04880630f0a)) (q (w 0x18c3c281570ef6 0x45c01286f480c7 0x18e00a8062804b 0x14a048c15b10b1) (w 0x222a029c091023a 0x17342e48229182e 0x309c09b80cc8123 0x14e0488052819b))) (q (q (w 0x4de62c85070609 0x5562ce86e70b3d 0x2162055c0ab026d 0x17a40554137823a) (w 0x14e00a80528157 0xf8c029808309b9 0x20e2a581fc80a7 0x20a029c01500a5)) (q (w 0x1c942ec408382d2 0x13342c784390a3e 0x353c1ce845f0976 0x159443d8cc310ae) (w 0x14c4438063022a 0x56e08e885682af 0xf2029c05302ae 0xffa0abc92b051e)))) (q (q (q (w 0xda425987890522 0x11f20b4c2eb1242 0x1e8a0bec63f0c96 0x12ec14984cd0132) (w 0x1df46a7839d197e 0x1e1c3c287810aca 0x14c03187770006 0x11fc30d87d68133)) (q (w 0xb0c2a48551004a 0x1994325857c804b 0x5120bfc36f1646 0x5fc01283890e06) (w 0x1df41ce836f0966 0x1ddc04c81110242 0x1e143c080630aca 0x34cc02980030f0e))) (q (q (w 0x48c417402580a6 0x15443bb80c5142a 0x2f5431f864b0d72 0x74c60b86e30d96) (w 0xbac5d18369184a 0x18c06f87810aca 0x1e1400187870bd2 0x55204cc02500a6)) (q (w 0x17a432086450516 0x22340be88ae818b 0x2ac0628c2906de 0x17a406f87810aca) (w 0x2ae3c280030f0e 0x1b9c34987b30981 0x294c2a4855100b2 0xdbc44684b305f6))))) (q (q (q (q (w 0x1ddc05581110246 0x18c06f87810132 0x9400187870bd2 0x1dda02cc0530f0a) (w 0x18fc32586f7076e 0xbac5d18c170d9e 0x360c2f480df0f02 0x552031c0030f0e)) (q (w 0x16145e98063132e 0x1e0406f80591b06 0x1e1400187870bd2 0x1e12012c02500a6) (w 0xc3c380251372 0x1b442f402580a6 0x1b4425405390d6 0x1b43ab4059909a))) (q (q (w 0x3440b40638eb2 0x285408940999832 0x864287895c8157 0x306438c8813023a) (w 0x18541f180990aca 0x2344334099804a 0x316001885910e6 0x1a4089c0031045)) (q (w 0x3044ab40698132 0x5ac0388133083e 0x67a04cc21d02e2 0x24ac601809902fa) (w 0x2854170806305c6 0x164036811d154e 0x9430a83e300a6 0x3442d405380d2)))) (q (q (q (w 0x79420f405380a6 0x5c432080710606 0xd341a382bb033e 0x185455388351256) (w 0x154c480810c80c7 0x196c00f85df0442 0x5dc41a8345014a 0xc6c340818700c6)) (q (w 0x2ac012830f043a 0x212a031c06900a6 0x21743cc852d044a 0x8740318b4f0d02) (w 0x1a401280530156 0x18e1f180c480a7 0x21f204cc0031109 0x1a040c38859044a))) (q (q (w 0x40c10e88670636 0x14c0318099061e 0x242029c02500d2 0x123402980638006) (w 0x22c687831880a7 0x1a60f68429139e 0x2ae17585a30199 0x1a40458687109d)) (q (w 0x14c32e80910156 0xf8c001815080d3 0x14c654805300d2 0x1a6001887280a7) (w 0x55a048c28f16b9 0x7f2060c0530192 0x1a4423783c1056a 0x7f2066c6cb0dd6)))))))) (q (q (q (q (q (w 0x40e37586910782 0xd8c4da803901aa 0x4741c5839106da 0x1b3a01cc10b0232) (w 0xe41a38091019a 0x42c08c811d0192 0x185402980c10d86 0x1142cf4039804a)) (q (w 0x1a4414b829d0d76 0xbac5d180c2808b 0x265c022838e8183 0x20401e8471026a) (w 0x300c0b5817100f2 0xc445403d80a6 0xf601c803d008b 0xe401e8003026d))) (q (q (w 0x27ec30a82108073 0x30341de80dc807b 0x9401e803880f3 0x10340ee403980a6) (w 0x25e401c403d840e 0x1b3c4e781028103 0x46408e808b1516 0xd1c59a40c38216)) (q (w 0x79c1628b54819b 0x8a406680c301ab 0xf6045803d0292 0x30c54582bd0475) (w 0x22e08581190116 0x46404583470905 0x20406a803d008a 0x105201ec03900a6)))) (q (q (q (w 0x34dc21685450c1e 0xef46a9896b0806 0x46420080828103 0x10b4040807912f2) (w 0x34dc005896b0806 0x14c01c803d077a 0x23a01cc0250c2a 0xf64a98789068e)) (q (w 0x1e1c3c083691066 0x1e1a029c0390006 0xe403cc00302e6 0x2a24664858e8103) (w 0x1df46a7839d0c86 0xe434081870eee 0x94187821d0636 0x206040877a8107))) (q (q (w 0x14c3b880390106 0xe43bc80390efe 0xe4661877c80a7 0xe3400f405380a6) (w 0x2eec3b8821d0636 0x177c2ca810d05fa 0x47c052865b0ba6 0x14b43be839d0286)) (q (w 0x1b40bb8ca10d02 0x9418783e30eee 0xc3c380530efe 0x30e2029c0390ef2) (w 0x34ca041c34d0e12 0xa4a029c0530072 0xcea045c03903ae 0x3dc1f683c10d22))))) (q (q (q (q (w 0xd141db8aa11512 0x174c11f865b024a 0xfe40dc839d17da 0x1d9c296877d0b0a) (w 0x1b43bd86810116 0x9430a83e30eee 0x1de400187870f02 0x2fba045c0530072)) (q (w 0xe43bb877d03e2 0xe45b280530116 0x1df40fa877680a7 0x14c01c80250d02) (w 0x1e7a012c0390102 0xbd44a0403980c2 0x26ac2a48a2080a7 0x5c2030cb071236))) (q (q (w 0x5ba025c16b0096 0x12624a81c10092 0x27d4040c1610b4d 0x217441f886906b2) (w 0xdbc03084948117 0x5ac0b880710116 0x17bc37e81150072 0x1d6c058883e80c3)) (q (w 0x9c488408b8116 0x5c41b784950cc6 0x1bf4365806102d6 0x14405b4061801a) (w 0x146169807302de 0xdec0248549032d 0xdbc1a382fd0d96 0x1a44028808b106a)))) (q (q (q (w 0xe45df869f0d62 0x4640858115001a 0x1bf405d404980c2 0x186001887c80a3) (w 0x9c01487510b26 0x1240b8804b007e 0x47400a88588053 0x5630a80490052)) (q (w 0x9400a82c31679 0x5844cd85a6802b 0x21c41ac815b13ea 0xe2a014c84710ca) (w 0x20e201ec369007a 0xe9c40b403f82ea 0xc3c49582bb025e 0xfe014803f07a2))) (q (q (w 0x29468a8603023d 0x14c448040498d02 0x179c301810d0cce 0xaec18a86390bbe) (w 0x7c495883506de 0x12ac3408b7d0092 0x205442d852d043a 0xf401f883b0f32)) (w 0x3401c8029061e 0xa600a8025022a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,255),(2,1842018980395655174),(3,52),(4,8523538457),(5,712789),(6,8523694177),(7,1080949679992528949),(8,8560081975006121230376),(9,968384434159108228),(10,3083206066244230143299527240908825),(11,10470203527),(12,17114644520),(13,119860593524871),(14,569517405213601089508321861672),(15,14631420108),(16,9798992004),(18,10201145397),(20,3083240728565330133947224416387097),(21,3911173644628170842132),(22,25388807397082652425232390),(23,37936842579973),(24,1548465),(25,544758906216522944908151144581),(26,1787975784867209222),(27,123709420019767),(28,126450683084828),(32,1144000075715584093),(33,7969700589106730508421),(34,1032299),(37,1677885447),(40,32038563600351853151461396),(41,252558508393802167011382542340),(43,39034340671495),(44,8265042112231990796328),(45,7674638256168252833927),(46,999917878961578119),(47,495452590437032015),(48,1032292),(49,876630),(50,828762946816876573),(51,1085491219616964694),(52,15033417824),(53,4169441588951661223961),(54,968383877557428264),(58,508965038519394357),(59,1144000075715584053),(60,10201341976),(63,477410700311076884),(64,70126220946840323301646472),(65,69822679785517),(67,262474421894980843974458245124),(68,572008833413980207),(70,968383877557690421),(72,8523669551),(73,72846082648514208632062006),(75,64986515033277358788378664),(76,15436071014),(77,84122438541352),(79,110510717607976),(81,1085491219885859022),(82,132506252320956),(83,84121834528808),(85,4685950406522854252569),(86,69825498628150),(89,110511187370024),(90,7379346223155702169641),(92,118206023606326),(95,876631),(96,2150190451166623618250240124182532),(98,1008916276150190133),(99,32040076413534073967386652),(100,8523702358),(103,62871743399174749788635270),(104,68010194893611054184792209),(105,13422485576),(107,8523620438),(108,3911173644628170997801),(109,15503392855),(111,8523726907),(112,64987179215147052760744084),(113,8301940157310250983464),(115,38386567860472273654923268),(116,218256749289476),(117,277329097313087188612678008873),(118,64987179102553213584441489),(119,34156065496692008746688532),(120,3726625146244608368660),(121,32039670490568516666859540),(122,123709689569425),(124,68010047175509187746734120),(125,139653010940109),(126,65289927183388373549121576),(127,4381451132925738777272831675957264),(128,1013428127350202518),(130,842259452048605331),(132,65288709594692868797268113),(135,88255274419400942389723140),(137,12214845494),(138,58277673279513),(139,98531217821736868141146180),(141,477411800628142084),(143,12685000861),(147,32039670427514273861541913),(148,279256165937225769),(151,8892375602351042011312),(152,65289927048272686871511094),(155,1143983578141630485),(156,8523276335),(157,65289927264451517574463633),(158,65288783381671362860073000),(159,477437639285710888),(160,1013428127551135879),(161,132506654728232),(165,824250001542791208),(166,7969961824275611664516),(167,534855084150503927759542329490),(169,5756068753669634727960),(170,2231327530823467925406092865404968),(176,123709689569481),(177,66498484090637877402304657),(178,72544072545535533589348484),(180,38387564214362773941297192),(186,3911092589180727132185),(188,9371914373323956166709),(191,38387564214362226802991157),(202,15436791910),(204,1040449723704746024),(205,986374640124461203),(210,8892344074404938121361),(213,572019281996005446),(215,1842030525804879918),(217,53882311630898),(220,55531041890309),(222,18438074320190232779202568),(244,572013781216280623),(267,100617059360808),(270,127005875298344),(271,8781695141206379520040),(276,7181353014),(277,12416630825),(278,8523409190181364228249),(281,382836208453361669),(282,132506789158952),(289,968375087236694163),(292,6789194543930004275240),(293,16783207357379011348564428296804253702),(294,1080961229026328617),(297,69823399088004176815374468),(298,17047404670),(299,1548415),(301,414377898989232148),(309,454910295165779973),(320,279806488548991015343880372229),(321,454910296507867143),(326,7113990169),(329,46733808017437),(330,14362574876),(340,15034138720),(355,38387305721221424638738438),(360,9372026932528314458153),(364,132503030849576),(368,46733204037657),(372,454914145604149284),(376,1819524075560017961),(381,572019281995743270),(388,9445746394416463192209),(390,4685936918815998287927),(391,132506789404712),(395,67627347927078),(403,101717107744808),(404,30240126738451),(406,9445746394416664518801),(410,314468809648900597147781857298),(411,972895727079465095),(414,68010268698601747129802897),(415,30240126738437),(421,981897982155915292),(424,8191322751507100000309),(428,128108608430120),(429,1013431426018943123),(440,8855437073259546484868),(445,4685981957011764920356),(448,50583239294995),(467,1044962120432017448),(472,13691846853),(479,8264848494286016135264),(484,828762946817548328),(487,1040445326731427912),(495,65289410570969868984828037),(500,69823015288879),(509,1013422626637553797),(517,1567305453124837404),(524,52782397202487),(526,572017632728301606),(530,463901000940527624),(532,29139474259987),(536,72846340961486832418758792),(543,77380144799410672119767247),(549,8707854109071897624645),(556,31133566480214698580189191),(561,8523620436),(564,1040455223410811033),(581,65289410670050710054420628),(582,10201382999),(583,534855083523314630902953484420),(593,65289927034751441219412030),(599,65289926931160952537014325),(601,62126568153133),(603,1008892086961569845),(608,572019281995890735),(622,17046683735),(623,743150570143653961),(696,1013398437112283152),(699,14362542104),(722,32946032764346566479036457),(723,70126220946838673564442760),(728,1044962120431878255),(738,53332018634781),(748,1639371844329504812),(760,65289927016740892275294232),(774,38387490413872933589631015),(776,1144046262788145295),(777,1013428127551529110),(789,1153045214363582679),(807,1085491218744582297),(808,1085495068646285488),(839,1751958533056086060),(840,222652312633348),(841,224851335888900),(846,3691421725),(850,824242854582845526),(852,56631425687559),(854,571987392802971689),(865,8523259949),(867,1769972931565568044),(869,1783483730447679532),(870,569517707998534876020811677844),(871,1819512527466643500),(883,262464748901864310168371920935),(885,3318085),(889,3318087),(892,224307217989731),(894,3959857172),(897,4169396558455630069788),(904,1837538474069844044),(908,1157525167309324342),(918,21103725760616362507641567295012454444),(931,1040449724912705683),(953,1008886589873487968),(964,34088551882759),(977,32040076413534073967443996),(980,9445746394416463446176),(984,1753188),(986,486444288650321940),(1044,262461424171356899304313880582),(1047,262472305868968153700064526356),(1049,32989040254996),(1050,1040444),(1051,4161134609),(1084,262472608100405039658971791377),(1094,69826572509278),(1100,46732935602205),(1102,69825297276990),(1111,572024230469492798),(1115,34088551882774),(1116,9371648620261259255829),(1117,572013781216305193),(1118,7181082665),(1122,977365238222061640),(1123,977365238222078024),(1128,1040450275608436886),(1171,65288783381671362859958405),(1173,1040432),(1189,454910296977907782),(1193,69822679785510),(1213,454910296508121096),(1214,118761685434463),(1219,900819986737045558),(1231,382843355278901268),(1237,69825297104947),(1238,572008833883758630),(1249,450608),(1250,7583793193),(1257,8523161617),(1258,3691421734),(1262,69825901289545),(1266,4026867729),(1273,2292174754193703449684779915591684),(1274,1040455223679312073),(1285,972895730301067411),(1290,8523259933),(1295,3394583760616297144391),(1297,68010268680581851062206621),(1298,77380144799408473029337248),(1310,572010484828921881),(1315,8523317296),(1320,131951059410985),(1321,572019281995808830),(1323,56631627399206),(1333,17047142463),(1341,8523726945),(1355,6510305365),(1360,55531042119757),(1361,4026900521),(1368,454893802491289620),(1369,5704458259),(1373,83017289097269),(1374,69826371133495),(1382,9371959419221404950654),(1394,463926291520200745),(1401,29140078370836),(1402,250089278182088114108220383238),(1415,59380540940324),(1417,463924644064911433),(1422,55531578957860),(1430,56631627014151),(1432,5152264412786800244220819554238480),(1441,463893304023654407),(1446,83021651173429),(1449,175654130839355399),(1458,10201260056),(1461,56631627382820),(1482,141303418437728),(1485,385041),(1487,3691421721),(1489,56628540227631),(1501,8523317303),(1507,1040449724912951449),(1514,572019281996005438),(1517,7969822190145161560199),(1518,123709889871900),(1525,122105418945713875579994118),(1526,454917444139032612),(1534,4161085457),(1537,3557138452),(1543,118761685901462),(1547,69827176546359),(1552,30240126902292),(1553,70126220825214540153864254),(1555,69822679785494),(1556,29140413816852),(1559,3691323409),(1563,7583752209),(1575,59243416400319521383055493),(1576,4161183773),(1579,62126568210473),(1587,8523210793),(1598,69822679785501),(1601,1013430327178879126),(1604,88859848212345678522023942),(1605,139653479661655),(1611,633893310235221305262873223221),(1615,1819512527668027438),(1622,14362787894),(1627,22541666254865),(1633,55528894341140),(1639,3726625148993387438100),(1642,97315302375479),(1646,62127776063527),(1650,11953981098307493601284),(1655,6510329933),(1657,30829305680793252013326340),(1667,21762140573662811898560516),(1670,262460819745340580137078677510),(1674,9445818464106941358281),(1684,64987179116064012466552977),(1693,81917307691044),(1694,454892702644117512),(1703,454910297112125460),(1711,1450111),(1713,1450039),(1734,454917444138770437)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2510315 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x341a01ec003111d 0x12c1948365106e 0x216408e817100a2 0x44a01fc003067e) (w 0x21241e8803f074e 0xfe04c830f0006 0xfc024c00310cd 0x540128029007a)) (q (w 0x14c4611401580c6 0xda44a9835103fe 0x5624680148053 0x474601403f8d86) (w 0x54001803f10b2 0x5445e80aa802b 0xfc022828c807f 0x14602a81bc807f))) (q (q (w 0x474559804b058d 0x5401288390097 0x156267803f0452 0x215a031c03f0171) (w 0x73c49581a5059e 0x21343aa84eb17ba 0x319c09340738f2e 0x45465b86fd00e6)) (q (w 0xb1a045c4cf0452 0xb344f2816f00a2 0x4740858073010a 0x15408a80630116) (w 0xfc2678229002a 0x2ff4628807280a3 0x8a4035405586de 0x3c40304063899e)))) (q (q (q (w 0x1c40318b31072e 0x216408e8cb702e2 0x3bc44740638006 0x94028806280d7) (w 0x2a8a01fc03f002a 0xfe01f8015069a 0x218400a804b1095 0x5601f819501b6)) (q (w 0x65400a80db0091 0x2fc1144015807e 0xe2c1a380c0807f 0x3241b48c270106) (w 0x11409b802a80a3 0xc267833f00a2 0x18e01f800c8057 0x2162039c0150056))) (q (q (w 0xac01f807302ea 0xae00a80250006 0x28f4028c33f00a1 0x216069883a80e7) (w 0x18e00a807300c5 0x952039c0bf10c1 0xac031808b8006 0x216408e807e8057)) (q (w 0xac0318003008a 0x15c22c8a568057 0xdb420e4063823a 0x17a03fc5f50406) (w 0x305c39686670c7a 0x14202fc3690192 0xbec16a4051899e 0x5c403e836f1256))))) (q (q (q (q (w 0x32242f983c680fb 0x343403e408f82aa 0x1bf436386d50002 0x2d4c2d040018192) (w 0xbbc34880570d52 0x1ad4000810f0c8a 0x1bf406486cf0d1e 0x1bcc04740019806)) (q (w 0x1f636386bf0d9e 0x15c0b6804d14ad 0x1bf4661807d165a 0x1362c284cf0192) (w 0x1bac5b58ce50b21 0x20d42c28c9f05fa 0x324427804d0232 0x9400a84cf00a2))) (q (q (w 0x146661807c809b 0x2e7c000858500c6 0x244026811d05c2 0x5401284cf0192) (w 0x161437e8050809b 0x26004884a80a3 0x244000806300a1 0x24005811d173e)) (q (w 0x9400a804d00e6 0x12c02a88388003 0x1a42004c8bb007e 0x16146c680630852) (w 0x243d8404b83da 0x2bd42d2824a809b 0x2d0c2148b0f086a 0x1fc02681ed15ca)))) (q (q (q (w 0x1b3c02587b0809b 0x13408e82e115e6 0x22ec03f803f0012 0x9400a802b0002) (w 0x2600188588003 0x2408e804501e5 0x73c0d2806a802b 0x21cc296876509d6)) (q (w 0x9543d38cb71092 0x11408a80150006 0xac0008009023a 0xc5c3304001804a) (w 0x2122004c5f50406 0xc3d340158006 0xc52387868057 0x29400f403f8002))) (q (q (w 0x18ac296811f087e 0xd3c01f404b8d02 0xaec16c804b0ece 0x1dd411a84eb025e) (w 0x1dea01fc001004a 0x1e14000803f00f2 0x1e1a01fc0010ef2 0x43b38003142a)) (q (w 0xd641e88028809b 0x23445a6877080a3 0x5842d3809f1416 0x1e1c1ac89f507a2) (w 0x943ba84eb0006 0x1d0a02ac0010ef2 0x14c4373833d1736 0x12cc4468a5305f6)))))) (q (q (q (q (q (w 0x12bc296836f01be 0x13ac02a877f0bd2 0x1e1c01287750f02 0x13401f87790006) (w 0x179c53d404d8002 0x1dec3b8821d0b5a 0xd640018787009a 0x43ba877907a2)) (q (w 0x16c455e4055804a 0x1541bc89ad03fe 0x943ba835907a2 0x1e1c026877b0a86) (w 0x15600087790006 0x150c02a888d0efd 0xc3c3804d0ef6 0x45b28001007e))) (q (q (w 0xcb44e98742807f 0x1dd4275803f02a6 0x40018787004a 0x1e1425586810efa) (w 0x13601280010eea 0xdec3a185310679 0x54c296836f17fa 0xc3c3803f03da)) (q (w 0x40128775009a 0x15dc000877b0efa 0x600080790002 0x101a012c0670551) (w 0x1ba01fc3cf0926 0x841ea821f0c22 0x4cc1ef848b0256 0x2cc4a98c2703fe)))) (q (q (q (w 0x94432404d8002 0x2cc21840558002 0x12c3c84057861e 0x204c1ce82930286) (w 0x15c27688111032 0x3352025c0010332 0x7c0528651068a 0xa409983d71906)) (q (w 0xc3c276804b184e 0xc4328404b8002 0x18ac234801f014a 0xc3c276804b172a) (w 0xfec3d240318002 0xd740b2801f18a2 0x57c18e82431906 0x13b4193822d043a))) (q (q (w 0xd64040404b8002 0x4e467940578166 0x1e2442b81470372 0x20841b48953184e) (w 0xc443d803d0096 0x314401c403180aa 0xc4025c09906de 0x1a4c38880888063)) (q (w 0x6e4550814719e6 0x20f402c839d07da 0xa43c483b507a2 0x21b41b48953184e) (w 0x66440b8069061e 0x21c4434800110d6 0x249a014c0550062 0xc9c09e86a5014e))))) (q (q (q (q (w 0x52c00040318002 0xba458e87a280b3 0x7946af824880c7 0x152402c817b00c6) (w 0xc4425817f0aa2 0x1e640e680e31076 0x2184193821d142a 0x16600082a910ba)) (q (w 0xd640e6803f0099 0x231c41d87990166 0x16440a8037142a 0x415486150cba) (w 0xde014885f0092 0x15a01fc1990001 0x2e6c5f5404993ea 0x1bcc027874f000a))) (q (q (w 0x45c1f98c4f0dea 0x11cc0f283b11296 0x18c05383fb025a 0x15442a483710af6) (w 0x20444c3817f0a62 0x1e440e6852d1026 0x3242768819142a 0x1240148615007e)) (q (w 0x1600080370096 0xa400280c902d1 0x10ac4f98d4e800b 0x14c00f810719ba) (w 0x51c06881091906 0x1e2445b87650266 0x14b45358c3713aa 0x2264140802b039a)))) (q (q (q (w 0x5402284ed10b2 0xfc08980010092 0x1403080030132 0x205a002c0370052) (w 0xdc014803f02d2 0x14034886b10da 0x73434e8294800b 0x322a014c4cf0002)) (q (w 0x133c0ca80050006 0xb41804037800a 0xb6000816705fe 0xc039800d04a9) (w 0x4fa01fc597006e 0x1162cb80031116 0xdc01f805100d9 0x44a022c0450b2e))) (q (q (w 0x1b41148bc7001a 0xdc022803f099e 0x106201bc0010b2e 0x6540428cad061a) (w 0xfe01b801909ba 0x11601b801909b9 0x26b4333889d0c19 0x294a024c3690a76)) (q (w 0x193c42b8bd509a2 0x122c0838c29052a 0xda41758c270266 0xa400083e3118a) (w 0x2c65680490552 0x11401f8037032a 0x1cc00680448053 0x1144ee8838807f))))))) (q (q (q (q (q (q (w 0x1260058037032a 0x12e0718a150529 0xa401f82a90092 0x32014c0450002) (w 0xa4433803f90c2 0x20ba022c0370032 0x192c58986cb006a 0x37c02f863d0c7e)) (q (w 0x21942f488af17aa 0x21840008045004a 0x217c17581e90106 0x6443383690f12) (w 0xa44258899006e 0x13043818a1e8093 0x22bc373863f0586 0x223417d8a530966))) (q (q (w 0x21844258a1506de 0x21942f480df0092 0x217c0008045004a 0xdc00c802910ce) (w 0x940258084804b 0xa4433804510b6 0x12465680370032 0x133c06b40198002)) (q (w 0x267a014c019004b 0x44017812303ca 0x51c64f82350d22 0xe2c01e82bb03fe) (w 0x270c4ea83110f12 0x4059836700ea 0x22141758ba31116 0x216408980370006)))) (q (q (q (w 0x6403680030052 0x1e5c3278856808b 0x1a44135887a8093 0x3840838833193e) (w 0xbac00081cd0c9e 0x18ac68a834a8097 0x12c0078681046a 0x1a043158c96801f)) (q (w 0x2132016c02d10ae 0x358c00840498092 0x3a008c871046a 0xcd40f280110c26) (w 0x17c25785e70092 0x41f184ef0166 0x7a40418a150192 0x133c022800505d6))) (q (q (w 0x7fc09983690f12 0x64613814712a6 0x18fc2cd8c16801f 0xbc01384cb07de) (w 0x4664f82fd0d22 0x13b40e684af0059 0xbac0008797109a 0x1a440dc883e804f)) (q (w 0x254c5dd8c9f0022 0x51c19a83690f12 0xbac0f480c9184e 0x9c00c84cf000a) (w 0x146138a15001e 0xda43c484cf008a 0x10fc049400f8032 0x208438c862b0b06))))) (q (q (q (q (w 0x11cc2604011902e 0x37c29886e70af6 0x223452982fb0966 0x14b40e680110bd2) (w 0x1450a836f0f22 0x205c27684cf0192 0x11400780010032 0x28940518582801f)) (q (w 0x18413586908023 0x3840838833193e 0x44c17580031116 0x42013c001039a) (w 0x1bf2008cb950c56 0x3a408486cb020e 0x30dc25982810eca 0x4cc0a38027002a))) (q (q (w 0x222c1b383110f12 0xf400282eb1746 0xac29681cd0022 0x44c00188591132) (w 0x114034800109da 0x3e00c84cf001e 0x2cc0c7812b029d 0x9e0af832709de)) (q (w 0xb4c1a280a50f49 0x15c4080892b106a 0x2cc07e815f0f36 0x3c013802909de) (w 0xa650a80010032 0xefa016c06d0031 0x7340c7802f8792 0xdc2678031003a)))) (q (q (q (w 0x4007815f064e 0x76014802d0032 0x57c193802f012d 0xbe00c8001001e) (w 0x3c0af83270791 0xe0a01bc0190002 0x90c0828321042e 0x92426f8868808b)) (q (w 0x295c17e80868097 0x7fc434858517da 0x1143b980230096 0x24ac1c582bb006e) (w 0x57c193802f0302 0x1400783070452 0xdbc42684cf118e 0xa4016800109da))) (q (q (w 0x1600c8003003a 0xc04d81850089 0x4007815f064e 0x1600e80050032) (w 0xd140528c0f0695 0x320c1b78a150716 0x4007801902be 0xa40168005096e)) (q (w 0x1d1416987a4803b 0x3e400e8a151256 0x4007815f064e 0xb400284b70032) (w 0x1425b84ed0052 0xa401680190002 0x13b40e68030800b 0x4013802d00d2)))))) (q (q (q (q (q (w 0x760078019099e 0x1400e80650055 0x4007815f064e 0x22ec3cf40058032) (w 0x204a007c0050f22 0x3e00785c518fa 0x4b4009c01309cd 0x8ac000818f0256)) (q (w 0x362007c00f000a 0x221444581131842 0x63c0838003001e 0x234400080050456) (w 0x222c08d8112801f 0x8401180d70033 0x4007815902ba 0x3e0028003099e))) (q (q (w 0x221408984250ec9 0x2740108747004a 0x3c03880af0152 0x3e00280030002) (w 0x213436580351561 0x814094834710d2 0x20c4a986ad06d2 0x3c40b806910da)) (q (w 0x94062400f800a 0x3e00784cf003b 0x132c20581b3018d 0x2ac425e83810df2) (w 0x1c54119803501ce 0xd1c0d786cb109a 0xda450a82050252 0x20c4a986ad1176)))) (q (q (q (w 0x205c034886d05d6 0x5e2012c005099e 0x3c277808d08c6 0x3e0018001004a) (w 0x3c26783070159 0x2ff409d8758804b 0x3c0af836f096e 0x9e01280050002)) (q (w 0x282c0cd83d7003d 0x254272813101f6 0xc1c001818b0d9a 0x40e5815f0086) (w 0x1466788688053 0xa4083802d909a 0xdbc25b8bfd0eb2 0x9c41e8005001e))) (q (q (w 0xaf41f44025804a 0x33bc43c4027800a 0xd3454b897d0ada 0xb341c7839106c2) (w 0x5e442c80ed0eca 0x8a4000815f000a 0xc43984cf060e 0xa6001887300ee)) (q (w 0x4ac096801302f1 0xc439800102be 0x10412d40138052 0x4c015834f10b2) (w 0xc4398029020e 0x72009c00f004a 0x4c267800109de 0x7401688c6803b))))) (q (q (q (q (w 0x9626780010026 0x1ec11c828310d1 0xbc441a869105fa 0x133c06283070452) (w 0x21340918111000a 0x231c277800f004a 0x4009801d099e 0x2bcc0138828801f)) (q (w 0x274c07f4013800a 0x640028001184e 0x4cc0ac80210046 0x14115818d17b6) (w 0x7340d184ed0006 0x1d6a00cc001001e 0x1ca42ec87b513a6 0xe400481ab035e))) (q (q (w 0x1457981a30aca 0x26aa004c5310856 0xed4004830106de 0x17c42988a0b0e8e) (w 0x3b404e83df1446 0xc1c11481670202 0x640af818b099e 0x400781cd09da)) (q (w 0x3440b1801e8013 0x7600081cd09da 0xcc00e83370169 0x193c52840238a5a) (w 0x1400082fd047a 0x193c5288390804b 0x62c03880ed004a 0x57c00281cd09da)))) (q (q (q (w 0x2400780190002 0x141a280228013 0x13b40af818b1906 0x1d6a011c001039a) (w 0x96002875501d6 0x3d400e86550659 0x27941c48c57004a 0x57c2768c8306de)) (q (w 0x2401180270002 0x3c29680050032 0x1469e80608013 0x13b40af818b00e2) (w 0x741688001039a 0x141a2852d0022 0x57c64185650006 0x4600081cd09da))) (q (q (w 0x1407689e50ec9 0x40af80110006 0x8e00780190012 0x741f786570895) (w 0xd6c05e8309076a 0x8b42f8801f1416 0x2b3402186cd012a 0x8c00a89e50eca)) (q (w 0xc00281670022 0x62c0388c83060e 0x734276801902be 0x260048001001e) (w 0x1ea43408a511255 0x1742a980118036 0x13b41158191012a 0xd140ae8141039a)))))))) (q (q (q (q (q (w 0x11c26780c90026 0x4ac09680050042 0x3c00481070002 0x57464180108033) (w 0xd140e6814109da 0x41c26780c90026 0x4ac0968021008e 0x932008c0050002)) (q (w 0x6dc06581a104ce 0x3d405e80e500b6 0x14ac3d486810022 0x123c64181830036) (w 0x32400983450032 0x73427684cf000a 0x3c0a08047020e 0x4ac096802102ba))) (q (q (w 0x1d92008c0010012 0x44c0c88c2f012a 0x13b400180050456 0x840ae800f039a) (w 0x4004812b025a 0x279400240138022 0x5466780608033 0x42768005029a)) (q (w 0xc00888590026 0x4ac096800f020e 0x632004c0010012 0x46c2b881eb1a76) (w 0x28541b7879117fa 0x1e42008c0050002 0x28541b780111576 0x4600280c90456)))) (q (q (q (w 0x282c1da897b0f39 0x28404a87950042 0x62c694879700e2 0x4e00084ed02be) (w 0x1e9412984a30f3d 0x5c06780a50076 0x320c07a86130202 0x1e7200ac00109da)) (q (w 0x5e3ca8797199e 0x4c083815f002a 0xdbc5fe85710e8a 0x560028a150002) (w 0x400280af002d 0x95c00a4017820e 0x15c43a28013002e 0x1450a836f17fa))) (q (q (w 0x427680090022 0x2162008c4cf001e 0xf2009c0031172 0x96c4e2850f034a) (w 0x643b281d110b2 0x44015834f0026 0x3c2768003000a 0xaa2004c0090002)) (q (w 0x2402a400d801a 0xaa401f808a801f 0x24ac04540118012 0x15940078005059e) (w 0x32007c0090022 0x214c00188590012 0x122006c00f0016 0x21640008839142a))))) (q (q (w 0x3c00585650006 0x322c4ee81948003 0xc42c80090002 0x342b2800f0016) (w 0xc49588588003 0x4167800f0016 0x7000a 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h16 h28 h32 h33 h44 h52 h58 h59 h62 h64 h79 h122 h126 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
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
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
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
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2510315 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4041 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,Z941,Z1866,Z2838⟩,⟨⟨Z156,Z4149,Z156,Z156⟩,(R u21 Z1083 21),Z2025,(R u126 Z3304 126)⟩,⟨(R u65 Z437 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3670⟩,⟨Z604,(R (R Z1600 u79 79) u96 96),Z2486,Z3934⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4061,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z980,(R u101 Z1895 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z178,(R u21 Z1141 21),Z2049,Z3382⟩,⟨Z478,(R (R Z1390 u89 89) u123 123),(R Z2354 u62 62),Z3811⟩,⟨(R (R Z670 u69 69) u79 79),Z1728,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3955⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4107,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1022,(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨(R Z296 u69 69),(R u32 Z1190 32),(R u57 Z2080 57),Z3501⟩,⟨Z520,(R u85 Z1481 85),(R u15 Z2391 15),Z3872⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1775,(R (R Z2697 u114 114) u124 124),Z3998⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4127,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z399,Z1224,(R (R Z2217 u105 105) u123 123),Z3603⟩,⟨Z554,(R u32 (R u15 Z1556 15) 32),(R Z2430 u79 79),Z3913⟩,⟨(R u85 (R u65 Z862 65) 85),Z1817,Z2795,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4045 u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,Z946,Z1870,Z2849⟩,⟨⟨Z160,Z4155,Z160,Z160⟩,(R u85 Z1104 85),Z2030,Z3319⟩,⟨Z460,Z1353,(R Z2299 u173 173),Z3696⟩,⟨Z612,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2547,Z3941⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,Z988,(R u101 (R Z1904 u69 69) 101),Z2888⟩,⟨Z182,(R Z1154 u151 151),Z2053,Z3417⟩,⟨Z484,(R (R (R Z1442 u90 90) u96 96) u124 124),(R u126 Z2369 126),Z3817⟩,⟨Z681,(R Z1734 u33 33),(R (R Z2641 u113 113) u123 123),Z3981⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4113,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1036,(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z323 u5 5),(R u32 Z1196 32),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3519⟩,⟨(R u15 Z525 15),(R u32 Z1503 32),(R u15 Z2398 15),Z3899⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),(R Z1788 u33 33),(R u37 (R u21 Z2716 21) 37),(R Z4002 u114 114)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4133 u114 114),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1064 85),(R u101 Z1995 101),(R (R Z3237 u59 59) u191 191)⟩,⟨Z403,(R Z1232 u96 96),(R (R Z2222 u105 105) u123 123),Z3635⟩,⟨Z567,(R u32 Z1560 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3920⟩,⟨Z896,Z1825,Z2811,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4053,(R u65 Z21 65),(R u65 Z21 65)⟩,Z957,(R u37 Z1880 37),Z2856⟩,⟨Z164,(R u85 Z1111 85),Z2035,Z3325⟩,⟨Z469,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2330,Z3746⟩,⟨Z616,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3945⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4093,(R u1 Z45 1),(R u1 Z45 1)⟩,Z995,(R u37 Z1908 37),Z2906⟩,⟨Z186,(R u85 Z1167 85),Z2057,Z3447⟩,⟨(R (R Z510 u90 90) u106 106),(R u21 Z1449 21),Z2382,Z3824⟩,⟨Z700,(R (R Z1759 u106 106) u114 114),(R Z2645 u123 123),Z3985⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4117 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1040,(R u37 Z1960 37),(R Z3129 u62 62)⟩,⟨Z353,Z1201,Z2188,Z3525⟩,⟨(R u15 Z531 15),(R u32 Z1514 32),(R u15 Z2402 15),Z3905⟩,⟨Z821,Z1799,(R u101 (R u85 Z2742 85) 101),Z4007⟩⟩,⟨⟨⟨Z141,Z4137,Z141,Z141⟩,(R u85 Z1069 85),Z2009,Z3257⟩,⟨(R u1 Z408 1),(R u57 Z1248 57),Z2267,Z3645⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u15 Z1565 15),Z2470,Z3924⟩,⟨Z901,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2815,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4057 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,(R u101 Z1890 101),Z2863⟩,⟨Z174,(R u21 Z1131 21),Z2045,Z3352⟩,⟨Z473,Z1373,Z2342,Z3765⟩,⟨Z650,Z1723,Z2610,Z3951⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4103 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1913 37),Z2910⟩,⟨Z284,(R u85 Z1171 85),(R u57 Z2067 57),Z3491⟩,⟨Z516,(R u21 Z1458 21),Z2387,Z3866⟩,⟨Z723,Z1771,Z2683,Z3994⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4123 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1050 21),(R u37 Z1970 37),(R u126 (R u122 Z3201 122) 126)⟩,⟨(R (R Z378 u16 16) u136 136),Z1215,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3560⟩,⟨Z542,(R u126 Z1546 126),Z2414,Z3909⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,(R Z2777 u62 62),Z4015⟩⟩,⟨⟨⟨Z150,(R Z4143 u114 114),Z150,Z150⟩,(R u21 Z1077 21),Z2019,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u1 Z420 1),Z1294,(R (R Z2275 u106 106) u124 124),Z3663⟩,⟨Z599,(R u15 Z1572 15),Z2482,Z3930⟩,⟨Z908,Z1851,Z2829,(R Z4037 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4042 u90 90) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,Z943,Z1867,Z2839⟩,⟨⟨Z157,Z4150,Z157,Z157⟩,(R u21 Z1085 21),Z2027,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u65 Z443 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2285 37),Z3689⟩,⟨Z605,(R (R Z1603 u79 79) u96 96),Z2487,Z3935⟩⟩,⟨⟨⟨Z35,Z4064,Z35,Z35⟩,Z982,(R u101 Z1896 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z179,(R u21 Z1142 21),Z2050,Z3385⟩,⟨Z479,(R (R Z1391 u89 89) u123 123),(R u126 Z2358 126),Z3813⟩,⟨Z671,Z1729,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3956⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4108,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1024,(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨(R u15 Z305 15),(R u32 Z1191 32),Z2124,Z3505⟩,⟨Z521,(R u85 Z1487 85),(R u15 Z2392 15),Z3895⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z1782,(R (R Z2699 u114 114) u124 124),Z3999⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4128,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z400,Z1227,(R Z2218 u105 105),Z3613⟩,⟨Z558,(R u32 Z1557 32),(R Z2432 u79 79),Z3914⟩,⟨(R u85 (R u65 Z868 65) 85),Z1818,(R u126 Z2799 126),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4046 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,Z954,(R u37 Z1873 37),Z2850⟩,⟨⟨Z161,Z4160,Z161,Z161⟩,(R u85 Z1107 85),Z2031,Z3321⟩,⟨Z462,Z1355,(R u101 Z2304 101),Z3742⟩,⟨Z613,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2551,Z3942⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4086,(R u1 Z40 1),(R u1 Z40 1)⟩,Z989,Z1905,Z2897⟩,⟨Z183,(R u85 Z1157 85),Z2054,Z3425⟩,⟨Z486,(R (R (R Z1443 u90 90) u96 96) u124 124),Z2370,Z3820⟩,⟨Z688,(R Z1735 u33 33),(R (R Z2642 u113 113) u123 123),Z3982⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4114 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1037,Z1957,(R u57 Z3117 57)⟩,⟨Z332,(R u32 Z1197 32),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3521⟩,⟨Z528,Z1506,Z2399,Z3900⟩,⟨Z814,(R Z1791 u33 33),(R u37 (R u21 Z2719 21) 37),Z4003⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1065 85),(R u101 Z1996 101),Z3245⟩,⟨Z404,(R u57 Z1239 57),Z2254,Z3639⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u32 (R u15 Z1561 15) 32),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3921⟩,⟨Z897,Z1831,Z2812,(R Z4026 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4054 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,Z959,(R u37 Z1885 37),Z2858⟩,⟨Z165,(R u85 Z1112 85),Z2042,Z3327⟩,⟨Z470,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2333,Z3747⟩,⟨Z617,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3948⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4094,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1001,(R u37 Z1910 37),Z2907⟩,⟨Z187,(R u85 Z1168 85),Z2058,Z3449⟩,⟨Z512,(R u21 Z1452 21),Z2383,Z3825⟩,⟨Z702,(R (R Z1763 u106 106) u114 114),(R (R Z2646 u113 113) u123 123),Z3986⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4118 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1041,(R u37 Z1961 37),(R u126 (R u122 Z3196 122) 126)⟩,⟨Z363,(R u32 Z1202 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3545⟩,⟨Z532,Z1517,Z2409,Z3906⟩,⟨(R (R Z824 u79 79) u96 96),Z1800,Z2753,Z4008⟩⟩,⟨⟨⟨Z146,Z4140,Z146,Z146⟩,(R u85 Z1073 85),Z2011,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u1 Z411 1),(R u57 Z1251 57),(R (R Z2270 u106 106) u124 124),Z3649⟩,⟨Z592,Z1566,Z2472,Z3927⟩,⟨Z903,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2823,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4058,(R u65 Z27 65),(R u65 Z27 65)⟩,Z970,(R u101 Z1891 101),Z2869⟩,⟨Z175,(R u21 Z1132 21),Z2046,Z3353⟩,⟨Z474,Z1384,Z2344,Z3773⟩,⟨Z651,Z1724,Z2613,Z3952⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4104,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1914 37),Z2911⟩,⟨Z287,Z1182,(R u57 Z2070 57),Z3495⟩,⟨(R u15 Z517 15),(R u21 Z1462 21),Z2388,Z3868⟩,⟨(R u15 Z736 15),Z1772,Z2692,(R Z3995 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4124,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1052 21),(R u37 Z1971 37),(R u126 (R Z3208 u125 125) 126)⟩,⟨(R (R Z379 u16 16) u136 136),Z1218,Z2201,Z3598⟩,⟨Z546,(R (R Z1547 u90 90) u96 96),Z2416,(R Z3910 u114 114)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,(R Z2778 u62 62),Z4016⟩⟩,⟨⟨⟨Z151,(R Z4144 u114 114),Z151,Z151⟩,(R u21 Z1078 21),Z2020,(R u126 Z3292 126)⟩,⟨(R u1 Z421 1),Z1296,Z2276,Z3665⟩,⟨Z600,(R u15 Z1573 15),Z2483,Z3931⟩,⟨Z921,Z1852,Z2830,(R Z4038 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4043 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,Z944,Z1868,Z2840⟩,⟨⟨Z158,Z4153,Z158,Z158⟩,(R Z1102 u150 150),Z2028,Z3317⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3690⟩,⟨Z606,(R u32 Z1608 32),(R u57 Z2490 57),Z3936⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4080,(R u1 Z37 1),(R u1 Z37 1)⟩,Z983,(R u101 Z1898 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z180,(R u21 Z1143 21),Z2051,Z3388⟩,⟨Z480,(R (R Z1393 u89 89) u123 123),Z2359,Z3814⟩,⟨Z677,Z1730,Z2626,Z3957⟩⟩,⟨⟨⟨Z87,Z4109,Z87,Z87⟩,Z1030,(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨(R u15 Z308 15),(R u32 Z1193 32),Z2135,Z3506⟩,⟨Z522,Z1500,Z2394,Z3896⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),Z1785,Z2700,Z4000⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4129,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1061 85),(R u101 Z1987 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z401,(R Z1229 u96 96),(R (R Z2219 u105 105) u123 123),Z3632⟩,⟨(R Z559 u79 79),(R u32 Z1558 32),Z2435,Z3917⟩,⟨Z883,Z1819,(R Z2802 u114 114),(R Z4023 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z4049 u90 90),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z955,(R u37 Z1876 37),Z2852⟩,⟨⟨Z162,Z4161,Z162,Z162⟩,(R u85 Z1108 85),Z2033,Z3322⟩,⟨Z463,Z1358,(R (R Z2325 u105 105) u125 125),Z3743⟩,⟨Z614,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2560,Z3943⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4088 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,Z990,(R u37 Z1906 37),Z2903⟩,⟨Z184,(R u85 Z1158 85),Z2055,Z3445⟩,⟨Z496,(R (R (R Z1446 u90 90) u96 96) u124 124),(R u126 Z2371 126),Z3821⟩,⟨Z690,(R Z1737 u33 33),(R Z2643 u113 113),(R Z3983 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4115 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1038,Z1958,(R u57 Z3118 57)⟩,⟨Z333,(R u32 Z1199 32),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3522⟩,⟨(R u15 Z529 15),(R u32 Z1511 32),(R u15 Z2400 15),(R Z3901 u90 90)⟩,⟨Z816,Z1796,(R u37 (R u21 Z2720 21) 37),Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4135,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u101 Z1998 101),Z3246⟩,⟨Z405,(R u57 Z1242 57),Z2256,Z3641⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u32 Z1562 32),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3922⟩,⟨Z898,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2813,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4055,(R u65 Z23 65),(R u65 Z23 65)⟩,Z962,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2859⟩,⟨Z172,Z1128,Z2043,Z3328⟩,⟨Z471,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2336,Z3749⟩,⟨Z618,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3949⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4096,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1010 u28 28) u148 148),(R u37 Z1911 37),Z2908⟩,⟨Z190,(R u85 Z1169 85),Z2059,Z3488⟩,⟨(R u15 Z513 15),(R u21 Z1455 21),Z2385,Z3854⟩,⟨Z719,Z1765,Z2679,Z3992⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4119 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1044 21),(R u37 Z1962 37),(R u126 (R u122 Z3197 122) 126)⟩,⟨(R (R Z374 u16 16) u136 136),Z1205,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3546⟩,⟨Z536,(R Z1525 u62 62),Z2411,(R Z3907 u106 106)⟩,⟨(R (R Z827 u79 79) u96 96),Z1801,Z2765,Z4009⟩⟩,⟨⟨⟨Z148,(R Z4141 u114 114),Z148,Z148⟩,(R u85 (R Z1075 u69 69) 85),Z2016,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u1 Z414 1),Z1256,(R (R Z2272 u106 106) u124 124),Z3651⟩,⟨Z594,(R u15 Z1570 15),Z2475,Z3928⟩,⟨Z904,Z1845,Z2824,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,Z971,(R u101 Z1892 101),Z2875⟩,⟨Z176,(R u21 Z1133 21),Z2047,Z3359⟩,⟨Z475,(R Z1388 u89 89),Z2347,Z3774⟩,⟨Z654,Z1726,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3953 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4105,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨Z288,(R u32 Z1187 32),(R u57 Z2074 57),Z3496⟩,⟨(R u15 Z518 15),(R Z1470 u157 157),(R u15 Z2389 15),Z3870⟩,⟨(R u15 Z741 15),Z1773,(R (R Z2694 u114 114) u124 124),(R Z3996 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4125 u114 114),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1053 21),(R u37 Z1972 37),Z3211⟩,⟨Z384,Z1220,Z2203,Z3599⟩,⟨Z547,Z1553,Z2420,Z3911⟩,⟨(R u21 (R u1 Z847 1) 21),Z1813,(R u126 Z2793 126),(R Z4017 u90 90)⟩⟩,⟨⟨⟨Z152,(R Z4147 u114 114),Z152,Z152⟩,(R u21 Z1080 21),Z2022,(R u126 Z3293 126)⟩,⟨(R Z429 u137 137),Z1305,(R u37 Z2278 37),Z3666⟩,⟨Z602,Z1592,Z2484,(R Z3932 u114 114)⟩,⟨(R (R Z934 u90 90) u114 114),Z1861,Z2832,(R (R Z4039 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4044 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,Z945,Z1869,Z2841⟩,⟨⟨Z159,Z4154,Z159,Z159⟩,(R u85 Z1103 85),Z2029,Z3318⟩,⟨Z459,Z1341,(R u37 Z2290 37),Z3694⟩,⟨Z609,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R Z2511 u33 33),Z3939⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4082 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,Z985,(R u101 Z1901 101),Z2886⟩,⟨Z181,(R u21 Z1144 21),Z2052,Z3412⟩,⟨Z481,Z1428,(R u126 Z2365 126),Z3816⟩,⟨Z678,Z1732,Z2639,Z3960⟩⟩,⟨⟨⟨Z88,Z4110,Z88,Z88⟩,Z1033,(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨(R u15 Z317 15),Z1194,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3517⟩,⟨(R u15 Z524 15),(R u32 Z1501 32),(R u15 Z2395 15),Z3898⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R Z1787 u33 33),(R u37 (R u21 Z2710 21) 37),(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1062 85),(R u101 Z1988 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z402,(R Z1230 u96 96),(R (R Z2220 u105 105) u123 123),Z3633⟩,⟨Z565,(R u32 (R u15 Z1559 15) 32),Z2437,Z3918⟩,⟨Z894,Z1822,Z2806,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4052,(R u65 Z19 65),(R u65 Z19 65)⟩,Z956,(R u37 Z1879 37),Z2855⟩,⟨⟨Z163,Z4164,Z163,Z163⟩,(R u85 Z1109 85),Z2034,Z3323⟩,⟨Z466,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2329,Z3745⟩,⟨Z615,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3944 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4090,(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,(R u37 Z1907 37),Z2905⟩,⟨Z185,(R u85 Z1159 85),Z2056,Z3446⟩,⟨(R (R Z509 u90 90) u106 106),Z1447,(R u126 Z2375 126),Z3823⟩,⟨Z698,Z1751,(R (R Z2644 u113 113) u123 123),(R Z3984 u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4116 u106 106) u114 114),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1039,(R u37 Z1959 37),(R u57 Z3124 57)⟩,⟨(R (R Z352 u69 69) u79 79),(R u32 Z1200 32),Z2170,Z3524⟩,⟨(R u15 Z530 15),(R u32 Z1512 32),(R u15 Z2401 15),Z3902⟩,⟨Z818,Z1797,(R u101 (R u85 Z2736 85) 101),Z4005⟩⟩,⟨⟨⟨Z139,Z4136,Z139,Z139⟩,(R u85 Z1068 85),(R u101 Z2000 101),Z3247⟩,⟨Z406,(R u57 Z1245 57),Z2258,Z3644⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u32 (R u15 Z1563 15) 32),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R Z3923 u90 90)⟩,⟨Z899,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2814,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,(R u101 Z1889 101),Z2862⟩,⟨Z173,(R u21 Z1130 21),Z2044,Z3351⟩,⟨Z472,Z1372,Z2340,Z3756⟩,⟨(R Z643 u5 5),Z1712,Z2594,(R Z3950 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4102,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1912 37),Z2909⟩,⟨(R Z272 u5 5),(R u85 Z1170 85),Z2060,Z3489⟩,⟨Z515,(R u21 Z1456 21),(R u15 Z2386 15),Z3865⟩,⟨Z721,Z1770,Z2680,Z3993⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4120 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1045 21),(R u37 Z1969 37),(R u126 Z3199 126)⟩,⟨(R (R Z375 u16 16) u136 136),Z1214,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3559⟩,⟨Z541,(R u126 Z1536 126),Z2413,Z3908⟩,⟨(R (R Z828 u79 79) u96 96),Z1808,Z2766,Z4010⟩⟩,⟨⟨⟨Z149,(R Z4142 u114 114),Z149,Z149⟩,Z1076,Z2017,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u1 Z415 1),Z1293,(R (R Z2273 u106 106) u124 124),Z3661⟩,⟨Z595,Z1571,Z2476,(R Z3929 u106 106)⟩,⟨Z906,Z1850,Z2826,(R Z4034 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,(R u101 Z1894 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z177,(R u21 Z1140 21),Z2048,Z3378⟩,⟨Z477,(R (R Z1389 u89 89) u123 123),(R Z2353 u62 62),Z3810⟩,⟨(R (R Z665 u69 69) u79 79),Z1727,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3954⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4106 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1021,(R u101 Z1933 101),(R u57 Z2924 57)⟩,⟨Z291,Z1188,(R u57 Z2076 57),Z3500⟩,⟨(R u15 Z519 15),(R u85 Z1475 85),Z2390,Z3871⟩,⟨(R u15 Z743 15),Z1774,(R (R Z2695 u114 114) u124 124),Z3997⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4126,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1057 21),(R u37 Z1974 37),Z3231⟩,⟨Z395,Z1221,Z2214,Z3602⟩,⟨Z548,(R u32 Z1554 32),Z2425,Z3912⟩,⟨(R u21 (R u1 Z849 1) 21),Z1814,(R u126 Z2794 126),Z4018⟩⟩,⟨⟨⟨Z155,Z4148,Z155,Z155⟩,(R u21 Z1081 21),Z2023,Z3298⟩,⟨(R u65 Z434 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3668⟩,⟨Z603,Z1597,Z2485,Z3933⟩,⟨Z936,Z1865,Z2837,(R Z4040 u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
