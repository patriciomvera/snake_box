import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2692188 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14227955796) (lf 155653) (lf 155653)) (lf 16040468655) (lf 1540278906820018198) (lf 3211529)) (node (lf 95118293082253) (lf 68723570860085) (lf 123710025195735) (lf 3424597)) (node (lf 101165137297544) (lf 5839052807) (lf 1925347) (lf 85771570872336)) (node (lf 125905692565637) (lf 100949364644900102929432590) (lf 1859763) (lf 15302156388))) (node (node (node (lf 2483200005) (lf 16644833376) (lf 2483200005) (lf 2483200005)) (lf 132503030849681) (lf 14967070875) (lf 3522857)) (node (lf 1812127763) (lf 139100905906333) (lf 140752589668572) (lf 3408225)) (node (lf 1286173) (lf 1477220814650114056) (lf 132507057627309) (lf 10469228572)) (node (lf 1384489) (lf 101553310987325458780586000) (lf 1007707) (lf 125355600674856))) (node (node (lf 4764917767) (lf 1482805) (lf 68725718556701) (lf 3522871)) (node (lf 10182836931262867980292) (lf 1859779) (lf 128108474179749) (lf 3309933)) (node (lf 6509813789) (lf 1794253) (lf 1974385) (lf 138548935098396)) (node (lf 483373) (lf 132506252353681) (lf 1153060609606910140) (lf 16644472884))) (node (node (lf 9731907719) (lf 20804157478) (lf 139103053717661) (lf 3375433)) (node (lf 117110136348821) (lf 125907571875973) (lf 136904835899593) (lf 3187075)) (node (lf 1859747) (lf 15906513101) (lf 9445818463007429755056) (lf 16912449566)) (node (lf 7315234853) (lf 51132995510293) (lf 1157563659344281824) (lf 2031683)))) (node (node (node (node (lf 1335429) (lf 138552693194836) (lf 1335429) (lf 1335429)) (lf 3288719401) (lf 999917328870719638) (lf 3277079)) (node (lf 918828892453707908) (lf 4094009373) (lf 123160269340878) (lf 3359063)) (node (lf 12349259912) (lf 118210990497927) (lf 62129722662989) (lf 98965710602256)) (node (lf 1368103) (lf 16040714439) (lf 141303956300009) (lf 16107462768))) (node (node (node (lf 11074084997) (lf 131956697071716) (lf 11074084997) (lf 11074084997)) (lf 797232803100295312) (lf 53332555817045) (lf 3326251)) (node (lf 10403111059) (lf 1564858) (lf 1859683) (lf 3391845)) (node (lf 4093878293) (lf 128106595147913) (lf 9298240007368015970476) (lf 98966515908636)) (node (lf 1333088032240467976) (lf 132505178595529) (lf 16980598971) (lf 16644374568))) (node (node (lf 11208302727) (lf 33538661720085) (lf 123709890977949) (lf 3350935)) (node (lf 14295408787) (lf 55531042054213) (lf 1044961022799544484) (lf 3408241)) (node (lf 237585) (lf 1925327) (lf 1657386792662171696) (lf 12080021534)) (node (lf 1532077) (lf 6107603027) (lf 210014909087838) (lf 14227767363))) (node (node (lf 110512261111943) (lf 170427658059798) (lf 53332690034775) (lf 3490121)) (node (lf 2080563219) (lf 7822338331541218279556) (lf 136905372803241) (lf 3416479)) (node (lf 29139809902597) (lf 14832738445) (lf 811091) (lf 12080930868)) (node (lf 11879686285) (lf 12544200348022960848916) (lf 3227907) (lf 116561655005256)))) (node (node (node (node (lf 1597575) (lf 15772336214) (lf 1597575) (lf 1597575)) (lf 3288703017) (lf 6376104027) (lf 3178789)) (node (lf 3288473609) (lf 68723570810925) (lf 6510321745) (lf 3490135)) (node (lf 50029859676187) (lf 1646665) (lf 68726792429645) (lf 116557896908816)) (node (lf 335911) (lf 53331750412361) (lf 1153058410315186360) (lf 16912769148))) (node (node (node (lf 11074183301) (lf 16108052592) (lf 11074183301) (lf 11074183301)) (lf 434227) (lf 68725718605853) (lf 3473717)) (node (lf 1220629) (lf 1597507) (lf 55531981545509) (lf 3539301)) (node (lf 121508719730843) (lf 1044945627757707400) (lf 7584211023) (lf 116558702215196)) (node (lf 97318121808009) (lf 123709085556937) (lf 1711436586065690684) (lf 109963242962996))) (node (node (lf 13355901063) (lf 1387141674136010772) (lf 123709890928845) (lf 3473729)) (node (lf 10537312389) (lf 55531042021381) (lf 196819964149830) (lf 3539313)) (node (lf 1297089471254331408) (lf 5436448837) (lf 141303419347121) (lf 14227767326)) (node (lf 1925295) (lf 6107586579) (lf 210014909087838) (lf 15033172035))) (node (node (lf 11342520453) (lf 16711622825) (lf 53332690001951) (lf 3260747)) (node (lf 47830836371463) (lf 1630279) (lf 1117020815994978472) (lf 3539325)) (node (lf 55528894275589) (lf 5436465223) (lf 2056439) (lf 13423108168)) (node (lf 15906218149) (lf 120960574963908) (lf 3326211) (lf 13422649416)))) (node (node (node (node (lf 1089541) (lf 125359358771296) (lf 1089541) (lf 1089541)) (lf 7583703081) (lf 104576584825608357357961242) (lf 3408169)) (node (lf 936845489248256140) (lf 139100906021021) (lf 141302345490641) (lf 3277149)) (node (lf 120407060603027) (lf 44535120437257) (lf 110016824868412175078228012) (lf 15771762704)) (node (lf 96218610196615) (lf 44535388905489) (lf 2056315) (lf 109962437656616))) (node (node (node (lf 1105927) (lf 16644964464) (lf 1105927) (lf 1105927)) (lf 417811) (lf 68725987057741) (lf 3408183)) (node (lf 29139004465157) (lf 811075) (lf 1603336999258325028) (lf 3457383)) (node (lf 990895282651873420) (lf 745551) (lf 909391) (lf 10469859356)) (node (lf 8560118009301034123428) (lf 132505178579089) (lf 139105067049149) (lf 125356405981236))) (node (node (lf 40134925950981) (lf 846777897163571348) (lf 123709890863261) (lf 3227973)) (node (lf 14295408773) (lf 117111747322053) (lf 1612349146315407398) (lf 3473779)) (node (lf 811043) (lf 7315497029) (lf 9445818464107210014896) (lf 876574)) (node (lf 1417261) (lf 14698602707) (lf 141303956250849) (lf 1925187))) (node (node (lf 13490069641) (lf 12685107355) (lf 6376087583) (lf 3211601)) (node (lf 14429642899) (lf 47833655336967) (lf 876643) (lf 3441023)) (node (lf 125905692598437) (lf 7449731143) (lf 2056419) (lf 14362632278)) (node (lf 3288719399) (lf 1761367) (lf 3514795) (lf 138551887888456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772319828) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 1540282755446259734) (lf 3391763)) (node (lf 112710479126669) (lf 4094074925) (lf 123710025162959) (lf 3473749)) (node (lf 10067542152) (lf 98530627489893313900199942) (lf 2056427) (lf 9663922192)) (node (lf 125906229436549) (lf 14027448519) (lf 1728691) (lf 1335403))) (node (node (node (lf 4630683653) (lf 138553498501216) (lf 4630683653) (lf 4630683653)) (lf 97318390276241) (lf 14698569883) (lf 3162411)) (node (lf 82814444134824463330082835) (lf 851282596235411612) (lf 1153045214564942032) (lf 3490145)) (node (lf 1946378261) (lf 1477224663142154248) (lf 139104127590605) (lf 10469269532)) (node (lf 26940786663461) (lf 101553901283135817486237712) (lf 1007675) (lf 11275165736))) (node (node (lf 4765048839) (lf 33538661834789) (lf 105181121531399715726917660) (lf 3359035)) (node (lf 10182981046450943836164) (lf 1613893) (lf 130307497435301) (lf 3342701)) (node (lf 253969) (lf 1925325) (lf 62129856946257) (lf 286750)) (node (lf 10994736881380318609442) (lf 8855378520966094717072) (lf 1153060609606779068) (lf 138550545711156))) (node (node (lf 92918464454791) (lf 20804157462) (lf 139103053652125) (lf 3408201)) (node (lf 117110136283269) (lf 125908377247941) (lf 136904835899561) (lf 3219847)) (node (lf 1351717) (lf 14832738501) (lf 1007715) (lf 11274616867)) (node (lf 7315365933) (lf 1531274456545771588) (lf 3162371) (lf 2031811)))) (node (node (node (node (lf 1597573) (lf 123159664394326) (lf 1597573) (lf 1597573)) (lf 26941189333009) (lf 1108007568553951382) (lf 3162395)) (node (lf 113809185431687) (lf 8389107757) (lf 122610177982670) (lf 3408215)) (node (lf 12349243528) (lf 118211393151111) (lf 62129722662957) (lf 9664225296)) (node (lf 3154452519) (lf 13893165199) (lf 141303956299961) (lf 2031651))) (node (node (node (lf 13221568645) (lf 16644866148) (lf 13221568645) (lf 13221568645)) (lf 1080961229026328744) (lf 68725987057755) (lf 3375413)) (node (lf 12013723795) (lf 1564846) (lf 827491) (lf 3424613)) (node (lf 6241361941) (lf 128106595131529) (lf 9298226494919463764140) (lf 10469531676)) (node (lf 1333091880732508168) (lf 114912858284177) (lf 2072701) (lf 138549740404776))) (node (node (lf 13355786375) (lf 1387141674136125476) (lf 139103053766869) (lf 3375425)) (node (lf 99516339626131) (lf 46734143692805) (lf 1062975421309026468) (lf 3441009)) (node (lf 6509797393) (lf 1794243) (lf 1657386792661942320) (lf 548894)) (node (lf 1925293) (lf 5704933395) (lf 25636585582) (lf 14228676692))) (node (node (lf 9731907717) (lf 12416622761) (lf 6510338139) (lf 3539273)) (node (lf 47830836371475) (lf 8412634141899923931268) (lf 132506789159081) (lf 3441021)) (node (lf 55528894308389) (lf 15906480269) (lf 811059) (lf 1335363)) (node (lf 15906250925) (lf 1531274456545656852) (lf 3252619) (lf 117661166649416)))) (node (node (node (node (lf 1335443) (lf 131955757547606) (lf 1335443) (lf 1335443)) (lf 26941055115281) (lf 8255152219) (lf 3227941)) (node (lf 79724190736521) (lf 68723570810909) (lf 1585320401457348688) (lf 3539287)) (node (lf 10404368998033204142098) (lf 44535120453701) (lf 68726792429613) (lf 117657408552976)) (node (lf 2751782919) (lf 62127843434569) (lf 140754200477880) (lf 98967321215016))) (node (node (node (lf 13221666949) (lf 2031723) (lf 13221666949) (lf 13221666949)) (lf 3959857203) (lf 53332555767885) (lf 3506485)) (node (lf 29139004465171) (lf 565315) (lf 59930162274341) (lf 3359079)) (node (lf 121506572181645) (lf 1044949476249747592) (lf 7584210991) (lf 117658213859356)) (node (lf 128104447385737) (lf 132505178579145) (lf 1711436586065559612) (lf 116560312827956))) (node (node (lf 13356032135) (lf 103916265447589) (lf 139103322218709) (lf 3522881)) (node (lf 12147990677) (lf 97926090784102505085681668) (lf 196819964149798) (lf 3359091)) (node (lf 303139) (lf 6241787981) (lf 141303419314353) (lf 14362001438)) (node (lf 1532067) (lf 14430150867) (lf 141304224751857) (lf 15033983072))) (node (node (lf 13490004101) (lf 136351858458792) (lf 6510338127) (lf 3293515)) (node (lf 5838725143) (lf 47834058006599) (lf 1925227) (lf 3359103)) (node (lf 88255274378863047984037892) (lf 6376005711) (lf 2023651) (lf 14227767331)) (node (lf 15906349229) (lf 120960574963860) (lf 3350935) (lf 15772221512)))) (node (node (node (node (lf 1409359877) (lf 15033262176) (lf 1409359877) (lf 1409359877)) (lf 7583703057) (lf 14967087323) (lf 3424553)) (node (lf 936845489248256136) (lf 103915996946589) (lf 141302345474257) (lf 3342685)) (node (lf 119857237680274) (lf 1477224663142154308) (lf 139104396091621) (lf 131951059927056)) (node (lf 95668787273890) (lf 62128917192777) (lf 1024123) (lf 116559507521576))) (node (node (node (lf 1543577607) (lf 138554572243056) (lf 1543577607) (lf 1543577607)) (lf 12550840499) (lf 68725987057693) (lf 3424567)) (node (lf 46731190509573) (lf 1614019) (lf 1603340847750348836) (lf 3506535)) (node (lf 990895282651824268) (lf 12175328519692063703106) (lf 909359) (lf 15771861020)) (node (lf 8560118005452542083208) (lf 132506252353737) (lf 141304224522429) (lf 12080472116))) (node (node (lf 40134926016521) (lf 828761849185206420) (lf 139103322218653) (lf 3260741)) (node (lf 14295670933) (lf 125907840344261) (lf 136905372803301) (lf 3539315)) (node (lf 1351843) (lf 7315628109) (lf 8892402629997261095088) (lf 1925150)) (node (lf 3288703013) (lf 14430134419) (lf 141304157634800) (lf 1597547))) (node (node (lf 13490266249) (lf 1548349) (lf 6376054863) (lf 3342673)) (node (lf 14429642887) (lf 4899528711) (lf 1007723) (lf 3473791)) (node (lf 99517145063557) (lf 5302181903) (lf 2056403) (lf 15033172003)) (node (lf 7449485359) (lf 52232641372183) (lf 3547567) (lf 117661971955796))))) (node (node (node (node (node (lf 1106053) (lf 131955623329876) (lf 1106053) (lf 1106053)) (lf 8781505959783715618958) (lf 12617996332616565440534) (lf 3490067)) (node (lf 112710479093893) (lf 4094074909) (lf 123160269373654) (lf 3490133)) (node (lf 12349259924) (lf 118211393167559) (lf 1941613) (lf 10939924496)) (node (lf 6641602578041397330052) (lf 14966989007) (lf 1126035161941164210) (lf 1925283))) (node (node (node (lf 4630814725) (lf 15301697636) (lf 4630814725) (lf 4630814725)) (lf 132503030833297) (lf 9224371956933029675162) (lf 3244331)) (node (lf 10134659219) (lf 1135011022429913260) (lf 140752589668560) (lf 3514795)) (node (lf 6241361947) (lf 1477224663142137864) (lf 139104127590573) (lf 10940022812)) (node (lf 22542605918217) (lf 101553901350691461298487312) (lf 8255135803) (lf 15771959336))) (node (node (lf 9597689991) (lf 33538661834773) (lf 123709890978005) (lf 3391803)) (node (lf 10537312403) (lf 46734412161093) (lf 1062977070778040516) (lf 3285391)) (node (lf 6509813777) (lf 1695939) (lf 62129856946225) (lf 1335326)) (node (lf 1433773) (lf 1728595) (lf 1139548160517701820) (lf 13422362691))) (node (node (lf 11342520455) (lf 170427658059798) (lf 9298167940976811278492) (lf 3424585)) (node (lf 7822230220957683957892) (lf 125908377182341) (lf 128108474212521) (lf 3375485)) (node (lf 29140078370853) (lf 15906480325) (lf 1007699) (lf 11275624488)) (node (lf 11879686309) (lf 1531274456545771540) (lf 3187075) (lf 16912449603)))) (node (node (node (node (lf 1204359) (lf 125358687682646) (lf 1204359) (lf 1204359)) (lf 62125695688745) (lf 1108003719927611542) (lf 3326235)) (node (lf 113811198713999) (lf 8389107741) (lf 1843297) (lf 3424599)) (node (lf 1269787) (lf 927851487757353094) (lf 68727060930637) (lf 13087408144)) (node (lf 3154452519) (lf 14966972559) (lf 141303956185273) (lf 2031779))) (node (node (node (lf 10000375941) (lf 138553766936676) (lf 10000375941) (lf 10000375941)) (lf 1080961229026328720) (lf 68725718605909) (lf 3391797)) (node (lf 14161240211) (lf 499761) (lf 1876069) (lf 3457381)) (node (lf 6241624093) (lf 1044949476249747652) (lf 1957999) (lf 13087506460)) (node (lf 1333091880732491784) (lf 132506252353743) (lf 68727732019293) (lf 12080144436))) (node (node (lf 13355835527) (lf 1387141674136125460) (lf 121510733455517) (lf 3408193)) (node (lf 117108525670547) (lf 55530236715013) (lf 7449894951) (lf 3457393)) (node (lf 794653) (lf 1053962173398220994) (lf 1657386792527724592) (lf 1597470)) (node (lf 1433763) (lf 6107619411) (lf 25636585566) (lf 14362001475))) (node (node (lf 92918464454789) (lf 136901614280873) (lf 53332690001999) (lf 3162443)) (node (lf 5838659603) (lf 8412670170696942895236) (lf 136904835670185) (lf 3473789)) (node (lf 55528088969221) (lf 8707854109071898083468) (lf 679987) (lf 1597603)) (node (lf 12684992677) (lf 117112149942421) (lf 3260675) (lf 123158724870216)))) (node (node (node (node (lf 1597587) (lf 16644751446) (lf 1597587) (lf 1597587)) (lf 7583703085) (lf 6376087635) (lf 3309861)) (node (lf 792713258540826760) (lf 103916399665309) (lf 123710025212113) (lf 3391835)) (node (lf 10404369013426501156891) (lf 40136939708425) (lf 110016382146554406048989228) (lf 123154966773776)) (node (lf 385063) (lf 62128917192783) (lf 136905708339384) (lf 11274838056))) (node (node (node (lf 13221798021) (lf 2031851) (lf 13221798021) (lf 13221798021)) (lf 3557187603) (lf 68725987057749) (lf 3522869)) (node (lf 46731190509587) (lf 581699) (lf 1603340847750594628) (lf 3408231)) (node (lf 846763051944411276) (lf 1044949476249731208) (lf 7584211023) (lf 123155772080156)) (node (lf 128105521225897) (lf 132506252353741) (lf 14020088513050138345532) (lf 117659824472116))) (node (node (lf 1122313) (lf 103915996881045) (lf 123709890928797) (lf 3547567)) (node (lf 14295474325) (lf 97926681079912863791333380) (lf 196819158614054) (lf 3391859)) (node (lf 319523) (lf 7315529805) (lf 141303419117745) (lf 15033171998)) (node (lf 1925307) (lf 14698586323) (lf 141304224751841) (lf 15301640259))) (node (node (lf 110512261111941) (lf 1531963) (lf 6510338079) (lf 3342667)) (node (lf 5838659591) (lf 5302198343) (lf 893035) (lf 3383707)) (node (lf 88255274414894044026257412) (lf 7449747535) (lf 2023635) (lf 14228414548)) (node (lf 15906218125) (lf 117112082825364) (lf 3416479) (lf 131954818023496)))) (node (node (node (node (lf 2483101701) (lf 15772418144) (lf 2483101701) (lf 2483101701)) (lf 97318524493969) (lf 14832853147) (lf 3457321)) (node (lf 936845489248239752) (lf 139100905971885) (lf 1153045214564942032) (lf 3318163)) (node (lf 119859250954395) (lf 12101424440460528091144) (lf 139104396091597) (lf 16644177936)) (node (lf 92370185240710) (lf 53331750363153) (lf 8389615707) (lf 117659019165736))) (node (node (node (lf 4764803079) (lf 16913465468) (lf 4764803079) (lf 4764803079)) (lf 12148170899) (lf 68725718556749) (lf 3473719)) (node (lf 46732801187861) (lf 1630403) (lf 130307766132933) (lf 3539303)) (node (lf 6375596055) (lf 1695949) (lf 132507191861423) (lf 131951865233436)) (node (lf 8560118009301034123400) (lf 123709085524113) (lf 139104127525053) (lf 15772057652))) (node (node (lf 9740061023700435124228) (lf 846776247694688404) (lf 139103053717709) (lf 3293509)) (node (lf 99516339626117) (lf 125908377215173) (lf 132506789388489) (lf 3252619)) (node (lf 1368227) (lf 14027432133) (lf 9445818464107209818288) (lf 16107044894)) (node (lf 7315267629) (lf 14698569875) (lf 141304157634784) (lf 16107044931))) (node (node (lf 7379454313395251101828) (lf 4094124085) (lf 6376054815) (lf 3375445)) (node (lf 117657878806662) (lf 5839118407) (lf 1941739) (lf 3506559)) (node (lf 125906229469349) (lf 7449862223) (lf 2056371) (lf 15033720928)) (node (lf 11879702695) (lf 1540282755446358086) (lf 3383707) (lf 123159530176596))))) (node (node (node (node (node (lf 1204357) (lf 16644735060) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 1108007568553951430) (lf 3178773)) (node (lf 918828891648401540) (lf 8389107765) (lf 123160269373646) (lf 3539285)) (node (lf 101165137297544) (lf 113812943986823) (lf 68727060930661) (lf 92368640737296)) (node (lf 8412490009117514285188) (lf 14966972615) (lf 16712130775) (lf 16107044899))) (node (node (node (lf 10000343173) (lf 15772450916) (lf 10000343173) (lf 10000343173)) (lf 132503030800529) (lf 1810525) (lf 3309867)) (node (lf 10403094675) (lf 1135011022429847708) (lf 140752589652176) (lf 3375461)) (node (lf 51131384569883) (lf 128107132035271) (lf 8855504637150434525356) (lf 92369446043676)) (node (lf 1333091880732508196) (lf 123709085573321) (lf 16980599003) (lf 131952670539816))) (node (node (lf 10134560903) (lf 29140480991253) (lf 139103322218715) (lf 3522875)) (node (lf 12147925139) (lf 55530505183301) (lf 1062977070778040484) (lf 3375473)) (node (lf 794655) (lf 1794255) (lf 1657386792662171728) (lf 11274616862)) (node (lf 1417379) (lf 5839167571) (lf 1153060608667254972) (lf 13423370312))) (node (node (lf 13490004103) (lf 20804059158) (lf 1826911) (lf 3457353)) (node (lf 1237015) (lf 8412670172896167502018) (lf 136905372803273) (lf 3391869)) (node (lf 55528357437477) (lf 15906611405) (lf 1007667) (lf 12080021539)) (node (lf 12685025453) (lf 1531270608053633044) (lf 3195139) (lf 16913031292)))) (node (node (node (node (lf 1335431) (lf 14362173526) (lf 1335431) (lf 1335431)) (lf 7583703087) (lf 1108007568553853078) (lf 3244321)) (node (lf 113261375774854) (lf 33538661785629) (lf 6510338141) (lf 3473751)) (node (lf 32437673631771) (lf 963883583311200390) (lf 68727060930605) (lf 109960827043856)) (node (lf 2751782919) (lf 1712209) (lf 140754200477928) (lf 16912449571))) (node (node (node (lf 11074117765) (lf 16107044971) (lf 11074117765) (lf 11074117765)) (lf 1466419) (lf 51133398294557) (lf 3424565)) (node (lf 7748434236364146507923) (lf 21475328048) (lf 59930162520101) (lf 3506533)) (node (lf 86322065875085) (lf 936859236700815496) (lf 925807) (lf 109961632350236)) (node (lf 101716705222823) (lf 123709085573265) (lf 1711436586065690716) (lf 13087703092))) (node (node (lf 11208417415) (lf 1387137825643986964) (lf 139103053766813) (lf 3440961)) (node (lf 117110136283283) (lf 55531042086981) (lf 7449665575) (lf 3482023)) (node (lf 794641) (lf 1679437) (lf 132507057856721) (lf 13422362654)) (node (lf 1532079) (lf 5839151123) (lf 25636487262) (lf 14362894422))) (node (node (lf 110510650499205) (lf 16711622837) (lf 6510338135) (lf 3244363)) (node (lf 2080563207) (lf 8412670172895966150788) (lf 1080992018976014504) (lf 3506557)) (node (lf 55528894341157) (lf 1695823) (lf 1666398938913718322) (lf 13422362659)) (node (lf 11611185293) (lf 121510330671253) (lf 3293443) (lf 125357748158536)))) (node (node (node (node (lf 873787397950718084) (lf 138552827412566) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288670225) (lf 8255168603) (lf 3375401)) (node (lf 936828446616682632) (lf 139100906021045) (lf 141302345490653) (lf 3178845)) (node (lf 102814874558611) (lf 44535120453641) (lf 110016824881924623630434348) (lf 125353990062096)) (node (lf 319495) (lf 62127843418185) (lf 140754200363192) (lf 13087604776))) (node (node (node (lf 7231862348606289805445) (lf 16913358972) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 483379) (lf 53332555767837) (lf 3359031)) (node (lf 46732801122323) (lf 680003) (lf 1603340847750594596) (lf 3424615)) (node (lf 990878240020267148) (lf 647245) (lf 7584210991) (lf 125354795368476)) (node (lf 6789194545579406164104) (lf 123709085556881) (lf 1711436585126035516) (lf 123157382692916))) (node (node (lf 40134925950983) (lf 846777897163571364) (lf 139103322218701) (lf 3178821)) (node (lf 12147925125) (lf 97926681115943859833552900) (lf 196819963920422) (lf 3424627)) (node (lf 417827) (lf 6241755205) (lf 9445818464107210014928) (lf 15301640222)) (node (lf 1053944579064430754) (lf 14295916691) (lf 141304224686305) (lf 15302418532))) (node (node (lf 11342585993) (lf 11585104750433446281242) (lf 6376087639) (lf 3359055)) (node (lf 10256777031044682629126) (lf 5839069255) (lf 909419) (lf 3408255)) (node (lf 99517413531813) (lf 6375989319) (lf 2023603) (lf 14362001443)) (node (lf 1433647) (lf 120960574849172) (lf 3449251) (lf 16644636744)))) (node (node (node (node (lf 4630585349) (lf 131956428636256) (lf 4630585349) (lf 4630585349)) (lf 132503030849705) (lf 16846151899) (lf 3506473)) (node (lf 1543675923) (lf 139100905971869) (lf 123709958095056) (lf 3375457)) (node (lf 119859250946194) (lf 12101424440460528091144) (lf 139104396091565) (lf 138548129792016)) (node (lf 95668720124038) (lf 62127843385361) (lf 8389615675) (lf 123156577386536))) (node (node (lf 2617434119) (lf 837768498751226002) (lf 51132995575837) (lf 3506487)) (node (lf 46732801122309) (lf 1728707) (lf 130307766132901) (lf 3178861)) (node (lf 253981) (lf 1679555) (lf 131407344681134) (lf 16644276252)) (node (lf 8560118009301034107016) (lf 132505178546321) (lf 1153060609606910172) (lf 131953475846196))) (node (node (lf 9740205138888510980100) (lf 846777897163456660) (lf 121510330736797) (lf 3227975)) (node (lf 117108525670533) (lf 117111478853765) (lf 132506789388457) (lf 3449251)) (node (lf 1466531) (lf 14832771277) (lf 9445818464106941382832) (lf 2031646)) (node (lf 4094009381) (lf 1744981) (lf 141304157569248) (lf 16107724912))) (node (node (lf 86321394720901) (lf 8389107771) (lf 6375989279) (lf 3391829)) (node (lf 12416360585) (lf 5302181895) (lf 1958123) (lf 3539327)) (node (lf 125906229502117) (lf 7449731087) (lf 1859795) (lf 15301640227)) (node (lf 11879702671) (lf 1540282755446358038) (lf 3178761) (lf 125358553464916))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xff241fc2f707f9 0x97a420c2fd08da 0x1732421c0dd02f6 0xf1c1ff48458b36) (w 0x16bc2b283e2908f 0x212e2b285cc9093 0x1b24354c6e90d51 0x213e37a8688909b)) (q (w 0x1b9a428c6f50c6d 0x215635088538dd2 0x62c13048578b5e 0x184431281730386) (w 0x178c2f485e50bd6 0x14bc2e5418b8006 0x146c01982ea90b3 0x169c2df83f107e6))) (q (q (w 0x9e408f485b87aa 0x217e09b813b10bb 0x21862e6856704c5 0x17dc2fc86f90c7e) (w 0xffa431c68d0d22 0x15ec1f948658ada 0x98a434c5bf10cf 0x21b6079886b8462)) (q (w 0x1bca437c3c707c9 0x21ce37288718dea 0x11f42d988758b9a 0x3cc20048778b36) (w 0xffa43dc3c710f3 0xf1c079847d10c6 0x10242ba840e90fb 0x103e24183050813)))) (q (q (q (w 0x1b2243fc2df07e9 0x151c2d7888190a6 0x202428d87fe9107 0x15c42df4885900a) (w 0x222625584d0910f 0x165a445c0db07e5 0x223e138888d89da 0x1edc3c987c30baa)) (q (w 0x19f2448c7c10f62 0x1932449c6890dea 0xeec24e48958dd2 0x1a7e37a869e912f) (w 0x15ba44cc89307cd 0x1ea2369c5fd0da6 0x18ba44dc26b04de 0x1b3c347489d8dbe))) (q (q (w 0x2144315489f8d72 0x228e2b484b89143 0x1312452c6e90cfd 0x1a7c34448a789ca) (w 0x1a8e35286a28d3f 0x1a0244ac8950c59 0x15942e448a98dbe 0xb641f848ab87fa)) (q (w 0x1e4c13887c0915b 0x209c0eb489b9136 0x22be0ad817702fa 0x2232458c3090811) (w 0x1bd432548b384da 0x22de428864a916b 0x1c9a45cc4e70b2d 0x1cc245dc73f04e2))))) (q (q (q (q (w 0x96245ec72901b6 0xb641fb48bf8aee 0x230e31b82609183 0x1b1a462c3bb094d) (w 0x232635988c78dea 0x41a465c51b0b8d 0x36c3e148cd81b6 0x1a7433948cf9012)) (q (w 0x23460e1833b0c4e 0x1fac469c5870b25 0x8f412c48d58fee 0xdec1bf88aa91af) (w 0xdfe276859486f7 0x170a455c309002d 0x17cc31448d984f6 0x161c2ca46298386))) (q (q (w 0x23761e983f291b7 0x12e246fc84b07f9 0xa7c2e148e18ad6 0x34c06a87b291c7) (w 0x11841f948bd917a 0xcc41ae833291cb 0x18b6374862c91cf 0x1f8e3c687e3002d)) (q (w 0x18ca474c51d0b8d 0x93c475c6850d4a 0x23be11888ed87ce 0x1ab4478c6cf0d05) (w 0x23d625c83e711e7 0x1a1245ac8b50de5 0x9b42c848f78d4a 0x22ae15e88aa91f3)))) (q (q (q (w 0x23ee0ad815d0375 0x1aca458c4811161 0x23fe35388fd8dea 0x1092480c5a10b99) (w 0x15b41f349038b4e 0x189e31381c2920b 0x1bca483c427094d 0x24262e588c7918e)) (q (w 0x14fa485c45b11c5 0x464212490d8712 0x212c1ff411987ba 0x1d143a6801687bb) (w 0x1d3607d80f90e8b 0x2274375490f8ea6 0x244636f86ea913b 0x230244ec89d0b65))) (q (q (w 0x4fc3a948c188be 0x1e408149138e66 0x245e0a38752922b 0x1b9243ac59b10e9) (w 0x166c2d9826110a2 0x246e13787b29233 0x42a48ec4670b99 0x1b7c327491f81a2)) (q (w 0xd9429449218c36 0x10142fd86929247 0xb7426449258c82 0x1be434888de924f) (w 0x18ec31f85f70bf2 0x1a3246fc46f04c2 0x24ae37c89298dbe 0x15b42e6892d87fa)))))) (q (q (q (q (q (w 0x237e23788df0ace 0x18ea497c6df0cc9 0x98431dc6f90dbe 0x1b742f449318b9a) (w 0x24d600186251267 0x131426481f10a51 0xa7614e81d6926f 0xa7230dc6df0c35)) (q (w 0x24cc3374297852e 0x124a14ec33b0006 0x1b9c2d9485790ae 0x21542d949338bea) (w 0x24e6118824a90ab 0x12da49dc6dd0cdd 0x11bc1fe493d8ac6 0x19fc3748662927f))) (q (q (w 0x17f62fe88c29283 0x131a461c5230989 0x15ac13049438a46 0x251e1188260928b) (w 0xa6614c82a103ad 0x17c24a4c16b0971 0x154449145f18be6 0x131c0df84c903d6)) (q (w 0x12d22f9c26d02fa 0x1a9434849238ad2 0x235a4a6c63f1297 0x5ac0d348d78196) (w 0x17dc37c8844929f 0xf1c1fe868d8d1a 0x10dc05e83e492a3 0x254e37285b2886f)))) (q (q (q (w 0xff24aac2870499 0x7ac2ab4957878e 0x7ae2ab852b0abe 0x17e430f82190355) (w 0x25661cd83230cd2 0x16c24adc94d04c9 0x257e143895d8a1e 0x187c334c6a50cd1)) (q (w 0x16c230fc1ab0646 0xb241f149618a8a 0x259645486ea92c7 0x1a142d9856507c9) (w 0x18cc2fb85f90dd6 0x17a400145f98c5e 0x1a041f245e98bd6 0x934375856d0bee))) (q (q (w 0x24fa2f5c5f90b66 0x17de1e383e51126 0x1fd2317c38f0aad 0x99a340c7ef0a0e) (w 0xb243dc468581ce 0xd642d749678f62 0x18862fd862092d3 0x1fd2320c5fb0c81)) (q (w 0x17ec31a496b8592 0x24d649a81c28bf7 0x17e62b385f90499 0x70a4b6c39b0635) (w 0x25941f246258c4a 0x25c62b184b492df 0x75a337c66f0675 0x16ca4b9c29b052a))))) (q (q (q (q (w 0x19fc37383e30aca 0x1b3c36646e78bea 0x25d6164831a8d9b 0x253a4bbc6a90cc5) (w 0x11d43a349798432 0x25f60f6825892f7 0x199a4bfc8a104c1 0x25041f349818d9e)) (q (w 0x261603f813a9307 0x17324c3c525098d 0x178c00149898ace 0x19fc1f245e38bca) (w 0x1b3c30e45e58bea 0x18764ad84008beb 0xfca4c5c3c7127d 0xcd24c6c0b1084e))) (q (q (w 0xb94264498f871e 0x264e14385b09323 0xfda305c6e10c15 0x11bc3ce499585ca) (w 0x266609f8748932f 0x1d824cdc14d0e81 0x1ac04b499d828e 0x26860a38746933f)) (q (w 0x1d724d1c1470e9d 0x1bd430b49a5828e 0x16ba31bc637134f 0x9c42ca49a98a0e) (w 0x1a7e34f84929357 0x42a152c2790549 0x26be13889ad80f6 0x1d424d8c94d0801)))) (q (q (q (w 0x3cc3a849b3828e 0x26de1378594936b 0x26a24dcc1470e91 0x53439849bb8dde) (w 0x17244638548937b 0x83629b820d137f 0x9324e0c46f1089 0xb0c1fb49c39142)) (q (w 0x271e1e983f4938b 0x272639a813f0ea9 0x17324e5c6f50d4d 0x11042f549cd88fa) (w 0x15ac25b49cf8526 0x18d4355824f13a3 0x1bc437586550dbe 0x21bc4b285b28c6b))) (q (q (w 0x274e14980bd0882 0x17424eac9090a91 0x13424ebc4d10ac6 0x276e20089d98ad2) (w 0x15dc2e084bf04ad 0x12fe2cb85930ae2 0xf924eec52f0b91 0x272c37949df8882)) (q (w 0x2786463854a8de7 0x16424f1c6df0df1 0x250419249e58bb2 0x244648886aa93cf) (w 0x101a4f4c4bb0b62 0xf9a4f5c3d90902 0xf92451c2c91146 0x16ca4f6c8471126))))))) (q (q (q (q (q (q (w 0x10024b7c44112de 0x27c626b89ef913e 0x4ea4f9c6e90d69 0x14ec46849f583de) (w 0x15a426a49f78a72 0x1b2e36f86ca93f3 0x172a4fdc6b70a92 0x27f635b86df0df2)) (q (w 0x14bc2cd819109ae 0x2806363854a93ff 0x4224fdc9fb09a5 0x224c2004a038092) (w 0x28161e382f710de 0x1012503c47d1089 0x18f434782690ada 0x282e42685489413))) (q (q (w 0x15ac35286bb09a9 0x158c26846918d22 0x1004348861c941b 0x3cc23e8a088d23) (w 0x1aae36f86aa9413 0x283e3f984e71061 0x12d218bc3170a95 0x14142e04a1191e6)) (q (w 0x278e4f186b69427 0x19fa35cc6cf0d71 0x259c1f3467f93e6 0x12924f9c311078e) (w 0x129a50ac3ad0906 0x128250bc3b508b2 0x1aca50cc4810892 0x139c40246b3934e)))) (q (q (q (w 0x1cc48f49a78fd2 0x287628385b09437 0x27a6164850713d1 0x287e40b847d0ec1) (w 0x16d625d89110b69 0x1ab2510c8eb07d1 0x9c08246ad8d9e 0x34c12f46cf8212)) (q (w 0x199636586649447 0x2c42e1857d04b1 0x1b2e1f183e7084e 0x58c2be8a130975) (w 0x1002512c25f04b2 0x24ac4234a2793f2 0x28ae28d85c09453 0x28b640982f70fe9))) (q (q (w 0x100425c89cb0d11 0x1a2625582f70592 0x3cc23e8a29140d 0x34c4ef873e9397) (w 0x36c1fa4a2f8162 0x16bc440854c9463 0x28d62c082569467 0x160412d4a37898e)) (q (w 0x28e61e98a308b03 0xa51dc361094d 0x120420445f18be2 0x28ce2cd8a32947b) (w 0x199e33388f107c5 0x1d72478c2f70d21 0x11042d94a3f81e6 0x290e0c1825a9483))))) (q (q (q (q (w 0x14bc2a586650645 0x12ac2694a45873e 0x25f64be825a948f 0x3f6003800501f9) (w 0x292637e894b0809 0x1c6a4c1c9830641 0x21da525c219042e 0x194a526c28d0882)) (q (w 0xe7c2a646538caa 0x29461e0809c949f 0x294e17b84ab09a9 0xffa52ac5990b89) (w 0x166c23e89cd1256 0x29662cd85b294af 0x27c629782f713e1 0x1ada52dc9e30b9d))) (q (q (w 0x114c1f946b78dbe 0x297e23384a094bb 0x27b24efc0bd13bd 0xac1fa49ed878e) (w 0xa343974a618216 0x24ec32c4a638ff2 0x299616a893b8676 0x1d82533c5070a1a)) (q (w 0x15e42654a6981e6 0x20b2536c5bf14d7 0x672537c7f90592 0x5740cd419d82ba) (w 0x8fe0af823e8337 0xc3a29fc4ff0a7d 0xaf4186430f857a 0xb9e15d82e6861b)))) (q (q (q (w 0xba2177c2bb05dd 0xaec17542e98576 0xbb615d82ec85d7 0x149a0cfc15d033d) (w 0x13f4294452789fa 0x14ae27e852a8a53 0x6120c3c15b030d 0x13fc486418582b6)) (q (w 0x29c62c3858e921b 0x1462539c5d91171 0x13d428b451989ea 0x145627a85148a2f) (w 0xb5216bc2b305ad 0xad418142d58566 0xb4e15982d28607 0x5d20b9c15302e5))) (q (q (w 0x3cc133417582a6 0x273e05e89ce94eb 0xdea42dc34b10b5 0x13d4533437b88f6) (w 0x27de27b89f694cf 0xa0c5c1530315 0x179c00145ef8bde 0xe2f680028bcf)) (q (w 0x28a2f6c6030145 0x188c0e140a38c0a 0x180e32182768387 0x9da302c64504ed) (w 0x19b419d42778c8e 0x190e338833a8c47 0xcea322c6730675 0x19dc1c0433b8cea)))))) (q (q (q (q (q (w 0x106634a84188703 0x15ba323c6d50add 0x1b6c2b7466d8dae 0x15be36c856e8ce3) (w 0xe02301c6f50c05 0x1ba42f643818dea 0x181637486048bdb 0x191a20cc6e90831)) (q (w 0x1b7c33646478dd2 0x28e35280a28cdb 0x70a13bc65504ed 0x1b8431141c38dc2) (w 0x179e37185e68c47 0x1962309c6dd0c25 0x1b7432f46558dba 0x196e362865a8cb3))) (q (q (w 0x190a001c6c50005 0x1a7432e46438d8a 0x17be34e85ee8cbb 0x1832322c69d0c89) (w 0xd1400b460d8c92 0xafe15f8016868b 0x5a15dc2bb002d 0xac400b46498fb6)) (q (w 0xaf615e80168563 0x5a160c2c1002d 0xd2c00b433f867e 0x197e3cb80168697) (w 0x5a339c7d7002d 0x1f2c00b46758f8e 0x1a563f380168cef 0x5a34ec7df002d)))) (q (q (q (w 0x1f4c00b46a58f9e 0x1b563d780168d8b 0x5a36bc70d002d 0x541a640178e5a) (w 0x1b663b6834c802b 0xd32005c00b0699 0x1e1436c40118022 0x19263c18648869b)) (q (w 0xb02158c76b0561 0x1d9432f42c182c2 0x19ce3c086728cbf 0x19da33ac7710ce9) (w 0x1e4434a46778eea 0x1a763c4869c8d2b 0x1b12352c7790d49 0x1da436a46c58efa))) (q (q (w 0x1b5e38286d68dab 0x216a00bc725002d 0xacc53346d98682 0x17ce27185f28db7) (w 0x92a36ec5050995 0x1d0236fc16b11c2 0x24d2370c285050e 0x5a4371c2350466)) (q (w 0xcd2374c251049a 0x1bd61dd84dd05ba 0x96c4be8029030d 0x18b435486de8e0b) (w 0x4400a87e28dbf 0xcd2386c8350016 0x1cb626e83bb05c2 0x17ec35589d10495))))) (q (q (q (q (w 0x141c2d886f10dd6 0x3cc131476d82d6 0x1e5e32082628f0b 0x7cc2e147af8dfe) (w 0xd942bd87c78a4e 0x114c43483f307ee 0x5f411e825a8f97 0x86c2838a4e8f9f)) (q (w 0xeec27583328fa7 0x7741ac88d08faf 0x1f6e25b84b909ea 0x1efa3efc2f70f61) (w 0x5ec12d47e78a5e 0xa1c146872890b7 0x1f1e3e385be91c3 0x21b24e8c3d70575))) (q (q (w 0x211a4e1c2311386 0x1ab425b4a4f90c6 0x92c2b18a678c62 0x159c283816b0eda) (w 0x24840d3476d8eda 0x29de2d185cc9243 0x95a53cc38f0139 0x195c1694a7b8062)) (q (w 0xf2c1e4829c94fb 0x29fe1cd8324853b 0x15a412f81630971 0x2a061f583e30162) (w 0x2a02541c1f10a4d 0x2a0a540c8a50d52 0x17042e1825706ce 0x932542c5710aee)))) (q (q (q (w 0x241631688a5120a 0x24d22f5c5f90bd5 0x134a0c6c18d0326 0x17e6255852f0322) (w 0x44a235c46b1201 0x64452340a18142 0x109c2cc85c28227 0x1522480c4930b9a)) (q (w 0x69a49ac4f509ee 0x1462543c15502a6 0x98a544c6450d82 0x10a41f14a8b8472) (w 0x2a3e0c884d4951b 0xfca548c307065d 0x2a562308a9381c2 0xc9254bc45d1159))) (q (q (w 0x14bc26843258cca 0x159c13046658956 0x1fc037809c9533 0x2186438886080df) (w 0x1f543f285070969 0x287254dc2b30572 0x13ec2d74a9d8b36 0x2a862cf85b2953f)) (q (w 0xf8a551c1fb0b95 0x145a552c2b70566 0x13d43118aa78d7e 0x145e0ee85169553) (w 0x57427f8203052d 0x2aae2b584d48407 0x135254fc4f5153d 0x7e452340418082)))))))) (q (q (q (q (q (q (q (w 0xfc02041fb83f6 0x2ab625584b48083 0x2abe27d84f70b91 0x16fa558c35b0969) (w 0xf4c5494ab38a0a 0x2ade4b885b0956b 0x1b4a55cc0350575 0x147c0c34abb8956)) (q (w 0x2afe01081a8957b 0x2c00a80110ce5 0x2ae60ad8ab89583 0x2b0e17884670811) (w 0x2b1627a84f90969 0xaf2563c5a30b95 0x1b0428a4ac9802a 0x4435246c18c8a))) (q (q (w 0x2b2e40880150016 0x1712566ca7711a1 0x21444304acf8b52 0x2b4635981aa90c3) (w 0xd442d789110969 0xde426a43518a22 0x24460c884ab0226 0x2b4e1d483b30e19)) (q (w 0xfcc1fa836305d5 0x2b5e00380cf15ab 0x59c14585130b69 0x2b6632086bc8b6b) (w 0x22941f34adb84c2 0x2a361e48a8c95bb 0x173a2fec5fd0c2d 0x1aa45624adf8dfe)))) (q (q (q (w 0x64456884d495c3 0x56c12b4ad18956 0x1aa425a4ae382be 0xc141848ac895cb) (w 0x192c42882629593 0x239c177833095cf 0xccc015832c95d3 0x2bb6177832c95d7)) (q (w 0x284a53dca7b04b1 0x68c2a44a1384f6 0x2bbe36684b7148e 0x4ea578c59b0b91) (w 0x25cc12c4af38106 0x177c2c94af581c2 0x2af412b4af789ce 0x15c42bb85c114f6))) (q (q (w 0xb1c28884b494f7 0x2be655287c8957b 0xc0a57dc36505d5 0x65413040438086) (w 0x2bf60cb82648607 0x134257fc13f0ebd 0x1f121bac37506e2 0x2c0615a82b30636)) (q (w 0x1292581c0d304b1 0x166c4414b05874e 0x191c37b48838a5e 0x14bc2cd89be960f) (w 0x2c262ea8592937f 0x2c2e37b88531439 0xaaa586c0790215 0x222154c2a9039e))))) (q (q (q (q (w 0x7a401683690266 0x2752044c0970136 0x42a099c5070b36 0x16fa0f4c07301ae) (w 0x114c1fb42ab8bae 0x275628d85be86d3 0x42a587c6fd0b9d 0x248c1f44b118e0a)) (q (w 0x16dc37588a90d56 0xe7c19287d29247 0x291617b8a44864b 0xed4008800b00f9) (w 0x1ac085407d8782 0x164a58ac0d11627 0x12c32f4b178ba6 0x2c6e03382be9633))) (q (q (w 0xc3258ec4e10b29 0xf6c206840b070e 0xbd42684b1f8b0e 0x14bc2e74b218a62) (w 0x2c9607d81089647 0x2a12593c0f3108d 0x13040c34a7b94f6 0x11c0854b29806a)) (q (w 0x195c16a4b2b820a 0x25f40c34b2d8bc6 0x232426b4b2f84b6 0x314068865e9663) (w 0x14bc4a58b0e9667 0x136c2c84b0f907e 0x2cde1e9840c966b 0x2aa259ac5d31669)))) (q (q (q (w 0xdec1c04b3983c2 0x21c4427853505e6 0x100c44f84d086f7 0x146c4438b348703) (w 0x2cee4638546910f 0xfc259ec52f13ba 0x25f45944b3f87a6 0x12ac16488f49653)) (q (w 0x2d0e16e83f09683 0x276e42788fd13b5 0x15825a2c4530b8d 0x28441f34b478776) (w 0x2d2e1e389f09693 0x12925a6c4ab096d 0x10541f24b4f8776 0x55c13044158822))) (q (q (w 0x9325a9c15516a3 0x51c3a54b558462 0x1db6143876c96af 0x1f9431c859b0c8d) (w 0x1f4425085d504c6 0xadc20580e716ae 0x107421084230572 0xfca5acc2310b0e)) (q (w 0xa9a5adc3f10066 0x9bc3d64b5d83e6 0x1d2a5accb5916bf 0x17641e14b61827e) (w 0x286c250849f00d6 0x2d8439580d10216 0x10742108341068e 0xf0c0a387d08787)))))) (q (q (q (q (q (w 0x102c05482b10e96 0x2d642c384210846 0x108e038891e8787 0x2ae248fc4351549) (w 0x2ae612f8259047a 0x11f45acc8630809 0x2d8e237886296c3 0x1f742748a8f0f29)) (q (w 0xacc15a831b0736 0x2d9635c89810572 0x10045b3c0f30e95 0x172a5b4c2b7056a) (w 0x1b944b0c2af12c2 0x191c369864d0dee 0xae415b8231050e 0x2d5c3e84b6b8b36))) (q (q (w 0x2dbe526874a96db 0x3cc503847d1491 0x29263a582b7056a 0x1f445b8c5d50941) (w 0x29243f2874b028e 0x2a92524c41d0842 0x29243e64aa58882 0x23ac12643c38786)) (q (w 0x2dce06b82b09493 0x2dd606f82df07ed 0x25b615982b512d9 0x21e21e1c3c30fc1) (w 0x2da243cc2b7056a 0x5f412f4b77909e 0x1b4c4a94b7984d6 0xae415b8231050e)))) (q (q (q (w 0x2dee1c7849e92a7 0xc82042c08510bd 0xe9c24f4b7d80aa 0xad45b04b7f8906) (w 0xac25b0c0f3056e 0xeb45c0c0150016 0x2886510824c9707 0x6125c2c0bd0499)) (q (w 0x1ec0834b8783e2 0xae415a8a8e9713 0x2e0e1da8b829717 0xfd25b9c0a716e5) (w 0x11842e24b8d85ba 0x2bae5758aec971f 0x9323cbc7970d25 0x9c41bf4aed8bf6))) (q (q (w 0x170c2d4811e9723 0x46c42e85d508b6 0x1f841e18b570fa2 0x2d5e1d784a490bb) (w 0xfd25c9c5fb0d61 0xe1c2064b958aea 0x161c2054b978816 0x1f645cb80149733)) (q (w 0x2e6e2c380a9015a 0x170c5cec5d5090d 0x2b42c3840b067a 0x115c2434b9f8152) (w 0x2a4056840b173e 0x2e6e5cd833d0b0e 0x1d2a5cfc26f04b1 0x2e863e68b6196c2))))) (q (q (q (q (w 0x1bcc25a4b9b9736 0x141429187d50b9a 0x120c00a84570b8e 0x2d843e6840b08ce) (w 0xae415987d90baa 0x16645b680a9015a 0x28825b0cb9b0ae2 0x288615982b7017a)) (q (w 0x1e1431f894b10f1 0x47414f87ad0462 0x2c7a08ec2790e96 0x2e742c748798652) (w 0xe1c053810310f2 0x2b42c3840b081a 0x2d8408e87cd0152 0x2a63f083c310ba))) (q (q (w 0x2b61f9836307e9 0x4762748b8b0f29 0x1eb41c3c191128d 0x2176138826f0f2a) (w 0x127c43cc7d91705 0x2dac4a987dd084e 0x166c13787ad12a7 0x254e2cd895296c3)) (q (w 0x119c2cd8b071089 0x2c1e11882b9056e 0x2d8613787ad16c2 0x9e415381310941) (w 0x164c2bb8b9f12fa 0x2e0e4f184d084f3 0xae415a852f10b2 0x17645cec7dd1737)))) (q (q (q (w 0x254c3d68b7304f2 0x1f945b68b610b36 0x9e61e187e10152 0x1f944a9c59b1735) (w 0x4742cb4b738152 0x1adc5b987dd0bb2 0x2d842cd85cd0df2 0x1f8405487e516da)) (q (w 0x2a613c84670786 0x277208ecb070f59 0xae415a852f1706 0x1bec42242798b36) (w 0x9b408e43c38d72 0x119c1e18b8b0f2a 0x2a6c47f8b8a823b 0x14420543c38f2a))) (q (q (w 0x2d943414b07880e 0x108408f491f923e 0x39422c84a096c3 0x424081826f0b1a) (w 0x1f14008891f0fa2 0xf64184804b0616 0x343ec8b070812 0x1f2407d8587000a)) (q (w 0x1f42ec84a681cb 0x4243ee806500ce 0x4408e827908b2 0x343ec84830236) (w 0x1f6210846701f6 0x139c27683c30fb9 0x1f4448f87c5023b 0x1f9407287c900fa))))))) (q (q (q (q (q (q (w 0x1f448f87d084f3 0x39413c84e10f8a 0x46a03ec7e50f92 0xc2c00880ad01aa) (w 0xf4c583840d0842 0x343ec80fb00fa 0x102203ec5870152 0x116c08d40e58616)) (q (w 0xe3c5804279801a 0x2c1c1ec8279093a 0x9e64b687d10baa 0xc2e2c3885d1611) (w 0xf0e58b8b230fb9 0x1af4320830b16d9 0xf0a185c7951716 0xf0e2c386fb04e2))) (q (q (w 0x119c1e186b90cc9 0x1f7427187d5056a 0x19a413c43c389d2 0x1f741e186650d76) (w 0x13b427487d50f8a 0xad403e830b09c6 0x2c1a03ec5870152 0x217213cc58707a6)) (q (w 0x1e545c586bd0c82 0x1f42c3859504e2 0xc2e2ec858e80fb 0x146c26343c38b0e) (w 0x250c17484c88fab 0x12d4426854690bb 0x247e43d874a909b 0x1f724a1c6ad1535)))) (q (q (q (w 0x17644a9c7e512a6 0x131a54dc5d512db 0x153c253425384a6 0x15d425e858e8a9f) (w 0x247a1b4c86906d2 0xf7c57c867d109e 0x115408d491f856a 0x109c20e891f0f92)) (q (w 0x122a08dc7d1001a 0x12842538421070a 0x1f343e88a9b0236 0x107632082608237) (w 0x2e6c26c856715b5 0x64415c82b50a5e 0x138408e44218f2a 0x1f408d80a8823b))) (q (q (w 0x46e0c889308153 0x29d248fc19111bd 0x101434986410322 0x3cc15a82b708e2) (w 0x9b443687ac95f3 0x190457c8795111a 0x3cc23884050d26 0x1f3415b82b50e96)) (q (w 0x2da257cc0a900fa 0x2dce5c586bb1296 0x1c2c3ee82270abd 0xe3c1ce839b0a5a) (w 0xacc15a831b09a2 0x260435c8b650572 0x2dcc3ca8b690d1e 0x1f43e68af90f8a))))) (q (q (q (q (w 0x24ac4e0439d8152 0xad42e987e5127e 0x11bc5914af9856e 0x1f7449f892b16cb) (w 0x24ae15b82b515f2 0xe7257cc0b10499 0x1f43e680a91256 0x2a606a88e480fb)) (q (w 0x28ec2e3439d87a6 0x28ee11886469257 0xcba03ec07d0fc1 0x21e25b4c3b105b6) (w 0xb741fb48798022 0x2ba5c1c0db16e7 0x3e4063823d07b6 0x103c45880109737))) (q (q (w 0x2e8e1eb83f29163 0x21e25c0c0111701 0x2e0243cc3ad0fb2 0x3ec0724b818fb2) (w 0x1cb25d2c48301cb 0x2da4458472d80e6 0x22c603380fb0612 0x40a5b4c1f50a51)) (q (w 0xf5c5c64ba781ce 0x240e24089029753 0x2e02524ca4907cd 0x18e25d5c4810906) (w 0xa4c5104bad8c8e 0x288603d83328527 0x2496079892510d9 0xd841f8857b0b7d)))) (q (q (q (w 0x1cc1974baf86ba 0x234c5b787cc9763 0x2dbe3f2826f1536 0x1eb4149c2310525) (w 0x1f243f2872b16de 0x109c228845708b2 0xa4c3f24b6f893e 0xff44498aa48527)) (q (w 0x1eb413788d30f9a 0x1f243f2872b0526 0x114422b8459092e 0x119c15b82b5084e) (w 0x234c2454bb396de 0x2ed61378341067a 0x2ed42ea8b6f12da 0x2dac3ee496d96de))) (q (q (w 0x2dbe2ea85d90fca 0x2ecc4b687ad094e 0x2e762738b9c92db 0x1f824aec28b12b9) (w 0x9c43ca496d92da 0xad429784d90322 0x166c32386b50572 0x136611882b9056e)) (q (w 0x108621082710fc1 0x2ece10d839f0a95 0x12942338b670809 0x252c21088d30f9a) (w 0xad429784d10d76 0x10863f082b9056e 0x1d2a5b3c26f0b25 0x119c15b82b5124a)))))) (q (q (q (q (q (w 0x2d7c5d587cd124b 0x25b63f0896d094a 0x234c3e68a090e95 0x1e545c581910d72) (w 0x1f744b6859709d2 0x10863f082b50842 0x10823a5c1f30a51 0x2c1a210c7e11536)) (q (w 0x1984580496d87b2 0x25b43e6838f16ee 0x3241584b778842 0x11141ea8b5b07e6) (w 0x164c1498b5e976b 0x109c224849b0e56 0x1f8454d84a08527 0x2ddc5da87c90526))) (q (q (w 0xa4e2d584210fc2 0x1eb42cd8b9d136d 0x16ac08e858f16de 0x2e2a08ec7e10526) (w 0x16c18f866111fa 0xe9c1d787c50e16 0xad408e82939702 0x476210838f0566)) (q (w 0xe3c15982b50525 0x1ad44528aa4863f 0x11243e4872b1716 0x15c42ba8425088a) (w 0x108418f811d00fa 0xad42238292823b 0x1084250838f0566 0x1f8408e87e50baa)))) (q (q (q (w 0x4745d58ba0823b 0x9b449287ac823b 0x1764274858e8527 0x111c3e3431f8fc2) (w 0x1c2e3ee8b6b0fca 0x16642d389430add 0x8c42c784e30e16 0xae415b826d0f5a)) (q (w 0x1e543f0831f0fba 0x15be3f08593023a 0x15bc385c5d512a5 0x4743ca87e1063e) (w 0x1c2c1388592863f 0x10843f0831f10f2 0x2c0218fc11d0f2a 0xc4426886bb0cd2))) (q (q (w 0xad629782b9056a 0x136421284470fc9 0xe9c44687ad1702 0x1f415a87c51166) (w 0x4743ca8421071e 0x1f8418f85750ae2 0x13662cd89ce8573 0x1f943e4872b0f5a)) (q (w 0x111c222844904da 0x21e427484250b2e 0x108403e82b90fba 0x15d42b8811d0f2a) (w 0x1f8454d87e1063e 0x1f1415a87dc80fb 0xa4c2cb888d09d2 0x161c3e6807d0932))))) (q (q (q (q (w 0x1f8408e8795063e 0xad203ec421071e 0x1f741d887c5071e 0x1f6210807d076a) (w 0x152a08ec27111a5 0xa1c2db42938432 0xae6143824a856b 0x1c1218fc64115bd)) (q (w 0x35446e442180f6 0x15be041809c884b 0xa7c46543b98772 0x1cae572868a8e17) (w 0x2db23e4c1a109e1 0xc34203407d80fa 0x2496073826490f3 0x102a4a1c0db11b9))) (q (q (w 0x2e1c262495387b2 0x2a6e2bf89cf8992 0x2ea2552c3bb0669 0x19c0844adf8192) (w 0x2c06073810495cb 0x2d7e233838f0945 0x2aca5b6c5d71195 0x191a559c4b5084e)) (q (w 0x174c2c84b6f848e 0x2dde22983f08b23 0x96a5c0c0db04b5 0x4225c3c17d018e) (w 0xcc0854b8b80f6 0x10840834b9d8056 0x128e23384a28843 0x19da0f7c1ef0309)))) (q (q (q (w 0x200c008800b002a 0x31c06b86769743 0x246424789309757 0x8ec12b4bb58b36) (w 0x6941904bb782fa 0xcea5dcca5305ee 0x6125ddc35b0822 0x13140f68bbd806a)) (q (w 0x16fc2bc8bbf898e 0x2f062e9851b1196 0x2f0e0a781470e05 0x2b3e0eb8299159d) (w 0x2f1605b80bf0be1 0x240a373c4350dcd 0x42481c44707b2 0x2eea5e3c3a70762))) (q (q (w 0x9342d880210be2 0x9325e4c24b0b66 0x114445646e38dc6 0x92c0f085b6915b) (w 0x786429862d0522 0x8641308637150d 0x1acc5434bcb8f0e 0x1e1c17b821909aa)) (q (w 0x2f360ac815509b6 0xae60a981570571 0x2f3e31f894b108d 0x51c3a14bd181e6) (w 0x2f5632582ae97a7 0x98432086ff10b1 0x1e1c2cd815702aa 0x51c3bd4bd78bb2))))))))) (q (q (q (q (q (q (q (q (w 0x2f5e3a18bd717b3 0x2f5c3c785d517b1 0x2f4c3bd4bd78e86 0xf1c3444bd38bb2) (w 0x294c44f84028d13 0x1be42e64bd985ee 0x864543466d8cda 0x2f76178840297b7)) (q (w 0x13524f7c9ef09a9 0x2f7e0ac815505ee 0xb0c1648a310ee5 0x1aa432384b9078a) (w 0x2f860ac815302ae 0x12e242dc0e310b5 0x5640a98be38592 0x2f9e2ea88d297cb))) (q (q (w 0x9bc3c54be98f16 0x250a5f4cbe917d7 0x139c3c34bed88a6 0x134c5ef852f0ede) (w 0x2b6c5f7c15902aa 0x55c0aa85d50b2e 0x96a5f4cbe90eee 0x3cc3a14bf18b06)) (q (w 0x2fac5f4878a8e87 0x5542378bd897d3 0x2fae20e869297b3 0xc8c3b980551199) (w 0x39c35d866912ea 0x2f6452982f70736 0x13a43b7877f0f0e 0x1dec0aa84ed09c6)))) (q (q (q (w 0x9b4469877717d2 0x165a466c26d0b2e 0x2f7c3b74bd984de 0x2a1c10c878709ce) (w 0x1d8c31e85f50d72 0x23365a98bd9119a 0x9bc46688d30eed 0x139451b48cd8f16)) (q (w 0x174c3c34a3782fa 0x1ae4269852f0f16 0x55c0aa82610c7a 0x2f2a466c8cd02b2) (w 0x2a1e0ab81550ba6 0x234a52dca5b09a5 0x18ec2e54bcb84de 0x5542cd826117d3))) (q (q (w 0x2fce466878f02ae 0x236a5fac36505d1 0x2f843b74bf784de 0x177c26d84e70efe) (w 0x9bc2c385930b2a 0x1234466878f0b36 0x5540ab82610c72 0x1764297878697c3)) (q (w 0x2f843bd88d317f3 0x165a5f0c26f17e6 0x2fbc2cd85cb17f2 0x18f432086b90dfe) (w 0x1ddc466878f16a6 0x2e025f7c26f17c2 0x17225f9c5950aee 0x24c25fcc59b08de))))) (q (q (q (q (w 0x1e3c2cd815702aa 0x2f843bb846f119a 0x21ba466cbef0ef6 0x23343c54be1886a) (w 0x1d9c31682b8919b 0x18e45a84bef919a 0x13125a8c15517de 0x23fc5f24bef86c2)) (q (w 0x1dbc3bf8a5317f7 0x2ff60aa84e709b6 0x1af45ffc64116a5 0x18e44a34c0197be) (w 0x55c0aa85990c8e 0x300e466876702b2 0xb0c178838f0659 0xf8c46f846f1202))) (q (q (w 0x170c22d84270ef6 0x92c05e827b0e46 0x229435186ff049e 0x18e431f86410c5a) (w 0x554600876f128e 0x1d9c601815302ae 0x2d443c783c7119a 0x240642889468ef7)) (q (w 0x300e5ed8c018c2e 0x1d8c3bd8bfd0f0e 0x1d9c3c5815504e2 0x17d45ed4c05919a) (w 0x2ff45a987870c7a 0x2f7a3bdc78b0ef6 0x13b43bf876f17f6 0x1dec3b1859709c6)))) (q (q (q (w 0x1dba3bdc78b180a 0x2f5c3bd4b53979a 0x19044a3477b8f16 0x1c8a5edc6bd179b) (w 0x9ec14285c308c2 0x98431c862d0496 0x54c0ab81550ae2 0x1dec3b988cd0ece)) (q (w 0x2f7e2c78b510f1e 0x2f7a5fdc0b11389 0x13845a94bdf97ae 0x2e542c94b5397be) (w 0x12e40588bd70586 0x1ad42fd86a9049e 0x1dfc52982710d7a 0x55427684e30ede))) (q (q (w 0x1d9c0ac815302ae 0x1dec3b98bdf119a 0x92c480862a972b 0x5542bd85c104f6) (w 0x2e543b18a8702ae 0x12dc2828b510f1e 0x54c0ac8bff0d62 0x992480c8cd0ece)) (q (w 0x93c31588510e86 0xb0c48083f50162 0x5545ff86b10972 0x1dcc0ac815302ae) (w 0x1d0e46687670ef6 0x1d8c3a18b530efd 0x1ec0814743972a 0x24061c284a68ef7)))))) (q (q (q (q (q (w 0x1e2a543c5a10c8d 0x23ac1f247438e86 0x2f945e686b096a3 0x136c273877f0ede) (w 0x1ddc2c381550b1e 0x2f5c46687670e86 0x12e418a84d496a7 0x23f42fa86ad0352)) (q (w 0x54c0aa862b0c62 0x2394391415982b2 0x93c3c782850162 0x1dbc0ac82b90496) (w 0x29c426d84e70efe 0x1d9c0a9815717a6 0x2d4c3b983d3119a 0x236a0a9c7430eee))) (q (q (w 0x54c3b184e904e2 0x17aa0a9c7430eee 0x1d8a0abc287086a 0x1d9c0aa811d1806) (w 0x1e1c3a18777119a 0xba20a9cbd702a6 0x115c4954155806a 0xae61e084a482b3)) (q (w 0x1e2a391c3b5094d 0x278c4ee415382a6 0x1d8e1b58b688e87 0x2eaa3b3c3d31731) (w 0xd7c5d7476f81b6 0x1dde2e988868ee7 0x2e1a3bfc4f51775 0x9bc5f9478784d6)))) (q (q (q (w 0x1b6622586d88f17 0x2a223c7c00d163d 0xd4c1a8488789ea 0xdee23d837a86a3) (w 0x121624283470911 0x2b5a244c23d0f0d 0x136c5e0478787ae 0x24ae2378b0e919b)) (q (w 0x2ba21bdc39306f5 0xcea544c3310066 0x252256bc4290866 0x116c38549498956) (w 0x38443388e28e17 0x2dbc1f348e388c2 0x2d4e0c88bcc963f 0x6440fd85fd034d))) (q (q (w 0x10404f85ee83f7 0x93c25c82650046 0x185c31686a910a2 0x12ac03e82310c32) (w 0x17f60a9819102d6 0xb4c2ce83cb0ce1 0xd642a285170bde 0x12dc3ed801f062a)) (q (w 0xf45a986b10972 0x1afc2fe81a9034e 0x1f431381c30cba 0x12ac0c884d51222) (w 0x13dc0b5823103f6 0x19c20fdc1530226 0x19c21e8c5a507a2 0x19542cf82d3053a))))) (q (q (q (q (w 0x54c1ac866f1552 0x178c1e48a7c85a7 0xb4c2d283d10ce2 0xd642a281dd03f6) (w 0x1ac425c84b7062a 0x13dc488807d16a6 0x6a401e81a70226 0x54c255819109aa)) (q (w 0xf1c346883e85a7 0xf460b8824e862b 0xf1c16489e707c5 0x17f60a98b2c8a2f) (w 0x9ec1f288eb04a1 0x19762df85c1084e 0x294a338c4e90b21 0x2ee425c468d8cfe))) (q (q (w 0x1a0c47e89810d5a 0x12ac1e389630cfa 0x28c45948b808fb7 0x36c2c985750aee) (w 0xd8c0aa491184de 0x146c3bb84c5098e 0xf9c5e28ad682ab 0x12e24f3c15312c6)) (q (w 0x134a53ec24f1726 0x13041754945928a 0xbdc26844c1806a 0x2b02596c4ab1653) (w 0x9ac5814ac1904e 0x2da617b84009607 0x2e1e076823904c9 0x229421e896907c5)))) (q (q (q (w 0x181c060496990a6 0xc8a060c1530bc6 0x2e56179895706e6 0x412589c0d71625) (w 0x1d4a5ccc0f9018e 0xf725d5c47508de 0x28725d7c0f308fa 0x52c390493d927a)) (q (w 0x514380414b8e06 0x2ed20a0c14b0282 0x1b5a0a2c231050e 0x1c64008800b002a) (w 0x1c0648084a08297 0x240607680f50181 0x151c2a581dd110d 0x8c457382ae976b))) (q (q (w 0x98401f80f695cf 0x1f3c3c340f784c6 0x12c20440cf819e 0x27842e74047808e) (w 0xd6428588d08f9f 0x27860a984b9096e 0x2eee2d084770b91 0x54c23b847b11a1)) (q (w 0x1bc432982ae9783 0xedc1d7800a979b 0x161c2e9858e97a7 0x27de0a989f697af) (w 0x632374c1530dd1 0x54c2f1418d82a6 0xe0a980028bc7 0xa722f3c1530bcd))))))) (q (q (q (q (q (q (w 0x54c2f8429d82a6 0x17a60a985e88be3 0x189a2f7c1530bdd 0x54c314462782a6) (w 0x18960a986248c53 0x2b320e1c1530385 0x54c4684acd82a6 0x1b8e0a986e291a3)) (q (w 0x2f125e4c1531791 0x174c402415382a6 0x3443f14bc59012 0x106c2434bdf818a) (w 0x13a42768a2c97cb 0x20340b5879c945b 0x13b403d81be97e7 0x2ffe03b81b697fb))) (q (q (w 0x300e255852f14b5 0x1852602c5e30bfd 0x173a30ac1730bde 0xe6c3e74c0788f6) (w 0x302e1cd854a9813 0x5400580110d89 0x17c419d4c0d903a 0xe44179831a981f)) (q (w 0x14ec5f489468723 0x5ac1274c11832a 0x7d40f9813a9827 0x9340108614982b) (w 0x73c15146158496 0x11a43374c17838a 0xa145c24c1988da 0x306e1628c0e970b)))) (q (q (q (w 0xfda174cb9d05d1 0x1be25cec2df01b2 0x6442e581a70c36 0x170260ec59b0a5e) (w 0x1a4260fc4fd0a06 0x11bc18a4c2181e6 0x308e60f8836862b 0x309608480a50215)) (q (w 0x303a613c6370355 0x2162614c0ed01ea 0x14bc0994c2b8b36 0x211423c89f6985b) (w 0x8fc2c24c2f8b96 0x309417480db07da 0x20d427085890216 0x58c02a84c70996))) (q (q (w 0x75428181a70356 0x1e9428084fd0686 0xfb62c38b1c847f 0x161c13c83d310f1) (w 0x21e628788d08b0b 0x2ca2618c4e10b2d 0xbc43324c338ad6 0x30de4288386986b)) (q (w 0xb243ed4c398c2e 0x30f661c81a69877 0x26b261fc2f70635 0x2e3c39d4c4181b6) (w 0x140c2df4c43906e 0x2ef42624c4589fa 0x13f40e58bbd898e 0x3b41ff4c478a02))))) (q (q (q (q (w 0x280e0278a029893 0x2402625c27b04b9 0x1d6a626c3e30046 0x314640e8c4f828e) (w 0x314e2378b630805 0x308e13d82871845 0x304217843f0cdd 0x22bc26340c18bd2)) (q (w 0x13f40ea81d1104e 0x34c39d41d58a02 0xa141438c428e77 0x22be27e850304f6) (w 0x99a621c051061d 0xa0c3144c5587f6 0x212c41f4c5784fa 0xaba62cc84f10e2))) (q (q (w 0x6c40854895912a 0x6c6138878b01b6 0x166c422847b1791 0x13ce11887d909e6) (w 0x17544188b651039 0x214c27988370ba6 0x3b407a88710c5a 0xabc573864b0c9a)) (q (w 0x20440d887bd115e 0x9c42cb820711b6 0x13ce2ea8c508363 0x20d413888af8b2e) (w 0x14e40a9877e96cb 0x9342d88a59032e 0x214c4a385cb0b9a 0x193442888710c5a)))) (q (q (q (w 0x166c11882af0c96 0x2d9441b8bc9850e 0x6c440182070fb2 0x5ec0dd4b65906a) (w 0x34c1534c5b80e2 0x1d6a62ec25704b6 0x1fca62fc8371396 0x1dc23787cf131e)) (q (w 0x8b440e852f1256 0x317c2e985d51062 0x7542568c5b05de 0x20441e38b650f7a) (w 0x6c440185950b0e 0x7440e582710b2e 0x6c641a82070686 0x263e0c8816b1879))) (q (q (w 0x1fcc5b2c0790665 0x204446f82f105ee 0x17642aa8587103a 0x155613785970b2a) (w 0x81c413898f0f7a 0x7440e5822b0452 0x311a46fc7a50322 0x1e940c888df0aaa)) (q (w 0x7440e5822b0452 0x8cc11a818c8aab 0x20d40d8855491bf 0x155616489488363) (w 0x289a02fcc0500bd 0x1892513c30101ea 0x10b42d74c058c26 0x2aac1304c3d8b3a)))))) (q (q (q (q (q (w 0x316e32088fd1557 0x140c157827b0b81 0x9bc3de4c5f89fa 0x1d6a630c207131e) (w 0x31843d2475b88fa 0x72c11584db104e 0x422630c1b103a2 0x15435e86410d0a)) (q (w 0x31840c88ad114a6 0x136c41387a5040e 0x8ac2a08a0f05ee 0x1a160d881d10396) (w 0x81c4c78bcb0f79 0x136c41385530f4a 0x6c40e881cb0456 0x31420e5c6851022))) (q (q (w 0x81c61688371612 0x20c42718827036a 0x161c0d881cb09d2 0x200c1e389628d0b) (w 0x3114213880388a6 0x207428388370baa 0x22943638c0b0a92 0x81c59486b511fa)) (q (w 0x209c25584ed0fe6 0x13a4418852f09c6 0x20420d8c1b10396 0x95a0d8c1b10d0a) (w 0x6c441a41cb8aee 0x1a163208c548363 0x67a622c53311a1 0x6c40d781d11406)))) (q (q (q (w 0x31462ec8c50835f 0x6c40e881af0335 0x253c3598a468337 0x1e941c387bc835f) (w 0x2f520d8c27104de 0x6c43d288510432 0x20dc60f827b04e2 0x13fc0cd85591062)) (q (w 0x1db441341b189fa 0x9bc3d287bd188e 0x156441881b104e2 0x165c27e84ff0336) (w 0x8644c788268363 0x9bc3d28c470f7a 0x174c41888af04e2 0x8643d241d18362))) (q (q (w 0x98c04f86148ab3 0x65c1188387049a 0xa1c4a3895d143a 0x1bfc2fd86410b36) (w 0x27e61586f710a6 0x287415781d50ab1 0xa3439d8b9e83ab 0x27c3de857704f6)) (q (w 0x313c40e85d91062 0x1f640d881d1106e 0x214c04f87bd03aa 0x30ac37f86f70ca6) (w 0x166c2ec88310fb2 0x20dc0d88c4f103a 0x21c461541d583a2 0x166c50e85598dca))))) (q (q (q (q (w 0x26dc3de82870d67 0x20742ec883103aa 0x6c40e88837189e 0x209c4d58c468363) (w 0x6c60ea89b70362 0x2bba0e8c16304a1 0x1bac37688fd0d56 0x2ca20eac4ab0dca)) (q (w 0x24a435b883f0ad2 0x1cee2378bf90df2 0x1f661cd846f0925 0x2072457c3c707c5) (w 0x229435187d91006 0x109c59686b50d76 0x234c40847d98a5e 0x140c2df87d91007))) (q (q (w 0x1fcc271882709fa 0x6c4274883109da 0x1ae437d88588a07 0x2cb440147d98b36) (w 0x140c41b852f0fb2 0x13a441884ed0fe6 0x140e0d884e3104e 0xc6a401c8c91651)) (q (w 0x11924a7c4b512ee 0x25de1f883f501aa 0x13ce3d284f30a05 0x1b3425a83130a8d) (w 0x30ac37b86fb0d52 0x20dc28387d90cca 0x20c4255852f09e6 0x13b427488270fe6)))) (q (q (q (w 0xc4e0d887a509c6 0x283c40882f7123e 0x85c56844f38362 0x20741e0871900b6) (w 0xc4c40882f709e6 0x6c426d8827141e 0x13f441884ff0aba 0x20c462888d30336)) (q (w 0x142c28488d08337 0x13fe47e85f889e7 0x218c281c8650f5d 0x25944b14719908a) (w 0x219649689dc8f5f 0xc4c4b2c2191859 0x2c2441b819b104e 0xaba4d5cc4f103a))) (q (q (w 0x2a143298a0f84f6 0x30b43de86bd106e 0x6c42c4898f0bf2 0xc4c0cd82190a82) (w 0x2ca24d5c9ab104e 0x219437c85690d6e 0x219617b852f13ba 0x8fa3adc59b0eb6)) (q (w 0x1bfc31081a10322 0xc4c0cd821913ba 0x20dc2cd89ab0b26 0x8fe627881d1612) (w 0x30740b182e90995 0x86428084fd0686 0xd2411f84670b0a 0x26ac27083130336)))))))) (q (q (q (q (q (q (q (w 0x207458488370362 0x1d6c408423f989e 0x66c5848837047e 0x13843f98c4f103a) (w 0x317a11fc1b11356 0x27fc35e88370ca6 0x20440c882f709ae 0x14bc11f85890b0e)) (q (w 0x6c44d584e10fe6 0x66e189819b0432 0xe1c11fc8a10495 0x5ac12542e98462) (w 0xabc61b864a8627 0xd265e68a1c8687 0x30ac27ec8b5055d 0x1d6e026830c8a03))) (q (q (w 0x209c1c3816b047d 0x308c13887a509b6 0x1ef411881b10b1a 0xd0a11fc19b04de) (w 0x8fc41887f38432 0x9bc3d287bd1846 0x6c40cd858d04e2 0x6c616483e68337)) (q (w 0x98211fc2330495 0x14e42e447a5846e 0x11dc1fe47bd88e6 0x1afa408c2f7079a) (w 0x63426a481d8386 0x5b416884b8904f 0x20de1de849e9063 0x16c245ac2190a99)))) (q (q (q (w 0x27722cfc59f0502 0x85415749ab8b36 0xd4c2a64ad18516 0x2836506885895df) (w 0xf1c4b44bcd8a5e 0x9440b286e892d3 0x66e0cd883497f3 0x134a06fc0df1329)) (q (w 0x14bc4ee88358ac6 0x307607a85e8932b 0x307e15781a3128d 0x1822513c197144d) (w 0x6da001c0f70006 0x17a207bc18902c6 0x59c3134609817e 0xdf41b9854a9847))) (q (q (w 0x4a609482ae988f 0x242a520c28d1481 0x2ac41f1490b8bae 0x1a642214ab1859e) (w 0xce42214c4f8c86 0x144e28985b08673 0x20ba385c5d70e15 0x13ec4c94c518a8e)) (q (w 0x133c2e74c5589ea 0x166c4b4833a899f 0x94262fc47708f6 0x144a630c28302de) (w 0x68c52345138516 0x318e09f84428347 0x319616582f3181d 0x2ec217843f181d))))) (q (q (q (q (w 0x2afe00d8abe8177 0x319e27d84f90da5 0xdc61b883790a8d 0x942105c20b0c49) (w 0x1d221bcc1650506 0x5940c54b27964e 0xb52634c16b0462 0x1a64311865b05e6)) (q (w 0xb561ab84430d2e 0x196e21e842d0cdd 0x1cba105c2130415 0x6a2109c7ed08b6) (w 0x189410581f900be 0x8fa02fc07d0bd2 0xcdc19c41f98502 0x63402f81a68417))) (q (q (w 0x1694369405f80fa 0xd5c2fe423f8c4a 0x16ba19bc3e507ce 0x1a6463143398ace) (w 0x74453645a58c86 0x146c5b685d704f6 0x206c22d873883a3 0xb1417c8c648c87)) (q (w 0x2db622d88c48d33 0x2bbe627835b15dd 0x2bba0f7c02f03dd 0xaba577cc470822) (w 0x90c3694c638506 0x59414782508487 0x100407685e2851f 0xd5c22182d50d2e)))) (q (q (q (w 0x28e07680a28887 0xc8234bc0ed0801 0x1d22632c2f900ae 0x2d405d4c6b88fa) (w 0x2ee0768a8a816b 0x17c4012801f0351 0x14940c24a8b970e 0x75e0cd81d698db)) (q (w 0xa622f9c19b0be5 0x66c4b942998336 0x24de0cd893692e7 0xa5a0f5c19b03d5) (w 0x66c00542978336 0x460cd80108017 0x2bd200ac19b0029 0x66c5644af58336))) (q (q (w 0x22c60cd88b09593 0x2b3a5e3c19b178d 0x66c5e94acf8336 0x2f4e00586d48337) (w 0x308a637c0150d29 0xdcc18d4c238bde 0x224c5b4437386ee 0x1ec2758aa486ef)) (q (w 0x2f4e0088bd2954b 0x56c12d4c71802a 0x5432f4c7382be 0x1fc01b4c758016) (w 0x31e62b3824a98ef 0x31be005801118dd 0x92c30a81db055d 0x9f414186268c2b)))))) (q (q (q (q (q (w 0x31f6146872698f7 0x10023ebc07b0fad 0x12ac25c4c7f85f2 0x1c9c09f87469903) (w 0x1cdc09f87569907 0x2040418526990b 0x31fa040c13b0b8a 0x1dc0854c8781ea)) (q (w 0x322e09f87269913 0x1d22646c1430e11 0x3443624c8f81e6 0x3c463f4c91818a) (w 0x1c1c41b879898ff 0x32561fc8baa9927 0x2042e2836b010d 0x97c2be81771216))) (q (q (w 0x210c5818b790276 0x206135829f01a6 0x2c00a8011002d 0xdae0a7870e810f) (w 0x1c438b84890dad 0x1d5a387c06500ee 0x157a421c74f12c6 0xcda2afc3bb09d6)) (q (w 0x5bc125490b804a 0x50c38f4c978506 0x31d60088c749933 0x6da64dc2d1181d) (w 0x306a64ec19900ca 0x11f43a34c1b8596 0x328623e8754993f 0x328e594856310b1)))) (q (q (q (w 0x1aa445284ab1561 0x2a8e55182ae994b 0x196a653c5370a91 0xf8c05b80bf0bd2) (w 0x12c42fe4ca987ce 0xf9c1278357004a 0x26b606989ac9957 0x32b65b4889f14a5)) (q (w 0x2da2657c6890e9d 0x1cac5b4489f913e 0x20b453784b88e57 0x32ce0a680169963) (w 0x20824dcc9b90f6d 0x1d7a65ac73f029a 0xd5c6274cb788fa 0x166c146896e86af))) (q (q (w 0x2bfe57f873e92df 0x168429b853513c1 0x28a44e64cb98ac6 0x1bf44ca4cbb88fa) (w 0x32f6347894b0d72 0x27ce3dc868d13e5 0x287265fc4e30b29 0x1c7441c87d31102)) (q (w 0x32b2660c21d043e 0x1ebc52c4cc38312 0x2f02662c28d0882 0x11243864cc7846e) (w 0xebc1db870c9993 0x6dc4c08b7c9997 0x2da40b181890d1e 0x87c17b8689195a))))) (q (q (q (q (w 0x1c725bec2c9078e 0x1b340db87d300ee 0x33044f486ed02c6 0x158c39549e9943a) (w 0x27a2395c2c9078e 0x20e4283872b1986 0xf1c13d897316fa 0x58c344472b8f1a)) (q (w 0x34c395825f13d3 0x2df64d687f701ce 0x3cc11e872b1605 0x1c4032875f0fc6) (w 0x26b43fb80d30202 0x87c0df472b96fa 0x33060a3875e96fb 0x1cac57f4cc39042))) (q (q (w 0x33360a6873e8e57 0x313a667c3c1094d 0x3dc6564cd1859e 0x3de10f83c70d12) (w 0x8f406389e904b5 0x3dc03880650fc6 0x3de3fb878d052e 0x27a62378b63108d)) (q (w 0x13ac2af82030379 0xa5c07b821f00f6 0x32ea07bc5d70f1a 0x175c07b85c30b32) (w 0x80e09f873e81ef 0x3de07980f708b6 0xdde1e3837712c5 0x157e3af829f0405)))) (q (q (q (w 0x104c29a8ab10b49 0x1bf44e685cf0ac6 0x1a2c4a588a50d52 0x104e1e3847d108e) (w 0x29dc2e781631971 0x1aa437e825f139a 0x27b4345894b0162 0x1f4209847d108e)) (q (w 0x157c41c875f01e6 0x1d7c41e882101ee 0x3de395875f028e 0x2da44a586fd1855) (w 0xf1c5b44413878e 0x1c3c10e81b68abf 0x50c415817d0e3a 0x1a4c32082690312))) (q (q (w 0x9a6117875f0abe 0x1fdc12f825b12e6 0x5f43c689ad01a6 0x157e220873f1056) (w 0x25cc3fb826904b5 0x5f43c689ad01a6 0x1fda134caff1056 0x16dc2828a05146e)) (q (w 0x1cfc47b828d0dde 0x2de405880d3145e 0x157c41583c704d2 0x157e079875e84d3) (w 0x288a134c0f704d2 0x5f457f85a5853e 0x75a387c83d1056 0x261c0eb45258a4a))))))) (q (q (q (q (q (q (w 0x3dc134870e8e57 0x2edc51a872a81ef 0x6ec0df81fd052e 0x1c3e3d785b284d3) (w 0x13a416483250d39 0x1a5433a834b0296 0x1dc1a2833f136e 0x2cac2bb823d00aa)) (q (w 0x108c639825b0216 0x3314390414b81a6 0x165a192c3c71396 0x1ebe274872b8bb2) (w 0xc9619289cb0e9d 0x213c4388baf0ec1 0x321c60380b4930f 0x252c37d896307ce))) (q (q (w 0x1ad435d86b9114a 0x2d617b852f0cca 0x1fe453787411076 0x12b41e3814b064a) (w 0x272c657414b8f5e 0x1a243fc4a2381ce 0x34c08280e71446 0x4fc3b04a2382c6)) (q (w 0x288c1928a2f8e82 0x52e07b807d0296 0x2df2192c9711351 0xc543aa497189d2) (w 0x288e4e5874f1396 0x268c3f64a358296 0x1cbc0a687ec946f 0xcec51385f09563)))) (q (q (q (w 0x19434a4b7d9082 0x24ac41d4bb780e2 0x25cc11e8bb712e2 0x208c3c8825f04b6) (w 0x29a4423497181a6 0x11bc2e686f91252 0x32c44c386a6980f 0x58c2568c070ac6)) (q (w 0x208c3fc83c712e2 0x75c11d8b0292e3 0x25c44cd498792e6 0x3dc0a58a351046) (w 0x8f4209869c8297 0x5f4244867504b6 0x39c06989cb0eae 0x4143d78b2b0846))) (q (q (w 0x51c3ab441381a6 0x288a4cdc81912e3 0x104e0a580f70826 0x96c263823b16b9) (w 0x5f42718b790b02 0x166c2ac85b29447 0x206251ac7af1052 0x110451a8b5d829a)) (q (w 0x97c511827b0e6e 0xf1c4b787369447 0x13245fa84c692df 0x25bc27189b70ae6) (w 0x2d7439b496f87be 0x2c406b896e946b 0x3dc0a584131446 0x25be4e587568827))))) (q (q (q (q (w 0x104e0a5841302fa 0x25ce069897304bd 0x26dc2cb85730be5 0x20b42448bb709c6) (w 0x52e07b814b0826 0x67a177c2ef0669 0x96c0fe8a8900a6 0x1ec2768bfd0376)) (q (w 0xbba029cb910aee 0xbbe574833d0706 0xbbc18780510211 0x104e029817b15d2) (w 0x1ec2b985970be6 0xf7c0a584ed1722 0x2d20a5c0f707f2 0x1fb439a881f0592))) (q (q (w 0x199459c40b5878e 0x2a3425c84b50722 0x1aa465289810d72 0x20fc345868f114a) (w 0xf1c16484ab05ee 0x5343974a2388de 0x1f405a8a231513 0x16942d584e9016b)) (q (w 0x288e12d85771612 0x2c2451185910169 0x16942d5825b0aee 0xd84245849c9447) (w 0x1f1c2df833d0682 0xbdc332875c951b 0x23f44388baf0e9e 0x109c1f2867d109e)))) (q (q (q (w 0x1ebc5848571151a 0x2ce61e383f90baa 0x2de627485d30b2d 0x2ce42d285ab016a) (w 0x2d72511ca230162 0x1cdc12d85771612 0x52438b4baf8b4a 0x2a1414b8c9d043a)) (q (w 0x1e042ea87af1612 0x1cdc5ae85a50e6e 0x31c06b86730b4a 0x1b2a38bca23175e) (w 0x302365ca2511e6 0xc844b183730036 0x213c33488f712ae 0x3b407a86a70d5e))) (q (q (w 0xbdc5a086890972 0x6e16483c70956 0x2782060c16300fa 0x24a42d185a11082) (w 0x1bdc37c86470d52 0x2c0c2e781f7045e 0x11bc297829f130e 0x16ac03e83c7016a)) (q (w 0x12ac0bb816302b6 0x1fd458487ed0e2e 0x52c38b80c10ce2 0x53439e40b581ee) (w 0x165c0d9810a91e7 0x4fc3a749878baa 0xa7c060872f1447 0x52c38b80b5117e)))))) (q (q (q (q (q (w 0xf1c5a040b581ee 0x2c40698b391562 0x52c38b8163016a 0x24ac3f740b581ee) (w 0x19c44148b091032 0x261c5ae40c1878e 0x19c645f829f0e6e 0x2d742ea87af1509)) (q (w 0x19c406982550e6e 0x3dc38b80b50182 0x23ec13440b58296 0xb0442e40c182fa) (w 0x1224060807100ca 0xf7c05a84e302fa 0x104a05ac14b01ee 0x2d4276807b0182))) (q (q (w 0x3dc1fc83df0296 0x3de27489e4816b 0x2cb418d852d0c5d 0x18e4131414b85ee) (w 0x76e0ed854884ab 0x7cc1b280f70a51 0x97c26484c70aee 0x5f4271858104b6)) (q (w 0x131c0198bf481ef 0x15cc2bb825b0992 0xc040cb86908067 0x98c2b385ca84d3) (w 0x160656c8a468827 0x1d2a317c87d0ea9 0x1324338c4c705b6 0xdfc53985730396)))) (q (q (q (w 0x134a38bc17d09da 0x21e242ec533032a 0x175444648798a1a 0x272e4e58748930f) (w 0x6fc0cfc1fd033d 0x116400a49e58376 0x272c3e14a258892 0x28441f149cb816a)) (q (w 0x23dc2b189ba9423 0x26ee28383e31422 0x1994213867f07c5 0x1efc54687b912ce) (w 0x165c5bc857109c6 0x1f7c1e383f91612 0x1d2233fc9870baa 0x19fc4e54ab190fa))) (q (q (w 0x2c9a581c0b50f82 0x1efc59186f91252 0x272c3e0846f16f2 0x2d605a8b030f6e) (w 0x1b524e5cab307c5 0x1d7a559ca1b184a 0x2d41368b0390fa 0x2d40d0889a964f)) (q (w 0x258c4498c86816b 0x1bbc2d74893878e 0xf8c50888f70ac6 0x1d7a59cc511059e) (w 0x275a5a0c3c714ae 0x1a3c4a586b90dfa 0xbf423d853907fa 0x5f401988f893af))))) (q (q (q (q (w 0x141450848f989c6 0x23f416484ab0296 0x258c34189810cfa 0x1164664414b878e) (w 0x23e613688f89423 0x2d762248a2517a5 0x190435c8c3304c5 0x2ebe5b486930d1e)) (q (w 0x2f4e223845718e1 0x1a2434588a5163d 0x12ac16483c716d2 0xf9c12384b88d13) (w 0x91e45286a90c8e 0x54c25cc17111dd 0x10f432d833b0bd2 0xbcc4a84b1f885a))) (q (q (w 0x3d458f895188f6 0x2fd616483c701da 0x31840b88aa30dc5 0x1bdc34385fb04a2) (w 0x2fd45a04bfd8c9a 0x1f841e387f70e1e 0x98a5a0c59b050e 0x1f5c11882f11362)) (q (w 0x29223ebc0b5078e 0x1dec11882c30162 0x24145fe49b1954a 0x39c4d84aa587ce) (w 0x2d0414383c70fae 0x1d7a3ebc82b016a 0x2aec3724b419386 0x2aee11883c7143a)))) (q (q (q (w 0x18045ca87d300b9 0x179c4dd8b1f0fee 0x2c405f84b10ef6 0x24bc366824d0496) (w 0x1bb42fd884f0da6 0x287437886e50dd6 0xf1c14387e10342 0x176a258c0b50462)) (q (w 0x295a369c83d0fae 0x2c43ae810501ce 0x25ac1f347d7878e 0x1bdc07388a51716) (w 0x1f5c3ae89cd14ae 0x2aec05a47d7878e 0x329a4b5c0b5050e 0x25ac3eb49cd841e))) (q (q (w 0x9c42ec87d78b36 0x2aee43e876092d7 0xcc419a8383061d 0x1b4c4b58aba963f) (w 0x25ae17b86648da7 0xf9c47a82430cf9 0x11ec17e83808487 0x15162a289928703)) (q (w 0x1b4e369896f1059 0x1c324b7c1430e39 0x252c5b44b958762 0x8c41e382630c7e) (w 0x192c63f861497fb 0x18fc428862d1296 0x270c3c280b70c72 0x1852603c231078e)))))))))) (q (q (q (q (q (w 0x306a619c6530bf6 0x1bc46548a59085a 0x3b44a88c330d0e 0xa1c1e38bfd01ea) (w 0x301c3af4bfd8462 0x1f8425681a10fee 0x54a603c0b5050e 0x1ae44a5824d144e)) (q (w 0x18f431f862d18be 0xa1c1318a4f0c72 0x1f840738c5f8462 0x176a630c83d016a) (w 0x2d414383c71362 0x3184369883d180e 0x2d403e8c5e980f 0x6845fe4c6181ce))) (q (q (w 0x27c3fa4c7380fa 0x9c46398b8b00fa 0x2582639c4ad016a 0x18b437886ff0c9a) (w 0x3d4076824d1866 0x25862cd82870462 0x17643698c6118e5 0x1dea369cabb180e)) (q (w 0x15cc2644abb8162 0x198c1c8833a980f 0x224c373859d02a6 0x10d459c82c90e1e) (w 0x12cc15a4893878e 0x18b442986e70496 0x31ce1188435050e 0x124c33d814f0745)))) (q (q (q (w 0x289c420846902a6 0x2fc05b83c716fa 0x31fe3698cc28747 0x306405b83010bd1) (w 0x22a4200884707ca 0xb4437286eb109e 0x1d7428389bb056a 0x10d40a3807d1672)) (q (w 0x51c3ab83c7016a 0x12bc2d849bb81ce 0x18b442986470496 0x2fd65fa870e895f) (w 0x6240de807b0fda 0xabc1308263040e 0x166c257864d0c72 0xa1c1e388190462))) (q (q (w 0x21d452c44af80fa 0xa1c64ec46f10eb 0x13a42578435016a 0x9c436980b50bbe) (w 0x2e2c3f644af98fe 0x2c45c48842994f 0xad437588a907ca 0x2d41e3875d0a0e)) (q (w 0x25c40a3843504e2 0x22a64fe8a469087 0x1b4c5c4c99d1045 0x2e12257c4af195f) (w 0x10de118843711d6 0x9c40d08bfd194d 0x1b4c63080b5095a 0x1b4e03e84af18fe))))) (q (q (w 0x270401f8c330dfd 0x2dc118814513d2 0x68421a82870bd6 0x2d425688eb80fa) (w 0x12be65784af0da6 0x18a460d8ad707c5 0xa0c13e830308d6 0x30cc32088a50dfa)) (w 0x3d4349868b1296 0x314c4c589d701da 0x2d411881a1078e 0x6d385ee))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,767548818697252899169624965124),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,262473816915562202595668164644),(25,611612505554079163135789801636),(32,196819158228999),(33,12027664488512367419431),(35,122060220211335),(41,616563056158162222707891314852),(47,49183585957740771079483117211096236036),(55,7674750854955835465861),(62,67),(64,9335065932171618623645),(66,66498963782544987180384389),(67,981897982155915292),(68,8154397711225463095432),(79,68727060578357),(80,10404368998033204142103),(81,129660504256460463429287955),(84,139102516822173),(86,117112082899092),(90,761166616981053492),(93,20804460563),(96,76473118411300978417803400),(103,7859213796492960931987),(111,1031445275242373253),(114,122060220784775),(123,623997043881724866057634914452),(126,14362534021),(137,196819964174377),(140,9224371956933029240979),(141,67076517937193),(142,140754200223913),(148,175925081907221),(153,563012083211083824),(160,10470162529),(162,68725986730022),(165,633898146454490646503098064969),(169,15089819494550180372486),(170,5132066196709777689115737057722552),(171,563003285439946772),(172,1153060607928934588),(185,10773348923201055662084),(186,10773348927599370608644),(194,810742502202318980),(195,1026915284316102788),(197,421967749281312230811522458248172875595780),(198,262463237744544753136515039236),(205,1013429776952729733),(206,11275657350),(207,11879637126),(209,13208364208263675584549),(215,4058738588918745473062),(216,12544240880419607224340),(225,1751958533056086060),(229,1112492474403037348),(232,6247608628430823146992894694826004),(234,14056927951404959309865),(235,102266259734690),(237,13577312605488510509093),(240,15385147558008279416877),(244,110513268105349),(245,633901471333153050184327495884),(247,98967322140813),(252,1387177408666705956),(253,13208323652227797712937),(257,16644276255),(261,12839492374438441771036),(262,4501514520122959978537),(265,9335047906772287815708),(287,8377615646859404097766704512614444),(289,2474704065155258334920596617863188),(291,1032478868728189097843257540661),(297,71335183677961894706487477),(298,27917697046),(308,47834258915335),(315,15975429839976319565850),(316,1121518367436087431),(327,11363433064927097757716),(329,1657386792661942313),(331,1139514621721690274),(332,1139514621251829917),(334,262468981064678267941168398340),(338,1135011022027194523),(340,191),(341,9335178533710866424028),(344,80273342496835),(346,1711436585126035509),(348,1153054010859307153),(349,887298196832829572),(350,896305396087570564),(351,950348591616016516),(352,124804368744580),(361,886454532365464780546823716868),(362,1382790498649770401601173323471359296974061572),(363,11953940565911115702276),(371,1026937276964864197),(372,32988905938980),(373,1026932878649892996),(374,1026937276696404100),(375,70126110207823037634510980),(385,20804157487),(389,1121531563320606945),(390,113263121064070),(391,117661570228358),(393,11363649245956354228265),(394,563003285574426697),(395,111225344864142638381924361),(399,20871757918),(402,940942028867029695485570678852),(411,56494218272293882079899336603882012676),(412,1711436585126035507),(413,15053020595190753755202),(415,923326993851793540),(417,32988905996329),(418,932334193106534532),(420,4612235519711112560688),(421,986377388634980484),(422,119860593524899),(424,4612235513113841639501),(427,2515281263158786803703399991230492),(436,5192923331458787924176897119510676),(437,109960827248712),(440,1657386792527716423),(441,1477232909882040388),(442,196819158704207),(443,3726656681889508171798),(444,1387137825308483604),(445,1860048774350102601),(447,1121531560635859113),(448,495449840919633942),(451,20804182057),(456,12101501009351378804804),(462,139102651064477),(465,267919560965806354222618799487077016426246378824835093),(476,8892253978219175354504),(481,1121528813937500375),(488,11363649242107861958661),(494,1720563080452825110),(502,1121522215726686392),(516,122060220711062),(519,1013428127551529110),(521,210027525554198),(522,1531276106215890964),(524,126035018123768025208995866),(526,29058547750),(528,68916188137913343383093396),(529,101166412439685),(530,120960709206173),(539,436895898602479645),(545,255926110522955363508267945759818305077562845127819268),(565,25636380763),(578,15034212566),(580,125906229469331),(593,1153045214430625887),(599,9482761453908653695061),(600,2765522460423396348210885033993951861541060614),(604,30528513261094473681764357),(607,77380587629359778128920757),(608,1049450876786745509),(615,210013029720103),(620,68725181423645),(633,2292182188181463838263381710028846),(638,25703186480),(639,227056735264809),(640,68727060529200),(641,1725066680080195606),(649,1711436586065633325),(650,13429734148748914294828),(651,30528771538038851413549064),(652,13429788191944442740780),(658,9335119980315284979874),(659,1080994217999302828),(660,1135039063399170220),(661,1135037413527748780),(671,16040706222),(674,114852565098909483380678705),(679,9445818463557252817116),(682,13134536690777708732457),(684,25569501297),(687,16643710999),(695,7674768869354344947848),(704,170981440921638),(706,9187478466036428816584),(712,9335174032860353724600),(719,1711436585125765173),(722,1139511872942538909),(730,37783433323425291303231529),(753,1751936540138848260),(754,1878051627853299732),(755,1769950938648330244),(756,1787965337157812228),(757,4612100396326377136148),(758,126033542186047456325828627),(759,1823994134176776196),(760,1842008532686258180),(761,636377351706831180215142916232),(762,3481897),(763,3579082729299831734292),(764,196820165500969),(765,3547445),(766,247610980104290664207699984388),(769,15237560077027937501210),(770,15385134029617613914138),(772,119989023840511190087385094),(773,3186971),(774,3350811),(777,3252517),(778,53175367061162516977590561641689399302),(781,3449129),(782,3210102802481169088534),(783,24181209932205710035435528),(784,3547433),(785,14352044320389790793794),(786,1783483730447679532),(787,1819512527466643500),(788,1842030525603495980),(790,3416373),(791,123151745474645),(794,14056905428455328612372),(795,2548009),(797,3137847),(800,3547447),(801,1139532208941039644),(802,14942340130748496445506),(803,1878068121400131634),(804,80273342496875),(809,3547457),(810,3252549),(812,3252551),(813,119688268305299409180672066),(814,5192923331761277002917761473871892),(815,756685010740740136),(818,196820165500998),(819,1481734860644696132),(820,3514697),(822,549493036917866546),(823,14610298737421724516418),(824,5111761501465225093724939937620132),(825,1026900988382969956),(826,900800198816596040),(827,954843394345042004),(831,5132066191872303302518418029846580),(832,8855464086055177527368),(834,1950110871292796966),(836,36875964132408980882759702),(838,1535783004109611046),(840,391858252255903766),(842,1134987379439861884),(843,1540278906820018195),(844,2150158273491421285300415744196626),(846,1080944183911415920),(847,1544788004811014224),(849,3514721),(850,963850593599782998),(852,3416421),(853,3449189),(854,3481957),(857,68727060865084),(859,3449191),(860,3481959),(864,2271899778577775274351287710793772),(866,1008886589873487968),(869,42540427780268103842932283846404227140),(870,3481969),(871,12349259909),(873,418455773502464032329259622466),(874,810728206269186100),(875,657604719426961424),(876,9445872508950864896200),(877,309519165997544756919897989124),(878,1031448572636463213),(879,15385039458423552778281),(880,138548934582325),(881,51177427936563469212387987540404125700),(883,15385147560759206117436),(884,51177427936563469212387987541813526534),(889,3137893),(890,8892362091552025682056),(896,140752589652175),(898,68915560935102388437680265),(901,9335137994716411764893),(902,136354073264332),(903,309521885785499995704404811836),(907,623997043881724875403685175465),(908,68725785681942),(913,1153054010859290829),(917,1121528813937500344),(918,1085493419378811013),(925,563010433071112265),(929,197370525392990),(930,80273342496798),(933,1135039063399170237),(934,118207634505758),(941,113263121064079),(945,138554573168781),(947,1121518367436087446),(950,563012082606710825),(951,99515802632276),(953,1153060607123661005),(955,9335174030110769250488),(957,110512261218452),(959,15053034108739421585474),(962,170430141186079),(963,1026937826452086931),(965,1121523864859746468),(967,1121514518138241171),(971,23018749974),(978,20804231206),(983,1121528813467402409),(990,210014908981327),(995,77380587633869427754893516),(996,1117020815994978345),(997,77380587588826834210037908),(999,508967237341282352),(1001,13577366650332836864017),(1002,9335137996365948010660),(1003,594266835680247310041760850005),(1004,24093106289),(1005,30528771538038850943746089),(1007,900818887359651892),(1009,136349240836228),(1011,131953475838004),(1017,62126433935401),(1025,1661888742216622153),(1032,188022595969097),(1038,1643872141999194156),(1043,59485102989450378726519544947023167492),(1048,13134536697925339521029),(1050,196820836663334),(1051,1013431976714641553),(1055,1540282755446358089),(1056,1540284404713799759),(1057,41377089711662123509631095875079692373),(1058,25636610142),(1059,1540282755446382614),(1060,114860497212369227316109380),(1061,25636356179),(1062,34156213174253781957345348),(1063,3383639),(1064,3383607),(1065,3416445),(1066,1589839396126556220),(1067,37783433354953239219109968),(1068,25636585585),(1069,7859141737249454235781),(1070,196820165476399),(1071,8117549263472565567628),(1072,27716730902),(1073,23019110422),(1074,549501283255115849),(1075,138003474981012),(1076,9445872506202152935572),(1077,20804182038),(1078,170430141210655),(1079,1531274456680013844),(1080,3383679),(1081,3137917),(1082,68725785722940),(1083,563000536795152415),(1084,2535581007852476998544656895000622),(1085,1540278907021344799),(1086,5839167519),(1087,959382182840926341),(1088,3121521),(1089,563012083076792400),(1090,8744711522236567945300),(1091,307042076661112988414421516332),(1092,196819964174406),(1093,120960574963893),(1094,1153058407294894249),(1095,140754200109225),(1096,6641386365670622920744),(1097,170158797780176938500716207661211512643605),(1098,20737130544),(1099,9445818456959444811977),(1100,1544781406935744532),(1101,12415565864),(1102,1391681012522254396),(1103,1616840100485341206),(1104,2548021),(1105,107606942186582415551791124),(1106,3416405),(1107,8707894651363880632489),(1108,67077592096806),(1109,7933005284632488460420),(1110,1013427028241260745),(1111,1531274456680013892),(1112,1031448024156020871),(1113,1153058407294869673),(1114,1657386792527724585),(1115,2629943),(1116,1153058409979388088),(1117,101715294879772),(1118,81919253839900),(1119,1112492474403037332),(1120,959379434061930644),(1121,9335097462319832735940),(1122,1153054010859290825),(1123,3137905),(1124,3023207),(1125,9445872508951536042172),(1126,76473745654667421699965096),(1127,1134989028035821620),(1128,262470492037476332793191841836),(1129,140754200223928),(1130,1153031468118360136),(1131,846777897163399315),(1132,1153060609606778941),(1133,136904768676024),(1134,120960709206164),(1135,262463237560108839246212947972),(1136,98966516506685),(1137,1153060607123431581),(1138,1139527817807241364),(1139,1044947826982305928),(1140,9445872508950931939516),(1141,51081728015149804909404213),(1142,25692699239112873404039188),(1143,3136315825087020564500),(1144,391858252457230358),(1145,131951865233505),(1146,30528992889958886600376340),(1147,3514709),(1148,77380439965325850861543593),(1149,1044936279962443912),(1150,3383655),(1151,2941285),(1152,26296571781038489540403204),(1153,1139534415481462938),(1154,15384967400829514850324),(1155,140752589553757),(1156,24764170350),(1157,462800636086631481998646253099472864296966),(1158,16040648878),(1159,83021986971678),(1160,9445854490153905987752),(1161,14362574934),(1162,110510986133649),(1163,14362091606),(1164,563000534983131174),(1165,1121512867863625780),(1166,25637412986),(1167,53332152991785),(1168,1445681871416770596),(1169,309517654545131344501353709588),(1170,170434436153382),(1171,8560320698775009566884),(1172,3449175),(1173,508960090045956169),(1174,1724930340168548422),(1175,3449161),(1176,67076517937190),(1177,1878069772278267964),(1178,202317723689008),(1179,76171182117838041390874820),(1180,169328817643556),(1181,11990861078954968186946),(1182,940942028867029695485570416676),(1183,1540284404713799750),(1184,2793801),(1185,120960709206197),(1186,196833386020902),(1187,20804182054),(1188,1603336997244936233),(1189,3514711),(1190,2810167),(1191,32644723813294625893433412),(1192,562997787882020937),(1193,1108007568822427798),(1194,1387177408264028180),(1195,1540282755446382662),(1196,34155733401264832295256072),(1197,188569599918102),(1198,1711436586065731629),(1199,14020088513050473570349),(1200,2535581005131692820036803591594004),(1201,12544240884268099321929),(1202,68727060865065),(1203,8412616116498780954676),(1204,15385147574503235821645),(1205,1612350795784314953),(1206,1108007568822427783),(1207,16644177951),(1208,15301640289),(1209,6789217066326187851933),(1210,12101519022650443767878),(1211,76170591758968490735272132),(1212,10920981453922841731110),(1213,92365487071272),(1214,828761849185280148),(1215,20737048614),(1216,3481929),(1217,25692699261640218597556232),(1218,8117414155483744444549),(1219,9335174021312796885161),(1220,25636356147),(1221,1540284404713824326),(1222,117112081981461),(1223,55528894365737),(1224,8560320698775009263749),(1225,1711436586065690677),(1226,1720571877820973094),(1227,963862685744357416),(1228,12080021533),(1229,15302656100),(1230,16912449633),(1231,936828446616682629),(1232,11275083816),(1233,13422567496),(1234,16107044961),(1235,9187528003976283455560),(1236,14020088513050473963612),(1237,210015110439006),(1238,905324692319314077),(1239,136902687924372),(1240,4888617848252489104013700876435509),(1241,14227873876),(1242,116554071703575),(1243,136905708339381),(1244,15033860148),(1245,4868342856617002393589271273070677),(1246,116558702321748),(1247,563012083076808752),(1248,210015110307927),(1249,391846156487090196),(1250,120960574455877),(1251,118211795779732),(1252,15033663584),(1253,59157542465595771808195836590479261764),(1254,202317723697199),(1255,70126147164355531113824388),(1256,7859263343234412232836),(1257,4612235505416387600413),(1258,9445872513900143747292),(1259,5839142991),(1260,196819964026950),(1261,1860047125082587158),(1262,210014909112414),(1263,12544348966810663952413),(1264,484580867991042345405566264820243863289892),(1265,3137895),(1266,8560118005452407636102),(1267,3791270980257251462960290220463081835398078470),(1268,53332153114646),(1269,1108009218089869510),(1270,3468402264857574031380),(1271,3615953696699328020502),(1272,4169356018910815895574),(1273,564555062786132378596315283476),(1274,8117414164280978415764),(1275,4095582550115855319084),(1276,196818151981094),(1277,4169459615997574381606),(1278,24093081710),(1279,68727060611113),(1280,1855545176266244144),(1281,12349399175),(1282,3394592769464282038292),(1283,210015110225951),(1284,1909574075458830367),(1285,1607847196761096240),(1286,1720571877821104198),(1287,21476384816),(1288,1117016417478754461),(1289,1153060609605869629),(1290,1153054010859249871),(1291,1153054010859167901),(1292,1153045214363574429),(1293,110513267908741),(1294,14020088513050473963580),(1295,138552827412575),(1296,1044949476249747625),(1297,13422362653),(1298,1013431426018943123),(1299,196835533316103),(1300,1724930340168572950),(1301,9445872513900143747260),(1302,9187528005079620517959),(1303,16912711804),(1304,117112082825397),(1305,4612194984565083340848),(1306,125359359230052),(1307,15034024008),(1308,118211795779765),(1309,1878068121400131637),(1310,1013430327111630998),(1311,131948912238615),(1312,1711436586065502237),(1313,8449437547608159715461),(1314,4169356013961335676936),(1315,196819964174374),(1316,25692699239116721896177684),(1317,131951059410985),(1318,562997787881627677),(1319,51682885672982),(1320,8892344050210917417096),(1321,1612344197774909478),(1322,1139540462862303355),(1323,562997787680301078),(1324,208915598639164),(1325,60479716966438),(1326,1139534415078768788),(1327,140752589652063),(1328,959382181700075653),(1329,1135017067729715261),(1330,2150183033198643116711202311913476),(1331,1391671665264181284),(1332,138546787311639),(1333,1130533264211607716),(1334,77380587570812985120686244),(1335,9298185943824139460677),(1336,140754200363223),(1337,1121528813467541688),(1338,170430141087775),(1339,25636356155),(1340,792713258406576209),(1341,633901773785923822537653264552),(1342,30528992813381748808515604),(1343,12101573072442572177416),(1344,1032498819066746063026261762116),(1345,1080994217999302821),(1346,633901773785977887723682726069),(1347,1878054926790836274),(1348,109961632555080),(1349,8296273140181610834900908547293190),(1350,633901773896658352168423358678),(1351,196819158614057),(1352,7674777890300112208007),(1353,990909030104211613),(1354,1139527817807437981),(1355,1139527817807634633),(1356,20804755494),(1357,70126147096801536703266948),(1358,1711436585461653564),(1359,208915598762076),(1360,1711436584052031547),(1361,1720550987703746607),(1362,166075409377095964866428367900143725477894),(1363,14315231909132372639788),(1364,307042983687519092713074475052),(1365,196833385693222),(1366,195720318328900),(1367,25636462686),(1368,98961885667380),(1369,60755311648188494861353012),(1370,990910129817165981),(1371,114861087508179586625601596),(1372,7268863942938726662278),(1373,110512261218325),(1374,13134644785966536564809),(1375,1333088032240345093),(1376,1026940575633997924),(1377,118207567093831),(1378,195720251220036),(1379,25636487227),(1380,65894390187793823386845316),(1381,981902380337037398),(1382,7748142940296344128765738736795692),(1383,76473265944715673285705885),(1384,175930249977901),(1385,1117025213370474697),(1386,8412674679794329354372),(1387,123314344747336099095494722),(1388,2941239),(1389,24092491814),(1390,1878047779361161236),(1391,125908377215123),(1392,229255355867204),(1393,103366442524835),(1394,110513267851399),(1395,32988905996310),(1396,70126110207819738898301060),(1397,70126110207823587592184006),(1398,1950091627557437460),(1399,61147003104703471915626179280941482012),(1400,210015110414430),(1401,8117490733720443977873),(1402,64382089111547529435299997),(1403,76171514222283961835004088),(1404,1387190602873348146),(1405,1067478469435760772),(1406,170427657928711),(1407,2031772),(1408,12349243415),(1409,16643711061),(1410,1153045214564835529),(1411,1108007568553951367),(1412,1139547611433017528),(1413,14130768977492731273276),(1414,110513267835025),(1415,508958440778514505),(1416,8412544059460740776084),(1417,101167217647749),(1418,101165607035013),(1419,1139547611433148600),(1420,7342560826347343609896),(1421,7785431311700773118084),(1422,1121531562515046584),(1423,8560253131035562279046),(1424,1612350795582922825),(1425,25636511838),(1426,118209849131143),(1427,6678482521299838738484),(1428,1612349146315546697),(1429,12349243527),(1430,1612349146516873289),(1431,68915560935102388437680260),(1432,202867277873190),(1433,756691059061342248),(1434,9335174032860353700024),(1435,1108003720128938134),(1436,4612140932572992127053),(1437,1724940787072729168),(1438,549501284194697296),(1439,120960709206212),(1440,1116940540370657300),(1441,1031445275242807497),(1442,9445872506202488479932),(1443,77380144848956865694474416),(1444,32644723813297375276466196),(1445,4169356020560083337238),(1446,195720318328868),(1447,1153054010859307209),(1448,1391662868097286164),(1449,29058572329),(1450,169328817643540),(1451,1153045214564835473),(1452,423386199232135190),(1453,120960574963845),(1454,68010231742057156204273716),(1455,1153045214429700177),(1456,122608030015634),(1457,188572754436118),(1458,1044949476249747601),(1459,140754200477877),(1460,1540278906820042774),(1461,68727060586549),(1462,9445872508951267451037),(1463,126035018141776923609833493),(1464,1139547610023706844),(1465,1031445275242733716),(1466,990909029500035205),(1467,1139534415078768836),(1468,1139547611097137321),(1469,123709958094929),(1470,487341176077779290391858548440795338391556),(1471,1013430876867518665),(1472,959367887847833764),(1473,1031445275242733749),(1474,1387155418031472669),(1475,170430141087763),(1476,16913268860),(1477,110513268007062),(1478,1031441426750709908),(1479,9335178530960543547549),(1480,136905708085417),(1481,2924853),(1482,9150598490336890831049),(1483,1108003719927685270),(1484,118209849499795),(1485,118209647952019),(1486,120960574890117),(1487,1121499673456427156),(1488,981901280825409620),(1489,120960574455955),(1490,123709488226439),(1491,9933226007),(1492,1031441426146295955),(1493,14362091615),(1494,1400686560898859058),(1495,495443793270087702),(1496,936859236700815493),(1497,1657386792661884945),(1498,61147003104704680988997221355635703874),(1499,1135000024628928636),(1500,886464203772174832613747662885),(1501,210014103625815),(1502,71335183677961894102401192),(1503,71335183677961894706446504),(1504,262472003526792244406432153644),(1505,1179745),(1506,9482747966750479745108),(1507,1013429776953188487),(1508,562996687095111728),(1509,140754200223925),(1510,210030746804294),(1511,1400671166997897238),(1512,1400671166997897247),(1513,9335065932723052249140),(1514,27649343536),(1515,1139547611097530583),(1516,140754200363189),(1517,24092516390),(1518,1540340480276619286),(1519,136349979156614),(1520,12544348973408069525524),(1521,13134536697925339783204),(1522,123160269398222),(1523,1139547610023649464),(1524,20871856238),(1525,23018749990),(1526,1139534415213011125),(1527,8560320698774741164228),(1528,950360688592978068),(1529,8412679160296561352741),(1530,1393962650317541047263516188455017369590734871),(1531,136904768676021),(1532,6247244621162532862840330308976646),(1533,120960573808661),(1534,2535563673971142910292344785248296),(1535,6789194545579406164113),(1536,19931766822),(1537,62129185734694),(1538,1319612968828518444),(1539,1112516666678870180),(1540,4169459609949992198192),(1541,13577312605487772540976),(1542,1008926177124515936),(1543,262470492037476332790507159556),(1544,8187715631),(1545,11363649242107862130708),(1546,1067474069576982676),(1547,103915929854108),(1548,119687567288493311217205314),(1549,2150158272886700121074969509773318),(1550,14647106643978392584196),(1551,11807312356047503826981),(1552,391858252255903775),(1553,17614319630945720442027993338986151940),(1554,12349235336),(1555,1400645875143065608),(1556,262470492369526738817313333252),(1557,25636610161),(1558,68727060865072),(1559,945823973447241351029227618335),(1560,1153058409174081720),(1561,8782530966338520241272636886368262),(1562,196825936961637),(1563,27716395049),(1564,19931766825),(1565,3726656681889508171817),(1566,1711436585126027349),(1567,1477228511902638148),(1568,959377233898021033),(1569,117661570228375),(1570,2292187139941215097370564656316460),(1571,1657386791655301168),(1572,1540282755446358035),(1573,815249400095998013),(1574,56494056017969720086977076164397555733),(1575,2515281263158786803703400460992540),(1576,13577884562641187070032),(1578,208915598762037),(1579,1842030525804879918),(1580,227055460081737),(1581,238071983947814),(1582,76169189653278907144962212),(1583,37782842964560689389543446),(1585,175925417607213),(1586,12101455965657785245703),(1587,227056332455986),(1588,51509734935509093717681610144325091332),(1589,98962422554676),(1590,76473302878739515617616004),(1591,1135026966690889852),(1592,981897982156111924),(1593,15385147562959034818613),(1594,981897982156013608),(1595,59243416400319521383055493),(1596,1387176309222187044),(1597,1819512527668027438),(1598,756690507694317608),(1600,195719848296484),(1601,11275567144),(1602,15302099044),(1603,1540278906820042759),(1604,101166412365969),(1605,92369446043679),(1606,98965710602271),(1607,98961885397015),(1608,1008892638194090080),(1609,68010268698575899948548112),(1610,6510338135),(1611,1387164214124494893),(1612,138548129792031),(1613,17614319690375003757757909580850020358),(1614,563003285909987388),(1615,92365352788008),(1616,123151745540183),(1617,14094924823110485729353),(1618,1878056575655624781),(1620,56494725384528362084999568864028565510),(1621,31060344242809532028142590614288603715340463128582),(1622,3726634161141786656790),(1625,702641815212294241),(1626,16644833436),(1627,16643776599),(1630,188573828235302),(1631,1121531562514907305),(1632,2031713),(1633,2031840),(1635,262472003526792244405962391596),(1637,1117016417277452433),(1638,16644276321),(1639,1153054010859290769),(1640,168797668312490710580357389383408701423644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692188,get4 s2692188 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692188 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x314e21e842d11a1 0x20fa40ec81d0a29 0x32a234fc39b0d3e 0x24a41fe82f30d32) (w 0x1bdc37c842d114a 0x11f443b80eb01e2 0x2ff2075ca57140e 0x166c14383c717ea)) (q (w 0x20e4258896081e3 0x3c43fb8abb1362 0x317c07380ed01ea 0x1f840d083c70b36) (w 0x208405a883d050e 0xddc2d684b485e7 0x1aa425582c90d12 0x12c61e38b690d16))) (q (q (w 0x3ae14383c701d5 0x1a2c35086b50745 0x17ac1e38c731672 0xbca1d1c287086a) (w 0x9c43d742f39982 0x1a663168b848d13 0x20a243bc68905e5 0x165c27187d7013e)) (q (w 0xbcc25780b504e2 0x1e123ebc87700fa 0x1d8443bc87b129a 0x22343fc82f70462) (w 0x12bc05a87d704e2 0x3c425847d785e6 0x2d403e81a10fda 0xa1c44985ea81e3)))) (q (q (q (w 0x12c605a807d086a 0xe8c2a089bb1085 0xbcc05a80f10962 0x12bc44784ad00fa) (w 0x2ff43f640f185e6 0xe8e03e81a1111e 0x3c41d188eb0169 0x1f5c05a84af05e6)) (q (w 0x3c43eb8b8881e3 0x56c0ae81b881e3 0xe8e44787ee85e7 0xe8e1d184e30b2d) (w 0x12be18082fd181d 0x26040c5801d0641 0x1a0c141827d0c82 0x23bc1f38a490d0e))) (q (q (w 0x1684432418b8462 0x3b40c58c1b08ee 0x14bc4eb8baf01ea 0x18e2258c3c705ee) (w 0x5bc4f046998d32 0x19142d1885d0c4e 0x10a435486470d72 0xe04345868f0866)) (q (w 0x11bc1e3884713da 0xe0629784ab0462 0x1adc1e885a116f9 0x17ec65286471252) (w 0x2c8c37f86f70df2 0x12ac118846f078e 0xf9a1c0c38101da 0x22941278337004a))))) (q (q (q (q (w 0x2f3c3c243378c5a 0x1d7a238c4710faf 0x3cc23847858f0a 0x454305861088e3) (w 0xa0c13e81730852 0xf9400080ed0bda 0x229419b824d049e 0xf1c21b82310c5a)) (q (w 0xf9c66883e4822b 0x10de31688a5170a 0xb52305c2cf1935 0xf9c1f28401004a) (w 0x22944a58b85049e 0x98c31c863f0c5a 0x1bda127c231078e 0xb4425c42d5950e))) (q (q (w 0x88c10e81d68973 0x1e5e3cb88469087 0x325c2558195047d 0x19f432085fb04c2) (w 0x262a11fc2310d0e 0x251c4278871099e 0xf9c343867d0c82 0x8fc1f2487b878e)) (q (w 0x159c1218aa4847f 0x90e11a860b0ad6 0xcec31285091399 0x17ec1e885f10bd2) (w 0x2924343828304fa 0xf921e8c60b07ce 0x15321abc3e706ae 0x1b241e8460b841e)))) (q (q (q (w 0x19b2121c243086e 0xf9c16483e51956 0x182e305862687a3 0x11ec23b843704a9) (w 0x1c3212ac231078e 0x1872313c44708ae 0x21aa336c1970602 0x224e42386930c82)) (q (w 0x2d43af82310fad 0x93a2afc55f196e 0x2d445c2424f88ee 0x109c22d873f017a) (w 0x241448582508faf 0x93a475c62d114a 0x1754317424f84aa 0x325412ac0f10abe))) (q (q (w 0x28fa449c0b51126 0x157c44980f10ba6 0x242e1e3892a91df 0x1bda12ac8ef04aa) (w 0xf1c5918381066e 0x9543a743818462 0x39c2af82711716 0x165a12ac89301e6)) (q (w 0x1004516889384e2 0xfe4435863f1296 0x9c408248ef878e 0x23bc4a6c0e70162) (w 0x23be2af80b504aa 0x313a4b0cb790fe9 0xc6c1f189b1872e 0x1d524ddc67d0cc2)))))) (q (q (q (q (q (w 0xb145da838f094a 0x1b1c35c896b1376 0xf1c5b489db0d1e 0x11ec233807d0b56) (w 0x2d405e847d08ee 0x95417b88ef0a5e 0x9c458080f108de 0x1282477c0b10abe)) (q (w 0x23bc44787ed0426 0x157c078846708de 0x23be05a80bd04aa 0x157c118894d0f2d) (w 0x172477c8ef016a 0xcec190831b0732 0x178c2f886630bfe 0x306c0c584b9086e))) (q (q (w 0xfec0c5c23100fa 0x11dc12780f501da 0x2d40d083c708f6 0x1f447780f10b56) (w 0x174426689468bff 0x168432086fd0c8e 0x62c349868b1296 0x3b417b89d712ae)) (q (w 0x25842ff879701ea 0xf1c138888f0462 0x157c2d580b50342 0x62e477825501e2) (w 0x1b4c23782c910f5 0x62c03e88ef016a 0x2b5c11f833a899b 0x21ec2f885e9059e)))) (q (q (q (w 0x3d423783c70972 0x255a11fc9e901da 0x1a2c37b8947099e 0x275c11f81150c72) (w 0x1f447781a1078e 0x8c423884cd08de 0x2d40c589e901ea 0xf1c2ff8b0e8317)) (q (w 0x62c1e3892b0316 0x90c13883a2847f 0x11dc12780f501da 0x157c2d583c708f6) (w 0x62c477825501e2 0x90e11f807d016a 0xcdc1e885a1086d 0x1bfc37b85fb114a))) (q (q (w 0x3d40768b2313ae 0x16ac1e382430f2e 0x8c40c588ef01e2 0x3c611f807d016a) (w 0x27a407a80ed0701 0x1f411f80f108de 0x3c605a88ef0316 0x1aa412385991395)) (q (w 0x150c444418b914a 0x62c33186b512ea 0x62e16484ab1692 0x31a211fc8fd05a5) (w 0x256c1ff424382d2 0x93e07a866c848f 0x9560b582c911d9 0xf941f381270885))))) (q (q (q (q (w 0x22942f6894b049a 0x18e431f84770c5a 0x40768b87048e 0x8fa000c231078e) (w 0x12dc35886a70c42 0x8fe11884ab02d6 0x12ba1c0c8510f49 0x1efa1d1c93f1776)) (q (w 0xf94273867d09fe 0x1ee43c987b10b2e 0x15c42e1842714f6 0x10de16486ca87a3) (w 0xc443dc89670fb5 0x28fc0c886908887 0x3b442344af8f4e 0x14bc1e3846f0746))) (q (q (w 0x12e63668c0a8747 0x252c37d88310745 0x1aec35c86a9194a 0x12ac1e385f90d6a) (w 0x13362b588f48747 0x9560b582c904aa 0x1e5a267c2b31835 0x13842c744ff88fa)) (q (w 0x17b61648b488ba3 0x7b40c245ff904a 0x13fe07984fe8c8f 0x91e07a818f048d) (w 0x1322336c23109fd 0x23ea365c4c518da 0x28a369c77100f6 0xf9419b824d024e)))) (q (q (q (w 0x229411883c7017a 0x49e1788ae88147 0x17d435c883105a5 0x12ac31c863d0d52) (w 0x24c23cbc23102d6 0x21c44ca487b8b32 0x4433a48ef91fa 0x230a47dc0150016)) (q (w 0x147c0eb42db85b6 0x24fe2eb8cc29187 0x1fbc4a6c797070d 0x2286450838692af) (w 0x155a4adc231170a 0x25343ab49618a7a 0x18b40514975828e 0x2db431c863f0e6e))) (q (q (w 0x2064118824f070e 0x1f44ab8975129a 0x29d2051c5d3078e 0x6443a4847d17a2) (w 0x1e5c3c240a38146 0x28c3e0882b0462 0x7960f285608147 0x15c42b98bbf1455)) (q (w 0x158626d85d30a36 0xf1c1f28b530d0d 0x136c2b0858e8f0b 0x28c4bac5d312af) (w 0x2ef40f284c6932b 0x1704227857915a6 0x79626e851b0b8e 0x113c56989610e19))))))) (q (q (q (q (q (q (w 0x2ef42bc89d508c6 0x146c0f282a10532 0x2d020f2c4dd0f1a 0x79439f80bd050a) (w 0x26543e087f70146 0x1d1a051c995127e 0x1d1a0f2c23108e2 0x28c3c9844f8cda)) (q (w 0x8d411988268147 0x30ec39b45c18ad6 0x258617b891e927f 0xd4c1d249958146) (w 0xc8418d820b00b6 0x19ec34d82f70fb6 0x1d523edcc6502a6 0x109c0a549cb8cda))) (q (q (w 0x174c2c785710b86 0x109c22d893e8297 0x24fc2a785c6927f 0x2f42e989cb0296) (w 0xb4a0a5c3c704aa 0x1f6a2a7c16b0462 0x52c13d86df0cc6 0xf1c12a82c9017a)) (q (w 0x265403e85410b56 0x19b43ab414b8146 0x12d20a5c14b0fb7 0x10fc35485e3154e) (w 0x240435a80f501da 0x5b44f98a53195a 0x6c255819102ce 0x1eb43dc89670886)))) (q (q (q (w 0x16ac1e3814b0f76 0x6e05183110a82 0x6a0a5cc8f0d21 0x1d1a00dc5d312ae) (w 0x59e11882f710ee 0x6e051801b0f26 0x23dc1c88c6513cd 0xe4616483c70cd2)) (q (w 0x20cc1c886af0aa9 0x2d7c18d43918fc2 0x1abc427866907fa 0x116c17b85550d4e) (w 0x1cfc1c888210bae 0xf1c1648255017a 0x110e00d8cc28723 0xde421984291599))) (q (q (w 0x1ef225ac46f0bee 0x12d625a824d0ace 0x3194374853b1651 0x9440b184cb0586) (w 0x17ec47e8981051e 0xf94343867d0d06 0x15ac39f80bd050a 0x15e421387d708b6)) (q (w 0x20cc1e38a2b1196 0xe44415851b0fc2 0x11ec627428f8bae 0x23dc1fe886f082a) (w 0x7443158633109e 0x16ac1e382c3058a 0x17ec5fc41d1891a 0xf9c4c1868700ae))))) (q (q (q (q (w 0x217a0e8c3c703a2 0x29b40c28007005e 0x116c4ea85a70a36 0x32dc1fe402f8bae) (w 0x82c1d2441585ee 0x16c1a9867b0d36 0x3194190831b02a6 0x1a3c452898107c6)) (q (w 0xbc16184150d16 0x7dc17b81d10162 0x48422d82a10532 0x20cc2a085ab078e) (w 0xe44415878d0fc2 0x110c147827b091a 0x28c00d87c10f52 0x23f417b8826805f))) (q (q (w 0x197433e816502d2 0xf942b582350466 0xf1c21387d70b72 0x20ac28d87e11066) (w 0x54e14785d70722 0x13544c180590319 0x1ad42b582350466 0xb0c4828a4905ee)) (q (w 0xa8c0ec81ed14da 0xf1c0a989d50b52 0x20ac28d87e11066 0xa3c13d85d70722) (w 0xbc3e0873f017a 0x28c00d87a90886 0x2d4c37f8b228037 0x153a051c46f005f)))) (q (q (q (w 0x18c42fa862b11fa 0x5a64a687da82a7 0x2d320e8c19112f1 0x5a4227420b9416) (w 0x25c0ff822a82d3 0x30044bc4233813a 0xa8e32682ae851f 0x17541a9c9a5103d)) (q (w 0xe962d485248723 0x105629184630b7d 0x3b419bc3370c71 0x27a40c88247128e) (w 0x1f423783c70462 0x14960188ba68887 0x1bda221c4ad0885 0x27a407a8b23022a))) (q (q (w 0x110c3d3823108e2 0x45603e846f095a 0xe1c1238001066d 0xf1c41782310322) (w 0x1e12000c07d0b56 0x15c413d85c3084e 0xa8e47582a2848f 0x32f41fe4337878e)) (q (w 0x14920c9c1930602 0x301c36588470052 0x292431582c3109e 0x64c19b8235049a) (w 0xf1c2b980010432 0x1f4270858f048e 0xa8a000c4ad022a 0x3d4076821900fa)))))) (q (q (q (q (q (w 0x11f43ae821915ce 0x13842c782470002 0x1d3a000c4ad078e 0x6c0b480010cda) (w 0x1e43814001889e 0x53c0738103022b 0x2c4122847113d2 0x268c4d282190686)) (q (w 0x19b43ae419383ca 0x190c31b805e846b 0x9f42e1824f070e 0x8c413d82490506) (w 0x90e121824a80bf 0x319c297862d158e 0x192c326885110e2 0x17c57382af01ea))) (q (q (w 0x15c411a82190462 0x2f41e384e10b1e 0x64c03e80b7017e 0x119c3e7405f889e) (w 0x129c29784a1071e 0x1fd43f682130432 0x2f40c9805f0f32 0x60b4801b0002)) (q (w 0x1f3c37b84910bc9 0x17e10c852f1646 0x1e7a0f2c44303c9 0xd544434213805e) (w 0x9164528356846b 0x79440f8ca10425 0x17544e581930baa 0x600d81690002)))) (q (q (q (w 0x21744188c23034d 0x186c0b4c0bb144e 0x213c47e87a50d52 0x192c326864f10a2) (w 0x6442558219055e 0x1bfc2b5841c8327 0x6442e781e594b6 0x6c3f38c6b0f26)) (q (w 0x9ec5aa40018002 0x91e1b087c68427 0xa642e183a50b8d 0xa8e16585c08493) (w 0x16fa19bcc1b1375 0x2c3c4144247848e 0x12d42cc88d88687 0x1bf412481f70b9a))) (q (q (w 0x1a4c4a584270bf6 0x20bc17b883f0bee 0x24ac23783c70f12 0x954237834300fa) (w 0x24ac39e4249878e 0x9261e3814d0492 0x2c3a1a1c4fd10b1 0x92440f83579942)) (q (w 0x200c49a4249878e 0x2faa1d2c4f709f2 0x119c41f82310322 0xf1c20ec45b0942) (w 0x113e4ad873c8887 0x12c2238c2311709 0x1f42278219074a 0xf1c12a82490886))))) (q (q (q (q (w 0x95612783368493 0xd4c19bc90b06ad 0x116c52f4357878e 0x107620e873c8887) (w 0x30dc23d847704a9 0xe9417b8b0f0462 0xd5c246841d0432 0x92405e80b700fa)) (q (w 0x12c2124c5ab078e 0x1e8c1e382f70316 0x62e12487a70f2a 0x24ac58784430f3d) (w 0x1e9c0c580bd0e4e 0xe440c5c3c70492 0x17541e383368493 0xdec29a8a0084ab))) (q (q (w 0x95412443378726 0x26843cf418b8316 0x52a12ac5d50493 0xc441e387df0322) (w 0x400d818b0f26 0x6e2988c448003 0x26120a5c1650495 0x2624126416581a2)) (q (w 0x192c32688710c5a 0x2254126418b855e 0x1843f143578462 0xe462eb8b6c86f7) (w 0x2e2a20ec26b1359 0x17645a7444384e2 0xa7615b829c889f 0x310215bc2b30bf9)))) (q (q (q (w 0x261c38b426b84d6 0x3de13680f68923 0x21e2159c2b314c9 0x13d427944b189ea) (w 0x9a607a8268896b 0x6a0aac4db02a9 0x5ac169401b89ee 0x13ce49a8aee85a7)) (q (w 0xfca27ec29f11ad 0x38423082590b06 0x22e42934525853e 0x2d6c17585c303e6) (w 0xfc41b28597097a 0x15c422985bf0aea 0x2020f9c5d50b26 0x9b4248408188b6))) (q (q (w 0x149e0a687268923 0x22fa2aac4e70b21 0x5522dcc29f01a6 0x5a20aacb350ae6) (w 0x213c47e83810d5a 0x19f434186410c42 0x5a625581910d0e 0xe061e3868d0361)) (q (w 0x113a2e0c5d50ea9 0x139c5ec444f88ce 0x17de00085e58ba6 0x90413783d10b25) (w 0x1cc033874487a3 0x91431c45fd820e 0x98c40d847708f6 0x17f407389e9149e)))))))) (q (q (q (q (q (q (q (w 0x2c245cf822f10fa 0x9bc06984fd0b72 0xf1c2d58121053e 0x1ce41d1873c848b) (w 0x207a1d1c14d0e6e 0xe8c40d88190326 0x9141e383d104f6 0x1884545877e8327)) (q (w 0x27ec1f283e70c82 0x1d721e8c1690d7a 0x190447e8a750bf2 0xf1c1f286870cfa) (w 0x21f43ab45fd8322 0x2a3421385fd0c37 0xfe40c98b090ae2 0xf44601419384de))) (q (q (w 0x207c10c85f90a5e 0xe8c4eb82691036 0x28d40c883c70956 0x64e12281930baa) (w 0x17e1e3846f00bd 0x79629781e51645 0x17dc0c984e117b1 0x23ca122c00100fa)) (q (w 0x26dc2dc875500be 0x9142ea887d04de 0x1f42fb819309c2 0x21f43a7405f8002) (w 0x21f43a3405f80be 0x1c8202fc05f0327 0x2062122c14d028e 0x34c21b83a392c2)))) (q (q (q (w 0x5542e983c7053e 0xf461ef831104de 0xf440c883811469 0xc441ef826f02aa) (w 0xf4658089e88703 0x10de1cb8059181d 0x1b342a482350a95 0xa2409683eb0d06)) (q (w 0x2b74326412d855e 0x258440f412d825a 0x20640b481b0846b 0x8641e383a512c2) (w 0x13cc1f54169846a 0x133c45286c7025a 0x11dc07686b511fa 0x2c3c29789f109ae))) (q (q (w 0x25840c882f704d2 0x5a419b83a5095a 0x16ac1c082350432 0x982096c07d078e) (w 0x17b425d856b034a 0x1642f8833b06aa 0x190416489830636 0x1a0c35689810d0e)) (q (w 0x11dc23d82f70362 0x2ec6438ac5107e 0x1a0c320884f0d5a 0xb240d886870cfa) (w 0x30843ab4169878e 0xf1c0b4819105ee 0x9bc0aa416980fa 0x5a618883df02d2))))) (q (q (q (q (w 0xc4413784ef0b2d 0x6960b4812d0baa 0x2c3c134c2f7095d 0xe944174289878e) (w 0xcdc26783e6866f 0x213c45280bb190e 0xabc325864d10a2 0xa2423b847b078e)) (q (w 0xa2410c82688513 0x69413784bf04f6 0xf1c09685d502d2 0x5a61d78c74825b) (w 0x402f812d0325 0x4b63f880f080bf 0x13b409641a5911e 0x171c2d488c2825b))) (q (q (w 0x262a134c2990b86 0xa2617886f91252 0x27a407384430e9d 0x165a19bc23109fe) (w 0x13fc19b82710b82 0xcde02f812d0462 0x24a41ff80e70885 0x11bc3f385cf0df2)) (q (w 0x1ec4138889116f2 0x6841e385ab066e 0x16e4479433780be 0xe0613685e51722) (w 0x5ec57482891645 0x9b41ef807b00a6 0x1ec060405388de 0x9b4096838100a6)))) (q (q (q (w 0x9043f880b480a7 0x206c05a405380a6 0x9b402985970baa 0x17c09683370482) (w 0x13d427c85fe80a7 0x2b1407840c181e2 0xb240d886830d5a 0x138c060412d878e)) (q (w 0x1bdc55740c1878e 0x1eec40d8a3b08de 0xf1c07884fb09f2 0x1754449428980be) (w 0x14c0608289066f 0xcc2ca428980be 0x266a1c0c26d02fa 0xf7c1888381025a))) (q (q (w 0x30414483370182 0x2c8a029c05f00a6 0x111c546405f88fa 0x18ec02f40c18b4e) (w 0x14c581412d90da 0x1a1c62d867c80a7 0xe0656c84d48513 0xe9618d84370641)) (q (w 0x23421ffcbdf0209 0x9bc1e844378b42 0x14c000862f0162 0x12be4b08a8887a3) (w 0x40a1e8c3d11605 0x3f40c344bb80d6 0x1c1412d897d020e 0xfe41378b090aee)))))) (q (q (q (q (q (w 0x41e880530162 0x13560c888f0897f 0x8640c889210251 0x4a63cc872f0fea) (w 0x2c41e38b0109a9 0x96c0b181290326 0x30c40aa85770b72 0xf7c25f826f1612)) (q (w 0xf442ea80530162 0x1ae455540018002 0x4a6349868f0c82 0x2162000c0011605) (w 0xc7c1814193906a 0x26bc000431f8a76 0xf4651b80530162 0x39c08080770e05))) (q (q (w 0x1d5413889e9029e 0x14c05880010cda 0x12fc3dd80b4897f 0x190c54644bf8002) (w 0x138c2b880bd01e2 0x1a244498b090cfe 0xfe425f848d0baa 0x14e000827100a6)) (q (w 0x2d225fc5d31125 0x9041e3892b105e 0x402983d1097e 0x12fc40d8b26897f) (w 0x12fe00080530482 0xe6c17b82c9129d 0x13e440d882f104a 0x138c27480f109ea)))) (q (q (q (w 0xf4600083d1097e 0x41e885d50349 0xb2457086b4834b 0x3c427b8825165a) (w 0x175444688f9034a 0x14c13683df07a2 0x83c31440538002 0x157c00041a5842a)) (q (w 0x21aa000c0531066 0x1ec3fa405381ce 0x12fe2ea858e87a3 0x2392279c5a70f8d) (w 0xfda27cc0cd07ae 0x13fe17289910062 0x1184225845d010d 0x114c22d87308abf))) (q (q (w 0xa0c10a83568b83 0x4400a82ba8507 0x179617282e3069a 0x21ac5b1863b07b9) (w 0x46400a45ed88de 0x178c30380c28233 0xf3c62440c380fa 0x17c609f87448bc7)) (q (w 0x17de10c821b0e0d 0x22f22fec13f0eb9 0xaec5bb45ff9332 0x2c00a834d057e) (w 0x1c0436c83b50022 0x175c22988c5094e 0x1b7c5fd82508c0f 0x18de1758b768c5f))))) (q (q (q (q (w 0x5642e087011741 0xc4a2e0c27b050a 0x24442cb46438462 0x1976064869c8c9f) (w 0x1ae460980b905a5 0x18e431e862d0bea 0x238c66640b98462 0x147c0f3855c85a7)) (q (w 0x2d6c57d83f08cdb 0x2afc609467b8b7e 0x2d3435886210bf6 0x644118816b047e) (w 0x19fe273858e847f 0x8c411f8a130625 0x1a1e1388b788d07 0x19ee2b885750cf5))) (q (q (w 0x187413285690701 0xe06137864e84cb 0x294a30ecb9304a1 0x2d6c31b464f8322) (w 0x15e4129463788a6 0x27543bb88cb119a 0x2be2129c4db0a36 0x15ec31b468d84f6)) (q (w 0x1a6e2bd8b768d23 0x114c12387730d21 0x1abe2b884be8d23 0xda6229836914b9) (w 0x2d142e184bd0d35 0xd3415f44bd88a6 0x170c25e86ae869b 0x17ec34144bd88a6)))) (q (q (q (w 0x2284341469b8d7a 0x218c28183dc8d07 0x8840eb43dd81e6 0x140e2f180c28443) (w 0x178e4328565161d 0x1da2357c19111dd 0xbf444446cb95c6 0x36432e46df8a62)) (q (w 0x1ba601080c28cbb 0xb7403d84e50669 0x5745ff86d68e07 0x4c004800f02b6) (w 0x1c5e0768c1c8e0b 0x1dde27a84f718a1 0xc8c18d801f05ad 0x179c1e7869685af))) (q (q (w 0xc8c00f805d0c02 0x1f417b8a270636 0x1dfe27289268d2f 0x129a3c2c00b057d) (w 0x1f2a3d2c4530d22 0x36454d47bd81b6 0xc6c1aa8aa88faf 0x21c465147db955a)) (q (w 0x972401c52f11fa 0x132a413c5c51506 0x193a41fc18305ca 0x149c3cf469b8d36) (w 0x1edc4b087928a4f 0x1fdc4b087a890c7 0x1a6c1d148659042 0xe8e43185710a4e))))))) (q (q (q (q (q (q (w 0x1fbc3cc86830f61 0x15d405483a30d37 0xe8e432858f0ae2 0x1e7c4cb85e30f4d) (w 0xa3c40c486387f2 0x8d60c88961046a 0x218c11a89610f6d 0x1ec405187f4846b)) (q (w 0x174c11a87ed0f32 0x11aa051c3a310ca 0x30a211ac3cd05aa 0x31d40b882c706de) (w 0x141428e84b7155a 0x149a147c4ab0f46 0x1a3443442d588c2 0x8d414782d50b8e))) (q (q (w 0x17b462c862b0d4e 0x1e7c4cb87a10956 0x193a147c23107f2 0x206416ac19117b6) (w 0xa3e03e828f12c2 0x1edc3c987df123d 0x13bc2e986d9051e 0x21ea147c0a309e2)) (q (w 0x1a6c0c8823108de 0xa3c3f687990f62 0x28c27884ef0ba6 0xa3e23785e28147) (w 0x15ec31b833d0915 0x1a440608a8d093a 0xc6414940c188a6 0x1aa436381ad1292)))) (q (q (q (w 0x1af435a88fd0c42 0x5ac297821912d6 0x175441587a91072 0x28c30383f90182) (w 0x12fc30384ee8183 0x1fdc18cc5d50cf6 0x30605184530182 0x114c06083190f81)) (q (w 0xb4c41040a38146 0x30605183810146 0x174c410891f0f51 0x22d2169c0c105ee) (w 0x1b1c0d3831b0966 0x1aec47e86210cd2 0xbdc0c8864f0d7a 0x1ea441c839b0432))) (q (q (w 0xc6616988211056 0x15d445f85bb07e5 0xe8e06d826f136e 0x30416984ef0632) (w 0x13bc1d142d38146 0xb4c3fb80c10ba6 0x1ef430380c18146 0x2952051c0a30182)) (q (w 0x141415785cb04f6 0x194c36386fb0a92 0x25ac35e88fd0d72 0x1ea441c82190a5e) (w 0x17542eb87f71056 0x28e06084530146 0x160c5c78365104d 0xa7c54a83f70af6))))) (q (q (q (q (w 0xf72060c46101c2 0xb1c3ed42d388fa 0x212c2e789d713ee 0x19842f182f714ee) (w 0x30a218ccc590d4e 0x14e43ed82c7059a 0xc6437c86b7165a 0x18ac33086a7192e)) (q (w 0x17b411a85e318b2 0x12ac17b823108de 0x20bc1cd8776846b 0x29f42b688f48633) (w 0x101a1b2c16b0592 0xb2456243a387a6 0xf764cc8728879b 0x1b843f9446b84de))) (q (q (w 0x1d02278c46b0917 0x10c40614527827e 0x1f42f4866f0cb6 0x1cd42ec873c8863) (w 0x208c2ec883a8c6f 0x17ec13b82428cd3 0x1bc4091818f0c82 0x2cc0958a591232)) (q (w 0x2342059c59b0462 0xdf41ad81250c06 0x172c52c89930822 0x84443886f1108a) (w 0xd5c31585fb0412 0x2ce2cd80b3049a 0x48e11885d9105e 0x19a4091881b0165)))) (q (q (q (w 0x1b8403e84f10c6e 0x172a059c46b0462 0x17ec43886f10a8a 0x8c412683570c56) (w 0x27c3d341238b36 0x2cc3d5879f0bb2 0x2ce235827100fa 0x4961fb87d707e1)) (q (w 0x1d740c7c13f0e79 0x90e12280b28413 0x1bc4422848f14b1 0x9de31585fb10e2) (w 0x134c0b184a9098d 0xd5e2fa86b9034e 0x202441686f50ff1 0xd6428a435b9046))) (q (q (w 0x69c46f824a86b3 0x10460ca88a886fb 0x1282235c573126d 0x4fc3a844a9888e) (w 0x1ecc00087b489e3 0x151618284068a2b 0x2ab2301c6a91559 0x299c60946378592)) (q (w 0x151624185448d1b 0x1dd2348c4831609 0x2e8234dc7790002 0x2d5a35dcacb0002) (w 0x120425446d98906 0x11cc29a85ce8953 0x1adc0d184b688e7 0x26fc37b86f90d52)))))) (q (q (q (q (q (w 0x141c25589ab0a5e 0x1c2403c87b08347 0x42c08a874e8deb 0x52e148814a822b) (w 0x1dd62bb8583080d 0x1dde15e82bf080d 0x1d121a4c59b0691 0x1b0c28c47b7828e)) (q (w 0xa1c15745198c52 0x1ef65988c0a8d87 0x273a3ebc13f0e51 0x9dc18947db89b6) (w 0x1a6a13bc231050e 0xbca34dc1f317ce 0x196431242f389d2 0x1fce29787888cb3))) (q (q (w 0x514498844f0ef9 0x1b543c8859b0462 0x1a7427389b717ae 0x3c00480130a5e) (w 0x71c62e444f8b0e 0x74e0e9815b02be 0x1b4c3be82770cbd 0x14bc34e84e714e6)) (q (w 0x2400983ed0ce6 0x113a413c311001e 0x4c138865f0322 0x1fca227c00f0012) (w 0x209c36a47f38aaa 0x113c3f9879103a6 0x161c00780090026 0x1d94179869c889f)))) (q (q (q (w 0xabc1898a1d040e 0x1bdc32985fb10a6 0x8c414385cb0dfe 0xfb40e986730daa) (w 0x4c2cd85ab089e 0xe1a189c00f0012 0x9bc32f86d517d2 0x4c2cd831304e2)) (q (w 0xc4e227800f0012 0x13845eb81930f11 0x1ae437f81130f02 0x6441c3863d0c82) (w 0x2e4432f826f0daa 0x4c00780090b0e 0x194c50786ca8fe7 0x64410c86bd035e))) (q (q (w 0x155433987890226 0x2e4432f87f307da 0x2400983130f22 0x6be2278587001e) (w 0x6e44f280770459 0x5740ad800f038e 0x86c382415d839a 0xf0c34e41c7840e)) (q (w 0x26dc36a876b013e 0x4c004800f0b0e 0x4c3a281470efa 0xba20e6c00f0012) (w 0x19cc32f822d82d6 0x27c34e84db09d2 0x1dac00780090026 0x9bc0e94313850e))))) (q (q (q (q (w 0x16ac0e683130ed2 0x5c0a6877c839b 0x4c13785a517ce 0xc4e0ad800f0012) (w 0x86429784b90c79 0x4c271865f070e 0x30d21f6c00f0012 0x243c363840911fa)) (q (w 0x30240a38c0b08ce 0xfe429784ef038e 0x4c33987890cea 0x1e241f6800f0012) (w 0x2f9c58b85950efa 0x19d418986d50b0e 0x71e0098009001e 0x1b340d5831709ad))) (q (q (w 0xe1c31e85f50d72 0x1e2410c852f0322 0x9c432f83130daa 0xc5e009800f0012) (w 0x2e42bd80a90e49 0x25341c386830cee 0x174c5eb84db0ce6 0x71c138865f062e)) (q (w 0x7343c883130daa 0x2400981af0cea 0xa1c5ea41af801e 0x81c237823518b2) (w 0x9c434482f30efa 0x1e0c3b582d50eca 0x197c13b8790838f 0x29cc36985d30efa)))) (q (q (q (w 0x3c00480131172 0x7ea0e6c77109ce 0x18f4108827d0d72 0x5ac1c3898f05d2) (w 0x734138865f03f7 0x3c0048013038e 0x74c000876e838f 0x3c0af826f04b6)) (q (w 0x57e0d7877902b6 0x1b540d781c70ef1 0x4c004800f02be 0x65c30a41c78f1a) (w 0x17ec4a380bb070e 0x16c437886530c82 0x1e44143859b0462 0x136c26385050a36))) (q (q (w 0x5840ad81c70f02 0x1b540d787790ed6 0x24007878d02be 0x8d4339415b8026) (w 0x13b4271877d0cea 0x1e0c138815d0d36 0x27c3c881af0ef2 0x1e340af86d50ed6)) (q (w 0x1e240098009001e 0x1bfc0c9415d82b6 0xe1c31e86410d72 0x14bc0ae865f0322) (w 0x24007815f0daa 0x1e340ad87890026 0xfdc21385b68013 0xc6a007c2c30966))))))))) (q (q (q (q (q (q (q (q (w 0xbaa009c37505ea 0xbc45b2415b815a 0x2dc05f800282bb 0x1dec13940038462) (w 0x2dc304415f820a 0x6be1c1830c82c3 0x71e162850d1091 0x10e269804309a1)) (q (w 0x129a0e6c45507ed 0x111425041d3876e 0xf842db42358902 0xba622a8ab484ef) (w 0x1f8c179c587080d 0xc4e00482bf057a 0x9c436a802f0cbd 0xd2c3868be704de))) (q (q (w 0x119c004833f068a 0xc5e2c387e2805f 0x312a017c02f0625 0xabc0d6822f02c6) (w 0x1dc32f821904c6 0x1c34137810b00aa 0x188443586d501a6 0x211437f86530c82)) (q (w 0x1b5c18b840d01ce 0x1d1409f8143010e 0xbc34a831308ce 0xcfc1a282bd0696) (w 0x3032017c009057e 0xd141a5802f0f6e 0x16ca017c009067e 0x10f40e341ad885a)))) (q (q (q (w 0xc4e2708936838f 0x1504386876d1582 0xd1415d834b0582 0xc5e2d58009067e) (w 0x19ca1bac45507e1 0x2ddc35d43ed8eda 0xafc15d83170d2a 0xd2c19f8345005e)) (q (w 0xc4c1f643178012 0xb042a086bb0d2a 0xcfc1a2802f0576 0x1a321f6c0090696) (w 0x18d44d483390ac6 0xc4c339850702d6 0xcfc16085410b56 0xfc421383f50162))) (q (q (w 0xfb400482bb057e 0x1a542308cb2889f 0xaec1f683f1089e 0xd1418b8c0d057e) (w 0x1f8c004834b067e 0xcfc1a2834b11f6 0x5bc63c43178012 0xcc20b7c95f0522)) (q (w 0x3cc3a2429180f6 0x1c34276829087db 0xaf415d83170cbe 0xcfc1a2834b11f6) (w 0x28c433b42918012 0xaec18bc649016a 0xd2c0178acb057e 0x1b54004833f068a))))) (q (q (q (q (w 0xaec518444f8522 0x259432f44b9857e 0x16ac1898673089e 0xd2c47d85410582) (w 0x2415d833f068a 0x28c435d444f8fc6 0xafc15d844f0d2a 0xcfc1a2834b005e)) (q (w 0xa4614886d50012 0xaec15f8241062d 0xcfc1a2802f1596 0x12e218bc0090696) (w 0x39c5a5444f8012 0x110404380d3020a 0x9bc0c886bb0d2a 0x113c33b83170cbe))) (q (q (w 0xcfc148802f1596 0x12e6004834b068a 0x3b426786670749 0x11ec23b83c701ea) (w 0x64425c85e31696 0x197c227867705ee 0x2b2c1588649062e 0xd2c19f8345005e)) (q (w 0x2b2a18bc2910012 0xcfc1a2802f07da 0x197a1d2c0090696 0x14a426540f181e2) (w 0x7b44fa43ed830a 0x12e660a84cb089f 0x1a54324876d01e1 0xd140178acb0002)))) (q (q (q (w 0x3c6004834b067e 0xa8e1f382a30499 0x109c0b186dd0569 0x2c405f84b906fa) (w 0x21c14382190546 0x229442986b913be 0x1a2c34786210bf6 0xbdc5b481d90d26)) (q (w 0x24dc271865f07da 0xac432482c10a82 0xc5c36a83c70576 0x2b2c00086950522) (w 0xd2c19f8345005e 0x19ca043c3a50012 0xc5c36a808701e2 0xdd42f88016810f))) (q (q (w 0xaec15f80870cee 0xa3c56540178012 0xd1400b8c0d005e 0xa44004834b067e) (w 0x21e2978b28802f 0x2c1a00bc0170fc5 0x120458340f18906 0xf8c4a08c3e83b3)) (q (w 0x2fbc49b4291878e 0xdd606c83f48547 0xdf603280710d49 0xe9605684c107e9) (w 0x28c21f6c3690f95 0xb7454d415b82b6 0x364014810a8973 0x12e625c8b8c8983)))))) (q (q (q (q (q (w 0x134e0c882f704c9 0x28722aac2190d85 0x114439145f18ace 0x4dc152813a8c13) (w 0x176426d8596826f 0x185627487a4854b 0x254a31ac3931361 0x176424e46678902)) (q (w 0xb7c1ba43ad875a 0xdd622683f285bf 0x2f5a0e6c0d50399 0x27e4202468d89ce) (w 0x64450481290d72 0xbdc079847d0f56 0x1a6e0358c988d27 0x1b0e0f980d5145d))) (q (q (w 0x20b43d582d5102d 0xa943d788d30ff2 0x123441d86691172 0x4b43b046cb83e6) (w 0x138c46d8817025b 0x42a369c1f30d96 0x4b436546d7976e 0x2e44175412d83e6)) (q (w 0x271c2c380ad14c2 0x1b4c096881707a6 0x2742096c6c303e6 0x2cac08583f30056) (w 0x1eaa015c455039a 0x4b401586cb0916 0x4b60f987910d86 0x1f0c5c880cf0dad)))) (q (q (q (w 0xf7c0f9812d119e 0x216c4d782ea819f 0x15d42bb80ad1462 0x233c3e180f7019e) (w 0x33e1ef81f3025a 0x14bc15783570ca1 0x9ec3a58b2f0322 0x22fc2c480ad14c2)) (q (w 0xf7c46785750aee 0xe0433482190bb2 0x1eac246812d0f86 0x2e02067c1f3019e) (w 0xaec19580ab074a 0x28c40828b2b0216 0xf5c59582be8157 0x2fc453040ab8156))) (q (q (w 0x33c2ca80ab0982 0xf7c09687c3119e 0x1192055c1f30f22 0x2a067c33d068e) (w 0x21d2096cac9060a 0x30140ba432b91c2 0x740ef830304fe 0x6ac0d383390b6e)) (q (w 0x1b24320862110a6 0x64410c88b50da2 0x21742b5830283bf 0x740ba86110386) (w 0x188447e81ab034e 0x86436886c70c82 0xebc638401d8322 0x14bc1494175876e))))) (q (q (q (q (w 0x12b43dd827f003a 0x50c3a4401d871e 0x143c00e8500834f 0x12b43dd838f03be) (w 0x119c0f2401d8432 0x760c8801d094a 0x29d20efc4e31125 0x1ed419cca070c76)) (q (w 0x64426d87490786 0x72245c1df0f26 0x79423384a1084e 0x1efc0ef87930322) (w 0x2ac28a401d89b6 0xfb2260c7c311a6 0x1ed428a80010bfe 0x162626d801d0f86))) (q (q (w 0x39425281af0811 0x16641a145ff8906 0x148c2e385bf04f6 0xd0e3e18bd318e2) (w 0x309a308c3830811 0x1b64384826700b6 0x12a41a185ff01ce 0x743e182190b12)) (q (w 0x136c27087bf0f62 0x760ef87930322 0x7944ff86850dfd 0x64424587bf1856) (w 0x161c3da81df0f26 0x7921a1c01d0b1e 0x25d43df874908fa 0x161c3da83430f86)))) (q (q (q (w 0x1e4c0c8801d0b1e 0x6444a2401d83be 0xb7418943438a5e 0xc4e2ba8573115a) (w 0x9d420283551781 0x210c073854b0a92 0x25740de8109040e 0x15a40c4819500ee)) (q (w 0x2ecc04384d70e12 0x1ecc18987b10fbe 0x1eec3d68769016a 0x1bdc429852f0b36) (w 0x1ed437d86cd1252 0x138c44d85950b0e 0x1be435b83430f26 0x1f0c61586ff0c82))) (q (q (w 0x742ec87bf0baa 0xd0422c8084803b 0x6fc018810a810b 0x3232043c071040e) (w 0x34408143138572 0x122e4fe81128687 0x7ac2ab8367094d 0x135c1e08c8c89af)) (q (w 0x122c29685ab0e92 0x743dc859b1136 0x226c24587e70bb2 0x135e2cd801d0f72) (w 0x17643df87d90225 0x162600e87b90b2e 0x21c0dd81630415 0x6242c4879300e2))))))) (q (q (q (q (q (q (w 0x1f9c28387d9148e 0x135c2cb85d90f7e 0x2d6a043c01d0f72 0x15d42c3851508a6) (w 0x21c3e185d50b1e 0x14545ce80a2810f 0x1754253420b8f6a 0x5d464644d78f86)) (q (w 0x82c254874909ae 0x742ea84c104e2 0x524384420b8f86 0x116c28a87290db2) (w 0x1754105845317a6 0x141c519420b8f86 0x1b641c787bf1496 0x82c24184a5142a))) (q (q (w 0x163444d801d0f72 0xe3404444c1810e 0x1ac0cd8103094a 0x69c3844089868e) (w 0x130407e80890337 0x22621380870b1a 0x1c068808516b9 0x1d2404487d7034f)) (q (w 0x42c016809c8113 0x1c2403583c1005b 0x81c3448793042e 0x1bac3558636842f) (w 0x3642db87b3071b 0x1c4211810b11c2 0x1efc28382190f26 0x743dc820b042e)))) (q (q (q (w 0x23844b38922842f 0x2c406c80d10f66 0xe7c51944c18f72 0x85c085806b0e12) (w 0x141c26087b10112 0x7410584270f72 0x135e18987488983 0x2c5447045898bb2)) (q (w 0x194c0a182af0e12 0x162423385cd0dfe 0x1efc3a4820b0b36 0x1ec421382170982) (w 0x2acc1ee40898112 0x85e0448073000a 0x69c081869101f9 0x85c2c683dd01a2))) (q (q (w 0x226043808900e6 0x1284394858d1435 0x68c4d484670882 0x141c2cd87e703aa) (w 0x2e743df87930f66 0x82c04384e709da 0x69e044801d0f72 0x740eac1a109dd)) (q (w 0x21e2a081a7010e 0x1ecc31b86f31855 0xbc43da85870746 0x1ec43ec866512d6) (w 0x743dc8507034e 0xb438442178416 0x26fc1c7839f040e 0x166c10b8467167a))))) (q (q (q (q (w 0x21c3c9889b00e2 0x82c00e87b90a0e 0x2d62016c1a70f62 0xf4c3da80f30fbe) (w 0x69c0448b5b078a 0x2ac43d940878e92 0x31c2043c467010e 0x120c24081a78e46)) (q (w 0x176404480870f6a 0x1d24189802d0f7e 0xb601687bf0bb2 0xf72043c175094d) (w 0x211c3d9408988aa 0x1be422a80f31252 0x119c422832b0e92 0x114c28a4175884e))) (q (q (w 0x5d61fc81750f86 0x31c43e184590655 0x5d43da848317a6 0x5d623384270836) (w 0x16c3da85170f65 0xbac3848481039a 0xe3c1da83c118e2 0x1e4c25387010f62)) (q (w 0x1ee434485d9118a 0x16e0ba802d003a 0x26a437288711239 0x166c1ee805b0f7e) (w 0x2c2a02dc01d0f72 0x1ee42cd884511c2 0x226a105c467003a 0x1da406a802b0346)))) (q (q (q (w 0x82c233801d0f72 0x9fc1458c528347 0x83409983490a6a 0x1ecc283859b0432) (w 0x1ee4233805b0346 0x4ce3d687bb003a 0xe4c38486f50add 0x151c103821b071e)) (q (w 0x9fc62985350a92 0x1b3450e895d139a 0x211437b86fb10a6 0x1ed4241848118e2) (w 0x119c3dd87ad016a 0x4cc3c985070b36 0x1ee410581a30f66 0x66a02dc05b003a))) (q (q (w 0x16c3df85d9199e 0x120c0d3405b82ea 0x1f0c2ea85150952 0x1f0c303817500b6) (w 0x169c638413380b6 0x129c38082470ee6 0x1f0c2ea8175003a 0x66a099c13300b6)) (q (w 0x4cc28a84a9010e 0x5d402d87c30baa 0x220a043c4a100b7 0x109c02d84a5071e) (w 0x1ee43e18507010e 0x163a099c7bf003a 0x161c348811d09de 0x21c0998bd30a2a)))))) (q (q (q (q (q (w 0x2242504087803a 0x1b52043c08700b6 0x135c043408981f2 0x3ec044408780b6) (w 0x4ce3ec86648113 0x226044840905e2 0x1e4a0bac5f91135 0x22243ef807b0bf2)) (q (w 0x2243da87d90fce 0x17643df85d50f86 0x1ee4016805b010e 0x13b40de419b803a) (w 0x6446168793040e 0x1f7c0c481750336 0x1f9c3ec8889148e 0x17543e180890f6a))) (q (q (w 0xb402d85d90f7e 0x26e4043801d0f72 0x2e1c1e78bac803b 0x2a64245402d8472) (w 0x44c35e86410322 0x21e2e9867e80b7 0x2512044c19103c9 0x12920bac6410d6e)) (q (w 0x120c07882f3035e 0x141c55640f18b0e 0x68e42a84928337 0x1be20c6c2370319) (w 0x5d62e586ff02ea 0x28320d3c5870745 0x6be29788fd10e2 0xaca020c04115f9)))) (q (q (q (w 0x1cc58d41bd8046 0x82e30186c883cb 0xaf2106c7d30a0e 0x69c13c8767014a) (w 0x2961e98b5b11ba 0x14bc0ba856313f5 0x1aa44298ab6834f 0x14bc1058548842f)) (q (w 0x1c06880848417 0x1ec4069872e848f 0x2c8c4f186648567 0xbce13887aa85d7) (w 0x1cc2189c35b1075 0x5c34e432b851a 0x1fac503874e8693 0x11742e2435b8ff2))) (q (q (w 0x32c06e83488747 0x1e6c000879c8197 0x1c540a1875481bb 0x1d7a0a0c141079f) (w 0x440a43dd92de 0x3641a2448b900e 0xecc19a44c18192 0x8f400b42d985b2)) (q (w 0x5e12f818304b2 0xa2c15781dd0b61 0xece24084a48517 0x135e22284510e19) (w 0x12f21b4c5d506d1 0xf640ec44bd8baa 0xf662ea83ec83b3 0x146204fcb6b013d))))) (q (q (q (q (w 0x1c04243ed89ea 0x2162c5867a800f 0xa0adc0db02b5 0x7fc047400380fa) (w 0x4ea0ffc09d012e 0x7be0f7813703da 0x14563b18c15026d 0xf8c1f28a9f0379)) (q (w 0x145e1698760837b 0xd220dec9690379 0x9b41bf45198016 0x166c4d4456f8b0e) (w 0x3e407d86c48b13 0x190437f835a8b17 0x1fa4000874f14ea 0xe045e588d50322))) (q (q (w 0x9bc3d785d90f32 0x1fa442d815a86b7 0x23543f880b503be 0x9bc2c985770aea) (w 0x9fc629415b8f62 0x1b3454e89a906e2 0x1bdc37d821510a6 0x4cc2e58411185a)) (q (w 0x2fdc27187ef0d02 0x1f143f880b50fd6 0x14bc2ea87f90b36 0x1fa42ec87f50f62) (w 0x1b9443885ca83bf 0x3dc53187ef153a 0x14bc0ef80db0056 0x166c2ec87f50ee2)))) (q (q (q (w 0x1ec413785d50ff2 0x42c014831681ef 0x235c159825f1656 0x9bc13d828d14c6) (w 0x1fd42ea87f90f62 0x1e6410c85010bb2 0x17643fc87f501ee 0x166c0ba40298baa)) (q (w 0x43fa87f90a5e 0xe043f4819106b6 0xa446a815b0f32 0x2e8a014c7b104de) (w 0x136c1e140f7819a 0xebc241849e82b7 0xace5b3801c83bf 0x149a18bc4550a4d))) (q (q (w 0x149a1adc35d039a 0x31bc1ea83f301aa 0xc5c1ad87610e02 0x139c1e143178ec2) (w 0x1eac61c81d086b7 0x74627084ed105a 0xdc61e3889916d1 0x1d8401784230a4d)) (q (w 0x29a440b43c381f6 0x287c514805e8847 0x1eac344883b0ec2 0x17e4048423102e) (w 0x1ae432086fb0825 0x2ac02f44138d7a 0x2c8c20b84b480bf 0x2c84563885d0b96)))))))) (q (q (q (q (q (q (w 0x1b1c10588fd10e2 0x14bc3f28bb30436 0x30941e144178956 0x105c38f80770212) (w 0x20b4055880914de 0x165441d87f909c6 0x17c2c387af06fe 0x1d8202fc2f30f56)) (q (w 0xbce02f81a10d26 0x205c50f8a69149d 0x2ac40488d30787 0xc4c07f8b8c882f) (w 0xc4e40487f9105a 0xc4c6098abf0a9d 0x2c8c41d867f0aea 0x1ae437f83c30322))) (q (q (w 0x18f4320862d0bea 0xbcc43687f90c72 0x17c2468817143e 0x9bc3e182310ec2) (w 0x74441d4313882e 0x3c463743c386b6 0xf0c253844508a2 0x1f0c1e98a71062e)) (q (w 0x3c6189841704de 0x120c63784590a4d 0xc4c3b084a50766 0xedc64c4317894e) (w 0x128424083b398de 0xc5c18987610e02 0x1d0434c82628787 0x8c44a98a1901ce)))) (q (q (q (w 0x31bc1d78c988847 0xf0c24a835f0846 0x161c0788809062e 0x105c13787c30626) (w 0x50c3b040f18ec2 0x3262189c3af0e3e 0x1a5413d86e102ca 0x39c07d80f915ce)) (q (w 0xc5c33383b2862f 0x161c24d86690432 0x17c078848d0626 0x178c3fc43138ec2) (w 0x205c078848d0cd2 0xecc1de8c988767 0x1d84189881708fa 0x1fe4522871e8627))) (q (q (w 0x11c0338061102e 0x1b3c02a80c70d2a 0x19a410c8109020a 0x9bc02f848d01e2) (w 0x287c04443b3803a 0x19a402f80fb077b 0xef21e1c0f1091a 0x17c0f4869501f2)) (q (w 0xf0c078848d0cd2 0x2c4c64c43bd84de 0x205c5cc86950ec2 0xf0c1de87f905e6) (w 0x741d983bd84de 0xc4e07884990626 0x1c7a1d9c3bd0039 0x287c0a1840502ba))))) (q (q (q (q (w 0x1fe40e888170ec2 0xc4c40b83c705e6 0x21ac31f894b0cd2 0x123407880e70766) (w 0x4d40e4811e82bb 0x1124035807f0466 0x50c18b80d10e3e 0x3ec07c87610d2a)) (q (w 0x2b9c13d86e102ba 0x17640d080e70766 0x123407886690432 0x22208fc31300be) (w 0x1a541ed840b08ce 0x1234078866900be 0x326209ac587023e 0x1a6c09a415d80c2))) (q (q (w 0xd5a09ac76102ba 0x64410c81a70a0a 0x253431e882d0a5e 0x4242c681a7870e) (w 0x3c4334811f00be 0xd0a09ac135091a 0x7440d3407380e6 0x4d440b82f30ff2)) (q (w 0x3c4246866900be 0x1a540ae8760826b 0x42408286cf018e 0x47c09a801d04de) (w 0x131c4c7882c823f 0xfcc28a81ef0afe 0x16343e180d508aa 0x2024055826f0166)))) (q (q (q (w 0x19a42ec8219023e 0x17c0d0848d01e2 0x2ce297805a80bf 0x3c6196836315d5) (w 0x47e45286a91145 0x271a09ac4cd11d9 0x11145a1415d85ca 0x194c60f41a787aa)) (q (w 0x17c41e41d18c82 0x27ba119cb8903df 0x208a179c30101ea 0xf2c26741ef83de) (w 0xc4e1f583e50792 0x2ca218bc0fb15c9 0x1441a4401b8036 0xd0e0848a1b184a))) (q (q (w 0x7aa110c2250441 0x227c54743578712 0xd8e269856b0ada 0x24ca1c4c435115d) (w 0x12ea1d9c6a10aca 0xd542d743bd81a2 0x1f021aac4390926 0xe2c3ad401d803a)) (q (w 0x111c22b8aca8787 0x168c11b86048797 0x41403b827287cb 0x74449c43eb8206) (w 0x8e40c641d18bf6 0x860108502831b 0x7a45cc83170691 0x101655c89c68473)))))) (q (q (q (q (q (w 0x225a1b3c3670a55 0x9c1a244178902 0x108e2ea84a8804f 0x202a23ec05f1045) (w 0x116c2e344958002 0x129606a802a8937 0x1cca25ac0d31621 0x18ba25dc7310002)) (q (w 0x205a266c16b0c5a 0x15a409a44d38eda 0x214c49e413586ca 0x29621b2c5070d52) (w 0xeec2fd86f1120e 0x5ac09a4503850e 0x8c44aa41358592 0x1aa442983248a4f))) (q (q (w 0x9bc00e43258a0e 0xe061c0801c8ad3 0xbe607a82f90805 0x68e215859d0345) (w 0xa2d1c14d0975 0x43a945f9807e 0x27a46268be08bff 0x327437b8287114a)) (q (w 0x10d41e3807d1382 0x173c31d886a8c07 0x101c206846701ce 0x98c2fc8260880f) (w 0x19042fcc1470462 0x125624a87fc8c0b 0x1f4131818d04cd 0x99e4db801c831b)))) (q (q (q (w 0x18863ff8b850e6d 0xdd2202c4050039 0x3c1b2437587aa 0x3e4298507042e) (w 0x34c5898b2b005d 0x1ffa017c26f1732 0x217a137c0010146 0xb243cd436588c6)) (q (w 0xbc00e44638f32 0xe9c5e38784805f 0x2c1a6462f8762 0x18ee63e87aa869b) (w 0x1d5231fc1430e29 0xa34399465185a6 0x5400885188ccf 0x74c50c86d90a33))) (q (q (w 0x215a334c45b03a7 0x10ae234842b0b3a 0x14621a6c0110699 0x146222ec44b08ba) (w 0x167c305467b8762 0x18b442986cd02de 0x5be28386390c7a 0x182e3fa809f0051)) (q (w 0x2a72340c26d0039 0x72342c9ab10e6 0x310a349c05f013e 0x222c510844305de) (w 0x1244276807b03d2 0x9b41bf85750ade 0x7a64598499092e 0x17c136c60b0d26))))) (q (q (q (q (w 0x2964095824c85df 0x72095c28d0462 0x17ec429812b03d2 0x1cf442286ff0dee) (w 0x17c233860b05de 0xd0c24c8a2083d3 0x13b41e88271111e 0xa20f4c1e90fea)) (q (w 0x932177c01d083a 0x18b4429821704ee 0x17c13681e884ef 0x1fa400087ea83d3) (w 0x9c4136c1f317ce 0x7a42ea888f03d2 0x7142958b4683d3 0x2bac0f5890d0402))) (q (q (w 0x1a240f441eb8776 0x8062ac858883d3 0x9b43fa809f00bd 0x9b613880290d12) (w 0xcc41c782c31099 0x4cc178807b1442 0x721a1c4ab0a0e 0x9b404f826b84d6)) (q (w 0xdfc19b847c86ff 0xdfe13684ed091a 0x1cda1a1c52f0685 0x214c1a187ff1482) (w 0x7417786f70922 0x13b4297809f0b96 0xcdc02f859b04da 0xcde13684ed06fe)))) (q (w 0x1bfc320886d04d5 0x236c409875d140e 0x261c02f868909da 0xc43bb426b84e2) (w 0x13b42c3831713ca 0x9c403d8c25135e 0x63 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,93694924242949546480672774),(3,1013422626637512837),(4,163),(5,119860593524869),(7,126038375674401963643805756),(8,119860593524871),(9,13209345991335188439108),(10,119860593524883),(11,69217939977471082215030897),(13,59485244966323649692154917557346189356),(14,1474612),(16,846779399838072843353612001286),(19,7637681711578803675270),(20,1121520015695740980),(21,8301994201055870820500),(22,549493036447744019),(23,9187446908948635852852),(24,9187478466035623207074),(25,611612505554079163135789801636),(32,1612459097478021127),(33,108210888628095210616373320),(35,122060220211335),(41,20804984885),(45,7382802473),(47,138555177050236),(55,7674750854955835465861),(57,110511455912069),(62,67),(64,1139534412930949277),(66,626472924624391943853216170169),(67,1139547611433148617),(68,7584071721),(79,8389533749),(80,10404368998033204142103),(81,9335079439123485098071),(82,9187478468785342161058),(84,139102516822173),(85,1121520016569073788),(86,117112082899092),(89,7584129065),(90,761166616981053492),(92,1400675013006532637),(93,20804460563),(96,9335133490566223274141),(97,3099179116718851145732),(101,1080963426908545158),(103,1135030266232430748),(110,1139528367697362984),(111,1031445275242373253),(114,122060220784775),(117,309517049565681171328303276063),(120,70126110248358183530209478),(123,120960574529683),(126,14362534021),(137,196819964174377),(138,828743700128710672),(140,75566055071188231870718099),(141,67076517937193),(142,140754200223913),(143,15385039467770273890324),(145,563012079855247380),(146,70126147137343280272277672),(147,70126110207819734737518663),(148,23018913830),(149,1711537191580508189),(150,8043748802220925706402),(153,68727060865094),(154,3726625148993387438100),(155,76170444013856571673182348),(160,15033663632),(162,68725986730022),(165,11363757328498919055401),(169,1391667813751791620),(170,76473745654667421163258040),(171,563003285439946772),(172,1153060607928934588),(173,1121528813736173783),(174,1031442526463230085),(175,1117003220587298964),(176,14647097636781151133702),(178,990895282651799685),(179,6198497868668134137896),(180,68010121075103512023670824),(183,1000349550337257283003001471029),(185,10773348923201055662084),(186,8188182566),(194,810742502202318980),(195,1026915284316102788),(197,423371353878822932),(198,11437458731452430729220),(199,131951865233439),(201,1720571877821104166),(205,1603350194404761668),(206,11275657350),(207,11879637126),(209,4612122919274396909628),(210,1842034377115516977),(211,1031448024424554697),(214,14020088513048997437500),(215,27716886598),(216,12544240880419607224340),(222,38094624027329168798692464821819042187176074395720),(225,1751958533056086060),(227,114860497212371975625351241),(229,1112492474403037348),(230,123709353918621),(232,238048294379561),(233,77380107905922524633079953),(234,1080992018976014377),(235,102266259734690),(236,1108009218089869447),(237,13577312605488510509093),(239,1013430876867518609),(240,15385147558008279416877),(242,950370033166598281),(244,1121520017240039496),(245,5192920853160968408165078823174345),(247,16912449632),(249,1139547610023633080),(252,1387177408666705956),(253,6778429481),(255,7674773355910401163398),(256,68727060865116),(257,16644276255),(260,16107405424),(261,508966138299318320),(262,4612194980715517476881),(265,169337474686996),(267,15385147566807593812028),(272,1085469776657268881),(278,55529364168745),(281,2064508),(282,1153045214363574485),(284,1080982121559294133),(287,59380406329385),(289,1157563659410940060),(290,1278049),(291,123708816728197),(292,15033761832),(295,47834259144711),(297,77380587629366377950445736),(298,1157564209166614568),(306,391851653843959830),(307,136905708339252),(308,77380587593326032367927453),(309,9187491975734993690736),(310,1121520015696535624),(311,9335079431974511476823),(315,1032479775680821736644477886514),(316,1121518367436087431),(321,62125964107796),(324,22884696102),(325,1711543788650840109),(327,62128917241929),(328,3394592769464752218180),(329,1657386792661942313),(331,1139514621721690274),(332,1139514621251829917),(334,32039670540121858879045636),(337,76171182117838041390915780),(338,1121528813736173752),(340,191),(341,9335178533710866424028),(344,80273342496835),(345,140754200477748),(346,1711436585126035509),(347,30225949719762040749342724),(348,1153054010859307153),(349,887298196832829572),(350,896305396087570564),(351,950348591616016516),(352,124804368744580),(361,712735),(362,454911396019609641),(363,812186592452325406393152118854),(364,8892375595753301155976),(365,9335097462319832735945),(367,117112082866309),(371,1026937276964864197),(372,1013428127954018461),(373,62129185734726),(374,1026937276696404100),(375,9187491951542784294964),(377,441400597741355015),(380,1540282755446284295),(385,20804157487),(389,1121531563320606945),(390,113263121064070),(391,117661570228358),(393,841831266642862133021270769670),(394,563003285574426697),(395,118210990375047),(396,1657456611449118793),(399,6308642863),(402,15385147569556373078084),(405,954848891298807869),(411,1121520013615702088),(412,68725315518495),(413,15053020595190753755202),(415,923326993851793540),(418,932334193106534532),(420,131951194325124),(421,986377388634980484),(422,981900731069595794),(424,4612235513113841639501),(425,16107962480),(426,114860939934234693262360653),(427,5192920853160968408155732638793927),(428,13429734148748914237484),(429,1121528813467656393),(433,391853304453603350),(434,76472601794365677871710348),(435,1135037413527888044),(436,9335174023513430990996),(437,109960827248712),(440,3210116314930526470164),(441,1477232909882040388),(442,120410818715796),(443,3726656681889508171798),(444,1387137825308483604),(445,1116972981668618372),(446,963863238788849750),(448,1153058408100069428),(451,20804182057),(452,12544348973408069525572),(454,1715930838434750537),(456,1139543211977023645),(462,139102651064477),(465,9335178530960543686844),(466,8597142120531425009812),(470,9187564039927511089359),(473,1589839394113216572),(476,8892253978219175354504),(478,86321730297989),(481,13423403151),(485,9335065932723589333078),(486,1603340297994674249),(487,15033565280),(492,9335174029560744943764),(494,2031760),(498,229252201406490),(501,1116991673701925009),(502,37480722248663321169739820),(511,1116993873194958982),(514,64987621964039613358063668),(515,9076766473646993424437),(516,122060220711062),(519,1013428127551529110),(520,67077592096815),(521,24092983318),(522,9445872513899338244253),(523,77380144799410672321093833),(524,126035018123768025208995866),(528,68916188137913343383093396),(529,1139547610023682263),(530,120960709206173),(533,4612172460519565484112),(536,2535563671855190644012429787316228),(539,304565289076457720656460890156),(551,990887036851560596),(558,1139542661952872654),(561,7822320299544079278120),(565,76171440408285519812329668),(568,169330495365149),(569,210014305001551),(574,138555176222816),(578,15034212566),(580,125906229469331),(581,139104865665236),(586,1139533865390080096),(589,9445872506202488275101),(593,1153045214430625887),(594,1013427026496077981),(596,1153060607929049303),(599,900805693891338281),(600,309519165997544756919495245870),(602,8412544059460740776093),(604,574473397090807682966138028164),(605,1139528367697264668),(606,9335174023513430991036),(607,1139547611433074913),(608,959380530956247174),(614,126038634221539773659914281),(615,262470492295739760873408970758),(617,76170222351147474696445993),(618,391858252457254934),(619,1117016417478811854),(620,68725181423645),(632,14227767325),(633,77380587588826833874542796),(636,139102516387987),(638,1139511872942481555),(639,8560320698775479427205),(640,68727060529200),(641,93398965383687061780799541),(649,1711436586065633325),(650,76171182140351088638009492),(651,16912449623),(652,131956026753228),(658,1139527816062607517),(659,169333179719700),(660,1135039063399170220),(671,16040706222),(674,9076811512392852299977),(679,13209201877794634932228),(682,1441220607819030569),(687,1139532216055480348),(688,76473745681695617137934504),(692,16711622708),(704,170981440921638),(706,9187478466036428816584),(708,1711436585461653596),(709,1008924524165496928),(712,9335174032860353724600),(719,1711436585125765173),(721,1139528367697264737),(722,1139511872942538909),(730,37783433323425291303231529),(732,1139546507760279709),(736,633901772974222060485586952245),(744,1153058410315161801),(753,62128715915337),(754,1031444175731146949),(755,1769950938648330244),(756,1787965337157812228),(757,4612100396326377136148),(758,53332152852502),(759,1823994134176776196),(760,14020088508101865996339),(761,636377351706831180215142916232),(762,3481897),(763,92368641335345),(764,11437418222148481622037),(765,3547445),(766,16107044893),(767,139102582906910),(769,563003285574426652),(770,15975317264281031319573),(771,139104395993301),(772,1153054010859233485),(774,3350811),(776,999917328803684502),(777,3252517),(778,5192923331458935511643034457014441),(781,125351037165653),(782,1607818055877165076),(783,24181209932205710035435528),(784,93095700780472947628744754),(785,14352044320389790793794),(786,1783483730447679532),(787,1139547060267884750),(788,1842030525603495980),(790,3416373),(791,68010121084113462272213138),(794,20605326109423714648438051064108302364),(795,1603340847750488137),(797,1134999475543580712),(799,123154966773791),(800,3547447),(801,1387164214594281513),(802,14942340130748496445506),(803,851279296895164548),(804,80273342496875),(807,1612344197774909481),(808,15033172055),(809,3547457),(810,3252549),(812,1472735356159115308),(813,119688268305299409180672066),(814,1080981018557595760),(815,756685010740740136),(818,196820165500998),(819,963856090553565245),(820,77380587588825184271048849),(822,77380587593335930254500013),(823,14610298737421724516418),(824,5111761501465225093724939937620132),(825,1026900988382969956),(826,900800198816596040),(827,954843394345042004),(829,8855450585157538005193),(831,1153058410315260105),(832,136901614182452),(833,9445872513890747064361),(834,563012082607046716),(835,139104932995241),(836,136905372737705),(838,1139547611097391305),(840,1153045214095073481),(842,1134987379439861884),(843,886468443387365297128621801488),(847,34155733495852522185310281),(849,3514721),(850,963850593599782998),(852,3416421),(853,3449189),(854,3481957),(855,227056735207465),(857,68727060865084),(859,3449191),(860,3481959),(861,9335034403677772824780),(864,2271899778577775274351287710793772),(866,1008886589873487968),(870,3481969),(876,1153045214095073425),(877,309519165997544756919897989124),(879,1612350795784314959),(880,138548934582325),(881,51177427936563469212387987540404125700),(883,15385147560759206117436),(884,3099219652963989602310),(896,140752589652175),(897,1031441426616492201),(901,9335137994716411764893),(902,136354073264332),(903,309521885785499995704404811836),(907,1787976885251268612),(908,68725785681942),(913,1153054010859290829),(917,1121528813937500344),(918,1085493419378811013),(925,563010433071112265),(929,197370525392990),(934,118207634505758),(947,1121518367436087446),(950,563012082606710825),(953,1153060607123661005),(954,122060220711091),(955,74357129229031411410845828),(959,8449626716386238996644),(963,1026937826452086931),(965,1121523864859746468),(967,1121514518138241171),(971,1400675015154114601),(978,77380587588826834210037960),(987,80273342496865),(990,34156213124698791014170662),(995,77380587633869427754893516),(996,1117020815994978345),(999,508967237341282352),(1001,13577366650332836864017),(1002,9335137996365948010660),(1004,24093106289),(1005,616566985794377865346520776836),(1009,136349240836228),(1025,227056735150153),(1032,188022595969097),(1038,277331515939669825596911108140),(1048,13134536697925339521029),(1050,196820836663334),(1051,1013431976714641553),(1055,8707894651364685815941),(1056,1540284404713799759),(1058,25636610142),(1062,34156213174253781957345348),(1063,3383639),(1064,3383607),(1065,3416445),(1068,25636585585),(1072,27716730902),(1075,138003474981012),(1077,20804182038),(1078,170430141210655),(1080,3383679),(1081,3137917),(1086,5839167519),(1087,959382182840926341),(1088,3121521),(1090,8744711522236567945300),(1091,307042076661112988414421516332),(1093,120960574963893),(1101,12415565864),(1102,1391681012522254396),(1104,20737073193),(1106,3416405),(1107,8707894651363880632489),(1109,7933005284632488460420),(1110,1013427028241260745),(1112,1031448024156020871),(1114,1657386792527724585),(1115,2629943),(1116,1153058409979388088),(1117,101715294879772),(1118,81919253839900),(1119,1112492474403037332),(1120,959379434061930644),(1122,1153054010859290825),(1123,3137905),(1124,3023207),(1128,262470492037476332793191841836),(1129,140754200223928),(1134,120960709206164),(1139,1044947826982305928),(1140,9445872508950931939516),(1145,131951865233505),(1147,3514709),(1150,3383655),(1151,2941285),(1153,1139534415481462938),(1154,15384967400829514850324),(1156,24764170350),(1161,14362574934),(1162,110510986133649),(1163,14362091606),(1164,563000534983131174),(1165,1121512867863625780),(1167,53332152991785),(1170,170434436153382),(1172,3449175),(1174,1724930340168548422),(1175,3449161),(1176,67076517937190),(1180,169328817643556),(1181,11990861078954968186946),(1185,120960709206197),(1187,20804182054),(1188,1603336997244936233),(1189,3514711),(1190,55531041890345),(1191,32644723813294625893433412),(1192,562997787882020937),(1196,34155733401264832295256072),(1197,46732801286173),(1200,53332153016361),(1201,12544240884268099321929),(1204,15385147574503235821645),(1205,1612350795784314953),(1206,1108007568822427783),(1207,16644177951),(1208,15301640289),(1209,6789217066326187851933),(1211,76170591758968490735272132),(1213,92365487071272),(1214,828761849185280148),(1215,20737048614),(1216,3481929),(1219,9335174021312796885161),(1220,25636356147),(1222,117112081981461),(1225,1711436586065690677),(1230,16912449633),(1231,936828446616682629),(1232,11275083816),(1233,13422567496),(1234,16107044961),(1235,9187528003976283455560),(1237,210015110439006),(1241,14227873876),(1242,116554071703575),(1243,136905708339381),(1246,116558702321748),(1247,563012083076808752),(1248,210015110307927),(1249,391846156487090196),(1250,120960574455877),(1252,15033663584),(1257,4612235505416387600413),(1258,9445872513900143747292),(1260,196819964026950),(1262,210014909112414),(1269,1108009218089869510),(1275,4095582550115855319084),(1280,1855545176266244144),(1281,12349399175),(1282,3394592769464282038292),(1283,210015110225951),(1288,1117016417478754461),(1290,1153054010859249871),(1291,1153054010859167901),(1292,1153045214363574429),(1293,110513267908741),(1297,13422362653),(1298,1013431426018943123),(1301,9445872513900143747260),(1304,117112082825397),(1308,118211795779765),(1309,1878068121400131637),(1310,1013430327111630998),(1311,131948912238615),(1312,1711436586065502237),(1313,8449437547608159715461),(1317,131951059410985),(1318,562997787881627677),(1320,8892344050210917417096),(1321,1612344197774909478),(1324,208915598639164),(1326,1139534415078768788),(1327,140752589652063),(1333,1130533264211607716),(1337,1121528813467541688),(1338,170430141087775),(1339,25636356155),(1340,792713258406576209),(1342,30528992813381748808515604),(1343,12101573072442572177416),(1344,1032498819066746063026261762116),(1346,633901773785977887723682726069),(1348,109961632555080),(1351,196819158614057),(1352,7674777890300112208007),(1353,990909030104211613),(1354,1139527817807437981),(1355,1139527817807634633),(1357,70126147096801536703266948),(1358,1711436585461653564),(1360,1711436584052031547),(1361,1720550987703746607),(1374,13134644785966536564809),(1377,118207567093831),(1379,25636487227),(1383,76473265944715673285705885),(1384,175930249977901),(1385,1117025213370474697),(1386,8412674679794329354372),(1387,123314344747336099095494722),(1388,2941239),(1389,24092491814),(1391,125908377215123),(1395,32988905996310),(1396,70126110207819738898301060),(1398,1950091627557437460),(1400,210015110414430),(1401,8117490733720443977873),(1402,64382089111547529435299997),(1403,76171514222283961835004088),(1407,2031772),(1408,12349243415),(1412,1139547611433017528),(1414,110513267835025),(1417,101167217647749),(1420,7342560826347343609896),(1422,1121531562515046584),(1423,8560253131035562279046),(1425,25636511838),(1426,118209849131143),(1429,12349243527),(1433,756691059061342248),(1435,1108003720128938134),(1437,1724940787072729168),(1439,120960709206212),(1441,1031445275242807497),(1449,29058572329),(1450,169328817643540),(1453,120960574963845),(1456,122608030015634),(1458,1044949476249747601),(1459,140754200477877),(1460,1540278906820042774),(1463,126035018141776923609833493),(1464,1139547610023706844),(1465,1031445275242733716),(1466,990909029500035205),(1469,123709958094929),(1471,1013430876867518665),(1473,1031445275242733749),(1478,1031441426750709908),(1479,9335178530960543547549),(1480,136905708085417),(1482,9150598490336890831049),(1483,1108003719927685270),(1485,118209647952019),(1486,120960574890117),(1490,123709488226439),(1492,1031441426146295955),(1493,14362091615),(1496,936859236700815493),(1497,1657386792661884945),(1500,886464203772174832613747662885),(1505,1179745),(1506,9482747966750479745108),(1507,1013429776953188487),(1508,562996687095111728),(1509,140754200223925),(1510,210030746804294),(1515,1139547611097530583),(1516,140754200363189),(1518,1540340480276619286),(1519,136349979156614),(1521,13134536697925339783204),(1522,123160269398222),(1523,1139547610023649464),(1526,1139534415213011125),(1528,950360688592978068),(1529,8412679160296561352741),(1531,136904768676021),(1537,62129185734694),(1539,1112516666678870180),(1540,4169459609949992198192),(1544,8187715631),(1545,11363649242107862130708),(1547,103915929854108),(1548,119687567288493311217205314),(1554,12349235336),(1557,25636610161),(1558,68727060865072),(1559,945823973447241351029227618335),(1560,1153058409174081720),(1561,8782530966338520241272636886368262),(1565,3726656681889508171817),(1566,1711436585126027349),(1571,1657386791655301168),(1577,2535563671855448907461402672087084),(1578,208915598762037),(1579,1842030525804879918),(1580,227055460081737),(1585,175925417607213),(1594,981897982156013608),(1595,59243416400319521383055493),(1597,1819512527668027438),(1600,195719848296484),(1601,11275567144),(1602,15302099044),(1603,1540278906820042759),(1604,101166412365969),(1605,92369446043679),(1608,1008892638194090080),(1609,68010268698575899948548112),(1614,563003285909987388),(1615,92365352788008),(1626,16644833436),(1631,1121531562514907305),(1632,2031713),(1633,2031840),(1635,262472003526792244405962391596),(1637,1117016417277452433),(1638,16644276321),(1639,1153054010859290769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692188 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfc177864110d9 0x17c5268a070e7a 0x9ac4028271130e 0x7a413680311026) (w 0xcdc344875d0d12 0x17c413b40318012 0x251a0f4c50710a6 0x1425c426b8b02)) (q (w 0x15d40f289b7163e 0x2b7c16e84e107ea 0x9de2c389ea84db 0x166c2ec88590f4d) (w 0xbbe246800108fa 0x16c43d385430b95 0x12d413d8323054a 0xbbc5b38577117e))) (q (q (w 0x252c42989810dfa 0x166c200868b0d1e 0x42c082805501ce 0x59c00e889b01a6) (w 0x1234000847d078e 0x120463a416785ee 0x1a4425384a10762 0x1bfc35e8bcc85df)) (q (w 0x161c1e98544866f 0xdfe1a084f28687 0xec6283850d05ad 0x5c6168817114f9) (w 0x2cfa168c44b06fd 0x2d0c3e3437f8bca 0xe54236849287a3 0x142c0ed84b6872b)))) (q (q (q (w 0xcd427f8b1883b7 0xfc41eb857f065a 0xdd40b443d785ba 0x115406a82e3093e) (w 0x4fc3838727039a 0xb8e3cd879f0286 0x320a092c2dd0249 0x322a1fac8dd08aa)) (q (w 0x354645440188aa 0x721fac74707ea 0x51c3cf42e985d2 0x386070801c883b) (w 0x110e2d5863b050e 0xeb2225c52f0f4d 0x93c0b043ad8906 0x34e069801c8923))) (q (q (w 0x7225cc2870bd5 0x24242a5423d847a 0x72279c59b0a5e 0x5dc00e429b8536) (w 0x95e12b801c82ef 0x7212dc25b0039 0x36c00e425984b2 0x97612e801c81b7)) (q (w 0x7212fc25f0039 0x35c00e40c7818e 0x38e071801c81af 0x720bdc17b0039) (w 0xa5400e423b8476 0x5f60be801c852b 0x720bfc17f0039 0x90413941838306))))) (q (q (q (q (w 0x616120818484e7 0x7214fc29f0039 0x17cc00e44ff9116 0x150e518801c8a57) (w 0x722a2ca390039 0xa5c00e455992fa 0x15be521801c852f 0x722c0ca950039)) (q (w 0x2a0400e45eb950a 0x17ce3c3801c8be3 0x72305caf50039 0x2e6c00e46939706) (w 0x1a6e5e5801c8d33 0x7234ecbed0039 0x90454d44218842 0x1b2e4a1801c8d87))) (q (q (w 0x72244c4890039 0x1e2c00e46cf8e16 0x1b4e589801c8da3 0x305a0e5c1cb0039) (w 0x20400e46d58482 0x1b5e45f801c8103 0x7236ec9730039 0x169400e40338066)) (q (w 0x1496292801c8b4b 0x722dcc5b90039 0x2f6400e44fd89fa 0x158612085608de7) (w 0x1f6a37ac83f0039 0x30400e47058482 0x57e120815e8183 0x4da384cbf70039)))) (q (q (q (w 0x90432341378482 0x32e065801c8c8f 0x145200bc0170039 0x2fc400e45158482) (w 0x8e611c801c8e17 0x721f5c24107d5 0x2a4c00e44b5896a 0x4961208124803b)) (q (w 0x10e255852f0085 0x1462120c0d118ed 0x165a38fc44d08be 0x1d42042c58f010a) (w 0x2b6c08945ff8bfe 0xe9c33d41138322 0x234416783248cf7 0x141c4298c3d18a6))) (q (q (w 0x8ec14a825c859f 0x28645ca84a6852b 0x1c32192c6911422 0x132a392c41b06be) (w 0xfdc2bf80d90c8e 0xf4c456464787e2 0x103c51e80108e53 0xaec07d872f8612)) (q (w 0x2e74064800907e2 0xaea394c72907a6 0x1ca41f942bb8012 0x166c617472987a6) (w 0x5407c840e8e83 0x1d163948451088a 0x10c56381db0cb1 0x23f443886ab0d9a)))))) (q (q (q (q (q (w 0x104437286eb0dda 0x166c29784ab0b12 0xcbc02384c08087 0x10c41582dd171a) (w 0xfe44198839107a 0xdbc00483d30622 0xcbc02380268087 0x120c021402787de)) (q (w 0x146433d812d0686 0x111422984270012 0xd12021c72908a2 0xc141e9802710fe) (w 0x1ca424180e50012 0x135c02183bb0e8a 0x9e394804306b6 0xa943f4864f04dd))) (q (q (w 0x1a6c2b487fb14e6 0x10e344879b0bae 0x1cc4023c0b9128d 0x64416a87e90722) (w 0x2e640386890f36 0x76e2b084db097d 0x1fec25485c10459 0x175c0ed87ff0172)) (q (w 0x2e640386890f36 0x1c444c484670571 0x190437d814904c2 0x16e435e86b90e62) (w 0x2e415985690086 0x201c344879b0322 0x15ac54740438bae 0x8ca05cc8fd04c2)))) (q (q (q (w 0x176434d41498002 0xc162bb825a8573 0xd0e50a8627094d 0xd6e03380fb0205) (w 0x17542ec84d31025 0x5160c881448723 0xfbe2b483050565 0x1b24164800f0ff5)) (q (w 0x322438987d3041a 0x1ccc24d8816801f 0x111613d8285050e 0x1ab40d4801f1291) (w 0x190c31881530bea 0x64411f8505088a 0x20343ce8bf30722 0x1a2404f8812803f))) (q (q (w 0x9340588c8882a7 0x1ac410d85fb0e26 0x8fe16486370416 0x5c447b829d07d1) (w 0xdbc23880bd0c66 0x109c22d83cb0e66 0x203c28285090b7e 0xab411f436f8462)) (q (w 0x9ac0cb836f0416 0x1fec2b882c90a5e 0x205c05585d51612 0x9c4409823102a6) (w 0x12ac00f80310d12 0x10da00fc815101a 0xe5c4388859158e 0x1a9c10782150726))))) (q (q (q (q (w 0xb2431b820b109a 0x199a0a9c52f0956 0x1de405580db0056 0x17ac584402b8ad2) (w 0x54c28388170baa 0x203c13d802b0ff6 0xc42b4880d0f9a 0x244a015c6891026)) (q (w 0x54c28388170102 0xc440687cd101e 0x3a040c6891026 0x2043fd80ab01b6) (w 0xc434488130056 0x204a007c569101a 0xacc08985d90a5e 0x244a015c577045e))) (q (q (w 0x3c3ce802b096a 0x205400f8569101a 0x159c56d8834801f 0x14bc015c175003f) (w 0xc60c882a51026 0x18f40ba86b91069 0x204c040c9470a5e 0x2ae3ce819103b6)) (q (w 0x24c4089c42714bd 0x205c143859b1232 0xc42b482310156 0x5d2018c79d0322) (w 0x76e29780ab8322 0x205c409820b8b36 0x1e7401885d50bb2 0x14aa018c815001e)))) (q (q (q (w 0x205c04f848906fa 0x165c2ca85d50ae6 0x1a2413884e31026 0x3e40a800f0062) (w 0xc600789171015 0x8be1f785750749 0x304c4a480230a9d 0x34c12c40238462)) (q (w 0x16f4294423f853e 0xdbe11e825884d7 0x2e321bec0d30215 0x9cc083439181aa) (w 0x7d401b40fd81fa 0xaf201bc1810996 0x138418384c101fa 0x1c0c16e832f066a))) (q (q (w 0x241e98adf03ca 0x1bd4135825c81fb 0x2dcc01b80fd0306 0xcf418384c1057a) (w 0x1374197857f0b06 0x2b7c00481e5066a 0x36c081403785ba 0xf4c01b830f00a2)) (q (w 0x240f282dd065e 0x9cc08440fd95be 0xdc07e830f00a2 0x1c0c19a832f09c2) (w 0x240f283d305ba 0xd7c232403795be 0x3f62708cb480a3 0xdc3178051024a))))))) (q (q (q (q (q (q (w 0x1460048adf07aa 0x5e456983610a51 0xb743bf8b91114e 0xdc1ea857f0aea) (w 0xeac0a7871c824b 0x9b41a681799042 0x14406a88c10303 0xf5400480370c5e)) (q (w 0x14609283d315be 0xd32092c3830015 0x229c19883610706 0xf542bf82dd09ca) (w 0xdc56f800903ca 0x1b0c16d812483eb 0xe8a092c57f0662 0xd3422e83610c8e))) (q (q (w 0x13740bc83d50af6 0xb74028812509c2 0x2401b862f03ca 0x1460fa8adf07aa) (w 0x1a4c06d835f0301 0xdc31781f500a2 0x2b7c00483d507a6 0x2f1c5488518806f)) (q (w 0x2d0c16e81a708a2 0xb7c56f834900ce 0x174465a4051806e 0x4941218cb4824b) (w 0x2c742f0812482f3 0xe0c22e846b02f2 0xb741c88051064e 0x49601b8b4306be)))) (q (q (q (w 0x19c09280fd0661 0xb7c56f834900a2 0x49616e80370722 0x14409280fd0669) (w 0xb7456f834900ce 0x14601b82df0722 0xcd419680670579 0xeec1c8814081fb)) (q (w 0x2b7c16f80fd077e 0x14426e80370012 0x14f42ad403785ba 0x3360668ba880a3) (w 0x213c47e89d907f9 0x3f6236853105fa 0x2e5a092c17f04b9 0xfd43cf414181f6))) (q (q (w 0x25ac64941799342 0x1adc17181430f42 0x1eac3d38a070df2 0xf7c25085d50bb2) (w 0x1ea424681790f3a 0x9243a384010e8e 0x21c2ba80a882ff 0x11842e982530146)) (q (w 0xb4433d84a6810f 0x15042ea84530153 0x12120c0c0370f52 0x6060c0817f02f2) (w 0x12f42b480b10425 0x1e7c2fd81f307b2 0x1504051828f066e 0x1e740c0879905ee))))) (q (q (q (q (w 0x1e7a0c0c7a902f2 0x21c393814d0c0e 0x5e43ce81810f4e 0x4ac01040878f52) (w 0x214c4948b550496 0x1bdc37c81970bf6 0x166c42289310dfe 0x119c0bc879d07be)) (q (w 0x21c3d5828702fe 0x4ae3d483810462 0x65c32080bb1865 0x8c442289310dfe) (w 0x13841eb4181850e 0x1e7c09584970932 0x69e0bf87a91342 0x1a140cd84431389))) (q (q (w 0x1bdc35487a7092e 0x4ac2ec844b15e2 0x5fc23389a10f3e 0x21e3d480870f56) (w 0x1e840d385e30f31 0x4ac2ec87a7010e 0x5fc23389a10f3e 0x21e3d481790f3a)) (q (w 0x1c1c095c09f005d 0x2ecc3ce87a902f3 0x1b3429787990bc6 0x296422087270df6) (w 0x1e6c4d586f710a6 0x2c342fb417f810e 0x27c280889b01a6 0x214c52c84410e4e)))) (q (q (q (w 0x21c3cd89ab0dee 0x2cac00b417f82fe 0x18ec143889b01a6 0x16ac0bf801784f6) (w 0x15240f182ae82ff 0x9542e341a7842a 0x78e13d87ab0a0a 0x78e0f182ad0a91)) (q (w 0x15a40e984710e4d 0x21c3cd8b090baa 0x18145aa41e58b0e 0x1e7c0a68727005e) (w 0x78c15785f703ca 0x5243ce87ab0a82 0x194c2fd80870f36 0x2c8c37f86fb0d9a))) (q (q (w 0x5fe0bf87a90a5e 0x15a20f1c5d304a5 0x56c152879d0302 0x1eac4d0859b0f3e) (w 0x1e9c256879503c6 0x9220bfc7a902fe 0xe4c2a3418182b6 0x79623f874683c7)) (q (w 0x161c13b81d90619 0x108c0b4849c83b3 0x23443d5834f0baa 0x7743a384790962) (w 0x2ecc2a585470e0e 0x1e7c23387950f46 0x30ac5b887aa82d3 0x5a20eec6c710e2)))))) (q (q (q (q (q (w 0x1ea40f281dd16f6 0x5fc233897b0f3e 0x76463a41698a5e 0x1c1c24f83b7075e) (w 0x1bec36687a91766 0x9242978311158e 0x119c5bd41e588ce 0x7d60bf897b0f3e)) (q (w 0x1ea40ee820f0a95 0x5a44bd879f03ea 0x5fc233852f03ca 0x1e9c0c087a882d3) (w 0x11fc19d416982d2 0x50c383418188f2 0x119c23a879f106e 0x5a43cc817f0e8e))) (q (q (w 0x5a464f879c82d3 0xd1c0ec416982fe 0x17dc1cf84f282ff 0x56c3d3812b0e0e) (w 0x116c3d587990f52 0x1ea2095cc8302d2 0x56e043879b02ce 0x320c0ad812b0f39)) (q (w 0x522095c2490f32 0x1384384415b8c06 0x214c00b8a5883b3 0x5a421389dd0dee) (w 0x1e6c0a4859b0002 0x214c0de4017810e 0x6f60a483c7114a 0x6f40eec6f710b1)))) (q (q (q (w 0xc440b48427095a 0x11ec23b81490b36 0x21c3cd812b002e 0x2dc0cb8c32802f) (w 0x29645aa89190de2 0x226c14382310a06 0x5c3d38a730bb2 0x1e6c3ca81490f52)) (q (w 0x5a421384ad010e 0x5e4d0879f0256 0x6f62708587097d 0x5a422c844918e9) (w 0x2ec20f2c9a10f3e 0x103c07c865f05c2 0x11240f2812d074e 0x1e744588c8308b2))) (q (q (w 0x4ac4d0879f002e 0x1ea200bc76502d2 0x197c50d812b8b1a 0x39434880f101f2) (w 0x4b41d3840f0906 0x1d9422c844918ea 0x324a072c017010e 0x1c63a84810286)) (q (w 0xc4407c87470cbe 0x1e59980e516fe 0x17543d3809f0f55 0xca43d487090bb2) (w 0x161c3d440f185de 0x197c1ed80f1081a 0x2ccc00380730206 0x4ac574400781ca))))) (q (q (q (q (w 0x141848067062e 0x21c07282ef000e 0x163a3841d002e 0x172003c39b0c69) (w 0x2dc2f38601029e 0xe6c53f831b007a 0x1eac1068178807b 0x21c2318799097e)) (q (w 0x150427785870f42 0x9243d48005002e 0x285450b8c7480bb 0x5fc02e87a70bb2) (w 0x1ea44d0879f000a 0x176427381ea800b 0x231202ec017010e 0x176406e805d08b2))) (q (q (w 0x17600280870f52 0x1e6c3d481670f31 0x19e002879d010e 0x83c10a827f059d) (w 0x26fc34286df0dee 0x141c3ec852f15e2 0x1743d38c9f0292 0x1e843ca87a300ce)) (q (w 0x1e6c002879d002e 0x166418249010e 0x10a00bc45711d1 0x1204386405d8002) (w 0x1fc41e6882480cf 0x37616985fe810f 0x212072c2d30ebd 0xc44042c5d50c2a)))) (q (q (q (w 0x2052078c0e508a6 0xc4422980f1010a 0x21406e8030810b 0x9bc0598804810b) (w 0x3c00080a300ba 0x3e04280050622 0x52202ec7430cc9 0x18c3f14085862a)) (q (w 0x254031c00500da 0x281a036c2070432 0x64a04aca9d10e6 0x28e29788fd10e2) (w 0x6b206ec98d0b65 0x178c40a40f18b3a 0x296412784308257 0xa1c2cd885312d2))) (q (q (w 0x2dc05f8231078e 0xe64048831c825b 0x183c33784cf02a2 0x173438b847707f6) (w 0x1bdc157886b190e 0x193431c86630d16 0xa1c05f80b7025a 0x3ac2cd89d3078e)) (q (w 0xd62048c951062a 0x6c41f389930516 0x23dc32686f10d7e 0x18cc31685fb0c46) (w 0x2d54091842d087a 0x166c4a880910972 0x172a048c3c7050e 0x6fc00241239676)))))))) (q (q (q (q (q (q (q (w 0x5460be8004825b 0x96a0b3c58304b1 0x2a3a0b4c0c7047a 0x31c1b7417995b2) (w 0x3e407d87e282fb 0x6b6282836c8327 0x41c02581670819 0xe240a4404b81f6)) (q (w 0x6c62be825882cf 0x120dfccbf0009 0x64430f406580ca 0x7ae07c878e83cb) (w 0x18b442980dd16a9 0x6ee0dd800481bb 0x1b120facbc3079d 0x7cc25d420d8f6e))) (q (q (w 0x5e2eb80168427 0x11a121c34106c9 0xfc4339855f0322 0x1c3434380050e0a) (w 0xafc15d82c10692 0x2419f834b068a 0xafc15d85430d2a 0x13ac00240478012)) (q (w 0x8c43cb89248493 0x1c1420681910ce6 0xaec160811d000a 0x174c33b82bf057a) (w 0x1aec38685870692 0xcfc34a834b008e 0x1a6a08ec009068a 0x1aec1a4824b8ba6)))) (q (q (q (w 0xd1419f86950696 0x11e08e80470012 0x1c9208ec3bb0cf5 0x1ac1204253870a) (w 0x84e5f382128483 0x104212ac4f51039 0x65c17942598a76 0x9b627a86c084d7)) (q (w 0x5c2137c9510291 0x166c5514171817e 0x9c6138800484ef 0x16b45b742bd8b2e) (w 0x2d425583770c6e 0x1ae44c08bb9000a 0xc4425680870d1e 0x1a2c3548c8106e2))) (q (q (w 0xb240a483c716d2 0x2d62748004810f 0x12111c2230009 0x138c002417782ee) (w 0xb462768004859f 0x1216dc4df0009 0x89c00242e189ca 0x87e10f8004844f)) (q (w 0x1210ec21d0009 0x1dc00241b5836a 0x1ee03d800480ef 0x12038c0710009) (w 0x5ec002406980d2 0x6660cc800482f7 0x1203ac0750009 0x1a0400241b38366))))) (q (q (q (q (w 0x6e60dc800485c7 0x672002c1b70009 0x6840c3419d8342 0x6160d08184830f) (w 0x8aa0dbc1a10451 0x68413942298342 0x11e02387e28343 0x131426481f10309)) (q (w 0x8ae138859483e3 0x23fc5f142738b0e 0x1caa177c4ab14a6 0x834179c271016a) (w 0x19ca106c3490fc6 0x7c41438309845a 0xb0415d80470ad2 0x832160c20d0fc6))) (q (q (w 0x165c2ec86c5028a 0x11c3f183490582 0xc3e1468c9c861b 0xc3438486a502b6) (w 0x1b144bb8677086a 0xd2416085970bb2 0xafc02385ab0576 0x1f8c004834b067e)) (q (w 0x161c24387768583 0xd141a583490572 0x17a2186c7e30012 0xb4135865b02da) (w 0x1a941e38c3b05de 0x166c0558539061a 0x139c33a86490562 0x136c33984ab008e)))) (q (q (q (w 0x150c33b83490582 0x64400482bf0576 0xc22016c7e3041a 0xa1c1a482c109b6) (w 0x1f8c106802d008e 0x11e2ec88d2805b 0x5b603f822714a1 0x1fc120824305cd)) (q (w 0xad2106c19301f2 0x120c0334227886a 0x44005802c80cf 0x14c40f1400b802a) (w 0x27402280988023 0x11603b8108802b 0x164c2c781d504e1 0x251c45b855483c7))) (q (q (w 0x90e16782728483 0x1a603a80690059 0x6ba03ac179070d 0x5e64388b231586) (w 0x15ba0d7c2e50a89 0x8bc2cb426b81ae 0x8be2b482b301b6 0x174c158c0b50579)) (q (w 0xafe0a886d08577 0xb060968551098d 0xb9e06b817b04bd 0x1d9c178846705d5) (w 0x1652177c587166e 0x15fc0f8430985a2 0x8f40a8825a83e3 0xafa186c89b0be6)))))) (q (q (q (q (q (w 0x19464842bf859e 0x6ea18ac1050212 0x5220cfc12d033e 0xe5c44340918122) (w 0x6cc0b4802c8637 0x16420d9c06500e2 0x644040431d816a 0xb740f883f0864f)) (q (w 0x5dc09641f189c2 0x1260cc804903ae 0x5de22b84470015 0x14fc33681b70ab9) (w 0x6de01a81848333 0xca639688b10059 0x1572024c0490371 0x2a0dcc3b50a42))) (q (q (w 0x8d650a82350c12 0x194196c0710059 0xcf618c87f0865f 0xcea19fc6511015) (w 0xf8401e41a5834a 0x124196812c807b 0x34c36e8295043e 0x54444d816905b6)) (q (w 0xbfe17f84d08093 0xb407d80650211 0x20c0458518865b 0x1462045c0150136) (w 0x22e04583b7075e 0x3c4337850d0b6d 0x24024409b8cb6 0x1ec44d837c8093)))) (q (q (q (w 0xadc29882fe8683 0x16cc28686db0ac6 0x10d437380f10b6e 0xed400540f190a6) (w 0x151c1038a78856f 0xa6c09242ff8a92 0x16c421e8254824b 0x2c409b42558b66)) (q (w 0x52e118814a8537 0x1012140c2811541 0x1b2c06d85bb0096 0xd2663d86e2868f) (w 0x7060e0826d0b3d 0x2b61e980db0159 0xa14411839d0e69 0x1ec16c426d850e))) (q (q (w 0x13dc2e542d98492 0x12cc1f6434b89f6 0x83c2a3890504a2 0x17ec36682ad042a) (w 0x1bfc37b86fb1812 0x9461cd84730a6a 0x30240c5853718ad 0x10a41288ad7034a)) (q (w 0xd2a128c48f0866 0x1bfa156c319118e 0x94453b827d15da 0xf2128c48f0462) (w 0x17e405f863d1302 0xab41fc807d04a2 0x8aa01ec9a50b56 0x51c3a7822b85a2))))) (q (q (q (q (w 0xf601e8cc10b0e 0x3304128c0b517ad 0x15f42e2403d807a 0xe7401e89b2855b) (w 0x1094122403d848a 0x10d44d94319884e 0xf44ce83198632 0xd2e06e86f6807b)) (q (w 0x5ae0b5861d1291 0x2022150c2a10309 0x2524414434d884a 0x109c1ce834c86b3) (w 0xc6618c82451366 0x173c4fb821118c5 0x192c37f848f14ee 0x6444a388510c82))) (q (q (w 0xd3603e84330852 0xc621afc3270e79 0x131201ec03d069a 0x27542bc87d5036e) (w 0x6de2e984db0a36 0xc6621280430ff9 0x10941a6c3271009 0x10945f387fc86c3)) (q (w 0x109c18c836104e2 0x176411a4319807a 0x176420b817e846b 0xeb42ec84a7056e) (w 0xd8621287fd056f 0x20121b2c2870315 0x11f41b08425013e 0xc6601e84270632)))) (q (q (q (w 0x9440db894d1031 0x242e98269038a 0x108c391800a836f 0x6de2e981b7075a) (w 0x14e428805302f1 0x2b3a134c327103d 0x1c54002821d0446 0x1b1c5f18bb302c6)) (q (w 0x20402981890d4e 0x7ac19781530a0a 0x12ac168852f0fda 0x90c13888190b2a) (w 0x206c3e8881f04d2 0xf418c81b70b0e 0x29aa1b0c009084e 0x10541ae81590542))) (q (q (w 0x2c0f182470a46 0x161c2538701023a 0x2f9c13885d50846 0xf421381b706c2) (w 0x70412a411d8632 0x211413b859b08fe 0x214c32586ff0296 0x214432087970c5a)) (q (w 0x64412089470c72 0x52e3e882870eaa 0xc520acc0b504e5 0x7a431c826301ce) (w 0x20641188159103e 0xa1c0a582710486 0x47423e843d085a 0xada0a5c319007a))))))) (q (q (q (q (q (q (w 0x8c408d41b7884e 0x78e10c85008237 0x1bc4468894d0381 0x30440e8847f0422) (w 0x20bc3ae811b1792 0x10b42cd828703c6 0x109c15b807d087a 0x7060c882408237)) (q (w 0x47423e811b0631 0xb208dc14b007a 0x1ec50d8317184a 0x3ec068802c823b) (w 0x7ac19781090216 0x46e08d8271023a 0x75c29f82210371 0xaac36a81990b52))) (q (q (w 0x2c28e83b5002e 0x2421185d5075a 0x9c2f287a4802f 0x17543808423167e) (w 0x5e00b834d0297 0x2c42f2816b1051 0x237424184810586 0x2440280a5167e)) (q (w 0x5c37082b7064e 0xcbc59240179392 0x201446e80c90cba 0xcb20b5c27105e6) (w 0xf4c46e8b5b0192 0x27c0b540c984e2 0x5c1388be708fa 0x4d440c40179392)))) (q (q (q (w 0x1a345eb87ed09b6 0x4d623e80bd04d2 0x4c56381a5055d 0x193433186b50dee) (w 0x1fb4164852f120a 0x206440f82d10956 0x9c412182510b2a 0x1104142847d026a)) (q (w 0x1cd405e842f087e 0x2f603e85871036 0x256c1af4135836e 0x1acc39b4135826a) (w 0x11f437084410e7a 0xbcc138824317ce 0x46c00b80bd026a 0x25ba00bc03d084e))) (q (q (w 0x19a05ec49f0782 0x175c1a184a1076a 0x23c0e281368237 0xee400a809901fe) (w 0xa6c1b2408f8106 0xffa04cc207044a 0x20c04c8015011e 0xed40c9896f107a)) (q (w 0x119c2418067048e 0x1d7c05e811b0ebe 0x109c01e8821011f 0x2c41f54099802e) (w 0x91c0c984670316 0x86401e882100ce 0x2f600b80991072 0x7240e782290029))))) (q (q (q (q (w 0x4ec0538b6117be 0x109c05e827b0272 0x20c2408ccb0132 0x5c01e882100ce) (w 0xfb42558a3a802b 0x1c17f83c90b42 0x14c3e786f70d8e 0x1fdc2978b23063e)) (q (w 0xa0c1188b6504fa 0x81c0da804d0316 0x27404b81ff0162 0x5403b81090206) (w 0x176c2d5839d100e 0x20cc0e98ccb0106 0x120c23381210fc2 0x26441c834f0902))) (q (q (w 0x109c03382470326 0x25bc00b803d1042 0x20e2003c0170ebe 0x5c04c8015864e) (w 0x4bc0368a00812f 0xfac026852f00a6 0x20e40c9802d0812 0x8342568172809b)) (q (w 0x24e431281630c26 0x18e410a862d07ca 0xa644358ae703ee 0xef40b280e704f6) (w 0x434026801901a2 0xedc2d389030232 0x20cc41b81df1996 0xe7424f838f1072)))) (q (q (q (w 0x6600484a10bb6 0x1c04c875f12de 0xf44108097084e 0x1e00b8aff002e) (w 0xdfa00bc52f0245 0x64a01ec4810906 0x22745aa404d80e2 0x117c226800a80db)) (q (w 0x26600481d6812f 0xd12053c009052d 0x2430540bd8012 0x4360048ace81ff) (w 0x130208cc0090db9 0x2405241238012 0x4be0048220814b 0x22aa09ac0090949))) (q (q (w 0x166c03640098012 0x36606c815c80db 0x3a607780e90bd1 0x88c10e85050219) (w 0x1264041809d05fe 0x1dc00c81d300ce 0x1b1c22d8bb30e3a 0x14bc04f8053107a)) (q (w 0x1fdc41c8aff1986 0x20f4143806c8033 0x2f7c5d28a110236 0x2bfc00381030162) (w 0x3be22d811a80db 0x1dc0b6819300d9 0x1b657f81430e3a 0x6666180190ebe)))))) (q (q (q (q (q (w 0x2d4c3784077802a 0x20f4086c28714b2 0x1c00c807701de 0x1c7200ccaff1986) (w 0x239c0da81430116 0x2f7c004872f147a 0x1ec039815f018a 0x330c00c875f023a)) (q (w 0x20dc4b7400995fe 0x240c9824700ce 0x1d7c19285db08b6 0x1b457f8cc30032) (w 0x54004ccc30ebe 0x64c0d08a1a802b 0x540478a11081e 0x2bfc66180190012))) (q (q (w 0x5622a84248013 0x18640b088530135 0x25640d582fb05ea 0x199200cc219050e) (w 0xbbc17880e70826 0x14bc1e98587080e 0xf4228800a80db 0x344390403d8906)) (q (w 0x53408581090e9a 0xcbc1388073828e 0x207a03bc00903d6 0x1b6121881900da) (w 0x15941b982f500b9 0x65c2848963053a 0x5c40a986610cfa 0x12ac11880530102)))) (q (q (q (w 0x206403687fd0592 0x1c03b881b103e 0x14e004824300fa 0x9e42c281230215) (w 0x161c2c980c9092e 0x1b60f5832f04e2 0x2114020813d0005 0x21c4118886b0a4e)) (q (w 0x1b9432085fb11fa 0xa1c25585b30de2 0x27c40288290b36 0x123423e824307f2) (w 0x1b42c382711612 0xe004800700a6 0x1fe458480730fd9 0xcbc13885870402))) (q (q (w 0x1fd412187ef03d6 0xe00480070006 0x52a020c1410179 0xc9c001405388a6) (w 0x1cf4334871a80db 0x20143ae895b0286 0x17a029c5d500a6 0xc0038053021a)) (q (w 0xe03683530012 0xd4a029c5870455 0x434193883b037a 0x1c004800300a6) (w 0xc193805280db 0xe7439e40738012 0x4340a688051076 0x201203bc053129a))))) (q (q (q (q (w 0x1dc40f8027129a 0xc02980731052 0xe03680070012 0x9e03a85631261) (w 0x102c206846705e2 0x2672036c1910462 0x8c4b84073828a 0x18b435485f50d72)) (q (w 0x136c1c386390c7a 0x56203ac15917ae 0x1b2039c07500e6 0x190c40c80d90b16) (w 0x9b41c386390c5a 0x1b62c383d3046a 0x2064310845b056d 0x1aa42fa86b90046))) (q (q (w 0xe1c31c863d0c5a 0x8e5eb84db0462 0x1d666786d902ed 0x1b4011810d08f9) (w 0x24001815900e6 0x11ec02e4003800e 0x992003c59b05fa 0x24ea004c2310322)) (q (w 0x15342a583b10a62 0x17626782908047 0xe6c24983b30d3d 0xbdc0c8802680db) (w 0xe5404d40278462 0x1b9c47b86a10dde 0x1722039c43502ce 0x39440a4077925a)))) (q (q (q (w 0x1ac1bd40818006 0x7fc1c5899e80d7 0x23e38b865a8117 0x133a04dc2f703c9) (w 0xa2409483e31022 0x1a5a05ec2f7078e 0x31642788fd125e 0x3260018245067d)) (q (w 0x15c42ba8a9707a1 0xb4415e40d18b1e 0x3c16782bc81df 0x1abc36341098baa) (w 0x107c2df8505116a 0xe3c3b984670016 0x114c25384a10e02 0x52408484f10baa))) (q (q (w 0xc4246808108fa 0x288c064809f0006 0x175407741098bfa 0x1384054411b8102) (w 0x2a62ea845301a2 0x123423e83270235 0x34608480810192 0x406880a91009)) (q (w 0x1234001847d0062 0x27c06480810212 0x22ec10940a98bfa 0x2041af848d08fa) (w 0x1cf404f80a90192 0x15fc15140a98152 0x32616e833507e2 0x9c406a832f0215))))))))) (q (q (q (q (q (q (q (q (w 0x20405484f901a3 0x426001833f133a 0x2208dcb7503e1 0xc9c084400985ee) (w 0x17bc1bc83488213 0x1ef402c85330186 0x3d404d80ed1142 0xbdc03e82190322)) (q (w 0x2609080090736 0xc01881491365 0xc40a481090ffa 0xdc1ac40c38006) (w 0x258443087f50d4e 0xb0c0688a3f08de 0x118406a84f907ee 0x30c40f883b100a))) (q (q (w 0x20401881490152 0x3541ec40c38006 0x3c3f4410980be 0x175415e80ef059e) (w 0x4244028327023b 0xc40a480c300be 0x30e05480810006 0xcc458f83070e3d)) (q (w 0xb7406680690192 0x220419e406985a2 0x232400840c998aa 0xa0446840118dbe) (w 0x190442981e10606 0x195416b866b0cc6 0xbdc23684691832 0x31437540cd8462)))) (q (q (q (w 0x33428682b50dca 0x53c247839b00fa 0xc4237833e818b 0xbe401040cd8006) (w 0x17ec4278939049a 0x86118866b0cc2 0x1b421380f701a1 0x2a404089a3050e)) (q (w 0xc19f80c30062 0x1a144b840d1819a 0x33414385ab00d2 0x2a4001833f01a2) (w 0x188a034c0c30102 0x8c32b86c701fa 0x8e17b839b05ae 0x269403481c10185))) (q (q (w 0x3ba034c003067e 0x9c409a40cd8bbe 0x1a4054808101a3 0x131c227818481ef) (w 0x37c2f287010b1a 0x11541f9857f06ea 0x42619380f681bf 0x20a204fc09f0185)) (q (w 0x4d428a80df05aa 0x1fd407b80d5039a 0x1a422a80c30b56 0x42440980810152) (w 0x21b43ae40d58006 0x46c41484cd0c72 0x204c06a828701a2 0xc03484550212))))) (q (q (q (q (w 0x1a606180a90102 0x8c438b84911409 0x18ac0fc40d1878e 0x188c0e1816301fa) (w 0x83c10a8657025a 0x15401182d7040e 0x1b40d183230872 0xb3c13880c50042)) (q (w 0xbdc03e82870ffe 0x158c00d40218736 0x89c2d982810a1e 0x1a2c34788530d72) (w 0xe6c14882c5050e 0x10d41e3869f08d2 0xb2c0688c188037 0x10d4148869f058a))) (q (q (w 0xe6c0648021078e 0x48404089a300fa 0xcfc06180690152 0x98a010c0030062) (w 0x1914118871702de 0x10ac16682c70cde 0xbdc1cd8011129e 0x30c06484ab0a0e)) (q (w 0xcfc03e80211346 0x2a2008c0030062 0xc406180c90012 0xfc00c40098006) (w 0x2dc234805d0076 0x12e434f884116d2 0x241e384350036 0xc018807d0736)))) (q (q (q (w 0x18e2004c0c30192 0x74413086bd01e2 0x1db414382310322 0x10d425c80bf016e) (w 0x4400489a28033 0x26ca004c003067e 0xcfc0ab801180d2 0x2c7a00dc0c30006)) (q (w 0xb0c138807b1656 0x8c4127816100e6 0xf1c06182870006 0x6c058808105a2) (w 0xc19f80310022 0x51c3ac800900fa 0x4400c8003067e 0xc0048311067e))) (q (q (w 0x242004c3530186 0x1d72008c82f0fba 0x1ec08580b11386 0x4613880110fea) (w 0x1f743fa80eb0eb9 0x25fc2934019905e 0x20da00dc2310322 0x109c4988a4b08ce)) (q (w 0x8c408681911792 0x443ee859b0032 0x204c0348805050e 0x204061809f0006) (w 0x37431c40098012 0x660018baa8023 0x1fb2010c0390059 0x8e01b84db0616)))))) (q (q (q (q (q (w 0x1fbc40c85d90cfd 0xbf403b40238046 0x24e201cc47b0a72 0xee118824d0dd2) (w 0x316407680f50c56 0x11bc0a682870bda 0x2201fc0030062 0x145a02ac0810562)) (q (w 0xc402a85d3007e 0x258404080090006 0xd2a01fc0030062 0x15642282870b36) (w 0x145c04082bb0011 0x15202ec0030062 0x2d413885950aea 0x6402e80810012))) (q (q (w 0x1544da85ec80ab 0x1cda02ac0030062 0x9ec51585c308c2 0x1664316814d0076) (w 0xc0449880ed0c72 0x8c448f85ed04c2 0x1540c880030062 0x7ec00480810ba6)) (q (w 0xc428b80550032 0x6602a81450006 0x1c4429683bf0aad 0x1a0c0a785cf110a) (w 0x202432085990dfe 0x5141308931178a 0xc4004854108de 0x2040c882310006)))) (q (q (q (w 0x15400c89a70fd2 0x242a08081007e 0xcfc17980088033 0x11f201dc0810006) (w 0xcfc04080090c0e 0x44c013403f8006 0x64414382311232 0x17640018031004f)) (q (w 0xfc040800900ab 0xc00c833f0076 0x1a6179833e80bb 0x166c13085750021) (w 0x8c404080090046 0x8b401d8191050e 0x6401d803f050e 0x154179401180ba))) (q (q (w 0x24c2011c0090102 0x4342cd84270946 0x1fa41dd803b8462 0x10c0c8847d0046) (w 0xcfc2ec801105e6 0xc00480810032 0xc04280308023 0xc03480198022)) (q (w 0x522011c0090102 0x2404085d9004e 0x4400c833f0046 0x56a00cc0030062) (w 0x13640ad4023829a 0x4400180310292 0x9e00180310ca2 0x2dc05f843d0861))))) (q (q (q (q (w 0x8c400d810d049e 0x9c004808105e6 0x5242cd83c70072 0x1fc400180310022) (w 0x64401d40198032 0x440a480190776 0xbcc2ec80030062 0xe0048081004e)) (q (w 0x263f581490fd1 0x4638d81430eb9 0x10200cc0610059 0x54444d830d060a) (w 0x6bc1e9803701b6 0xc125401b8006 0x15a42c38346804f 0x333201dc0030d36))) (q (q (w 0xec34e8821073a 0x2e3a01fc2330006 0xafa020c003053e 0x169466640438006) (w 0x156001889b02a2 0x154410845309fd 0x54444d870b0086 0x8ba02ac00301b6)) (q (w 0x39402ec0030ba6 0x2243fa4061806e 0x184034c46f12c2 0x1860188055006e) (w 0xf143af80f309a9 0xcfc1b48a5d0fee 0xdc06d805500c2 0x8cc01f80030062)))) (q (q (q (w 0x16042c1825c807f 0x15600180e1053e 0x10623088670081 0x18600182e3037d) (w 0x102036c12f0ab5 0x25b2020c00301c2 0x5a4005802d0836 0x6c36581af060a)) (q (w 0xc0a880db1136 0x6e0188003015a 0x53c08080630e39 0x226c237871901ce) (w 0x36c44d81690006 0x6c0018151007e 0x14027810680c7 0xb940f3802d00ca))) (q (q (w 0x5a42a1823b054e 0x97c385825b026a 0xfc2d580db1136 0x18c19f800302a2) (w 0x1c72002c01b07f2 0x40c057814f00d6 0x2e5c2bb825d0262 0xf4c36580db012e)) (q (w 0x94c308401b8006 0x6c1d284c30aae 0x14b40a6873f012e 0x166c0c9819102ea) (w 0x1514365803701b6 0xc01f83d3035e 0x6c0ed88388037 0x1448b803f0b36))))))) (q (q (q (q (q (q (w 0xfc2d5848d0bba 0x20841748afe800b 0x39400280310006 0x6e42880b8800b) (w 0x13e00185df0565 0x18e00184db0e11 0x161c01f85ab009d 0xb2027c00500c6)) (q (w 0x5fc01e827903d6 0xc406c8037009e 0x10c002403d800a 0x15a458087188087) (w 0x12bc001846f01c2 0xcfc2ec822e809f 0xf400183f9009e 0x1401b803f0086))) (q (q (w 0xfc01b804e80e7 0x4d41044037800a 0xdc19f81db0ad2 0x10c01e83f9000a) (w 0xc039803f0b36 0xde17b8362800b 0x1640d480250641 0x226a01ec6610c2e)) (q (w 0x1c40cf403f8006 0xc11c4043805a 0x1ce00289b280b3 0x14bc0ed8191003d) (w 0xc4a03bc839003f 0x2c406b80c70042 0x3b426740218006 0xa44236846900ae)))) (q (q (q (w 0xf1c34f809b006e 0x15e1cd8149086a 0x1c24040c1490061 0xc5e286f2810b) (w 0xc00284e1010a 0x201448d8154810b 0xc0428233000a 0x8cc01389a4810b)) (q (w 0x330404281490062 0x54403d82c0810b 0x22f408a40918006 0x6440a7814d14ea) (w 0x270437f86410122 0x76458e80310ae6 0x14402891b0de6 0x24600184e10622))) (q (q (w 0x2440ec80230061 0x2160018cc1010a 0x1fa44b080491379 0x136c3848031000a) (w 0xc404280230006 0xc66084db0e12 0x1b4c0164049934a 0x21600180d31656)) (q (w 0x30c2048c1910145 0x1d6402b409b8bbe 0x76401840578e9e 0x26a04fc0030292) (w 0x27c2d580030ad2 0x1242a08cc1091a 0xbc0fa409b80e6 0xbe001848d048a))))) (q (q (q (q (w 0x6ec0fe81190489 0x5a40218065025a 0x33042b48151059e 0x15c018409f8006) (w 0x330404f8219005e 0x1cc04d81470092 0x1448d82a48093 0x20143fe88070006)) (q (w 0x95a02bc049000a 0xc12d40738006 0x27e001825e8137 0x31a051c00301c1) (w 0xc07140a98006 0x2be001823c815b 0xa7a05bc0030305 0xc27f40b98006))) (q (q (w 0x30e0018266817f 0x29a062c0030ab1 0xc2f840a78006 0x32600185f2818f) (w 0x1a62068c00301fd 0xc34d40d58006 0x366001842081af 0x1b3a06ec0030d95)) (q (w 0xc36840df8006 0x38e00181ca81c3 0xca075c0030dad 0xc27e40338006) (w 0x3de00186f281e3 0x1c22060c0030181 0xc01440fd8006 0x76001801c8053)))) (q (q (q (w 0xaca07fc0030a49 0xc2b441018006 0x34e00180d2820f 0x32a06dc00301b5) (w 0xc36940cb8006 0x43600183ee8213 0x8fa089c0030529 0xc0ec41198006)) (q (w 0x48600182b88237 0x542091c0030609 0xc0be41298006 0x4c600181b0825b) (w 0x5ea025c0030095 0xc11741378006 0x4f600181688273 0xb9a0a0c0030365))) (q (q (w 0xc1a041458006 0x52e001837c828f 0x4920a8c00304d5 0x22c402140038006) (w 0x4a401f813d05c2 0x12540138820824b 0x8cc024800501be 0x1d62eb807481bf)) (q (w 0xc401380df15fd 0x37e11980570292 0x20e40aac10717cd 0x12406f881f1026) (w 0x37e02b81490466 0x10c0328a030375 0xb6c094803f027a 0x19608d88208087)))))) (q (q (q (q (q (w 0x12419f80631041 0x2a448a83dc80c7 0x2a6090832901f2 0x34c08183bd0031) (w 0x44c097809c8033 0x640c980b700fe 0x95200cc0d300d6 0x8dc32988530516)) (q (w 0x24c413d86ff0dee 0x2894233813b108a 0xf0c049808d0812 0x40c04c812f040a) (w 0x3e40ce8003022e 0x6400680af01aa 0xaa40a1871d0782 0x34c090859b095a))) (q (q (w 0x14ec57f81210ebe 0x6442cd80ab0a5a 0xa92001c1210152 0x64419c875f020e) (w 0x64400d400d8062 0x18c001800c8033 0xe02b80df0086 0x6405e803d011d)) (q (w 0xf1c0c8859b0072 0xdc07680f505ee 0x38c3388c06801b 0x30c2b980330033) (w 0xfc0948005059e 0xc06f85ab1072 0x82404280108037 0x46083811b03d6)))) (q (q (q (w 0x4440983390eb9 0xc00d81911072 0x3a40c6400381be 0x12412188208023) (w 0x12403287ec8037 0x69c623831a806f 0x1b1c14985490b42 0x14bc04481db0c96)) (q (w 0xdc01cc2190122 0xc03e84ad0036 0x177c06b88208037 0xc2a0801b0b56) (w 0x12419f401b8092 0x544016401b8036 0xbc4204877501f6 0x172c233856309a2))) (q (q (w 0x23f4438852f1646 0x4240c98044806f 0xdc3638bb30e3a 0xfc121813d0fee) (w 0x494001852f0252 0x21438e40378036 0x18340508262807b 0xcec11b827f07ca)) (q (w 0x6f403b404391a2 0xa601487f6808b 0x1f42568039008a 0xdc00d80030a82) (w 0x43c1f240458466 0xf2408884188093 0x15e2d08479085e 0x1142cd81db006d))))) (q (q (q (q (w 0x175433840378006 0x165c2b98c0701c6 0x201c170827100c2 0x11609480050fd2) (w 0x9c403085730031 0x80a00cc2e10252 0x400c875f028e 0x11401b80310052)) (q (w 0x7c00185410036 0x71c02140018006 0x6543208ad11482 0x192c372867d0dee) (w 0x11dc6158175066e 0x9bc29782f71006 0x8cc43e859b0256 0xc424588071066))) (q (q (w 0xdc001807d000a 0xcc06140198002 0x4a400c82cf04e2 0x160008311000a) (w 0x1403e84ad0071 0x12000c0030002 0x600080030416 0x34c0a5804d0209)) (q (w 0x26a001caff007e 0x27a002c0ad026e 0x66065802d026e 0x330a00dc035030d) (w 0xc2019c03102b2 0x330c01985df01ae 0x161c069804a8067 0x58c08f86f6806b)))) (q (q (q (w 0x4c403988590162 0xde2e282ad0b32 0x161c18e80350031 0x6613880b901e2) (w 0xd666180330062 0x161c18e802f11e5 0x330c019803104e2 0x124468402f806a)) (q (w 0x2c8c17586f705ea 0x12437b8ac6806b 0x14bc01a81810c52 0x9ec05381f7006b) (w 0x1414213842f006e 0xde0a9850b0a12 0x5e4009867d0041 0x162c33186b50096))) (q (q (w 0x206c0a280c7005a 0x440c82c90956 0x168402b81dc8027 0x9ec05381f7006a) (w 0x142c3aa80370026 0x1f4440c81530a12 0x6439a80011036 0x1fb401d81eb0ffa)) (q (w 0x161c18e881f00a6 0xcc018802f04e2 0x33c2c240139986 0x33c5f24019814a) (w 0x41c661402181ba 0xbc57b8594805f 0x162019ccc30b0e 0x330c019868d020e)))))))) (q (q (q (q (q (q (w 0x2a24042836a8067 0x330c019810703d6 0x7ac0428bc28067 0xcc0178cc30622) (w 0x21431f402f848a 0x41c273875503d6 0x330c017881f01fa 0x24642b6870e8067)) (q (w 0x8400c40358b36 0x11040c880348033 0xa343f680190ffa 0x3f4013823309ce) (w 0x4c6618819103e 0x401780330e6a 0x41c02c81d48033 0x330c009802181fa))) (q (q (w 0x4e00080190a82 0xc200cc1910055 0x3fc66640138026 0x8cc0a48807007e) (w 0xd5c00540278026 0x1ec16c8ad30666 0xf2005c0010492 0xdd400580c9029e)) (q (w 0xc3a005c00101b6 0xfc005873f0876 0x8c40385ab0026 0x4c01385ab0bba) (w 0x16ec05f400b9072 0xb4407b857501d6 0xaec47940278612 0x2c138823301fe)))) (q (q (q (w 0x15dc08c85a28057 0xac1198805063a 0xfe4005808104e2 0xea4028402b8026) (w 0x2b5410f809706ce 0x28c068801d018a 0x15dc1228001000a 0x9c42ca85750b56)) (q (w 0x177c09c4005816a 0x16ac0058005019a 0x2f7457440058056 0x48c06c813701ce) (w 0x42bb807b01a6 0xbe0118730803b 0x76138801d0b29 0xf94079860d0141))) (q (q (w 0x27dc201833b04fe 0xbdc40885130a72 0x1fa43ff88010e76 0xd54017801d0046) (w 0x1bf442989290d46 0x21140a686f70df2 0x403e859b08de 0x201200ec0b50026)) (q (w 0x4c002801d0046 0x6a002c02b0016 0x10402a83f70a3e 0x304051800108c2) (w 0x41c45c400b8002 0x2c0a6873d0ba6 0x2c02e80688017 0x330c00280130466))))) (q (q (q (q (w 0x41c07585948017 0x7b416f81868037 0x38400d801d8aea 0x406d81070b2a) (w 0x36c08a401b89ce 0xc440a782d3020e 0x4a015ccc30026 0x330c002802b009e)) (q (w 0x34c08a400b8016 0x53c017810705a6 0x330c005814d0622 0x25843f4402b8026) (w 0x14009802b0046 0x22401340058016 0x43f7810701b6 0x36c13880268017))) (q (q (w 0x11bc147800a804f 0x3040138a888017 0x4c14780010a82 0x9e6618233000a) (w 0x4c11980b30015 0x2e0138cc3000a 0x9c42cb82d10271 0x43400e80ea804f)) (q (w 0x41c06d81390202 0x177c6618001004e 0x142a0800b0b56 0x4dc09386648017) (w 0x62437c81bb0d6e 0x11bc6018b2300f6 0x2416882710ffe 0x146618081051e)))) (q (q (q (w 0x4005801307f2 0x14009846f0112 0xa3c01187e88013 0x2c661801301de) (w 0x150400485ab0bbe 0x76c002400b800a 0x1600580090b36 0x1600286510025)) (q (w 0x203441481211055 0x3212004c001000a 0x4002803f026a 0x2416987568017) (w 0x1d44b740098002 0x20e43af80050242 0x4e002823302aa 0x1d740a0814b031d))) (q (q (w 0xfc001804701fa 0x54101401d800a 0x19c24f4015800a 0x34c09083c115e6) (w 0x9e1c685ae8047 0x1bc045855316c9 0x245403c819300fe 0x34c090832506b6)) (q (w 0x6b410b402b8782 0x91c04186f705da 0x9ec2338067108a 0xb241e08023093e) (w 0x484403802b0fee 0x42011c001000a 0x1bdc32086a91062 0x189428887410dfe)))))) (q (q (q (q (q (w 0x166c2558259004e 0x141413a806c8023 0x16c01380110a5a 0x8c21385b50f92) (w 0xf0401587f70592 0x166c00481430e3a 0x201c09f873f1066 0x40028121002a)) (q (w 0x1403e81210ebe 0x20e2008c01d0026 0x400e80110042 0x4e06981048023) (w 0x42a008c0110061 0x394008401581b6 0x861698010803b 0x8e00e82f30009))) (q (q (w 0x72013c0870ea1 0x176409c80230036 0x29ca00dc005003a 0xae002801d020e) (w 0x2112007c001001d 0xa2c1308abd198e 0x190435488530df6 0x1af435a86b90ca6)) (q (w 0x12ac327819104b2 0x242cd80111002 0x3427b80188013 0xac01480110012) (w 0x3c02f8023000a 0x1400d802b0052 0x1f400e801107f2 0x24010875c8013)))) (q (q (q (w 0xc006c01f0013 0x150402c40038062 0xc01881070012 0x460008c84801f) (w 0xa34195873902a5 0x2435980090a0e 0x5040a580150022 0x3f4007802903aa)) (q (w 0x15040aa81070466 0xc018807d0012 0x2902001c001000a 0x1cdc3ff8c2b10e6) (w 0x3e000859b0012 0x2a008c27b0129 0x3fc57f400b801a 0x56002803f03e6))) (q (q (w 0x12dc33c80250bcd 0x1aa41d080bb0336 0x1bdc10d83510c82 0x172c61680170dfe) (w 0x141c2cd8005091a 0x25ac255852f000e 0x2409983010fb2 0x2c03e80078006)) (q (w 0x14246801503de 0x474403400b801a 0x14246814903de 0x1ffa00ac00307f2) (w 0x600080030c36 0xb40968011004d 0x2cac014807101ce 0x34c0a3814b0026))))) (q (w 0xfc0018009000a 0x60058001002a 0x400780070029 0x34005807d002a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h27 h28 h32 h44 h51 h52 h58 h59 h63 h64 h76 h79 h108 h122 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692188 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4118,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1159 85),(R (R Z2194 u44 44) u59 59),Z3352⟩,⟨Z287,Z1507,Z2409,Z3710⟩,⟨(R (R u76 Z612 76) u80 80),(R u51 Z1785 51),(R u101 (R u85 Z2745 85) 101),Z3896⟩,⟨Z928,Z1983,(R u121 Z2943 121),Z4002⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4138 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1218,(R u101 Z2317 101),Z3515⟩,⟨(R u1 Z417 1),Z1546,(R (R Z2484 u80 80) u108 108),Z3759⟩,⟨Z671,(R (R Z1842 u44 44) u52 52),Z2795,(R Z3940 u79 79)⟩,⟨Z989,Z2033,(R u63 (R u57 Z3117 57) 63),Z4026⟩⟩,⟨⟨(R u1 Z103 1),Z1288,Z2348,Z3579⟩,⟨(R Z480 u12 12),(R u101 (R u65 Z1704 65) 101),Z2583,Z3816⟩,⟨(R u16 Z781 16),(R u101 Z1891 101),Z2859,Z3959⟩,⟨(R u21 Z1046 21),Z2057,(R Z3206 u122 122),(R Z4047 u60 60)⟩⟩,⟨⟨(R u76 Z172 76),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2374,Z3652⟩,⟨Z504,Z1754,Z2687,Z3866⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1934 101),Z2911,(R Z3979 u79 79)⟩,⟨(R u21 Z1083 21),Z2135,(R Z3316 u96 96),(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4122,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1187 32),(R Z2218 u108 108),Z3427⟩,⟨(R Z298 u69 69),(R u32 Z1514 32),(R (R Z2433 u79 79) u127 127),Z3716⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z1800,Z2765,Z3901⟩,⟨Z936,(R u101 Z1996 101),Z3083,Z4010⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4144,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1229 u96 96),Z2330,Z3525⟩,⟨(R u65 Z443 65),(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),Z2488,Z3776⟩,⟨(R u16 Z683 16),Z1854,Z2803,Z3944⟩,⟨(R (R Z1013 u28 28) u52 52),Z2043,(R u121 Z3138 121),(R Z4031 u60 60)⟩⟩,⟨⟨(R u65 Z117 65),Z1305,Z2359,Z3613⟩,⟨(R u76 Z489 76),Z1726,(R Z2591 u122 122),Z3827⟩,⟨(R u32 (R u16 Z791 16) 32),(R u101 Z1896 101),(R (R Z2881 u52 52) u64 64),(R Z3964 u79 79)⟩,⟨(R u85 Z1062 85),(R u57 Z2070 57),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4081⟩⟩,⟨⟨Z177,(R (R (R u27 Z1367 27) u31 31) u59 59),Z2383,Z3658⟩,⟨(R u27 Z524 27),Z1760,Z2691,Z3875⟩,⟨Z897,(R u101 Z1940 101),(R u57 Z2926 57),Z3984⟩,⟨(R u85 Z1105 85),(R Z2142 u58 58),Z3321,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4128,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1193 32),(R u37 Z2278 37),Z3488⟩,⟨(R u16 Z370 16),Z1518,(R u16 Z2450 16),Z3722⟩,⟨Z622,Z1818,Z2770,Z3907⟩,⟨(R u51 (R u27 Z945 27) 51),Z2016,(R Z3100 u122 122),Z4014⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4155,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2339,Z3568⟩,⟨Z459,Z1659,Z2551,Z3783⟩,⟨Z707,(R Z1868 u108 108),(R u51 Z2812 51),Z3950⟩,⟨Z1027,Z2048,(R (R Z3180 u58 58) u64 64),Z4038⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1314 u28 28) u58 58),Z2366,Z3617⟩,⟨(R u76 Z496 76),Z1732,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3832⟩,⟨(R u16 (R Z799 u12 12) 16),(R u37 Z1906 37),Z2900,(R Z3970 u79 79)⟩,⟨(R u85 Z1068 85),(R u57 Z2083 57),(R u63 (R (R Z3237 u31 31) u59 59) 63),Z4085⟩⟩,⟨⟨(R u76 Z181 76),(R u76 Z1440 76),Z2389,Z3666⟩,⟨Z530,Z1765,(R Z2697 u115 115),Z3879⟩,⟨Z903,(R u37 Z1959 37),(R u121 Z2935 121),Z3994⟩,⟨(R u85 Z1109 85),(R (R Z2164 u108 108) u122 122),Z3327,Z4108⟩⟩⟩,⟨⟨⟨⟨Z35,Z4133,Z35,Z35⟩,(R u32 Z1200 32),Z2299,Z3509⟩,⟨(R Z403 u80 80),Z1536,Z2469,Z3746⟩,⟨Z651,Z1831,Z2778,Z3913⟩,⟨Z968,Z2024,Z3105,Z4022⟩⟩,⟨⟨⟨Z88,(R Z4162 u60 60),Z88,Z88⟩,(R u57 (R u27 Z1251 27) 57),Z2343,Z3574⟩,⟨Z476,(R u37 (R u1 Z1678 1) 37),(R (R Z2565 u52 52) u58 58),Z3789⟩,⟨(R Z721 u80 80),(R u37 Z1879 37),(R u63 (R u51 Z2823 51) 63),Z3955⟩,⟨Z1037,Z2053,Z3194,Z4042⟩⟩,⟨⟨Z157,(R Z1337 u122 122),Z2370,Z3635⟩,⟨(R u76 Z500 76),Z1749,(R (R u51 Z2620 51) u59 59),Z3839⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1911 37),Z2907,(R Z3975 u79 79)⟩,⟨Z1076,(R u121 Z2102 121),Z3307,Z4092⟩⟩,⟨⟨(R u76 Z185 76),(R u85 Z1481 85),(R u63 Z2398 63),Z3690⟩,⟨(R u76 Z542 76),Z1774,(R u37 (R u21 Z2719 21) 37),Z3883⟩,⟨Z922,(R u37 Z1970 37),(R u121 Z2939 121),Z3998⟩,⟨(R u21 Z1130 21),Z2170,Z3337,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4119,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1168 85),(R (R Z2195 u44 44) u59 59),Z3403⟩,⟨Z288,(R u32 Z1511 32),Z2413,Z3712⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z1787,(R u101 (R u85 Z2746 85) 101),(R Z3897 u79 79)⟩,⟨Z929,(R u101 Z1985 101),(R u121 Z2944 121),Z4007⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4139,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1220,(R u101 Z2320 101),Z3517⟩,⟨Z429,(R Z1547 u96 96),(R Z2485 u80 80),Z3762⟩,⟨(R u16 Z672 16),(R (R Z1843 u44 44) u52 52),Z2796,Z3941⟩,⟨Z990,Z2034,(R u63 (R u57 Z3118 57) 63),Z4028⟩⟩,⟨⟨(R u1 Z104 1),Z1293,Z2353,Z3589⟩,⟨(R Z481 u12 12),Z1712,Z2586,Z3817⟩,⟨(R u32 (R u16 Z785 16) 32),(R u101 Z1892 101),Z2862,(R Z3961 u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2060,(R Z3207 u122 122),Z4048⟩⟩,⟨⟨Z173,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2375,Z3653⟩,⟨Z505,Z1755,Z2688,Z3868⟩,⟨Z883,(R u101 Z1936 101),(R u57 Z2923 57),Z3981⟩,⟨(R u21 Z1085 21),(R (R Z2138 u44 44) u58 58),Z3317,(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4124,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1188,(R Z2219 u108 108),Z3441⟩,⟨Z333,(R u32 Z1515 32),(R (R Z2434 u79 79) u127 127),Z3718⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z1809,Z2766,Z3904⟩,⟨(R u27 Z941 27),(R u101 Z1997 101),Z3085,(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4145 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1230 u96 96),Z2332,Z3563⟩,⟨(R u65 Z446 65),(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R u57 (R u51 Z2490 51) 57),Z3778⟩,⟨(R u16 Z684 16),Z1860,Z2804,Z3947⟩,⟨(R (R Z1014 u28 28) u52 52),Z2044,Z3158,Z4032⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1310 u28 28) u58 58),Z2361,Z3614⟩,⟨Z491,Z1727,(R Z2592 u122 122),Z3828⟩,⟨(R u16 Z792 16),(R u101 Z1898 101),(R (R Z2884 u52 52) u64 64),(R Z3967 u79 79)⟩,⟨(R u85 Z1064 85),(R u57 Z2074 57),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4082⟩⟩,⟨⟨(R u76 Z178 76),(R u76 Z1434 76),(R u63 Z2385 63),Z3660⟩,⟨Z525,Z1761,Z2692,Z3876⟩,⟨Z898,(R u101 Z1941 101),(R u57 Z2927 57),Z3991⟩,⟨(R u85 Z1106 85),(R (R Z2143 u44 44) u58 58),Z3322,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4129,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1194,(R u37 Z2284 37),Z3491⟩,⟨Z380,Z1519,(R (R Z2456 u44 44) u64 64),Z3724⟩,⟨(R Z640 u5 5),Z1819,Z2771,Z3908⟩,⟨(R u51 Z946 51),Z2017,(R (R Z3101 u108 108) u122 122),Z4017⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4156 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1242 57),Z2340,Z3569⟩,⟨Z465,(R u37 (R u1 Z1666 1) 37),Z2560,Z3784⟩,⟨Z715,(R Z1869 u108 108),(R u51 Z2813 51),Z3951⟩,⟨Z1031,Z2049,(R (R Z3181 u58 58) u64 64),Z4039⟩⟩,⟨⟨(R u65 Z130 65),Z1325,Z2367,Z3619⟩,⟨(R u76 Z497 76),Z1734,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3833⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1907 37),Z2903,(R Z3971 u79 79)⟩,⟨(R u85 Z1069 85),(R u121 Z2093 121),Z3301,Z4086⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z1442 u91 91) u96 96),(R u63 Z2390 63),Z3668⟩,⟨(R u27 Z531 27),Z1770,Z2700,Z3880⟩,⟨Z906,(R u37 Z1960 37),(R u121 Z2936 121),Z3995⟩,⟨(R u85 Z1111 85),(R (R Z2166 u108 108) u122 122),Z3328,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4135,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1202 32),(R u101 Z2304 101),Z3510⟩,⟨(R Z404 u80 80),Z1543,Z2475,Z3749⟩,⟨(R (R Z666 u69 69) u79 79),(R (R Z1839 u44 44) u52 52),Z2790,Z3914⟩,⟨(R (R Z984 u91 91) u115 115),Z2028,(R u63 (R u57 Z3106 57) 63),Z4023⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4163,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u121 Z1268 121),Z2345,Z3575⟩,⟨Z477,(R u101 (R u65 Z1692 65) 101),(R (R Z2567 u52 52) u58 58),Z3791⟩,⟨(R Z723 u80 80),(R u37 (R Z1888 u5 5) 37),(R u63 (R u51 Z2824 51) 63),Z3956⟩,⟨Z1039,Z2054,Z3200,Z4044⟩⟩,⟨⟨Z160,(R Z1338 u122 122),Z2371,Z3637⟩,⟨(R u76 Z501 76),Z1750,Z2684,Z3841⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1913 37),Z2908,(R Z3976 u79 79)⟩,⟨(R u21 Z1077 21),(R u121 Z2106 121),(R (R Z3312 u96 96) u127 127),Z4093⟩⟩,⟨⟨(R u76 Z187 76),Z1500,(R u63 Z2399 63),Z3696⟩,⟨(R u76 Z547 76),(R u51 Z1775 51),(R u37 (R u21 Z2720 21) 37),Z3884⟩,⟨Z923,(R u37 Z1971 37),(R u121 Z2940 121),Z3999⟩,⟨(R u21 Z1133 21),Z2188,Z3339,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4120,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1180,(R Z2196 u59 59),Z3408⟩,⟨Z291,(R u32 Z1512 32),(R (R Z2431 u79 79) u127 127),Z3713⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z1796,Z2753,Z3899⟩,⟨Z930,(R u101 Z1986 101),(R (R u121 Z2945 121) u122 122),Z4008⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4142,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1224,Z2325,Z3521⟩,⟨(R u65 Z434 65),(R Z1548 u96 96),(R (R Z2486 u80 80) u108 108),Z3763⟩,⟨(R u16 Z675 16),(R (R Z1844 u44 44) u52 52),Z2797,Z3942⟩,⟨Z992,Z2035,(R u57 Z3124 57),Z4029⟩⟩,⟨⟨(R u65 Z115 65),Z1294,Z2356,Z3591⟩,⟨(R u76 Z486 76),Z1723,(R Z2588 u122 122),Z3823⟩,⟨(R u16 Z786 16),(R u101 Z1894 101),Z2863,(R Z3962 u79 79)⟩,⟨(R u85 Z1060 85),Z2064,(R Z3209 u122 122),Z4079⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2379,Z3654⟩,⟨Z510,Z1758,Z2689,Z3873⟩,⟨Z894,(R u101 Z1937 101),(R u57 Z2924 57),Z3982⟩,⟨(R u85 Z1103 85),(R (R Z2140 u44 44) u58 58),Z3318,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1189,(R Z2220 u108 108),Z3449⟩,⟨Z336,(R u32 Z1516 32),Z2435,Z3719⟩,⟨Z618,(R Z1814 u115 115),Z2767,Z3905⟩,⟨(R u51 Z943 51),(R u101 Z1999 101),Z3096,(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4146,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1232 u96 96),Z2335,Z3564⟩,⟨(R u65 Z450 65),(R u32 (R u16 Z1620 16) 32),Z2541,Z3780⟩,⟨(R u16 Z687 16),(R Z1865 u108 108),Z2806,Z3948⟩,⟨(R (R Z1015 u28 28) u52 52),Z2045,Z3166,Z4036⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1311 u28 28) u58 58),Z2362,Z3615⟩,⟨Z492,Z1728,(R u51 Z2607 51),Z3829⟩,⟨(R u32 (R u16 Z793 16) 32),(R u101 (R Z1904 u69 69) 101),(R (R Z2885 u52 52) u64 64),(R Z3968 u79 79)⟩,⟨(R u85 Z1065 85),(R u57 Z2076 57),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4083⟩⟩,⟨⟨Z179,Z1435,Z2387,Z3661⟩,⟨(R u27 Z528 27),Z1762,Z2693,Z3877⟩,⟨Z899,Z1957,(R u57 Z2928 57),Z3992⟩,⟨(R u85 Z1107 85),Z2152,Z3323,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4130 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1197 32),(R u37 Z2287 37),Z3495⟩,⟨(R Z400 u80 80),Z1532,Z2463,Z3735⟩,⟨(R Z642 u5 5),Z1822,Z2776,Z3909⟩,⟨(R u51 (R u27 Z954 27) 51),Z2019,(R (R Z3102 u108 108) u122 122),Z4020⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4157 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1245 57),Z2341,Z3570⟩,⟨Z466,(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u52 52) u58 58),Z3786⟩,⟨(R Z718 u80 80),(R Z1870 u108 108),(R u63 Z2814 63),Z3952⟩,⟨Z1033,Z2051,(R Z3183 u58 58),Z4040⟩⟩,⟨⟨Z141,Z1331,Z2368,Z3620⟩,⟨(R u76 Z498 76),Z1735,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3835⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1908 37),Z2905,(R Z3972 u79 79)⟩,⟨(R u85 Z1073 85),(R u121 Z2096 121),Z3302,Z4087⟩⟩,⟨⟨Z183,Z1447,(R u63 Z2392 63),Z3670⟩,⟨(R u27 Z532 27),(R u51 Z1771 51),(R u37 (R u21 Z2710 21) 37),Z3881⟩,⟨Z908,(R u37 Z1961 37),(R u121 Z2937 121),Z3996⟩,⟨(R u85 Z1112 85),(R (R Z2167 u108 108) u122 122),Z3331,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4136,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1214,(R u101 Z2311 101),Z3512⟩,⟨(R Z405 u80 80),Z1544,(R Z2482 u108 108),Z3756⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1840 u44 44),Z2793,(R Z3915 u60 60)⟩,⟨(R (R Z986 u91 91) u115 115),Z2029,(R u57 Z3111 57),Z4024⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4165 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1271 121),Z2346,Z3577⟩,⟨Z478,(R u101 (R u65 Z1698 65) 101),Z2579,Z3792⟩,⟨(R u16 Z731 16),(R u101 Z1889 101),Z2842,Z3957⟩,⟨Z1040,Z2055,Z3204,Z4045⟩⟩,⟨⟨(R Z162 u12 12),(R Z1339 u122 122),Z2372,Z3639⟩,⟨Z502,Z1752,Z2685,Z3854⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1932 101),Z2909,(R Z3977 u79 79)⟩,⟨(R u21 Z1080 21),(R u121 Z2109 121),(R (R Z3313 u96 96) u127 127),Z4095⟩⟩,⟨⟨Z190,(R u32 Z1501 32),(R u63 Z2401 63),Z3707⟩,⟨(R (R Z564 u79 79) u91 91),(R u51 Z1782 51),(R u101 (R u85 Z2736 85) 101),Z3885⟩,⟨Z924,(R u37 Z1972 37),(R u121 Z2941 121),Z4000⟩,⟨(R u85 Z1156 85),(R (R Z2191 u44 44) u59 59),Z3341,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4121 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,(R Z2217 u108 108),Z3412⟩,⟨(R Z296 u69 69),(R u32 Z1513 32),(R (R Z2432 u79 79) u127 127),Z3715⟩,⟨(R (R u76 Z615 76) u108 108),Z1798,Z2764,Z3900⟩,⟨Z932,(R u101 Z1995 101),(R u121 Z3028 121),Z4009⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4143,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1227,Z2329,Z3524⟩,⟨(R u65 Z437 65),(R Z1550 u96 96),(R (R Z2487 u80 80) u108 108),Z3775⟩,⟨Z681,Z1850,Z2802,Z3943⟩,⟨(R (R Z1011 u28 28) u52 52),Z2042,(R u121 Z3137 121),Z4030⟩⟩,⟨⟨(R u65 Z116 65),Z1296,Z2358,Z3596⟩,⟨(R u76 Z488 76),Z1724,(R Z2589 u122 122),Z3826⟩,⟨(R u32 (R u16 Z787 16) 32),(R u101 Z1895 101),(R (R Z2880 u52 52) u64 64),(R Z3963 u79 79)⟩,⟨(R u85 Z1061 85),(R u57 Z2067 57),(R Z3210 u122 122),Z4080⟩⟩,⟨⟨(R u76 Z176 76),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2382,Z3656⟩,⟨Z512,Z1759,Z2690,Z3874⟩,⟨Z896,(R u101 Z1939 101),(R u57 Z2925 57),Z3983⟩,⟨(R u85 Z1104 85),(R (R Z2141 u44 44) u58 58),Z3319,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4127,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1191 32),(R Z2221 u108 108),Z3471⟩,⟨(R (R Z352 u69 69) u79 79),Z1517,(R u16 Z2439 16),Z3721⟩,⟨Z621,(R Z1817 u115 115),Z2768,Z3906⟩,⟨(R u27 Z944 27),Z2011,(R (R Z3099 u108 108) u122 122),Z4013⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4154,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1235,Z2336,Z3566⟩,⟨Z455,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2548,Z3782⟩,⟨Z702,(R Z1866 u108 108),(R u63 (R u51 Z2811 51) 63),Z3949⟩,⟨Z1020,Z2046,(R (R Z3179 u58 58) u64 64),Z4037⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1312 u28 28) u58 58),Z2365,Z3616⟩,⟨Z495,Z1729,(R u51 Z2613 51),Z3830⟩,⟨(R u32 (R u16 Z797 16) 32),Z1905,Z2897,(R Z3969 u79 79)⟩,⟨(R u85 Z1066 85),(R u57 Z2080 57),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4084⟩⟩,⟨⟨Z180,(R u76 Z1436 76),(R u63 Z2388 63),Z3665⟩,⟨(R u27 Z529 27),Z1763,(R Z2696 u115 115),Z3878⟩,⟨Z901,Z1958,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3993⟩,⟨(R u85 Z1108 85),Z2161,Z3325,Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4131,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1199 32),(R u37 Z2290 37),Z3508⟩,⟨(R Z401 u80 80),Z1533,Z2464,Z3742⟩,⟨Z650,Z1825,Z2777,Z3910⟩,⟨(R u51 (R u27 Z956 27) 51),Z2023,(R (R Z3104 u108 108) u122 122),Z4021⟩⟩,⟨⟨⟨Z87,Z4159,Z87,Z87⟩,(R u57 (R u27 Z1248 27) 57),Z2342,Z3572⟩,⟨Z469,(R u37 (R u1 Z1677 1) 37),(R (R Z2563 u52 52) u58 58),Z3787⟩,⟨(R Z719 u80 80),(R u37 Z1873 37),(R u63 Z2815 63),Z3953⟩,⟨Z1036,Z2052,(R (R Z3184 u58 58) u64 64),Z4041⟩⟩,⟨⟨Z151,(R Z1336 u122 122),Z2369,Z3632⟩,⟨(R u76 Z499 76),Z1737,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3837⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1910 37),Z2906,(R Z3973 u79 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2100 121),Z3304,Z4088⟩⟩,⟨⟨(R u76 Z184 76),(R Z1470 u31 31),(R u63 Z2394 63),Z3680⟩,⟨(R Z534 u12 12),(R u51 Z1773 51),(R u37 (R u21 Z2716 21) 37),Z3882⟩,⟨Z920,(R u37 Z1969 37),(R u121 Z2938 121),Z3997⟩,⟨Z1129,(R (R Z2169 u108 108) u122 122),Z3333,(R Z4111 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4137,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1215,(R u101 Z2316 101),Z3514⟩,⟨(R u1 Z408 1),Z1545,(R (R Z2483 u80 80) u108 108),Z3758⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1841 u52 52),Z2794,Z3916⟩,⟨(R (R Z988 u91 91) u115 115),Z2030,(R u57 Z3112 57),Z4025⟩⟩,⟨⟨(R u1 Z102 1),(R Z1282 u91 91),Z2347,Z3578⟩,⟨Z479,(R u101 (R u65 Z1703 65) 101),Z2580,Z3810⟩,⟨(R u32 (R u16 Z780 16) 32),(R u101 Z1890 101),(R (R Z2858 u115 115) u127 127),(R Z3958 u60 60)⟩,⟨Z1041,Z2056,(R Z3205 u122 122),Z4046⟩⟩,⟨⟨(R Z163 u12 12),(R Z1340 u122 122),Z2373,Z3645⟩,⟨Z503,Z1753,Z2686,Z3861⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1933 101),Z2910,(R (R Z3978 u60 60) u79 79)⟩,⟨(R u21 Z1081 21),Z2117,(R (R Z3314 u96 96) u127 127),Z4096⟩⟩,⟨⟨Z284,(R u32 Z1504 32),(R u63 Z2402 63),Z3708⟩,⟨(R u76 Z605 76),(R u51 Z1784 51),(R u101 (R u85 Z2742 85) 101),Z3886⟩,⟨Z927,(R u37 Z1974 37),(R u121 Z2942 121),Z4001⟩,⟨(R u85 Z1158 85),(R (R Z2193 u44 44) u59 59),Z3351,Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
