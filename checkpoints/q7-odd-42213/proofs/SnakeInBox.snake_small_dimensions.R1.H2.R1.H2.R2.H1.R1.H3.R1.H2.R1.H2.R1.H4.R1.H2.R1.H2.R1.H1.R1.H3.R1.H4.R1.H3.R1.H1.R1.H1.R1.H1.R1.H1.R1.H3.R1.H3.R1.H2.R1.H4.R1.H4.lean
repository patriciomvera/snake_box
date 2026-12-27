import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362173526) (lf 57349) (lf 57349)) (lf 1417379) (lf 7583965263) (lf 2072701)) (node (lf 112710479126669) (lf 3691421747) (lf 14832853149) (lf 3326247)) (node (lf 188437) (lf 139100906021021) (lf 60480052543558) (lf 11275468840)) (node (lf 125906229469349) (lf 963883583311200390) (lf 140203907735783) (lf 117659019165736))) (node (node (node (lf 1409359877) (lf 136354877866086) (lf 1409359877) (lf 1409359877)) (lf 12685025453) (lf 6107586579) (lf 2089087)) (node (lf 792713258540826760) (lf 103915996881045) (lf 69825364418639) (lf 3178821)) (node (lf 103914386186389) (lf 11732696719070832541742) (lf 1117020816129425576) (lf 1335452)) (node (lf 88858040197222780681601030) (lf 876635) (lf 62129789829168) (lf 12080472116))) (node (node (node (lf 1105927) (lf 139654889193596) (lf 1105927) (lf 1105927)) (lf 4228243471) (lf 1761367) (lf 1157564759124410608)) (node (lf 3556941843) (lf 12416639127) (lf 14967054545) (lf 3342673)) (node (lf 14966546575) (lf 1614019) (lf 62129722466349) (lf 11274616867)) (node (lf 8486285992611741450374) (lf 6241755205) (lf 9445818464107210014896) (lf 138550679928886))) (node (node (lf 7305658333200028598407) (lf 62125695688745) (lf 8255152219) (lf 3162395)) (node (lf 954862087049461892) (lf 4228341787) (lf 59380406698020) (lf 3342691)) (node (lf 1351717) (lf 954875284410613892) (lf 9298240007368016167084) (lf 15436374118)) (node (lf 128105521160357) (lf 6375989319) (lf 2089191) (lf 16644595832)))) (node (node (node (node (lf 548871) (lf 138552827412566) (lf 548871) (lf 548871)) (lf 1925295) (lf 14027448465) (lf 68726792364093)) (node (lf 148439304364038) (lf 3691405331) (lf 14832804045) (lf 3260715)) (node (lf 1476558856) (lf 139100905906333) (lf 1071984270166769830) (lf 1597584)) (node (lf 125906229436549) (lf 5436383241) (lf 140203907735727) (lf 15771959336))) (node (node (node (lf 4630683653) (lf 16108052592) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 50583239802948) (lf 69827176546366)) (node (lf 936845489248256136) (lf 103366241058964) (lf 17114587355) (lf 3260743)) (node (lf 121508719730843) (lf 17114325175) (lf 893035) (lf 1278019)) (node (lf 88859811120685952352403462) (lf 1794253) (lf 141303419363565) (lf 138550545711156))) (node (node (lf 2617434119) (lf 12819243183) (lf 51682885648454) (lf 3227907)) (node (lf 5704425477) (lf 101717107974313) (lf 122060556402896) (lf 3277149)) (node (lf 104463940632718) (lf 6778626117) (lf 110016382146554406048989228) (lf 12214255651)) (node (lf 22542605918217) (lf 14832771277) (lf 9445818463007429755056) (lf 14362001475))) (node (node (lf 2751537159) (lf 7583703085) (lf 4501428942933745877018) (lf 3293467)) (node (lf 3691175943) (lf 12819325083) (lf 130307766132933) (lf 3309933)) (node (lf 55528894308389) (lf 5839118407) (lf 1957999) (lf 16107044899)) (node (lf 8560118009301034123428) (lf 6375989263) (lf 1892535) (lf 17047249022)))) (node (node (node (node (lf 1335429) (lf 15772450916) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 132505178579089) (lf 68726725247036)) (node (lf 11745239183) (lf 29140480991253) (lf 14832738461) (lf 3326257)) (node (lf 10537361555) (lf 1564735) (lf 132506789404841) (lf 15436218470)) (node (lf 1368103) (lf 5369282568) (lf 9372026984762366017710) (lf 139649252048936))) (node (node (node (lf 11074084997) (lf 16913358972) (lf 11074084997) (lf 11074084997)) (lf 8707709976289488437388) (lf 121510599237829) (lf 141304359002353)) (node (lf 1812127763) (lf 30239992635415) (lf 1827031) (lf 3244363)) (node (lf 121508719730829) (lf 516145) (lf 1941739) (lf 15302099044)) (node (lf 100616656707719) (lf 1925327) (lf 141303419347153) (lf 116560447045686))) (node (node (lf 10134560903) (lf 11745419407) (lf 999917878962077846) (lf 3318163)) (node (lf 99516339626131) (lf 101717040857256) (lf 140752254075088) (lf 3244383)) (node (lf 122058542596238) (lf 6778560517) (lf 132507057823949) (lf 1597603)) (node (lf 26391030841352) (lf 13758931085) (lf 811091) (lf 15435874371))) (node (node (lf 335881) (lf 132503030849705) (lf 68725718556749) (lf 3260709)) (node (lf 47832446984199) (lf 8389107771) (lf 127558718357668) (lf 3260783)) (node (lf 55528357404677) (lf 6912794631) (lf 69826572574799) (lf 16912769148)) (node (lf 8560118009301034107016) (lf 14966989007) (lf 17249018041) (lf 14227955796)))) (node (node (node (node (lf 1335443) (lf 139653278580836) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 6107603027) (lf 140754468831420)) (node (lf 13892706439) (lf 29140413874196) (lf 139103053717661) (lf 3309875)) (node (lf 120409073885339) (lf 8523341879) (lf 136904835899561) (lf 16644178040)) (node (lf 56628540153895) (lf 876621) (lf 62129856946225) (lf 116560312827956))) (node (node (node (lf 11074183301) (lf 138554572243056) (lf 11074183301) (lf 11074183301)) (lf 7449485359) (lf 120960776315028) (lf 141304224751857)) (node (lf 10403094675) (lf 30239925518358) (lf 14967070935) (lf 3178833)) (node (lf 990895282651873420) (lf 565315) (lf 62129722662989) (lf 16107405424)) (node (lf 127005875364007) (lf 1679437) (lf 141303419314353) (lf 12214689846))) (node (node (lf 11208351879) (lf 16040452239) (lf 136354006221012) (lf 3326223)) (node (lf 117108525670533) (lf 1531963) (lf 59930162520133) (lf 3342687)) (node (lf 417827) (lf 97926681115943859833552900) (lf 139104127590605) (lf 14362632278)) (node (lf 128104984289447) (lf 1695823) (lf 2089209) (lf 1925315))) (node (node (lf 86321394720901) (lf 132503030833297) (lf 12839492372788973043788) (lf 3211559)) (node (lf 12282159239) (lf 8389107757) (lf 61029808365639) (lf 3187075)) (node (lf 88255274414894044026257412) (lf 127008023109831) (lf 69826438291503) (lf 100066832859176)) (node (lf 483375) (lf 13893165199) (lf 8389615707) (lf 138552693194836))))) (node (node (node (node (node (lf 155653) (lf 15772336214) (lf 155653) (lf 155653)) (lf 1925293) (lf 7583965261) (lf 68727732019293)) (node (lf 95118293049477) (lf 3959857203) (lf 139103053766869) (lf 3162411)) (node (lf 1543675913) (lf 103915996946589) (lf 60480052543526) (lf 12080775220)) (node (lf 125905424130181) (lf 5436399685) (lf 132507192058063) (lf 125355600674856))) (node (node (node (lf 2483101701) (lf 138553901154406) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 102157552558725185994768402) (lf 69827243532351)) (node (lf 936828446616682632) (lf 103366442524836) (lf 1576312102422495310) (lf 3227973)) (node (lf 121506572230805) (lf 12819325111) (lf 1117024664621465768) (lf 11275567144)) (node (lf 88859811120685952419553314) (lf 12175328519692063703106) (lf 508967238280806448) (lf 15772057652))) (node (node (lf 1543577607) (lf 7449600047) (lf 52232641470535) (lf 3162371)) (node (lf 5704425491) (lf 12819292327) (lf 17248805081) (lf 3227987)) (node (lf 12819030159) (lf 1630403) (lf 68726792429645) (lf 11275624488)) (node (lf 8486322024707295297670) (lf 7315497029) (lf 8892402629997261095088) (lf 139650191573046))) (node (node (lf 1122313) (lf 7583703087) (lf 6376087635) (lf 3195163)) (node (lf 1237015) (lf 4501284810151336230938) (lf 486444291670442020) (lf 3178861)) (node (lf 29140078370853) (lf 1026932878448541828) (lf 8855504637150434525356) (lf 1925155)) (node (lf 128105521225897) (lf 7449731143) (lf 2089175) (lf 16912449603)))) (node (node (node (node (lf 9518817198302440767492) (lf 139652339056726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532067) (lf 132505178595473) (lf 68727664902236)) (node (lf 148439304617999) (lf 92484965266054652776169490) (lf 16980353237) (lf 3309867)) (node (lf 155035032051730) (lf 851282596235411612) (lf 132506789404901) (lf 14228258900)) (node (lf 6641602578041397330052) (lf 5369282628) (lf 132507191861423) (lf 131952670539816))) (node (node (node (lf 4630814725) (lf 16643981419) (lf 4630814725) (lf 4630814725)) (lf 12684992653) (lf 50583239802900) (lf 69827176415294)) (node (lf 936845489248239752) (lf 846777897163456660) (lf 1827035) (lf 3342663)) (node (lf 103914386137229) (lf 17114325167) (lf 909419) (lf 1597596)) (node (lf 100617059377319) (lf 1925325) (lf 132507192107217) (lf 139650057355316))) (node (node (lf 4764917767) (lf 11879702671) (lf 51682885648406) (lf 3252619)) (node (lf 5704687637) (lf 136901614297269) (lf 140752388325592) (lf 3293533)) (node (lf 122056126677134) (lf 5167947781) (lf 110016824881924623630434348) (lf 12215148598)) (node (lf 26940786663433) (lf 15906513101) (lf 1007715) (lf 14362894422))) (node (node (lf 2751537157) (lf 7583703081) (lf 122060556427418) (lf 3326235)) (node (lf 5838659591) (lf 104466222637210) (lf 130307497435301) (lf 3342701)) (node (lf 55528088969221) (lf 6912860231) (lf 69826572574823) (lf 16107462768)) (node (lf 8560081976655523119240) (lf 7449731087) (lf 1761463) (lf 117661971955796)))) (node (node (node (node (lf 1597573) (lf 131956697071716) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 16174948497) (lf 141304224522429)) (node (lf 13892722831) (lf 33538661720085) (lf 16980353181) (lf 3195187)) (node (lf 12550643867) (lf 4228341815) (lf 136904835915945) (lf 1179755)) (node (lf 30239724216359) (lf 5369266184) (lf 9372022478413690945710) (lf 100067638165556))) (node (node (node (lf 13221568645) (lf 17046683755) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 119311307415701) (lf 17249067261)) (node (lf 3422740499) (lf 34638307581975) (lf 17114587343) (lf 3260747)) (node (lf 846763051944411276) (lf 499761) (lf 1958123) (lf 15436316774)) (node (lf 127005875314855) (lf 1794243) (lf 141303419347121) (lf 117659958689846))) (node (node (lf 11208302727) (lf 16040452263) (lf 14564384981) (lf 3326211)) (node (lf 117108525670547) (lf 136351858475188) (lf 6913040483) (lf 3277151)) (node (lf 1335331) (lf 55531042086981) (lf 132507057823917) (lf 14227767331)) (node (lf 26391030824968) (lf 15906611405) (lf 811059) (lf 15436636262))) (node (node (lf 92918464454791) (lf 132503030849681) (lf 12839492372788973043788) (lf 3309861)) (node (lf 10256777044238822162438) (lf 68723570860085) (lf 129757741613220) (lf 3285391)) (node (lf 55528894275589) (lf 56630687948871) (lf 69826572574767) (lf 17046683683)) (node (lf 385069) (lf 16040730831) (lf 16711884985) (lf 15772319828)))) (node (node (node (node (lf 1597587) (lf 15435915366) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 5704933395) (lf 140754468700348)) (node (lf 13892968591) (lf 32988905898004) (lf 139103053652125) (lf 3326259)) (node (lf 12550627475) (lf 8523341871) (lf 136905372803241) (lf 16912613500)) (node (lf 56627600613383) (lf 647235) (lf 62129856716849) (lf 117659824472116))) (node (node (node (lf 13221666949) (lf 139654083887216) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 118761551593620) (lf 17249050873)) (node (lf 10403111059) (lf 34088551759894) (lf 17114587355) (lf 3211601)) (node (lf 990895282651824268) (lf 581699) (lf 62129722662957) (lf 16644276344)) (node (lf 127005875298439) (lf 5436448837) (lf 132506789224625) (lf 15772074038))) (node (node (lf 13355835527) (lf 8781505959783715618958) (lf 1794139) (lf 3277077)) (node (lf 117110136348821) (lf 4228358203) (lf 55531981545509) (lf 3195235)) (node (lf 811043) (lf 125908377247941) (lf 139104127590573) (lf 15301640227)) (node (lf 101716705222821) (lf 5436465223) (lf 2040039) (lf 16107044931))) (node (node (lf 95117487743109) (lf 132503030800529) (lf 1567320846287667276) (lf 3227943)) (node (lf 14429642887) (lf 68723570810925) (lf 61029808365607) (lf 3219847)) (node (lf 99517413531813) (lf 118211393151111) (lf 110620845065368920025317422) (lf 11274838056)) (node (lf 876603) (lf 16040845519) (lf 8389615675) (lf 139652204838996))))) (node (node (node (node (node (lf 548869) (lf 131955757547606) (lf 548869) (lf 548869)) (lf 1433763) (lf 1513271052884099148) (lf 68727732019261)) (node (lf 112710479093893) (lf 3557187603) (lf 121510733455517) (lf 3195179)) (node (lf 188425) (lf 139100905971885) (lf 56631426072614) (lf 12214992950)) (node (lf 99517413499013) (lf 4765294601) (lf 132507192058031) (lf 126455112319016))) (node (node (node (lf 4630585349) (lf 139653412798566) (lf 4630585349) (lf 4630585349)) (lf 12684992677) (lf 1744981) (lf 69826438225983)) (node (lf 7674638247921714299016) (lf 103366442524820) (lf 1576329145188302926) (lf 3293509)) (node (lf 103914386186381) (lf 17114325179) (lf 1117024664621449384) (lf 12080873524)) (node (lf 88859811084653856798556166) (lf 1695949) (lf 62129789599792) (lf 131953475846196))) (node (node (lf 2617319431) (lf 4058562945784431820814) (lf 52232641470487) (lf 3187075)) (node (lf 46732801122323) (lf 12282290327) (lf 17248755921) (lf 3178845)) (node (lf 14966841495) (lf 1613893) (lf 68726792429613) (lf 12080021539)) (node (lf 1384489) (lf 7315628109) (lf 9445818464107209818288) (lf 14227767363))) (node (node (lf 2751537159) (lf 3288703017) (lf 8255168603) (lf 3244315)) (node (lf 3691175955) (lf 12819341499) (lf 55531914428452) (lf 3195245)) (node (lf 55528357437477) (lf 1026937276495052932) (lf 9298240007368015970476) (lf 1335403)) (node (lf 128105521160329) (lf 5302181903) (lf 2089143) (lf 16913031292)))) (node (node (node (node (lf 1106053) (lf 126459138850916) (lf 1106053) (lf 1106053)) (lf 1925307) (lf 16174948557) (lf 68727664902204)) (node (lf 9731956871) (lf 1482805) (lf 14832803997) (lf 3326251)) (node (lf 155037179535378) (lf 1135011022429913260) (lf 136904835916005) (lf 14362476630)) (node (lf 8412490009117514285188) (lf 43985163288584) (lf 140203773255855) (lf 136350717116456))) (node (node (node (lf 9463472261) (lf 16644923512) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 46734747664404) (lf 69826371108926)) (node (lf 1543675923) (lf 1499191) (lf 14967038159) (lf 3162443)) (node (lf 121506572181645) (lf 1144019321196298414) (lf 876643) (lf 14228357204)) (node (lf 96218610196615) (lf 1695939) (lf 141303419363537) (lf 12214362166))) (node (node (lf 4765048839) (lf 16040468655) (lf 47834259308566) (lf 3260675)) (node (lf 46732801122309) (lf 136901614297257) (lf 140752388325584) (lf 3342685)) (node (lf 122058542629014) (lf 6778691653) (lf 110016824868412175078228012) (lf 1597475)) (node (lf 26391030841380) (lf 14832738501) (lf 1007699) (lf 15301640259))) (node (node (lf 73733) (lf 11216124826914795126824) (lf 1810525) (lf 3178789)) (node (lf 5838921751) (lf 1548349) (lf 129757943210180) (lf 3211631)) (node (lf 29140078338053) (lf 6912925767) (lf 62129856897103) (lf 16644333688)) (node (lf 8560118005452542083208) (lf 4058707078566841466894) (lf 1144050660230742198) (lf 125358553464916)))) (node (node (node (node (lf 1335431) (lf 136354743648356) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 1080978823360118928) (lf 139104127525053)) (node (lf 113811198713999) (lf 32988906012708) (lf 139103053717709) (lf 3227955)) (node (lf 14698127515) (lf 8523341883) (lf 136905372803301) (lf 1925264)) (node (lf 56628003282983) (lf 647245) (lf 1974385) (lf 12080144436))) (node (node (node (lf 11074117765) (lf 17047576702) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 121510330671253) (lf 17249067257)) (node (lf 3025491222364862709779) (lf 34088551858214) (lf 1827023) (lf 3293515)) (node (lf 990878240020267148) (lf 4161241136) (lf 1941613) (lf 1278059)) (node (lf 127004935774343) (lf 1925339) (lf 132507057660081) (lf 125356540198966))) (node (node (lf 13355786375) (lf 12819226767) (lf 16711885015) (lf 3350935)) (node (lf 117110136283283) (lf 136351858475176) (lf 106993846205060452603936802) (lf 3293535)) (node (lf 303139) (lf 46734412128261) (lf 139104396091597) (lf 14228414548)) (node (lf 97318121824421) (lf 15906480269) (lf 679987) (lf 1925187))) (node (node (lf 92918464454789) (lf 97318390276241) (lf 1567303803656110156) (lf 3326245)) (node (lf 12282159251) (lf 4094074925) (lf 1062977070777794724) (lf 3342703)) (node (lf 88253503491431971867082756) (lf 56630687883271) (lf 62129856700463) (lf 17046986878)) (node (lf 483373) (lf 14027448463) (lf 1153058409375531192) (lf 131955623329876)))) (node (node (node (node (lf 873787397950718084) (lf 15772467302) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 6107619411) (lf 139104060407996)) (node (lf 927837190414786694) (lf 103916265447589) (lf 1826911) (lf 3277119)) (node (lf 14698373275) (lf 69823216705591) (lf 1117024664621465828) (lf 17046831230)) (node (lf 56628540203047) (lf 745551) (lf 62129722499121) (lf 125356405981236))) (node (node (node (lf 13221798021) (lf 138555109113976) (lf 13221798021) (lf 13221798021)) (lf 3154436111) (lf 120960574849172) (lf 17249050865)) (node (lf 84672462880915) (lf 105015777091751) (lf 17114587351) (lf 3244369)) (node (lf 10403111055) (lf 680003) (lf 68727060930637) (lf 16912711804)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 141303419117745) (lf 131953610063926))) (node (node (lf 11208417415) (lf 1450033) (lf 6376104027) (lf 3277079)) (node (lf 117110136283269) (lf 4094124083) (lf 59930162274341) (lf 3228003)) (node (lf 1351843) (lf 117111747289221) (lf 130307497500845) (lf 15302156388)) (node (lf 128104984289445) (lf 6376005711) (lf 2040023) (lf 16107724912))) (node (node (lf 112709673787525) (lf 797232803100295312) (lf 14832853205) (lf 3260711)) (node (lf 14429905047) (lf 103916399665309) (lf 56631493189671) (lf 1278096)) (node (lf 125905692598437) (lf 127008023044231) (lf 110621361578709332567638062) (lf 13087604776)) (node (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 8523833435) (lf 125358687682646))))) (node (node (node (node (node (lf 155655) (lf 136353804124246) (lf 155655) (lf 155655)) (lf 1532079) (lf 16174948559) (lf 68727731888189)) (node (lf 918828891648401540) (lf 3959873587) (lf 139103053766813) (lf 3244331)) (node (lf 172041) (lf 139100905971869) (lf 60480052314150) (lf 1179715)) (node (lf 125906229502117) (lf 5436399625) (lf 140203907735759) (lf 11275165736))) (node (node (node (lf 2483200005) (lf 16107044971) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 51132995510293) (lf 69827176546398)) (node (lf 936845489248256140) (lf 101167217803412) (lf 14967070935) (lf 3342661)) (node (lf 121506572230797) (lf 12819292335) (lf 1925227) (lf 12215091254)) (node (lf 88859811120682653817520134) (lf 1679555) (lf 62129655382064) (lf 136351522422836))) (node (node (lf 4764803079) (lf 11879702695) (lf 52232641372183) (lf 3195139)) (node (lf 3556941829) (lf 855785096552431766) (lf 1153043565163249872) (lf 3244381)) (node (lf 14966841487) (lf 5704884293) (lf 59930162339885) (lf 12080930868)) (node (lf 26940786663461) (lf 14027432133) (lf 9445818464106941382832) (lf 14228676692))) (node (node (lf 73735) (lf 62125695672361) (lf 6376087579) (lf 3277083)) (node (lf 5838659603) (lf 12685107355) (lf 59380406452260) (lf 3244397)) (node (lf 29139809902597) (lf 1630279) (lf 9298226494919463764140) (lf 1925283)) (node (lf 6789194545579406164104) (lf 7449862223) (lf 1892567) (lf 17046683715)))) (node (node (node (node (lf 1204357) (lf 15301697636) (lf 1204357) (lf 1204357)) (lf 1053944579064430754) (lf 14027432081) (lf 68727664771132)) (node (lf 113809185431687) (lf 33538661834789) (lf 16980353229) (lf 3211569)) (node (lf 155037179789339) (lf 1135011022429847708) (lf 128108608659625) (lf 15302000740)) (node (lf 8412526040113556504708) (lf 4698177544) (lf 9372026984762366017742) (lf 138549740404776))) (node (node (node (lf 10000343173) (lf 16912449643) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 50583239688212) (lf 1153061708313116862)) (node (lf 3422724115) (lf 34638307680295) (lf 17114587351) (lf 3195211)) (node (lf 121508719730837) (lf 516157) (lf 1007723) (lf 14362574934)) (node (lf 127005338443943) (lf 1794255) (lf 141303419347177) (lf 13087719478))) (node (node (lf 2582715319200744800263) (lf 12819226791) (lf 51682885550102) (lf 3293443)) (node (lf 10182981059645083369476) (lf 136901614280873) (lf 140752388292816) (lf 3211615)) (node (lf 122058542629006) (lf 5704818693) (lf 139104396091621) (lf 1335363)) (node (lf 22542538801160) (lf 15906480325) (lf 1007667) (lf 15302418532))) (node (node (lf 2751537157) (lf 97318524493969) (lf 68725718605909) (lf 3227941)) (node (lf 47832446984211) (lf 4094124085) (lf 129757943210148) (lf 3244399)) (node (lf 55528894341157) (lf 5839052807) (lf 62129856897071) (lf 16912449571)) (node (lf 8560118009301034123400) (lf 14027448519) (lf 2039929) (lf 126458065109076)))) (node (node (node (node (lf 1597575) (lf 138553766936676) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 5839167571) (lf 140754468831452)) (node (lf 11745222791) (lf 32988906012692) (lf 121510330736797) (lf 3277107)) (node (lf 120407060603027) (lf 4228309039) (lf 132506789388457) (lf 16107307120)) (node (lf 30239321546759) (lf 745549) (lf 62129856946257) (lf 13087703092))) (node (node (node (lf 13221601413) (lf 136355548954736) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 120960776315076) (lf 17249067249)) (node (lf 10134659219) (lf 34088551858198) (lf 2089183) (lf 3342667)) (node (lf 990895282651873428) (lf 1597507) (lf 68727060930661) (lf 1925276)) (node (lf 100617059360903) (lf 1053962173398220994) (lf 141303419314385) (lf 126456051843126))) (node (node (lf 10134610055) (lf 16040583343) (lf 16711885013) (lf 3244303)) (node (lf 99516339626117) (lf 136351858458792) (lf 1876069) (lf 3318163)) (node (lf 319523) (lf 55531042021381) (lf 139104396091565) (lf 14362001443)) (node (lf 101716705222823) (lf 8707854109071898083468) (lf 67076786634802) (lf 1597547))) (node (node (lf 92368171745412) (lf 132503030833321) (lf 1567320846287716428) (lf 3162407)) (node (lf 14429642899) (lf 8389107765) (lf 1892455) (lf 3252619)) (node (lf 88255274378863047984037892) (lf 98531217821735768159698950) (lf 69826438291535) (lf 98967321215016)) (node (lf 876589) (lf 16040714439) (lf 8523849851) (lf 136353669906516)))) (node (node (node (node (lf 1089541) (lf 131956831289446) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 5839151123) (lf 1153060608667254972)) (node (lf 114908697043081) (lf 103916265447573) (lf 69825364451415) (lf 3350935)) (node (lf 86322065875085) (lf 69823216672815) (lf 1080992019110461608) (lf 1277987)) (node (lf 56628540137479) (lf 745539) (lf 62129789829200) (lf 126455917625396))) (node (node (node (lf 7231862348606289805445) (lf 139654620758136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 990910679573102740) (lf 17249018097)) (node (lf 1220629) (lf 105015777091735) (lf 17248805085) (lf 3293521)) (node (lf 12819062927) (lf 811075) (lf 68727060930605) (lf 17046929534)) (node (lf 8486322024707362447522) (lf 7315529805) (lf 9445818464107210014928) (lf 136351656640566))) (node (node (lf 13355901063) (lf 3288719401) (lf 6241869907) (lf 3293463)) (node (lf 810733704834072708) (lf 4228341811) (lf 59380406698052) (lf 3309923)) (node (lf 1368227) (lf 125908377182341) (lf 139104127393965) (lf 15435874339)) (node (lf 101716168319113) (lf 7449747535) (lf 2039991) (lf 16643981379))) (node (node (lf 95118293082253) (lf 1080961229026328744) (lf 16980353243) (lf 3309863)) (node (lf 963870385950048390) (lf 139100906021045) (lf 61029808136231) (lf 1335440)) (node (lf 99517145063557) (lf 1035945575865442498) (lf 110621361574202983892762670) (lf 116559507521576)) (node (lf 1433773) (lf 1712209) (lf 8523833403) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaaa421c36d0891 0x61606b81850606 0x112a422c5f70c55 0x17342144847882e) (w 0x173431548498c16 0x54402f83fc9097 0x936124824d096a 0xa04426c0cb052d)) (q (w 0xc7c0c982b4909f 0x19b4343817703fa 0x190c32486450c96 0x15ac31448518016) (w 0x21562e782b690a7 0x12ac1db48578c56 0x17542254859896a 0x217614082b690b7))) (q (q (w 0x19f242fc4170855 0x153c3ce467d8de6 0x1402430c7a50f52 0x153c30b486389a6) (w 0x219e37d86ae90cb 0x1392434c329058d 0x1734313486b8ba2 0x83a437c44910db)) (q (w 0x5740bd81811022 0x21ce18c862a90e3 0x198a43ac6330c35 0x21de36786638df6) (w 0x8f6120823d0569 0x202a120c2810531 0x187a43cc5d90bba 0x194432f487b8a9e)))) (q (q (q (w 0x1a2c36b86b48ca3 0xa9232fc1fd0746 0xfac437487d81aa 0xbb430d43e587ca) (w 0x7f432a868c87d7 0x21be42584488d1b 0x186a43fc5d309c9 0x126421c4881860e)) (q (w 0x221610f820e9107 0x1f863b687e10039 0x126c443c5550c3d 0x222e088801c9113) (w 0x36c446c3070549 0x22460d582c6911f 0x10b2449c5350c3d 0x122c2654895882e))) (q (q (w 0x226624784c6912f 0x7f244dc5d50859 0x122c43a468b8d16 0x227e2498880913b) (w 0x11aa1fbc3f70b25 0x212c2254117822e 0x228e2f5874a9143 0x1bb2452c3190569)) (q (w 0x15ec453c3a310ce 0x22ae37b86489153 0x1592456c00b0d0e 0x22be27684f10452) (w 0x10f2458c305041d 0xbfc45848b388da 0x2c45586b085ff 0xa0414a48ab8746))))) (q (q (q (q (w 0x22d62e584e09163 0x11aa45bc2ed0c19 0xad245cc115090e 0xa0415a48bb8ba6) (w 0xc04184820e917b 0x157c01d83d6917f 0x52c174832c9183 0x195432942e982a2)) (q (w 0x19562e884de8ca7 0x34415248c38852 0x231e2fb860a918b 0x213a464c3191179) (w 0xbdc14b48cb85ee 0x1ed429b87bc919b 0x234607682ba919f 0x1832469c26b03a1))) (q (q (w 0x235e17b88d58a7e 0xe4246cc5990c19 0xd3421748db80e2 0x237e1a6842891bb) (w 0x238627785350c15 0x2a46ec8dd0f69 0x183a324c64b0c92 0xffc2e3464b85ee)) (q (w 0x2396089814c91c7 0xe3a473c2ed0c1d 0xd343ce48e980e2 0x23b634686f491d7) (w 0x182a477c34d0f69 0x1c439148f18786 0x23d6065879291e7 0x90247bc1af041d)))) (q (q (q (w 0x22b40fe48f98196 0x23ee082838e915b 0xa9a47ec1870545 0x173c14b48ff8596) (w 0x192c17b80cb1203 0x7f2481c7770c97 0x173430546878d0e 0x172c26f49058856)) (q (w 0x1ac635883a2920f 0x242618182fd041d 0x10a4485c5cd0c1d 0x243e08a846a921b) (w 0x226c14c44bb8976 0x244e01880769223 0xa6248ac2250549 0xbb415149178196))) (q (q (w 0x246e06587249233 0x247645285cf10e5 0x1c0248fc11305d5 0x156c277492180e2) (w 0x24962e7862a9247 0x190c0054927914a 0x239c15246438c8a 0x5540ac89168c8b)) (q (w 0x24a608a83b691cf 0x23b21c0c3430701 0x18ac121857b062a 0xa0415c48ed8c4e) (w 0x11342ea82b89257 0x24be1af84f0925b 0x73a498c2f70c19 0x44409b493382d2)))))) (q (q (q (q (q (w 0x24de03f80a6926b 0x24e614b85cf0c1d 0x222a330c6f90cc1 0x10c409d813700f2) (w 0x9e405344318866 0x24ce03889329117 0x34c49dc1110179 0x24fe1358738927b)) (q (w 0x52a4a0c115026d 0x14dc30549438172 0xe8c43386ce928b 0x251e173830c90cf) (w 0x21ca4a4c225061d 0xfe4494494b8bee 0xd0c42c8151029a 0x24a62e6842c87f3))) (q (q (w 0x253627883cf09dd 0x1cfa4a7c345087d 0x14d42774951891a 0x2556038810892a7) (w 0xa644abc5d309c1 0x256e03881d092b3 0x257622685d10a01 0x2a24afc48b086d)) (q (w 0x15ac31349618122 0x259603f813a92c7 0x4ea4b3c34509e5 0x15e432f4969844e) (w 0x1744282496b8aee 0x25be0cc850692db 0x15ac28149718ad6 0x25d62e5850092e7)))) (q (q (q (w 0x21624bbc5f70c4d 0x133a42cc7970f46 0x12c42674979880e 0x101c25684ce92f7) (w 0x129c24084ca92fb 0x260629b860c92ff 0x260e1a6853709cd 0xa9c15282e51291)) (q (w 0x2616048825a9293 0x11324c3c5f70c1d 0xdb4227496d92da 0x262e1b385049313) (w 0xaaa4c6c34509c9 0x4da4c7c02f0062 0x153c30c49918226 0x1fd42b587ee9327))) (q (q (w 0x265e1b68804932b 0x22124ccc36d0899 0x194c00548858492 0x266e20b89988ca7) (w 0x5424cec36d0a0d 0x81c187499f8122 0x268e0c482a69343 0xa9a4d2c4d30a05)) (q (w 0xc441634915922a 0x26a62b585a0934f 0x5424d5c26b0e2d 0x26b619382c704a2) (w 0x14124d7c4130155 0x26ce1b689b189a6 0x10e24dac09307f9 0x13a430b49b78916))))) (q (q (q (q (w 0x26ee2fb86289373 0x6324dec34d102d 0x26fe0ae8035044e 0x164a0dfc15f037d) (w 0x14cc2c745938a66 0x164629985908b1f 0xd821bfc34306fd 0xd041b143618682)) (q (w 0xd961a0836486c7 0x70a0dec15f0379 0x57c0e041c382be 0x158e29885628383) (w 0x15822b2c5310ac9 0x14c42b345618a62 0x6360ae818c8acf 0x63a0c5c15d0315))) (q (q (w 0x14cc1fb418f82ba 0x22160ae888487ef 0x152a2a6c5290a99 0x14a42a4454b8a52) (w 0x69e0ab81a68a93 0x6a20d0c1570341 0x55c0d141a982ae 0x6960ab81a48347)) (q (w 0x108a145c1590515 0xce41ac4423867a 0xdde19d837686b3 0x15f20bac15502e9) (w 0x14ac2bf457d8a56 0x15ee295857a8aff 0x5da26ac52d09a9 0x5540bc417782aa)))) (q (q (q (w 0xf9625083e482f3 0x9324b5c52b12d5 0xd04218424b8496 0x10c60aa8850849b) (w 0x2a327c64f0015 0x193400546478c8e 0x193634181fc8017 0x7f2341c68503f9)) (q (w 0x1a5414541fd8d12 0x1a2634b828a8d0b 0xa2a349c6930515 0x1a6c14546958d32) (w 0x1a5e35683a28517 0xe8a34cc6af0745 0x1ad41d1469b8d66 0xe8e35b83a28d5b))) (q (q (w 0x1352211c6c30845 0x1b8426a46af8dba 0x1ad636d84d48d67 0x19da26ac6df09a9) (w 0x1be432646778df2 0x1a5e37c86968c9b 0x191a35bc6fb0dc9 0x1bec34146478df6)) (q (w 0x1a4e37d86928d07 0x1ad234cc6fb0d31 0x1bdc33746b58df6 0x19ee37b867a8cdf) (w 0x1a12351c6f70d45 0x1bdc21146858dee 0x1abe37b86ae8847 0x1bc2338c6f30ce1))))))) (q (q (q (q (q (q (w 0x1bcc35446c38de6 0x2e379800a8d53 0x1a6a0fec6f303f9 0x1b5c334469b8de6) (w 0x1a9636b86a48cd3 0x1b2a35fc6d70d7d 0x1b5c36a46cb8dae 0x193e36b864e8dab)) (q (w 0x1962356c6d70d59 0x1a7c33a46598d3e 0x19ae34f866a8ceb 0x1a42340c69f0d01) (w 0x1a7c14546918d3e 0x1a7e3ec801c8517 0x721d6c3ad0039 0x1d3400e43418682))) (q (q (w 0x1b6e3eb801c8daf 0x7219bc3370039 0xe9c00e43438686 0xece1d9801c874f) (w 0x7236ec77d0039 0x1f1c00e46df8f9e 0x1b963f2801c8dc3 0x72378c7e90039)) (q (w 0x1f2c00e46f38fba 0x1be63d7801c8def 0x7237dc7d30039 0x1c2400e474d8f2e) (w 0x76395801c8e13 0xeda00dc01b076d 0x4c1db472b8ea2 0x5e00b83b68027)))) (q (q (q (w 0x1a7a1dbc7670e55 0x54c36b469f8ece 0x1b6e3b286da8daf 0x1aca19bc74f066d) (w 0x56c26a46b382b6 0x1ad60ad86b489ab 0x1b72357c15b0d5d 0x1d7436f46dd8e86)) (q (w 0x1b863aa86e08dbf 0x1bc2372c7710dc9 0x1dac37946f18eea 0x1bde3ac86f68de7) (w 0x1bea37cc74b0df1 0x1d1c3a646fb8ec2 0x1bfe37f87088e57 0xa6200ec7210039))) (q (q (w 0x5a44ac47098ba6 0x1d4629a84f28e9b 0x21fc14a47678c22 0xa0c456477d82d2) (w 0xa5c0b38797850a 0xc40c647af8536 0x1f823e3c2a7122a 0x20b400980170036)) (q (w 0x1f3e4ab82948f97 0x158c3e9c22d0c35 0x1f6614082968faf 0x197a3eec181054d) (w 0x139429482170786 0xdb43cf47e589c2 0x107c1b786488fd3 0x1e7a428c44b089e))))) (q (q (q (q (w 0x20624acc7a50ad6 0x5fc15349c1869a 0x271617b87249387 0x131a3ebc7d70c2d) (w 0xf3c3eb49c7880e 0x27262458617086e 0x10f24e5c1690529 0x173c4e549cd868a)) (q (w 0x17fc43949cf9302 0x274e01c82a293a3 0x182a4eac9bf0275 0x22aa4ebc4e10b96) (w 0x13924ecc41b0832 0x174415589db82c2 0x27762178429017e 0xa8c1e982290ac5))) (q (q (w 0xa5a114c6190c36 0x66c45643d39136 0x39432449df832a 0x278e29c83a293c3) (w 0x4324f2c0d10dc1 0x6644d240b18162 0x2c32e80f293cf 0x14a429585a08cbb)) (q (w 0x22e625c88b893d3 0x34408880f70179 0x27b605f82a893d7 0x27be35686e90a99) (w 0x3944f8c289056d 0x27d62ea82b693e7 0x63232dc00b0cb5 0x664282418d843e)))) (q (q (q (w 0x27e606d843893ef 0x15ac28049fb8932 0xad24ffc4d313fb 0xd341c94a018b9e) (w 0x65c15c4a0380e2 0x4c00b86f0940b 0x14d42cf4a07906a 0x23403f80a09413)) (q (w 0x283627088189417 0x5540ad84e10eb5 0x28461f3859e941f 0x22ca4f0c0e913c1) (w 0x14dc26f48b3817e 0x14bc306882e9427 0x17dc4c04a158a52 0x28663fc87ed142f))) (q (q (w 0xd8a50dc0bf0871 0x4ec21e83d1006e 0x14bc3054a1d81b6 0x28862fd860e943f) (w 0x288e0bc864f0ce5 0x289607b80fb0fc1 0x289e11b82390c51 0x28a619e83390851)) (q (w 0x28ae297852b0c51 0x8dc11a8a01144d 0x28b634b86b89403 0x26122a5c2170a95) (w 0xce44744985864e 0x14b42704a2f8676 0x28ce2e985049463 0x73a50fc529143d)))))) (q (q (q (q (q (w 0x230a51ac15702aa 0x288251bc54306a6 0x1c451a4a3985e2 0xeec483860a946b) (w 0x196c0674a3b8a86 0x196e0b082a8819f 0x269251ec04b0a09 0x138251fc239046a)) (q (w 0xd4c4ec4a4189a6 0x290e514842b085e 0x29161f083e70a01 0xada51ec0491479) (w 0x16042e34a478ba6 0x292e26984de9493 0x29361e083c509cd 0x192436480c308f1))) (q (q (w 0x189a23cc6b10d36 0xe4a527c52f0a56 0x17fc3154a518782 0xf1426f4a53862a) (w 0x295e2698a3c94ab 0x1832518c5291461 0xf41a04a59920e 0x297601381ce94b7)) (q (w 0x4c00d80170dbd 0x5ac03581d294bf 0x298e0e482b894c3 0x296a4eac9d50551) (w 0x12742284a5b82ba 0xeec1df88c294cb 0x29961b38a6494cf 0x137a534c6ef0af5)))) (q (q (q (w 0x18a2535c5290a5a 0x102c0534a6d8bfe 0x18c430d4a6f8126 0xeec1df884894e3) (w 0x1ab4374854894e7 0x29de37a857a94eb 0x1a2a53cc2f91159 0xaa253dc25f04ca)) (q (w 0x29fe06d8a7d860e 0x6c00980170ded 0x1a741904a819006 0x1a7607d84508643) (w 0xe3a541c4190851 0x6640e74a8586a2 0x2a26188884a950f 0x10e421d83cd06c5))) (q (q (w 0x24c20580a29517 0x21ae4358428951b 0xf34547c01306c5 0x281a548c4390876) (w 0x1392503c8350036 0x12f43f34a93838e 0x27de26989f6897b 0x7254ac15d0545)) (q (w 0x3ec54bc0db01ba 0x2a6e13980a69533 0x215a54bc0d5152d 0x274c15248578632) (w 0x5840cc81cc93a7 0x2a7e040813a953b 0x2a862aa84950c2d 0x9cc551c091014d))))) (q (q (q (q (w 0x36c48482a4954b 0x2aa604680a0954f 0x137a555c67502e9 0x1f12556c3490a86) (w 0xf3c1b14aaf9452 0xcec19c838a9563 0xe2c03383769567 0x67415a4ab58726)) (q (w 0x67c15c4ab7862e 0x1a1c32789e11573 0xf6c2804abb8d16 0xcfc26f4abd87be) (w 0x1bb42be4abf8672 0x2b0e0b082a69583 0xb6054802d014d 0x272562c0e3058d))) (q (q (w 0x12ac0a6814b04aa 0x15ac4bb409d875e 0x2b1e29b85a084ab 0x2962564c63d0c2d) (w 0xd341c74acb8a6e 0x2b3e29a84f4959b 0x2b2a568c0130db9 0x14d426f4acb85ee)) (q (w 0x6de0db82c695a7 0x2b562b6836b0a01 0x2b4256bc56b0c59 0x1872568c01b002e) (w 0x61c2774ad98ab6 0x34436e4adb8aa6 0x2b7e2b8862695bb 0x214407380eb0ca5)))) (q (q (q (w 0xfb2570c6b10746 0x15c41b483e587ca 0x2b8e2698a1287db 0x134c572c34d09c9) (w 0x2ba6229843895cf 0x187a575c2470381 0xc0c47e4aed8916 0x2bbe06b89a291fb)) (q (w 0x10ba56ec0d715b9 0x1a64323847106aa 0x1174231842a95e3 0x2bd6076844c95e7) (w 0x2bd257bc4130e0d 0x10b257cc33d0676 0xce419e8afb8196 0x2bfe08a872895fb))) (q (q (w 0x10e2580c2f7139d 0xe3a581c4370076 0x1f12582c3390676 0x4541854b07885a) (w 0x236646c86289613 0x542585c5890c5d 0x1f22586c62f04b2 0xaa2587c45315f2)) (q (w 0xffc5594b118302 0x1332589c4c91567 0x2c5e31e8b158826 0x54258cc537157d) (w 0xcec2264b1b8136 0x18c1c74b1d867a 0x2c861ff838a963f 0x2c6a591c1110e51)))))))) (q (q (q (q (q (q (q (w 0x12dc3174b1b896a 0x2c9e24c861c964b 0x2ca605c80d9066d 0xd7c595c4530875) (w 0x2cbe083838e965b 0x10b4598c3390676 0xcdc59687c51667 0x1f2419c833d0222)) (q (w 0xcda59ac72915f2 0x2cd405c8b3781ae 0x2cb419b4b358e52 0x2bf43e28b290222) (w 0x1f243948b350f2a 0x178c3f34b2995f2 0xa042eb85f7165b 0x1f2419f833d0f2a))) (q (q (w 0x1c1a59ac7ad15f2 0x2a440938033151a 0x1f6c3ea84390876 0x2bfc59487cd1632) (w 0x1322546c7ad0fc6 0x2abc23684b115ee 0x1f6c57c87c9151a 0x1f8c59487cd1632)) (q (w 0x2cbc2164a8d8f5a 0xcf419d8b0f0f8a 0x1ca43d68a8d0672 0x2a345918336951b) (w 0x2e459b8728951b 0x2a363f18b35151a 0x27f62f389fd0fa1 0xcdc2458b0f1605)))) (q (q (q (w 0x1dec0bf89ec9523 0x1ca42168a2f060e 0xce419e8afd0f2a 0x2a343d68a910f8a) (w 0x2c0a546cb23066e 0x18ec44f4a918916 0x2c6620484ce95ff 0x1f9a591c457136d)) (q (w 0x2ca624e84b71296 0x18a259ac3ff0991 0x11b42644b378632 0xc644294b3987fe) (w 0x2cf62a784ee9677 0xa0459fc319056d 0x2d0e2fb8b3a9683 0x131a5a2c49d098d))) (q (q (w 0x3b415c4b47896a 0x153c2aa83629693 0x2c8659084d09697 0x12f624e894b0979) (w 0x78615281e10551 0x1f6a125c24b0151 0x18cc31e87e713fa 0x27f63e4833f0676)) (q (w 0x83a5a6c4930995 0x28c054807f04de 0xe3c0318707011a 0xcec517877b1566) (w 0x2d3e19c87d50e9e 0x10e25a8c7290226 0x2d445464b53891a 0x11b42468aae951b))))) (q (q (q (q (w 0xcdc03c870696a3 0x4d417e89eb169e 0x2a3457c87c9026e 0x36c58347078f5a) (w 0xce419e8707017e 0x2c3c3e28afd0f2a 0x1332383cb510f5a 0x1c1c3944b0f896e)) (q (w 0x2d3e11785648e0f 0x11aa5a8c4b50991 0xc1c09b4b55894e 0x2a3654687290926) (w 0x2d5e21c848d0e51 0x2abc23684bd0991 0x2be43e48ab316ae 0x1c1c3d68a8d0fc6))) (q (q (w 0x2c1c06d8728897b 0xce419e84bd017e 0x1f1457e8794897b 0xc6419a44bd897a) (w 0x12c44fe84ca951b 0xcf419d8af50f92 0x1eb438384bd091a 0x1f8c5948b1293fb)) (q (w 0x12343d6870713fa 0x12a423544bd897a 0x12f625e87288e0f 0x4e23d6c3c7086d) (w 0xbe446a49fd8102 0x2abe24884c891ab 0x133a583c0ed1681 0x28bc3bd4b13896e)))) (q (q (q (w 0x2d5e11685649653 0x15ac19f833b0a01 0x2d6e13585a496b3 0xa525aec2f70c21) (w 0x2040554b5f85ee 0xc1c4c94b618822 0x2d962c385c696c7 0x2d9e30e85350b4d)) (q (w 0x15f243dc63d10f5 0x18cc30b4b69847e 0x13225b6c48b16d7 0x11b430e4b6f893a) (w 0x2dce33d81a896e3 0x113419c833b11f5 0x23ee3e4833b067a 0xa925bac101052d))) (q (q (w 0x114c47d4b778592 0x2de616487dc91f7 0x1f1419e83391665 0x216c15c48fb91f6) (w 0x4c00d86e09667 0x247a5bdc7f3002e 0x20409a4b7d864a 0x2b44564b7f8922)) (q (w 0xad455b82b90626 0x22b60c082a2815b 0x22fc2c282710b81 0x9c40f74b818c3e) (w 0x105c2264b83835e 0x2e1e2f38380970b 0x11741d14b898a12 0xc7c32f4b8b878a)))))) (q (q (q (q (q (w 0xf40c54b8d863a 0x2e462768225171f 0x18e44324b9389de 0x141411f81a0972b) (w 0xf041c54b978a02 0x2e6629e84030c16 0x194a5cdc8bf0c39 0x15325cec0c5019a)) (q (w 0x250a5cfc16905ee 0x11fc5aa4943816e 0xbfc56c820e96ab 0xada56cc3270646) (w 0x2e8e0768ba190b6 0x185c11682e5041d 0x194c5c54ba58c36 0x183c14b860d004e))) (q (q (w 0x1e5c14b4ba7852a 0x2ea617d860e8f2f 0x19bc0788a0502ed 0x2eae34586870c9e) (w 0xbec14a821b0c21 0xae4026844c975b 0x5645af4baf81e2 0x3e436b4bb182aa)) (q (w 0x54c484871e9767 0xdb42824bb58ec6 0x13825dbc15b02ae 0x25cc3af4bb98a6e) (w 0x11b44c34bbb8ed2 0x143c28b8bba977b 0x56c0ab8a350e82 0x2efe06e89c29777)))) (q (q (q (w 0x1d7c5db85eb0ead 0x14dc3a087690a22 0x2eec3ad8a35141e 0x2ede2f28772941f) (w 0x5545724a0f941e 0x2eec5db4bc182b6 0x1d4c447871e976f 0xb24507876f1782)) (q (w 0x28d43a08bb70eb6 0x5fc01781ec8eb7 0x1d6c05b82c51766 0x2ed415142c58592) (w 0x9240f44a0f8592 0x1d6c50781ab058e 0xb1a3adc2c50592 0x1b5a507c1ab064e))) (q (q (w 0xb1c17581b10172 0x5ec507820f0646 0xb143ad80390542 0xe6164876302a6) (w 0x2eca0a9c98d0879 0x6ac19382c701ea 0xa94153817f176a 0x10a201cc0390592)) (q (w 0x112a162c41716e2 0x28d43a042eb90da 0x178c3b940398072 0x1b5e0ac8157114a) (w 0x1b5c15c80ed0ead 0xe43a4815902ae 0x1b5e0c389228073 0xe2a3a0c1c505a9))))) (q (q (q (q (w 0x1274317475b8786 0xf3c1b047638ad2 0x5640ab8b4890db 0x56c0ab8972931b) (w 0x56e2a4860c82af 0x25ce28483ef1711 0x1d1251ac8a70af9 0x1d7a5a4c0391762)) (q (w 0x239c3a2415782ae 0xbb4449475f8072 0xf54117856296e3 0x2ece249861a9763) (w 0xbb430d84990e3d 0x46e08d80bc976b 0x13425dbc26f12c1 0x17f42eb4bbb87e2))) (q (q (w 0x1da42f481569783 0x26343a48bb50c7a 0x2d243b7875f0ea6 0x1d140ac8155052a) (w 0xef42d341578072 0x1d225dac3c50ed3 0x55c3b9898d0bca 0x2fc441871e82af)) (q (w 0x1d26209897a8e3f 0x172201ec03d06c1 0x26da3b9c555081a 0x114c3a9498d88a6) (w 0x1d5c01c874511ce 0x2d243b7415782ae 0x56438f82988eaf 0xe43a2815702aa)))) (q (q (q (w 0xe63ab875f0ea6 0x1aba0aac33f09a9 0xcfc3594157867e 0x135619f86b482b3) (w 0x270a357c3d5169d 0xf243d646b38592 0x1ad63188b628793 0x2e2a38fc5111705)) (q (w 0x11c451b47458a52 0x1d5e05b8a988ea7 0x2e7a3afc52913dd 0x12841f6476f8432) (w 0x1eb62888b8087db 0x28ea473c3bd14cd 0x11c453949ef877a 0xfb620083ec946f))) (q (q (w 0xc1c51dc4990c35 0x29ce1ea856294cf 0xa6254ccbb10275 0x18dc58a4b4982e6) (w 0x121e2438880969f 0x187a440c41711bd 0x15a44714b81879e 0x2e0e076895491c7)) (q (w 0x11325c5c3cd0079 0x2e7e1b6841f01ce 0x140a5d8c4590995 0x8e411b88bb9176) (w 0x2f0e1b68500846f 0x27341c54bc589a6 0x2f260768108978f 0x187a52fc81114bd))))))) (q (q (q (q (q (q (w 0x10aa5e5c557060a 0x1140d04bcd8ba2 0x2f46073844a979f 0x112407383731155) (w 0x1292455c039108e 0x20cc5e9c6990d9e 0x14e426f4bd58fce 0x2f662e8834917af)) (q (w 0x2f6e07782890571 0x2f7623888f10851 0x10a4307802914f1 0xe4253cc0390856) (w 0x84c0bc4bdf87ba 0x2f8e336817897c3 0x32406580c31445 0x7440e781090426))) (q (q (w 0x2cca511c03900e2 0xd8c21e4be581da 0x162c1bf806097cf 0x22d44c0425984b2) (w 0x6c37f48b58a6e 0x2fa638a80170026 0x27625ddcbbb0995 0x14f4215842f069e)) (q (w 0x18725f5c0390c12 0x12442664bed8926 0x8fc2d24bef881a 0x173456f4bf1846a) (w 0x257e229895e95bf 0x197a5f9c2f90c1d 0x139427083c30a76 0x127c3134bf58072)))) (q (q (q (w 0x21543144bf78bfa 0x2fee1aa842c97f3 0xe424f84a10cbd 0x2136141884c97fb) (w 0x2ffe20784090025 0x25aa476c03911d9 0xe43d7496b8072 0x277e01c89de8f5f)) (q (w 0x190a3f2c0390fc9 0xe400546438072 0x191e01c86468017 0x194a4ecc03913b1) (w 0xe432446538072 0x193e01c864e8c93 0x1a32345c0390d15 0xe4343468d8072))) (q (q (w 0x193601c864c8d0f 0x7f2341c0390d05 0xe442841fd8072 0x290e01c8a4290a3) (w 0x197a32ec0390cb9 0xe453d465f8072 0x11e601c847894f7 0x2782067c039019d)) (q (w 0xe455d49e18072 0x2bc601c8af09577 0x2b2570c03915c1 0xe45c640ad8072) (w 0x1e5e01c8796971b 0x2e725d3c039174d 0xe45d54b9d8072 0x197c1a484de8073))))) (q (q (q (q (w 0x15c42bb881e9757 0x193c33f81a49803 0x301634d86c89807 0x682603c64f0d15) (w 0x1412604c64f0cfe 0x193c3394c0b86e2 0x17643e14c0d82ee 0x682608c5df181f)) (q (w 0x18b2609c6870cf6 0x176c4124c158942 0x194c1d14c178bb2 0xae42e985029833) (w 0x2e061e68b809837 0x1cb260ec1690531 0x8b409d4c1f8196 0x57c47b4c21845e))) (q (q (w 0x11d2611c50911ef 0x3032612c6970d8a 0x309e14a8297004e 0x15c431383dd0b3d) (w 0x12841b484489853 0xc860fe83209857 0xa8a616c16f0529 0x8e42bd4c2f8592)) (q (w 0x30ce1a38c189863 0x10f25dfc2c9177d 0x17dc4294c3581ba 0x1d4c4ec842c986f) (w 0xada61cc7d50a4e 0x186261dc28101da 0xf42774c3d8a62 0xf629883ab09da)))) (q (q (q (w 0x74a61fc0550701 0x30f44184c4182d2 0x31160cc88bc9887 0x259a623c56b158d) (w 0x14c40e9839302c2 0x1eec2f58a809893 0x7441c7819906da 0xed61da83b10756)) (q (w 0x2c92625c0cb0211 0x148c01e4c4d8a66 0x13ba627c81109ee 0x185a628c5310a46) (w 0x14fc32f4c538916 0x315e2e98bc298ab 0x2f9262cc5d91069 0x6640e84be58332))) (q (q (w 0x1ac4026864898b7 0x317e1b6838a98bb 0x1cda630c3670a11 0x20a2631c831164e) (w 0x185a632c831158e 0x2e3c2764c678a62 0x2e3e298820309de 0xaa2634c0ef0895)) (q (w 0x2e12635c33505da 0x12343f98c6d81da 0x252c24e84c90e6e 0x17a42f387bb1006) (w 0x20d431e883106ce 0x14c420985bf0c6e 0x80c13e827f0a66 0x12741744c6f8412)))))) (q (q (q (q (q (w 0x6f44a5805d00b2 0x20c428485e90f76 0x16fc31b88350c7a 0x9fc29985310826) (w 0x176104820304fa 0x6f602f805b05d1 0x8242f485e70702 0x17463784c30762)) (q (w 0x14cc20985bf0c6e 0x80c13e827f0a62 0xbdc621405d8412 0x1c43c4427d85da) (w 0xc6405f8c6a9887 0x1e8c4ec8835085a 0x5a41ed88e70bc2 0xe4c0cb816102d6))) (q (q (w 0x310c0e881d3071e 0x1eec12e87d50a4e 0x20441a687890bd2 0x80c13f805d0a16) (w 0x178441a4c438412 0x1eec12e8a8d18d7 0x12342664c6f8bd2 0xc64422849d18e3)) (q (w 0x20c439b85e1106a 0x1fcc63782ed187a 0x16ec2f487bb1886 0x80c13f805d0b72) (w 0x21c4277405d8412 0x14c410682091022 0x20d448c8a8c9887 0x9740eb81d50bc2)))) (q (q (q (w 0x27d457a41d780ba 0x2e22637c0ed1233 0x75c28485e1037a 0xab41d882090a66) (w 0x2e265f6873683af 0xbb4639c2f71062 0x31d612e8531066a 0x1e8a635c31918d5)) (q (w 0x75e63581d718ea 0x7741518c730f45 0x75c0f1833505da 0x31ac02e825d0a62) (w 0x31ce2f487ba83af 0xc6443741d783ae 0x17a43dd85e1106a 0x75c24e837d1006))) (q (q (w 0x864341486f86ce 0x17f40d28bf50cf2 0x1242b885730b96 0x2a34529862d10e6) (w 0x149c18c892710ae 0x71427b825d0faa 0x143c40881d7093a 0x17602e85111052)) (q (w 0xec61d8886f170d 0x14242f0805d1069 0x1762f487bb0a66 0x6442f0891d1069) (w 0x12742f487bb00ba 0x186202ec3b103ae 0xbb4418861d097e 0x9742988335108a))))) (q (q (q (q (w 0xbd461641d7893a 0x8ec25fcc130763 0x28f452981d71022 0x76c3d184ef0a0a) (w 0x174407182c70592 0x149c224844f0baa 0xab424e81c50a62 0x2a2402e881d06da)) (q (w 0x200c2f6836d0892 0x188402e881d0bde 0xc640eb41db893a 0x75e0ed85eb0f76) (w 0x87455e8ab70cbd 0x173c2e585fd077e 0x214c4d485a514da 0x9743ea85270ad6))) (q (q (w 0x76e18c805d103a 0x17b6414827b0e29 0x76e12e8a8d03b6 0x21be42985cb1785) (w 0x9ec4148a898ad6 0x2e1e02e881d0e2a 0x76c3dd85eb1006 0x15ac1b6895c97eb)) (q (w 0x31d602e881d185b 0xa6c00f821b0f2d 0x23408887a30d3e 0xb1c0a8814d0592) (w 0x31d407180eb0202 0x1cdc13d88291352 0x9743ea85270e2a 0xc4418d805d103a)))) (q (q (q (w 0x17ac4018bf5065e 0x75e0eb81db0f76 0x173415c84ff15e9 0x14dc4c085a10b9e) (w 0x18bc41486331062 0x3b438a84b704f6 0x17440e825d0a66 0x1eec621832f0622)) (q (w 0x20d42f188030bca 0x9ec6324bf583ae 0x1c5439b84ff17da 0xbb463780ed0576) (w 0x14c46218bf5066a 0x200c02e881d04ba 0x20d42f287bb0bc6 0xbdc6314bf583ae))) (q (q (w 0x1292631c53105da 0x112c2eb837308ca 0x67c324841f089a 0x1a1c26987d50572) (w 0x319629386830d9e 0x319407882b30159 0xa5c189816f02e6 0x1f542938335052a)) (q (w 0x20741408ab704ba 0x3143244c6580ba 0x2ebc42f84290052 0x1fcc30e841708da) (w 0xbbc63186871062 0x319417682f505ee 0x2adc3ea85310a4e 0x319602e881d0502))))))))) (q (q (q (q (q (q (q (q (w 0x318c41882c50fe5 0xd1414a82ed05ee 0x204427784ed02c2 0x2fd43d1828118ca) (w 0x178c2f288030f76 0x75e29881d7106a 0x197a162c293085d 0x111c15d4bf5862e)) (q (w 0x31de071899898cb 0x31e610c821d09c1 0xc6463dc5e31069 0x31fe2ec882c98fb) (w 0x177c4164c8183ae 0x2bd43dd4c8383ae 0x200c20b836d1906 0x20b422b84550fe6))) (q (q (w 0x320e02e881d03ae 0x20c2642c84b1085 0x18fc31d8829186e 0x321e02e881d0bea) (w 0x11b417b8c671061 0x17c4401885f151a 0x17c6065825d0bba 0x18ec4148c471061)) (q (w 0xb3c2f887a2988f 0x177440145f1990e 0x1e8c6318a8c990f 0x311a644c7bb04ba) (w 0xb3c62185f50c7e 0xc642f887f31912 0x207412e85df0f76 0x320441a8c8300ba)))) (q (q (q (w 0x277a0ebc1d7105a 0x2af22f8c283050a 0x1af4408840509a6 0xd141dd864909ea) (w 0xe3c0cd81610056 0x2e7c46d81d103a6 0x9743ea853100e2 0x1af602e881d06da)) (q (w 0x316c416c5eb0f75 0x17440e825d00e2 0x310c35e88029887 0x824101827f0b2a) (w 0x22920ebc1d70f12 0x25b235ec1991466 0x1a1a4b6c37501e2 0x11bc3054c438cde))) (q (q (w 0xec1534c478bf2 0x1cda640c53109e6 0xd841538c8381b6 0x14c41d584f31902) (w 0xdb459787d89913 0x13cc40187bb068a 0x207429885e30bca 0x2cbe3d182f700ba)) (q (w 0x7740f1851d1912 0x16e4319827f1062 0x17410482030c6a 0x17943dd451d83ae) (w 0x322e17b87d91913 0xd1421a84331641 0x1e8c64084f306c2 0x14c41d580bf1916))))) (q (q (q (q (w 0x200c02e881d06da 0xa9c59743ab8bc6 0x124c39b43ab8756 0x2c8629884358c2e) (w 0x78c59083ab1061 0xeae28e81d703ba 0x9740388c5b1911 0x2c92590c05d103a)) (q (w 0x32062998b2f8622 0x28ce0cc8a330569 0xeac590cb210f11 0x17bc02e85208757) (w 0x323615187a29917 0x97419a82ed05ee 0x322c0f181dd1902 0x7761d5851d03ae))) (q (q (w 0x14c419a82ed0c31 0x20c428e8c8104ba 0x1eea0eecc7f03ba 0x20443c485df13ee) (w 0x80c13f836d0a2a 0x17440e81d70412 0x2f1440843ab990e 0x146c414856b0a32)) (q (w 0x77441a81d70756 0xeae643805d103a 0x14760ee81db1069 0xbb43d181610545) (w 0x9745468c45039a 0x6640ee88350632 0x17440e851d0f12 0x14740f182d48a3b)))) (q (q (q (w 0x14761d581d7055a 0x20b24fbc07103a5 0x5844fb451d8a3a 0x2e1c151878918ff) (w 0xb1c188833505da 0x200c0ee883504ba 0x9ec2904c8b8a3a 0x1c5463a8aef1052)) (q (w 0x3e407a869f0e6e 0x20d41d581d700ba 0x38c28e880303ba 0x11642674aef9916) (w 0x75c13f85bb0b72 0xeac10482030a3a 0x323e24e88429917 0x200c02e881d1916))) (q (q (w 0x323c6384c8b8a3a 0x16ec02e881d1916 0x75c13f85b90e6e 0x824101851d1006) (w 0xd1403883b48b77 0x1fcc24680db087a 0x207412e85bb082e 0x1474401878900ba)) (q (w 0x75c57781e30e6e 0x10f41af8810876b 0x1fcc0b480bf091a 0x175420b8295052e) (w 0x3e407a8c770d3e 0x9ec3c482d7058e 0x9f419a83110e2a 0x17440e87a304ba)))))) (q (q (q (q (q (w 0x1cdc1d5851d1006 0x9f61da81d70b72 0x2e1c63a83111589 0x9f4414827f03c6) (w 0x20d40eb82090406 0x75e28e880303ba 0x207413ec36d18dd 0xc6402e851d1006)) (q (w 0x77441a81d70f76 0x1af4632892683af 0x6fa0eec1990632 0x75427743ab8bd6) (w 0x17940df81d583b2 0x14c410489b31022 0x17440e81d70322 0x75c29881d4876b))) (q (q (w 0x178c1da880283ab 0x58415e8c8c876b 0x1640a882ed18c6 0x7040df8335039a) (w 0x38c24e86250f12 0x17444cc844903aa 0x26cc28285071022 0x64412e820906da)) (q (w 0x20741da883503ae 0x76c3dd41bf80ba 0x75c10483ab0bd6 0x200c02e83b5106a) (w 0x256c3c441bf837e 0xaf634686f483b7 0x20421d5c4430bad 0x15ac2f641d583aa)))) (q (q (q (w 0x75c0c881d5134a 0x76a0eac05d103a 0x75412e81d70322 0x76e2f1880283ab) (w 0x75c0c889b106da 0x75441a805d103a 0x20440df803c80bb 0x764590403d80ba)) (q (w 0x75c0ea8835007a 0x1762b7865e807b 0x16920dfc0ed1335 0x10d441841d58706) (w 0xc6462c41d78a62 0x176461b883483b3 0x75c0ec85db103a 0x14cc01e85c11052))) (q (q (w 0x75e2ef87bb0a62 0x75a0ecc5f70c19 0x18d40eb43b58c76 0x1476327867e886b) (w 0x214c41445b9972e 0x20743dd83190c7e 0x20d42fb85db0bbe 0xed441881d7086a)) (q (w 0xed62b58bc483af 0x20742ec8835190e 0x20a428c88110a26 0xf4a21ac1d70a36) (w 0x10d43c445138196 0x16ee2098714886b 0x20a429985ed8b8a 0x20a431f803d0a62))))) (q (q (q (q (w 0x14ec29c865e958b 0x75c2ed851e95df 0x2b142ca8435038a 0x200c1b689708a3f) (w 0x2b142ef85dd0f76 0x75c286881d086a 0x75e2ec88350a3e 0x10d626981691771)) (q (w 0x30ea28fc34d0859 0x30455d49718622 0xbb414b4ac5818e 0xbcc17d89de9643) (w 0xa6414a801f0182 0x80c0b0818b039e 0x1e8c3c487d50a4e 0x2ee61418294970f))) (q (q (w 0x316632986a706b1 0x14c429985bb0b85 0xd341e94c63807a 0x114c2644c658196) (w 0x41c3cb4c758962 0xe442bc806d00ce 0x31d4401836d178a 0x261c23687d50a4e)) (q (w 0x1fcc2fb860d0a8a 0x210a63bc2f718ca 0x3094401845d08be 0x1fcc63b8abd18ea) (w 0xbdc4c3846d18ca 0x134c55687d50a4e 0x321e2468c7498ef 0x19c083836b1871)))) (q (q (q (w 0xd341c9838b00da 0x200c1b68bc69873 0x1fcc24680db190e 0x30e63d187371872) (w 0x2a0a645c67302e9 0x32461a68c8d88de 0xdb420e849f0891 0x1fcc64388031927)) (q (w 0x101435d86991922 0x31dc61c8abd0e6e 0x207440884d3155a 0x318c2db85110a2e) (w 0x18dc41a87d50a4e 0x193437145b79052 0xa5c142865c9873 0x32c1a7884f0212))) (q (q (w 0xdb44018c870fe6 0x1f5446d839306e2 0x277c282465d80e2 0xd3c0b185d3050a) (w 0x213414d82970706 0x1f5429380cb0a26 0xa0c13289de98c7 0x2e1c0e781d3003e)) (q (w 0xd1427981610316 0x200c1b68b9f071e 0x197463187f3190e 0x149c101828d05ee) (w 0x1e2403887d50a62 0x58427f81ce8407 0xd1419884f31376 0x14c446d83931892))))))) (q (q (q (q (q (q (w 0x323434c465d80e2 0xe0c1b584050d76 0x29d25c3c7d50a4e 0x261c306857708de) (w 0xcc413283331376 0xd14279816103a6 0x149c51b8b87071e 0x135c2fb87d50a62)) (q (w 0x31264e6838e970f 0x1234643880306da 0x19745c387f301b6 0x148439b82030f46) (w 0x170c03881d709ee 0xf441a87890b76 0x80e29885331052 0x19760b2826503a5))) (q (q (w 0x31d44228bfd1005 0x1fcc1418331144e 0xa540e98a4d08da 0xbdc0b4898718ca) (w 0x19742fb87d50a4e 0x123421e4b8780e2 0x280c1a287f301b6 0x1e8c39b80710726)) (q (w 0x20742858811170e 0x14c4299803d0b86 0x10125c3c8290b76 0x31de1ed8c63945a) (w 0x149c1a68c9111d2 0x127c5164c958faa 0x1f5429388ed080a 0xf7c1ee8626945b)))) (q (q (q (w 0x1fcc6438803145a 0x1cdc5c389ef192a 0x207428588110cba 0x1c42dd85c30406) (w 0x20d42fb85b70f12 0xf429885330c6e 0x3d449e42039052 0x16ee06181088b6f)) (q (w 0x24f60b5835709c9 0x28b60cd83751361 0x14c429982030bd9 0x20a2101c829007a) (w 0x17b410188310c7a 0x20a401e85310a66 0x14ce18a8a6c8407 0x17b61ed8adf0891))) (q (q (w 0x2e3c414c30717d9 0x14c44144adf8a62 0xbb45468c729053 0x204456f8bed0a46) (w 0x74c41487a302d2 0x1654298873700e2 0x80c3c4826b03ae 0x197c22e884495bf)) (q (w 0xbc4197857313de 0x16842d38c290c16 0x1f5429385371302 0x31ca5c3c5f711aa) (w 0x179c4014b8f9296 0x189419a82f117fa 0x169c2d2853d0ae6 0x235413587d50a4e))))) (q (q (q (q (w 0x26ea639c2030bee 0x182c1978c958b2e 0xffc266846d130e 0x17dc5c7849d18e6) (w 0x31c46274b8f8406 0x258c2d2849d07fe 0x2e1c5c7881d0ad6 0x9ac0eb85950e6e)) (q (w 0x19042fb82030f12 0x18842ca8adf1062 0x197a56fc1d70406 0x15c42d24b8795e6) (w 0x1c41c94b8f87ba 0x1cdc41487a2989f 0x325e11d81d098e7 0x326634381970c91))) (q (q (w 0xcd264dc26b0b4d 0x31341888c9d84d6 0x80c3198c3d05da 0x30f656f88350f12) (w 0x1eec626c0ed108d 0x327e2f185e51006 0x17843dd8be51039 0xaa20edc1db0bca)) (q (w 0x3142650c0db18fe 0x17843dd881d153a 0x16543c481d70bca 0x2b7c41a85371022) (w 0x9ac1018c3d1062 0x20d254ec2030f12 0x76e3c48adf03b6 0x1a1a628cca10f11)))) (q (q (q (w 0xae432485cf11aa 0x664035806517b6 0x20741898c5b01da 0x17942f088030f76) (w 0x1f5429382430bc6 0x1e242d08adf106a 0x80c61e8831153a 0x17e422e860a9943)) (q (w 0x1a6451b87f29947 0x12943d186cf18a2 0xcd417682f70e6e 0x328c56f87d50a4e) (w 0x2a742d083e70b4e 0x76c1018c3d1062 0x1e24101826b1942 0x211c080885e83b7))) (q (q (w 0x39c07586528f13 0x17ec179860c953b 0x30f62f4881c95bf 0x80c2d28c518ad6) (w 0x17f44b18c3c9943 0x5b414d4ca58406 0x149c32f8ae1018e 0x32842f684030faa)) (q (w 0xcbc39b88290f46 0x329418a831b0406 0x31ca2f6c3190f76 0x18cc6404ca585ea) (w 0x17b62f688351903 0x2e8c3168c510f75 0x327c3f94c518406 0x314441a863318a6)))))) (q (q (q (q (q (w 0x319a2f6c5310bda 0x17b44184c518916 0x20b663e882c8bdb 0x14c419a82ed1711) (w 0x319e2b986869713 0x2e22653c2ed0c3d 0x20c42f68803105a 0x3ac60985028bdb)) (q (w 0x15ac4b182eb0b96 0x149c18a8b89987a 0xab40ed81c50406 0x20d418c87bb1953) (w 0x294c5c44c819902 0x1eec0e282030a4e 0x1fca5c4c1db1746 0x20d43198c9f18a2))) (q (q (w 0x9a41318c811712 0x20725c4c8310406 0x80c316856b0bce 0x32062f188350662) (w 0x200a64fc2150cbd 0x17b62f68b891902 0xc6c3dd88d51951 0x2e26101894b0bee)) (q (w 0x17b45c485e51069 0x168429e865e9713 0x235440e84ff06e6 0x112c2e6841d18d6) (w 0xc4c5998317089e 0x149c5c487bb01da 0x2e262f682030faa 0x2e22640c0210c91)))) (q (q (q (w 0x322441a4b898662 0x17b45c488451746 0x2e242f588029713 0x2e2463e88029913) (w 0x284a644cc890f76 0x13ca654c4d3069a 0xcd2655c81110e2 0x31ea656c2f904d2)) (q (w 0x2e2440185ed108a 0x85c2cf45ed9912 0x32c6394b898b4a 0x1a6c36484769913) (w 0x1f5429384a1195f 0x225442f83c10bda 0x179441a849f1912 0x1922658c5ed1062))) (q (q (w 0x31c2268cb386de 0xa6c2ea82850202 0x1ac432f821b052a 0x168441483bf0f46) (w 0x149c19887370b4a 0x187417682030faa 0xc6c18a848b0a62 0x20d424f84a10c4a)) (q (w 0xb8a65ac5ed0bca 0x32de2ff8283021a 0x149c34d865f0cce 0xdbc1c84cb98faa) (w 0x32dc3434cbb8806 0x32e465d86490cca 0x149c06381070182 0x127c25082030faa))))) (q (q (q (q (w 0x14c430e82ed0bda 0x1cdc41487a30916 0x173c4298c3c996f 0x20a43d18cb7052e) (w 0xcd413482630e6e 0x122c30e82ed196a 0x179441a8cb10fe6 0x32c641882030a62)) (q (w 0x2e145e483851129 0x1eec07688311912 0x30ec6394cb59962 0x314431988350632) (w 0x32c43dd8cb50fe6 0xccc2894c519062 0xef41e283c10b4e 0x9a4131868a98e7))) (q (q (w 0x1a5c2b88b8f14da 0x31cc23b86c50d96 0x2bcc10187d50a4e 0x20a43d18c890bda) (w 0x197a5c7c8310e6e 0x15cc2b88ca10776 0x18a4652833305de 0x10bc2ea85cd052e)) (q (w 0x20a43d18b8f0856 0x80c3ea85270e6e 0x20b464485ed15e6 0x200c41885e3106a) (w 0x290c218482d98a2 0xac65282ef0ae2 0x245c14b86290092 0x17343d182b5056e)))) (q (q (q (w 0x10ac21788290baa 0xc644f98b8f0e6e 0x322410187d50a4e 0x314440185e3106a) (w 0x20a641687bb1062 0x34c34f80731551 0xf439b87150256 0x1874548843903b6)) (q (w 0x20a43f9848b08a6 0x20c42988c511006 0x11c022892c807b 0xdd461e469f81da) (w 0x30c0648b850ca6 0x2ec238ac7d50202 0xe8c38a885f08da 0x17dc250849f17ba))) (q (q (w 0x149c2f288350c82 0x17b424e85950faa 0x75c101803d0c02 0x75e4018417084a) (w 0x127c5ee8c5d0575 0x1f5429385f70632 0xf840768417007a 0x1c5606480c30bda)) (q (w 0x20a63ea852717a5 0x2a0c29b83451955 0x834104845d1946 0xf42f681db0a62) (w 0x173c5d745318406 0x20a43678bdd0c8e 0xf43ea8715094a 0x17b420b8af507c2)))))))) (q (q (q (q (q (q (q (w 0x1c5629880c90186 0x2d4170c2e1021d 0x19ac32989f30512 0x11c434f80250746) (w 0x1c5444a885f1792 0x1eec0768af507c2 0x17b43ea852703ae 0x200c01e8531082e)) (q (w 0x58445a45318f46 0x2de415382ed1022 0xf40ed82c916ee 0x1a0c33c47158406) (w 0x20b60d282871023 0xaec15b8573009a 0x23546378c371376 0x71429385f70632))) (q (q (w 0x20c6101803d03b6 0x31bc521c3310b49 0x2e3e1ee83e107ce 0xcbc19887690c21) (w 0x320c38a4c3d8a7a 0xbb443882a88e2b 0x1174651860f0a6e 0x76c10682090bf2)) (q (w 0x76e101803d0bda 0x183430583330ed1 0x20a429e8c3d10aa 0x2e3c39b80db03b6) (w 0x1eec07685ed1062 0x76e101803d0e2a 0x20741f083e712b9 0x1fca104cc6b1052)))) (q (q (q (w 0x200c29887a303b6 0x183429e8c2483b7 0x17dc250849f130e 0x149c0eb85e5106a) (w 0x80c40185ed0faa 0x75e0ed803d05ee 0x8240cf85f9174d 0x31ac61e80c1103a)) (q (w 0x20c45c787d90572 0x1eec14080ed1876 0x1f5429382f703ae 0x80c01e88030bda) (w 0xef42cf41d783b6 0x31ea0edc53d0c16 0x31f42f3881d186e 0x80c01e85eb0f76))) (q (q (w 0x20440d2403d83ae 0xc6c18a868a83af 0x8264ba88528407 0x214a106c41717b9) (w 0x1eba293c191134e 0xe8a298c29b02c6 0x64415d45ed87c6 0x1cde2e585028e2b)) (q (w 0x1da619a81c71179 0x140a3d1c19f12d9 0xd823ddc23b0486 0x16c0a547d58066) (w 0x194075810880b7 0x200e02681d08fe7 0x20761f383dd0b49 0x211c414c3e10899))))) (q (q (q (q (w 0x194c1ba844c9063 0x10c5c24835953a 0x21c60cd837503a2 0x1a5416f82dd0669) (w 0x10a43a284de85bf 0xf8423286b106a6 0x105c0808847089a 0x192416f85d70a5e)) (q (w 0x32420b88350c9e 0xb7e26988710186 0xb7c438c1011639 0x25b631e889e85bf) (w 0x25d61a98a550851 0x1c9c4d3c5e50e7d 0x7ec34485d6971f 0xf8c2be41fb8a5e))) (q (q (w 0x29040e389a51362 0x28fc37586f50a96 0x14d4183861e8d13 0x2afc39487e308da) (w 0x127c5294a3f9452 0x15dc3458c3d8746 0x29040e389a50a56 0x193c37586890a96)) (q (w 0x28b412f8265106a 0x1f8c31e8a3e8a97 0x25d406180c90a96 0x2692344c41709a6) (w 0x1ac445581c707ce 0x28e4213846f09ca 0x97c13284170d16 0x324324864f09a6)))) (q (q (q (w 0x105c00581fb0186 0x22ae26980c30192 0xcec19c8a931361 0x28b44ba86891156) (w 0x1a26146841709a6 0x11bc35881011061 0x193c324868b1472 0x20c606180c9082e)) (q (w 0x25da455c4610bad 0x12d45684a3f87c6 0xc1c2438bb11112 0x11da549c03d0c7a) (w 0x112454e8af30d9a 0x10b41e08339089a 0x11da568c4170856 0x105c28f439d873a))) (q (q (w 0x317625b8b4e98a3 0x1a2414682df18a1 0x152a344cc510b2a 0x97c41387db1062) (w 0x1a2416f826b04ca 0x105c2698a2d12ea 0x314406180c9051a 0x1134032880285bf)) (q (w 0x13222a5ca9d0ca6 0x11b457b849d11f6 0x1a2619d8a290892 0x12dc19486370c5d) (w 0x30c453648038b02 0x7ea635c2030942 0x172c31441fb8a5a 0x1bd41d18c3112ea)))))) (q (q (q (q (q (w 0x174c4ba869898e7 0x17fc2bd82e30dda 0x19ac346810d14da 0x17e4307497598e6) (w 0x2f4a63dc46f18e7 0x1b04202497592ea 0x23a41b783690ca6 0x324501834d11ce)) (q (w 0x105c34485950186 0x1b0608088468d13 0x239c535845d08f1 0x280c1a688df06de) (w 0x11e61f080c9082e 0x31f620b8101089a 0xe8a641cc510d82 0x152c1a68c9114d6))) (q (q (w 0x1d4c06180c9082e 0xccc63d89749913 0x99412f88270662 0x11341f08c8904d6) (w 0x105c64187530202 0xb7c34486c10186 0xb7e628887118a2 0x1a26183849313a9)) (q (w 0xda4360cc910745 0x1e1c3bd84170892 0x1e1c3bd86c092eb 0x1d4c4ba844717be) (w 0x40c54e86890f1e 0x1c8c3bd80bf09ae 0x25d616f8c510192 0x1832360c6530d81)))) (q (q (q (w 0xdbc3604bdf8a8a 0xf84344878f0ea6 0x105c4ba8847089a 0x30c06480bf09ae) (w 0x314439187870ef6 0x29ac36042df85be 0x280c1a6847911ce 0x11e606180c907c2)) (q (w 0x19415d833103a1 0x2be46288479032e 0x3b4423841715ea 0x1d4c344878e88f3) (w 0x194c46f845d0746 0x2bd41f08af909ae 0x2fc0768847082e 0x314439180c30192))) (q (q (w 0xdbc16f84790f0e 0xb7e20b82df15ea 0x73c0e982350351 0x1b141f0869692eb) (w 0xf04579847715a2 0x2b4620b842b085a 0x2a7432980650211 0x113402681ce9907)) (q (w 0x11da032c0eb00ca 0x7d434a4c898d8a 0x11844ba85d702f2 0xda457086790ce6) (w 0x191c327815900e2 0x3ac07380ed153a 0x32861e084490676 0x20ec5b1c63d16c5))))) (q (q (q (q (w 0x32965c785e51032 0x1c9c3de86b50f85 0x1a1a35acca50f6a 0x74c11a867b04ca) (w 0x9401581cf12ea 0x3b45278a531942 0x7ec6504ca581d6 0x3ac07380ed0016)) (q (w 0xd3c650c4490676 0x17ec0ad4cab86da 0x11bc34b865f0dc6 0x1f042f2884082b7) (w 0x32d62fd860c9963 0xa342158cab0859 0x32ae42384170892 0x5e40e881f30351))) (q (q (w 0xdb40f9c97517c2 0x191c32786790ce6 0xa3465580c90206 0x3ac07380ed05be) (w 0x105c224833b108e 0x11241b68ca09957 0x236c1ee83a29943 0xce454e800b03f6)) (q (w 0x32de22380e701da 0x1ad42508a2b0d2d 0x11dc362826b0662 0x56c6444a2b8c02) (w 0x2c4171415b8d2e 0x152437186610c9a 0x32c42e985cb0c1a 0x56c1f384a10a02)))) (q (q (q (w 0x9ac1328331142a 0x8d42238a2b0666 0x74c0e780ed0672 0xf0465b80250056) (w 0xb7c2168af30fe6 0x32ac20b842b051a 0x32d435a8cb08cc3 0x9ac13285490d06)) (q (w 0x7ec34c84a10666 0x25d433c867d0d6e 0x39c07683390cc2 0xac0e981cf046a) (w 0x10ac1e08cb7004a 0xb7c6558af30fe6 0x255420b842d051a 0x19235ac1010cc3))) (q (q (w 0x19d42a5865317c2 0x2c0bc80648d6f 0x7de0fb81fb0ce2 0xe8c0fdc3bd189d) (w 0x30c58e86b703ee 0xf8414682df0192 0x117420b86b5089a 0x7de33084271956)) (q (w 0x19c6330842703f5 0xe8c297852b166d 0x11341f084a50ce2 0x1ad458e86b70db2) (w 0xb7c33080c90186 0x32ac22e8417051a 0x19cc0f941f783ee 0xdbc323864f0cf2))))))) (q (q (q (q (q (q (w 0xe8a0f9c07106da 0x7cc2264671868e 0x105c06480c3163a 0x2fe4295867083e7) (w 0xf8458e849f0632 0x74a338c417089a 0x175c1438a7b1586 0xdb41b781590c9e)) (q (w 0x12941d0846500e2 0x7cc15682d50ce2 0x11341f080bf0bde 0x2c7435b86d91956) (w 0x198406480c30d6a 0x7dc214828d05be 0x2f840e841f7882e 0x5644554661839e))) (q (q (w 0x1b3434a836d08ee 0x3b41e08a9d0c9e 0x105c1a780eb01ce 0x15ea35ac77b051a) (w 0xa2c46a85d709f2 0x2bc41d1865f0dda 0x25dc42283e30486 0x294c35a85f708de)) (q (w 0x1e1c3bd82df051a 0x1124215842d0782 0x3ac07380ed082e 0x1e42145c1f7108e) (w 0x1de414584f98bca 0xa2e0fb884701da 0x2a741d184a109f1 0x10b41e087870ef6)))) (q (q (q (w 0xa2c57984170856 0xd3c0fb80ed0ef2 0x422145c417085a 0xa2c35ac44d070a) (w 0x10b2145c417085a 0xa2a35ac4170d6a 0x127c27c49558202 0x1de41b786530746)) (q (w 0x13e61f087870ef6 0x24243c7823314f1 0x175c14382a5060e 0x194c0aa83a308ca) (w 0xb541b6836f0c9e 0x105c2f784f9055a 0xf843a187870ef6 0x13fc15d44f9807a))) (q (q (w 0x13e2561cbf91457 0x105c2268847068e 0x32405f82df084e 0x255414587230186) (w 0xdbc32944f983ee 0x1e1c3bd8af18746 0x2f8622e844d07c2 0x25c00b840907f9)) (q (w 0x167c36e820f0ad2 0x4540888113010e 0x2a4c09b813b0f16 0xc1c1548189030e) (w 0x11c41de83c50f1e 0x10a42368be10772 0x110421285ef09f2 0x2fc16f87830e86))))) (q (q (q (q (w 0xa2c39180c30192 0x11341b38847093a 0xf40fb841712aa 0xa2e25b8bb083ef) (w 0x29ec4ad823b0669 0x175c141828f0d16 0x1b3423b83a108c2 0x58c32781551906)) (q (w 0x191c33c836d12ea 0xcec07580e7070a 0x328407683c10892 0x105c423842d0856) (w 0x14a4297893085bf 0xb7c2378ae109f3 0x211c6288ca106d2 0x10b41e084490676))) (q (q (w 0x1eaa16fc4170856 0x2a4e3c989558bca 0x2a4c65284ff0c59 0x112419883330536) (w 0x10b4215884701da 0xac0e781d3082e 0x10b416f8357004a 0x7dc4238101082e)) (q (w 0x236c22c8b3485bf 0x1ad424e8441088e 0x105c215846d084a 0x31f25f0c2df0bde) (w 0x1a5263ec0cb0f2a 0x175c03286958c9e 0x10a451c84d909ba 0x105c22e84651946)))) (q (q (q (w 0x29ec63584a49907 0x1b4c376826504d6 0x1a6435688350a96 0xf8464183a30d36) (w 0x31f43a98101089a 0x1e54061841708f2 0x10a223cc0cb0f42 0x11e40f941fb83f6)) (q (w 0xe8a0f9c0cb0202 0x3b424f867103f6 0x7ee20b8af507c2 0x12742a5c4251761) (w 0x7cc0fd87ab0c66 0x11042f787a90926 0x11e435b87a11236 0x105c06180cb0f2a))) (q (q (w 0x17dc10683a283f7 0xb7a338c49f0942 0x7ce5f081f703e6 0xdbc53c81931445) (w 0x129422e84651472 0x7cc0768af507c2 0x1b643d081fb0ce2 0x1e5416f84790d6e)) (q (w 0x2f8406181f70196 0x12840ad41f3882e 0x99413583330f56 0x1e4c3d082d710d2) (w 0xb7c5e48af3000a 0x38c1ab842b0782 0x74c11a81910212 0x324216802b039e)))))) (q (q (q (q (q (w 0x1ac2f781f7082e 0xccc14d400583e6 0x10b401581d3000a 0x105c0f980c900d6) (w 0xbd40b7829a800b 0x18b423085ec82b7 0x7ce32782030c56 0xdb40fdc5e90f09)) (q (w 0x249216fc0ed0ef2 0xb7c2244461865e 0xb7e0028847082e 0xac14d82f708ed) (w 0xe8c34b8a9d0d8a 0x1de42f287910942 0x1e1c3bd86b501da 0x105c215842d0782))) (q (q (w 0x1ddc06582df15e6 0x147a0fbc1f7000a 0x11e620b82df8196 0x2ec22f6c2f917bd) (w 0x71c4d2469b8c6e 0x1ade1788cb4838f 0x288e1a783691831 0x7ca5efc26b13d1)) (q (w 0x2dcc34341f38ca6 0x29760108a5c96e7 0x2f86010802703a5 0x30663938633113d) (w 0x175a635cc630725 0x25d263ec52f0a5a 0xf8c2cf4c838cf2 0xbd414d4c8987b6)))) (q (q (q (w 0x74a652c1631943 0xf8c6574cab842e 0x32c6315862d0bfa 0x10c265ac5730c59) (w 0x10c60b4828102c6 0x18aa65bc08d00c1 0x168a65cc5ff05b6 0x168e13081d1047e)) (q (w 0x1ed465dc5e51031 0x1b141b48696997b 0x20ba65fc3c108ee 0x1a1a660ca1505ee) (w 0x1532661c26704c2 0x11bc3584cc5878a 0xbcc5dc4cc788e2 0xe761ca839c9773))) (q (q (w 0x1ef2664c5cf0c15 0x18cc4328ccb8bca 0x333e2a78ac8999b 0x288a668c0430721) (w 0x32ba669c34706de 0x2ed640e845d176a 0xe3a66ac0ef0169 0x209a66bc36f00d2)) (q (w 0x18f43de4cd997be 0x337628584ec99b7 0xe4a4f8c0ef13e1 0x156c0c540218042) (w 0x33861ee838a99bf 0x22fa107c03d041d 0xf448448bf807a 0x22be01e88ae9213))))) (q (q (q (q (w 0x22121fcc03d07f1 0xf417f4885807a 0x4e01e801285ff 0x6a00bc03d002d) (w 0xf4547401b807a 0x2a9e01e8aa6951f 0x2e9256cc03d15b1 0xf43d64ba5807a)) (q (w 0x2e6e01e8b9a8f5b 0x308a5ffc03d17fd 0xf447b4c23807a 0x23de14385d6807b) (w 0x5e2671c2af0bad 0x17843b04ce58436 0x23de2fd88f699cf 0xb1a674c0130e55))) (q (q (w 0xc5c3454ceb81f2 0x160e2800499db 0x33be11f823b1375 0x1be25c6cb8d17a5) (w 0x1ef2678c0130036 0x1b92679c705162e 0x5c37d4cf58036 0x184267bc0130036)) (q (w 0x32c2154cf98526 0x2eba67ec7ab19f7 0xf745084baf8502 0x284629b8ca317a6) (w 0x2e72670c3e119c1 0x5c6744cff975e 0x5741534ce98036 0x1d9e17687669a03)))) (q (q (w 0x340e009801b0db9 0xbfc585c32b1615 0x341e195820e9a0b 0x2e5a67fc41719fd) (w 0x1e401f4d09947a 0x343626e81769a17 0x343e3c98b5d0f81 0x834308832f10a9)) (w 0x344620b84290786 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66526292647977),(5,1805979735667294212),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,85771705958532),(16,43985028685829),(22,936845489248256133),(28,1182075622925584638699248678375628351238979588),(30,1040433780048076967),(45,999908529019207815),(46,18777597050402363529304283675741339692),(50,391858250309730311),(78,986372990856986758),(86,17614360195764021198591594200123359236),(88,155037179535383),(103,25389877416323669033009156),(139,999920078253432979),(141,102814404739219),(169,8117526740523471880228),(170,222108194734179),(171,218259904036963),(172,224307217989731),(173,55528894341140),(186,10773132750418941878276),(187,10773348923201055662084),(188,10773348927599370608644),(194,828761848849604741),(197,810742502202318980),(198,1026918033095172228),(199,1026919682631049348),(208,10846928735012546469894),(209,10847144912193109426215),(210,10847144907794660253702),(211,10847144912192706764806),(212,10847144912193109417990),(219,7010591510958125006983),(222,9371945897975350673543),(223,56630687998007),(224,1035923583082487942),(225,1035927981531652230),(227,4058747622506346389541),(234,508967235797688368),(235,262474118076930293647676858374),(236,69827377856572),(237,563017031214809165),(238,572013783363805225),(240,1049442079418425492),(249,172881056573557672137484684199246769995780),(251,92367097618517),(253,100616589066280),(254,1806001728584532012),(257,1819524075560099884),(260,4685981961960171290686),(262,563017029469773901),(263,102266259734690),(276,77380587588826831726772405),(283,463901001477644326),(286,30239925592079),(288,30240126828564),(293,62871780360216891752513671),(294,537330359618613449152261136518),(298,572025879736934494),(300,4888652519339961606468618897391751),(318,56630687809591),(325,9445881519998477451476),(350,1652879341253935148),(354,3394583752918373408805),(367,55531042127925),(368,155037179830299),(372,9371945888628964769934),(373,572017632124526614),(383,1139514621721690274),(400,38085074311363111413989420),(411,80273342496835),(416,887298196832829572),(417,896305396087570564),(428,11953940565911115702276),(432,116561924366468),(433,125358017388676),(434,125358554259588),(443,12027736550504854511622),(447,126458200178887),(448,117661570228358),(462,191323345494095),(465,15053020595190753755202),(467,923326993851793540),(469,4501446958981254275122),(470,932334193106534532),(472,55528894382125),(473,986377388634980484),(474,572019281996062807),(475,119860593524899),(484,118761551700173),(489,382843355748802580),(498,38387453479846891496267846),(501,140754468700221),(502,69826572378191),(507,1144045712428294318),(508,918843738142515350),(529,14647120165776485146642),(536,172881056005563541084963187352185109266436),(538,4612194981816908029993),(560,69825297096755),(572,55531176370229),(579,1153060607526084765),(605,140202498285725),(606,1491011),(607,17614319611137471145937248689284505606),(618,216060880781411),(636,8389484597),(649,46733808074805),(654,1328598175166021636),(655,55531042127892),(659,455617248347862556790955499559),(664,262463237818372264576912883718),(665,8523726907),(676,13429734148748914294828),(677,9445849980507434696789),(678,13429788191944442740780),(688,1135039063399366828),(689,1080994217999302828),(690,1135039063399170220),(691,1135037413527748780),(701,13503521126143398363182),(702,13503584177088541343790),(703,13503584176538181550126),(711,1144046262788341966),(712,1144046262788341934),(713,1144045712428351662),(721,4169450593401734242312),(731,117110270566547),(732,2089330846582459044890558647549956),(733,46730720731144),(758,68727664844845),(760,2150190453584401461496005454520324),(801,1751936540138848260),(802,6789217052029919117404),(803,1769950938648330244),(804,1787965337157812228),(805,68725651447861),(806,1751958533056086060),(807,1823994134176776196),(808,3318039),(809,1842008532686258180),(810,59380406575172),(812,3350799),(813,103366240927781),(814,55528357437448),(815,262470492037476332793191841836),(816,88255274414892394825711620),(817,3219739),(820,3318043),(821,3350811),(823,3252517),(824,1010197460063806521014512951362),(826,3350821),(827,3186983),(829,3252519),(830,3285287),(832,3350823),(833,1769972931565568044),(834,14646976032994075500562),(835,1783483730447679532),(836,9335079421529151479956),(837,1819512527466643500),(838,1842030525603495980),(840,3350833),(841,14499402080404399087634),(842,163425616602537183589726994436),(843,14352044320389790793794),(844,14499618272979467206722),(845,77078171670982740577796308),(846,999917878962077831),(847,47832446869511),(849,3252549),(850,3318085),(852,3285319),(854,14942340130748496445506),(855,138554573168781),(856,14610298737421724516418),(857,824258248953725061),(858,47834460241940),(859,8389492795),(862,572013782222954537),(863,3318097),(864,20771337619646878078534935480564236292),(865,3285359),(869,3318109),(874,3318111),(875,1139538264442970285),(877,80273342496875),(878,756685010740740136),(879,1026900988382969956),(880,954843394345042004),(882,1134987379439861884),(888,1143994578694602878),(889,1080944183911415920),(891,963850593599782998),(892,819735405523927094),(893,1035908187637710950),(895,80274013601924),(899,140202498285722),(900,54429382639636),(906,91813382119446),(911,8892371076208741654664),(917,810728206269186100),(923,67627347927078),(928,136351858475049),(930,15053034108739421585474),(932,1153054010255270033),(934,486444288650321940),(936,125907236061293),(937,68726255427661),(939,968391030020956309),(941,59928753053766),(943,307042076661112988414421516332),(945,1153061705090981983),(947,8449491595200794959964),(948,2287666511357753499685),(951,110016271317446433922424869),(953,9445872508951737245872),(958,454900949786730537),(964,51683221233749),(971,2150098844208105591415719610859524),(977,56630687752199),(982,5192923329041194566386265514852509),(983,2150098844208105591415721020260358),(989,56631426015279),(995,8412544059460069523593),(997,1117012568181407864),(999,486444289120182308),(1001,1153060608734363821),(1002,116561924366473),(1003,9445872508401713119436),(1004,32989040254996),(1006,1031425481885687956),(1008,1116972980930379896),(1010,2048766033420227578026672261546020),(1012,1035926876180766772),(1017,47831507435527),(1025,140203907670199),(1032,1328620168083259436),(1038,62128782958640),(1044,427889798859579414),(1046,2150187974379703077300932383662086),(1048,20771337584984556904712264498905522182),(1050,123616465476733269268643844),(1057,56631157776466),(1058,69827377741886),(1059,51682885672982),(1060,563009333223923780),(1061,69825297276990),(1062,46733271195701),(1063,46733271162933),(1064,14647138180723541983236),(1065,572024230469492798),(1066,67624126308374),(1067,69825297047574),(1068,122609238179892),(1069,51682885394454),(1070,34088551882774),(1071,50583374045204),(1072,8744567407048492089396),(1073,60480052568134),(1074,1153060609002873052),(1075,12950091770787864870978),(1076,1148519072331514006),(1077,454914145604108324),(1078,130306356584580),(1079,4685981961960171429950),(1080,5839020053),(1081,69827176415287),(1082,140204712886460),(1083,2875675),(1084,16711139414),(1085,1139543212245614780),(1086,959370087072440467),(1087,55529901023268),(1088,55531511930965),(1089,1139529467276009620),(1090,105015844151461),(1091,9445872508950931939516),(1092,9445872508949925167261),(1093,8892267487367984693388),(1094,1139511872942481556),(1095,1139527816062607517),(1096,7010591510958125162646),(1097,1153060607593250925),(1098,47834460618772),(1099,1153060607727698133),(1100,9445872498505303064781),(1101,46733808001044),(1102,140204712829116),(1103,140754468380829),(1104,572008835561537558),(1105,14429741110),(1106,69822679760934),(1107,13540387581146570522690),(1108,2271904730338006202848682145497134),(1109,441403896880578610),(1110,1031427681110368425),(1111,9298240004618901356740),(1112,32989040255012),(1113,117111142457365),(1114,563012082606768164),(1115,103912238432364),(1116,139102919516317),(1117,495452588020785190),(1118,34088551882790),(1119,1139514621251829917),(1120,626464158473250091408106291333),(1121,486444291267928132),(1122,846777897163399315),(1123,69827377856604),(1124,69822679785510),(1125,68725181440053),(1126,68723033915412),(1127,8855464076159572877366),(1128,47832917008422),(1129,62125158744072),(1130,68727664943149),(1131,563017031214342189),(1132,38388007008284184792236081),(1133,5369282601),(1134,8412535003326976540692),(1135,55531511914578),(1136,8560320664684242878556),(1137,9445818460804647608401),(1138,999903583431532694),(1139,55531042119757),(1140,4698177577),(1141,1026919676791791668),(1142,314473646348532946167048814636),(1143,1026920776303419446),(1144,563017029805252677),(1145,11275567113),(1146,819754093932625941),(1147,563003834994483255),(1148,46732935602212),(1149,1777731),(1150,1031425481885720733),(1151,1121496924677243028),(1152,67623992074260),(1153,6641584539998488272936),(1154,563009333223923732),(1155,67627213692996),(1156,851279847053607069),(1157,68725651431484),(1158,563000536661000252),(1159,122060556427421),(1160,382843355278901268),(1161,92370050818182),(1162,101167217877140),(1163,46732801359908),(1164,391851654649405462),(1165,98966516178965),(1166,69825297047590),(1167,104466222637213),(1168,11275468809),(1169,1139538264442904740),(1170,69825297104947),(1171,572008833883758630),(1172,67625669918740),(1173,30240126844950),(1174,391851654179504150),(1175,1044961021926867077),(1176,68727664902197),(1177,55528894308390),(1178,990895282651824275),(1179,7674638263315883761806),(1180,563000534983155732),(1181,86321730322579),(1182,454917444138770437),(1183,131951864717353),(1184,990912327162503316),(1185,122055791108238),(1186,563017031214735452),(1187,1135011022027194523),(1188,9298019301845659517076),(1189,69827377741879),(1190,127558718431396),(1191,990910679572709445),(1192,139652809531518),(1193,127558718095469),(1194,100617394569268),(1195,59380406312996),(1196,8855473082259450224692),(1197,3221561382),(1198,495452589698629654),(1199,139102651064516),(1200,936845491261546632),(1201,572024230469492830),(1202,8117414164280441471121),(1203,129757741350981),(1204,8117414164280978415764),(1205,314470321470415540720478142508),(1206,139104395632797),(1207,495452588557656105),(1208,105009199374389),(1209,8781695141206916644998),(1210,88859811120683203371794438),(1211,69827377872990),(1212,1153054010657931471),(1213,140751985631440),(1214,1153054010255270095),(1215,1153041915627364509),(1216,563017031214735420),(1217,563012082606972964),(1218,8781474434586324025489),(1219,69827377725500),(1220,56631157776406),(1221,109408319979558),(1222,139102651064468),(1223,846777897163235461),(1224,990895284665163924),(1225,1153060609002873020),(1226,8855473099851636269140),(1227,1080981565830127687),(1228,56630687973398),(1229,56630687997974),(1230,60480052453414),(1231,999903582626168977),(1232,1135011021691650204),(1233,1031425481885515909),(1234,60480052568102),(1235,12282200190),(1236,572019282331623472),(1237,131951059410985),(1238,999900284628361366),(1239,1085464276951466120),(1240,56631627399206),(1241,56631627538470),(1242,8781650092566125265041),(1243,139102718173332),(1244,9445872504553489531077),(1245,69827377872958),(1246,1135032458745126981),(1247,125355601207437),(1248,1144039658134085701),(1249,828761848581095557),(1250,98966516506685),(1251,9445818455310043119823),(1252,9445872508401713086677),(1253,454896551270432809),(1254,120960574455877),(1255,4612194980714644938793),(1256,69825297080375),(1257,103366442524805),(1258,68916889132202542184505492),(1259,563009333827960868),(1260,262468981064678267941168398340),(1261,90716488089668),(1262,56826302738913760392159300),(1263,2150190453584585897409895756611588),(1264,1787965339640979460),(1265,1010193228233142062752431980610),(1266,64079746868077093224218708),(1267,495452590638030889),(1268,7584178224),(1269,118209647976595),(1270,103366241058837),(1271,68726255394893),(1272,47832917008403),(1273,4161200147),(1274,45633893752854),(1275,3221561380),(1276,990910679572979869),(1277,1139529467276206237),(1278,8117490733720444027025),(1279,572019281996062790),(1280,69822679752751),(1281,55531042111529),(1282,247725470047715335),(1283,1144034165945630846),(1284,130299712094288),(1285,6494033123002691944583),(1286,9371972879435973804068),(1287,828762948495548566),(1288,311998673001220384186861977666),(1289,563012082607079492),(1290,16912310332),(1291,572025879736918076),(1292,76170739305852197136924732),(1293,120960776314901),(1294,8412706206640183353501),(1295,8389484636),(1296,68725651243067),(1297,17614096576441723279861470218716069894),(1298,1117010915222388856),(1299,69827176046639),(1300,6174711875),(1301,4095641094161963606038),(1302,463926292795170823),(1303,548905),(1304,7181475876),(1305,463909248687333417),(1306,2555860942180513008015369606545454),(1307,68725181653069),(1308,8389361723),(1309,1153060607123488925),(1310,56631425687559),(1311,572025878461669447),(1312,59380540940324),(1313,62129789599807),(1314,56631426277455),(1315,54429986775062),(1316,77380661380308928101482672),(1317,59380540940356),(1318,55531578957860),(1319,8523702366),(1320,51132660031496),(1321,8523595835),(1322,454917444675936324),(1323,56631627014151),(1324,563009333827764284),(1325,108312969494662),(1326,22542538678277),(1327,1026940575633997924),(1328,55528558764037),(1329,2029367050631890780169),(1330,972895727079120967),(1331,1153060607123431581),(1332,14610325770565971460142),(1333,7181475908),(1334,69826370846779),(1335,1085481321462112396),(1336,1148557009375428796),(1337,1080994217999040653),(1338,2271899778577775274351287710793772),(1339,15053047628335000698926),(1340,170161456337568176345753891790966115942406),(1341,1819512527466668073),(1342,1139510222534189204),(1343,1139527815861141661),(1344,981902380337037398),(1345,50583642480708),(1346,55530034888709),(1347,463901000940683272),(1348,572019281995948094),(1349,1026939476591673476),(1350,69823015346224),(1351,1026940575633998021),(1352,139102718173317),(1353,98964502659124),(1354,103366442524835),(1355,117110136283270),(1356,72544293960510362747117716),(1357,8892267488467496321164),(1358,1842020080779714564),(1359,8117490733720443977873),(1360,1153060609002741965),(1361,936845491261546636),(1362,1085481871150817420),(1363,7859141737249185743005),(1364,792713258406576263),(1365,15089670863666976956420),(1366,68726255534157),(1367,999917878492373149),(1368,130307430326404),(1369,1712195),(1370,12027736550504988786756),(1371,56628540227631),(1372,463901001544548359),(1373,17614360195764928077450771906454241284),(1374,56631426162767),(1375,7248584771),(1376,14462814868921438027822),(1377,4685936904520669257750),(1378,17614360195764928077464284904494039061),(1379,563012083211083824),(1380,139104396083420),(1381,563012082606833717),(1382,55531042029576),(1383,1044961020786016365),(1384,307041169782267329754182090756),(1385,130298906689604),(1386,62129319985231),(1387,572019281996005438),(1388,76473007690307987939172514),(1389,1085495068914524333),(1390,6678478045741919027240),(1391,68726724976693),(1392,262471701406067351385574752260),(1393,563012082741321796),(1394,55531914567716),(1395,56631627522084),(1396,120960709206164),(1397,1035925232349929606),(1398,1153060608667197628),(1399,2292182188181463838263381710028846),(1400,2150158273491163044394182490865668),(1401,52232909922324),(1402,47834259308599),(1403,16174948419),(1404,5839020087),(1405,46734747664437),(1406,5704802357),(1407,139104932503709),(1408,563012082606710825),(1409,120960776315013),(1410,548872),(1411,69824827285557),(1412,8080525186881019019419),(1413,1153061708514443439),(1414,9445881505702812704918),(1415,140754602918096),(1416,1031427680908943508),(1417,140754602885328),(1418,1153054010657964177),(1419,1139543211775852689),(1420,1153043564894740625),(1421,113812205592726),(1422,5839020054),(1423,9194487876),(1424,103907406004244),(1425,139104932765844),(1426,140754603065534),(1427,1139540462392541341),(1428,1376323),(1429,118211795779732),(1430,14429438019),(1431,140754603065407),(1432,548885),(1433,423386197419933718),(1434,122060556402769),(1435,69827176546359),(1436,122060286959697),(1437,572024230469492791),(1438,1139543212447015076),(1439,69822679760918),(1440,69822679785494),(1441,572025879736934455),(1442,1153042465383120991),(1443,1153042465383121103),(1444,454892702778163205),(1445,1139543212782297220),(1446,1153060607727698077),(1447,1148550411030593681),(1448,120960776274127),(1449,118761551274132),(1450,139102919516314),(1451,1135039063399170237),(1452,69826572509251),(1453,62129789599785),(1454,68726725247029),(1455,68723033915428),(1456,8892253978219175354504),(1457,1139543212245295261),(1458,77380661380308926557970608),(1459,9335043396576731594800),(1460,13503584177088541343783),(1461,140204713017564),(1462,140204713017557),(1463,120960776274015),(1464,1153060607592603709),(1465,262474118076966323544475885574),(1466,32988906012695),(1467,846777347407683732),(1468,1031424932129874068),(1469,981901280825409620),(1470,140200350539933),(1471,923324245609709713),(1472,1153060606586691772),(1473,47832447131668),(1474,47834460635158),(1475,17614197983535865760865219207527497748),(1476,62129789599789),(1477,121510263562405),(1478,2150170653798250262905154383044652),(1479,10470015030),(1480,71335183677941553137254565),(1481,8707908163811224748200),(1482,1139547611097506012),(1483,88859848212345678522023942),(1484,563017031214538822),(1485,9335115471767049879709),(1486,15089819494550180372486),(1487,6912925715),(1488,423386197889835030),(1489,51682885484599),(1490,9445872497404113436834),(1491,170161456337575601869779096912309474443270),(1492,563017029805056045),(1493,17946728128607861300258957993254961196),(1494,563000534513369133),(1495,391858251249393671),(1496,9445849980507434696916),(1497,140754468438173),(1498,37480869849647956319813680),(1499,936844941103079560),(1500,68723436593188),(1501,140752254075087),(1502,121504558719036),(1503,959367338091946117),(1504,572011034853392434),(1505,60480052543575),(1506,60480052568151),(1507,990909025942634566),(1508,47832446959624),(1509,9445872508950931742893),(1510,54432000286740),(1511,10846928735012546469897),(1512,51682885648403),(1513,38085074455495893286748226),(1514,9371513495230343659596),(1515,508962289807368260),(1516,62129185644621),(1517,47832447107091),(1518,563017029335531597),(1519,7584178217),(1520,26391030702085),(1521,14315123789751604518916),(1522,463922444504588329),(1523,8412706206641256824964),(1524,119860593524880),(1525,20771479616327491387610388546950692870),(1526,139104060145821),(1527,1153054010657841309),(1528,62127776063527),(1529,68727664771117),(1530,2150158270771006118244577152786476),(1531,69826371084375),(1532,572017629976780822),(1533,382851053470777349),(1534,2576128491667288936085707345477676),(1535,119860794368133),(1536,1080990362929848399),(1537,252559716987521837668862312452),(1538,12876304794493026664514),(1539,262463237744553761983627837444),(1540,163424407381515613988601249796),(1541,56631425810439),(1542,247607956756593339174915981316),(1543,136901412503606),(1544,16711139382),(1545,262460819745340580137078677510),(1546,572017631654699070),(1547,16711139430),(1548,1148557005415686198),(1549,495452587550883862),(1550,454892702778335252),(1551,116558701961237),(1552,1067474069576982676),(1553,71939646596761015184359593),(1554,32039965719555534293139522),(1555,2028404386586195586886435954900998),(1556,572024230469533775),(1557,69824827506767),(1558,572019281995948054),(1559,846777347407683748),(1560,13503521126143398363185),(1561,2150158272886700103058918511525892),(1562,990909029164687493),(1563,572025879736934462),(1564,1643872141999194156),(1565,47832917008437),(1566,1010197459362744668474042761275),(1567,117661570228361),(1568,454892702644117512),(1569,1319612968828518444),(1570,463904850171043881),(1571,68726725238869),(1572,990909025942552584),(1573,46732801130504),(1574,51682885673015),(1575,5369266217),(1576,55531176370196),(1577,140754468831445),(1578,20771479616327491572077834781940203566),(1579,60480052453427),(1580,247613398103503846055725809668),(1581,463901001410486280),(1582,140203907580049),(1583,56630687957060),(1584,1071984270166507591),(1585,33853834064321745236099138),(1586,55531041947701),(1587,119688342123810798424244268),(1588,423386199232012307),(1589,277330608654910225075193528328),(1590,47834460635191),(1591,47833453936695),(1592,1153043564693422237),(1593,68725651497020),(1594,120960709206224),(1595,33853834064321745101840450),(1596,55531914371117),(1597,68725584339004),(1598,7181320242),(1599,11073355817),(1600,14647012043646870560774),(1601,118478493701241618152095750),(1602,572013783833829438),(1603,118211795878045),(1604,62129655373895),(1605,14905203422929881440260),(1606,68725584339012),(1607,122602459422802),(1608,68726255476821),(1609,69825901322327),(1610,4686036006805369921598),(1611,283753167957860360),(1612,17613609726801645310645872814238875652),(1613,62129655382057),(1614,62126568210473),(1615,2150158270771006118243477641109550),(1616,29140078329876),(1617,68726725271643),(1618,29140078370836),(1619,1153060608667254845),(1620,563012082741321813),(1621,490917101146767368),(1622,68727060545581),(1623,37480611536681379444654146),(1624,2576173060833507544699557974130750),(1625,14647106646730057334788),(1626,572019281391763503),(1627,7305658333200229924999),(1628,69825297096763),(1629,125356607520868),(1630,125352782102582),(1631,307041169708493865358073569346),(1632,16912310325),(1633,14610330271413866733609),(1634,13429788191944442880044),(1635,119688268305299409180672066),(1636,68726725247027),(1637,140203839586358),(1638,9408979014206442307638),(1639,139104396026076),(1640,43985162919943),(1641,262470492369558261266127536146),(1642,26297162090371741957390355),(1643,47833319546887),(1644,16107003945),(1645,1157564204669861942),(1646,1085497268072390852),(1647,76473302878739515617616004),(1648,6375989316),(1649,4501446951832817950759),(1650,10773389486384832880644),(1651,17114095718),(1652,981897982156111924),(1653,855785096552431751),(1654,14905446627756328017964),(1655,69827377356839),(1656,8043708269823003770934),(1657,9335052421372803153974),(1658,76170370343991457789018236),(1659,1035947774888738918),(1660,4612172457768235868181),(1661,50583239802933),(1662,9371756706652786171986),(1663,123615875171906914477318165),(1664,101167217795220),(1665,8043708269822064246824),(1666,633902378470253124223944269986),(1667,1148522920823586978),(1668,88859848212345678522023959),(1669,59243416400319521383055493),(1670,88255606532848564664836100),(1671,9297978767245090455606),(1672,37782326455726626260312086)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7da689c5cf0529 0x12f45e94d158592 0x13f434681589a2f 0x2f6c2eb831709b2) (w 0x344226cc0af13e2 0x40c1c84d1181da 0x34661f083dd089a 0x345e42f84171a2e)) (q (w 0xbb44408b110f69 0x217c05f8d1718f6 0xf8457a4d1783ee 0x152268ec4171a37) (w 0x1b9c11f86c103aa 0xaec026864914f2 0x113426c832f0666 0x328c63d8bf301da))) (q (q (w 0x75668e8bd308ca 0x10a401484bd1a2e 0xd1c51c885f082e 0x13c226cc4170852) (w 0xdb441186c18a1e 0xd1444088170302 0x143c78af50852 0x136620b84d90f82)) (q (w 0x29e6009801719e9 0x13d4280850f0f6d 0x2f4c3da83e107ce 0x172c14a816109ba) (w 0x14d43078c7b0b9e 0x1de43c98d0f05ee 0x10a41a284bd000a 0x75267ac41709b2)))) (q (q (q (w 0x105c21584290052 0x75625e8cf51472 0x7541e18d111a1d 0x75620b84d90852) (w 0xa5461382130669 0xbbc17a868a99eb 0x75406587a89a1f 0x75620b84d90856)) (q (w 0x105c5148d1917a5 0xd4c65d44d990be 0x2fc0fb8b7909b2 0x75420b842910be) (w 0x28a607a86de89b3 0x345426c84650c89 0x136642f80bf03aa 0x17a4322c9990f3d))) (q (q (w 0x113265dc417088e 0x7540658cbb0202 0x136626c885f082e 0x217a65dcd130c1d) (w 0x220440b8b79017e 0x1426c878f03aa 0x75467d87a883ab 0x1cca0eac41709b2)) (q (w 0x1cc40c0836d0d82 0x105c57a8633113e 0x10a41a281d51832 0x60453e44d9882e) (w 0x2fc26c88190e7e 0x75420b88810856 0x22344d344d983ee 0x136468a842b017e))))) (q (q (q (q (w 0x113226cc1d5082e 0x13924d3c0f106de 0xcac5864d1189a6 0x1f5c1e584cc961b) (w 0x18cc5d84d138c2e 0x110421284931a2f 0x346648d849d0bde 0x33f268ec0cb0f39)) (q (w 0x105c26c842b1a32 0x2042b141d583aa 0x136609d861d00fe 0x33f600c80110df1) (w 0x44410780830df1 0x33f409d81370226 0x33f62b4862e8107 0x34662cf82630afd))) (q (q (w 0x29c268fc8bf0c35 0x1be2538c6311a0a 0x1c1403c8081002e 0x34866708bd29a0b) (w 0x109c238845d097a 0x6042794d2383aa 0x28442cf87b50a6a 0x12742f7869b0f7a)) (q (w 0x2bd41f383dd097a 0xf84691842d068a 0x105c220842517a6 0x7dc25e845d08da) (w 0x2ed2508c1d508e2 0x1b0c41a88391a32 0x129436986d90d36 0x11b424e85ef0882)))) (q (q (q (w 0x117465783bd078a 0xf0421680c90186 0x1f0463683e1195e 0x117420b84251422) (w 0x306434dc4bd03aa 0x30c4d386488d87 0xf04368842d0192 0x31b41f08caf094a)) (q (w 0x18040ea845d082e 0x1a6e34d84bd0d86 0x1a6a360c1810d81 0x11c45e9469b8bca) (w 0x31b41f081d508ba 0x1b0c68b87a88d87 0x12742f78441084a 0x1a6c3ca81d508da))) (q (q (w 0x345e04880a09423 0x2f4a68cc6331a3d 0x1fa2691c1d508ba 0x28445494d258bd2) (w 0x9dc107469b8d36 0xb8466a4a1184e2 0x10b4015864913e2 0x2ebc1408cff0532)) (q (w 0x1ad2170c66b082e 0x22fc0414cd581da 0x44c10740838e96 0x22fc09d813700fe) (w 0x1b645ce842c99ff 0x11745e984a50782 0x1b3417086c69a4f 0x2ebc22e8d27073a)))))) (q (q (q (q (q (w 0x19b40bb42e1882e 0x190c26e821b175f 0xa6c2e7802b0c1a 0x3ac0738513052e) (w 0x2e14693c0050196 0x11745e983e105ee 0x2bf40ea84710d36 0x69c1224b858d36)) (q (w 0xcbc17a86770c9a 0x1b1414185010666 0xa6c1f083e907ce 0x32bc23b82990e12) (w 0x2b441e0802b0002 0x2e140658afd085a 0x75422e8005082e 0x2e1417043e98d36))) (q (q (w 0xfa415684bd03aa 0x60461742e18d36 0xc9c191820e87d3 0x206416388fd08ef) (w 0x209428388630322 0xf9c22680e30bd2 0x2e5a34dc77507c2 0x1a6c5ea470989a6)) (q (w 0x117420b87ab1a2a 0x1f0c0ea873f08e2 0x349c4144b8585c2 0x11c43f384171a46) (w 0x2e1417082f703aa 0x1b0e17087e70d86 0x32bc414c3c10859 0x105c446869b017e)))) (q (q (q (w 0x21043f381d508ba 0x1cfc68a82e10d86 0x20ea34dc2e10f86 0xa6c6678333176a) (w 0x2b441ab802b1032 0x1f9c361884108da 0x32c21682e103aa 0xb8434d87ab082e)) (q (w 0x1bc402086468d37 0x1f9c25281110d9e 0x1c7409d813700f2 0x32c39f87ab060e) (w 0x335405f80c90186 0x11742368c6d07c2 0xb84361884103aa 0x19e438441d58d36))) (q (q (w 0x1a6e0bd8c2e85c3 0x72361ccd30859 0x2b46009801b002e 0x1e225c2c2250c3d) (w 0x98c418478983aa 0xf8c2cf85a50a7e 0x32454e83a307b6 0x105c224804b0676)) (q (w 0x39c3618831908e 0x112419d88470f7a 0xa2a361c5e5082e 0x1b0c145c6370882) (w 0x17bc212847108de 0x30643e046c388da 0x1e2436185e5172f 0x6cc3f446c383aa))))) (q (q (q (q (w 0x211c071844910d2 0x75420b86c30f26 0x17e423441f783ee 0x1924332810b19a6) (w 0x10ac2148a390192 0x105c224804b0676 0x10b2332c84701ce 0xa2c3de88311446)) (q (w 0x1994236847108de 0x12c19d85ef084a 0x211c07384170892 0x7dc5498d15172e) (w 0x7de0ea8c4d03aa 0x20e2145c3ff161d 0x349a332c6330c6e 0xc2430e46c385ee))) (q (q (w 0x2bf436147898ab6 0x20c606581f68d87 0x18cc2f784411761 0x1b0c21287c1096e) (w 0x211c20b842b08da 0x7540fb88310bca 0x124c5868d1883ef 0x75462681f68d87)) (q (w 0x20c6663842883ef 0x1b0e31984b70d85 0x21a6204840f14f1 0x33c2511c0171a05) (w 0xbd46064b0d802e 0x2440514b0f8056 0x17a41b68824972f 0x105c2248c4d0f86)))) (q (q (q (w 0x83a0eac1f703aa 0x13c20fbc8bf1322 0x8ec0d2499182c2 0x33565ed89f1181b) (w 0x33c60a780570299 0x2242681c1b119d5 0x145c2e04d2388ee 0x21863d2879d10c2)) (q (w 0x2ed2693c01f0ca5 0xd542bd842904d2 0x191c34186f50ce2 0x69433c86810d32) (w 0x13fc11f8287009a 0x11345fc82b70576 0xd3c6194671882e 0x10b420180209867))) (q (q (w 0x191c37a83550af6 0x69433c86810d32 0x17f41f184ff047e 0x21cc077862d124e) (w 0x112402580050632 0x860ea8847082e 0xd5606180c90ca5 0x17a4411888d0e65)) (q (w 0xef408383929a53 0x334c1aa84290746 0x127c20b80c306de 0x1ad40ea833b0942) (w 0x30ca695c417089a 0x34be2168d2d8672 0x34ac07380eb0202 0x754250849f082e))))))) (q (q (q (q (q (q (w 0x127c00286709a57 0xc644f88af90942 0xe2a338c0ed03aa 0x15cc3144d31877a) (w 0x1134021838e9a67 0x143c0f64d3586de 0xef41c94d37836a 0xe8c0648a9c9a73)) (q (w 0xcec2fb820d08de 0x105c21684290892 0x1f0269dc1d5108e 0x2fc6948727111a) (w 0x12d46824d29885a 0xffc08a81110992 0xc1c1c981370276 0x345439387c10206))) (q (q (w 0x17bc22084591a52 0x11b421680bf084a 0xdb469d84170852 0x105c6158449108e) (w 0x5645e04d0583aa 0x334c54e86951783 0x3414073834f069a 0x12c19d8a5306da)) (q (w 0x34ac42384170892 0x112419d802103aa 0xe2a34ac4171a56 0x116426483ff1a4a) (w 0x1e4c2f78441084a 0x10a42368695093a 0x2a742264d05882e 0xd3c1a383a31a4a)))) (q (q (q (w 0x12846828795082e 0x1a540ea8793093e 0x1e4c69284489a0b 0x341668284170d2a) (w 0x1e5468286710041 0x105c57d40218d2a 0x6d404146718042 0x16ac2844083835e)) (q (w 0x2bee10d82948d2b 0x80c31485990669 0x17dc17b860d11ae 0x18a461883349a0b) (w 0x345620384cc9863 0x23941074d258c7a 0x289c19a48e588ee 0x86c0158d0c9a53))) (q (q (w 0x343617b860d0536 0x331a69dc5730b41 0x10a406280cd0c92 0x19bc6864d3d885a) (w 0x34f42fb8427198e 0x1124025897707c6 0x301a686c41715fa 0x2ea465c80c5019a)) (q (w 0x90c68689870856 0x211c22489770096 0x105c2fb884515fa 0x34ac01081d5000a) (w 0x32e62f487609753 0xc6c54e8a7717ed 0xf0419c8cb1197e 0x169a65fc36d069e))))) (q (q (q (q (w 0xcbc198829b0436 0x32c465f80e703e6 0x7541a783831856 0x12c1e084270672) (w 0x34ac42384170892 0x7563388ba90042 0x840ea841719f5 0x75610c81768043)) (q (w 0x2f020f9c299052e 0xd3c1a68c330ca6 0x2f0c2f4881a8673 0xe0e010852d0a56) (w 0x206c1a686c1101d 0x1e1c296852b1786 0x19c61a280050042 0x109c5358b11101d))) (q (q (w 0x19c42164b11817e 0x182c1768b110ce3 0x1e1c3d085290c1a 0x8420b852f000a) (w 0x604518880e9623 0xc1c39a4ba982c2 0x20bc33880bf0552 0x1e845d484171622)) (q (w 0x1601080050f0e 0x175c14083830f71 0x1429684170a5e 0x23fc3b640058042) (w 0x1f82010c15d0e8e 0x1e9a1c1c0f901ea 0x1cea338c0050bbe 0x179441f48ff8bbe)))) (q (q (q (w 0x245469189089623 0x844e18383054a 0x242434d4021800a 0xe0c163832708ee) (w 0x34406b87e10362 0x86002876d0042 0x177c01080050e75 0x1a6e2ec873e8043)) (q (w 0x1eaa010c0210ce1 0x18ec5d946718bb2 0x2ea60be89229387 0x8416682c90f4d) (w 0x9bc38c4021800a 0x2f064cc88209767 0x1420b86410a22 0x276c1514cb18c02))) (q (q (w 0x33ee24087ca997f 0x133c2658bef080e 0x32c44ed81e89a1b 0x276e1a680051a1a) (w 0x14dc265846d0c21 0x2ecc4ed88370c82 0x143b682ed1212 0x64465f86210c02)) (q (w 0x127415b82bb0ba6 0xd3422c80ed1296 0x1efc18c8441084a 0x1439d8021000a) (w 0x2ece31b8d0c93b7 0x32c6204840f0f95 0x11b40a784c9022a 0x2424308832b0122)))))) (q (q (q (q (q (w 0x20dc29b876d05da 0x10b265fc4b71766 0x5841558d23817e 0x20dc38c8cbf1306) (w 0x109425b84591766 0xd3441f8441082e 0x2df41074983800a 0x260e4ed898296fb)) (q (w 0x1cea4edcd1b17a5 0x13424c1c0051306 0x346e31e8cbf8826 0x105c1a68d230549) (w 0x348e002883d060e 0x20f2695c4b50f95 0x12d46924d3d92da 0x18cc25b8d129a7f))) (q (q (w 0x35062c585c49a27 0x260c0028d230e75 0x7a401e8bc09307 0x242417e830304e2) (w 0x60428b88ad0eda 0x252c24e8bb0915b 0x1104212883f0c82 0x33c43f04bc18c02)) (q (w 0x1f7406880d70242 0x1db4484832b096e 0x2f0409782a68fbb 0x1cec0c087dd0e76) (w 0x1cec45682a30f7e 0x1440a8181082e 0x1f761df838a825f 0x143df80ed025d)))) (q (q (q (w 0x282a097c9830042 0xc1c15148ad80e6 0x153c28b84ee9417 0x604505873a9783) (w 0x282e002883d102a 0x282a678c24902a1 0x1cea097c983025e 0x18fc2fa4983860e)) (q (w 0x241c4a24a0b8a36 0x2df64848b7c9a47 0x350e0d7826f03d1 0x351615380bf18a1) (w 0x20346a3c0ed1331 0x351420b8d498f6a 0x351609780210bb6 0x300a6a5c3550745))) (q (q (w 0xa944848233134e 0x353607684170576 0x18a403685731805 0x2b9e57387b69a9f) (w 0x32439983191a99 0x305c21680bf0186 0x105c57380ed1336 0x176c0b0815d097a)) (q (w 0x351401081c5069a 0x105c2ed8d49025e 0x21b2573c12f0042 0x21b627884ef0076) (w 0x14640c08d45854e 0x4bc2128ae71a93 0x22b613a88ac825f 0x3152573c125029d))))) (q (q (q (q (w 0xc6415d4c558a7a 0x340c74d4d81da 0x1204248801a831f 0x354e2ed879e9aa3) (w 0x176c07684170c89 0x1e9c01086458f26 0x4be0978d55800a 0xd344408b3918bd)) (q (w 0x1274220842508b2 0x843df80ed108e 0x2ce609782cf000a 0x4541c0805f00b5) (w 0x16b420687cb0a12 0x11b446f405b880e 0x64402d84c900bf 0x116439d8d0d1a9a))) (q (q (w 0x127420b8441084a 0x144400280ed108e 0x843df8b391042 0x16e09782cf000a) (w 0x109430086411761 0x102404345ad8882 0x45401a817b0f96 0x2fc09b813b0552)) (q (w 0x32bc1dc84c9112a 0x109422c834d0e76 0x260c24f84a1097a 0x16c23685ad107a) (w 0x18842208847093a 0x843df80ed102a 0x2204002812f059e 0x1409782cf102a)))) (q (q (q (w 0x105c4ed884680b7 0x2204237847101da 0xb3c01087bf097a 0x1682043c005025e) (w 0x1cea2d6c5a707be 0x20f4440c633113e 0x205402d883f010e 0x16e09782cf000a)) (q (w 0x180431086410995 0x260e25d87ca810f 0x103427a87d503d5 0x2ec426485b10b7a) (w 0x110421284590a2e 0x2bd22d8c46d0302 0x11640438d2119a6 0x11b420b8441084a))) (q (q (w 0x16c424e846f08e2 0x12f415d89f30322 0x1416787bf01da 0xc644ed45b1893a) (w 0x1efc25e84170b62 0x11bc2388005059e 0x1416787bf189a 0x16f62fb88e08b63)) (q (w 0x60428b8bb3107e 0x109422084590e76 0x103c4c147d5893a 0x20fc4edc7190812) (w 0x21c24e84c9000a 0x78c0544087893a 0x10a41a284f103ca 0x60438c84090126)))))))) (q (q (q (q (q (q (q (w 0x120424887cb059e 0xb3c0028417010e 0x1164002873b0faa 0x16c421282cf0882) (w 0xb3c3df80ed108e 0x29f439d4087800a 0x16c60c08005017e 0x128465783c11129)) (q (w 0x20f42658633107e 0x116422e849d08da 0x16c442384250882 0x1f56002883d01da) (w 0x20f43ea85b110bd 0x1efc02d8087000a 0x4bc01084bd059e 0xda41c74021800a))) (q (q (w 0x105c4d383550746 0x860108d5480b7 0x1c92043c347195d 0x104c381412f8926) (w 0x1f5620788ae8b63 0x1f2a42fc49119f5 0x352244ac4a90966 0x12844a548af859e)) (q (w 0x2ece17b8c649673 0x82669c31b1a51 0x1440a8cfb9766 0xd3448389809a1b) (w 0x348617b89078a6e 0x34360028d0d1079 0x422694c2631a75 0x35260758d3b80ce)))) (q (q (q (w 0x10b26a6c0cb0041 0x14224e0c0cb1382 0x26f42164d578ad2 0x8467d80cb082e) (w 0x33ee58387c0937b 0x1ed41408d1d052d 0x8417b828d0bbe 0x26f668689bd102e)) (q (w 0x144a567c345159d 0x112407584a11866 0x105c1b68999173e 0x34762f488209a1b) (w 0xbdc3ef883f1a1a 0x20f4010864b08de 0x1f82686c5e5000a 0x232c0104d598222))) (q (q (w 0x129432486d09ab7 0x3c40778cf49abb 0xa0417b83191682 0x146ad87be9abf) (w 0x3436002883d1a1a 0x13bc1e78c210ac9 0x10b26adc86d09e2 0xa6c0b084f1068a)) (q (w 0x23d417b84171ac3 0x135c14681c51abe 0xf4a6b1c4bd0042 0x14646b14d658056) (w 0x359c42787c29acf 0x26f401082f70bbe 0x33ea4decd0d0c6a 0x18d44de88410bbe))))) (q (q (q (q (w 0x2fd24dec0211a1a 0x3e43724bf58626 0x1abc09d4cfb81ea 0x11c4237865e9acf) (w 0x136e26d842c9ad3 0x1c6261ccc390a91 0x12ac3e58d6b881e 0x116426884cb1776)) (q (w 0x35be20684d09adb 0x1ed26b8c5df1a19 0xbdc6328d5f1ac2 0x12f428d81c5082e) (w 0x357e0108d0d0196 0x357a6b0c5db0f6d 0x232c3e14d5f9ae2 0x357e0108d711abe))) (q (q (w 0x357e6af85d91a19 0x35ce427832f1875 0x357c6bac5df0f82 0x132a6afcd0d0042) (w 0x11e40104d77896e 0x35ee08a81349af3 0xd8401b8bff0076 0x133438287d5081e)) (q (w 0x11b439387c3096e 0x1ed428c864b1ac6 0x34344de8425109e 0x35c46bc802105ee) (w 0x34340108d751abe 0x1f561b38d56806f 0x26f624f85fd12c5 0x21e21680870855)))) (q (q (q (w 0x343613a826f041d 0x80a6abcc4302ed 0x2c3c48b4d5f8c9e 0x10b2587c0cb052e) (w 0x39c20b8c339866 0x128424f80869ac7 0x105c319883f1ae3 0xdc06587df0c02)) (q (w 0x10b26bac021000a 0x32c0e28417161e 0x39c3ef8d790042 0x2082587c00501d6) (w 0x2c3c2e785e912c6 0x20dc42380ed0f7e 0xdc319883f0c7a 0x1efa587c0051aea))) (q (q (w 0xc5c6034d758bd2 0xc4c6764d798626 0x34662498d1899db 0x260a6bec2ed0275) (w 0x22fc195862f0b1a 0x1db430b861b0ab2 0x185c2ac88949307 0x10946b649839306)) (q (w 0x124c58784411adb 0x1439d8005006e 0x2c3e2018cae806f 0x176c6bfc5df0f6d) (w 0x360e19985a69b03 0xda6c2c5df006d 0x361e6c287b70bb6 0x39c0758afd1865)))))) (q (q (q (q (q (w 0x128424f8d871336 0x30ce6a68021082e 0x30cc4218d851ac1 0x82619c037082e) (w 0xdc6088c33160e 0x1daa619c0211ae6 0x10c25e0c15d1782 0x19ec661443182ce)) (q (w 0x4226a6c97503a6 0xa0415c88f90392 0x1e4a0e4c0cb01da 0x2c326a3c79f1a8e) (w 0x3b44954d618956 0xa6c5b8874c9b0b 0x2dc611380a68e9b 0x112a6c3c097041d))) (q (q (w 0x337c2784d8981e2 0x6646c24cdf89da 0x23e40ea884e9b0b 0x362e13d85c883ab) (w 0x83a6c6c27312c1 0x162c2df4d8f923e 0x153c5c989929b23 0x1f525c9c5150c72)) (q (w 0xc544b547d58322 0x341a6c9c62b0c4e 0x124c43a4325864a 0x11e40e487b49a0f) (w 0x176c6a341c98bbe 0x2e4c20b81c90bbe 0x351e23c87768393 0x7246a38b930f05)))) (q (q (q (w 0x205424988648393 0x7243d3863d08f2 0x2e4e28584ee88f3 0x7260e484790e75) (w 0x363a23cc64f1a1d 0x351e30e855b08ee 0x126e2ac849b0c2d 0x1d7a6c7c6ad0405)) (q (w 0xf2c3eb4d95877e 0x36662ec883a9b2f 0x27026cdc4931a3d 0x105c42149c1882e) (w 0x10542ac86169b3b 0x54426680910136 0x26643e180e308ee 0x12740ff84171b0a))) (q (q (w 0x27042498d1f1b3a 0x1cfc2ed88250eea 0x1a40cd81d09383 0x27062ec89c09b3f) (w 0x27064e085d90f21 0x248a6cbcd970c2d 0x14c2491c55b170a 0x39c1a7864f1a1e)) (q (w 0x8cc4cc838f01d6 0x207c68f836d00e2 0x105c3b588270fb6 0x2e160758d628a63) (w 0x31346bf4d63893e 0x21a6bfc4171086 0x127c5828da1882e 0x18040388d7f0942))))) (q (q (q (q (w 0x124c298826b13d2 0x3ac0738d2c8a63 0xdb4038899b071e 0x1ccc42184a1093e) (w 0x105c39c826b13d2 0x32c4e085db0a62 0x2c165c2899a8a63 0x1e1442184a1093e)) (q (w 0x1dec3c384170bb6 0x18ec06589c10a62 0x19c60e486710a63 0x1e7c3ca87a11609) (w 0x2c161ff8b5a9383 0x270448d8493099a 0x1e7c421849d093e 0xfb431d85db12b2))) (q (q (w 0x14c43d287770ce2 0x172298c1c9082e 0x58c14a405d8ada 0x180420b8d708ce3) (w 0x205424989829237 0x1cec31984170a3e 0x10b24c1c531107e 0x362442380ef0672)) (q (w 0x13dc2f487bf0502 0x260c48d841707da 0x1f7c3d381c9106e 0x2082077c5311056) (w 0x105c48d80ef1086 0x14c44c187df1056 0x1a603481d081df 0x14c43d380cb01dd)))) (q (q (q (w 0xce60b1868a8393 0x1dca48dc4531521 0xcf44ec47738c7a 0x27062948c549307) (w 0x1724ecc52915dd 0x161412c405d8a56 0x8de0ce823684b3 0x20a548c00719a9)) (q (w 0x293c47640838366 0x27a64f48bb491db 0x17d42748b0306c5 0x185c22b8437079e) (w 0x962274c63b0916 0x22fc6a3425384a6 0x2bbe2948bea84b3 0x1f0a5c2caff0e45))) (q (q (w 0x177c2ec87911706 0x2fae477838e976b 0xdb45f58b630e4d 0x1c42ef85db0f6e) (w 0x210c6b1899897d7 0x1ef41f685db0f6e 0x2fac2ef84bd0f72 0x176c40d4beb882e)) (q (w 0x2fae5c18bea98ab 0x58464d838903a5 0xd1427684f10a6a 0x36542d2438984d6) (w 0x2ed45f58b8499ab 0x35cc3d54b858a62 0x177c3dc8c32976b 0x2fac2ec8bb497d7))))))) (q (q (q (q (q (q (w 0x351e4078c32976b 0x362a5dacbb51709 0x177c3dc4d638826 0x2fac5838d549ae3) (w 0x351a5dacb85176a 0x2ed421288af18a2 0x16343e54b85970a 0x2fae03c8382976b)) (q (w 0x347a695c4ab1a55 0xdc0774d479616 0x34f2077cb851056 0x2e14077873b0c02) (w 0x35fe10e85a09a7b 0x362623b899f11c9 0x1efc20b88431a39 0x2440a74d1d970a))) (q (q (w 0x1f2c08a8ad904b2 0x12742648409081e 0x1cec38c84931a3a 0x1104628881508b2) (w 0x1efc077876d084a 0xbfa56ccc4d170a 0x10345c085bf0b0a 0x2e4c276818906c2)) (q (w 0x2e062a7863d0a16 0x31365c28d3d106d 0x180456c849f1b41 0x31341f687df1056) (w 0x29c256ccb85107e 0xaf42bf4a71896e 0x3bc4408ad8857b 0x59c14c40ef970a)))) (q (q (q (w 0x2b660cc82ba9103 0xe2402d8403189d 0xe2618389d480b7 0x1a244eac5df0e4d) (w 0x2e1607780bf0a62 0x1a1a626cb170df9 0x2b643994d1d850e 0xc6439185db01da)) (q (w 0x2fc3448b850e7e 0x275256cc53101de 0x102426649d595fe 0x211c24f805a970b) (w 0x1ccc5c0850d0e72 0x3b439a80711332 0xab425e8417084a 0x2bfc39f87230e42))) (q (q (w 0x2b6429880ef13aa 0x2e9412485c680b7 0x16e2ec805a8a1b 0x1a22298ca9917d9) (w 0x1cec0e480ef017e 0x33c4174484780b6 0x2b6669584cc93ab 0x17a40a88c8f1041)) (q (w 0x2bfe3b6838308ee 0x25c57f82d50549 0x44408987e1041e 0xaa40c38189026e) (w 0x105c39d8493060e 0x211c3b680ef017e 0x214a02dc1c900b6 0x355402d41c98e6e))))) (q (q (q (q (w 0x203a077c0ef0196 0x30cc295881b178a 0x3bc21288af0bb6 0x98c34640ef80b6) (w 0xdc02d484784d2 0x240201bc0ef1056 0xf1c1b0405b865e 0x11fc25584ca81df)) (q (w 0xde0028036915f 0x11aa480cb911725 0x124c3d6411d823a 0x18f42ca8bc10a9e) (w 0x2bfe07c86f08f5b 0x1dd25c0c2ff0c35 0x30fc6114b918bc2 0x1c7e10385850e3e))) (q (q (w 0x2f060fa82ef184d 0x1efa3a6c1690e99 0x1e5a5f6c5e90bb6 0x308e0ad829b02e6) (w 0x297a613c0eb0895 0x13445dd83c9115e 0xf2442c4cf18916 0x18ec24584d10996)) (q (w 0x17a43d843c988ae 0x153c480887a90b3 0x7fc12c49018a16 0x355620484c89a7b) (w 0x362e24184951445 0x171a441c0d31105 0x1f4c30b4d958b0a 0x353414182988fa7)))) (q (q (q (w 0x368618d8d329a9b 0x4ea6d1c16712e9 0x28a6d2c07901b2 0x4f608a813d17fe) (w 0x1c43bc4da7826a 0x343c0b3864e9b53 0x1ef41198d4d0f5e 0x1d343da89011b36)) (q (w 0x1ee43a584bd09ee 0x1de43c98ca50916 0x2fc41df876e9b57 0x80c0d483351a52) (w 0x191c32786eb0cf2 0x1f0c0e88167153a 0x336c319826b1a9a 0x36a408480e71b56))) (q (q (w 0x1ec43f98ca50e4e 0x12f43bc87930f72 0x353601b84f70bd2 0x36a625a809302a1) (w 0x36ae10d82130b4d 0x308a6d6c249041d 0x122c30d4daf84c6 0x36ce201859e9b63)) (q (w 0x36d624580d90a61 0x1264241849515a1 0x36e60c1892e9b6f 0x1cb26ddc26f1309) (w 0x2ff26dec48b0926 0x34cc27284e10786 0x173c2e9828f124a 0x30545fb89e29b7f)))))) (q (q (q (q (q (w 0x192434385731a52 0xbbc6df8b49153a 0x278e07580e702b6 0x3ac4f18daf0669) (w 0xa641418dbe93c7 0x104c6ca4daf8536 0x36fe31e8d1f04f6 0x308a09ec0790279)) (q (w 0x15cc1224dc19a1e 0x69c0448dc104c6 0x193c324867f0cae 0x69e1998b668113) (w 0xa142268297070e 0xfb427b8089083e 0x195e1978c22870f 0xa145904b678636))) (q (q (w 0x8c0338089070e 0x13dc4f18daf0212 0x11a2044c3ed02b6 0x36ca1c3c41d0bfa) (w 0x11a65fb83a30a72 0x5cc5a4835110fd 0x1e5c2b9846890ff 0xa6c142816f0ca6)) (q (w 0x2f643584daf852e 0x36ce2258851083a 0x2226e1c3c706c5 0x714084806716ce) (w 0x1ed4044c7b9097a 0x1ec42458d130f86 0x14443de850f006e 0x3ac6af89e29b8b)))) (q (q (q (w 0x344c3e18dc501ce 0x1ec43dc84bd0916 0x21fc28887bd006e 0x371628787b502b6) (w 0x1f0c3da80890f79 0x1c9c3828dbf1a26 0xdc3d8874b0916 0x34cc23c40899b8a)) (q (w 0xa6419785cf050a 0x34c0fb4dc78536 0x13c46a18d370682 0x17843e18dc702c2) (w 0x19c0448ba91b72 0x1c146df87bd00da 0x12f4084872700c6 0x122c6e287b90e96))) (q (q (w 0x2c32044c0370f62 0x34fc13d84ab0ee6 0x80c4f187bd19e6 0x12f443f87050c9e) (w 0xdc3d8848b0f72 0x1ed40ad80eb01ce 0x11ec08583868ee7 0x19a436586ad17fa)) (q (w 0x34a42d38d0f0806 0xbbc199861d0a6a 0xdc30082ed05ea 0xe1e06986f88217) (w 0x350c0f681f700e6 0x12f4085829b02c2 0xdc3d887b90e96 0x7b639387bd0f86))))) (q (q (q (q (w 0x7b40da83870105 0x1c1401b87b10e4e 0x36e45d480e707da 0x122c2f087c30ee6) (w 0x371401b87b10112 0x1f0c3b98ccf0f7a 0x1ec424580890bc2 0xb4c3c98dc5006e)) (q (w 0x35345f685e90bde 0x69e17681a68113 0x2f220f6c283052d 0xdbc15d89f11a9e) (w 0x215415684bd18de 0x3184637438781da 0x11ee0768bf90ad2 0x1d1c3928dbf0e05))) (q (q (w 0x1c5423d47738a22 0x36f43b9447b81da 0x2c1c18c83870f4a 0x1c560e284f7006e) (w 0xa0415b832f0fb1 0x17843d5477381da 0x22438a877317db 0x318620f8c028e2b)) (q (w 0x19e420f8c7d0d05 0x86416d81a51806 0x1f6411d80230d3e 0x90461d82b91792) (w 0x3b415684bd0502 0x33ce3ea82ea98fb 0x31f269bc0d30e55 0x3b4140824114c6)))) (q (q (q (w 0x298c5c1877694c7 0x22427b87151792 0x44c4fe85628113 0x9d4137820f1736) (w 0x24d606989348e2b 0x3182531c40916f5 0x2e8c599844b063e 0x2e6e07682ad097a)) (q (w 0x113a630cd13107d 0x347c3934d4d809a 0x353e0af81b3035e 0x16ac0f58c3f0a11) (w 0x14442668d250b6a 0x16ac0c783808b57 0x144426686951a4a 0xe062f487b4831f))) (q (q (w 0x1ef22d5c5e90e4d 0x1540f745b58bd2 0x17a4284897305a6 0x167c2d3856904ba) (w 0x16ac180803d0b6a 0xffc30d86170a6a 0x143c2458923099a 0xf3c21e41ef8702)) (q (w 0x2fc24586170fae 0x35823ebc4d70d2b 0x7bc24d85e9096a 0x2243eb86950b56) (w 0x12ac2f48b0c83df 0x186c1848d3f031e 0x110424586170aaa 0x7bc6a785ab0f5a))))))))) (q (q (q (q (q (q (q (q (w 0x17a43bc418f8916 0x7bc0b487ce83df 0x185c17685350702 0x122c480848b0c36) (w 0x2fc4e68c4e8703 0x122c0f784cd07fe 0x5c00d83408f5b 0x1f3e1af835b076e)) (q (w 0x122c25a84ab087a 0x1a5634a80bf0f5a 0x347a3d6ca8f0879 0xe0434a41b98372) (w 0xdc42c818f0112 0x57e0af81b8831f 0xffc262894f0725 0xe441a48af08373))) (q (q (w 0xdbc62443818726 0x14c645f85308d2b 0x22c0d1836f009d 0xe8c32c86810ca6) (w 0x2edc38783810806 0x1122027c1c50466 0x29a2045c33b067a 0x113c175885107c6)) (q (w 0xcf60408be68347 0x2441378075014e 0x41c0dc8705009e 0x30406380bf0a62) (w 0x4043a580371b7a 0x127c39387b9097a 0xff2027c7bd0942 0x113412b865986ce)))) (q (q (q (w 0x45c2ea814f0036 0x1be404082950222 0x350c03980a702c2 0x1c140488bb704de) (w 0x2fc083810b0372 0x12f401b8dbd0182 0x128424e87270f72 0x143c6dc8ba903ee)) (q (w 0x36f405f84f7009e 0x1ef4080874b006e 0x143c284404f8e4e 0x36cc1b385690f6a) (w 0x13c1f6844f05d6 0xb4c3de81010106 0x17a425e87b90e4e 0x63c6de80c7017e))) (q (q (w 0x1682027c0370112 0x335c3128bfd0786 0x80c343864f10a2 0x58c19a831b062a) (w 0x9ac08381d30526 0x1ee43de87790202 0x30406385e9097a 0xdc42c804f0112)) (q (w 0x320a027c18f0c7a 0x1a841ac40838c8e 0x1e408886e0831f 0xe3a3ebc1370276) (w 0x17a43c948598776 0x90c425404f809e 0x68e0d182eb0896 0x138a175c499121d))))) (q (q (q (q (w 0x1e744ec8029004e 0x143c2e982871806 0xaec4f88d33093e 0x11ec1f6836f056e) (w 0x12f427b8c6f10ae 0x3b418c8855055a 0x65c06744e3838a 0x9ac15d89f117c2)) (q (w 0xdc3d284e30eee 0xc6415684bd01da 0xc64288847a89c7 0x1bb432e86829203) (w 0x64c3ce857b00e2 0x2fe4250850b050e 0x215c23d82b70576 0x138c2ca89010eee))) (q (q (w 0x13dc58387a10632 0x13e02780ed0112 0xe60b481630071 0x3b45998d4d1735) (w 0x13e2ed804e89c7 0x1362491c5e50ee9 0x17843e1494f8932 0x29a602789738bd2)) (q (w 0x1cfa547cccb1075 0xa0401c4af18bc2 0x300a01cc2ad097a 0xcbc14a80390d2a) (w 0x30406380bf020e 0x3b415c82ad097a 0x30ec18b83130502 0x13dc24c85e11066)))) (q (q (q (w 0x29a4044804f15e2 0x18cc6de8d768073 0x110401c87fb08b2 0x6a044c04f006e) (w 0x17643fd4695822e 0x13c01b803914d3 0x13c5f640398112 0x27642d0404f8072)) (q (w 0xc6c18a83310c4a 0x2e6e10d875e8113 0x2ea624f841d0895 0x169c2d2854118cd) (w 0x2f9e3588cc30806 0x22f2624c41f18d1 0x2f9a633c31f0326 0x2146225841d10a2))) (q (q (w 0x2812634c08d0145 0x255c4e54a0581e2 0x273605f89cc92af 0x29da3a6c74d0efa) (w 0x14d44b34a778d1a 0x320e241843692cf 0xa0466bc1990571 0x35362e881529a87)) (q (w 0x10da5d2c32b1749 0x17cc30b8b031562 0x2ac66a487968be7 0x122c1f5848b0e99) (w 0x2f1447188da87d7 0x1ddc290879f0fd2 0xfac3ae474d8f3a 0xb9c175830a91c7)))))) (q (q (q (q (q (w 0x122c3c884a90e0e 0x1ed46c2880c9a93 0x20642f285e11a9f 0x35262ab8d4907d6) (w 0x358652f83eb1445 0x178431785210a19 0x101c24584b30b0e 0x20641f587908a1b)) (q (w 0x15546a48d610a1a 0x143447187428a1b 0x6644d9450d98a6 0x238e2458a708a43) (w 0x299c39f8a670e42 0x5ac1a884e494e3 0x5bc43f8ab098a7 0x2c2c1074ab18536))) (q (q (w 0x3526254870705ce 0x83c2c489710c5d 0x1626254870705ce 0x122c3e98d4910e9) (w 0x1c1c2f28b0c8e0f 0xb9c58447079542 0x186c2ab84ab08d6 0x2b224b8c48b1592)) (q (w 0x25c45038b098aaa 0x1cfa383c48b0e0e 0x18ba471ca6711c6 0x122c69f4971974a) (w 0xb9c2ab830a9a93 0x122c2358ac90c36 0xc2e076892c85cf 0x10f2496c19906da)))) (q (q (q (w 0x36163ec8d61817e 0x31bc4ae831119f9 0xa7c30d4db981da 0x13a424585f29b7f) (w 0x2d1e2038b469b8b 0x33c26dfc48b1b7d 0x122c6cb4cf188ae 0x371e24588649b2f)) (q (w 0x21fa4dcc9b91905 0x12742274dc9818e 0x1d8a6dcc0ed1b72 0x19432747638622) (w 0xa0c142802914f6 0x272c3be829b0baa 0x1cfa3bec1691462 0x1e444e582ed1476))) (q (q (w 0x175425f4a3b8502 0x210c2bc8dcb94ae 0x293c4d98bc51312 0x14d44ab4dcd94a6) (w 0x5a430d861705da 0x71e0e38a4092af 0x83a6e7c36d11d1 0xd146e74dd184e6)) (q (w 0x26a42b581c69ba7 0x204c4ab87a4838f 0x258c2e6884292af 0x2a5654a87469bab) (w 0x2c9a6ebc49d1ba9 0x218a54cc4991532 0xe226ecc56d06e6 0x1eaa1c4c49901b6))))) (q (q (q (q (w 0x376e0b0816914fe 0x377631382430af5 0x113a350c6430d41 0x210c1b685d11a12) (w 0x14ac5e2881a9bbf 0x1a6411f8ac09bc3 0x2b066f08bc51366 0xe441c5802506b1)) (q (w 0x37961b68db89bc7 0x379e06380c10ca5 0x14026a3c6311a8d 0x13b26f4c5d10886) (w 0xb244474deb9412 0x14d432d8a409bdb 0x3d457f465b8c3a 0x37be23b8d0295ff))) (q (q (w 0x36565c082711b29 0x11dc4488d031451 0x28a61648bcb1702 0x1e7251dca3b1031) (w 0x1ddc3c9879f0a42 0x36e45a08a3a9be3 0x1e143bc836d01da 0x28ec1f58d4e9477)) (q (w 0x31ba6a7c63d1be2 0x1de46f8c36d0632 0x7743994df38f0a 0x299c5388df30e4e) (w 0x2b226a7cd4f0c7a 0x353c6fac54f0916 0x37de1dd8c629a9f 0x127c6fcc38f0722)))) (q (q (q (w 0x34943d64dfb8942 0x127439182eb17de 0x14345588dcd017e 0x18f424585ef05da) (w 0x8fc3bb87870ef6 0x186c3c18bc51366 0x18f424582ad0f0a 0x2af46fc47ad9a9e)) (q (w 0x37ec42185d1083a 0xdb403888db1b9b 0xfac28687cd101e 0x143631e85950bde) (w 0xcd4549831513bd 0x1974474825d06a2 0x1d340388b9f1362 0x1e543d087e90f3a))) (q (q (w 0x18f415685ef0a1a 0x14361768d4f0f5a 0x18f43cf83eb1019 0x1d34286861a8e9b) (w 0x333c31e848b0f5a 0x299c391450d8916 0x30f23a6c50d0c7a 0xd4455e89df0ca6)) (q (w 0x28b44d98de10cba 0x1cc43d6c3bb09a6 0x1c45cf8dcf11b6 0x1ccc61eca2f06da) (w 0x18f4533874d14e2 0x14362458ccf0a1a 0x66c1d18d2719bd 0xfb45e185070a5a))))))) (q (q (q (q (q (q (w 0x2e7c46d83450776 0x2fdc517836d1b9e 0x179451d474d8ad6 0x1e2c3c183b50f22) (w 0x2a4a51dc50d0eee 0x1a9c1ac83b502d2 0x74c0cd802b0ca6 0xeec4ab826b03a2)) (q (w 0x1c45cf8dcf11b6 0xdc517836d125a 0x255e245850d1476 0x28ee2f28db90ef1) (w 0x1e0c1b683b50f22 0x24b45c74cdf8f16 0x299c66f8c3d987a 0x149a4abc50d12ae))) (q (q (w 0x257428385cb01c6 0x1e446f9856b1786 0x149e1b6878b1476 0x1ef42f28dcd1075) (w 0x59c62c4cdf86da 0x256c0e98a930336 0xeec66f826b0e9a 0x24b40388dcf11b6)) (q (w 0x2e7c2938cd9145e 0x135c291803706da 0x14344ab85ef05ae 0xc444cf8b808a4f) (w 0x1c042e580e310a6 0x37545e1895d093a 0x1e2c51d87910ad6 0x1d361b6848b0e86)))) (q (q (q (w 0x2e6a4cfca9d0d4d 0x15ac4d481d317ee 0x1ce45c7826b0802 0x1c46e788db0776) (w 0xdb43a68a2f125a 0x149c53384d70c02 0x1e42293c50d12ae 0x1d363c5878313fe)) (q (w 0x1c46e787ad11b5 0x28bc409883b173e 0x74a3d6c36d0e9a 0x20640388c3d1bb6) (w 0xdb43a687ad04d6 0x255e28685270c66 0xefc3af821b13ed 0xfb44d48b5b17ee))) (q (q (w 0x9ac4ab856b076a 0xdb43a68a2f0f5a 0x149c319850d0c02 0x16941df86988e9b) (w 0x68413486791352 0xc5418d83191826 0x2fdc2e5804910a6 0x15ac5e1895d0a0e)) (q (w 0x1e1c3c5879107da 0x31623afc36d0ef6 0x74c201819b0056 0x1c46e788db12b6) (w 0x1eb6135836d173e 0x28bc26b80371076 0x1c466f88da92af 0x7745178cd906da))))) (q (q (q (q (w 0x1eb4319875f12ae 0x18cc01b875f145e 0x1434293874d09ae 0x1e7c1c487328a4f) (w 0x203403881d302d2 0x149c3c2881f04d6 0xa2c64d474d8a1a 0x122c5b686330a6a)) (q (w 0x326c5678c4e8517 0x2ff407188508ebf 0xc4418a831b058e 0x39c08547ad87da) (w 0x1eb419a82930212 0x59c0b18b070f6e 0x206c3e882d70f3e 0x1e14038826b07da))) (q (q (w 0x33dc2ac84f48217 0x1eb625a84ab0f9e 0x42c428ca7f0e65 0x6440b0875f0806) (w 0x2094038895b03a6 0x207c135874d0516 0x148c24585270f0a 0x1eea085c50d0bde)) (q (w 0x1fa46dc428b8ba6 0x2f1431289888a1b 0x2fe43118ce28a4f 0x19e414286468e9b) (w 0x1eec31181a10bae 0x1d7e4fa89988c47 0x344a471c63d11c5 0x248c3a549578916)))) (q (q (q (w 0xdb468485269247 0xbac17349f589a6 0x9a44d442e78c7a 0x2fdc1ba8c1313b2) (w 0x15ac4ff8dd9134a 0x31ba51dc31b062a 0x173c25f4a7f9586 0x2694431862706ea)) (q (w 0x112225fc31b062a 0x2b0e27f844f1b96 0x188c60980c702b5 0x26944318de906ea) (w 0xc6c18a84d30c4a 0x295c0738c06959f 0x249445085790762 0x2d22450c62d14a6))) (q (q (w 0x228649288a1018e 0x37845cf8dc91575 0x2e6e57c82810762 0x1dd2286c50d0f55) (w 0x2e6c28688e31bca 0x134c3dd863d0626 0x352414687068a1b 0x238c3834b9b8c7a)) (q (w 0x18f46a4850d1246 0x2e6c549450d84fa 0x1436286892311c6 0x1e7452f85891735) (w 0x238c55088750fa6 0x3524286875d1032 0x357a286c63d0916 0x112c42d841f0762)))))) (q (q (q (q (q (w 0x193c0808dc08b13 0xdd42c480e70e0f 0x293c25f8ac30a0a 0xc6c18a84d31be2) (w 0x16263128bc4897f 0x12fc00080c716cd 0x16262c48a4f097f 0x2bdc47d8b450115)) (q (w 0x22822c4c5891247 0xb9c5f448a1949e 0x2c5c69284cd081a 0x18f424588a1093a) (w 0x18f44918589051a 0x295c28e45898916 0x14765cf852713ea 0x1474293c06d1509))) (q (q (w 0x18f449181c506da 0x2c5c381451d8916 0x31324facc85093a 0x299c6428a85893a) (w 0x1474245863d13ea 0x14346f881c50b12 0x31c14b451d8216 0x19e4341864705ea)) (q (w 0x210c6ef80eb0baa 0x1c3a2c4cb9f1312 0x37c42c4849d162e 0xc54407863d1246) (w 0x2efc51449238636 0x34fc52f49f58eba 0x1cc424e8bef05ce 0x27d43ce8923190a)))) (q (q (q (w 0x14346f8851d0f6a 0x42c0e2848b0c7a 0x304063864e8a1b 0xcbc1d8829719da) (w 0x302228ec7a30502 0x248e4d2886306ea 0x27d60758375089d 0x195a514c41f17a1)) (q (w 0x36c32d4657818e 0x16e232dc499060e 0x20ca2dcc36d173e 0x2be4286851d12ae) (w 0x2b0e3198de48a3b 0x2b0c3d5865b0e7d 0x179441d451d8a3a 0x2bde28689569587))) (q (q (w 0x2f525a2c4d30b71 0x27d4226841d17b2 0x2d125b3c0eb06ea 0x2bdc4198b670cae) (w 0x134c3dd81c51bb2 0x1434547810b0a3a 0x14d45b646578a3a 0x2e3a547c7e7157e)) (q (w 0x147432b8a930cb6 0x15a4491451d951e 0x9bc06080c7130a 0xbb445f8c230356) (w 0x29cc0504657838a 0x1bc4039808d115a 0x36d449a8b270e2a 0x195a32dc7750916))))) (q (q (q (q (w 0x2d9c32d88bf0466 0x1f0c3ba8833151e 0x20ec38e8dd91876 0x143408589570e7e) (w 0x37bc378465b8a3a 0x1eac6f6873e8e2b 0x196c13e89570f86 0x1476286810b0a3a)) (q (w 0x21d41768d851979 0x1cc232dc48b1032 0xf3c32d879d14ce 0x18cc43a822d0ac6) (w 0x147440c848b16da 0x2b3c25f451d8a1a 0x188a25fcdf1104e 0x293c1ba81730886))) (q (q (w 0x28ec4ff89a51462 0x134c6f884bf0ad6 0x12fe5ac87da8887 0x1dac41386570e2d) (w 0x2d22b1c7390f7a 0x43c327841f01ce 0x19a41778173051e 0x14d46e08c2309c2)) (q (w 0x158c54c8b27017e 0x2d639c882709a6 0x2a6438b8dbb117d 0x6440228109017e) (w 0xdd449189b10ad2 0x2d4003800101d6 0x1ce43de876b038a 0x2d42bc8bc4816b)))) (q (q (q (w 0x110c450849f1be2 0x2d61da84bf038a 0x1ef43d28ded0e71 0x37c405a83b5021f) (w 0x29c1fd8ae6816b 0x261404883ff0b1e 0xcc438785a504de 0x1d7431088bf0356)) (q (w 0x204c2b58df10f6a 0xcc44d4428f8622 0x204c1478b270a6a 0x143428e80b50e62) (w 0xdd44ae428f8216 0xa3c437437581d6 0x42c05a88130ad6 0x26a205ac50d0a3a))) (q (q (w 0x19e413486990a82 0x141c02481a11826 0x2fdc1b683ed12ba 0x14b418d83150ad6) (w 0x686544856b1786 0x31bc4ae8625089d 0xf9c6ae428f81da 0x26244ae80c7083a)) (q (w 0x1dcc3d18af915ea 0x110e5cf836d01da 0x14362458ccd1075 0x25c425d858d1619) (w 0x1d2c3938d19096e 0x2db42ac85e50c66 0x323c6c4451d8916 0x2f0c38e80e30ba2)))))))) (q (q (q (q (q (q (w 0x15063ba836d12ba 0x8c22b1c2831781 0x156c13a807f0612 0x15062a0871d02fa) (w 0x1b4c1c8867d179d 0x14145e984a50806 0x26244cc85d1083a 0x362438e458d86da)) (q (w 0x162424e8d3d0eea 0x163407180eb0ac6 0x1f0c2a0856f0ada 0x14743f388330eea) (w 0x2e7c221850d171e 0x71426b8df50916 0x1c5a221c0b50216 0x172c313849d1b12))) (q (q (w 0xdb44ae8bc301c6 0x14360ff87bd0ed6 0x158c67a82f51825 0x4244e6838e8a3b) (w 0x15e4282851d00ce 0x257431285d50ba2 0xdb458389891332 0xc6c2c4451d973e)) (q (w 0x9622a0cb07190a 0x14363de876b0a1a 0x304c063816d1941 0x5b61b685050b72) (w 0x16261a5806d071d 0xbd4687896b0c9e 0x18940b685d319ea 0x150424f850d0af2)))) (q (q (q (w 0x1ce428e80eb0ac6 0xdb45cf81a1104e 0x12fc58384d70916 0xbd457d89a882db) (w 0x5b4221450d84d2 0x42c05a8df5038a 0x1b3c2c4864682db 0x14ac1f384a517a6)) (q (w 0x12f44ae844f083a 0xab407687a315ea 0x1f0a221cb9f06da 0x2a4c5c78ded1832) (w 0x684087451d8886 0x5b428e8df1097e 0x42c05a8df5038a 0x255c25b8d46816b))) (q (q (w 0x2d424587610e66 0xb9a087c0b5104a 0x2b242aa8cf70956 0x5b6146848b1a7e) (w 0x100c1348a6d17f9 0x2241c083350b36 0x36cc0838233093e 0x2fc06080c70a62)) (q (w 0x207c1f6848b0ec2 0x1f4440d873302da 0x22605a880d021e 0x21fc08480671b5d) (w 0x5b440f83ed0112 0x203408787d11036 0x253c3884089816a 0x2d4399816d017e))))) (q (q (q (q (w 0x22b424e8d8885cf 0xb9c43f87111b66 0x36d449a86fb01f2 0x122c3b0808905da) (w 0x1ccc0b6881f07da 0x2c1c3db87d11036 0x2d4406810f0216 0x56c43f8d5e8113)) (q (w 0x3ac073810113c6 0x206c0b6881f0112 0x2d4406810f0fa2 0x18f453387328113) (w 0xc1c06d8a98821f 0x2243cf810f0e66 0xfcc67b4089816a 0x2e9425d862f099a))) (q (q (w 0x1ccc3198761096e 0x122c0448b6d0ab2 0x43e05a8825016a 0x163c1f984b518e1) (w 0xc9c048826f04b6 0x5b66fa8d9b0356 0x163c37d80f51b51 0x6ac193825b00e6)) (q (w 0x2441378bb7005a 0x1c440b681b919fe 0x122c3b080bf020e 0x163a0b6c6211bea) (w 0x9bc5db825b0812 0x6e60d583270122 0x424388806304b2 0x37d4245876102da)))) (q (q (q (w 0x77c3d6416d8c42 0x6e45078d8903ca 0x9646fa876103fe 0x1d840b680e30e22) (w 0x1ccc3db86210916 0x43c044810b160e 0x604428410f816a 0x42c044810f0f3e)) (q (w 0x42e0278089816a 0x29c2087c31908f5 0x2a145d1416d8c7a 0x299c245816d0632) (w 0x2220b6c10b0c7a 0x299c0b687270bd2 0x2f220b6c10b0c7a 0x17843c841b991e6))) (q (q (w 0x96e4478af083bf 0x22415682d5021e 0x17bc0b685250216 0xe06344872285cf) (w 0x74a1f9c3070b55 0x5843448071127e 0xb9c1c083f30552 0xb9e0b6810b0112)) (q (w 0x2240ef8b83171d 0xe0606d872283bf 0x19fc234823f0351 0x29844ad864f0ca6) (w 0x1cc439c826b07da 0x3364038810901ce 0xe045c181a98fe6 0xb9c05f80db03be)))))) (q (q (q (q (q (w 0x22427b88fb02da 0x36c0ef451d8216 0x147408589b7017e 0x36c0d4838083bf) (w 0x77c08782e7017e 0x1494085808909ee 0x5b659485ef02da 0x6a610582071701)) (q (w 0x42c0448b9111c5 0x1a04548865283bf 0x1b4271862508d2 0xfb41c381090d3e) (w 0xa740f542e781da 0x101c284871f187e 0x2e046ca8a110b0a 0x2f2c0d4803d0a22))) (q (q (w 0x17a43a5403d8c7a 0x6a401e861a8353 0x144431e81df021e 0x42c24580890882) (w 0x344c39f403d82da 0x2a6439f41a9860e 0x42c24581a910ea 0x9a42bd41a9807a)) (q (w 0x1a0454686830dea 0x7840d282ed0cf2 0x134143852b047e 0xaec15b8bf90942) (w 0x43c18c885718de 0x22427b80ed0352 0x6a60b681c50216 0xfcc5bb8a990e4d)))) (q (q (q (w 0x5b408580890352 0xb9c57841a9807a 0x12f439887390e6a 0x36c2d584f7055a) (w 0x22401e81a9017e 0xf60b681c50216 0x5b630e84eb0551 0xab416a888f0e45)) (q (w 0x2a320d4c10b0bde 0x223c0d4825b127e 0x2242f782ad05aa 0xf41768ccf0216) (w 0xab416a82a50916 0x1c9a0d4c10b0bde 0x2242f4810b060e 0x7bc04441df8352))) (q (q (w 0x74c13585b483c3 0xaa40b081e100e2 0x122c0d481df10f6 0x6a6044803d0216) (w 0x6a406d80bf0371 0x6a406d85ab0216 0x1cfa0d4c0890216 0x1c9c2878307021e)) (q (w 0x2de40b681b9860e 0x42c36085e10916 0x5b6044803d0352 0x1ce20dcc5e90371) (w 0x13dc39f8319070e 0xfa439380bf038a 0x17840b680db0372 0xf40d4810b1bea))))) (q (q (q (w 0x37543c8403d8112 0x42e2f984e88113 0xf40b6cdc50f19 0xfac67841a98c7a) (w 0xfac40a41b98c7a 0xf431e81a90372 0x5a413581d28353 0xf440a88370373)) (q (w 0xf40b6810b00e2 0xed441f416d8916 0x18cc40a81df906e 0xf40d4816d0c76) (w 0x42e31d810a82db 0x122c01e816d1042 0x5b41e487a682db 0xf439d416d807a))) (q (q (w 0x7860b68a670353 0x115c2748dbf136d 0x20820b6c16d03c2 0x18f4319881503be) (w 0x5b601e816d0c76 0x1de20efc28d009d 0x13a0f0c7910632 0x18ec2748b231b7e)) (q (w 0xe2439d425b82da 0xf412d816d009e 0x1a0c177829482db 0x694601867902e6) (w 0x27c415b80f10762 0x78c281117a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8120885333),(5,1805979735667294212),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,85771705958532),(16,761166616981053492),(22,936845489248256133),(27,16979255381),(28,1139537711398051893),(30,139102516093015),(39,139103724535895),(45,67624193400852),(46,279808000370424893023302664236),(47,121502813560914),(50,391858250309730311),(52,26391030841351),(65,2068969203979667413389927084244996),(67,307041169597790880169370075156),(68,76772988160501108053827624),(69,6308945987),(78,986372990856986758),(86,17614360195764021198591594200123359236),(88,155037179535383),(90,9335088446317437706327),(103,25389877416323669033009156),(119,116562259910788),(120,17614340000019892293831591029203386408),(133,1139547610225017045),(135,1044962115666501687),(139,999920078253432979),(141,102814404739219),(142,122060556427451),(151,139103053447220),(158,5792975780109901430917),(169,8117526740523471880228),(170,222108194734179),(171,218259904036963),(172,224307217989731),(173,55528894341140),(175,77380587548290036698243229),(182,1139536064345866327),(186,10773132750418941878276),(187,10773348923201055662084),(188,10773348927599370608644),(194,828761848849604741),(197,810742502202318980),(198,1026918033095172228),(199,14315123807345938309124),(208,38387564200843729460183080),(209,314470623664994976676175855620),(211,1139531659587747901),(212,1139547059462045783),(219,7010591510958125006983),(220,508962286787174408),(222,9371945897975350673543),(223,56630687998007),(224,1035923583082487942),(225,1035927981531652230),(227,4685981960860659916841),(228,4685981961960171225126),(234,88255274563518880117227524),(235,262474118076930293647676858374),(236,69827377856572),(237,563017031214809165),(238,572013783363805225),(239,139103723774005),(240,1144014372185038888),(246,32989308690452),(247,127004867739688),(249,88255274419400942389723140),(251,76472675441738631538253972),(253,100616589066280),(254,1806001728584532012),(257,1819524075560099884),(260,4685981961960171290686),(262,563017029469773901),(263,102266259734690),(276,77380587588826831726772405),(283,56628540219439),(286,30239925592079),(288,30240126828564),(293,62871780360216891752513671),(294,537330359618613449152261136518),(297,72846599139315178533879943),(298,572025879736934494),(300,76473007690303589288525981),(318,56630687809591),(325,56629077106735),(327,572013783363928119),(350,311994441502579288907440308268),(354,3394583752918373408805),(367,55531042127925),(368,118478530806414892184436742),(372,9371945888628964769934),(373,1139532766214004893),(383,1139514621721690274),(389,47833453879334),(400,38085074311363111413989420),(402,140200551743650),(411,80273342496835),(412,122105418752059091603234853),(414,564567156693232331873968038020),(416,887298196832829572),(417,896305396087570564),(426,1842018981268070406),(428,11953940565911115702276),(432,116561924366468),(433,125358017388676),(434,125358554259588),(442,60480052453383),(443,12027736550504854511622),(447,126458200178887),(449,1116993323036344440),(462,191323345494095),(465,15053020595190753755202),(467,923326993851793540),(469,4501446958981254275122),(470,932334193106534532),(472,55528894382125),(473,986377388634980484),(474,572019281996062807),(475,119860593524899),(489,382843355748802580),(498,38387453479846891496267846),(500,1031427681043259561),(502,69826572378191),(507,1144045712428294318),(508,918843738142515350),(529,14647120165776485146642),(536,21103644531929143198848045331077283846),(538,4612194981816908029993),(545,69276145475639),(560,69825297096755),(571,105015642783906),(572,262463237855265752722788368388),(573,8560329651539981877303),(579,1153060607526084765),(589,1153060608197370013),(605,140202498285725),(606,1491011),(607,131949919002691),(618,216060880781411),(620,626470203840285489743646589073),(621,3726688205987186515988),(628,139104932765880),(636,8389484597),(646,4685981958108524986413),(649,46733808074805),(655,55531042127892),(656,463926292795285545),(659,6778568709),(665,8523726907),(676,13429734148748914294828),(677,9445849980507434696789),(678,13429788191944442740780),(688,1135039063399366828),(689,30225580726324976785965062),(690,1135039063399170220),(691,1135037413527748780),(701,13503521126143398363182),(702,13503584177088541343790),(703,13503584176538181550126),(712,1144046262788341934),(713,1144045712428351662),(721,4169450593401734242312),(726,62129655373872),(728,132505178374196),(731,117110270566547),(732,255045269985399631134366679044),(733,46730720731144),(734,8560320664684377120860),(758,68727664844845),(760,2150190453584401461496005454520324),(801,1751936540138848260),(802,9187298302801423802420),(803,1769950938648330244),(804,1787965337157812228),(805,68725651447861),(806,1751958533056086060),(807,1823994134176776196),(808,3318039),(809,1842008532686258180),(810,59380406575172),(812,8781650092566124806215),(814,55528357437448),(815,262470492037476332793191841836),(816,88255274414892394825711620),(817,3219739),(818,141304357945456),(821,3350811),(823,3252517),(824,270245118056177705),(826,3350821),(827,3186983),(829,3252519),(832,3350823),(833,1769972931565568044),(834,14646976032994075500562),(835,1783483730447679532),(836,9335079421529151479956),(837,1819512527466643500),(838,1842030525603495980),(840,3350833),(841,14499402080404399087634),(842,8191345273908451582099),(843,14352044320389790793794),(844,14499618272979467206722),(845,16711385214),(846,999917878962077831),(847,47832446869511),(848,1463706163987136516),(849,3252549),(850,3318085),(852,3285319),(854,14942340130748496445506),(855,138554573168781),(856,14610298737421724516418),(857,824258248953725061),(858,47834460241940),(859,8389492795),(862,572013782222954537),(863,3318097),(865,1148557004073312406),(869,3318109),(874,3318111),(875,1139538264442970285),(877,80273342496875),(878,756685010740740136),(879,1026900988382969956),(880,954843394345042004),(882,1134987379439861884),(888,1143994578694602878),(889,1080944183911415920),(891,963850593599782998),(892,819735405523927094),(893,1035908187637710950),(895,80274013601924),(899,2150185501824244297445361305305092),(900,88859848225856477404135430),(906,5152187656576683996151812799365246),(917,810728206269186100),(923,67627347927078),(928,136351858475049),(930,15053034108739421585474),(932,1153054010255270033),(934,314470019054515717622022332438),(936,125907236061293),(937,68726255427661),(939,968391030020956309),(941,59928753053766),(943,463918594536169494),(945,1153061699789250623),(947,8449491595200794959964),(948,2287666511357753499685),(951,110016271317446433922424869),(958,30528586976008776435769385),(964,1139536614571483293),(971,2150098844208105591415719610859524),(977,56630687752199),(983,2150098844208105591415721020260358),(989,56631426015279),(995,8412544059460069523593),(997,1117012568181407864),(999,1031444175731146949),(1001,140754468700333),(1002,1044962114592628775),(1003,544757697290689814531754999892),(1004,32989040254996),(1006,59928551669828),(1008,1116972980930379896),(1010,2048766033420227578026672261546020),(1012,1035926876180766772),(1017,47831507435527),(1025,140203907670199),(1032,1328620168083259436),(1038,62128782958640),(1044,418881500093194260),(1046,2150187974379703077300932383662086),(1048,980486293956976729561779175490),(1050,123616465476733269268643844),(1057,56631157776466),(1058,69827377741886),(1059,1842034377115516977),(1060,563009333223923780),(1061,69825297276990),(1062,46733271195701),(1063,46733271162933),(1065,572024230469492798),(1066,67624126308374),(1068,44535388880904),(1069,51682885394454),(1070,34088551882774),(1071,1117014217448464504),(1072,5192886172401683367290121199845428),(1073,60480052568134),(1074,1153060609002873052),(1075,12950091770787864870978),(1076,1135026966891733116),(1077,454914145604108324),(1078,1044961021859758229),(1080,5839020053),(1081,69827176415287),(1082,140204712886460),(1083,2875675),(1084,16711139414),(1086,959370087072440467),(1087,55528894136325),(1088,238718270792957957),(1089,1139529467276009619),(1090,105015844151461),(1091,9445872508950931939516),(1092,9445872508949925167261),(1093,8892267487367984693388),(1094,1139511872942481556),(1095,1139527816062607517),(1096,7010591510958125162646),(1097,1153060607593250925),(1098,1148554259388268664),(1099,1153060607727698133),(1100,9445872498505303064781),(1101,46733808001044),(1102,140204712829116),(1103,140754468380829),(1105,14429741110),(1106,69822679760934),(1107,13540387581146570522690),(1108,2271904730338006202848682145497134),(1109,441403896880578610),(1110,779215654804922503),(1111,140754468692184),(1112,32989040255012),(1113,117111142457365),(1114,563012082606768164),(1115,103912238432364),(1116,139102919516317),(1117,495452588020785190),(1118,34088551882790),(1119,1139514621251829917),(1120,626464158473250091408106291333),(1121,486444291267928132),(1122,846777897163399315),(1123,69827377856604),(1124,69822679785510),(1125,68725181440053),(1126,68723033915412),(1127,8855464076159572877366),(1128,47832917008422),(1129,62125158744072),(1130,68727664943149),(1131,563017031214342189),(1132,38388007008284184792236081),(1133,5369282601),(1134,8412535003326976540692),(1135,55531511914578),(1136,8560320664684242878556),(1138,67102135280663800927461526),(1139,55531042119757),(1140,4698177577),(1141,1026919676791791668),(1142,38387896282777701094899756),(1143,1026920776303419446),(1144,563017029805252677),(1146,819754093932625941),(1147,563003834994483255),(1148,46732935602212),(1149,1777731),(1150,1031425481885720733),(1151,12282200184),(1152,8892371067959182549047),(1153,6641584539998488272936),(1154,563009333223923732),(1155,563012082606972988),(1156,851279847053607069),(1157,68725651431484),(1158,563000536661000252),(1159,122060556427421),(1160,382843355278901268),(1161,92370050818182),(1162,101167217877140),(1163,46732801359908),(1164,391851654649405462),(1165,139102651064453),(1166,69825297047590),(1167,104466222637213),(1168,11275468809),(1170,69825297104947),(1171,572008833883758630),(1172,67625669918740),(1173,30240126844950),(1174,56630687752233),(1175,1044961021926867077),(1176,68727664902197),(1177,55528894308390),(1178,990909028627619987),(1179,7674638263315883761806),(1180,563000534983155732),(1181,86321730322579),(1182,454917444138770437),(1184,990912327162503316),(1185,122055791108238),(1186,563017031214735452),(1187,1135011022027194523),(1188,9298019301845659517076),(1189,69827377741879),(1190,127558718431396),(1192,139652809531518),(1193,127558718095469),(1194,100617394569268),(1196,8855473082259450224692),(1197,3221561382),(1198,495452589698629654),(1199,139102651064516),(1200,936845491261546632),(1201,572024230469492830),(1202,8117414164280441471121),(1203,125905088127045),(1204,8117414164280978415764),(1205,314470321470415540720478142508),(1206,139104395632797),(1207,495452588557656105),(1209,15503179830),(1210,88859811120683203371794438),(1211,69827377872990),(1212,1153054010657931471),(1213,140751985631440),(1214,1153054010255270095),(1215,1153041915627364509),(1216,563017031214735420),(1217,32039670540121858879045636),(1218,8781474434586324025489),(1219,69827377725500),(1220,56631157776406),(1221,109408319979558),(1222,139102651064468),(1223,846777897163235461),(1224,127558718357541),(1225,1153060609002873020),(1226,8855473099851636269140),(1227,1080981565830127687),(1228,56630687973398),(1229,56630687997974),(1230,60480052453414),(1231,1463717712080592900),(1232,1135011021691650204),(1233,1031425481885515909),(1235,47834259185671),(1236,572019282331623472),(1237,131951059410985),(1238,999900284628361366),(1239,1085464276951466120),(1240,56631627399206),(1241,56631627538470),(1242,8781650092566125265041),(1243,139102718173332),(1244,633901773269419509667948331221),(1245,69827377872958),(1246,572019281995980887),(1247,125355601207437),(1248,309519165997544756919495245870),(1249,139104932561053),(1250,98966516506685),(1251,9445818455310043119823),(1252,9445872508401713086677),(1253,454896551270432809),(1255,4612194980714644938793),(1256,69825297080375),(1257,103366442524805),(1258,9371945888629166096526),(1259,563009333827960868),(1260,279807395833728110513388732462),(1261,9408956491259765301368),(1262,56826302738913760392159300),(1263,2150190453584585897409895756611588),(1264,1787965339640979460),(1266,64079746868077093224218708),(1267,495452590638030889),(1268,4575301489270905651248),(1269,118209647976595),(1270,103366241058837),(1271,68726255394893),(1272,47832917008403),(1273,4161200147),(1274,56631157776391),(1275,3221561380),(1276,990910679572979869),(1277,1139529467276206237),(1278,8117490733720444027025),(1279,572019281996062790),(1280,69822679752751),(1281,55531042111529),(1282,391843407506776071),(1283,1144034165945630846),(1284,130299712094288),(1285,1121528812863422633),(1286,9371972879435973804068),(1287,828762948495548566),(1289,563012082607079492),(1290,16912310332),(1291,572025879736918076),(1292,76170739305852197136924732),(1293,120960776314901),(1294,8412706206640183353501),(1295,8389484636),(1296,68725651243067),(1297,981897982156013608),(1298,1117010915222388856),(1299,69827176046639),(1300,6308945939),(1301,4095641094161963606038),(1302,463926292795170823),(1303,548905),(1305,463909248687333417),(1306,2555860942180513008015369606545454),(1307,68725181653069),(1308,8389361723),(1310,56631425687559),(1311,572025878461669447),(1312,59380540940324),(1313,62129789599807),(1314,56631426277455),(1315,54429986775062),(1316,77380661380308928101482672),(1317,59380540940356),(1318,55531578957860),(1320,51132660031496),(1321,8523595835),(1322,454917444675936324),(1323,56631627014151),(1324,563009333827764284),(1325,108312969494662),(1326,22542538678277),(1327,1026940575633997924),(1328,55528558764037),(1329,8043735294171023548500),(1330,972895727079120967),(1331,1153060607123431581),(1332,136903425769556),(1333,7181475908),(1334,69826370846779),(1335,1085481321462112396),(1338,2271899778577775274351287710793772),(1339,277332120402588641210264829996),(1340,1135026966690889852),(1341,1819512527466668073),(1342,1139510222534189204),(1343,4685936913316762279958),(1344,981902380337037398),(1345,50583642480708),(1347,463901000940683272),(1348,572019281995948094),(1349,1026939476591673476),(1350,69823015346224),(1354,103366442377268),(1355,117110136283270),(1356,76473413554718501531525268),(1357,8892267488467496321164),(1358,1842020080779714564),(1359,8117490733720443977873),(1360,1153060609002741965),(1361,936845491261546636),(1362,1085481871150817420),(1363,7859141737249185743005),(1364,792713258406576263),(1365,15089670863666976956420),(1366,68726255534157),(1367,999917878492373149),(1368,262473816915476627055050080276),(1369,1712195),(1370,12027736550504988786756),(1371,56628540227631),(1372,463901001544548359),(1373,17614360195764928077450771906454241284),(1374,56631426162767),(1376,38217860739756093822885803305158148162),(1377,131953677287536),(1378,17614360195764928077464284904494039061),(1379,563012083211083824),(1381,563012082606833717),(1382,55531042029576),(1384,119860593524892),(1385,130298906689604),(1386,62129319985231),(1387,572019281996005438),(1388,9445849979407117680760),(1389,1085495068914524333),(1390,6678478045741919027240),(1391,68726724976693),(1392,262471701406067351385574752260),(1393,563012082741321796),(1394,55531914567716),(1396,120960709206164),(1397,1035925232349929606),(1398,1153060608667197628),(1399,2535581007851702181243768159764486),(1401,52232909922324),(1402,47834259308599),(1404,5839020087),(1405,490925348289396781),(1406,5704802357),(1407,1144014920800567422),(1408,563012082606710825),(1409,120960776315013),(1410,114906549305385),(1411,69824827285557),(1412,139104395952333),(1413,1153061708514443439),(1415,307043285808307049324398362690),(1416,136351723798648),(1417,140754602885328),(1418,1153054010657964177),(1419,1139543211775852689),(1420,1153043564894740625),(1421,113812205592726),(1422,5839020054),(1423,9194487876),(1424,103907406004244),(1425,139104932765844),(1426,140754603065534),(1429,118211795779732),(1430,14429438019),(1431,140754603065407),(1432,548885),(1433,423386197419933718),(1434,122060556402769),(1435,69827176546359),(1436,572025877991907383),(1437,572024230469492791),(1438,1139543212447015076),(1439,69822679760918),(1440,69822679785494),(1441,572025879736934455),(1443,1153054010523713743),(1444,454892702778163205),(1445,1139543212782297220),(1446,1153060607727698077),(1447,1148550411030593681),(1448,120960776274127),(1449,118761551274132),(1450,139102919516314),(1451,1135039063399170237),(1452,69826572509251),(1453,62129789599785),(1454,68726725247029),(1455,68723033915428),(1456,8892253978219175354504),(1457,1139543212245295261),(1458,77380661380308926557970608),(1460,13503584177088541343783),(1461,140204713017564),(1462,140204713017557),(1463,120960776274015),(1464,7674638263316420632718),(1465,262474118076966323544475885574),(1466,32988906012695),(1467,846777347407683732),(1468,1031424932129874068),(1469,981901280825409620),(1470,9408654724793481052317),(1471,923324245609709713),(1473,47832447131668),(1474,1153043565163176081),(1475,17614197983535865760865219207527497748),(1476,62129789599789),(1477,121510263562405),(1478,2150170653798250262905154383044652),(1481,1085497268072390820),(1482,1139547611097506012),(1483,936844939492425864),(1484,563017031214538822),(1486,15089819494550180372486),(1487,6912925715),(1488,423386197889835030),(1491,170161456337575601869779096912309474443270),(1492,69825095983126),(1493,17946728128607861300258957993254961196),(1494,563000534513369133),(1495,14315123785353289572356),(1496,9445849980507434696916),(1497,68726255427637),(1498,77078171661973341225738360),(1500,68723436593188),(1501,140752254075087),(1502,121504558719036),(1503,959367338091946117),(1505,60480052543575),(1506,60480052568151),(1507,990909025942634566),(1508,47832446959624),(1510,54432000286740),(1511,10846928735012546469897),(1513,38085074455495893286748226),(1514,9371513495230343659596),(1515,508962289807368260),(1516,62129185644621),(1517,47832447107091),(1518,563017029335531597),(1519,7584178217),(1520,26391030702085),(1521,14315123789751604518916),(1522,463922444504588329),(1523,8032148673972105493696688343695401),(1525,74960153031586150884679800),(1526,127005673635892),(1527,1153054010657841309),(1528,62127776063527),(1529,68727664771117),(1530,262470492037476332793527459884),(1531,69826371084375),(1532,572017629976780822),(1533,382851053470777349),(1534,2576128491667288936085707345477676),(1535,119860794368133),(1536,1080990362929848399),(1537,252559716987521837668862312452),(1538,12876304794493026664514),(1541,56631425810439),(1542,10847144917140509089798),(1543,136901412503606),(1544,16711139382),(1545,262460819745340580137078677510),(1546,572017631654699070),(1547,16711139430),(1549,495452587550883862),(1550,454892702778335252),(1551,116558701961237),(1552,1067474069576982676),(1553,262473816140686350512724017158),(1554,32039965719555534293139522),(1555,51682885648391),(1556,572024230469533775),(1557,69824827506767),(1558,572019281995948054),(1559,846777347407683748),(1560,906210496653181138926179958844),(1561,92915846799445),(1562,990909029164687493),(1563,572025879736934462),(1564,277331515939669825596911108140),(1565,47832917008437),(1568,454892702644117512),(1569,1319612968828518444),(1570,463904850171043881),(1571,68726725238869),(1572,51682885427219),(1573,46732801130504),(1575,5369266217),(1576,55531176370196),(1577,55531914207237),(1578,16710983782),(1579,60480052453427),(1581,463901001410486280),(1582,140203907580049),(1583,56630687957060),(1584,76473708756675124897235064),(1585,33853834064321745236099138),(1586,55531041947701),(1587,571987392802971689),(1588,936828446482432135),(1589,277330608654910225075193528328),(1590,47834460635191),(1591,47833453936695),(1592,1153043564693422237),(1593,68725651497020),(1594,120960709206224),(1595,33853834064321745101840450),(1596,55531914371117),(1597,68725584339004),(1598,3763527634444456624148),(1599,11073355817),(1600,14647012043646870560774),(1601,1139531116745236676),(1603,118211795878045),(1604,62129655373895),(1605,14905203422929881440260),(1606,68725584339012),(1608,68726255476821),(1609,69825901322327),(1610,4686036006805369921598),(1611,283753167957860360),(1612,17613609726801645310645872814238875652),(1613,62129655382057),(1614,62126568210473),(1615,2150158270771006118243477641109550),(1617,68726725271643),(1618,29140078370836),(1619,1153060608667254845),(1620,563012082741321813),(1621,490917101146767368),(1622,68727060545581),(1623,37480611536681379444654146),(1624,1117012568382251128),(1625,14647106646730057334788),(1626,572019281391763503),(1627,7305658333200229924999),(1628,12282257510),(1629,563000534983155748),(1630,125352782102582),(1631,1153054010523713681),(1632,16912310325),(1633,14610330271413866733609),(1634,13429788191944442880044),(1635,119688268305299409180672066),(1636,68726725247027),(1637,140203839586358),(1639,139104396026076),(1640,43985162919943),(1641,69827176136751),(1642,20605326119331164229889256190315462700),(1643,463901001544704022),(1645,1157564204669861942),(1646,1085497268072390852),(1648,6375989316),(1650,10773389486384832880644),(1651,17114095718),(1652,981897982156111924),(1653,855785096552431751),(1654,1819512527802261548),(1655,69827377356839),(1657,574473998380395573308752715798),(1658,2028404387190916764624879892971526),(1659,1035947774888738918),(1660,4612172457768235868181),(1661,1135007721545826428),(1662,1153061707239112815),(1663,76472675441733133644497041),(1664,101167217795220),(1665,855785096552456327),(1666,14905541237437054664757),(1667,140204712624285),(1668,88859848212345678522023959),(1669,59243416400319521383055493),(1670,837766848812695697),(1671,1819512527668027438),(1672,56631627382820),(1674,1153054010657964239),(1675,792729751416569992),(1677,1139543211641602193),(1678,14610298718178458845228),(1679,9445872497402972487837),(1680,563012082606972981),(1681,4612194984565687418948),(1682,1139543211775852751),(1684,69826572550191),(1685,136354408792184),(1686,32039855016569794759639046),(1687,262470492295757778017409187846),(1688,51132458647620),(1689,572024230469156911),(1690,47834259292167),(1691,64381941429492603098791988),(1692,51132458631176),(1693,1476558855),(1695,139104395952335),(1696,77380144848943670346776751),(1697,463901001746030614),(1698,8560320691076481851556),(1701,262470492295739762522475110406),(1702,8117526740523471757348),(1704,121509860581523),(1705,136901278089268),(1706,999920078052515985),(1707,262473513614020486333089488900),(1708,9150292210922579591288),(1709,623994323909329231776048251037),(1712,120960574849045),(1713,9445818463007429435537),(1714,3136216737647807332357),(1715,76171182140351089174880404),(1716,2535563671855448907461402672087084),(1717,136353469276280),(1718,9445849979407519645781),(1719,1153054010523713741),(1720,16710983734),(1721,47834460512309),(1722,136354944974902),(1723,140754602918104),(1724,262463237929061735117369688068),(1725,990912325082054796),(1726,990878239617548349),(1727,508967235126427693),(1728,16710942774),(1729,62129655382077),(1731,837764099563708551),(1732,67102135271651103778979985),(1733,9335047913926496157736),(1734,1085481871150817416),(1735,314468809833471633322033012780),(1736,77380144848956864553672879),(1737,314473646016437503046470615084),(1739,9445872508401713062097),(1740,136905304817776),(1741,1153060604506030237),(1742,56631157776469),(1743,56628070391815),(1744,69827176570927),(1745,727939572700690847966047551493),(1746,8117526762517462917253),(1747,544741073195570517879846666373),(1748,113812205387921),(1749,62127776047141),(1750,860289795288826018),(1752,140754468643004),(1755,139103053717710),(1756,9445881440274957778999),(1758,16980353108),(1761,125358352932996),(1762,1153060609539735765),(1763,1153060609002873045),(1767,56630687858729),(1768,8892168410377017901201),(1769,108308808261673),(1770,572019281996005463),(1771,1004372543476129879),(1772,508963389520404559),(1774,906210496653181138927253831743),(1777,11953940565911384195142),(1779,1842008535035191302),(1780,495452590235639891),(1781,8560320682275623518288),(1784,69825901289527),(1787,33853834064321745236041794)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6963dc85eb1001 0x268a12dc16915c9 0x14ac28142e781ba 0x14ac28043818a5a) (w 0x64c64c43878a5a 0xf2629a89308713 0x35521f5c47d0871 0xf0c2a443f3896a)) (q (w 0xf742e8844888d3 0x278415c44e3957a 0xa0406080c70712 0x149623f84ca8a3b) (w 0x11fc2f788b91761 0xf422c452d85d6 0x14b439785ef0a4a 0x14c4229872c8a63))) (q (q (w 0xcb2296c5250a5a 0xdc3cd453184ae 0xdc37045418f32 0x543ac8589807a) (w 0x26da2c6c0190022 0x163e229891b01be 0x18a22cdc34d1495 0x12c426645ab8e6e)) (q (w 0xedc1a0895e8b6b 0x2ffc5bd80170036 0x12b458c45f3881e 0x18be25385248c47) (w 0x138225dc4850975 0xbc45fe417182e2 0xbec33844e185f2 0x329466987ae8caf)))) (q (q (q (w 0x19a606d8ae88cb7 0xc64338c5e30de1 0x1ecc01b87b08cfb 0x14b6255852c8d83) (w 0x153634686eb0a99 0x13d238fc2f70669 0xa5c0b085cf0792 0x147a1e4c2f70536)) (q (w 0x150212dc25b0ba2 0xeda3b9c79b007a 0x2fbc4be84cb0902 0x290410b81cc8f5b) (w 0x153c5c9485182ca 0x21be2078aae90af 0x21ee20e845d0891 0x3092450c3c11a61))) (q (q (w 0x219c25148e3878a 0x23ce18c8bf890cf 0xe2a491c15d09dd 0x13ca49fcabd06d6) (w 0x153c279494f8ab2 0xf8432f495782ba 0x67c1b8850692e3 0x273620d842a934b)) (q (w 0x10aa4f1ca9f0dfd 0x5744a64a119216 0x28c62778565129b 0x57400a8a97054d) (w 0x5741008a309477 0x293e06f843a9463 0x29c63a38a970551 0x96a539c31d14d9))))) (q (q (q (q (w 0x14f4424425b8196 0x29f43a34a85868e 0x57405f80cb0e42 0x173c303829694fb) (w 0x2a4620784d0951f 0x1dd2549c48d0039 0x177c37c4abf8bb2 0x176c37d8b431593)) (q (w 0x2afc00a80110032 0xf1c0554abf8ee2 0x2aa567c36107a2 0x13cc2b286af0796) (w 0xbdc53843cb959e 0x29c60ae801505da 0x5400880190039 0x1d646eb84ca959f))) (q (q (w 0x1bec2ec85dd0eea 0x5400880190bb6 0x2afc24584570c76 0x2b9e2ef82d095cb) (w 0x11542588b4d0039 0x2b943aa80370dee 0x4400a8abf0c76 0x11f42654abf8032)) (q (w 0xf2a578c4a715cb 0x2bde16a81e503c6 0x18342fb85e30ee9 0x12c407784cc961b) (w 0x14d427985e30c82 0x1654508846d161a 0x4455f860102ba 0x3be3aa89070eba)))) (q (q (q (w 0x2de413f80770795 0x2fc68086ff15ee 0x241c3ae8a3101de 0x8140ae82010b2a) (w 0x4455f86010eaa 0x1bfa077c0150032 0x1b64251427f95ee 0x2bcc40e868d0797)) (q (w 0x1dd42fb88451a66 0x11043b2832f0bca 0x1b7413582f905e2 0xaa405f827f185e) (w 0x8042ca8a31152a 0x18043aa828d02ba 0x5400c8011157e 0x284a13fc0ef05da))) (q (q (w 0x28461a6851f0ba2 0x1b7c176815d13da 0x9fc00a80110032 0x21a077c75501de) (w 0x167c2e6846507ba 0x14d42b5885315ae 0x19f42f3861d0df6 0x124c3b2874f0df2)) (q (w 0x1dc4683877514fa 0x5400880190eaa 0x3bc3b883070bd6 0x123433440ef959e) (w 0x3be56780ef04ff 0x1b7416a8dcf1971 0x19a600a80190022 0x17dc18c88d91519)))))) (q (q (q (q (q (w 0x1dd42218ce691b3 0x19a416486f911b2 0xaa4176843d068a 0x1b8406d848d1476) (w 0x1d642c48771000a 0x1f840ae8acf01de 0x5400c8011157e 0x4ec04083b681df)) (q (w 0x1c8425d848d1b52 0x1dd418880bf0dc2 0x2c1c61d87d9109e 0xbdc22086f901fe) (w 0x6400a85890ee2 0x1bfc2f28a138022 0x1cac1058201061a 0x2afc3f0858901de))) (q (q (w 0x28c600a80190022 0x193c20e849f184d 0x31c06580c108ea 0x68465c4a958d96) (w 0x13cc1a28d350cb6 0xc3450982ad02ba 0x26043ae820b0402 0xa5c2ea86ff0a6a)) (q (w 0x17dc306853d152a 0x1dd44c387651a0a 0x1dc417b874f1462 0x1f84077872b0b12) (w 0x5400c8011157e 0x8062f186f68343 0x6400880150342 0x102448787ce861b)))) (q (q (q (w 0x114c25884370dfe 0x68437b8c87091a 0x196e00a80190022 0x1832449c89309bd) (w 0x284e29a86af1afa 0xd841e88d7d0a25 0xbb44f143d1868a 0x44077872b0a26)) (q (w 0x1be24f1c0150032 0xbdc46c8a318bd6 0xc343ba81a10dee 0x6400880ef0e56) (w 0x17ac37b4abf802a 0x5400c80110342 0xf444a783b6959f 0x196c3aa80e11b52))) (q (q (w 0x1c8437f84931172 0x1be41968b4101c6 0x82c102815d159e 0xc343ba81a10dee) (w 0x2afc3b880ef0e56 0xf4600a80190022 0x1d54070834d13c5 0x36a41db840f18ea)) (q (w 0x1c8437f84931172 0x1be41968b4101c6 0x68437b820b040a 0x3bc395830d0eea) (w 0x640088abf0ee2 0xf4436f85eb002a 0x6400881a10dee 0x19f451840ef802a))))) (q (q (q (q (w 0x5400880190343 0x82e07e8d88840b 0x11945228101010d 0x2b5c5fc85cb0b9a) (w 0x1be437d856b10a6 0xcdc36d85eb0bce 0xd044af86e10c02 0x1bea186c67101de)) (q (w 0x178c3788c370bce 0x6860d0830d0dca 0x2a12186c2691afd 0x100443343d188e2) (w 0x324327465b8806 0x1d4452f467d8186 0x253e22984368e43 0x10da4f1c07f0265))) (q (q (w 0x18d46bb4a85891a 0x115c54b843a8c6b 0xd0436d80210dc2 0xe9c1d681a11502) (w 0x10ee14680ef0766 0x1be42ed892d0df5 0x2a0421d86dd0bbe 0xecc1d383ad0342)) (q (w 0x1b6c619443b81de 0xe9c1d681a11502 0x13ca55fc0ef0766 0x25a2567c18b0aca) (w 0x89661084f3044a 0xd04070864b08da 0x1b943958ad1084a 0xe9c0d08a81006e)))) (q (q (q (w 0x2b3c07783ad0766 0x2afc36e8b0114be 0x10ec39583410b2a 0x68454080370dca) (w 0x3bc1d983a7075a 0x115c5428a4e92d3 0xd0421d89690dc2 0x1c84498443b81de)) (q (w 0xa6c2e781611302 0x2f0a390c2f7052e 0x1c8439549698ad6 0x123421e80bf152e) (w 0x1b9400286e10682 0xeb40d08a810b12 0x1f8407783b3074e 0x11220d0c01d0876))) (q (q (w 0x360a21dc41d1946 0x173422646058c0a 0x20742b889768e43 0x15c42008b5a8e57) (w 0x2afe0608646949f 0x2b3e204840f140d 0x2a2c568c0db0e7d 0x16e2545c18102fe)) (q (w 0x2a2a2dcc06d00ce 0x20fc3d587fb08ae 0x2bde4a884389517 0xa8641f82a108ae) (w 0x2d42586c92d1049 0x26fc08a87cf159e 0x36c21f813b026e 0x115c39f871d091a))))))) (q (q (q (q (q (q (w 0x20fc3d58a8b0542 0x177c3e142a18ff6 0x2ac1fa80a09517 0x2c6613581cc87eb) (w 0x13442558acf0e39 0x25464a884570996 0xbdc2ef88b10f85 0x2c9e0b0863b1082)) (q (w 0x2ca607b80fb0de1 0xa8441f8b2712a1 0x2b443fd42a18ff6 0x2b462f587c292a3) (w 0x58405f87ab0482 0x2bdc3fd495192a2 0x1c4543495192a2 0xae411d8aba950f))) (q (q (w 0x27dc3c84af790ba 0x1fec2298950964f 0x2064688882492a3 0x2d462448d6e968b) (w 0x2ee05b80bb0265 0x1d125b3c2f30711 0xa1c307860d0d1a 0x31bc15b885506d2)) (q (w 0xccc13283311742 0x1f9c41989f704be 0x1fec01e884102c2 0x254440580ed0542) (w 0x11741b48bd48e8b 0x35342258b79889a 0x2e06236873f01b6 0x22c43d581811032)))) (q (q (q (w 0x21040b083c50c12 0x2e3e3c880ed007a 0x1eac2e581811419 0x28360b088b10c1a) (w 0x60440c8a4d1701 0x2e3c50682f70f56 0x3b401e884102c2 0x6043d54a0d8f22)) (q (w 0x5844eb8b5d1032 0xe140678bc8949b 0x31bc4f882bb009a 0x33e1a8832f01da) (w 0x269c18b88111819 0x174c2e882b70572 0x20cc5a284e509ee 0xda45fa43859032))) (q (q (w 0x183c22685f910aa 0x150c1c280cf1216 0xa340c088190a8a 0x3b40b087e71066) (w 0x1e445068a4d1472 0x202c01e88410e8a 0x33e15087fb12a2 0x1eaa1c2c28116bd)) (q (w 0xf44208385019e 0xa844a8880b0ff6 0x35438a40cf82c2 0x54a2a2c2c90eea) (w 0xbb4307846d0ba6 0x21043d5854516ee 0x5fc405803d0b9e 0x54e0b087ab02f6))))) (q (q (q (q (w 0x15160808b7910b5 0x54c17b829b1976 0xf442081610f22 0x27da0a9c5d51016) (w 0x210a38ac2f70efa 0x1b244ba847508ba 0x194327800b0cfe 0x2e0233fc0710baa)) (q (w 0x183c1a8867f01ce 0x174c27285cf019e 0xf442087150f56 0xa844a8880b0ff6) (w 0x27da272c7e702c2 0x150c0a984e50666 0x1fec01e884102c2 0x1f0c15089511016))) (q (q (w 0x2045034153819e 0x2bfc22d8aa51b52 0x1cfc23a8413064e 0x1eac0c38189041e) (w 0x1b2c16c82831472 0x152437186e90c9a 0xf442088330eea 0xa844a8880b0ff6)) (q (w 0x54c40c80cf0f86 0xefc62742d99076 0x97c38e82d90786 0x27da16ccc7f04d6) (w 0x58416c83c384ca 0xf142ea854485b3 0x1eac17b829b1976 0x206416c87910302)))) (q (q (q (w 0xf4420816102a6 0xa844a8880b0ff6 0x1e441998c7e82a7 0x1eac39f80db16ee) (w 0x54c306893105da 0x1fec01e88410b9e 0x1f0c15089511016 0x5845934153819e)) (q (w 0x2a9c57f8a0e85b3 0xb64272c2c902fe 0x2d7c3d587750e7e 0xf4420816102a6) (w 0xa844a8880b0ff6 0x139216cc0cf0f86 0x14448944e58eea 0x2a9c23b8d8d058e))) (q (q (w 0x281a2a2c0db122a 0x2bfc08a84771b52 0x369409b82270102 0x6442a2829d0276) (w 0x1c441d81cf0826 0x1234272879104d6 0x33c3e187750e3a 0x2d7c3d580db05b2)) (q (w 0xf4420816102a6 0x1fec15089511016 0x251c09d40cf8e7e 0xeec1ac4153826a) (w 0xbb42e88892853b 0x2c3a150c513085a 0x121421c42d98802 0x15161af8d0a89cb)))))) (q (q (q (q (q (w 0xfac25380b908d5 0x854109829a87d7 0x19fe31b8a48842b 0x10e458183eb01bd) (w 0x15221f5c47d08a6 0x33a2364c60b17e6 0x2512374c40f0812 0x843cc47158bee)) (q (w 0x1df643288ea8e8b 0x18bc38186e912f5 0x1ea431d881188aa 0x21546e2854090ab) (w 0x21563d4863b09ae 0x131c42dc6e90e05 0x1e946ea849d0a4a 0x150422b848b1b8e))) (q (q (w 0x18ec2ec87ab0f36 0x131e42a879d0f52 0x131a292c4b10995 0x131e3d4863b1022) (w 0x1e7c02788110f35 0x131e3d4863b098e 0x132c26884a70dd1 0x188c2488ce88a83)) (q (w 0x13322a0c5410902 0xdc41c74811977a 0x26a41098a4090ab 0x1b41c948938a76) (w 0x251e143838891d7 0x169a4a8c115029d 0x44c099426784ce 0x1f3c2a88cdc92eb)))) (q (q (q (w 0x1b4033864892f7 0x28364e28986940f 0x292642d84810e49 0x378a526c5371935) (w 0x98c3438b278d46 0x1e5451c805d0b4a 0x14fc22d83ff0f42 0x26ea5a2c5370a7a)) (q (w 0x178c3d5856b0406 0x1fa41b5879b0d5a 0x1e5429f853d168a 0x2d1627b845b0f42) (w 0x1fa45afc5e30f35 0x1844302860a96ef 0xe2a302cb4507fe 0xffc2ee879b0fd2))) (q (q (w 0x115c21b834509ee 0x9a45554b459492 0x29342d3802b0746 0x29045258aad15aa) (w 0x1e543ce84d30a6e 0x290622d83ff0f42 0xfac5bb86410a81 0xe2c62f879b08a6)) (q (w 0x105430083ff068a 0x2d141d48595075e 0x1a821d7c79909ee 0xe446f1802500ce) (w 0x1fa45cf8c5f1142 0xebc21b84530f36 0xffc3ca8a4109ae 0x1e6430284f71492))))) (q (q (q (q (w 0x8262b58208875f 0x1dcc5aa80b90b1d 0x484504861c87d7 0x114c5aa89b707d6) (w 0x29241ff87ab0ad6 0x1dcc2f187a70ee6 0xebc3d484c70f4e 0x28f455c41218f32)) (q (w 0x2cdc2f58792875f 0x2141eb43eb8b9a 0xd3c013842c810b 0x3774315417982f2) (w 0x133c52484ca8a83 0x3244c184288b1f 0x1a8607d81508c0b 0x1ea2504c0d91a6d))) (q (q (w 0x11b424689b7141a 0x1ba464349b78872 0x283639283a90e06 0x33a2520c485121d) (w 0x1a72524c4a7095a 0xffc34ec38b06ce 0x282421b8345190e 0x28345248725091a)) (q (w 0x12146bd49b7936e 0x283604680a69413 0x2a824dbc453136d 0x31c55f46318c62) (w 0x138e1ed84e29493 0x293617282211b59 0x3092490c9210211 0x13dc560443b8876)))) (q (q (q (w 0x11242e88d089543 0x1f41eb4aab889e 0xf43e2407d86ba 0x6843794ab98fc6) (w 0x2afe077876a8de7 0x1cba01fc0d7007d 0x12ac0a54ac1806e 0xc141544b45822a)) (q (w 0x125430e4b55830e 0x1e044698804892b 0x34406b86f291a7 0x1c44d581d096ef) (w 0x2de63e784ec9357 0x1e643d380050f35 0x1fdc01b88069703 0x230e1a688c2971f))) (q (q (w 0x16641f3845d1151 0xcd431586290472 0x24c41e28601142a 0x2e4617b89870bee) (w 0x2e6e23e84891445 0xc1c69f888916f5 0xf4296872d1b7a 0x2e8e027863d006e)) (q (w 0x153c66e8b8b10ad 0x2e2e2e788a490af 0xaec15b81cb1059 0xe4c4508447008e) (w 0x229a0e5c3bd0782 0x261c3068c31078a 0x17dc307845d0bee 0x20b64dd884507ce)))))))) (q (q (q (q (q (q (q (w 0x8024d3c5d5134d 0x5400880190b12 0x26c45b488628403 0x2da620283929363) (w 0xd5428f841b140e 0x1aec37689b106e2 0x24fc35883a30d32 0xd343a98c9109a6)) (q (w 0x1bfc2368b148d77 0x4400c84af085e 0x2e96077876b002a 0x11b42578b4f0dfd) (w 0x1d1c15482ed121a 0x645d280bf0196 0x1dac0ae80150022 0x1d9c154490d81de))) (q (q (w 0x2fc06584270e8e 0x2412213c34502ba 0x2d3a3a3c15d0ea2 0x1bfc3a3846d095e) (w 0x4400c8345084e 0x1aec3ae876b002a 0x1d3c3b280ef19ce 0x18dc48644278c42)) (q (w 0x1dc4077876b084e 0x1eb400e44278402 0x1d542298637095e 0x540088019084e) (w 0x31c2213c0ef0ed6 0x12dc00e86ff0826 0x1d6400287550c6e 0x54077876b084e)))) (q (q (q (w 0xae2077c0190022 0x1e7a213c2b7181a 0x181421746bb8bce 0x231c0e585a68c0b) (w 0xbc427089c10806 0xc642b988d511b2 0x17dc43983e7093e 0x29dc11f88d08397)) (q (w 0x72c41682f105f2 0xf9c18c87950f42 0x1e6c3c985f710e6 0x1f720e5c7730f52) (w 0x228432788c70696 0xd2e2bc896b0d16 0xbe419a82170c19 0x23dc27d82b48e8f))) (q (q (w 0x127c1a58445050e 0x14ac42289f10ebe 0x1e8c1b682ad097a 0x210c20e834a888b) (w 0x111418e86251892 0x12f4295836d0f46 0xd441c5434b855a 0x1ab41f683df0a92)) (q (w 0xefc3ad44458a56 0x192227dc8a1118e 0x197c22283df19a2 0x113c224841d083e) (w 0x1a1c5fe86eb12ee 0x53a222c68b0d1a 0x255c55f47518226 0x2d627b80b48eb7))))) (q (q (q (q (w 0x36c23afc493162d 0x115c54247678c76 0x120e24189b88ed7 0x15322f9c4090be5) (w 0x3642a2454d8a52 0x1eb62958a768a8b 0x16e23eec34d10d5 0x32c15045b980e2)) (q (w 0x202c54687b28543 0x1abc610815290d7 0x24360878840920b 0x255e24084ab0999) (w 0xff24dcc53503b1 0x4c3794a77880e 0x2e9608a8111150b 0x1b144e08475118d))) (q (q (w 0x7fc4d04bb78d2e 0x7646d089c09343 0x2f062fb84a1093e 0x2f2e2fc845d0c1d) (w 0x2f463fe80370fd9 0x4ea5f4c63f197d 0xaa25fac493060e 0xada489cb771226)) (q (w 0x18d25ffc2dd05b6 0x2bb2603c48d08ae 0x34c21c4aed8c7a 0x1ac06481089813) (w 0xabc3a38388981b 0xabe14482870b9e 0x33da54dc4131535 0x188c2688c19881e)))) (q (q (q (w 0x13a2613c45512fe 0x1ffc01b87ef15ce 0x2b9e249863b184e 0x309e01b803d0fdd) (w 0x124c268897f0be5 0x124c2f98c74985f 0x22e461387ff0fde 0x1eda618cc270ffe)) (q (w 0x102460c4c3d8bd6 0xd142ac83d69833 0x32bc46f8429101a 0x18b442585fd1802) (w 0x180440d87d10c56 0x12c43ff4c3f8772 0xec37d4c4d806e 0x33fc1eb80b9011a))) (q (q (w 0x7fc2af814d02a2 0xc643db820b01fa 0x1ffc3b08c3f0622 0x167a01dc081006e) (w 0x98c13485330a9a 0x100440e8c01069a 0x2fd43cf455f99c2 0x219a61fc0bf0196)) (q (w 0xec2af8c5995e6 0x207c2f18825189a 0x124c300881b0fa2 0x1ffc0408c3f0772) (w 0x12c43af403b806e 0xdc3ff803b0abf 0xff412b85908077 0x164607d837b02a2)))))) (q (q (q (q (q (w 0x1bcc5bb807917e9 0x29340a847d193d6 0xbc625813b01c6 0x1e401680a300c6) (w 0x3136088814a987f 0x1e7c61f86fb01ee 0x18cc04985910fa2 0x33dc256875f099a)) (q (w 0x124c3b08c190076 0x1ffc45c80370ffe 0x30c4410403b806e 0x1fbc2298c2f0c76) (w 0x6b40f54c2f8076 0x2b9c2758d0d00e6 0x366c24186170602 0x36464183b30ece))) (q (q (w 0x302421c8c191b2e 0x115c2688a671a36 0x1ffc01e88210c76 0x1d8401d87ef185e) (w 0x28fa01dc7110926 0xabc15d430187c2 0xab425e8319056e 0xf7c1ee8976855f)) (q (w 0x4cc526814e8907 0x1cf23b0c9430222 0x1dfa05ac72d016a 0x141a4a1c78f007a) (w 0xe3a51fc23b0486 0x20f214ec391053a 0xd941eb4ae7800a 0x2b962558ae49813)))) (q (q (q (w 0x1ac44c18a0710a9 0x215620c841b127e 0x1e3c60cc82f1865 0x177c3e04c2f8ff2) (w 0x30ce40480ed1863 0x2662617cc2f1011 0x15ac4048dd51bd2 0x176c41185d91082)) (q (w 0x30bc22b8a0b1072 0x1f02505cc330f1e 0x17745054c2f8bd6 0xb3c58387a89417) (w 0xb343e085dd1012 0x2022505c78f1416 0x30663c785dd1832 0x30643fc8c070e79))) (q (q (w 0x208a505ca0b1082 0x282e505892d0bb6 0x306623e848914f1 0x282e50585dd1011) (w 0x30c2619c5eb1011 0x12042354a0b9416 0x282c5734c31822a 0x106420d8d2c95cf)) (q (w 0x260a61fc42f0856 0xd34217851f078a 0x1eca641c59b18bf 0x200462f4c858bbe) (w 0x15dc1b5886298bf 0x323c62f859a991f 0x323e2ec880a98bf 0x109422c893d18be))))) (q (q (q (q (w 0xd34474837109a6 0x109422c85db0ffe 0x11bc2388c6298bf 0x324463b8a029933) (w 0x31de1a688e90ea6 0x328640087c9120e 0x256c11f8ac718ed 0x32841788a7b0d0e)) (q (w 0x20043e4867d0c92 0x32406180710cba 0x165402688d294f7 0x20043e48c7711d2) (w 0x29ec038834d038a 0x234c5088c7691a7 0xb62469c8010f92 0x10bc5018a118832))) (q (q (w 0x124c68d88050a3e 0x1f2462f870d0e5e 0x234c404834d1002 0x2fc344872e94f7) (w 0x714469880914f6 0x234e26b825b0f36 0x8be11783d50acd 0x1ac45038c630721)) (q (w 0x1e543d084fb0aee 0x107422087730f52 0x17441b68501083e 0x281c42c839087ab) (w 0x15f437686ef0d32 0x19e46dc8bce8acf 0x236c01280670c8e 0x159c1ef893f0722)))) (q (q (q (w 0x1e841ea87ab0c6e 0x107c20e87a50f2a 0xdb42828501047e 0x65428143d58ba2) (w 0x2bc08443df8ade 0x11c430540af8166 0x27bc1c940b38a86 0x24b46a9441f8692)) (q (w 0x4846a946998f26 0x115c24684c90dd2 0x12744a546e9884a 0x301c3d586e90ddf) (w 0x1c0c39286450f32 0x19162ef84c70f26 0x1a663bb85df0d31 0x1eac4a5849d0b1d))) (q (q (w 0x115c2ef85d90f26 0x19143d2863f098e 0x3742263c7a10e8a 0x131c34c458f84f2) (w 0x191633e868a898f 0x131e26385dd0f35 0x311a34cc6791555 0x1ba637583a30a92)) (q (w 0x1322392c07f1115 0xf6c1bb47458826 0xd541c783930d56 0x17ac5c048598206) (w 0x216a445c4c7084a 0x1e6424684cd0242 0x2f0418a8a888243 0x1e5409089c51baa))))))) (q (q (q (q (q (q (w 0x26dc3b987a90f36 0x48626387a70f32 0x1e7c090849d12c5 0x19043d287a90bee) (w 0x1e9c3cc89b70ee6 0x2fca090c621098e 0x1fa427d8bfd184a 0x2fdc31484a10636)) (q (w 0x1e543d0853312ee 0x1dcc3d485f70f36 0x131c3d38799136e 0x210a3d2c5e91116) (w 0xf5626387a707aa 0x216e2708c25130d 0x13ec1ea89c5893e 0x16543ca87a10fd2))) (q (q (w 0x131c3d387730f52 0x222c3cc89b70f36 0x17a43cf85770af2 0x17a444581210f4a) (w 0x1a34374412192aa 0x1e9618b864c87ab 0x96012802b03a5 0x72a133c53f04cd)) (q (w 0x17dc3a38b370696 0x26dc3cd87730f52 0x1e9c09087930632 0x1aec3cd434b898e) (w 0x1e9c1a58799000a 0x24f40bc46bb898e 0x1934343866d13c2 0x97c2e985d5050e)))) (q (q (q (w 0x316c45282bb0426 0x1c435d8199150e 0x1e4c18c87950f42 0x4843bb834b0f32) (w 0x2d7a1a5cbed02f3 0x2cbc15d86bb81da 0x1fa609087930332 0x1fa42b486bb1835)) (q (w 0x1e7c09087930332 0x5e43d586370696 0x14c0e141798eee 0x1e4c221879e8387) (w 0x178c1a5c1210f36 0x16c42e246bb8c42 0x1dde3ce859b0a6a 0x15dc46386b71ad1))) (q (q (w 0x26ec29a87470af2 0x145c43085c10bee 0x1e543d0877709ae 0xc643cf81790b2a) (w 0x1aec3d587930f32 0x9ec38145c18242 0x3244374470382f2 0x1dde36c84a3072e)) (q (w 0x1a3413682f11519 0x15e42bb87770d22 0x17dc4dd88450e8e 0x1e842e0863d0f52) (w 0x5e40e285950f2a 0x1c0c22083190f3e 0x4844db87930f32 0x31ba2e0c6bb0f56))))) (q (q (q (q (w 0x1dde4dd86919456 0x1e6c3b980ed0f52 0x4843c984c70f4e 0x1734080842c8f3b) (w 0x4bc3be88f30c52 0x15a44dd87a90c7a 0x1e744db85c10f32 0x1e7c35d87ab0632)) (q (w 0x24a22e0c1210f26 0x23cc31480e910b2 0x16c42e346bb8632 0x1df438186bb0ad2) (w 0x18f44db8799025e 0x1e4c3ca8ba30ee6 0x170428884f70242 0x4be26387a702f2))) (q (q (w 0x17540748af31a5d 0x8fc45282bb0202 0xf9c18c89f30f5a 0x11c423788a88b63) (w 0xf9c2d881f91472 0x1e644dd8747108a 0x17dc23d879b136e 0x1e8418c812f0f52)) (q (w 0x4842ca87930f2a 0x5e42e0851109ee 0x34ea097c5c117da 0x1234264417981d2) (w 0x112c2018bd283f3 0x17e439085a71912 0x235429f82690b9a 0x14f46c1860c8b63)))) (q (q (q (w 0x17841a545c18806 0xd2e3d585e30f56 0xd2a35dc0931aa1 0x1c0e090879311e6) (w 0x1c0c3bec5e712b1 0x131c3d3834b0ee6 0x1dca381c7a9025e 0x1e9c3d4834b0efa)) (q (w 0x1dca3bec12f098e 0x131c3d387a90bce 0x21c1aa86d88f37 0x1e6c3cf8a450946) (w 0x2cdc31685cb0bfa 0xc64074877d07d6 0x1e6422087950f42 0x1e4c1a58773136e))) (q (q (w 0x131c3d387a90242 0x25644dd43eb8e06 0x1e4c18c83eb025e 0x72a097c34b0242) (w 0x4bc27b89bb0bce 0x4843c983eb0632 0x48626387a70696 0x2a02097c4b31a29)) (q (w 0x23c20e5c47f091e 0x2e2c314434b8782 0x1faa1e0c3190332 0x39455d43eb91a6) (w 0x131e3248be68967 0x2bc2381c50b15b5 0xc74171477388a6 0x28123bec5ff050e)))))) (q (q (q (q (q (w 0x4945524793934e 0x1fb23cac091029e 0x22623ccc03d000a 0x12d452f479b8c7a) (w 0x1e7e0a7879d8956 0x4c409580790679 0x27e04f83fc8257 0x144125c4090495)) (q (w 0x24d43d0c6df002e 0x1e40958091091a 0x27a3d3c1150102 0xfbc054405580aa) (w 0x95c124805500c2 0x5c3d38151049e 0x24d409b86df022a 0x4ac03c8081091a))) (q (q (w 0x12144a040618122 0x2043ce8060813f 0x44c246813680c3 0x1fc3ae8061041e) (w 0x2043cf40618256 0x34c36f808d023e 0x2172095c07900c2 0x47c127c14b01c6)) (q (w 0x1b7c04680db0242 0xc4403c806101a6 0x1d7409584770f6a 0x186040879d00fe) (w 0x247a095c0810f39 0x83c36f81170262 0x24c048808d14be 0x1e4040807f0eba)))) (q (q (q (w 0x1e8410741178256 0x1d440a881150222 0x1fc3ae8117029e 0x45e09580790102) (w 0x92402a84090151 0xc9423b820f0a62 0x15a431440558eba 0x17dc20483fd0263)) (q (w 0x3ec3fe8037102e 0x15410381bd05d2 0xc9440c84770622 0x4ac23540558eba) (w 0x20452f8481022a 0x4ac03087ed00aa 0x1e0a02ac07f022e 0x86407892d0042))) (q (q (w 0x32c01085db1019 0x1ff43da8005102a 0x38c07b87fd0d6a 0x15436f81110296) (w 0x4ac03c80610fda 0x1d7403f811708ee 0x2f4096846a8043 0x23409f8a5f0dbe)) (q (w 0x45c01081430126 0x8604080790256 0x24c52f81471861 0x83c1168c0880ab) (w 0x3544207813905ca 0x843ae80d300aa 0x15604880930222 0x4d2030c7691161))))) (q (q (q (q (w 0x8404980551aa2 0x1e740a540558222 0x103c3ce40bd8922 0x2f409c8a4d014e) (w 0x843ae80550296 0x10246a840558222 0x2dc3b08135014e 0x1d7402a8143028a)) (q (w 0x53a02ac1110042 0x4d46a88093096a 0x1540888021016e 0x2f635d8148816f) (w 0x177c3da40f78222 0x2064002894b102a 0x1fb425884b70ffa 0x205c07b813501a6))) (q (q (w 0x52424e8091117e 0x843ae80b7029a 0x4e205bc0550222 0x15405b80bb017a) (w 0x1ff202ac0210222 0x15541eb40b78962 0x24b440640bb8822 0x3de1548120817b)) (q (w 0x48c08988850c96 0x1440a8814b149a 0x28c3ce846d0eba 0x297c0498409014e) (w 0x244a08bc4810922 0x53c3a881290b1e 0x29c3b086df00ea 0x1024051875d0f3a)))) (q (q (q (w 0x12042488a5f0126 0x2934154412b8042 0xc432581210256 0x205c23686df005e) (w 0x29c3b080a30926 0x297c04980210812 0x1d74248879d0902 0x124c40b8021022e)) (q (w 0x29603c80a4822f 0x1fe2095c289128d 0x1bca096c80915ce 0x1fba06cc0d901a6) (w 0xa0401c80ed19ae 0xa34360877f0fd6 0x90408181ce8073 0xc7407280e90862))) (q (q (w 0x50e0cc88bd1a86 0x9120a2c4ab1861 0x8f42bc819d046e 0x28041224147863e) (w 0xf401b87f4837b 0x9161408af6845b 0x10aa172c22d1071 0x143fd43ef9ad2)) (q (w 0x1439644859016 0x145bd45318e5e 0x14416346b59502 0x143f746bb80a6) (w 0x86c14d475d8ffe 0x1da617d81d90ec3 0x1ffa3cec0cb0fdd 0x1e643fe479f984e))))))))) (q (q (q (q (q (q (q (q (w 0x1e86177884c8f33 0x6823d3c5cf1261 0x10b23d4cda5126a 0x23bc32a88f511de) (w 0xa3416846558f6a 0x1eae17c868c85a3 0x1cb23d3c7a7052d 0xa3448147e99582)) (q (w 0x12442408012909b 0x2186484813a90b3 0x222e47683690889 0xde62c183790a11) (w 0x226639680d713c9 0x1004478c36f1a95 0x12f40388a03071e 0x237c2378471055a))) (q (q (w 0x314401b8ae7082e 0x23d61358ac691bf 0x2332481ca370cbd 0x35415448cd8502) (w 0x244e29b8d228553 0xaea078c23501e1 0xab425e82b70256 0xdde1bb838c8257)) (q (w 0x1821c6cc791755 0xbec5b3492985ee 0x250614a82ad097a 0x24a24a3c0550de5) (w 0x28146bc49558632 0xa0415684bd00c2 0x269e1a6877e92b3 0xcae048832b029d)))) (q (q (q (w 0xcac5be890913c5 0x2a324dbc0d10222 0x5c54249e384d6 0x28065ec8cae93cb) (w 0x2792502c6890fd1 0x28ae2488d510902 0x27921f5c3eb0ff9 0x25fc31189e58036)) (q (w 0x1e420a46239522 0x25fe0068ba5026a 0x219a52fc5fd10cd 0x11c44a24a7b87ce) (w 0x4ac29f8cc8928b 0x15c44e04a85856e 0x2b0611a81d69557 0x12f433d89e1084d))) (q (q (w 0x2f644c14af1855a 0xd344f4842e95ef 0x18b406582ad097a 0xbbc19986870ae6) (w 0x32c14c816f0632 0x2e41a0416f8502 0x2e621b8b0308d6 0xae2235c0c71839)) (q (w 0x2e0a4a0c2811282 0xab425e86870a3a 0xa0407682b90326 0x63e34b818e8573) (w 0x132c5dd84a913c9 0x11d450f4b5f9522 0x5a4060894096cf 0x3b41408c1d08d6))))) (q (q (q (q (w 0xbec57d860c88d7 0xa0432b82b895f7 0x1f6428e86868573 0xa0415684bd0cae) (w 0xb3e16781208a3b 0x16842d383bd00b9 0xf4c1a283c880bb 0x195e0cc8b188793)) (q (w 0x2223d2c3130f49 0xb2044c49d096e 0x12e408e4b198b1e 0x2e063e784368973) (w 0x2eae327867303a9 0x4224e9c9d30241 0x19125e0c06d018e 0x1c52322c19d033e))) (q (q (w 0x13f43a64bd9984a 0x258c1478de91836 0x2eda147c0ed0ad6 0x29cc0ed84a1063e) (w 0x17dc5fb89771376 0x174426d89168e9b 0x1e0226dc0cb0ba6 0x250a48bc77f000a)) (q (w 0x170423a4943800a 0x2f9e2e6841d1216 0xda45f6cbcb0949 0xcbc5f3844d0896) (w 0x16c467686cb0daa 0x1dec2ed878d000a 0x1e04076878b0f0e 0x110c3c24be78632)))) (q (q (q (w 0x2f9e18c878117ce 0x48213fc27f0241 0x1c8c17b8c0981b6 0x1e6e206879a9837) (w 0x2860a78a4d0141 0x544437808d1749 0x2182613cda9029a 0x17ac19640db81b6)) (q (w 0x382196c4590bc6 0x216624688591aa2 0x21862b98a270b49 0x30c6417803d0fe1) (w 0x142c0d18c530fd9 0x26a20d1c4f70b2a 0x2a9445f4c518436 0x255c5bd88890102))) (q (q (w 0x1d54209863d1a7e 0x23449b4c539b7a 0x116262fc72d1132 0x22e44ab8c778c76) (w 0x29c124832c98f3 0xc1c09c813f0226 0x18ec0408dbd0242 0x33fc01780e0865b)) (q (w 0x4fc05380a30492 0x95c1fe42498222 0x1bcc67f8b7b06f6 0x92403c811f0102) (w 0x9263aa813f0222 0x82c049824f0f61 0x1d54040807f16f6 0x22fc5268aa2849f)))))) (q (q (q (q (q (w 0x1164124824f0272 0x13146de83110eaa 0x92631d828d0986 0x11643e885e70b21) (w 0x4841968b7b0126 0x18ec26284c30492 0x3ec0a882498c66 0x17cc3e884cd011a)) (q (w 0x314c6de84b11172 0x95e2078a62849f 0x37543f785db08b1 0xcb63f587f5093a) (w 0x95c1968c770999 0x341c3fd8c531b7a 0x93e090824f060e 0x121c1bdc4c518f1))) (q (q (w 0x1f5a127c121049e 0xcb43fd43fd96ee 0x31dc26684b7065b 0x1a82261cc531b7a) (w 0x130e04684c30962 0x133425b84b10659 0x36f42618c790492 0x243c12b432d98a6)) (q (w 0x36f419684c10987 0xbc04880a0865b 0x270c03c897f117e 0x14b434a87f70de6) (w 0x10242608257174a 0x36f43aa840f098a 0x1332050c32d18a6 0xdee0508dbd06f6)))) (q (q (q (w 0x24c45f89fd13c9 0x2792260c14f0122 0x24c67f820f1182 0x1ec234ac0790122) (w 0x38c22c8b4101fa 0x444379869502a2 0xdec12484c10226 0x1fec1968c530eaa)) (q (w 0x36f4266863b0c66 0x1fba050c24f0142 0x1fec3f5804f1baa 0x28424e84b70962) (w 0x314c3fa824f051a 0x17a45e487b08143 0xff405f8c6900c6 0x1fbc027830717ea))) (q (q (w 0x27943f580811baa 0x12ac25887fb04ae 0x314c3fa849d096e 0x13e6de80a107e6) (w 0x28402784c30991 0xeac6f1404f9b7a 0x182c35182dd0b2e 0x309435881550c1e)) (q (w 0x127c5fe8bd90d5a 0x17dc2b9856b07da 0x5562b98bb68143 0x26542f483190f61) (w 0xe4a124c8450b2a 0x282127c34b0806 0xfb42b98bb703ea 0xc0c09040a1893e))))) (q (q (q (q (w 0x5ee0bd812085bb 0x482151c2a30241 0x61409042a7854e 0xa961528120830b) (w 0x482165c2cb0241 0xa3406f42ab8556 0x38614680e081bf 0x48206bc0d70241)) (q (w 0x35409040d181a2 0xa7e14f812081ab 0x48206ec0dd0241 0xb24090417f82fe) (w 0xbf617e81208593 0x4820c0c1810241 0x6240904187830e 0xb5e14682d68313))) (q (q (w 0x62a169c28d05a5 0xc1c090418b851a 0xc1618281208607 0x482183c88d0241) (w 0x263c090432d9212 0xeae48a812086f7 0x4821fec9490241 0x268c09042ff85fe)) (q (w 0x130e4fd81208983 0x48234ac9eb0241 0x277409042298452 0x1f464f681208d43) (w 0x4823e3c7c70241 0x2a9c09047d7943a 0x230654b8120911b 0x48244fc89f0241)))) (q (q (q (w 0x2b7409047578eae 0x23f647e81209213 0x482487cb630241 0x299c0904487890e) (w 0x25265df8120922b 0x4824c7cc350241 0x2df4090496d92da 0x231646281209347)) (q (w 0x4821f4c3e90241 0x351409049dd9a02 0x223e447812093d7 0x482344c6890241) (w 0x28ec09046d78dae 0x54e146815293db 0x48243ec87d0241 0x2b6c090403f807e))) (q (q (w 0x27f65aa812093f7 0x48250ecb770241 0xa3448242e785ce 0x28ee5fa8120920b) (w 0x482359c6b30241 0x226409042a98552 0x1c0e38181209133 0x48232ac28d0ca9)) (q (w 0x281409049b7936e 0x27e64fc8120940b 0x216206dc0db0241 0x317c090428d851a) (w 0xd5c44d8b488243 0x1fdc2ed87ee86af 0x18a453d884490b3 0xc041c8489b8bee))))))) (q (q (q (q (q (q (w 0x27840844a4d8906 0x3346b2829a94c7 0x29ee0b1829a94cf 0x2a5e07c80f50ded) (w 0x143c0b089f70f01 0x1ffc1ad8b7909e6 0x95429a87fd0b32 0x2a040ec8a1712ee)) (q (w 0xc7618e8430954f 0x15442e483c709e9 0x10c60638880878f 0x1cbc1a684930541) (w 0x1b540ce868a89eb 0x2b5c28684650946 0x22f456a8b3714e6 0xc642b582811002))) (q (q (w 0x10b450883928a1b 0x822440c023085e 0xc6428688bd09fa 0xb6c5138c9e8a1b) (w 0x76461485a11946 0x17dc0ed89771376 0x216401b87fe9423 0x197c1a9891295b7)) (q (w 0x244e29b8c471ad2 0x259619689651345 0x2a256ec2fd01ed 0x91e196824704a2) (w 0x1eaa128c4531701 0x1a432747ab85e2 0x310c67240698712 0x2d3a5a4c5370a7e)))) (q (q (q (w 0x23ca254c4a90902 0x1c5440f4b4f8ad6 0x1c564118825101a 0x2d5632785270a91) (w 0x19343458ca30dc6 0x67c14384fb12d6 0x15e415d82b709fe 0x2d8e42289f31376)) (q (w 0x1eac34586eb16a9 0x219c5e58ca305e2 0xd445b44b5589f6 0x128c1cb8ca30a92) (w 0x1b8c369864f140e 0x7f434586870d72 0x13fc45282870c9a 0x37c45b180e916aa))) (q (q (w 0x1d1c4dd85790aee 0x7f642289f30bee 0x261c0ec8bcb11c5 0x26ec2b581fc8d73) (w 0x7f618c87c50fe2 0x2cce5998cf3089d 0x318c23683bf118d 0xffc24e849f0992)) (q (w 0x2ccc2e881a296ab 0xaba0d1c7c50896 0x1fc45aa8c4f0052 0x12845c185950f8a) (w 0x1fbc5d187f90346 0x1fac22c80ed125a 0x44437941a38bde 0x11ec3128b32855f))))) (q (q (q (q (w 0x291c1c64b3381da 0x9245ff849f0c4a 0x143c3f68a190a6e 0x1fc42b985711666) (w 0x92607686010f8a 0x112c4e8841d02a9 0x17dc038824f0142 0x1dfc3a6857101da)) (q (w 0x1fc43e2874d0492 0x1fac2fb828f0fde 0x37c448087ee8143 0x2843fa81a30efe) (w 0x1fbc2f380a18fd6 0x1b44251415583fa 0x175c31584630846 0x246c5a5895e8347))) (q (q (w 0x30bc40441fd95da 0xa3e01b8ae68493 0x28cc1888cfd12dd 0x42405f82a6871b) (w 0x108e22880e31a86 0x32aa368c5310e75 0x302454c474d82c6 0xbd40eb49018606)) (q (w 0x15222b1c56319ea 0x183c498896f878a 0x38c36149d185ee 0x1e945d746c39016) (w 0x8fc12188bc9433 0x17ec29b8d568487 0x291e3078bad0c22 0x2ee456f816912dd)))) (q (q (q (w 0x260c16f41f583ea 0x174c1ef879685bf 0xa6c14b816302ce 0x184c6c882fe87bf) (w 0x1e1c0028c248c27 0x183c0ec83c50ef6 0x25be4bb85770bee 0x8cc27086830d31)) (q (w 0x123409b8113041e 0x1e1c6f8836d09f6 0xbc4391877b0e86 0x306c07b818705f2) (w 0x1e0c4a182f705da 0x142c08787788d33 0x1a4459b49838bd2 0x1ae2348c0ed0632))) (q (q (w 0x1dec3c38bc50d32 0x143bf89770942 0x304c28246999286 0x174420e896f05f2) (w 0x18941b689f50892 0x1e1c18d83150d32 0x11264a185f70d22 0x1435c84fb09c1)) (q (w 0x26ec1b684a10af2 0x1dec3c38449108a 0x260c3eb44499286 0x1e144a182ed05ee) (w 0x1e1c24686b90892 0x128421289430ef6 0x1d1449046918e46 0x1a6607184531436)))))) (q (q (q (q (q (w 0x1c8a3a2c1f90e45 0x1a624b7c407190e 0x1a66258896f1736 0x10dc1a28b350715) (w 0x260e246872292df 0x114c228836712de 0x1a7234cc4b10d32 0x279421b80b9068a)) (q (w 0x248463a83ff081e 0x2fc5cd84530e86 0xd9c4b740b98962 0x12c405c80e308a2) (w 0x10e434c8b9b08a6 0x1d1205cc4531736 0x12b422987010812 0x17dc44540b98172))) (q (q (w 0x78422481fa8873 0x1e043808c5d0f22 0x7ee391848d0172 0x31743c886911089) (w 0x1e044a181fb0e02 0x7ee391848d0172 0x78411981d711a1 0x17a410780410ef2)) (q (w 0xd411381130dba 0x4ec09b893501ee 0xbb41788c1b05ee 0x1a463c287430f0e) (w 0x1e1434888d903dd 0x1e442fb844911aa 0x1e044a18723091a 0x7be0fd878b0172)))) (q (q (q (w 0x31bc143804d1581 0xadc15d85b1066a 0x1de4076844317ce 0x1e043bd87870bca) (w 0x1e044a186210f16 0x16c60f781fb0172 0x2f9c15d804103ad 0x1b7411980ed0886)) (q (w 0x179449a89a30ef2 0x3dc3eb8189030e 0xbc460d82f705f2 0x7bc31085b105da) (w 0x1e1c391848d03f6 0x2e43c089430e86 0x61e0c380f68313 0x2a7a0f7c0811549))) (q (q (w 0xd1467041fb892e 0x1a461b38b1e8b63 0x128418d89c10c19 0x258c2998629137a) (w 0x17dc05c87810ef6 0x1e342ed87850ad6 0x115c26546998312 0x260c0c4878d0c7e)) (q (w 0x27e234cc6990f16 0x1c8c17b869d891a 0x6243c684570d32 0x1e4460387228d33) (w 0x1a660c4878d0d32 0x1a64505863b112d 0x1a660c4878d08ae 0x1e342ed80890f09))))) (q (q (q (q (w 0x1a6405c87810312 0xfc41fd85be8113 0x14542a788651b16 0x2243c586390d32) (w 0x1e040b681890f1a 0x252c3c840898172 0x1e3c3bc8699093a 0x177c34c84b70112)) (q (w 0x782044c1890f1a 0x188431680b98bd6 0x16820c4c7810ad6 0xbd413482950436) (w 0xfc60268c12852b 0x9a42d0821d0669 0x1dfc1478188843b 0x7821fdc2550112))) (q (q (w 0xa3c422878d0bbe 0x2243bf87810892 0x188405c44498c42 0x333c224878f108a) (w 0x31ca1fdc3fb0f16 0x1e42224c65f1ad2 0xfee1fd86998bc6 0xf2617b80cb0791)) (q (w 0x1dfc1fd8d9d0f01 0x179c48b43fb8112 0x1d162ed878d0112 0x1e123c8c31b1969) (w 0x14fc22447458e8a 0xfec3a2488b83b2 0x1e406b813a87f7 0x225e200859e8e8b)))) (q (q (q (w 0x13bc1a281611221 0x1a0a468c0cb09da 0x1b3c2d2859f042e 0x1e1c43384a30806) (w 0x24462b584410ef6 0x1c8c112820b03c1 0x188424e87430e02 0x2a0c1a28af3017e)) (q (w 0xfec232862908ba 0x1e142b580890efe 0xfec48881e18bce 0x37aa112c5e70f0a) (w 0x8946708401068a 0x15ac2ca83fb0a46 0x8962ee85e70f0a 0xc543c2856b14d9))) (q (q (w 0x21845f8873688cb 0x78443347438ad6 0x1e1c3a183dd0806 0x8943c284410ef6) (w 0x7861fd85e708ca 0xc6c4dd8ccf0f1d 0x1e142bc81e10f16 0x1d7c38042258bce)) (q (w 0x1e2c1fd849d0e46 0xdc4640446583c2 0x28dc27d841b0726 0x11a42a4842f0852) (w 0x2f3c1c8441b918e 0xf841ee8b370a0e 0x11c422e8d6912d6 0x1a1c37586790836)))))))) (q (q (q (q (q (q (q (w 0xbc417c87ab0d06 0x2e43a343dd8bee 0x14ca05cc5f70c42 0x106e53a8c3907ce) (w 0x2f2c4c384710172 0x11943c783dd03b2 0x1dec3c381e1044a 0xfec26b80890efe)) (q (w 0x1cda05cc5e70f0a 0x1a620f0ca27046a 0x22448b80b98172 0x177c57a8778844b) (w 0x1e041eec41706da 0x176c3c2877f07f7 0x22405c82250f1a 0x2fc09482a48173))) (q (q (w 0x3ec04c8c3f0296 0x12b41ec846d0082 0x242426086dc844b 0x1e1c16a8695044a) (w 0x213424884811446 0x2e423684930f1e 0x1dfc3c680050f02 0x143c085eb0112)) (q (w 0x1c8c044877f0f1a 0x176c1fd87848173 0x1774044877f0172 0x12442e40b98172) (w 0x179c3c24225917a 0x2bcc500842c87f7 0x32c3444465885e 0x2e4044877f017e)))) (q (q (q (w 0x34a4614891288d3 0x14dc2fb88d50d6e 0x5d4013851e8cf3 0x137c27385d109b6) (w 0x11740c483fa804f 0x1e0c4d384411506 0x626044877f0172 0x14e44ec88670f21)) (q (w 0x34a4621802689cf 0x214c1fd402789ce 0x1e1c01385ff062a 0x2243bf84410ef6) (w 0x169a013c0b90f06 0x14ec13488c305b2 0x3384521862c85b3 0xb6401385710802))) (q (q (w 0x1e0c33c89a70312 0x1dec044877f0172 0x3341ab40278f0e 0x9e01386988313) (w 0x187216cc1611a21 0x1f721abc5cb15a6 0xf1428982c5858a 0x1e0c04489a70efe)) (q (w 0x2e7428f44e78172 0x11c55a85d10d56 0xe2c1c9859b09be 0x1dfc3bd84e711ce) (w 0x1e0c04489a70882 0x1e3a1cac3950172 0x269c525854312da 0x1e2c05c87830112))))) (q (q (q (q (w 0xe542f38785004e 0x32433e8c8a872b 0x41420c8c6a89cf 0x344452b84e7085a) (w 0x2152273c4d3127e 0x14e621681090046 0x21543c7866f1061 0x14e4064846902ea)) (q (w 0x9c3bd878709ce 0x86c269893f072a 0x269c525877f1a22 0x9e05c87830112) (w 0x32c0c488550859 0x1dfc3bd8787004e 0x134c1ca8089134e 0x2b32013c0b90f06))) (q (q (w 0x187a05cc39307b6 0xfea1cac63d0606 0x18242174027804e 0x176c1ee878487f7) (w 0x2243bf80050f1a 0x9e39180270f02 0x2e12044c48f110d 0x262440343dd896a)) (q (w 0x29ac52a82de88d3 0xd3426d8173058a 0x12f4034868a858b 0x13c3964069855a) (w 0x14e601b84e78e16 0xb3c27489c30fd1 0x1cbc48a81a88a77 0x2d320d4c53b122a)))) (q (q (q (w 0xd5c2428873093a 0xd3429884931a0e 0x36f430d461f8fd6 0x2e3c22c861f006e) (w 0x6a629d81a917a2 0xdc385804f0a61 0x136229dc63b171e 0x21cc2b88465017e)) (q (w 0x14c424983570c52 0xc6430084bd0e1a 0x20144008b8f055a 0x14ec5e887eb069a) (w 0x18cc31e8b8f090a 0x1cba232c1a90c76 0x240439d44d99202 0x18ec23284d9007a))) (q (q (w 0x1fa20d4c1a90c7a 0x13661818465807a 0x1cec3f482cf09d1 0x1cbc0d4830309b2) (w 0x42a0d4c1a90606 0x2c1c63044d98916 0x2254585453b8916 0x20fa30fc63d0c62)) (q (w 0x18f468f861f160e 0x13643b6873b0a76 0x42c40344d98916 0x6a424584d90217) (w 0x14ee1a682a089b3 0x1faa30fc4930e5d 0x2e3c31d853909ea 0x13660d484d917a2)))))) (q (q (q (q (q (w 0x319447c893f0589 0xa0426983af069a 0x68c2ff8aba858b 0x2db4405831913e6) (w 0x344449f853502e6 0xec415684bd1496 0xa0455b84d31002 0x1c1a0d1c2c50fd6)) (q (w 0xab425e885d13e6 0x30459044f59002 0xc4c4058abb113a 0x68c1a884f50632) (w 0xab425e82c50fd6 0xebc55b88010762 0x1e640d4828109a6 0x1b0c49541a389b2))) (q (q (w 0x12121d7c7591192 0x18cc578880502de 0x62415081790c7a 0x18043f5834d0196) (w 0x1cbc24988010502 0x18f4694880482df 0x75c30e861b0a6a 0x202c18c88c9044a)) (q (w 0x1cbc249816f113a 0xa041d882ed05de 0x89427a416f9002 0x202c4358319046a) (w 0x31c39783af0bc2 0x68c3cf816f052e 0x1e6414081c5055a 0x9120b7c1a909b2)))) (q (q (q (w 0x30ec060879f0626 0xab425e81df01da 0x5cc01b86011862 0xa041d887d91162) (w 0x22242968b7a82e7 0x12144ca863d1a7e 0x77c3cf8bc510ea 0x5cc17687e91b7a)) (q (w 0x1e640b78037007a 0x42a0b7c1a909b2 0x2b6a085c48b02da 0x2e3c1f585db125a) (w 0x42e0b780270216 0x31040b9c88f0e5d 0x15542e2418980e2 0xc643168a810ad2))) (q (q (w 0x14b44058d3f093a 0x18f462e8413162e 0x97413588050e1a 0x234c1f5848b0312) (w 0x17bc16a80270f32 0x626156816f0216 0xe408480bf1409 0xdc0b680ed00e2)) (q (w 0xab40b780270312 0x1c2c02787e88073 0x30b20c4c037007a 0x274c3f041a381da) (w 0x1db4507832d118a 0x1aca0d4c2c91a06 0x6a60d4838301ae 0x9c03a80730fc1))))) (q (q (q (q (w 0x14cc18d8bfc846b 0x15ac61b825503b6 0x10e2150c5f711aa 0x318c59343af97fa) (w 0x12841f243b18d62 0x7221f2c4830aee 0xfa401341c98ad6 0xf7c4ef8c0a87d3)) (q (w 0x174c141828502ce 0x2e421efc2970536 0x3a432144d98632 0x11421344f581ca) (w 0x19dc27a892b1896 0x202a022c1d50cda 0x1eca0eac7fb006e 0x2012213c7b1000a))) (q (q (w 0xc642ed87ff0392 0x17bc28a810a8a73 0x186e2f7810a8aab 0x311420386131325) (w 0x186c2a78b950396 0x155431c87590632 0x72e43c85db0ffe 0x5bc2a78d630e19)) (q (w 0x18e42aa81cb004e 0x14e4647416f990a 0x5bc2ed87ff0332 0x72e2ef87b3004e) (w 0x8a611481810545 0x5bc11483030e5d 0x18ec0e5c1cb059e 0x202c2868c848453)))) (q (q (q (w 0x1ffc0b788050bb2 0x27920b7c2290bb6 0x1c345dd88af1522 0x10942ca816f08b2) (w 0x153c29d87fc8453 0x2012114c229100a 0x16b4587450d8c7a 0x10b419981a70832)) (q (w 0x180406583d3085e 0x143429a87c91002 0x2bcc31545398452 0xbd42d6865f0bfa) (w 0x34a4199832f05de 0x26a42f4879e8a9f 0x5bc40387d90f66 0x9a45c389248aab))) (q (q (w 0xa0c61485550662 0x34a42a782970b9e 0xd1c3e488011016 0x14d4114850d0c66) (w 0x1eca114c0cb0a72 0x18f424588650072 0x14e630f8cce8a1b 0x9a098c1310b89)) (q (w 0x2f741ea41f183e2 0x6060c0802687ab 0x22f22a7c483178d 0xb6c53640f181e2) (w 0x5340468d5885b7 0xf9c3d6455582a2 0x173c4928b370c27 0x18a41df8a5e8c37))))))) (w 0x304c11d8d2917e2 0x30fc3e1009a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8120885333),(5,1805979735667294212),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,85771705958532),(16,1026907036435193956),(18,37936372719621),(19,1376296),(22,936845489248256133),(27,16979255381),(28,139103523487799),(29,139103657238630),(30,139102516093015),(31,59243416400315122732539956),(34,2069053393272436344053318998622212),(39,1139527264494559316),(42,8412422443576889213028),(45,67624193400852),(46,2292179711394395754880083071205420),(47,121502813560914),(48,279256165937225769),(50,391858250309730311),(52,2150079035656135283372299070357508),(62,71334740884036637108084869),(65,2068969203979667413389927084244996),(66,71334740861516989099909253),(67,307041169597790880169370075156),(68,1153060609002676412),(69,6308945987),(78,986372990856986758),(79,986405429000249492),(80,64685353340895793970315319),(82,62870636581019528467644549),(86,17614360195764021198591594200123359236),(87,3422707720),(88,155037179535383),(89,563017030409297997),(90,5755942663878540451924),(91,125359291662422),(92,454910296910757896),(93,76473450412173454421926028),(94,8486529149602854527017),(103,139649050722388),(104,86321663205428),(106,117107988783156),(107,86321663090740),(108,1080981019094589574),(109,66498779175495411019382836),(110,117107988668468),(111,702643465285042229),(112,954845044417790005),(119,17114095737),(120,17614340000019892293831591029203410984),(123,103365100077108),(133,1139536064412581943),(135,1044962115666501687),(139,8412710679450598801493),(141,102814404739219),(142,122060556427451),(144,524949447293654315878958399540),(149,32038821863774984626946052),(150,138552828133500),(151,1153061708514427087),(152,633898146602546530435076145214),(158,5792975780109901430917),(161,38387305946415151916163113),(162,1794205),(163,572013781216280623),(169,76170443977819527712964661),(170,7821991513133123534903),(171,218259904036963),(172,224307217989731),(173,55528894341140),(175,77380587548290036698243229),(182,1139536064345866327),(183,139104932773974),(184,486444291670253573),(185,9335016388727627497524),(186,10773132750418941878276),(187,10773348923201055662084),(188,3691151367),(189,95119098552372),(191,92919806599220),(192,125905154768936),(194,828757449729155124),(195,1031427680371900468),(196,139102583201879),(197,774711505958502453),(198,1026918033095172228),(199,2150183033198864486649485104529412),(208,80273342496881),(209,572019281995948087),(210,7181353014),(211,1139531659587747901),(212,74960411403106669539819572),(219,7010591510958125006983),(220,508962286787174408),(222,38387453335714109019439118),(223,56630687998007),(224,1035923583082487942),(225,1035927981531652233),(227,4685981960860659916841),(228,572019281995743270),(229,9445872513348574822452),(234,1144053407936053374),(235,262474118076930293647676858374),(236,69827377856572),(237,563017031214809165),(238,572013783363805225),(239,139103723774005),(240,572017632728195119),(246,32989308690452),(247,8892267504962184126609),(248,8560118009300698333224),(249,88255274419400942389723140),(250,110016861775403971802210345),(251,76472675441738631538253972),(252,999917878827942045),(253,7859236316688510255249),(254,1139543211306033340),(256,140204712419449),(257,1819524075560099884),(258,14429741119),(260,572019281995808830),(261,67103315912816914985099409),(262,563017029469773901),(263,102266259734690),(266,29140346839060),(270,62129789452333),(274,34088551882759),(276,76473302838225805165371445),(278,1139542655241158743),(279,138554371768461),(282,9150242665829321605160),(283,56628540219439),(286,30239925592079),(288,30240126828564),(289,61026586763311),(290,17614360195764928077464281604348329988),(291,515040184249637175666559483956),(292,138546787303478),(293,7637740256174667792519),(294,537330359618613449152261136518),(295,563017031214538760),(296,8449599697538193727694),(297,72846599139315178533879943),(298,572025879736934494),(299,981901281026252884),(300,76473007690303589288525981),(301,55531041890345),(307,563012081197359145),(318,56630687809591),(319,118211795460148),(325,56629077106735),(326,995408777883852853),(327,8322211925),(330,508967234589573165),(334,11953940565910712549380),(335,103916265185332),(336,38388006967747942606889026),(337,103366442385460),(338,103366442254388),(339,101166076821556),(340,959370085729984564),(341,846777896022474804),(343,1080950232634671236),(348,37782842964545845244370985),(350,311994441502579288907440308268),(354,463926292661067829),(356,101717107875892),(357,136901614297140),(359,136901614182452),(360,101717040758837),(361,136351858475061),(363,136351858360373),(364,90716622331972),(365,69826370838587),(366,103915459944500),(367,262473816841743702751833014276),(368,118478530806414892184436742),(370,1080932088410931287),(371,1031441425005322292),(372,9371945888628964769934),(373,1139532766214004893),(382,103916399468596),(383,1139514621251829812),(384,69827377619015),(385,139100905775156),(386,139100905906228),(387,1139511871331794996),(389,47833453879334),(390,62129789444141),(398,21103644531930654356122563617545666566),(400,38085074311363111413989420),(402,140200551743650),(405,1148539962515472529),(406,851275997957562420),(411,80273342496835),(412,122105418752059091603234853),(414,564567156693232331873968038020),(416,887298196832829572),(417,896305396087570564),(421,68727664648261),(426,1842018981268070406),(427,9335043396577402855492),(428,11953940565911115702276),(432,116561924366468),(433,125358017388676),(434,125358554259588),(442,60480052453383),(443,807167736395668423811933470726),(444,8892375605649576943782),(445,846777894210412596),(447,126458200178887),(448,7181492262),(449,1116993323036344440),(450,68723168157732),(451,7181492294),(452,2150098843603716459575852614696964),(454,77380661294669605875671081),(458,9335137998564366721076),(462,191323345494095),(465,15053020595190753755202),(467,923326993851793540),(469,101166680801332),(470,932334193106534532),(471,1416267479901558024828989197322965941538373676),(472,2271892349123781870744622598766658),(473,986377388634980484),(474,572019281996062807),(475,119860593524899),(480,572017632728244265),(481,3020234788),(483,77380144830940816575168676),(484,1044961016020639797),(485,1837520880809984078),(488,68727060734029),(489,382843355748802580),(490,1393962651314563488336662372927397546437230636),(494,140752254001297),(495,2292174759633242354063866572644372),(498,4686036001306335371334),(500,1031427681042202664),(501,1026938377012428841),(502,69826572378191),(503,20771337580031890126993015319470374932),(504,262464748901864310168371920935),(505,120960776265873),(506,932341889620869256),(507,1144045712428294318),(508,918843738142515350),(509,4612176957520579371028),(510,9298019301843981729844),(525,172882053798822848574626307808197697978412),(527,68726255362056),(529,36890458415879869743817126972372623368),(531,963886880704634934),(536,29140413915141),(538,4612194981816908029993),(540,11602063195353563339399081620495794728700148564012),(541,20771378196847903958446244107160961090),(545,69276145475639),(546,172884213794315995133209796394834230362156),(548,20771337580030681127386425495774412844),(560,69825297096755),(562,1139528363938881623),(564,9150548896857805537302),(565,37782843027612182946160681),(571,105015642783906),(572,262463237855265752722788368388),(573,8560329651539981877303),(577,69827377635407),(578,1144031967324389497),(579,1153060607525888052),(586,1139540462392680636),(589,1153060608197370013),(596,1148550410828750993),(601,17614360195764928077450771906454282244),(604,120960977658043),(605,140202431127709),(606,1491011),(607,131949919002691),(608,1031425479670800436),(609,1139529467276009524),(611,172882219891435472146736214172273341415428),(618,216060880781411),(620,4686036000755170074677),(621,55531981676597),(624,2576175536713622981926657091674158),(625,56630687965263),(626,986407079945412756),(627,16980279380),(628,139104932765880),(634,1751936542622015492),(636,8389484597),(637,69827377602630),(646,9335137986469269258326),(649,46733808074805),(654,309517048569435384261571362857),(655,55531042127892),(656,463926292795285545),(658,140752254075095),(659,6778568709),(662,1153060607525593172),(664,117661972529273),(665,8523726907),(668,1139543212245565526),(669,9445872497398072909877),(672,110621398517234025747955790),(674,69218862224589580804358277),(676,13429734148748914294828),(677,9445849980507434696789),(678,37480722248663321169739820),(679,66498779058382577106280518),(682,614085361879007123893392539768),(687,1139543211305574545),(688,1135039063399366828),(689,1182078347344515509260360530214406964056834054),(690,1135039063399170220),(691,20937612838342762561661904518285475858),(701,13503521126143398363182),(702,13503584177088541343790),(703,13503584176538181550126),(708,9334710100518767632471),(710,139102583545977),(711,1085469776657268881),(712,5152326320067807220812740979441799),(713,1144045712428351662),(717,59380540940373),(721,4169450593401734242312),(725,572017632728301606),(726,62129655373872),(728,13221224527),(730,140752254066896),(731,117110270566547),(732,3800470679780835377161),(733,46730720731144),(734,8560320664684377120860),(736,68727664943181),(758,68727664844845),(760,2150190453584401461496005454520324),(761,9335034404227326812244),(770,32039928803546090068017158),(777,33854018585813373099032620),(781,2576143349062458126700080636739628),(783,11601929388159614536648178681503009112607968002087),(785,77380107883402327472971921),(791,1153060607526371543),(794,140204444451032),(801,1751936540138848260),(802,2150190459327278751542655389589525),(803,1769950938648330244),(804,1787965337157812228),(805,68725651447861),(806,1751958533056086060),(807,1823994134176776196),(808,3318039),(809,1842008532686258180),(810,8412535012123069562933),(811,508963386433019940),(812,8781650092566124806215),(813,34156065541748349005865026),(814,55528357437448),(815,262470492037476332793191841836),(816,88255274414892394825711620),(817,3219739),(818,141304357945456),(820,9150418318860917334084),(821,3350811),(823,3252517),(824,968354193227153534),(826,3350821),(829,3252519),(831,9408924972660920287408),(832,3350823),(833,1769972931565568044),(834,14646976032994075500562),(835,1783483730447679532),(837,1819512527466643500),(838,1842030525603495980),(840,13355786308),(841,14499402080404399087634),(842,118208037281844),(843,14352044320389790793794),(845,16711385214),(846,118761551274036),(847,47832446869511),(848,56826302378620841930293300),(849,3252549),(850,3318085),(852,3285319),(854,14942340130748496445506),(855,138554573168781),(856,14610298737421724516418),(858,8043744303019680432249),(859,8389492795),(860,314474552821487178761835659324),(861,855785096552194183),(862,572013782222954537),(863,3318097),(864,1139528367697477686),(868,110016861820450416188162124),(869,3318109),(872,136353804877980),(874,3318111),(875,1139538264442904628),(877,80273342496875),(879,1026900988382969956),(880,954843394345042004),(882,1134987379439861884),(884,67793163363561775000773786327532978220),(887,122604070346807),(888,1143994578694602878),(889,131951194325124),(891,963850593599782998),(892,819735405523927094),(893,1035908187637710950),(895,80274013601924),(897,1085494519158644788),(900,88859848225856477404135430),(906,76776087785532471915626588),(911,68723637919792),(912,67625804152854),(914,8892267487368790024334),(917,572025879736737840),(923,67627347927078),(928,136351858475049),(929,572019281995890735),(930,8117414155483543019572),(931,68727664525357),(932,1153054010255270033),(934,490921499461754888),(936,999903583431532686),(937,68726255427661),(939,968391028007673908),(941,139103590449315),(942,1035945576267456614),(943,1139543211775336593),(944,490925348289355796),(945,1153061699789250623),(947,139104932765884),(948,572025875709927444),(949,136903493451933),(951,110016271317446433922424869),(953,140752186958037),(955,38388006922701498220994582),(958,571990141984759834),(964,1139536614571483293),(969,47832447131655),(970,596754201993243226928542097553),(971,2150098844208105591415719610859524),(972,1139536064412590180),(973,1139543211775819981),(974,1035944469373296661),(975,1139537163924217958),(976,5704736821),(977,56630687752199),(978,1751958533391704108),(979,563009331076177940),(980,66498779238543056218144881),(981,1842040974185308206),(982,33854018585804027250196524),(983,2150098844208105591415721020260358),(989,56631426015279),(995,8412544052311901675572),(997,1117012568181407864),(999,1031444175731146949),(1000,103365099290645),(1001,140754468700333),(1002,1044962114592628775),(1003,8412706206640183156788),(1004,32989040254996),(1008,1116972980930379896),(1010,2048766033420227578026672261546020),(1012,139102583947420),(1017,47831507435527),(1025,140203907670199),(1032,9445732879214299815996),(1038,62128782958640),(1044,418881500093194260),(1046,314474553042897657137050665020),(1050,123616465476733269268643844),(1057,56631157776466),(1058,69827377741886),(1059,1842034377115516977),(1060,563009333223923780),(1061,69825297276990),(1063,46733271162933),(1064,463926289976598566),(1065,572024230469492798),(1067,9335137995816192155860),(1068,116556286443604),(1069,172884213733441532548490762894531248013358),(1070,34088551882774),(1071,1117014217448464504),(1073,60480052568134),(1074,1153060609002873052),(1075,32040039506532928642973762),(1076,1135026966891733116),(1077,9371909859826039488560),(1078,1044961021859758229),(1079,999917878290653329),(1080,5839020053),(1081,69827176415287),(1083,2875675),(1084,16711139414),(1085,51133398310982),(1086,959370087072161844),(1087,55528894136325),(1088,2515298597341356101072851143131141),(1089,1139529467276009619),(1090,105015844151461),(1092,9445872508949925167261),(1093,172884213875445632943427382281201384898606),(1094,7859141733400089698356),(1095,1139527816062410804),(1096,7010591510958125162646),(1097,572019281996062765),(1098,1148554259388268664),(1099,62129789829199),(1100,954845043612090420),(1101,314474552821464661863076216894),(1102,140204712829116),(1103,140754468184116),(1104,6241755206),(1105,14429741110),(1106,69822679760934),(1107,13540387581146570522690),(1108,2271904730338006202848682145497134),(1109,441403896880578610),(1110,779215654804922503),(1113,117111142457365),(1114,563012082606768164),(1115,103912238432364),(1116,139102919516317),(1117,495452588020785190),(1118,34088551882790),(1119,1139514621251829917),(1120,117107988676660),(1121,59380406648917),(1122,846777895552704564),(1123,69827377856604),(1124,69822679785510),(1125,68725181440053),(1126,68723168157716),(1127,8855464076159572877366),(1128,1062977070776885301),(1129,963825851366547497),(1130,68727664943149),(1131,563017031214342189),(1132,572025879736582199),(1133,5369282601),(1134,8412535003326976540692),(1135,279806489139349892591050481705),(1136,8560320664684242878556),(1137,32947139713126520442175554),(1138,67102135280663800927461526),(1139,55531042119757),(1140,4698177577),(1141,5369266181),(1142,38387896282777701094899756),(1143,1026920776303419446),(1144,2150158273491421307821162794336277),(1145,69826370789398),(1146,563012083211083817),(1147,563003834994483255),(1149,1777731),(1150,1031425481348718644),(1151,12282200184),(1152,9335133490566223077428),(1153,20771337592412197324946041076980236332),(1154,76171182140351087094431797),(1155,563012082606972988),(1157,68725651431484),(1158,76776087749504217673031735),(1159,1139543212245098548),(1161,20771479608898339994623588610886451244),(1162,1153060607123234868),(1164,391851654649405462),(1165,139102651064453),(1166,69825297047590),(1167,104466222637213),(1169,129757943210147),(1171,572008833883758630),(1172,562984041973194793),(1173,30240126844950),(1174,56630687752233),(1175,1044961021926867077),(1176,68727664902197),(1177,55528894308390),(1178,990909028627619987),(1179,7674638263315883761806),(1180,563000534983155732),(1181,86321730322579),(1182,454917444138770437),(1184,2535563660369472862852026797801476),(1186,4612235519711112765517),(1187,72543961599320227121758308),(1188,959367337286344756),(1189,69827377741879),(1190,127558718431395),(1191,120960709206212),(1192,999919526551462030),(1193,127558718095469),(1194,572025875844210729),(1195,140752186900637),(1196,2150150837689829395888759013261316),(1197,3221561382),(1198,495452589698629654),(1199,139102651064516),(1200,936845491261546632),(1201,572024230469492830),(1202,631415917375819351915316256820),(1203,125905088127045),(1204,572019281996038231),(1205,314470321470415540720478142508),(1206,139104395436084),(1208,2150170653798176453410861072367660),(1209,15503179830),(1210,846779544820154508),(1211,69827377872990),(1212,1153054010657931471),(1213,72846304058987637320040653),(1214,1153054010255270095),(1215,594277717488728213050742702213),(1216,563017031214735420),(1218,8781474434586324025489),(1219,69827377725500),(1220,56631157776406),(1221,109408319979558),(1222,139102651064468),(1223,990909029164294196),(1224,127558718357541),(1227,1080981565830127687),(1228,56630687973398),(1229,56630687997974),(1230,60480052453414),(1231,1463717712080592900),(1232,138551150108828),(1233,9408623198495906701364),(1234,60480052191239),(1236,572019282331623472),(1237,131951059345446),(1238,999900284628361366),(1239,1085464276951466120),(1240,110621361578704934185582662),(1241,56631627538470),(1242,8781650092566125265041),(1243,77077212084470798091427892),(1244,130300651741244),(1245,69827377872958),(1246,572019281995980887),(1247,125355601207437),(1248,309519165997544756919495245870),(1250,21104029996757999467979210290090229806),(1251,9445818455310043119823),(1252,9445872508401713086677),(1253,454896551270432809),(1254,50583239294995),(1255,4612194980714644938793),(1256,110016861820450416187842604),(1257,103366442131508),(1258,9371945888629166096526),(1259,563009333827960868),(1260,279807395833728110513388732462),(1261,9408956491259765301368),(1262,101166009712692),(1263,2150190453584585897409895756611588),(1264,1787965339640979460),(1265,572019279110004777),(1266,131956026753228),(1267,495452590638030889),(1268,4575301489270905651248),(1269,8560320691076481712180),(1270,117110337724468),(1271,68726255394893),(1272,47832917008403),(1273,4161200147),(1275,3221561380),(1277,1085495068914458676),(1278,1139536611417161780),(1279,572019281996062790),(1281,55531042111529),(1283,218257487446025),(1284,986405426919800972),(1285,16913473660),(1286,936845489248239751),(1288,38388006967750141965844546),(1289,623994324093756105477585870970),(1290,16912310332),(1291,572025879736918076),(1292,262473513798528459466831339524),(1294,1080950232232017972),(1295,8389484636),(1296,68725651243067),(1298,1117010915222388856),(1299,69827176046639),(1300,6308945939),(1301,131956228079773),(1302,463926292795170823),(1303,548905),(1304,968354193227153462),(1305,463909248687333417),(1306,2555860942180513008015369606545454),(1307,68725181653069),(1308,8389361723),(1309,1139497027320774708),(1310,56631425687559),(1311,56629546967087),(1312,122060489269405),(1314,56631426277455),(1315,170159960956072910758540519196124294455300),(1316,1769950940997263366),(1317,59380540940356),(1318,69827377618952),(1319,69826572312617),(1320,51132660031496),(1321,8523595835),(1323,56631627014151),(1324,563009333827764284),(1325,108312969494662),(1326,22542538678277),(1327,314473948358577372546760015938),(1328,55528558764037),(1329,14647012062338702442500),(1330,972895727079120967),(1331,46733271146501),(1332,136903425769556),(1335,1085481321462112396),(1336,117108928127037),(1337,69826370822199),(1338,2271899778577775274351287710793772),(1339,8892402622299001897102),(1340,1135026966690889852),(1341,270245117720600596),(1342,139099160354837),(1343,4685936913316762279958),(1344,981902380337037398),(1345,50583642480708),(1346,2535581006945265998886185518415876),(1347,56628540153892),(1348,572019281995948094),(1349,139654687866934),(1350,69823015346224),(1351,563017579627978772),(1352,1153042465383096465),(1353,995412625436229764),(1354,1002769818647417039808016850965),(1355,963870935705747542),(1357,1085463727195668620),(1358,1842020080779714564),(1360,2555860939762476901350322098241602),(1361,936845491261546636),(1362,1085481871150817420),(1363,36225803848218860095417624418302214204),(1364,792713258406576263),(1365,2576175538829833561149505236582446),(1366,68726255534157),(1367,999917878492373149),(1368,262473816915476627055050080276),(1369,1712195),(1370,12027736550504988786756),(1371,56628540227631),(1372,558512880086581315),(1373,17614360195764928077450771906454241284),(1374,56631426162767),(1375,1966243),(1377,131953677287536),(1378,17614360195764928077464284904494039061),(1379,563012083211083824),(1380,1121476580557750326),(1381,563012082606833717),(1383,1144034166146474110),(1384,139652406165558),(1386,62129319985231),(1387,572019281996005438),(1388,9445849979407117680760),(1389,9335088446873300566118),(1390,842263300809064500),(1391,68726724976693),(1392,262471701406067351385574752260),(1393,563012082741321796),(1394,140752186966229),(1396,120960709206164),(1397,1035925232349929606),(1399,2535581007851702181243768159764486),(1402,47834259308599),(1403,279806489139340884292954800132),(1404,5839020087),(1405,563017027187785773),(1406,5704802357),(1407,1144014920800567422),(1408,563012082606710825),(1409,120960776315013),(1410,114906549305385),(1411,69824827285557),(1412,139104395952333),(1413,1153061708514443439),(1414,9371981886633818906665),(1416,136351723798648),(1417,140754602885328),(1418,1153054010657964177),(1419,1139543211775852689),(1420,72845455315074671814230149),(1421,113812205592726),(1422,5839020054),(1425,139104932765844),(1426,140754603065534),(1428,1144032512986611838),(1429,118211795779732),(1430,14429438019),(1431,140754603065407),(1432,548885),(1435,69827176546359),(1436,572025877991907383),(1437,572024230469492791),(1438,1139543212447015076),(1439,69822679760918),(1440,69822679785494),(1441,572025879736934455),(1442,120407060562062),(1443,1153054010523713743),(1444,2535581007852476854415173825634308),(1447,572019281995685910),(1448,1153054010255253709),(1449,118761551274132),(1451,1135039063399170237),(1452,69826572509251),(1453,62129789599785),(1454,68726725247029),(1455,9445881515600430956689),(1456,8892253978219175354504),(1457,21104030011616605075622450587020656662),(1458,77380661380308926557970608),(1459,12839496884085181808716),(1461,140204713017564),(1463,120960776274015),(1464,7674638263316420632718),(1465,262474118076966323544475885574),(1466,32988906012695),(1468,8707908163813171175630),(1471,923324245609709713),(1473,47832447131668),(1476,62129789599789),(1477,69827243204646),(1478,2150170653798250262905154383044652),(1479,1139547059529613432),(1480,4686036000755170132021),(1481,1085497268072390820),(1483,936844939492425864),(1484,563017031214538822),(1487,6912925715),(1488,423386197889835030),(1491,170161456337575601869779096912309474443270),(1492,69825095983126),(1493,2028451430121150961243719104249860),(1494,563000534513369133),(1496,9445849980507434696916),(1497,68726255427637),(1498,77078171661973341225738360),(1500,68723436593188),(1501,140752254075087),(1502,121504558719036),(1504,3556950021),(1505,60480052543575),(1506,60480052568151),(1508,47832446959624),(1509,68725852823612),(1510,54432000286740),(1512,1139536064413335652),(1513,38085074455495893286748226),(1514,9371513495230343659596),(1515,508962289807368260),(1517,47832447107091),(1518,563017029335531597),(1519,7584178217),(1520,26391030702085),(1521,14315123789751604518916),(1522,463922444504588329),(1524,1121528813132120209),(1525,74960153031586150884679800),(1526,12913288373875587530812),(1527,1153054010657841309),(1528,62127776063527),(1529,68727664771117),(1531,69826371084375),(1532,572017629976780822),(1533,382851053470777349),(1534,2576128491667288936085707345477676),(1535,33539064520726),(1536,1080990362929848399),(1537,252559716987521837668862312452),(1538,12876304794493026664514),(1539,140204444393629),(1540,117108525670452),(1542,46731995824133),(1543,136901412503606),(1544,16711139382),(1545,262460819745340580137078677510),(1546,572017631654699070),(1547,16711139430),(1548,1135028616428109948),(1550,454892702778335252),(1551,116558701961237),(1552,1067474069576982676),(1553,262473816140686350512724017158),(1554,32039965719555534293139522),(1555,72543740504128461177274513),(1556,572024230469533775),(1557,69824827506767),(1559,138552894521398),(1560,558512881428783188),(1561,138550747037782),(1563,572025879736934462),(1564,277331515939669825596911108140),(1565,47832917008437),(1566,126458266435638),(1567,3911124121526621863942),(1568,454892702644117512),(1571,68726725238869),(1572,51682885427219),(1574,999885439006564494),(1575,5369266217),(1576,4685981958108189401125),(1578,16710983782),(1579,60480052453427),(1580,262472003489939295253937274900),(1581,463901001410486280),(1582,140203907580049),(1585,33853834064321745236099138),(1586,55531041947701),(1587,571987392802971689),(1588,936828446482432135),(1589,277330608654910225075193528328),(1590,47834460635191),(1591,47833453936695),(1592,1153043564693422237),(1594,120960709206224),(1597,68725584339004),(1598,3763527634444456624148),(1599,11073355817),(1601,262474421894980846719814647812),(1602,136903559659574),(1603,118211795878045),(1606,68725584339012),(1607,136903559987286),(1608,68726255476821),(1609,69825901322327),(1610,4686036006805369921598),(1611,283753167957860360),(1612,309518863655422903468123865154),(1613,62129655382057),(1614,62126568210473),(1617,68726725271643),(1618,29140078370836),(1619,1153060608667254845),(1620,563012082741321813),(1622,68727060545581),(1623,37480611536681379444654146),(1624,1117012568382251128),(1625,14647106646730057334788),(1627,7305658333200229924999),(1629,563000534983155748),(1630,125352782102582),(1632,16912310325),(1633,14610330271413866733609),(1634,13429788191944442880044),(1635,119688268305299409180672066),(1637,140203839586358),(1639,139104396026076),(1641,69827176136751),(1642,20605326119331164229889256190315462700),(1645,1157564204669861942),(1646,1085497268072390852),(1653,855785096552431751),(1654,1819512527802261548),(1655,69827377356839),(1658,2028404387190916764624879892971526),(1660,4612172457768235868181),(1661,1135007721545826428),(1663,76472675441733133644497041),(1665,855785096552456327),(1666,14905541237437054664757),(1667,140204712624285),(1668,88859848212345678522023959),(1669,59243416400319521383055493),(1671,1819512527668027438),(1675,792729751416569992),(1677,1139543211641602193),(1678,14610298718178458845228),(1679,9445872497402972487837),(1680,563012082606972981),(1682,1139543211775852751),(1685,136354408792184),(1686,32039855016569794759639046),(1689,572024230469156911),(1692,51132458631176),(1695,139104395952335),(1696,77380144848943670346776751),(1697,463901001746030614),(1704,121509860581523),(1709,623994323909329231776048251037),(1712,120960574849045),(1715,76171182140351089174880404),(1716,2535563671855448907461402672087084),(1717,136353469276280),(1718,9445849979407519645781),(1720,16710983734),(1721,47834460512309),(1722,136354944974902),(1723,140754602918104),(1728,16710942774),(1729,62129655382077),(1731,837764099563708551),(1732,67102135271651103778979985),(1734,1085481871150817416),(1735,314468809833471633322033012780),(1737,314473646016437503046470615084),(1740,136905304817776),(1741,1153060604506030237),(1742,56631157776469),(1743,56628070391815),(1744,69827176570927),(1745,727939572700690847966047551493),(1746,8117526762517462917253),(1747,544741073195570517879846666373),(1748,113812205387921),(1749,62127776047141),(1752,140754468643004),(1755,139103053717710),(1758,16980353108),(1761,125358352932996),(1767,56630687858729),(1769,108308808261673),(1770,572019281996005463),(1772,508963389520404559),(1777,11953940565911384195142),(1779,1842008535035191302),(1784,69825901289527),(1787,33853834064321745236041794)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2a318c5db0ffd 0x18e63868719000a 0xc9c52d80f9036d 0x22342db843d054e) (w 0x6de2468c0913da 0x95c03c8031172d 0x3e400286e10e16 0x369c31c467781ea)) (q (w 0x19dc37b8031006a 0x19de2f780f901ea 0x64442283310399 0x26b41638027093a) (w 0x2ef433b46799122 0xcb40b084770cf2 0xeac4ee812d05da 0x51418382a5054e))) (q (q (w 0x17ac2f281b7090a 0x2a5c0028898860f 0x1437b467781f2 0x31a233ec8990cf3) (w 0x52400b811f081e 0x51416180531b52 0x234c3fe4053811a 0x221412b81208587)) (q (w 0xb741f582a3000a 0xc8c45688fd004e 0x18e402982c708ee 0x34433b867d002a) (w 0x5140db830701ae 0x4ca090c5ef0bd6 0x4ce03c837b027a 0x10242078a2b12fd)))) (q (q (q (w 0x35c03c802d1536 0x1f1c051402d8122 0x6a406b84c100f2 0x177c0a283831962) (w 0x4ca0dbc3270122 0x177c1c1413381ae 0x1db2099c32d0266 0x4840db81330bbe)) (q (w 0x6de2ef87188267 0x6da099c1210266 0x20463441b78242 0x11dc6c486bb1a56) (w 0x104c3b6808d0e4a 0x2a9404087ca860f 0x36a40d481c1028a 0xc1c20985e9058e))) (q (q (w 0x61446287e08647 0x6161938477065a 0xc8e3b683070646 0x1f820c2c76d0309) (w 0x704575893b005a 0x6142f482c70352 0xa92016c323143a 0xb1c35d8053048e)) (q (w 0x24dc0c682a280a7 0x11dc19688fd115a 0x2d146588053064e 0x1db4016800d011a) (w 0x48409981b70bbe 0xa8c10f8b70801b 0xb6046801508ee 0x18b42998b5b0c3d))))) (q (q (q (q (w 0x15ac54482090392 0x1ca41ff84130e72 0x8ac05340538e6a 0x234029802d0442) (w 0xab437e873f0e66 0x5423b82110622 0xb600685e90bca 0x2d4422833112b5)) (q (w 0x1cfc399872f000a 0x1640138151093a 0x340c2f5873b0322 0x17a401685df058e) (w 0xb600685e501f2 0x14c44d088c10549 0x14e16385eb0382 0x230402ccc7f054d))) (q (q (w 0x71402980fd0a62 0x252400e41218c02 0x4ce07e80f50a62 0xa9400e811b061d) (w 0x14c446089490756 0x48208dc1330bd6 0x26fc20980ab04ba 0x130439c82a70f8e)) (q (w 0x14c400e82a11182 0x14c07e80f50e5e 0x9c39a87290e66 0xb42f486010236) (w 0x1794006873f0dfa 0x46e232872e80a7 0x14c090c73d0bd6 0x23041fe4053801a)))) (q (q (q (w 0x14c2f585310236 0x1fa2016c02d001a 0xb447f405389d2 0xe5c251400d801a) (w 0x4ce2f48732805b 0x6162a1834b1495 0x21142bc85771389 0x19220c6c5f70c52)) (q (w 0x2ff43438a611452 0x63418d8331062a 0x17dc51685ed030a 0xcbc43d89868353) (w 0x13ec1f2818d0762 0x4cc15081a906da 0x9c2f5872f000a 0x1cfc39a87290592))) (q (q (w 0x34165873b0bca 0x34165873b0242 0x124c2ab83948243 0x2e3c6048cfe8267) (w 0x27f448041a98e32 0x141f541b79812 0x6a431c822b809e 0x7fc24980270bd6)) (q (w 0x7fc09981b704b2 0x124c00682cb0592 0x156430e41338242 0x13c25580051502) (w 0x18e45c78da91b12 0x1252027c4770926 0x7dc58d89e50ab2 0xc0c0278c09013e)))))) (q (q (q (q (q (w 0x13e23b80f90926 0x240431c822b171d 0xaba027c027009e 0x28ec07b8137006a) (w 0x6a62498303143a 0x25b40d485eb009d 0x3416582c90266 0x157c3ac404f8242)) (q (w 0x2afc3b685890dfe 0x13c00c8011002a 0x13e090800d0596 0x35c105807f0269) (w 0x120408a83b3013a 0x276258869501fa 0x29bc09f885f0271 0xcb403f82790e4a))) (q (q (w 0x4ce209832708ee 0x247c0408aa5041d 0x15540468d2b0e4a 0x104c3a287e10706) (w 0x204695413f8266 0xcb43ca80911536 0x1d4458c41a98826 0x34ac6d480930706)) (q (w 0x6de209849110be 0x7fe08880d1026d 0x4cc0d481b7027e 0x2340a441338e32) (w 0x4dc604867d0cee 0x283209fc1ff0e8a 0x47e604867d023e 0x6a607c8da9002d)))) (q (q (q (w 0xd04002843d0dc1 0x4ec04081a90dee 0x454089858f023e 0x7fc3a28413027e) (w 0x4ec08f8138827f 0x4fc23b807f04f2 0x47e209874503fe 0x2a6c09282c10291)) (q (w 0xb7419684770122 0x53c15f814a827f 0x6a458c83428293 0x52423b81110226) (w 0x1ad40498a770e4a 0x26ec4228569093a 0x12142fb860f065e 0x1204248848d025a))) (q (q (w 0x104c09f811f08da 0xb2c0908133009e 0x47e2f285eb001a 0x17a421e8dd30e21) (w 0x1c42099cc09091a 0x4cc31c413f8bd2 0x9c165811f0e1a 0x17ac090800d0592)) (q (w 0xf5c1a28668823f 0x153a099ca09076e 0x116c61281a986d2 0x1d3c0998081076e) (w 0x302424687550eca 0xb2c3b680050eaa 0x49405141338592 0x12d4049814900ee))))) (q (q (q (q (w 0x7641e285350266 0x302453880f70c1e 0x17dc00284130eaa 0x1db43b887590dfe) (w 0x4400a815d0eea 0x17942f5811f0032 0x48400682cb0592 0x373c5b9411f809e)) (q (w 0x2b8c412412594a6 0x4ce420883b1032 0x74c0e8821b024a 0x59440b41b78a52) (w 0x74c0db81d9024a 0x4960998a1503a2 0x4944028aa71011 0x1f3c1a080410266))) (q (q (w 0x18c21e834506ba 0x17a405380a304ba 0x36c0a082ed0466 0x27940408b7f03f6) (w 0xab42668957093a 0x16dc6048abf004e 0x48413f848d07ba 0xb2c2f2804f0c82)) (q (w 0x49608f800d0592 0x454255808d0291 0x103c4bf89e50de6 0x30242db83dd024a) (w 0x47c3208121091a 0x1794027800d0596 0x524046809c824b 0xb2c08a84ab1762)))) (q (q (q (w 0x103c2da8458813b 0x28ac04e89e51522 0x3da04ecabf0596 0x1164053820b043e) (w 0x133c09481270246 0x24c1ee84090292 0x2afc090809d096a 0x13c08f85e50c82)) (q (w 0x276092800d0596 0x236c5ad84ff027d 0xcbc2cb81d88247 0x133424e884512ee) (w 0x28ac4d5812307fe 0x13c38d86410242 0x47c38b82c9004e 0xb2c04e85e50e3a))) (q (q (w 0x32544634121801a 0x1334408846d065e 0x15ac09f412387fe 0x48425a812316b6) (w 0x27438b871d0e36 0x1794027811f0c82 0x3416480270596 0x13e31e8088801b)) (q (w 0x2263d9803d0d81 0xeda04eca070721 0x108a08fc4a7095a 0x114c1ad811f05aa) (w 0x47e1568a5b004e 0x48629a8a7103b1 0x25341a083611246 0xd02092c3410de2))))))) (q (q (q (q (q (q (w 0x4a62ee87e101de 0x1bcc59e81250dc9 0x1be2092c12914b6 0x23a41b385eb023e) (w 0x9c03886fb068a 0xd04092850b0a2e 0x181208fc6f30bba 0x106463141299932)) (q (w 0x4a43b88a7d085a 0x313c1c783db06e2 0x47c37083610772 0x142c01386fb00e2) (w 0x68437981250a2e 0xd041a283370db6 0xd94643801c823f 0x1d2a08fc11f1b86))) (q (q (w 0xf4085876d0bbe 0x11141b68438824b 0x128435c412994a6 0x76466981290267) (w 0x17dc2128a710bda 0xee419b86db0342 0xd6c09286e50dbe 0x4961a0811f0dee)) (q (w 0x1bcc1e68c5d0dfd 0x4961a081250eea 0x142c0138dcf0df5 0x5261a286f30a2e) (w 0x1b92092c12506c5 0x145459e89230242 0x4941a08a5b0de6 0x5244dc89228243)))) (q (q (q (w 0xd042c486e514e2 0x524090876c8293 0x4941a0811f0dee 0x176407787e08243) (w 0x3be1a081210eea 0x1bcc28a894d06c1 0x3bc37080050eda 0xd941a0811f0dee)) (q (w 0x47e4af80ef81de 0x3bc3ad816d0ded 0x1d7c00e411f823e 0x1bdc37986ff0962) (w 0x47c090c6e1051e 0x14d4098411f8dca 0x1bfc26f841304f6 0xd3428f85cd0ba2))) (q (q (w 0x18f410286e114fa 0x80437886f312be 0x47c077875b0dbe 0x17743b6411f8dca) (w 0x42c37c411f823e 0x47c2c6876d0bbe 0x42e37280ef0eb6 0xecc01e84570f95)) (q (w 0x1b9408583a7075a 0x47c6db8436823f 0x42c1d686e501de 0x42c4af86f68217) (w 0x2ae2085c0ef0dca 0xa3c618411f851e 0x4c64608898824b 0x2b6a07ec0fd152d))))) (q (q (q (q (w 0xa3c05a41498f3e 0x4be31b812e816b 0x1520b6c3a512f5 0x17740294055801e) (w 0x6de106828e80a7 0x2c620ffc52b0579 0x14a461c42018022 0x83629588a8840b)) (q (w 0x92a10fc52914e9 0x2ce41474095812a 0x91e00c89b68457 0x2aaa0f0c23903c1) (w 0xbdc3d3424b8ae6 0xabe2948b4884b3 0xf9215ec5f719a5 0x2642c842bf86e6))) (q (q (w 0xb063008a128133 0x9a16ac51b004d 0x9dc013427584ea 0x5ee0bd802684ef) (w 0x9a187c519004d 0x143c01343238a2e 0xd062888026864f 0x9a166c2cd004d)) (q (w 0x9c4013427b84f6 0x9be137802684e3 0x9a0f1c1e3004d 0x1cc013407580ea) (w 0x5fe0bf802680e7 0x9a164c2c9004d 0x6ac01341e583ca 0x6b60d680268357)))) (q (q (q (w 0x9a0d7c1af004d 0x6cc01341b5836a 0x5f60be80268367 0x9a0c1c183004d) (w 0xb3c01341b18362 0x7a60f48026859f 0x9a0f3c1e7004d 0x7140e0402783d6)) (q (w 0x62e0e2818a8383 0x1da0f5c1c50a45 0x71416b4077838a 0x7160e282d085af) (w 0x1b92168c52b0acd 0x1bc2090c10b0242 0x178c1a1c46d118e 0x104c29a85af099a))) (q (q (w 0x12c40b086ff09e6 0x1bec09080ef150e 0x1be437983230a16 0xa3421b435d8bd6) (w 0x37e595845301be 0xa3617d874d03b1 0x28c40778991150d 0xd962f386fb06ba)) (q (w 0x1b821b9c18109e1 0x37c37c837b9196 0x3bc1b283730bd6 0x37e1ae83ad0242) (w 0xa6a1aec2f70241 0x9621b2ccbb1166 0x13cc29a8b5d1166 0xdca1b2c36502c2)))))) (q (q (q (q (q (w 0xa0445143958646 0x1b7c06f835d052e 0x13c21aec0cb04b6 0x1bcc19180df02ba) (w 0x319206fc35d01de 0x32c1a6859b07f6 0x1b7c5d9812082bb 0x1f6451840df81be)) (q (w 0x261c236843f017e 0x114c07785e30de2 0x48417b80df0dc2 0xd7617b893881bf) (w 0x8121d3c4130dfd 0x317437882bd1562 0x86c1e286ff0506 0xd7412c82970536))) (q (q (w 0x68436d833705ee 0x37c37b81210de6 0xbdc07783648757 0xf1409443658242) (w 0x261c15e81d90bda 0x1b7c25b86f10bee 0xcdc266849d06ca 0x48417b81a10db6)) (q (w 0x1bca094c0df0dee 0x6345c84365874e 0x261c0ec83c50406 0xc8c276418d85ee) (w 0x86c10b86df13ee 0xf1454a818d0bda 0x17dc4c381d90a6a 0xd9409486370de2)))) (q (q (q (w 0x1b6c19b83ab05ee 0x109409080ef0de6 0x4a654980df0dee 0x636564812106f6) (w 0x4a437080df0cf1 0x37c0c687e081bf 0x177c0df86f881bf 0x17d2094c5db0df6)) (q (w 0x18fc49682d5059e 0x1bec06f86f308ae 0x2b2409486e10bb6 0x1d2437f41298fc2) (w 0x1bdc22a86f30c7e 0x30fa094c7e10252 0x3a40808c5908e2 0xa1c11f861a831b))) (q (q (w 0x2d8c10bc2b70576 0x26ec3a383e7031a 0x19c42fb83191296 0x1b6c19b800d0df2) (w 0x110409080df0342 0x1b8413f801c831b 0x1bc200ec0df031a 0x14094418d8bc2)) (q (w 0x1bda1b2c01d0dee 0x1be21bdc01d021e 0x1bcc1a0837b0bd2 0x2914550418d831a) (w 0x2bd42278625083a 0x2f0c1b680ed1232 0x20d437a437b89a6 0xdb455089b1083a))))) (q (q (q (q (w 0x324c63143a7973e 0xe4455e83a70757 0x2ab4293837b0b72 0x68436d833706da) (w 0x4840c686fb09a6 0x1be20c6c01d0dee 0xaea19bc0df001a 0x6644f38be50ec6)) (q (w 0x178437d437b81da 0x7437b818d06f6 0x85a1bdc6f30c6e 0x17dc18c8b370bda) (w 0xdec37881dd042f 0x6840c6833701da 0x1b7c00e86f70242 0x68606f800c831b))) (q (q (w 0x14d421e85e10685 0x2e0c37d80bf19ba 0xe540d086f9125a 0x1bdc1b286e1031a) (w 0x1bcc07780df003a 0x15438740ef8242 0x2843fc40558e62 0x48622081888143)) (q (w 0x1e40c6c27b135d 0xdb45e08c028343 0xd040134337809a 0x320a0d9c27b0366) (w 0x1d4055434386d6 0x1cf203dc07b04ea 0x4b403a86e50b6e 0xdee05580a7011a)))) (q (q (q (w 0x1cf2007c00f00ed 0x44c39e43ad826a 0x3c085802f075a 0x83c046812d0912) (w 0x472007c7710122 0x3c53c847d0956 0x2440968771041e 0x194041400f8126)) (q (w 0x1754142828313be 0x205c4e5893302d2 0x20bc11884f305da 0x19610888090fc6) (w 0x263c0328c210e79 0x7c0188033005e 0x2ac031812d055a 0x2ac1bd800f00ee))) (q (q (w 0x24c60c80a7011a 0x170a007c12d014e 0x3154415401f8646 0x1962bb88628063) (w 0x42e13b8271041d 0x1cea08ec4b10fd5 0xd6c1eb82778102 0xdee20784570912)) (q (w 0x2c421d6c6a70539 0x9ac41b88211352 0xdec29a8551106e 0x201c410892d0f7e) (w 0x115c244835b129e 0x2de21bdc4570e32 0xea41d285510646 0x9dc38c437b86f6)))))))) (q (q (q (q (q (q (q (w 0x32c438c427788ae 0xecc13b83d68767 0xea422b848906b6 0xece2b6889684ef) (w 0x1efc24e80e31b11 0x1a9c2008de2876f 0x19c50386530d62 0x302409d43cd80da)) (q (w 0x30943088b5d05da 0x1f7c41584250766 0x210c1db89988277 0xede1b6876d15ea) (w 0xeda1edc26f1545 0x1cec38c813b083a 0x1564357855d107a 0x20841dc82770a6a))) (q (q (w 0x115c1bd8837100e 0x4ee244835b129e 0x35d41408d610531 0xc9c1b984f102c2) (w 0x17a409d427786b6 0x89c01a818a86f7 0x2e0a01ac4f307ae 0x35ac01a8905017e)) (q (w 0x77c1bd87bf0e76 0x9dc1d4816d100e 0x12241ad894f0276 0x302439d413b88ae) (w 0xd6c22b813b087a 0x764405413b8912 0x13f4495418b9012 0x89e2e880ed15ea)))) (q (q (q (w 0xd620685510069 0x282017c02f00ed 0xb042794277800a 0x10d439083451032) (w 0x33c41d836d1b9e 0xf40a4437b884a 0x20a1d4c44103be 0x42414285f10092)) (q (w 0x1c40b48c1d10fe 0xa1414c40839266 0x12c08441698182 0x60c497404b808e) (w 0x299410443b7864e 0x8fc0eb43b995ae 0x44c6c3812887cb 0x5360a681510222))) (q (q (w 0x26a20a8c3bd17a5 0xff62b583fb99aa 0x108e18c88d91059 0x27c455b80f119e9) (w 0xa040308225066a 0xa412040f1862e 0xbcc0f640298056 0x11341f0844a886b)) (q (w 0x99c0ff859e886f 0x10e61e2820484cf 0x2aa2222c4031849 0x9d403f844d80e6) (w 0x11962db8d890252 0x11f618d85791375 0x122600380c10f2d 0x2322248cb9f140d))))) (q (q (q (q (w 0x1eec4b844958332 0x25ac314886312ee 0x22ea260c5f709a6 0x6c00e44df8332) (w 0x123c23f8013002e 0x11fe25689c6803b 0x3192247c5d11479 0x19543da8535194e)) (q (w 0x60459e44ed90ca 0x123c61f44fd8646 0x123e03881090856 0xe9a287c4130e35) (w 0x2ab4293839109c6 0x1446269836d0b72 0x145e411892d0f81 0x6c00b801301dd))) (q (q (w 0x4a00bc4070027 0x25f43b9801b96a2 0x10c4570451988a6 0x146e42185d5083a) (w 0x148e57284b50025 0x5f403f82750461 0xc140bd82a282fb 0x174c0f9417b8592)) (q (w 0xc1642383a28463 0x33401488810481 0x3da066c2ad097a 0x3ec50e80ef02fe) (w 0x1d405145278d2a 0x19bc37340a380f2 0x117c455452982ee 0x150e2f2842688bf)))) (q (q (q (w 0x208c2a7c03b0e65 0x18cc2498b5e8aab 0x116409686390236 0x27422abc5ef0bc6) (w 0x19d434b86eb15aa 0x86c2e981770cda 0x2a3c14b829b08e2 0x2bf4065864b04b2)) (q (w 0x57417b8c7b14ce 0x98c2ba85a482bb 0x19b434b864d0802 0x96414d821b02ee) (w 0x241c1e880cb0f42 0xbdc63d8afd103e 0x13e417b8a6702ba 0x18245e6415d8aae))) (q (q (w 0x46a1d9cad50766 0x15760968633113e 0x27922b3c15d0bc6 0x28340548081011e) (w 0x103c20489e4811f 0xd3c005408f811e 0x43408286670726 0xa1c171859d056e)) (q (w 0x12f463d85fb0d6e 0x272005c9f3055a 0x12f411b868706d6 0x269204ec401055a) (w 0x2e35b800b0b32 0x2854005809d0891 0xf4415684bd0c02 0xcd413189f3195a)))))) (q (q (q (q (q (w 0x2762f587bc8017 0x2bbc61f8c4700b9 0xab425e81790766 0x40432282ba80bb) (w 0xab425e805d0767 0xbe4178832f0666 0x10240938c6880bb 0x25440a789e507e6)) (q (w 0x309c07f805700a2 0x1794213800b0622 0x18e425b824710de 0x1440285ef0a62) (w 0x1741f484268017 0x1ff422c800b05da 0x20143ae88011952 0x142f785670bc6))) (q (q (w 0x17943d8400b82ba 0x1fac310844300a3 0x2e00585e30fde 0x4a02bc52913a1) (w 0x101c5b2405d8126 0xc8c0c083c70026 0x14e401c40ff8c6e 0x120420386b4824f)) (q (w 0x18dc5f78d77099e 0x178c22c86d1096e 0x304a005c00b0bde 0x156c0be414f847e) (w 0xa5c145832082bb 0xd4c5eb417d886a 0x16b448185a68517 0x14f43084321988e)))) (q (q (q (w 0xd4e6638c7b0d62 0x64008801506c9 0x178400543658eaa 0x14d41a288488017) (w 0x6041e3c4ef09e2 0x1206453857e87e7 0x14a603f82750155 0x32da1f9c32707e5)) (q (w 0xdf40da807301f6 0xdf61e78b56836b 0x27322adc0051009 0x232c2aa40c5818a) (w 0x150e2f185428acf 0x23341768d070259 0x8c0b180ad0f2e 0x316c32b85310086))) (q (q (w 0xa040cc8d43156e 0x1f24400826b0a86 0x142f1875d100a 0x17a43e040438016) (w 0x10e2f080428aeb 0xc822acc55916d5 0x316c2b78023055e 0x32b413584df0cae)) (q (w 0x32344b38c46855f 0x327417882ae8643 0x61e16e8186855f 0x123a16ec633113d) (w 0xf8c14381011ad2 0x137c51982b50576 0x256c12f82650662 0x343d9448f8332))))) (q (q (q (q (w 0x137e2f18043000a 0x16b42d08a370901 0x2d6a240c26b1936 0x1c4200839107c6) (w 0x123c24089c10aff 0x327463d8313062e 0x20042ae87c90c42 0x2c002804309be)) (q (w 0x17843ff44818bc6 0x1574240832f055e 0x143e4880109be 0x156c2f180430016) (w 0x14602880438bc6 0x13d4081866d0cc1 0x168c13342af94ba 0x18440a8844a84cf))) (q (q (w 0x17342fc8c9b0b5a 0x9ac17c88d50a7e 0x120640e8bec82a3 0x1ae0358be11791) (w 0xe24624832f0901 0x33b436a831304d6 0x193a240c0ed02a2 0x12045ed81d10d3e)) (q (w 0x1ac076815119da 0x544035812b04d6 0x144095c0ed04d6 0x155c3e287f10c42) (w 0x10c3fa85e30fd6 0x1e945f140438016 0x1834238820480a3 0x17943d941518c1e)))) (q (q (q (w 0x137e00285e30903 0x14e402888cd0259 0x174c3fe8023015a 0x140c4f381cd008e) (w 0x1d7462d8199071a 0x12dc59285690b02 0x18dc18885e31002 0x2c15684bd0086)) (q (w 0x14c2011c00509be 0x6640e681631346 0x12dc58585e10eba 0x8442f185e5084e) (w 0x2c1b286370046 0x58407b40238086 0x41415d4047839a 0x1d72028cc5b0332))) (q (q (w 0x2c2f180510bc2 0x2882011c0230a86 0x298c343405185e6 0x178c093812c815b) (w 0x7362a18043000a 0x12f40cc8381091d 0x1d742f28427055a 0xd9600585e3039a)) (q (w 0xd3432f80630171 0x311c35b89af0ea6 0x142c29a822f0ffa 0xd942c0867f0b8a) (w 0x734300863704ba 0x1f24400826504be 0x178c31c8413000a 0x10c011800b0bde))))))) (q (q (q (q (q (q (w 0xc4c17b851c8047 0x17843f741cd862e 0x178c1b687ea86cb 0x18dc01184b7071a) (w 0xd942a1800b0086 0x1d4379400b8046 0x286442e402380e6 0xe144c08101018e)) (q (w 0xd9646a82f7119a 0x1d409a811101bd 0x2d8424b808100e6 0xc8c01340df84f6) (w 0x54077438d8302 0x1cf2008c0190022 0x60c2a24015990e 0x123e080885c8033))) (q (q (w 0x125e6128bad0cbd 0x24a226fc9e11255 0x17405441cd839a 0x2cdc0d2405d96c2) (w 0x4a27ac52f0a56 0x9ec5b0805d0816 0xc7c121862c8817 0x189c02d862c8a3b)) (q (w 0x184112847880b7 0x532030cc670632 0x4403c807f064a 0x8e611c87ac829b) (w 0x150e03981b1196d 0x5722a2c32709dd 0x60c013415d8612 0x2a942c985be8613)))) (q (q (q (w 0x104620880810aa2 0x4a02bc34f00ad 0x14622abc409081e 0x178c41f455b8c7a) (w 0x31d445c85f28abb 0x11b42c4c7190fee 0x29043e5458d8bba 0x12c4643840d080e)) (q (w 0x20822c7c5dd0fee 0x188c38c45918bce 0x11b4310858f0c82 0x17742c687f708a6) (w 0x4a2c6c5dd0aba 0x18f42588bef1a4a 0x164e2af87188b1f 0x164424a85eb0f7d))) (q (q (w 0x3ba2cdc5dd092b 0x28e0518a25189a 0x83a2cec0930132 0x44408980e100f6) (w 0xf6c45f8cff0272 0x32c42ce80130102 0x4a2070c0111172 0x8c1fa808f00f2)) (q (w 0x2ac04080128253 0x2ae0118cb10252 0x109438c84b101c1 0x11b42c685930c42) (w 0x28a094c5dd0b36 0x14a410740a38962 0x4e408881130046 0x24c45f80130102))))) (q (q (q (q (w 0x6d465880a30122 0x28e38c80111172 0x11b42c9859b0252 0x1cc07741298bba) (w 0xf6e18c889a8273 0x20f42f588cb0f7d 0x4a62ee858d0252 0x4bc31b8bef0025)) (q (w 0x1774094855c825f 0x18bc23f80128253 0x1cea1fac63d0f36 0x345a094c5dd0252) (w 0xbec53d447f84de 0xd6601583588b1b 0x94625384ad04a1 0x128a253c34f11d5))) (q (q (w 0x2fc40de44ad86d6 0x83a0dec31f047a 0x4445f420f8022 0xc7e008832c847b) (w 0xbfa126c0110499 0x4444642ff8022 0x11de0088476865b 0x23922cdc0111345)) (q (w 0x446cd459d8022 0x168e0088d1e8b43 0x36220fbc01103ed 0x4467f45a58022) (w 0x82e008820a8b5f 0x36a192c0110649 0x444b240db8022 0x119600884648b6b)))) (q (q (q (w 0x1622008c0110215 0x12c4105410b8926 0x28c07087188417 0x109439d84930962) (w 0x28e39d810b0bc6 0x1902070c64b0fed 0x123438c86230bc6 0x28c41e80e108a6)) (q (w 0xfd2051c1290e76 0x386229848b04a2 0x4a42f18987107d 0x1cec2c9883d05ee) (w 0x125441f40a38146 0x83a051c0a30bc6 0x42e23f823d12ea 0x4a60ca81e103a1))) (q (q (w 0x1c9a051c5dd0145 0x1e74466423d8bd6 0x70c0f843f59686 0x96c3da41c383d2) (w 0x255441141f18f62 0x4445bf425b8f6e 0x2ae05587cb01a6 0x11742508c0508e5)) (q (w 0x1f7c1b68dd51142 0x2084403828f1056 0x28c403883d03be 0x152c61240d3907e) (w 0x3754450849d08ba 0x20ac3ef882106da 0x11ce051880708da 0x117461283c51261)))))) (q (q (q (q (q (w 0x20fc2fb882b0fbe 0x20fc4a58d74892b 0x18043208473092a 0x35b441b883f01a6) (w 0x28c300864108da 0x25da239c83701a6 0x34c23985710942 0x28c403883f106e)) (q (w 0xd7c0c18d0a81a7 0x8c07c838301b2 0x5742d241838b6e 0x127438c873b0306) (w 0x37545c781a30f7e 0x20f40ef8821106e 0x57641f80a3100e 0x9ac1fe874d1351))) (q (q (w 0x375425087df00e2 0x201c41e81df1042 0x20fc41b815d0146 0x20842b58bc5102a) (w 0x28c403883d03be 0x13220aec83f106e 0x26f40ae41839a56 0x20dc41e81df1042)) (q (w 0x5760518807107e 0x9840efc19312b5 0xbdc069898687fb 0xf5a069c83f02ba) (w 0x9d40a985610866 0x4ec40a846b0156 0x201c41587cb0102 0x155c246883d0146)))) (q (q (q (w 0x4ee11089368157 0x34c0aec5e11041 0x156425d8bb48443 0x28c01c873b0b42) (w 0x122c3e98325164a 0x292446643258c66 0xbdc5e584a50d9e 0xf6423483d78f46)) (q (w 0x1c642ab84c90156 0x20f424680ed0fbe 0x12ec05188070f7e 0xc9425b86210e76) (w 0x179406987bf0442 0x276c26440ab81a6 0x34c25b846d08b2 0x1fdc147864b0e76))) (q (q (w 0x2ae05188070156 0x34e1d2840715b1 0x1f2a110c2350815 0x34c5848d2b05d6) (w 0x18f45c7848b0e76 0x34e051883d0156 0x4be24684bb025d 0x14a46c683830b39)) (q (w 0x16dc5208220864b 0x88605580cb0fee 0x11946a884590991 0x24dc03d82350126) (w 0x38c03dc5a50a52 0x2c1c3df82210212 0x1cec24e80a3100e 0x2ac38c827b0826))))) (q (q (q (q (w 0xe9663884588443 0xf6620986371626 0x18c3df81a10649 0xf6441f8221160e) (w 0x28c40387190826 0x88639d849d0156 0x1832192c3a5099d 0xe962fb898711c6)) (q (w 0x11960a98beb0b49 0x2343e5807d00ed 0x24dc610805d0126 0x1234520846504f2) (w 0x180405f80cb0fee 0x1cec38c8413093a 0x34c11089550f7e 0x2143e5405d8156))) (q (q (w 0x308409a8033022a 0x26bc42f802f00ee 0x9e449b807f0126 0x38c2d28307005f) (w 0x25543df805d0212 0x2ac39d87190826 0xb5c038849d01a6 0xf6438c405d8442)) (q (w 0x17441f873b00ef 0x17624e80ab0146 0x3d41c182350341 0xa6c10d8056810b) (w 0xbdc12c83d318ca 0x3d6106897680af 0x4d43fb80bf00ad 0x29c11a81410b6e)))) (q (q (q (w 0x34ac42f808116c2 0x9ec042807b096a 0x252c3df87190826 0x28c05585950bee) (w 0x1ee39d805d01a6 0x20fc03bc4b700ed 0x1cec05580a300f6 0xbe209802e80f7)) (q (w 0xb1c69581ef0381 0xbc23b85a50bd2 0x1fda053c413060e 0x2fc0658135091a) (w 0x2a9410781130212 0x3e41c1802f00f2 0x1c6420980a701c6 0x2ac4a587bf0e76))) (q (q (w 0x1ec16b805d01a6 0x2ac0518076805f 0xbe39d802f107e 0x14a404284ab0b49) (w 0x252c3df873b0816 0x1c4031805d01a6 0x2ac01787190826 0x2d8444a832480bb)) (q (w 0x17441f86370e76 0x1c64038841304f6 0x2ac051802f00c6 0x17624c85ae805f) (w 0xfea03bc3230611 0x1ee135856b137a 0x1ccc39781a30d35 0x14c16687270bb6))))))))) (q (q (q (q (q (q (q (q (w 0x712042ca0b0e72 0x21402980a78bbe 0x14e01780a31416 0x176c3998b430d35) (w 0x14c01785df0e4e 0x5bc40440538e72 0x168c1378026810b 0x10542758023061e)) (q (w 0x2eec268849b0ed6 0x27242d081ad0c2e 0x115c441863b0926 0x13a2013cb2301b2) (w 0x14c5058027014e 0x17640ea4027805e 0x1fd42ef87b10346 0x282c02985db0076))) (q (q (w 0xbc042828f004e 0x3e407740278146 0xf5c2b6895c8077 0x29e1b68b4301da) (w 0x2ae1b680ed089d 0x1ffc5a18c071015 0x14c01785db0146 0x2c1c41240d3804e)) (q (w 0x29a09ac5db0c6a 0x123409a82ad097a 0x123409a80ab08ae 0xbc02980d308ae) (w 0x28c64240d3804e 0x4cc6ea4135805e 0x36046088b591ae2 0x34c21282f7026a)))) (q (q (q (w 0x1322069c027005e 0x15ac6ea849d160a 0x2c1c603883a8267 0x5be2ef87bc8283) (w 0x34c05188050282 0x275a029c02f00a6 0xfd443c40d399f2 0x14c013802f0bb6)) (q (w 0x29c0554135826a 0x29e2ed87ef0f8a 0xbc05385df0f61 0x29e09a802700a6) (w 0x176c2ef88cb0f6d 0x15ac62b82968157 0x6fc607414185ee 0x2ac2ef80cb0282))) (q (q (w 0x4d4013802f014e 0x2ae2fb8056814f 0x14c3fa81358196 0x210a0a0c0a7004e) (w 0x373c0738d2d0942 0x5043f984171336 0x176c40f893908de 0x1fd417b80cb104e)) (q (w 0x29c051880500a6 0x29c6cc802f004e 0x2d442914027805e 0x115c3868413099e) (w 0x9c01787eb0c7e 0x165405540538146 0x28c04280cb014f 0x21e40298027005e))))) (q (q (q (q (w 0x104400940ab805e 0x1c3458a83dd0956 0x1884325872f08da 0x1454042863f0bb6) (w 0x109405180ab07d6 0x323c013802f00a6 0x4e2029c0a3005e 0x102c38d40a380ea)) (q (w 0x2fa438e406380c6 0x1764583873f091a 0x14c017802708ae 0x171c2c380128157) (w 0x2fbc209827b0952 0x1cb43fd870b096e 0x9c16a80ab160e 0x6a055c053005e))) (q (q (w 0x1c9c2468145168e 0x9c05587b108ae 0x6e01785df005e 0xa3c06580a7004d) (w 0x303a053c01b00a6 0xbc02980a71ae6 0x18fc01785df0036 0x4a00dc027005e)) (q (w 0x2d44572852312f2 0x153c12d40a788ae 0x2ae01785db0036 0xa3c50584e90f61) (w 0xf7401a80128273 0x24e44ab834508da 0x7c420980cb1b9e 0x29c39387050f62)))) (q (q (q (w 0x24b431f813905ee 0x14c013802f0156 0xba013c01b038a 0x24b46074035982e) (w 0x6c029802f006a 0x18fc053401b804e 0xbc2ef801a804f 0x12842bb86268037)) (q (w 0xd611f8504805f 0x137a029c04d0539 0xab425e868703ae 0xa0412181bc814f) (w 0xdc403383908157 0x256c02487ae8283 0x193c02981ce837b 0x183c34582930d4a))) (q (q (w 0x34ca029ca2f00a2 0x222a0e0c261192e 0x32c21a857f05ee 0x17dc0e0824f145e) (w 0x1e7c41141c580e2 0x1cf401e872e83df 0x100c20e8bd283e3 0xe4457a844f0802)) (q (w 0x41c495823b066e 0x31f40768c3b0182 0xda420088da8443 0x235c5cc8b8c846b) (w 0x26243908ad5083a 0x3b461d822715ea 0x150c077424386da 0x266420e818e84b7)))))) (q (q (q (q (q (w 0x179c61e42619782 0xcbc082885c84f3 0x2fc1a287d90726 0x21a2082c98d12be) (w 0x190400a871b15ca 0x114c00d85ef020a 0x122c63a410584f2 0x41608283ff002a)) (q (w 0xa2c5f8840105bd 0x29c02288bd09b6 0x3340bc832f05ea 0x1e840658281109e) (w 0x5840d3829a808b 0xd14477832709e2 0x27a442540a78196 0x10b4217832f0666))) (q (q (w 0xa620d3c0cb0a26 0x31640b0829b08c2 0x29c193840109e2 0x69c1a2834711de) (w 0x1f0c3db87270926 0x139c2f580450196 0x1142f38822808b 0x17ac25e4045820a)) (q (w 0x17f432d4045808a 0x158c6d080ab0a3a 0x2d0426b804913e6 0xa0401c88a50632) (w 0x42a053c8090f92 0x3e407e80d900f2 0xbac2ab85290b4a 0x362055c5b70046)))) (q (q (q (w 0x204294810b18d2 0x12d425580130aae 0x1ecc2db80230156 0x2024397870d014e) (w 0x1e6419388d0814f 0x124c0d38229069a 0x202405387eb0e5e 0x11440587c90ffe)) (q (w 0x2cdc41940458036 0x29e297852b034a 0x1865a080e500c1 0x202c03085e90f65) (w 0x27dc0b3854f0bce 0x29c0228a2f04d6 0x59c0308c2e81b3 0x2104404826b13ee))) (q (q (w 0x29c0228a2f01b2 0x3662f38824808b 0x3644c3846d0a49 0x6c2f782f70c82) (w 0x2a9a07cc4530c02 0x11b422d8bcb07ba 0x261c38686cb08ea 0xbdc68285c10c82)) (q (w 0x109407c880b0bee 0x3e6300801b0bde 0xf22082cafd0f89 0x1fec6908819064e) (w 0x95c408410b904a 0xe9408e870b08b6 0xcc418a872b0892 0x2e442e08641057a))))) (q (q (q (q (w 0x17bc2fb88d705ee 0x11407c81050c02 0x11407c810b0036 0x4162f3873281f3) (w 0xc72056c4350159 0x24ac15b8941032e 0x10c405680c10202 0x235c13c80ad8502)) (q (w 0x1c451785f70382 0x42e06c804501f2 0x11d40e7829108bd 0x1924365829d009a) (w 0x1a1c34586a302ae 0x14c0608071145e 0x304038824f11ae 0x9ac17b81bc80a7))) (q (q (w 0x4760388a2f0212 0x4740638b0100a5 0x2e9c4bb405391ae 0x1bdc18085970082) (w 0xd141af88e9189e 0x273c0b087fd09e6 0xbcc1418bb915be 0x2fc06082c100a6)) (q (w 0x1fac39785b7023a 0x70405687b3038a 0x28bc03885f711ae 0x1cbc0e287eb091a) (w 0x11407c810b1016 0x11602286011982 0x10042018a5f15ad 0x14e3a1831b1b42)))) (q (q (q (w 0x2b610a8c510535 0x205c246825103f1 0x2b405f898d0e7a 0x2e24449830d07fe) (w 0x12b207cc4530ad6 0xc6459b82090bfa 0xfc4281410b8ad6 0xcbc429411d8a02)) (q (w 0x4742e985cb052e 0x16c34586d50216 0x14c085c56b0a66 0x9244c684e682af) (w 0x2fc06581011682 0x139c3fc415782ae 0x3e405680cb02cf 0x3e62b58157061a))) (q (q (w 0x193c1b889ff0539 0x32c06380c1020e 0x14cc34586a50216 0x1274055410b8ad6) (w 0x173c06589630fd6 0xa54134886b015a 0x1cbc386810b061a 0x12fc02980f91012)) (q (w 0x2b2055c0450ad6 0x26343fd40ad861a 0x27ca07cc0bf0196 0x1f640bc8bab065e) (w 0x139c3e180cd058a 0x22e45678c870bd6 0x1c7439f80f90fce 0x114055880b1082))))))) (q (q (q (q (q (q (w 0x235c23e810a8157 0x2d4a066c4bf0bee 0x32c3fd873f08a6 0x2334568410b817e) (w 0x2ac066880b0216 0x66c28340ab808a 0x15ac05640cd86e2 0x26a4201876e815b)) (q (w 0x3cc0b4826b16b6 0x1a2c34686510dd6 0x42405687af05b6 0x15ac066814300e2) (w 0x27da085ca2f00a6 0x193c13585330672 0x14c08580c70182 0x14e2b580cd145e))) (q (q (w 0x202c1358c5b15a1 0x2ac038804500a6 0x14e17b83de808b 0x732022c0a70089) (w 0x2ae24085e31002 0x169a066c5e10089 0x17e430185ad088a 0xc5c52383650662)) (q (w 0x31c140848f070a 0x1e407e410b85ee 0x8c29485a502a6 0x155c08587b30b6e) (w 0x1f2440084250e1a 0x3343ff410b8bc6 0x1202066c0450bc6 0x202444e82ed0fb2)))) (q (q (q (w 0x166408e41578bc6 0x174c0be871f04c6 0x233412c82970a7e 0x178c400862105ee) (w 0x6c0218157086a 0x4742c68052823b 0x1f24400804302ae 0x6c06680450bc6)) (q (w 0xbac2ab8c7080a7 0x20243868633096e 0x2fc08540cd8bc6 0x12dc0668601091a) (w 0x2ac00d80430976 0x14c2f1872f019a 0x116022801b0086 0x11040f78c7d0ae9))) (q (q (w 0x14e00d80450752 0x2ae33d8da30c91 0x7bc0298b830ae9 0x6c02284410752) (w 0x6246f8884080a7 0xf442040cd8882 0x304a085c441090a 0xa5c6d082db00f6)) (q (w 0x26741ba85d30b96 0xed41f68969015a 0x14c066810b0ad6 0x6c0228125023e) (w 0x281c2cb839280f7 0xd6423a839f17ee 0xaf435286cb0d0e 0x13e417b80051a0a))))) (q (q (q (q (w 0x14f429b853f0036 0x20942a28818815b 0x14dc1428161015a 0xd7414b829b0a6a) (w 0x2b621a82f704b2 0x3361cc83a116cd 0x330c4ad823b0e3d 0x2ac36380cd0d0e)) (q (w 0x2e0c3f9810901ce 0x28bc038811d8b1a 0x6c21a8005015a 0x3b458e8242815b) (w 0x210a0abc36d070e 0x175456a896917aa 0xa5c29e887b0ba6 0xdb417b825906ba))) (q (q (w 0x1ee022807b015a 0xea40f78b070ae9 0x11408580ad8882 0x40c1d641698036) (w 0xdd44ae8de702f3 0x5a41b6856b076a 0x114002811f0216 0x5a603d80c70036)) (q (w 0x63c3588cb3071d 0x6c002824f02fb 0x170454a8986831f 0x17dc43882f71a0a) (w 0x1ea40208642834f 0x11b417686c50e26 0x287c50a80cd0e6a 0x31c00281a70fe2)))) (q (q (q (w 0x6c43886010182 0xda42008390819b 0x69e002841f184a 0x17ec201853d04cd) (w 0x1c4002818f02fa 0x1b1a0dec01b046a 0x17e423a81a7140e 0x14dc4c0834916ba)) (q (w 0xbdc00d80051596 0x10745e5844a834f 0x20642a281bd0202 0x123417b8905034e) (w 0x121406788250e7e 0x1422080cd1066 0x180406080c7017e 0x11403d887102d2))) (q (q (w 0xf340c740cd8036 0xfb41da8c9309f6 0xdb41c380050bee 0x2bfc12d418f8036) (w 0x8c1ee801906fe 0x206424685b70c82 0x121427b86010bde 0x1c740ab87c30882)) (q (w 0x34a0abc01b031e 0x14dc6ec8aad0876 0xdb41c3800509a6 0x267c14e40d38036) (w 0x55c038837b0383 0x121439f848d01a6 0x21c4066836d031e 0x2fc06380c102d2)))))) (q (q (q (q (q (w 0x114002844100f6 0x33ec2d2407b8036 0x155c01185290032 0x1f0425b84bb0b6e) (w 0x110440b81f10886 0x6c021803d0c42 0x4240758c12819b 0x56c55885b905de)) (q (w 0x2f144d9856f0886 0x49431080cd09a6 0x10c01e871b023e 0x179428b40cd8036) (w 0xf402984f7019a 0x6c022807b0086 0x54c03c8cfa80a7 0x155c01185290b4a))) (q (q (w 0x123425b84bb0b6e 0x8843e0871b019b 0x47c092803d0c42 0x110402181f1017e) (w 0x33ec6d441578036 0xd7c3e783110f82 0x12ec2798c9d12b2 0x27dc0b0829302c6)) (q (w 0x49440b890504d6 0x123406080c7017e 0x7c401e81570e36 0x10c022844100a6) (w 0x1c40dc801b00f6 0x1ec022805302ae 0x110c06687c082af 0x6c021803d0c42)))) (q (q (q (w 0x31040808260819b 0x8d446d840304d6 0x1c6c06680711b9e 0x2fc0f8815706da) (w 0x1104092811f00a6 0x1ec021803d000a 0x1ed2029c01b008a 0x1cc2066c7b70a8a)) (q (w 0x183429a87330a8a 0xa6c2e781611302 0x15120abc2f7052e 0xa6c29a870f02c2) (w 0x9620b4c2f704b2 0x5a638881690a6e 0x14a400c803b0b49 0x12ec2db85570046))) (q (q (w 0x14dc00cc80d096e 0x31f402187b704b2 0x584066403b8036 0x96414d85350a6e) (w 0x5a401d85e905ee 0x1ec0228c7d02ae 0x4fc382403b80a6 0x4fe31084f90442)) (q (w 0x13e411085e10f6d 0x178439941578c42 0x10c0d3801882d3 0x17840b4801b09f2) (w 0x304438813f02ae 0x14c022807b0076 0x1421a811c8033 0xee038801b145e))))) (q (q (q (q (w 0x112c2eb8a9d02b1 0x6f42fc841d1796 0x27dc62082930522 0x3040638071145e) (w 0x6401d84f904d6 0x14c022807b0c42 0x174c56a8c248033 0xd7414b853d10f6)) (q (w 0xdb41c3800504b2 0x309201dc2f70036 0x2f2c485856d1732 0x26244cc895d0e42) (w 0x6c1b68387000a 0x40e08181c0823b 0xec6f380c702f1 0x1ca408e80eb034e))) (q (q (w 0xe1c5cf800505ee 0x125a09fc01b06da 0x15b42b78b9905e6 0x1c8408e85d5083a) (w 0xe1c002899912ba 0x40a08ec01b06da 0x47401d80c701a6 0xee1b6801b000a)) (q (w 0x2acc045849d03f1 0x11409f803b11f6 0x14c00d807b0086 0x179c40f40198032) (w 0x1fd2021c0190077 0x11605f80cb131a 0x204c55882bd1585 0x1ef429a81610a8a)))) (q (q (q (w 0x207c63e82590536 0x20e417b87db104e 0xe3a029c01b045a 0x1514498881309ba) (w 0x300c482872100ce 0x24ac0788161066e 0xbdc40f80ed070a 0x1ce4246822d1072)) (q (w 0x2fc3fa87db104e 0x1402980c1018e 0x6402188050036 0x1ef42f4881e80a7) (w 0x7d2029c01900a6 0xae46f380510dd6 0x1b9a03dcb830f26 0xf142a480e70156))) (q (q (w 0x329412c81090106 0x1ec03887f306ba 0x80c1e28a948157 0x2e444c3828d03b2) (w 0x6ec67540d385ee 0x54c049813a81cf 0x1f46d280790026 0xca42ab80e701de)) (q (w 0x2414069883b0976 0x123438b80ab017e 0x1ef416b87390b6e 0x1fd4029807100f6) (w 0x201411680051072 0x6c2f7881f0086 0x10e00c88270fb6 0xdac1de8c591095)))))))) (q (q (q (q (q (q (w 0xe3c1c9842d085e 0x321c50380290fea 0x27cc2ab86871576 0xc6445c82f505de) (w 0x20ec1408ab70fb2 0x1f6c41387390bc6 0x10c40280450e2e 0x201404e80538032)) (q (w 0x32c02b407d8032 0x132c22987f500af 0xbdc4c3846d0962 0x1f441c86410bee) (w 0x17bc40285e31076 0x26ea03ec01b0032 0x1da44b5865f147e 0xdb415f8c9309f6))) (q (q (w 0x2eb4260409d886a 0x30940be85d500a2 0xe8c0638491106a 0x324c27d809d0d62) (w 0x1465cf836d057e 0x14441d84431995 0x1f411680051072 0x10c00c88270fb6)) (q (w 0x1e24409407d8036 0x1c5c04184930416 0x1ef40228ca50e72 0x1f6c1168053100a) (w 0x1f400d8019104e 0xeec0818260808b 0x14446d851109c6 0x11f456140519b9e)))) (q (q (q (w 0x20c49c83c5040a 0x1f6c652843504b2 0x209c0e687bd05ee 0x20144cb805080a7) (w 0x14c06580c70bd6 0x11441c81cd0f7a 0x1f6c413804300fa 0x143c00a40198032)) (q (w 0x202200ac01903fa 0xbb45ba4043824e 0x10c14080151682 0x159c3f740158032) (w 0x4c25c8010808b 0x6441bc81e9003a 0xd04140804f114a 0x9040b087d905da))) (q (q (w 0x14613d81e8809f 0x13c452871b0322 0xd04140824102c2 0x14e45c858e809f) (w 0x32c60f87f91b7a 0x5402282d3009e 0x6c00c85ef0086 0x11b442b88dc802b)) (q (w 0x156c3d880cb09da 0x1ecc3e087b719b6 0x5600c8595002a 0x11641285e30ffd) (w 0x1ecc027c5e30f85 0x1c742af873e80fb 0x10c2f188410157 0x6400a807d01a7))))) (q (q (q (q (w 0x2dc3af870e802b 0x139c29d80b78e62 0x18f443280e78c7a 0x4762f3855481e3) (w 0x5600a85e90aa9 0x2022093c16d0025 0x5209dc8410bc6 0x210209fc01b015a)) (q (w 0xea40f7813f0bc2 0x5600d80150882 0x186140843100c1 0x9742c289850e19) (w 0x122c62085a302be 0xfac3fe87b30e5e 0x18f42f385390086 0x5403880190aaa))) (q (q (w 0x20bc03087c0827f 0x54517813f1866 0x10c240880a802b 0x6400a80450bce) (w 0xf744ab8126802b 0x52030c413091a 0x30ea056c01b015a 0x19942c087c1165e)) (q (w 0x2b442088030b2a 0x5422083a903de 0x74200ac01b0032 0x2b62fb8a2719de) (w 0x1c12093c4d90029 0x1ec209fcc870826 0x1654393813f00ae 0x1ecc00a85f70032)))) (q (q (q (w 0xe3a02bc4bd024e 0x13745038c230096 0xa6c3438205050a 0xf1415e8769052e) (w 0xbdc4c385f71262 0x17ac2f487fe8097 0xcc4620405780ae 0x261c1e28315040a)) (q (w 0x2b417b89311722 0x15c5178071051a 0x542fb80190b2a 0x2ea461583a480af) (w 0x80c57d81010baa 0x2e4418a804b152a 0xbdc4c383c509f2 0x22a056c5f71262))) (q (q (w 0x2b447d8ab316de 0x261c2368595026a 0x14056408b85ee 0x165402b808b145e) (w 0x15e00a801b0032 0x1cfc64384130e39 0x1f2045c84f0ff6 0x1784405808b0bd6)) (q (w 0x5400c804505ee 0x4bc399408b80ae 0x6c412875d096e 0x644028871c815b) (w 0xab4076892b05a6 0x22c02b80190bde 0x28c0d940518036 0x1443e185b70e3a)))))) (q (q (q (w 0x1424280cf0e7e 0x22c22080ad0682 0x178400c801b00ae 0x110402b8019015a) (w 0x110405640518116 0x28bc27c807b12e6 0x5402b808b00a2 0x2b1200ac0190b2a)) (q (w 0x103400b40518502 0x1014016805a802f 0xe4c1c7836b09fe 0x1afc36a8a070052) (w 0xbbc68786871576 0x232425e89f30432 0x51c18c82410fb2 0xa627a82ad0502))) (q (w 0x452b82311479 0x19bc503810901e6 0x9240fe84e680af 0xbb4384834300f7) (w 0x1c142848903e6 0x19bc33d80570006 0x6434586870ca2 0x3802a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2397498906510050167994633510288572473571344404),(2,8120885333),(5,17114497145),(6,1499188),(7,623986465005850831371742838908),(8,132503634845736),(9,14631420108),(10,835637),(11,16175022289),(12,1966133),(13,983093),(14,139103053734094),(15,72846562344935913623519272),(16,1026907036435193956),(17,1080944184649654312),(18,37936372719621),(19,16712081621),(20,38387527307355031547060244),(22,1576312102153994317),(23,572024229798273103),(24,8053940326),(26,499956190064197679),(27,16979255381),(28,139103523487799),(29,131955824656486),(30,139102516093015),(31,59243416400315122732539956),(33,1085485166262665271),(34,126452293746774),(35,6936642333050166124582),(37,314474553042897637345304420372),(39,118209714831414),(40,2150190453584585946956089197428757),(41,1139543211641594013),(42,15302025316),(44,828743698786680873),(45,572017632124248084),(46,9335011863685711954065),(47,121502813560914),(48,77380144826437217484513425),(49,76171218948236204761743369),(50,572013784303525958),(52,2150079035656135283372299070357508),(53,391843407372558341),(57,79723788034088),(58,79723788017704),(59,72846230033291969760895016),(61,72845713578478008321867830),(62,100064014549046),(65,262473816140659328914825748500),(66,136903559970902),(67,307041169597790880169370075156),(68,1139528365683712054),(71,72543592750013743658762375),(74,932341339865022599),(76,628946083992652248634367795335),(78,314474552821523209207316652052),(79,986405429000249492),(80,76170222797018133806350391),(81,80274080735272),(82,62870636581019528467644549),(83,17046528086),(85,1144053409748017278),(87,3422707720),(88,155037179535383),(89,563017030409297997),(90,702629719711735895),(91,1139543212177522774),(92,454910296910757896),(93,76473450412173454421926028),(94,8486529149602854527017),(98,50583239565331),(102,71333338710752372277559336),(103,139649050722388),(104,86321663205428),(105,1085436787751043127),(106,117107988783156),(107,86321663090740),(108,139652406165606),(109,8117526754820881481780),(110,117107988668468),(111,596751481799319988240935985192),(112,1139543212245573845),(115,76473450448210498851356725),(119,9798992004),(120,9335137989767736246325),(122,21104030011615395817869537819633401902),(123,103365100077108),(124,9372085518356133093397),(126,100615448461398),(127,77077913362520311138254888),(129,247614305093020965806922702852),(130,14429683814),(133,1143983582907146327),(135,1044962115666501687),(139,8412710679450598801493),(141,139102583488633),(142,14429421670),(143,68177841807427),(144,16979533911),(145,9445732834683944575057),(146,68177841971287),(148,572013780679335944),(149,311998673001220376488334254121),(150,138552828133500),(151,1148550411030536349),(152,81922609545268),(153,66498889644263729131085865),(154,4686036006254003265576),(156,9187307311102673215542),(157,138546921832534),(158,5792975780109901430917),(160,6912868359),(161,38387305946415151916163113),(162,1794205),(163,572013781216280623),(164,1139537163924963430),(166,77077212061948951529627768),(167,274854727395639739822861770758),(168,2535603291679657116643798167175212),(169,76170443977819527712964661),(170,7821991513133123534903),(172,224307217989731),(173,55528894341140),(174,140204376522854),(179,14228095060),(180,17114038374),(183,136905304703030),(184,486444291670253573),(185,9335016388727627497524),(186,10773132750418941878276),(187,10773348923201055662084),(189,1139511322648936488),(191,90718635196456),(192,125905154768936),(193,9150575971239175225464),(194,563017030543646797),(195,1031419432960950324),(196,139102583201879),(197,9372081014205542219836),(198,1085447234185658408),(208,8892037788393221955624),(209,572019281995948087),(210,7181353014),(212,66498779058382577106346063),(213,100617059360808),(214,96218475716648),(215,127005338427432),(216,100616522227752),(218,1040449721154461736),(219,67076048461901),(223,56630687998007),(225,574473698252265859756737200168),(227,4685981960860659916841),(228,572019281995743270),(229,9445872513348574822452),(230,563008231229005865),(234,1144053407936053374),(235,262474118076930293647676858374),(236,69827377856572),(237,563017031214809165),(238,572013783363805225),(239,30239791374377),(240,69825900978223),(241,128105521225768),(242,128105520898088),(243,6789194543930004275240),(245,1117024664621465641),(246,32989308690452),(247,1035945570361876582),(251,9335043388884110254228),(252,999917878827942045),(253,7859236316688510255249),(255,38085258954455229361668140),(256,8892267494514810273925),(257,1819524075560099884),(258,33853944789819433645621292),(260,572019281995808830),(261,968374536742609041),(262,277332120254960645426268094510),(263,12483674284),(267,38388006963242143821783062),(270,62129789452333),(271,277331515718263861816842534956),(274,34088551882759),(275,463925193283657781),(277,572004987136761911),(279,138554371768461),(283,56628540219439),(284,33854018585804027250221100),(286,14429683766),(288,30240126828564),(290,17614360195764928077464281604348329988),(291,9408839363030676545588),(292,138546787303478),(293,314474553079813667132507963450),(294,65592084914381524219076742),(297,72846599139315178533879943),(298,572025879736934494),(311,97318524297256),(312,132503030849576),(314,97318390079528),(315,76170222797018133806374967),(316,14429241398),(317,132503030603816),(318,56630687809591),(319,118211795460148),(327,8322211925),(334,11953940565910712549380),(335,103916265185332),(336,38388006967747942606889026),(337,103366442385460),(338,103366442254388),(339,101166076821556),(340,959370085729984564),(341,846777896022474804),(343,247607957162475754192420134933),(350,69827377463343),(351,572025879065714767),(353,1026938368556703785),(356,101717106917416),(357,136901614297140),(359,136901613223976),(360,2555860942179922658157416654684178),(362,136905372803112),(364,90716622331972),(366,140204712370228),(368,118478530806414892184436742),(370,1080932088410931287),(371,1031441425005322292),(372,9371945888628964769934),(382,103916399468596),(383,139100905914420),(384,69827377619015),(385,139100905775156),(386,279806488733480985624857493553),(389,47833453879334),(391,136904835899432),(399,103915527053364),(400,1031414483010674773),(401,132506789388328),(403,128108608659496),(405,1148539962515472529),(406,959367887377899572),(414,564567156693232331873968038020),(416,132506789404712),(421,68727664648261),(425,980486294215325723835155103804),(426,1842018981268070406),(427,9335043396577402855492),(430,68725651185684),(432,116561924366468),(433,125358017388676),(441,1044961020785098792),(443,807167736395668423811933470726),(446,1135039063399112893),(448,7181492262),(449,1116993323036344440),(451,7181492294),(452,2150098843603716459575852614696964),(454,72846230033291969760231464),(458,1085493417431433256),(462,191323345494095),(465,15053020595190753755202),(467,2555860939762476887834575279505412),(469,2576143350272896709947438651768898),(471,1416267479901558024828989197322965941538373676),(472,2271892349123781870744622598766658),(473,2150190459327278769558703904751637),(474,572019281996062807),(475,1040457422299242536),(476,65289927034751441219412030),(480,572017632728244265),(481,3020234788),(483,8560320664684242632789),(485,1837520880809984078),(488,68727060734029),(490,1393962651314563488336662372927397546437230636),(492,77078171670982740174676113),(493,314474552821464661863076216887),(494,140752254001297),(498,274854729018971232707811794950),(500,1031427681042202664),(502,69826572378191),(503,20771337580031890126993015319470374932),(505,69823915254531130474790952),(507,1144045712428294318),(508,918843738142515350),(510,62126098341929),(517,8892312514568165326888),(525,172882053798822848574626307808197697978412),(529,38388006936220543708790839),(531,963886880704634934),(536,29140413915141),(538,68723436593172),(539,47834259382294),(540,33853944789828779494457388),(545,69276145475639),(550,792713258406567976),(559,53882311630898),(571,12819292332),(572,262463237855265752722788368388),(573,8560329651539981877303),(574,69827377815599),(575,788209658779205672),(577,69827377635407),(578,1144031967324389497),(579,1153060607525888052),(583,34088551882773),(595,5704908805),(596,1148550410828750993),(601,17614360195764928077450771906454282244),(605,140202431127709),(606,1491011),(609,1139529467276009524),(611,172882219891435472146736214172273341415428),(618,216060880781411),(624,2576175536713622981926657091674158),(625,56630687965263),(626,986407079945412756),(627,16980279380),(628,139104932765880),(634,8523702358),(637,69827377602630),(638,1139543212244238376),(646,9335137986469269258326),(648,311998672964313385240023810102),(651,9298194941127789568041),(652,140753663353045),(653,2150190462048136699010205729857577),(655,55531042127892),(656,463926292795285545),(659,72543482123592497331863592),(660,7674624743720103247912),(662,1153060607525593172),(664,117661972529273),(665,8523726907),(668,1139543212245565526),(672,110621398517234025747955790),(673,7305734894393895215144),(674,1062976521021718568),(678,37480722248663321169739820),(682,15436054630),(683,14631444625),(685,139104395911381),(686,136353871282296),(690,1135039063399170220),(701,13503521126143398363182),(702,13503584177088541343790),(703,7583948841),(712,136353871233126),(717,1148513574035103796),(725,572017632728301606),(728,13221224527),(730,77077138351537698848776244),(731,117110270566547),(733,46730720731144),(734,8560320664684377120860),(758,68727664844845),(770,32039928803546090068017158),(777,33854018585813373099032620),(792,136903559790678),(796,136353804877968),(801,1751936540138848260),(803,1769950938648330244),(804,1787965337157812228),(806,1751958533056086060),(807,1823994134176776196),(809,1842008532686258180),(812,8781650092566124806215),(814,55528357437448),(815,262470492037476332793191841836),(816,88255274414892394825711620),(817,3219739),(818,141304357945456),(821,3350811),(826,3350821),(829,3252519),(832,3350823),(833,1769972931565568044),(834,14646976032994075500562),(835,1783483730447679532),(837,1819512527466643500),(840,13355786308),(841,14499402080404399087634),(842,118208037281844),(846,118761551274036),(848,56826302378620841930293300),(850,3318085),(852,3285319),(854,14942340130748496445506),(855,138554573168781),(856,14610298737421724516418),(859,8389492795),(862,572013782222954537),(863,3318097),(864,1139528367697477686),(868,110016861820450416188162124),(869,3318109),(872,136353804877980),(874,3318111),(875,1139538264442904628),(884,67793163363561775000773786327532978220),(887,122604070346807),(897,1085494519158644788),(900,88859848225856477404135430),(906,76776087785532471915626588),(917,572025879736737840),(923,67627347927078),(928,136351858475049),(930,8117414155483543019572),(931,68727664525357),(937,68726255427661),(939,968391028007673908),(942,1035945576267456614),(944,490925348289355796),(947,139104932765884),(948,572025875709927444),(955,38388006922701498220994582),(958,571990141984759834),(972,1139536064412590180),(979,563009331076177940),(980,66498779238543056218144881),(981,1842040974185308206),(982,33854018585804027250196524),(983,2150098844208105591415721020260358),(1000,103365099290645),(1002,1044962114592628775),(1003,8412706206640183156788),(1004,32989040254996),(1010,2048766033420227578026672261546020),(1017,47831507435527),(1044,418881500093194260),(1046,314474553042897657137050665020),(1058,69827377741886),(1064,463926289976598566),(1065,572024230469492798),(1068,116556286443604),(1069,172884213733441532548490762894531248013358),(1071,1117014217448464504),(1075,32040039506532928642973762),(1077,9371909859826039488560),(1078,1044961021859758229),(1079,999917878290653329),(1080,5839020053),(1081,69827176415287),(1083,2875675),(1084,16711139414),(1085,51133398310982),(1086,959370087072161844),(1092,9445872508949925167261),(1095,1139527816062410804),(1101,314474552821464661863076216894),(1106,69822679760934),(1114,563012082606768164),(1115,103912238432364),(1116,139102919516317),(1121,59380406648917),(1123,69827377856604),(1126,68723168157716),(1127,8855464076159572877366),(1129,963825851366547497),(1130,68727664943149),(1132,572025879736582199),(1133,5369282601),(1135,279806489139349892591050481705),(1136,8560320664684242878556),(1139,55531042119757),(1140,4698177577),(1142,38387896282777701094899756),(1143,1026920776303419446),(1144,2150158273491421307821162794336277),(1145,69826370789398),(1146,563012083211083817),(1147,563003834994483255),(1158,76776087749504217673031735),(1159,1139543212245098548),(1161,20771479608898339994623588610886451244),(1162,1153060607123234868),(1164,391851654649405462),(1165,139102651064453),(1166,69825297047590),(1171,572008833883758630),(1173,30240126844950),(1174,56630687752233),(1177,55528894308390),(1178,990909028627619987),(1182,454917444138770437),(1186,4612235519711112765517),(1187,72543961599320227121758308),(1189,69827377741879),(1193,127558718095469),(1195,140752186900637),(1197,3221561382),(1198,495452589698629654),(1199,139102651064516),(1200,936845491261546632),(1211,69827377872990),(1215,594277717488728213050742702213),(1216,563017031214735420),(1219,69827377725500),(1220,56631157776406),(1221,109408319979558),(1222,139102651064468),(1228,56630687973398),(1229,56630687997974),(1232,138551150108828),(1236,572019282331623472),(1238,999900284628361366),(1242,8781650092566125265041),(1245,69827377872958),(1248,309519165997544756919495245870),(1257,103366442131508),(1258,9371945888629166096526),(1260,279807395833728110513388732462),(1263,2150190453584585897409895756611588),(1264,1787965339640979460),(1265,572019279110004777),(1269,8560320691076481712180),(1271,68726255394893),(1272,47832917008403),(1273,4161200147),(1275,3221561380),(1277,1085495068914458676),(1281,55531042111529),(1285,16913473660),(1288,38388006967750141965844546),(1291,572025879736918076),(1294,1080950232232017972),(1298,1117010915222388856),(1300,6308945939),(1301,131956228079773),(1302,463926292795170823),(1303,548905),(1305,463909248687333417),(1306,2555860942180513008015369606545454),(1308,8389361723),(1310,56631425687559),(1311,56629546967087),(1314,56631426277455),(1316,1769950940997263366),(1318,69827377618952),(1319,69826572312617),(1320,51132660031496),(1321,8523595835),(1324,563009333827764284),(1328,55528558764037),(1330,972895727079120967),(1332,136903425769556),(1337,69826370822199),(1343,4685936913316762279958),(1345,50583642480708),(1346,2535581006945265998886185518415876),(1347,56628540153892),(1349,139654687866934),(1350,69823015346224),(1362,1085481871150817420),(1367,999917878492373149),(1370,12027736550504988786756),(1371,56628540227631),(1379,563012083211083824),(1383,1144034166146474110),(1387,572019281996005438),(1390,842263300809064500),(1396,120960709206164),(1402,47834259308599),(1403,279806489139340884292954800132),(1404,5839020087),(1405,563017027187785773),(1409,120960776315013),(1413,1153061708514443439),(1414,9371981886633818906665),(1419,1139543211775852689),(1422,5839020054),(1425,139104932765844),(1428,1144032512986611838),(1430,14429438019),(1432,548885),(1435,69827176546359),(1437,572024230469492791),(1439,69822679760918),(1441,572025879736934455),(1447,572019281995685910),(1451,1135039063399170237),(1453,62129789599785),(1456,8892253978219175354504),(1457,21104030011616605075622450587020656662),(1466,32988906012695),(1471,923324245609709713),(1473,47832447131668),(1477,69827243204646),(1479,1139547059529613432),(1481,1085497268072390820),(1487,6912925715),(1488,423386197889835030),(1492,69825095983126),(1494,563000534513369133),(1504,3556950021),(1505,60480052543575),(1509,68725852823612),(1512,1139536064413335652),(1513,38085074455495893286748226),(1518,563017029335531597),(1519,7584178217),(1529,68727664771117),(1532,572017629976780822),(1533,382851053470777349),(1534,2576128491667288936085707345477676),(1535,33539064520726),(1536,1080990362929848399),(1537,252559716987521837668862312452),(1539,140204444393629),(1540,117108525670452),(1542,46731995824133),(1543,136901412503606),(1545,262460819745340580137078677510),(1546,572017631654699070),(1554,32039965719555534293139522),(1556,572024230469533775),(1563,572025879736934462),(1565,47832917008437),(1575,5369266217),(1580,262472003489939295253937274900),(1581,463901001410486280),(1585,33853834064321745236099138),(1589,277330608654910225075193528328),(1590,47834460635191),(1591,47833453936695),(1592,1153043564693422237),(1594,120960709206224),(1597,68725584339004),(1599,11073355817),(1608,68726255476821),(1609,69825901322327),(1612,309518863655422903468123865154),(1613,62129655382057),(1614,62126568210473),(1617,68726725271643),(1618,29140078370836),(1620,563012082741321813),(1622,68727060545581),(1623,37480611536681379444654146),(1630,125352782102582),(1634,13429788191944442880044),(1635,119688268305299409180672066),(1639,139104396026076),(1661,1135007721545826428),(1668,88859848212345678522023959),(1671,1819512527668027438),(1677,1139543211641602193),(1678,14610298718178458845228),(1689,572024230469156911),(1692,51132458631176),(1695,139104395952335),(1696,77380144848943670346776751),(1709,623994323909329231776048251037),(1715,76171182140351089174880404),(1716,2535563671855448907461402672087084),(1728,16710942774),(1729,62129655382077),(1734,1085481871150817416),(1735,314468809833471633322033012780),(1737,314473646016437503046470615084),(1742,56631157776469),(1743,56628070391815),(1749,62127776047141),(1752,140754468643004),(1761,125358352932996),(1767,56630687858729),(1770,572019281996005463),(1779,1842008535035191302),(1784,69825901289527),(1787,33853834064321745236041794)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753257 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb4522808700f5 0xcd42e585cd0bfa 0x78418d862d0c52 0x642ca80290af2) (w 0x7b2003c01509ea 0x1c001405785de 0x642ca802909ea 0x2ea001c01500ae)) (q (w 0x4c06f80810866 0x104c1ee895701ce 0x14e431e84931a36 0xc404872f0e1a) (w 0x156c12440038032 0x1ee2738248800f 0x1bf439e84b1162d 0x1c6c10587c0810f))) (q (q (w 0x10ac236808701e2 0x175400c800700f6 0x14e43cc4007852e 0xbd40ad80071012) (w 0xa400d80030422 0xe00c8595002a 0xc25e85eb0f91 0x89423c8b748007)) (q (w 0xa040a38319167e 0xa72003c0c1018e 0xa6352864f06e2 0x17fc17184670219) (w 0x198c341828314a6 0x22e19a826d0d1e 0xa741a480650809 0x193c1b88141071e)))) (q (q (q (w 0x1ea032c6a50d7e 0x1ee12480190ab6 0x37c056cd3f0025 0x1fac245863d0a5a) (w 0x92403d872f0e1a 0x2fc00d84f5000e 0x6400a80030196 0x1f8c2ad87c480f7)) (q (w 0xc065807b0f92 0x19ec38440038032 0x81419d800900f7 0x10d43b4804b0d0e) (w 0x7641e2847d119a 0x80a025c2f7130e 0x11f4083808b00ca 0x30406382f7026a))) (q (q (w 0x82c38540658096 0x2fc11e8ae90f62 0x150c12983f68117 0x3bc00f80fd00e6) (w 0x54c13d841300f2 0x1c343f587fd0b6e 0x17b4045872f0f66 0x13dc00380650422)) (q (w 0x4d42fb86010c42 0x76429a898708da 0xc02580bf05ee 0x642ca801509ea) (w 0x13d4001804b1662 0xe00a80190b2a 0x1e1408ab70965 0x1f42f280ab1015))))) (q (q (q (q (w 0xc00c813b01a6 0x20042f188328097 0x22e2f2880a80cb 0x2334055c07d0bd6) (w 0x1f22025c0030096 0x178c07c40bb965a 0x4ec069807d0116 0x11d41de8a508117)) (q (w 0x67c2fc8de70d9a 0x1444958afb175a 0x123c1898101020e 0x2ac0658281156e) (w 0x19405d804b0116 0xe00a80190006 0x139a025c0890f81 0xfe42a14051807a))) (q (q (w 0x20423b8cfb01de 0x104c007807f00f2 0x1fe438d85b704f6 0x27405a804b00a2) (w 0xe1c6f880050882 0x37da007c01b06da 0x26241c783910942 0x324c0078101020e)) (q (w 0x3e1b683870b2a 0x190c35280670539 0x53a033c66d0ce6 0x2f0c28289990092) (w 0x5dc14c85d30baa 0x912024c36d070e 0x9043ec8bc10432 0xdb41c38b9f01da)))) (q (q (q (w 0x53c2824081886a 0xa6417d85d31786 0x1b41c7802b0536 0x10d41b683870002) (w 0xbec3b087a680db 0x144403680670092 0x141b684350102 0x12a024c01b173e)) (q (w 0x124221810b0bca 0x3c00d84410b2a 0x107452282d08093 0x2bd44c4895d147e) (w 0xdb40768c3b044e 0xd41684067973e 0x25742e8841d07ce 0x2e7c1b689891332))) (q (q (w 0x40c52482e0806b 0x31c033803501d6 0xdb42ca800f0092 0x15f2007c01b000a) (w 0x1a0460986f50ed2 0x14146848435047e 0x47c58e88711786 0xe6c004833f15f2)) (q (w 0xc1b68387001e 0x6c00a80190b2a 0x6641c081428007 0x18a42fe84a28013) (w 0x1b544ad84ff00b6 0x1ebc687832f0666 0x694652837106d6 0x1c40948a2f0012)))))) (q (q (q (q (q (w 0xa5c2e98a3c801f 0xe7406240498f5e 0x94324829d080a 0x1a9435f86cb1b3e) (w 0x15c68783330d0e 0x3c46d88e90776 0x69409480490106 0x1c40848ca50012)) (q (w 0x4a402482f7145e 0x4245178009034a 0x1a007cca500e2 0x15c05582810862) (w 0x424652800f00ca 0x28bc00a80190b2a 0xa2003c00300e2 0x28bc4ef868b1266))) (q (q (w 0x30406380cb00e2 0x128c43b810c801f 0x14cc171857708ce 0xa0c52983150bfe) (w 0x58c1e1402985de 0x4a40d28029001e 0x3040388a2f0012 0x1940e680d28013)) (q (w 0x6400380090156 0xeaa003c003002a 0x28bc6e783bb0b2a 0xdb41c388db09c6) (w 0x199463887f88013 0xd7405a80510216 0xffc0028bd310f6 0x373c1dd851b093a)))) (q (q (q (w 0xdb41c388db09c6 0x165400d8a2f0012 0x31c1d38102801f 0xeec0048035001e) (w 0x373c00288db09c6 0xc517800706da 0x642ca801b002a 0xc541e283ae8007)) (q (w 0x20b40ec8987057a 0x20642f187fc800f 0x20142f1883a8013 0x561378960801f) (w 0x16aa00cc00b03a9 0x6e2bc81950636 0xa639f85e30e5d 0x1cfa01ac00b0ff5))) (q (q (w 0x12dc097404982d2 0xc04241838a80a3 0x16e005848480af 0x19e56b84470411) (w 0x1b6238846f1135 0x20604f81fb0025 0x20e40c8b931049 0xc404827f0e79)) (q (w 0x37c423d81ee8113 0x22418c84410646 0x7bc193810e8117 0x11040458839169e) (w 0x7ba045c08901da 0x27642084430bc2 0x22e04484410116 0x145c28585e11219))))) (q (q (q (q (w 0x27e04582ad0112 0x15c45ff804d098d 0x2ea463789f30576 0x3b418c88f3151a) (w 0x274035c26b00d6 0x1f8c045809f1072 0x22e0448441105e 0x22c04ec00d0095)) (q (w 0x22600180890882 0xc6447980e30771 0x1ce42f387330ad6 0x22e001827f08a6) (w 0xf4045827f0051 0x27e001808901c2 0x9c40d680730719 0x9fc39340ab8006))) (q (q (w 0x2ee2f58003016b 0xf4286809f813e 0x130a060c2ad0112 0x25c05440c58006) (w 0x31401184c504de 0x245402e89350f52 0x46c3868c090606 0x122c001803d100a)) (q (w 0x27404f80890182 0x1c9a02ec003013e 0x25e0018741111e 0x1552054c0030019) (w 0x179c3ab87390772 0xc644c6827f08a6 0x1d040b940c18006 0x22401e85ef055a)))) (q (q (q (w 0x274001805d013e 0x20f202ec003013e 0x27602e80899416 0x17404fc27f0e75) (w 0x26b2063c5dd0006 0xfa417382ff0706 0x68c24e87bf0592 0x333c41b88211baa)) (q (w 0x252065c0030916 0x93404081f70046 0x122c18180c5126a 0x1c6439d8c090006) (w 0x32c19383730dae 0x31c403848b199e 0x256001805d107a 0x25441f82dd0e75))) (q (q (w 0x256001805d107a 0x2a43a0888f0e75 0xc02e8095107a 0x13a414f876680bb) (w 0x27404ac0031646 0x64c023405d80ba 0xbb417882390f5a 0x14ac0ee882d0e8e)) (q (w 0x17dc15684bd1376 0x13c2023c0030632 0x1804193854506fa 0x276001818100ba) (w 0x52062c55703f1 0x123412385b50046 0x5600184b71812 0xf2a063c0d5054d))))))) (q (q (q (q (q (q (w 0x14d40c58ca30f56 0x443868413003e 0x180413f8c0915ba 0x252c27a86210302) (w 0x2cdc2bb856908fa 0x7e001805d0bee 0x13ec29a8ca31135 0x114c228836709de)) (q (w 0x2d8c071801f0e5e 0x13d44a58747093a 0xab425e85f70632 0xc191805d0302) (w 0x9fc028880a803f 0x1bf2065c0030052 0x4c43978733036a 0x20b417680f71812))) (q (q (w 0x13d40c08425003e 0x32c18c82ad097a 0x3ba00fc00300ba 0x9fc39c40d3889a) (w 0xc00f80d5900a 0xa1c1b783e4803f 0x24643a382bb0a56 0x37c418c8b37167e)) (q (w 0x142206fc0ed0bee 0x6bc6c683450d22 0x154c2d4820f06e6 0x20c412841300c2) (w 0x302456e80510e3a 0xc191818109ae 0x17406f84430092 0xaa411180d280c3)))) (q (q (q (w 0xdcc1e786af0aca 0xc9c2a283b7013a 0x37c38b8443103e 0x18402e81810c02) (w 0x1cca00fc01f0006 0x14d407b85451812 0x15c436c84a31946 0x30dc69982ed0f56)) (q (w 0xc6446c894b166e 0x1740c085f709ea 0x155c00a40618006 0x202c25d870d002b) (w 0x20e001859504fe 0x359a030c0610052 0x1743008545013a 0x2760018c090302))) (q (q (w 0x1c44069c4bb0029 0x124246809d104a 0x1742ca80df0886 0x27a00fc01f00c2) (w 0xc06340498006 0x183c21c860c80c3 0xccc15a85cf050e 0x316c109825f0662)) (q (w 0x27e0388199150e 0x31e3ff827f0e65 0x1eb2070c003013e 0x1d1c178833303be) (w 0xc642118b37149a 0x1c406585f709ea 0x12f426b80e109ee 0xc06a805d055a))))) (q (q (q (q (w 0x1c462d80c681ab 0x21aa063c00304d6 0x9fc15582ed0bc2 0x1cba070c0031812) (w 0x27dc0b080e10bce 0x1d0406a826b018e 0x4aa063c01f055a 0x6a402340d580d6)) (q (w 0x1442468825008f 0x2e0c05f892d0e66 0x178406782a681c3 0x1094070850b021e) (w 0xc02e8b83017e 0x1784023883a81c3 0x38439c881f091a 0x1745c180bf125a))) (q (q (w 0x11c5ef80d4808f 0x12f402e8741018e 0x34e200fc01f055a 0x313a023cc250696) (w 0x2fcc10f83bf0696 0x326a063c5f7118e 0x2d43d940e19382 0x3da05ac01f0006)) (q (w 0x33429a81d905da 0x604604805d09ae 0x13ec1d840cd8006 0x135c0668c9306da) (w 0x1743dc84bd084a 0xa8404e87b6819b 0x12f40d480cd0b2a 0x1234604805d0f72)))) (q (q (q (w 0x1443de409d8006 0x34c38240cd8f86 0x1f0c06680d38b2a 0x7c05a8727013a) (w 0x1c402380c6813b 0x1a4c22f40478bee 0x23b43768bf309aa 0x127c5148a530a82)) (q (w 0x17dc0d480471926 0x109426b80510f86 0x302402e87b9097a 0x11e0018595091a) (w 0x274135874100b1 0x11c3de80031812 0x1c9c05a809d003e 0x36001800d003e))) (q (q (w 0x16cc0e1401f8bba 0x30241ad89a116ae 0x17d415384f109de 0x604167830f0546) (w 0x342ed805d0c02 0x1a7439740478006 0x3422b801f0006 0x166001827e803f)) (q (w 0x11e0068457008d 0x31204ec0030d39 0x1ccc3888c0909ca 0x176c496894b093a) (w 0x115c001805d001a 0x176023801f001a 0x2d600f892d008d 0x1744128c070e65)))))) (q (q (q (q (q (w 0x17600685db016a 0x1f0a05ac0270019 0x1c9c2468c070266 0x1edc05a87bd08ae) (w 0x342ed804700ba 0x27ea006c0a9003e 0x178c403401f8006 0xc17e82a2808f)) (q (w 0x3443682aa80bb 0x6640e440b58006 0xa3c04240c58632 0x39e00182a2819b) (w 0xa92078c003054d 0xc07b40f38006 0x3e600182aa81ef 0xa7a07ec0031811))) (q (q (w 0xc06e41038006 0x41e001817481bb 0xc7a084c0030605 0xc17f410b8006) (w 0x46e0018694821b 0x1f42093c0030d41 0xc342412b8006 0x4c600187d6825f)) (q (w 0x274a099c0030659 0xc48741358006 0x5060018486827f 0x166a0a1c0030cc1) (w 0xc4f541478006 0x54e001887c829f 0x1c0a01fc003007d 0xc44741578006)))) (q (q (q (w 0x34600180d082b7 0xb2a06dc00301b5 0xc50e415f8006 0x35e00180d682c7) (w 0x2b720b6c0030e89 0xc16741738006 0x5de001818082eb 0x5fa0bcc0030395)) (q (w 0xc164417d8006 0x3fe00180fe82ff 0x5ea0c0c0030a4d 0xc1ca417b8006) (w 0x63e00184fc8317 0x61a0cac00307e5 0xc15741878006 0x69e001838c833f))) (q (q (w 0x53a001c00305b9 0xa1c1ea41ad82ea 0x11f418087470baa 0x66435e8319114a) (w 0x31ec20d41b38bee 0x6e637487ab03b2 0x26ec17882f90c25 0x10aa0ddc82d108a)) (q (w 0xfba0decc591052 0xaec2ea8287033e 0x11bc1ed41c1856a 0x299451941c388e2) (w 0x66415d80e3123a 0x63c3fc41c58632 0x26c32c41cb801a 0xe3c10784070b16))))) (q (q (q (q (w 0x15440b980630026 0x13bc4368145068a 0x5dc00684f1003e 0x18aa031c13f0646) (w 0x18a04dc5fd08ba 0x18e0c7873d0962 0x26ec295806d0b79 0xc6425e800d02aa)) (q (w 0x14d445b80f680db 0x63e00684ef10da 0x1fdc41584bd0385 0xc8c031806d001a) (w 0x7362ee844102ee 0x1a2c10286d50059 0x16f2016c7470c16 0x5dc1918063039a))) (q (q (w 0x69e05181a6839b 0xcd40c8825d0e3a 0x2c2e78607056a 0xc8c0bb818f001a) (w 0xd41918177078e 0x9ec0d3418f801a 0x28d20d3c1910e3a 0x172c39b850507c6)) (q (w 0xc5c197815083ab 0x254c30641518626 0x11bc0ea815105f2 0xc8c0bb84d708e2) (w 0xf1c18b800d006a 0x5dc08d818f034e 0x2c03280350646 0x11040148441001a)))) (q (q (q (w 0x177425e81cd0aba 0x179c022415180c6 0x18c0a8859100da 0x177422081770646) (w 0x17540de8166808b 0x249c15d88a5033e 0x135c1e0852b0aee 0xc6422084bd001a)) (q (w 0x35c07740638332 0x73c0b0814e81af 0x18e031811c829f 0x18c09d813f0051) (w 0x97c0ef40638882 0x26ec29581b30376 0x12f400684d702aa 0x47602280630632))) (q (q (w 0x17dc307833312b5 0x12f40cc81518386 0x343fb882b0882 0x17740228063023a) (w 0x4762ee811d0b22 0x53a04fc4d7013d 0x3620a7c071001a 0x18c006800b013e)) (q (w 0x4742ae811d008a 0x62429c40458bba 0x66423e81c080c7 0xf9c2fb87470a56) (w 0x27e18c89bb1296 0x17540808bdd18b1 0x1b206cc8a50576 0x53a080c1770646)))))))) (q (q (q (q (q (q (q (w 0x1d740dd850b0326 0x14ac0808741013e 0x4b405089bb000a 0x2c242831900c6) (w 0x12f400684d70bde 0x24b442c4063808a 0x4b429c80370396 0x340d6409f801a)) (q (w 0x1da050c32302ee 0x441078033035e 0x21b42a8817306c2 0x20840ab8b930316) (w 0x1fdc403873b037e 0x340bb83230142 0x26d2008c04500c6 0x21bc0c1885f0b06))) (q (q (w 0x208438c849d0826 0x31b4496894b06ce 0x1fdc40384590e76 0x1de49687ea8067) (w 0x66425e880102a1 0x406496800d00ee 0x2e0c1aa81b70745 0x8ac1b7894b093e)) (q (w 0xc43ff885918da 0x4401985db0202 0x27c25e800d0bee 0x51a008c04500c6) (w 0x12a407f409f9616 0x20fc368871904f6 0x57207fc00d0142 0x406403883f125a)))) (q (q (q (w 0x7e25b801f013d 0x18fc28a880b0e5e 0x24b400f8732813f 0x145431f809f161a) (w 0x4407f81010bb6 0x2382008c04500c6 0xdac0e0404588de 0x84c11b81991466)) (q (w 0x18e543807118b6 0x3da04fc92d100d 0x3da07fc00d10da 0x3fa080c10902ee) (w 0x110403688390212 0x1c5a07fc01102ee 0x7940f18163011e 0x42445c80f701ce))) (q (q (w 0x1ce407f81771072 0x28e401640ff8022 0x30040dc802d88e2 0x26ec422847d0e8e) (w 0x12f426b80ff0bee 0x13dc18c8441104e 0x3fe00680110fea 0x3fc08ec5dd106d)) (q (w 0x58405a40ff8022 0x20e439c8109150e 0x17bc031874103d6 0xc6441384bd09ae) (w 0x4427b800d0fea 0x20dc22a81c480c7 0xec00880ff00c6 0x219c07a403b8022))))) (q (q (q (q (w 0x3a031c47108de 0xee00884410076 0x20dc2ed81bf103d 0x201400687f5000a) (w 0xba2008c0110076 0xee05580fb011a 0x3bc03ac0750341 0x12c408d87050076)) (q (w 0x443de87270c42 0x1ef409f87268077 0x11c406340ab8022 0x6e442240b5872e) (w 0x236a063c5f70e8e 0x25dc64c895b09fe 0x11bc6b4886704ca 0x81207ac071149a))) (q (q (w 0xc5407a860b17e6 0x1c452680b5018e 0x17dc22084d708fa 0x1ee401d80ab0f82) (w 0x4425e800d0f62 0x50a01dc01104f2 0x2ae33a86530336 0x1bac1d1846f0d91)) (q (w 0x32406180aa816b 0x2d45cf86528157 0x1fcc6e7834f068e 0x2d207ac5f7005e) (w 0x1c407a80ab036e 0x17dc3dc84bd005e 0x1efc05085db0f6e 0x1b043d984270f82)))) (q (q (q (w 0x343d884d70076 0x1c9a017c0110f7a 0x18dc3df8515003e 0x1ef401787c30016) (w 0x10a2008c00d0022 0xd1c371859f198a 0x67432f864d0806 0x7242e685fd06d6)) (q (w 0xc6410e88530412 0x13d40b3856b14e6 0x3425e84d71686 0xd545fd401f8022) (w 0x128c36786d90c8e 0x17f428083e110ce 0x2b5c07485cb0b9a 0x15ac5fc862913e6))) (q (q (w 0xee220801e805f 0x15c4176812b18b1 0x26ec46c83d11296 0x110425e83190aaa) (w 0x1fbc40d801102ee 0x275201dc00d0076 0x8c077808f011a 0x22e408d816d0302)) (q (w 0x23e25884930212 0x1df433580b1167d 0x197c1d1828705e2 0xee2f3803a8143) (w 0xec00880c50aa9 0x64c5c58d328157 0x179c05540b18632 0x2d607285ba8157)))))) (q (q (q (q (q (w 0x4037802506ed 0x118c2eb828900d2 0x1aac0ac8c9b0496 0x32b417887ab0246) (w 0x14ac2b9849d193a 0x26ec32088450e56 0x165425e84d70bde 0xc6430084410c42)) (q (w 0x17dc01d8b3b04d6 0x2a12000c0110156 0x1a1c62c80c913c2 0x15c446a83d11ad2) (w 0xc6405889bb1296 0xbc464e40258bee 0xc6422084bd004a 0x3400088590062))) (q (q (w 0x4405585f71676 0x3345c740018076 0x18c44034025825a 0x1b4080812c8077) (w 0x1d74298832710da 0x340bb8001003e 0x7c0908276803f 0x28aa00fc001001a)) (q (w 0x133c26586390812 0x1cec4a58641093a 0x4b422c86210b2a 0x3400f8069971e) (w 0x6b200fc0010022 0x5dc00f806d861e 0xbb4073401f801a 0x1d040e98161193a)))) (q (q (q (w 0x1c4008831904d6 0x2d0c042406f803e 0x52201dc5ef0076 0x1bc2ed812d018a) (w 0x340088001003e 0xe2420184a6810b 0x256c27082f105f2 0x9ac4a589e313e6)) (q (w 0x1fbc40d83fd0632 0x176c01d8085125a 0x12f4006801f00de 0x1fda000c0010022) (w 0x2c405401f806a 0x23c38e403b900e 0x292042c59500df 0x26404980ef13aa))) (q (q (w 0x51456784cd1456 0x42a049c11b0962 0x2ca40c0807908fe 0x165438e80230126) (w 0x346ad40798236 0x1e40ca846d064e 0xa4042813b0c82 0x2c40581770b2a)) (q (w 0x34000801f0022 0x14a423f814680f3 0x2160118557029a 0x28940a3813d0655) (w 0x8c2ab80850a52 0x1c640a2811b095e 0x20fc40380110b2a 0x1e439d80790002))))) (q (q (q (q (w 0x2160df882080f3 0x13c41e781870ac9 0x21419384ef10da 0x5dc00885950da2) (w 0x7c0028441006e 0x1b403c800d0002 0x192201bc00d02ee 0x4ec1598353181a)) (q (w 0x39c1768109066a 0x256c0e9819702c2 0x9ac014857f0e82 0x2d42208065097a) (w 0x400f806580e2 0x1b601b8011001a 0x3402d809f1041 0x178403680370002))) (q (q (w 0x34036805b107e 0x1b62ee805b8002 0x176c0008b0d1015 0x176401b806d00b6) (w 0x16c4356400180b6 0x14d4101832109e6 0x9540ed8a1111aa 0x1ee425e85f7186e)) (q (w 0x1ec4008856b02ee 0x1c9a01bc00d0002 0x1c1401b87c1011e 0x3400580110b2a) (w 0x17743df844100fa 0xde00082790002 0x197c2a685fd0089 0x26a420181610436)))) (q (q (q (w 0x14cc5278b5b03a6 0x1ee425e84d704d6 0x13dc2f781eb0ad6 0x1c400881290b2a) (w 0x401b800d0f62 0xdc2ee87be806f 0x9e4000804f0002 0x6dc27040378002)) (q (w 0xc6c18a89c10c1a 0x37541f6849f186e 0x4425e8c0f0bee 0x176c3db80250f72) (w 0xdc3d984270f7e 0x2a400680010f62 0x4b400c80248003 0x52c08a840a801b))) (q (q (w 0x4607d808d00e6 0x660a9813501dd 0x9606e817d01e1 0x6ac0d8810d0031) (w 0x5fc0bd8477058e 0x32443a9889a8033 0x239c3548ab4806f 0xf9c2518caf0da6)) (q (w 0x26c1ab8873166e 0x1161a6831908da 0x1efa027c0d101ad 0xb9441b405b8096) (w 0x20543cc881680db 0x10743f240738002 0x4bc0b58a610bae 0x2dc40940798c9e))))))) (q (q (q (q (q (q (w 0x2a43da40858002 0x40428816811b 0x5d449687b4810b 0x176c274880d02be) (w 0x214220807317a2 0x1cc2042c001102e 0x266000809380b2 0x11f41f3802d018d)) (q (w 0x1f3418c894b166e 0x1fb404285f7101e 0xb600087fd0132 0xf9c18c823f01b1) (w 0x2662fb8b371296 0x2640318a390f59 0x1d1c40787cd005a 0x2cdc4a583e70632))) (q (q (w 0xb600080850bee 0x1ff401680930fd9 0xb6000808d0002 0x8fc27f82870f59) (w 0x1d1c15d8b3f0942 0x3b44a58c6f166e 0x21401685f70632 0x17d2016c001011a)) (q (w 0x1432031c17505aa 0x14a042c63d0a32 0x18f430c40538926 0x18542038d40811b) (w 0x9cc086863d003a 0x21439e401d821a 0x1cb2042c2ad00b2 0x3ba049c7f900a6)))) (q (q (q (w 0x1c6c008c0750022 0x27e258873d0236 0x7446185350119 0x14c04386fd08da) (w 0xb40428093013e 0x1642ad873c803b 0x21444f08d1c810b 0x6c49e88a50576)) (q (w 0x12f418c84d30332 0x26c541401b855a 0xd3405c88e718c6 0x21404980711406) (w 0xb4310801d014e 0x7615684bd0632 0x106426988f70765 0x1d4c05081bb18b2))) (q (q (w 0x14ac42283e70132 0x1d1c15684bd1376 0x21618c802d0bee 0x175c22882b11315) (w 0x2845b1846301c6 0x1274269847d030a 0x26ec295884507ce 0x17dc3a382ad097a)) (q (w 0x554229802d0632 0x55402c8105010a 0x7600e8087810a 0x1f02046c0530e4d) (w 0x2a404640938152 0x1ec2046c01d0126 0x15c6c740938176 0x12f447780371922))))) (q (q (q (q (w 0x1d4c2fb85ed034a 0x2a404940578002 0x24c05480568127 0x76046801d005a) (w 0xd4416c40438086 0xbb4345864f01ee 0x26c5e580e91472 0x11f40c283db16c6)) (q (w 0x1f2439780fd108a 0x27cc04287eb1002 0xb42fb83190e8e 0x1c3403f820e80af) (w 0xbb406d81370226 0xc640dd882d0466 0x2143f580fd091a 0x1cbc02b88010f92))) (q (q (w 0x2b2021c01d0086 0x124c08481411112 0x2a43d940578c7a 0x1c5a00ec01d0086) (w 0x20143108739011e 0x20142f5801d1072 0x1140934043803a 0x1ce41a6801b0212)) (q (w 0x1ef43a080c10fea 0x209c3ed88050bde 0x10c00e8839005a 0x2a43de401b8152) (w 0x201400d80870087 0x17743fb401b803a 0x1162ee873a803b 0x112042c0a90f7d)))) (q (q (q (w 0x11600d808900a6 0x18f40228179100d 0x4da022c01b0112 0x42c10780130232) (w 0x1fc2e185850b06 0xd040c68b61045e 0x4e000827b0826 0x4608d84b10021)) (q (w 0x20ac25e80370fed 0xde02482ad0632 0x12600d802d008a 0x12203fc7530c09) (w 0x177404240498bba 0x1722024c01b0092 0x14d4386841304f6 0x1f2416a81c30c16))) (q (q (w 0x1ecc2fb863f1002 0x9c3f588d30bbe 0x6c4038045005a 0x6c08e40458092) (w 0x43a00dc045100a 0x31bc27f81ef0682 0x3b418c8bf90576 0x85a022c4410096)) (q (w 0x6c076831914fe 0x216c6c94049805a 0x140c2847d1926 0xb42fb85ed0036) (w 0x1c1768130810f 0x3f424681a9010e 0x17dc2f684bd0036 0x21e00087b9005a)))))) (q (q (q (q (q (w 0x112046c0490e4d 0x232022c01b0152 0x1140548049010e 0x2360548426810f) (w 0x11040228049010e 0xe43df40458036 0x24e000817f010f 0x26618c827d0035)) (q (w 0x246415d87d51375 0x3b404c88210682 0x24c41e80998632 0x5fc3df801b0882) (w 0x3b43bb4093808a 0x28600d809f8632 0x1efc01283830031 0x11040448b8f0072))) (q (q (w 0x11404980990002 0x3f439d40198036 0x212012c2ed01e6 0x191a00cc0450032) (w 0x1eb4376854702e2 0x174c143820d0af6 0xaec1f0804d047e 0x23cc5d08b3f1752)) (q (w 0x77418c89f318de 0x47c054804b01da 0x11600d802d0882 0xafc5fe8a2900f1) (w 0x17dc01684d3030a 0x1e634586870036 0x294c51c849f1849 0x11f40c282bf00f2)))) (q (q (q (w 0x17dc2f68005145a 0x1ee425e801b005a 0xbb407940798092 0x17dc2f680fd000e) (w 0x1ee425e802d0036 0x2a43a080790e4e 0x114024808d0092 0x1e00d80190882)) (q (w 0xcf2022c0010071 0x81c0488aa50402 0x3f438c84130266 0x1cec0198001091a) (w 0x11043a08045107a 0x6c00387bf0032 0xe450540078152 0x177c0ba84410272))) (q (q (w 0x266c3d840198002 0x1ec2019c5df1b02 0x6c4a58d811b3a 0x27c42c40798bbe) (w 0x1332042c01b0f62 0x1ccc0a2801700be 0x176c01680ed1336 0x5e00d84170c7e)) (q (w 0xdb435880eb00f5 0x5c6c087b90066 0x128424f80850166 0x115c2f78079093a) (w 0x18fc2ef84bd00c6 0x6c00380190bee 0xe43604017805a 0x148442c40198002))))) (q (q (q (q (w 0x1a019c02d0036 0x645054027804e 0x31b405988f08033 0x252c0188b83093e) (w 0xb449680330456 0x17dc25e80170bde 0x110400380270032 0x23bc6e7402d8036)) (q (w 0x9c01687b10f6e 0x5c00385db0036 0x10a003c0a90002 0x1c00d806d0092) (w 0x9e0818db0802f 0x2aba016c095002d 0x2c0c1b18dc30dde 0x1ce424680fd087e))) (q (q (w 0x5c0168a0b08ae 0x1c0218001000e 0x176c050881e805b 0xb43fa828f002e) (w 0x5c0b7801b000e 0x5e0628007800e 0x6e00087b5101a 0x22a00bc0170e65)) (q (w 0x1552016c0070b2a 0x29c0168167005e 0x179c00383190c42 0x23c382402d897a) (w 0x188401687c10e4e 0x39a016c0070b2a 0x9ac64e82ed18fe 0xb43a08319000e)))) (q (q (q (w 0x147c0208af6805f 0x25c05f804f0f62 0x327417680f90e4e 0xce00087b50e82) (w 0x10842fe80af0bad 0x134c0e389df13b2 0x179c3db4041800e 0xcc18d83150082)) (q (w 0x27dc4ad865d02c2 0x1f045308071149e 0x9ac01781a50f6a 0x425e8007005a) (w 0x251c0be803e805b 0x6d40108023068a 0x1c3c3988055156a 0x26c29b85970e2a))) (q (q (w 0x1aac36c84a31946 0x15cc2b884230f56 0x2d0c42289bb0a56 0x1c2ca86210632) (w 0x40168601097a 0x16448987b08043 0x1c9c2b982f105f2 0x233c50881d91852)) (q (w 0x1c2ca81a50f6a 0x8e00085f7097a 0x164266811702a9 0x116c38787310aae) (w 0x1b6464d84a30a6e 0x15cc64e87ab0246 0x26ec395849d0a56 0xc64010826b108a))))))))) (q (q (q (q (q (q (w 0xb430086410046 0x431080070b2a 0x205401b87be8043 0x2a4000802d0042) (w 0x11440440218bba 0x27bc6c140238042 0x15c417882f90cbe 0x231c0ec845d0ae6)) (q (w 0x20043e488451376 0x1c01185370632 0x1ecc00080210ffa 0x41a010c0a90042) (w 0x19a011c64d0cda 0x15ac01088f30632 0x2a4025402d800e 0x84220802d005f))) (q (q (w 0x1c2b88c14805b 0x27640b840338042 0x174c14381d71806 0x2cfc15d804d0ae6) (w 0x3b46378ba911e6 0x27c40168125023e 0x110403980070066 0x1ac18c85ef0042)) (q (w 0x1c0108125023e 0xb60108441005e 0xbe01680df0041 0x3274178812301c1) (w 0x1cac2b9849d093e 0xbc13589bb108a 0x165432080210632 0x17bc0168601000e)))) (q (q (q (w 0xf74040402f8c42 0xbb439380fd0e0a 0x109c46381d908da 0x110425e802f119e) (w 0x1c2ca86410042 0x18842f7802d0c02 0x6a016c0a90002 0x401688150bb6)) (q (w 0x13a461b8a0a8037 0xc64406801b02ea 0x1c40a87b50bb6 0x21a00dc001005a) (w 0xb4010844102ea 0x13a4043402f8002 0xb40108441005e 0xed4003402f8002))) (q (q (w 0x25fc1b140338042 0xf74266840f087a 0x3f44a58719093a 0x1c0168595091a) (w 0x1efc320873b0002 0xbc04485950c42 0x272017c007005a 0xcc399403788ae)) (q (w 0x6c01785db006e 0x2c8c31d8026805f 0x56c39d40278e82 0xbc016802709d2) (w 0x176c04e8016804f 0x26a43db401788ae 0x6c29b85db002e 0x9ac01680270112))))) (q (q (q (q (w 0x285a00bc02f000e 0x22400b8741004a 0x1c00d802f004e 0x1a43df4017805a) (w 0x1c01680210882 0x110400c401b802e 0x68c40640198042 0x401085db000e)) (q (w 0xc142b98ac6804b 0xc400382f109c2 0x127c250802d0066 0x251450b80211296) (w 0x1c01280330fde 0x1eda012c5f70bb6 0x1c01287b5076a 0x642ed84bd0042))) (q (q (w 0x2a400080170036 0x1ed42218008800f 0x31d200bc0070002 0x122c48d895f1b86) (w 0x4ec03e80450002 0x110c02d4019800e 0x6600380190882 0x2104014805300dd)) (q (w 0x7c006800b051e 0x1cea006c0070032 0x3441e883f0006 0x32c0074003800e) (w 0x1c72006c0070106 0xec654800f0022 0xa4006801f0016 0x360038003002e)))) (q (q (q (w 0x1c0068047107d 0x17e44f78c24801b 0xbe446a8dab0c22 0x4629b86b70046) (w 0x144200cc0070885 0x1f0c0698007097a 0x6439380070032 0x5c0018005003e)) (q (w 0x52001c007001a 0x1cec25d801580a2 0x7c38c8007107e 0xc3df80ed1336) (w 0xe0548007001a 0xc41285e71015 0x10dc008400d800e 0x296411985cd0056))) (q (q (w 0xbb40858981116a 0x190429b83dd0102 0xf442088331076 0x1cfc24680fd1032) (w 0x460008007003e 0x44421e8b7f06c5 0x123400880130146 0xc412873f01fa)) (q (w 0x1c000801f007a 0x1c7439f801100ea 0x1f0c006800501da 0x1c42006c007097a) (w 0x2c39984bb002a 0x3600680030bc2 0x3441f800302b9 0x1cfa001c0a9000e)))))) (q (q (q (q (q (w 0x46003800d80b2 0x9d4107805d0e7d 0x64405181e704de 0x202c1b6830b0e3a) (w 0x1fec06780610022 0x5d42ed87c3104a 0xc2ec80070006 0x17740df880a8023)) (q (w 0x176400385db104a 0x440018007181e 0x442ef80028023 0x4607e80f08007) (w 0x1c2f787410e7e 0x146440540138006 0x20fc2ed863f161a 0x1c00187c30026))) (q (q (w 0x1c3fd80cf0152 0x5600380ca8027 0xc496805102d1 0x5c0288726802f) (w 0x7403b4015802a 0x5401a88590f62 0x2a400380030026 0x24b42f0881e8027)) (q (w 0xc3de883b001e 0x3e00980a9000e 0x2600380010011 0x4e000803900b5) (w 0x1d04420815b0e7d 0x4ea00ac0070006 0x42f1804b0072 0x5600a8047000e)))) (q (q (q (w 0x4c42085e10a2d 0x1c00180150882 0x15fc0ff88f48027 0x5940cc81930d6e) (w 0x9ac03e81d303a2 0xc003853700e2 0x1c9a004c0130012 0x5845ef80d50022)) (q (w 0x1c425e826b03a6 0x1d0400980090006 0x1c001801f001e 0x1c43c40098152) (w 0x1764006880a801f 0x29a4004400d800e 0x36004800d000e 0x176c2ec8b0d1515))) (q (q (w 0x240068003000e 0x31aa006c4250013 0x46004834d0172 0x1c00480050051) (w 0x210464880108027 0x1f9c419859500ae 0x20640388a0311ce 0x400180070012)) (q (w 0x44032883a8023 0x1401d807d0026 0xc0048007107e 0x178c002c0a9001a) (w 0x12dc1ec86388023 0x4e00680050022 0x1efc00988df106d 0x2c40a834d1056))))) (q (q (q (w 0x24008803b000a 0x1c00680010006 0x4436880050bca 0x11040074005801a) (w 0xc161800b800a 0x2f2006c0010012 0x400680050bb6 0x64006400f8006)) (q (w 0x1924663807e8023 0x30c064836906de 0xd340388b83071e 0xab425e800b019a) (w 0x442f78031001e 0x24001800d000a 0x1c0008cbd0017 0x41a68dce8003))) (w 0x36040048003001a 0x50016 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h36 h44 h52 h58 h59 h64 h79 h100 h112 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4127,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1061 85),(R u36 Z2017 36),Z3158⟩,⟨Z288,(R u57 Z1239 57),(R u112 Z2359 112),Z3506⟩,⟨(R u16 (R u12 Z566 12) 16),Z1536,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3900 u8 8)⟩,⟨Z924,(R Z1813 u100 100),Z2837,Z4024⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4151,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1104 85),(R u57 Z2083 57),Z3211⟩,⟨(R Z400 u80 80),Z1331,Z2399,Z3632⟩,⟨Z703,(R Z1579 u15 15),(R Z2697 u100 100),(R Z3942 u14 14)⟩,⟨Z957,(R u37 Z1885 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4044⟩⟩,⟨⟨⟨Z88,Z4167,Z88,Z88⟩,(R u21 Z1143 21),Z2170,(R Z3312 u96 96)⟩,⟨(R u12 Z462 12),(R u123 Z1377 123),(R u112 Z2466 112),Z3696⟩,⟨(R u79 Z765 79),(R u101 (R u65 Z1692 65) 101),Z2769,Z3981⟩,⟨Z985,(R u37 Z1910 37),Z2907,Z4063⟩⟩,⟨⟨Z139,Z1189,(R u37 Z2284 37),Z3441⟩,⟨(R Z509 u76 76),(R u21 Z1461 21),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3774⟩,⟨Z883,(R Z1760 u100 100),Z2801,Z4004⟩,⟨Z1030,(R u37 Z1969 37),(R u123 (R u121 Z3036 121) 123),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4131,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1068 85),(R u112 Z2046 112),Z3178⟩,⟨(R (R (R Z322 u5 5) u8 8) u15 15),(R u57 Z1251 57),(R u112 Z2366 112),Z3522⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1546,(R Z2643 u113 113),(R Z3905 u8 8)⟩,⟨Z929,(R u36 Z1831 36),Z2841,Z4029⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4155,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z404 u80 80),(R (R Z1339 u89 89) u122 122),(R u112 Z2411 112),Z3647⟩,⟨Z707,(R u79 Z1598 79),(R u37 (R u21 Z2710 21) 37),(R Z3947 u14 14)⟩,⟨Z962,(R u101 Z1891 101),Z2887,Z4048⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1157 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3321⟩,⟨(R u12 Z474 12),Z1422,(R u112 (R Z2483 u80 80) 112),Z3746⟩,⟨(R (R u79 Z771 79) u80 80),(R u36 Z1724 36),Z2776,Z3985⟩,⟨Z992,(R u101 Z1933 101),Z2911,Z4083⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1197 32),(R Z2299 u173 173),Z3447⟩,⟨(R u12 Z520 12),(R u85 Z1487 85),Z2579,Z3816⟩,⟨Z898,(R u36 Z1770 36),Z2806,Z4009⟩,⟨Z1037,(R u37 Z1973 37),(R u123 (R u121 Z3040 121) 123),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4143,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,Z2053,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z334 79),Z1296,(R u112 Z2370 112),Z3551⟩,⟨(R u79 Z645 79),Z1553,Z2680,(R Z3911 u8 8)⟩,⟨Z936,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2854,Z4033⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4159,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1128,Z2154,Z3292⟩,⟨(R u1 Z417 1),Z1355,(R u112 (R u79 Z2415 79) 112),Z3665⟩,⟨Z717,(R u32 (R u16 Z1614 16) 32),(R u101 (R u85 Z2736 85) 101),(R Z3953 u14 14)⟩,⟨Z970,(R u101 Z1896 101),Z2899,Z4054⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1167 85),(R Z2218 u105 105),Z3326⟩,⟨Z491,(R (R Z1441 u76 76) u96 96),(R u112 (R Z2487 u80 80) 112),Z3753⟩,⟨(R (R u79 Z775 79) u80 80),(R u36 Z1728 36),Z2791,Z3992⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u57 Z2926 57),Z4089⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1215,Z2346,Z3493⟩,⟨Z532,(R u32 Z1504 32),(R (R Z2591 u113 113) u122 122),Z3822⟩,⟨Z902,(R u36 Z1775 36),Z2814,Z4014⟩,⟨Z1041,(R u101 Z1986 101),(R u123 Z3085 123),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1081 21),(R u57 Z2070 57),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u79 Z344 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2374,Z3560⟩,⟨Z654,(R u32 Z1560 32),Z2688,(R Z3915 u8 8)⟩,⟨Z945,(R u37 Z1876 37),Z2863,Z4039⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4163,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1133 21),(R (R Z2166 u105 105) u122 122),Z3301⟩,⟨(R u65 Z437 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2421 79),Z3689⟩,⟨(R Z721 u80 80),(R u37 (R u1 Z1666 1) 37),Z2765,(R Z3957 u14 14)⟩,⟨Z980,Z1905,Z2903,Z4059⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1171 85),(R (R Z2273 u76 76) u100 100),Z3390⟩,⟨Z503,Z1447,Z2547,Z3757⟩,⟨(R u21 (R u1 Z847 1) 21),Z1737,Z2796,Z3998⟩,⟨Z1022,Z1958,(R u123 (R u121 Z3026 121) 123),Z4094⟩⟩,⟨⟨Z284,Z1224,(R Z2354 u14 14),Z3500⟩,⟨(R u79 Z555 79),(R u32 Z1515 32),Z2606,Z3866⟩,⟨Z908,Z1808,Z2824,Z4018⟩,⟨(R u21 Z1050 21),(R u101 Z1997 101),(R u57 Z3111 57),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4128,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1064 85),(R u36 Z2023 36),Z3166⟩,⟨Z290,(R u57 Z1242 57),Z2361,Z3517⟩,⟨(R u12 Z567 12),Z1543,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3901 u8 8)⟩,⟨Z925,(R u36 Z1819 36),Z2838,Z4026⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4152,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),Z2086,Z3227⟩,⟨(R Z401 u80 80),(R (R Z1336 u89 89) u122 122),(R (R Z2404 u15 15) u48 48),Z3635⟩,⟨Z704,(R u79 Z1591 79),(R Z2698 u100 100),(R Z3943 u14 14)⟩,⟨Z958,(R u37 (R Z1888 u5 5) 37),(R (R Z2882 u52 52) u184 184),Z4045⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1144 21),Z2181,Z3317⟩,⟨(R u12 Z463 12),(R u123 Z1385 123),(R u112 Z2467 112),Z3701⟩,⟨(R u79 Z767 79),(R u101 (R u65 Z1698 65) 101),Z2770,Z3982⟩,⟨Z988,(R u37 Z1911 37),Z2908,Z4064⟩⟩,⟨⟨Z141,(R u32 Z1191 32),(R u37 Z2287 37),Z3443⟩,⟨Z512,(R Z1470 u157 157),(R (R Z2564 u52 52) u178 178),Z3810⟩,⟨Z894,(R Z1761 u100 100),Z2802,Z4006⟩,⟨Z1033,(R u37 Z1970 37),(R u123 (R u121 Z3037 121) 123),Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4132,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1069 85),Z2047,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z324 u5 5) u8 8) u15 15),Z1256,(R u112 Z2367 112),Z3524⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1547 u96 96),Z2674,(R Z3907 u8 8)⟩,⟨Z930,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2842,Z4030⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4156,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1110 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z405 u80 80),(R Z1340 u122 122),(R u112 (R u79 Z2412 79) 112),Z3651⟩,⟨Z714,(R u79 Z1599 79),(R u37 (R u21 Z2716 21) 37),(R Z3948 u14 14)⟩,⟨Z967,(R u101 Z1892 101),Z2888,Z4049⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1158 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3322⟩,⟨(R u12 Z475 12),Z1424,(R u112 (R Z2484 u80 80) 112),Z3747⟩,⟨(R (R u79 Z772 79) u80 80),(R u36 Z1725 36),Z2777,Z3986⟩,⟨Z995,(R u101 Z1934 101),(R u57 Z2923 57),Z4084⟩⟩,⟨⟨(R u12 Z155 12),(R u32 Z1200 32),(R (R Z2325 u105 105) u125 125),Z3449⟩,⟨(R u12 Z521 12),(R (R Z1496 u89 89) u125 125),Z2586,Z3817⟩,⟨Z899,(R u36 Z1771 36),Z2811,Z4010⟩,⟨Z1038,(R u37 Z1974 37),(R u123 (R u121 Z3041 121) 123),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4144,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),(R u112 Z2057 112),Z3200⟩,⟨(R u79 Z335 79),Z1305,(R u112 Z2371 112),Z3555⟩,⟨(R u79 Z647 79),(R u32 Z1554 32),Z2682,(R Z3912 u8 8)⟩,⟨Z941,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2858,Z4034⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4160,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,Z2158,(R u112 Z3293 112)⟩,⟨(R u1 Z420 1),Z1358,(R u112 Z2416 112),Z3666⟩,⟨(R Z718 u80 80),(R u32 (R u16 Z1620 16) 32),(R u101 (R u85 Z2742 85) 101),(R Z3954 u14 14)⟩,⟨Z971,(R u101 Z1898 101),Z2900,Z4055⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1168 85),(R u112 Z2250 112),Z3327⟩,⟨Z492,(R (R Z1443 u76 76) u96 96),(R u57 Z2490 57),Z3754⟩,⟨Z830,Z1729,Z2792,Z3995⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R u57 Z2927 57),Z4090⟩⟩,⟨⟨Z173,Z1218,(R Z2350 u48 48),Z3495⟩,⟨(R Z538 u15 15),Z1507,(R (R Z2592 u113 113) u122 122),Z3823⟩,⟨Z903,Z1782,Z2815,Z4015⟩,⟨(R u21 Z1044 21),(R u101 Z1987 101),(R u123 Z3088 123),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),(R u57 Z2074 57),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u79 Z346 79),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2375,Z3561⟩,⟨(R u79 Z656 79),(R u32 Z1562 32),Z2691,(R Z3916 u8 8)⟩,⟨Z946,(R u37 Z1878 37),Z2869,Z4040⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4164,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1140 21),(R (R Z2167 u105 105) u122 122),(R u112 Z3302 112)⟩,⟨(R u65 Z443 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2424 79),Z3690⟩,⟨(R Z723 u80 80),(R u37 (R u1 Z1672 1) 37),Z2766,(R Z3958 u14 14)⟩,⟨Z982,(R u37 Z1906 37),Z2904,Z4060⟩⟩,⟨⟨(R u65 Z127 65),Z1180,Z2276,Z3417⟩,⟨Z504,(R u21 Z1449 21),Z2551,Z3767⟩,⟨(R u21 (R u1 Z849 1) 21),Z1755,Z2797,Z4001⟩,⟨Z1026,(R u37 Z1959 37),(R u123 (R u121 Z3027 121) 123),Z4095⟩⟩,⟨⟨Z285,Z1227,(R (R Z2355 u14 14) u48 48),Z3501⟩,⟨(R u79 Z556 79),Z1518,Z2607,Z3868⟩,⟨Z920,Z1809,Z2829,Z4020⟩,⟨(R u21 Z1057 21),(R u101 Z1998 101),(R u57 Z3112 57),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4129,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1065 85),(R (R Z2035 u8 8) u48 48),Z3167⟩,⟨Z291,(R u57 Z1245 57),Z2362,Z3519⟩,⟨(R u16 (R u12 Z570 12) 16),Z1544,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3902 u8 8)⟩,⟨Z926,(R u36 Z1822 36),Z2839,Z4027⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4153,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1107 85),Z2117,Z3231⟩,⟨Z402,(R (R Z1337 u89 89) u122 122),(R (R Z2406 u15 15) u48 48),Z3639⟩,⟨Z705,(R u79 Z1595 79),(R Z2699 u100 100),(R Z3944 u14 14)⟩,⟨Z959,(R u101 Z1889 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4046⟩⟩,⟨⟨(R u1 Z91 1),(R Z1154 u151 151),Z2183,Z3318⟩,⟨Z469,(R u123 Z1387 123),(R u112 Z2478 112),Z3742⟩,⟨(R u79 Z769 79),Z1712,Z2771,Z3983⟩,⟨Z989,(R u37 Z1913 37),Z2909,Z4081⟩⟩,⟨⟨(R u12 Z149 12),(R u32 Z1193 32),(R u37 Z2290 37),Z3445⟩,⟨(R u12 Z515 12),(R u85 Z1475 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3811⟩,⟨Z896,(R Z1762 u100 100),Z2803,Z4007⟩,⟨Z1035,(R u37 Z1971 37),(R u123 (R u121 Z3038 121) 123),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4141,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1073 85),(R u112 Z2051 112),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z331 79),Z1288,(R u112 Z2368 112),Z3525⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1548 u96 96),Z2675,(R Z3908 u8 8)⟩,⟨Z932,(R (R (R u36 Z1841 36) u52 52) u164 164),Z2852,Z4031⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4157,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z408 1),Z1341,(R u112 Z2413 112),Z3661⟩,⟨Z715,(R Z1601 u96 96),(R u37 (R u21 Z2719 21) 37),(R Z3950 u14 14)⟩,⟨Z968,(R u101 Z1894 101),Z2893,Z4051⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1159 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3323⟩,⟨Z479,Z1429,(R u112 (R Z2485 u80 80) 112),Z3749⟩,⟨(R (R u79 Z773 79) u80 80),(R u36 Z1726 36),Z2778,Z3990⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R u57 Z2924 57),Z4087⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R Z1205 u8 8),Z2329,Z3488⟩,⟨(R u12 Z522 12),Z1500,(R (R Z2588 u113 113) u122 122),Z3820⟩,⟨Z900,(R u36 Z1773 36),Z2812,Z4012⟩,⟨Z1039,(R Z1983 u167 167),(R u123 Z3050 123),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4145,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1078 21),(R Z2060 u100 100),Z3204⟩,⟨Z336,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2372,Z3557⟩,⟨(R u79 Z648 79),(R u32 Z1557 32),Z2684,(R Z3913 u8 8)⟩,⟨Z943,(R u37 Z1873 37),Z2859,Z4036⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4161,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1130 21),Z2161,(R u112 Z3296 112)⟩,⟨(R Z429 u137 137),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u112 (R u79 Z2417 79) 112),Z3668⟩,⟨(R Z719 u80 80),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2753,(R Z3955 u14 14)⟩,⟨Z972,(R u101 Z1901 101),Z2901,Z4057⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1169 85),(R u112 Z2255 112),Z3328⟩,⟨Z495,(R (R Z1445 u76 76) u96 96),Z2511,Z3755⟩,⟨(R u21 (R u1 Z836 1) 21),Z1730,Z2793,Z3996⟩,⟨Z1016,(R u101 Z1941 101),(R u57 Z2928 57),Z4092⟩⟩,⟨⟨Z179,Z1220,(R (R Z2351 u14 14) u48 48),Z3496⟩,⟨(R u79 Z550 79),(R u32 Z1511 32),(R Z2593 u122 122),Z3825⟩,⟨Z904,Z1785,Z2816,Z4016⟩,⟨(R u21 Z1046 21),(R u101 Z1988 101),(R Z3104 u122 122),Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4149,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1085 21),(R u57 Z2076 57),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z349 u69 69),Z1325,Z2382,Z3610⟩,⟨(R u79 Z660 79),Z1566,(R Z2694 u100 100),(R Z3917 u8 8)⟩,⟨Z954,(R u37 Z1879 37),Z2875,Z4042⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4165,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1141 21),(R (R Z2168 u105 105) u122 122),(R u112 Z3304 112)⟩,⟨(R (R Z455 u89 89) u105 105),Z1372,(R u79 Z2427 79),Z3691⟩,⟨(R u79 Z761 79),(R u37 (R u1 Z1677 1) 37),Z2767,(R Z3959 u14 14)⟩,⟨Z983,(R u37 Z1907 37),Z2905,Z4061⟩⟩,⟨⟨(R u65 Z128 65),Z1182,(R u37 Z2278 37),Z3427⟩,⟨Z505,(R u21 Z1452 21),Z2560,Z3769⟩,⟨(R u85 (R u65 Z862 65) 85),Z1756,Z2798,Z4002⟩,⟨Z1028,(R u37 Z1960 37),(R u123 (R u121 Z3028 121) 123),Z4096⟩⟩,⟨⟨Z286,(R Z1229 u96 96),(R u112 Z2356 112),Z3503⟩,⟨(R u79 Z557 79),Z1532,Z2610,(R (R Z3896 u8 8) u14 14)⟩,⟨Z922,Z1811,Z2830,Z4021⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2009,(R u57 Z3117 57),Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4130,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),(R u112 Z2045 112),Z3168⟩,⟨(R Z296 u69 69),(R u57 Z1248 57),Z2365,Z3521⟩,⟨(R u16 (R u12 Z576 12) 16),Z1545,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3904 u8 8)⟩,⟨Z927,(R u36 Z1825 36),Z2840,Z4028⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4154,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),Z2135,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z403 u80 80),(R (R Z1338 u89 89) u122 122),(R u112 Z2409 112),Z3641⟩,⟨Z706,(R u79 Z1596 79),Z2700,(R Z3945 u14 14)⟩,⟨Z960,(R u101 Z1890 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4047⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1156 85),Z2188,Z3319⟩,⟨(R u12 Z473 12),(R Z1388 u89 89),(R u112 Z2482 112),Z3745⟩,⟨(R u79 Z770 79),(R u36 Z1723 36),Z2772,Z3984⟩,⟨Z990,(R u101 Z1932 101),Z2910,Z4082⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1195,(R u37 Z2291 37),Z3446⟩,⟨(R u12 Z516 12),(R u85 Z1481 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3813⟩,⟨Z897,Z1765,Z2804,Z4008⟩,⟨Z1036,(R u37 Z1972 37),(R u123 (R u121 Z3039 121) 123),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4142,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u112 Z2052 112),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z333,Z1293,(R u112 Z2369 112),Z3546⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1550 u96 96),Z2677,(R Z3910 u8 8)⟩,⟨Z934,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2853,Z4032⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4158,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1112 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3261 u125 125)⟩,⟨(R u1 Z414 1),Z1352,(R u112 Z2414 112),Z3663⟩,⟨Z716,(R u32 (R u16 Z1609 16) 32),(R u37 (R u21 Z2720 21) 37),(R Z3951 u14 14)⟩,⟨Z969,(R u101 Z1895 101),Z2896,Z4052⟩⟩,⟨⟨(R Z113 u131 131),(R u85 Z1166 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3325⟩,⟨(R Z484 u14 14),Z1435,(R u112 (R Z2486 u80 80) 112),Z3752⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z1727 36),Z2790,Z3991⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R u57 Z2925 57),Z4088⟩⟩,⟨⟨(R u36 Z157 36),Z1214,Z2335,Z3491⟩,⟨Z528,(R u32 Z1501 32),(R (R Z2589 u113 113) u122 122),Z3821⟩,⟨Z901,(R u36 Z1774 36),Z2813,Z4013⟩,⟨Z1040,(R u101 Z1985 101),Z3052,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4146,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R u57 Z2067 57),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u79 Z343 79),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2373,Z3559⟩,⟨Z651,(R u32 Z1558 32),Z2686,(R Z3914 u8 8)⟩,⟨Z944,(R u37 Z1875 37),Z2862,Z4037⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4162,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1131 21),(R (R Z2164 u105 105) u122 122),(R u112 Z3298 112)⟩,⟨(R u65 Z434 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u112 (R u79 Z2418 79) 112),Z3670⟩,⟨(R Z720 u80 80),Z1659,Z2764,(R Z3956 u14 14)⟩,⟨Z979,(R u101 (R Z1904 u69 69) 101),Z2902,Z4058⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1170 85),(R u112 Z2261 112),Z3385⟩,⟨Z502,(R (R Z1446 u76 76) u96 96),Z2541,Z3756⟩,⟨(R u21 (R u1 Z842 1) 21),Z1732,Z2794,Z3997⟩,⟨Z1020,Z1957,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4093⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1221,(R (R Z2353 u14 14) u48 48),Z3498⟩,⟨(R u79 Z551 79),(R u32 Z1513 32),Z2594,Z3854⟩,⟨Z906,Z1791,Z2823,Z4017⟩,⟨(R u21 Z1048 21),(R u101 Z1996 101),(R u57 Z3106 57),Z4121⟩⟩⟩,⟨⟨⟨⟨Z35,Z4150,Z35,Z35⟩,(R u85 Z1103 85),(R u57 Z2080 57),(R Z3210 u122 122)⟩,⟨Z392,Z1326,Z2394,Z3613⟩,⟨Z702,Z1571,(R Z2696 u100 100),(R Z3941 u14 14)⟩,⟨Z956,(R u37 Z1882 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4043⟩⟩,⟨⟨⟨Z87,Z4166,Z87,Z87⟩,(R u21 Z1142 21),(R Z2169 u122 122),(R u112 Z3307 112)⟩,⟨Z459,Z1373,(R u112 Z2464 112),Z3694⟩,⟨(R u79 Z764 79),(R u37 (R u1 Z1678 1) 37),Z2768,(R Z3960 u14 14)⟩,⟨Z984,(R u37 Z1908 37),Z2906,Z4062⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1187 32),(R u37 Z2281 37),Z3428⟩,⟨(R Z506 u76 76),(R u21 Z1458 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3773⟩,⟨(R u85 (R u65 Z868 65) 85),Z1758,Z2799,Z4003⟩,⟨Z1029,(R u37 Z1961 37),(R u123 (R u121 Z3029 121) 123),Z4097⟩⟩,⟨⟨Z287,(R Z1230 u96 96),(R u112 Z2358 112),Z3505⟩,⟨(R Z562 u76 76),Z1533,Z2613,(R Z3899 u8 8)⟩,⟨Z923,(R Z1812 u100 100),Z2832,Z4023⟩,⟨(R u85 Z1060 85),Z2011,(R u57 Z3118 57),Z4126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
