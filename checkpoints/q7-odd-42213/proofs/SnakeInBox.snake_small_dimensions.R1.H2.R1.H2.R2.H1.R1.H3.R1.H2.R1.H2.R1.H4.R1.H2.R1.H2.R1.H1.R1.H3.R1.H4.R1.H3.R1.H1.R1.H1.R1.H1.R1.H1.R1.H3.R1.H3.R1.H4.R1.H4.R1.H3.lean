import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s2670125 : Store4 := (node (node (node (node (node (lf 1106053) (lf 69826572574823) (lf 1106053) (lf 1106053)) (node (lf 794657) (lf 3211569) (lf 794657) (lf 794657)) (lf 104465886920854) (lf 122060287959238)) (node (node (lf 10738581644) (lf 2040037) (lf 10738581644) (lf 10738581644)) (node (lf 127555698294950) (lf 1277980) (lf 127555698294950) (lf 127555698294950)) (lf 499765) (lf 1567305453124878364)) (node (node (lf 14429642899) (lf 7248511036) (lf 14429642899) (lf 14429642899)) (node (lf 16040583343) (lf 117659958689846) (lf 16040583343) (lf 16040583343)) (lf 17114325179) (lf 17114603743)) (node (node (lf 14698127515) (lf 3350935) (lf 14698127515) (lf 14698127515)) (node (lf 32988906012708) (lf 126458065109076) (lf 32988906012708) (lf 32988906012708)) (lf 14966972615) (lf 131407277777095))) (node (node (node (lf 11208417415) (lf 132507192058063) (lf 11208417415) (lf 11208417415)) (node (lf 15100813469) (lf 3350935) (lf 15100813469) (lf 15100813469)) (lf 1531963) (lf 123709622509781)) (node (node (lf 10403111059) (lf 1876149) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 125354795368476) (lf 1417261) (lf 1417261)) (lf 4094074909) (lf 123709890928797)) (node (node (lf 14429905047) (lf 69827176415294) (lf 14429905047) (lf 14429905047)) (node (lf 1450159) (lf 136351656640566) (lf 1450159) (lf 1450159)) (lf 17114325167) (lf 1843297)) (node (node (lf 6936696433977169445004) (lf 3309861) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (lf 925793) (lf 130857454854310))) (node (node (node (lf 10537246853) (lf 1974385) (lf 10537246853) (lf 10537246853)) (node (lf 160535408902181) (lf 3318163) (lf 160535408902181) (lf 160535408902181)) (lf 4501284810151336230938) (lf 123159866687700)) (node (node (lf 5704491029) (lf 1153058409375531192) (lf 5704491029) (lf 5704491029)) (node (lf 7315267629) (lf 139648446742556) (lf 7315267629) (lf 7315267629)) (lf 4228341815) (lf 192422991355990)) (node (node (lf 188437) (lf 140754602934462) (lf 188437) (lf 188437)) (node (lf 16174686381) (lf 1835104) (lf 16174686381) (lf 16174686381)) (lf 4026925088) (lf 9445746397716005191840)) (node (node (lf 10403111055) (lf 3326247) (lf 10403111055) (lf 10403111055)) (node (lf 34088551858198) (lf 125359358771296) (lf 34088551858198) (lf 34088551858198)) (lf 696340) (lf 16712016103))) (node (node (node (lf 1171591) (lf 1153054011731837104) (lf 1171591) (lf 1171591)) (node (lf 161631833538599) (lf 3252619) (lf 161631833538599) (lf 161631833538599)) (lf 4094124085) (lf 1810525)) (node (node (lf 99516339626117) (lf 8255283261) (lf 99516339626117) (lf 99516339626117)) (node (lf 15906218125) (lf 123157382692916) (lf 15906218125) (lf 15906218125)) (lf 8523341871) (lf 123710025162959)) (node (node (lf 1269787) (lf 141304358904033) (lf 1269787) (lf 1269787)) (node (lf 3959873587) (lf 2031736) (lf 3959873587) (lf 3959873587)) (lf 1794255) (lf 884837)) (node (node (lf 999903581619536014) (lf 3260715) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 101717107859607) (lf 139653278580836) (lf 101717107859607) (lf 101717107859607)) (lf 712726) (lf 7584194661)))) (node (node (node (node (lf 1204357) (lf 69826438291503) (lf 1204357) (lf 1204357)) (node (lf 1319069) (lf 3227955) (lf 1319069) (lf 1319069)) (lf 12416639157) (lf 122060287959190)) (node (node (lf 96767761825932) (lf 2040021) (lf 96767761825932) (lf 96767761825932)) (node (lf 483373) (lf 116558702215196) (lf 483373) (lf 483373)) (lf 499757) (lf 123709890977949)) (node (node (lf 118209782145171) (lf 2089087) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040452239) (lf 123157516910646) (lf 16040452239) (lf 16040452239)) (lf 12819292335) (lf 14967070935)) (node (node (lf 981886983818403986) (lf 3178765) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 32988906012692) (lf 131955623329876) (lf 32988906012692) (lf 32988906012692)) (lf 16040714439) (lf 128108608413863))) (node (node (node (lf 13355901063) (lf 140203907735759) (lf 13355901063) (lf 13355901063)) (node (lf 1351717) (lf 3293521) (lf 1351717) (lf 1351717)) (lf 4094124083) (lf 136903762043093)) (node (node (lf 84672462880915) (lf 1745077) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288703013) (lf 126454307012636) (lf 3288703013) (lf 3288703013)) (lf 103916399665309) (lf 123709890863261)) (node (node (lf 118209782145159) (lf 141304358887615) (lf 118209782145159) (lf 118209782145159)) (node (lf 16174686383) (lf 139650191573046) (lf 16174686383) (lf 16174686383)) (lf 4161241136) (lf 53332622934048)) (node (node (lf 8117288054694580748428) (lf 3211559) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 30239992635415) (lf 125358687682646) (lf 30239992635415) (lf 30239992635415)) (lf 22549495904) (lf 127558852591782))) (node (node (node (lf 11610988677) (lf 62129856946225) (lf 11610988677) (lf 11610988677)) (node (lf 99517413499013) (lf 3211631) (lf 99517413499013) (lf 99517413499013)) (lf 12819341499) (lf 136354006221012)) (node (node (lf 5704687637) (lf 1040507) (lf 5704687637) (lf 5704687637)) (node (lf 7315234853) (lf 100067638165556) (lf 7315234853) (lf 7315234853)) (lf 8523341883) (lf 123710025195735)) (node (node (lf 270359) (lf 140203706269886) (lf 270359) (lf 270359)) (node (lf 1974449) (lf 1867876) (lf 1974449) (lf 1974449)) (lf 127008023044231) (lf 1153045214564941984)) (node (node (lf 12819062927) (lf 3162411) (lf 12819062927) (lf 12819062927)) (node (lf 34088551759894) (lf 131956428636256) (lf 34088551759894) (lf 34088551759894)) (lf 6174711828) (lf 16175145189))) (node (node (node (lf 1433743) (lf 1153054011731804336) (lf 1433743) (lf 1433743)) (node (lf 12282290311) (lf 3187075) (lf 12282290311) (lf 12282290311)) (lf 499771) (lf 6510321749)) (node (node (lf 117110136348821) (lf 7315628093) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 139650057355316) (lf 3288719399) (lf 3288719399)) (lf 11732696719070832541742) (lf 140202833862871)) (node (node (lf 18924929051) (lf 141303956250849) (lf 18924929051) (lf 18924929051)) (node (lf 1378133375436881971) (lf 2080894) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 14631420108) (lf 827428)) (node (node (lf 1318945) (lf 3309867) (lf 1318945) (lf 1318945)) (node (lf 104465954168998) (lf 136355548954736) (lf 104465954168998) (lf 104465954168998)) (lf 6308945942) (lf 7584194605)))) (node (node (node (node (lf 9798992004) (lf 1648386740367253550) (lf 9798992004) (lf 9798992004)) (node (lf 15100813469) (lf 3277107) (lf 15100813469) (lf 15100813469)) (lf 16711622839) (lf 118761685827734)) (node (node (lf 11812470926) (lf 2039989) (lf 11812470926) (lf 11812470926)) (node (lf 163831125229612) (lf 117658213859356) (lf 163831125229612) (lf 163831125229612)) (lf 499741) (lf 121510733455517)) (node (node (lf 12282159239) (lf 69827243663455) (lf 12282159239) (lf 12282159239)) (node (lf 1450033) (lf 125356540198966) (lf 1450033) (lf 1450033)) (lf 140200551833775) (lf 17114587355)) (node (node (lf 1286173) (lf 3195163) (lf 1286173) (lf 1286173)) (node (lf 32988905898004) (lf 136353669906516) (lf 32988905898004) (lf 32988905898004)) (lf 13893165199) (lf 131407143297191))) (node (node (node (lf 13356032135) (lf 1080995317645164718) (lf 13356032135) (lf 13356032135)) (node (lf 55528894341157) (lf 3293533) (lf 55528894341157) (lf 55528894341157)) (lf 4228341811) (lf 136904298930391)) (node (node (lf 1220629) (lf 2039929) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 131951865233436) (lf 4094042157) (lf 4094042157)) (lf 103915996946589) (lf 1826911)) (node (node (lf 963870385950048390) (lf 140754603065566) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1450157) (lf 1736788) (lf 1450157) (lf 1450157)) (lf 4161241120) (lf 1153045214564942040)) (node (node (lf 8117414157133615939732) (lf 3227943) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638307581975) (lf 131955757547606) (lf 34638307581975) (lf 34638307581975)) (lf 753749) (lf 136905372803303))) (node (node (node (lf 11611119757) (lf 7584194609) (lf 11611119757) (lf 11611119757)) (node (lf 1368103) (lf 3285391) (lf 1368103) (lf 1368103)) (lf 12819325083) (lf 14967070875)) (node (node (lf 46732801187861) (lf 1007675) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315365933) (lf 1474612) (lf 7315365933) (lf 7315365933)) (lf 4228309039) (lf 140202833862875)) (node (node (lf 270357) (lf 141304358969585) (lf 270357) (lf 270357)) (node (lf 3691421747) (lf 1884262) (lf 3691421747) (lf 3691421747)) (lf 117661570228358) (lf 1153045214564909216)) (node (node (lf 999903581619568790) (lf 3195179) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 105015777091751) (lf 136354475212896) (lf 105015777091751) (lf 105015777091751)) (lf 1761367) (lf 16712081641))) (node (node (node (lf 1695887) (lf 1007667) (lf 1695887) (lf 1695887)) (node (lf 15503646887) (lf 3219847) (lf 15503646887) (lf 15503646887)) (lf 4094074925) (lf 6510321693)) (node (node (lf 1237015) (lf 8188166204) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 1490998) (lf 4228259887) (lf 4228259887)) (lf 12819325111) (lf 15101321431)) (node (node (lf 10537361555) (lf 141304291852528) (lf 10537361555) (lf 10537361555)) (node (lf 1482805) (lf 117661971955796) (lf 1482805) (lf 1482805)) (lf 15906611405) (lf 901223)) (node (node (lf 270365) (lf 3326251) (lf 270365) (lf 270365)) (node (lf 104465954168982) (lf 139654620758136) (lf 104465954168982) (lf 104465954168982)) (lf 122610110881991) (lf 130307430383788)))) (node (node (node (node (lf 13355835527) (lf 140203907735783) (lf 13355835527) (lf 13355835527)) (node (lf 1843361) (lf 3277119) (lf 1843361) (lf 1843361)) (lf 16711622837) (lf 122060220711062)) (node (node (lf 11812470924) (lf 1876181) (lf 11812470924) (lf 11812470924)) (node (lf 12483674284) (lf 123155772080156) (lf 12483674284) (lf 12483674284)) (lf 4094074925) (lf 123709890928845)) (node (node (lf 14429642887) (lf 69827176546366) (lf 14429642887) (lf 14429642887)) (node (lf 1369155862660497452) (lf 131953610063926) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 17114325175) (lf 17114587351)) (node (node (lf 3394471143134332141580) (lf 3178789) (lf 3394471143134332141580) (lf 3394471143134332141580)) (node (lf 846777897163456660) (lf 139652204838996) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714383) (lf 130857454854342))) (node (node (node (lf 17985536013) (lf 1144046262788145326) (lf 17985536013) (lf 17985536013)) (node (lf 160532187676709) (lf 3211615) (lf 160532187676709) (lf 160532187676709)) (lf 8254906427) (lf 136904298930389)) (node (node (lf 3557007381) (lf 17249018041) (lf 3557007381) (lf 3557007381)) (node (lf 3288702989) (lf 136349911810076) (lf 3288702989) (lf 3288702989)) (lf 1564735) (lf 69825498701911)) (node (node (lf 2214780949) (lf 140754603065534) (lf 2214780949) (lf 2214780949)) (node (lf 16174686381) (lf 1753174) (lf 16174686381) (lf 16174686381)) (lf 4161142816) (lf 1013431976714764448)) (node (node (lf 8117414157133615939724) (lf 3260711) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 34088551858214) (lf 139652339056726) (lf 34088551858214) (lf 34088551858214)) (lf 6174711828) (lf 16175145191))) (node (node (node (lf 13758603405) (lf 1153054011731837160) (lf 13758603405) (lf 13758603405)) (node (lf 56628540203047) (lf 3342703) (lf 56628540203047) (lf 56628540203047)) (lf 104466222637210) (lf 122060556427418)) (node (node (lf 99516339626131) (lf 8255283293) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906250925) (lf 116560312827956) (lf 15906250925) (lf 15906250925)) (lf 8523341879) (lf 15101321435)) (node (node (lf 2147663892) (lf 141304358969569) (lf 2147663892) (lf 2147663892)) (node (lf 3959857203) (lf 1966192) (lf 3959857203) (lf 3959857203)) (lf 126457663250566) (lf 1153045214430691488)) (node (node (lf 999903581619568782) (lf 3244331) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 105015777091735) (lf 136354743648356) (lf 105015777091735) (lf 105015777091735)) (lf 770135) (lf 1941613))) (node (node (node (lf 11745222791) (lf 999474) (lf 11745222791) (lf 11745222791)) (node (lf 127555161342116) (lf 100066027552796) (lf 127555161342116) (lf 127555161342116)) (lf 4094074909) (lf 6241820701)) (node (node (lf 5838921751) (lf 8188035132) (lf 5838921751) (lf 5838921751)) (node (lf 7449468967) (lf 116560447045686) (lf 7449468967) (lf 7449468967)) (lf 140200551866551) (lf 15101321423)) (node (node (lf 12550643867) (lf 141304291852512) (lf 12550643867) (lf 12550643867)) (node (lf 33538661834789) (lf 123159530176596) (lf 33538661834789) (lf 33538661834789)) (lf 15906480269) (lf 843814)) (node (node (lf 6509830173) (lf 3178801) (lf 6509830173) (lf 6509830173)) (lf 101167352037526) (lf 119311441649815) (lf 1957999)))))
set_option maxRecDepth 65536 in
private def p2670125 : Prog := (q (q (q (q (q (q (q (q (w 0xe4049812d01cd 0x35401980e28127 0xbfe100824681cf 0x9ba180c02f01c5) (w 0xa7413a426f852a 0xc160a380fc8607 0x922183c1bd0305 0xa741324249826e)) (q (w 0x294130827c84cb 0x4fe09f80a684c3 0x8fa13dc27b0149 0xc26090827d8466) (w 0x294131829b04e5 0x6bc0bb400f801e 0x98e0cd816c835f 0x4dc077c0d501dd))) (q (q (w 0xc36090823e8617 0x932187c19b0611 0x4840734311838e 0xcc0cd816e8627) (w 0x3d607a824e862b 0x2de10d80b7042d 0x5f6118817d0499 0x586126816102a9)) (q (w 0x8f20bdc03f02f5 0xa820fdc12103f6 0x17c03a43178106 0xc6610e80e280eb) (w 0xc3618681210066 0x29a13bc2770149 0x65a096c12d0256 0x45a0e2c1c500c2)))) (q (q (q (w 0xfc0bc411780be 0xc6e0a38252807f 0x98c01f809d057d 0xc7e090823c863b) (w 0x71c129812f01dd 0x294181828e81df 0xb7407782e6851f 0xc7404e82bf0616)) (q (w 0x98c0f28095056e 0x5401140ef844a 0xc0e10e823e856f 0x344011430b81c6) (w 0x3be11180ee81a3 0xc76094803501c5 0x582124c2330491 0x704126416182fa))) (q (q (w 0x5ec174417d83ca 0x9340d6817d0586 0x79418881e501de 0x340b081e501ea) (w 0xb9a07ac1e503c6 0xaea0b0c2230626 0xb2c0b0817b844a 0xb9a07ac09d01ea)) (q (w 0x274165822301ce 0xae2073c17b0242 0x88c11282df0626 0x39c12b809d0586) (w 0x8fa073c0ef01ea 0x5ba077c129033e 0xd601a80f5833e 0x942018c03101e9))))) (q (q (q (q (w 0x3407f40f58382 0x6f40ea400d8016 0x5be0d581d682c3 0x8c20bdc1f90479) (w 0x60a0bec25b03da 0x6c03c41e38312 0x4fe0a2813e83cb 0x91a0a2c19f0481)) (q (w 0x49415542bb8466 0x29c0a0825085d3 0x9ce13980a48623 0x29213ac2750149) (w 0xa0c06d40a584f2 0x36e14280da84f3 0x9d2139c29b04e5 0xa641364275853a))) (q (q (w 0x9e614c827884db 0xa2a052c2950149 0xa4414642838522 0x9c61448270850b) (w 0x38a144c09d03d5 0x2740f4428b81aa 0xa4601b8004851b 0xdc02e80410055)) (q (w 0xde00880268057 0xb4c14ac1f903b1 0x5ee119817a8533 0x9fa11fc235047d) (w 0x51c128429b84e6 0x9e613c8276853b 0x2ec079410d821a 0x2b412040bb817a)))) (q (q (q (w 0x8fe08d823e81e7 0x3ca11bc237043d 0x82c12640f38162 0x4ee143813a8417) (w 0xb6a143c2070499 0x1241824321838e 0x5b60b682cc860b 0x31a191c08b013d)) (q (w 0x104002429b8536 0x79c07381e88083 0x58c0ab40e78486 0x7e412041e183c2) (w 0x95411841e78242 0x48c07981508483 0xc96019817081e7 0xad202bc07d00ad))) (q (q (w 0x1841504327844a 0xcae0b882cc8653 0x87a196c03f059d 0xcc6119832f81aa) (w 0x7fc10381dd05a9 0x87c11982db049a 0xcb2199c29905ae 0x1fc19443358312)) (q (w 0xce6119821e866f 0x89c166831d0651 0x3540ca83330677 0xcec14c4195857a) (w 0xb6c0ca825905ae 0xaf406a821f0466 0xb340188328832b 0x6560ca82b50456)))))) (q (q (q (q (q (w 0x3cc0a68135001d 0x6740928067047e 0xcdc030823f8542 0x16415e819505a2) (w 0x19c079800e832b 0x3e0ce807f024a 0xb3203fc16905ad 0x8a415a40f38456)) (q (w 0xcde11382cc8653 0x8a415a833b864a 0xcfe04281ce867b 0x19418b80d3006d) (w 0xcf4169829505ae 0xb4412c80f4806f 0x4d409b800f05b6 0x4940848115029a))) (q (q (w 0xdc150806300fa 0xa5416b80590006 0xaf40ca833d05a6 0xb3419a8182801f) (w 0x1740de82a10062 0xa6014803f059e 0xb44040805d047d 0x16400780050052)) (q (w 0xc4166400f857a 0x63418340298312 0x17613182d0806f 0x4840a64063859a) (w 0x70412482da80cb 0x6341964109835a 0x6040058182832b 0x17211fc18b0017)))) (q (q (q (w 0x8fc166800b031a 0x6b41248320847f 0xbfa11fc23f060f 0x8fc15e433d826e) (w 0x6340c2423f801e 0x260a981eb0012 0xcb20c2c08503a1 0xcf211fc2bd047e)) (q (w 0x34c10d432d8466 0x7740b481ff05ae 0xd0601f82bc867b 0x19c0d880af051d) (w 0x67409281510396 0x11c00c8079062e 0x4c409b81350642 0x19e04082cf025e))) (q (q (w 0x9cc13f8169018d 0x3c405d80ad01b2 0x164033814f029a 0x20415e8341001e) (w 0x724121825e80b3 0x48c13a4067847e 0x87c0a68293046a 0x3ac0768097040a)) (q (w 0x54c16a81df03ba 0xf4033818702d2 0xd0416780590102 0x97a02cc2bd001e) (w 0x72411f8059038e 0xcca02cc341059e 0x89c15a80d5060e 0xb3c13182cd0456))))) (q (q (q (q (w 0x16615e8059007e 0x19e0de81890015 0x9400a80c9014d 0x25e04280190042) (w 0xb3401882a100be 0x3c01f82cf00ce 0x3e02c82d1057a 0x1660cc81a902d9)) (q (w 0xac04b80110009 0x214036806b0256 0xaf4007803f059e 0xb401d832a801f) (w 0xb3419282b5001e 0x3e02c82bd066a 0xa8419a80290325 0x3e15e822d001e))) (q (q (w 0x732014c0850541 0xa0c0b5402d8376 0x2cc04781c904d2 0x8a416981db03b2) (w 0xa6201dc21101ba 0xee01d82d70452 0xec16683250569 0x3c08481ce80b3)) (q (w 0x21402c81a9057a 0x6fc0db815a801f 0x17e094830080b3 0xaf406a800f0542) (w 0xa82007c03b056a 0xb6a01dc1ab063a 0xb32033c2570662 0x73201dc1a70076)))) (q (q (q (w 0x354033803b0212 0xc9c15e800f05b2 0xb3201dc00f05b2 0x3c16c8223061a) (w 0x73411282b50332 0x3c16c803b00b2 0xec03383268077 0xee00782d9057a)) (q (w 0xaf202cc20103b9 0x3c16c803b032a 0x5e00b8026801f 0x3cc01dc00f00b9) (w 0xee01d833680bb 0x38409a808d0535 0x48411a814d02a2 0xb4c15e80d50422))) (q (q (w 0xb4419780810076 0xaf402e82b5001e 0x3e00782d100fe 0x81201dc1570301) (w 0x4840bd405d817e 0x1ae04e80fe80cf 0x85404f81ef05ad 0x1b6007809d018a)) (q (w 0x54406f8239043d 0x764029808b00da 0x532047c17903b6 0x38c10f804f021e) (w 0x9ac13a811901ae 0x76c05f808d0132 0x23c16a81df03ba 0x3a40bc833b05a6))))))) (q (q (q (q (q (q (w 0xb6a046c2cf001e 0x6b400782450636 0x42c13c408f83fe 0x3c074810d029a) (w 0x36c1378098812f 0x3c07480970146 0x23c10f8053017e 0x5e40bb81dd03be)) (q (w 0x3fa029c08d059e 0x3c04682b50206 0xb54007809d007a 0x14e167817900a6) (w 0xb4c0ed80d30645 0x3c0f7809d044e 0x7dc12f8218811b 0x23e16b822d03b2))) (q (q (w 0xb4c0f9825f0679 0xa5c1028243011e 0x7fc05f809904e2 0xb540ee81df01a6) (w 0xb440b482d7011a 0x8b400780e90312 0xc94194405380a6 0x23e02982cd011b)) (q (w 0x2fc11b8055012d 0x7640ed81dd0166 0xc9404782d303be 0x14c166817102da) (w 0x1540368150811f 0x76c0ec808b0476 0x14c166817102da 0xb4a036c08f05aa)))) (q (q (q (w 0xc9415a806d0452 0x45a029c053059a 0x2fc04c406d8282 0x832045c1dd03be) (w 0x532047c0c302ce 0x93a04bc07d024a 0x964128409f840e 0x7a40b181548147)) (q (w 0x7b410380e6815b 0x30e0408150815f 0x74a064c25903a5 0x9b404c40d58356) (w 0xbc151409984ee 0x29409d40db8066 0x37e11982fe814b 0x39e09780c5029d))) (q (q (w 0xea075c10301f5 0xf4080403b8016 0x51c07a403d825e 0x3c6024818681db) (w 0x37a079c2330479 0x1c0ab40df825e 0x6f40c481ce800f 0x2fc13040f58352)) (q (w 0x42e04080648213 0x9ea086c04903c5 0xa42087c1390266 0x52418840398072) (w 0x524053411784a2 0x4c601982b28257 0xae2070c21d01c1 0x4f405340338066))))) (q (q (q (q (w 0x58c12641338286 0x4ee0558150826b 0x5c4028c05102f1 0x91c109814a827b) (w 0x48411e81fb021e 0x1d4053410f8466 0x2b40f541438266 0x340f540ad83e2)) (q (w 0x29a0a7c1f1015a 0xc7a036c12d00da 0x55e09081538632 0x53a022c0450159) (w 0x37c07e40ad813a 0x1e4047825281bf 0x23e090828a80f3 0x11203ac14100e9))) (q (q (w 0x4140564045813a 0x53e11082f0815b 0x1aa057c0af0595 0x7c0534167820a) (w 0x5ae09b814c803f 0x3d2095c1410255 0x7940a140f5810a 0x88c17341438266)) (q (w 0x86038802082db 0x532038c223057d 0x47c03e8057007a 0x440428020807b) (w 0x8606b80e28023 0x39202bc0e9001d 0xf2074c11d0276 0x9cc133403d805e)))) (q (q (q (w 0x39405e80d70122 0x5440a680e301d2 0x24603e811f005e 0x782071c09d01d5) (w 0x8c412681810016 0x2e0c681bb04ae 0x552074c1f50481 0x3fc104817f001a)) (q (w 0x712006c1e903d6 0x95c07640eb834a 0x3a40b482e281db 0x5d40c882df020a) (w 0x16417140e981da 0x4ca076c2e100b3 0x25407d80a1019e 0xb8408280ed03be))) (q (q (w 0x2540fa8058812b 0x2b407482e705c2 0x4bc085405982ea 0x2860248142812b) (w 0x542074c259050d 0x732058c0b50162 0x4940b540b584b6 0x3de07b818281db)) (q (w 0x3208fc04900d5 0x20c050413b813a 0x10e02180fe8143 0x83a00cc0190045) (w 0x1240c140238182 0x77c02e81dc8183 0x32604480c880bb 0x3a2086c1bd0219)))))) (q (q (q (q (q (w 0x68c0cb40e98382 0x57c0fe406180c2 0x42414b40b98172 0x50e042816e8213) (w 0x73a0afc08503a9 0x3420b5c1bd010e 0x6a419f40d1802a 0x1e0b2800682df)) (q (w 0x182029c05305b1 0x6741814061836e 0x7f202fc05f0252 0x4f4173412982ba) (w 0x4f4151415d85de 0x2cc0724165854a 0xb8a059c12701e6 0x40aa40e5862a))) (q (q (w 0x5fc125823081e7 0x1ac0b180450046 0x7c407d828903d2 0x5ca011c09d020a) (w 0x1c2035c0710262 0x1ae112806b0336 0xb02038c0230586 0x634093c2bf027a)) (q (w 0x5560118071031e 0x95c15a80670595 0xb140f88231044a 0x2240eb40678442) (w 0xc3401a8199053e 0xad4111822f057e 0x5540388067020e 0x392011c023058e)))) (q (q (q (w 0xc9416f40358446 0xb72033c3270446 0x124079405980b2 0x3e40f481eb0412) (w 0x2b2038c02303da 0x8c038817d031a 0x6640c2829e80e3 0x6f4090830b01de)) (q (w 0xad40268131031a 0x8cc03882bf044a 0xc011825b0446 0x2bc01140018002) (w 0x340be40018002 0x8c0f68105013a 0x4f415f40018002 0x102001c2c10446))) (q (q (w 0x7b400080030012 0x112000c0670046 0x4082817d031a 0x59c000c0670046) (w 0x88c01b81268007 0x600180670002 0x4ec118400380d6 0x8c0f68003020a)) (q (w 0x12404a81008013 0x89418782b4801b 0x88c02c40378002 0x41408f80030083) (w 0x5b2001c0370006 0x89415a8001062a 0x8c00482550006 0xe11582b48003))))) (q (q (q (q (w 0x2600d814900ed 0x24034801500d9 0x8e09282a48037 0x1940cc807b03a1) (w 0xde090813704fa 0xea000c0570001 0x1160dd8181026a 0x2d2003c007056d)) (q (w 0x71c08b404d8372 0x196090830a80b3 0x54418f80ab01c1 0xad2033c11d0162) (w 0x40c15a40698126 0x1b609682b480d7 0xad2015c02b0569 0x37401940398072))) (q (q (w 0x1c607182b48067 0xb8200dc01b0569 0xbaa03bc2e50002 0x1b2049c17b044e) (w 0x322004c01b0012 0x35200dc1b50346 0x6ec0ea406d810a 0xee0d9803a812b)) (q (w 0xea010c1190041 0x4e415d403b831a 0x56401d40ab8406 0x6ec07b403b8002) (w 0x86a005c18d0016 0x1c2056c24f01ce 0x1f41574071828e 0x21e043816080fb)))) (q (q (q (w 0x112004c0830011 0x9a022c18904b2 0x4e0098027819a 0x29e06780cb014d) (w 0xc9c12481ad006d 0x13201bc18d04b6 0x6f416e404d831a 0x2c611382f8815f)) (q (w 0x77c0ee810900b9 0xb0c0b482c680bb 0x26c02580fe816b 0x1ac182404b80d6) (w 0x326066812a8137 0x7a03cc1bb00f1 0x6600c8025002a 0x11c00280110011))) (q (q (w 0x62008c02b0376 0x11c03a80790192 0x7e0dd80390112 0x4ac03980cd056d) (w 0x224004801100f2 0x1e2004c01f0376 0xe4008401f808e 0x460428079003e)) (q (w 0x31400c80130009 0x4bc09581410296 0xa84042802b0022 0x2414f40118062) (w 0x4402b81250136 0xbaa004c32500c6 0x4f417682950652 0x2616683250012)))))))) (q (q (q (q (q (q (w 0x344008c01d02b5 0x164042806d0036 0x6ec12c8031053e 0x660dd80a28027) (w 0x26c03180130011 0x3640884013864a 0x99413a805b046a 0x5c200dc0c70502)) (q (w 0x52c00d80bb009e 0x84400c812f029a 0x4c01880590152 0x4e004806304b2) (w 0x1b4030820b02b5 0xba200cc1bb04b2 0x48c08d801900ba 0x2410882430026))) (q (q (w 0x9640af401380c6 0xc40b240198382 0x8b400981930032 0x26166800900c6) (w 0x512009c031054d 0xb1200cc1650046 0x6ec143401b852a 0x98c009401d84b2)) (q (w 0x3ec002813f00d2 0x1ac04e80430096 0x4e1928009016a 0x81c0f7828d001d) (w 0x9a009c0090026 0x4a00ac083002a 0x1c4093401380ae 0x15c0098009064a)))) (q (q (q (w 0xaa414a82ac8027 0x1409f80690062 0x274021804b01f6 0xc94046800f00d6) (w 0x7e09e82cf0012 0x2b403d806f0031 0x96410b81f7027a 0x27c05c81150226)) (q (w 0x2dc10b80a70252 0x96400e83290436 0x2400f820703de 0x261668013064a) (w 0x8b402480530305 0x740224013801e 0x1e00380f08033 0x92009c1c70025))) (q (q (w 0xc9416640118022 0x20c00b8010803b 0x3200bc0d30023 0x66c166400d813a) (w 0xa7200fc2d90446 0x56a011c1c704aa 0x13412d803b0286 0x9611182df031a)) (q (w 0x9e15f80af0181 0xe60c68175065a 0xb9c016c2570059 0xb8c16f818d0072) (w 0x664012822300ee 0x1c0504025803e 0x34c00b80830386 0xb0a003c2f30002))))) (q (q (q (q (w 0x1e0198007011e 0x940038295029d 0x6f40e74007803e 0xb200bc085031a) (w 0x5c0034025831a 0xa2c01340078332 0x36c0c6812102ea 0xa9a00bc22305be)) (q (w 0xdc14f4027833e 0x7d412d8231020a 0x940cf82b1031a 0x12406f402d8332) (w 0xab4196829f020a 0x67c15582b1005a 0x66400b8027004a 0x60038001003e))) (q (q (w 0xb92003c10d0591 0x400f82f501ea 0x6f400a80a0802f 0x5418982c8802b) (w 0x400b801f05ea 0x6240cf82e4802b 0x7c0b582f4802f 0xabc00b80010332)) (q (w 0x400f82f5002a 0xbd40b482fa8003 0xbd402f82ae802b 0x7e0008308802f) (w 0xbf406980eb0021 0xc541724011803e 0x5400b82f50022 0x5e18682e4802b)))) (q (q (q (w 0x5c11381e705ed 0x1a00fc00105f6 0xabc03e801501da 0x1c00c82fc800f) (w 0x7c0008017002a 0x1c0088016800f 0x392003c001003e 0x46003818b02d2)) (q (w 0x4400ac30d05bd 0x1c0c6818b0002 0x5e11180068023 0x6600381690069) (w 0x48413e830d05cd 0x25200fc0170002 0x6c04780db010a 0x6ec12b82510016))) (q (q (w 0xb8a005c221002a 0x5c00f800b061a 0x6400880070002 0x7c011800e8003) (w 0x3a000c0070002 0xc9416c80010082 0x1e03f82d08003 0x4116825d010d)) (q (w 0x484049400b8312 0x1c00e800b05de 0x400982ce8017 0xa140d0400b8016) (w 0x572008c13d021e 0x7e404880110162 0x5d40e4815700ca 0x2c028800b000e)))))) (q (q (q (q (w 0x54c0fc80908023 0x5609082a1005e 0x14c0bb81ad02dd 0x2c003822d002a) (w 0xb5c00080110012 0xb5400682ce800f 0x72004c00f05a2 0x2400782cf021a)) (q (w 0x2e0d782d08013 0x6b401e8029039d 0xb540298177013a 0x664116800b001e) (w 0x24000812104fa 0x3600982da8017 0x2f405280510041 0x15c08580c300ce))) (q (q (w 0xb0a008c1210102 0x81c008803f051a 0x1c16a81ef05b6 0xb6a004c0090016) (w 0x2416a80e90016 0x9b40454009800e 0x23c01080b304ee 0x19c04c400b8156)) (q (w 0xcbc0ef805501ae 0x2ac119800b0672 0x34167400b8012 0x812000c0010016) (w 0x9c404c82970166 0x77c0458021017e 0x401f805103ba 0x600480070422)))) (q (q (w 0x4bc04b40038006 0x260008068800f 0x1aa005c0010055 0x4025400d8002) (w 0x4600182cc8003 0x3f400280090265 0x400680490016 0x1600182be8003)) (q (w 0x407e80070545 0x1400680030092 0x3c00082a08007 0xb3c02b80030062) (w 0x409e80108003 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2670125 : (runProg 5 (evenMask 217) (s2670125,get4 s2670125 0) p2670125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h28 h32 h33 h36 h44 h52 h58 h59 h62 h64 h79 h100 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u39 := (R u37 (R u33 Z1878 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u40 := (R (R (R (R u36 (R (R Z1839 u34 34) u35 35) 36) u44 44) u52 52) u164 164)
  have u4 := (R (R (R (R u36 (R (R Z1842 u34 34) u35 35) 36) u44 44) u52 52) u164 164)
  have u104 := (R u40 Z2011 40)
  have u68 := (R u4 Z141 4)
  have u8 := (R u36 (R u12 (R u4 Z159 4) 12) 36)
  have u20 := (R u36 (R u12 (R u4 Z161 4) 12) 36)
  have u72 := (R u33 (R Z3904 u8 8) 33)
  have u84 := (R u33 (R Z4020 u20 20) 33)
  have good : Claims4 f s2670125 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z2811,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 (R u12 Z796 12) 32),Z3546,(R u32 (R u12 Z796 12) 32),(R u32 (R u12 Z796 12) 32)⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u104 104),(R u122 (R u121 Z2974 121) 122),(R (R u72 (R Z401 u68 68) 72) u104 104),(R (R u72 (R Z401 u68 68) 72) u104 104)⟩,⟨(R u84 (R Z1040 u68 68) 84),(R u33 Z3947 33),(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,(R u62 (R u32 Z1513 32) 62),(R (R Z2351 u38 38) u45 45)⟩,⟨⟨(R u79 Z551 79),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u85 Z1170 85),Z4055,(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R u79 Z1595 79),(R u79 Z2418 79)⟩,⟨⟨(R u79 Z648 79),Z3328,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z4117,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,(R u101 Z1995 101),Z2626⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2838,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u72 Z818 72),Z3613,(R u72 Z818 72),(R u72 Z818 72)⟩,Z1447,Z2250⟩,⟨⟨(R u65 Z443 65),(R u122 (R u121 Z2981 121) 122),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1076,Z3953,Z1076,Z1076⟩,(R u62 Z1519 62),Z2368⟩,⟨⟨(R u79 Z557 79),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u84 (R u72 Z1214 72) 84),Z4062,(R u84 (R u72 Z1214 72) 84),(R u84 (R u72 Z1214 72) 84)⟩,(R u79 Z1599 79),Z2435⟩,⟨⟨Z718,Z3495,Z718,Z718⟩,⟨Z1341,Z4124,Z1341,Z1341⟩,(R u40 (R u36 Z2028 36) 40),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u72 Z284 72),Z2859,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R (R Z906 u2 2) u17 17) u20 20),Z3756,(R (R (R Z906 u2 2) u17 17) u20 20),(R (R (R Z906 u2 2) u17 17) u20 20)⟩,(R Z1470 u157 157),(R (R Z2271 u76 76) u100 100)⟩,⟨⟨(R u12 Z472 12),(R Z3103 u123 123),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u21 Z1080 21),Z3960,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u32 Z1554 32),(R (R (R Z2408 u15 15) u39 39) u45 45)⟩,⟨⟨(R u12 (R u4 Z567 4) 12),(R (R Z3260 u123 123) u125 125),(R u12 (R u4 Z567 4) 12),(R u12 (R u4 Z567 4) 12)⟩,⟨(R u72 Z1224 72),(R u33 Z4085 33),(R u72 Z1224 72),(R u72 Z1224 72)⟩,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2484⟩,⟨⟨(R u79 Z761 79),Z3506,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z4133,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),(R u84 Z2682 84)⟩⟩,⟨⟨⟨(R u79 (R u72 Z331 72) 79),(R Z2909 u104 104),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R (R (R Z957 u3 3) u17 17) u20 20),Z3854,(R (R (R Z957 u3 3) u17 17) u20 20),(R (R (R Z957 u3 3) u17 17) u20 20)⟩,(R u32 Z1501 32),Z2329⟩,⟨⟨Z502,(R u62 Z3167 62),Z502,Z502⟩,⟨(R u85 Z1112 85),Z4041,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u32 Z1562 32),Z2413⟩,⟨⟨Z618,Z3298,Z618,Z618⟩,⟨(R u57 Z1248 57),(R u33 Z4097 33),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u101 Z1895 101),(R (R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨(R u79 Z775 79),Z3522,(R u79 Z775 79),(R u79 Z775 79)⟩,⟨Z1375,Z4147,Z1375,Z1375⟩,(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171),(R u62 Z2764 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 (R u72 Z805 72) 79),Z3557,(R u79 (R u72 Z805 72) 79),(R u79 (R u72 Z805 72) 79)⟩,(R u84 Z1422 84),(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R (R u72 Z403 72) u104 104),(R u122 (R u121 Z2975 121) 122),(R (R u72 Z403 72) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨(R u21 Z1046 21),Z3950,(R u21 Z1046 21),(R u21 Z1046 21)⟩,(R u62 (R u32 Z1515 32) 62),Z2359⟩,⟨⟨Z554,Z3211,Z554,Z554⟩,⟨(R u85 Z1171 85),Z4056,(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R u79 Z1596 79),(R u79 Z2421 79)⟩,⟨⟨(R Z669 u69 69),Z3372,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z4120,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,(R u101 Z1996 101),Z2630⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2840,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z883,Z3694,Z883,Z883⟩,(R u21 Z1452 21),Z2252⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R u122 (R u121 Z2982 121) 122),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R u21 Z1077 21),Z3954,(R u21 Z1077 21),(R u21 Z1077 21)⟩,Z1532,Z2370⟩,⟨⟨Z558,Z3246,Z558,Z558⟩,⟨(R u84 Z1215 84),Z4064,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z719,Z3500,Z719,Z719⟩,⟨Z1355,Z4125,Z1355,Z1355⟩,(R u40 (R (R (R Z2035 u8 8) u38 38) u39 39) 40),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u72 Z285 72),Z2863,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z926,Z3820,Z926,Z926⟩,(R u85 Z1475 85),(R (R Z2273 u76 76) u100 100)⟩,⟨⟨(R u12 Z475 12),(R u62 (R u57 Z3106 57) 62),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u21 Z1083 21),Z4034,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u32 Z1557 32),Z2409⟩,⟨⟨(R u12 (R u4 Z570 4) 12),(R (R Z3263 u123 123) u125 125),(R u12 (R u4 Z570 4) 12),(R u12 (R u4 Z570 4) 12)⟩,⟨(R u84 (R u72 Z1227 72) 84),(R u33 Z4087 33),(R u84 (R u72 Z1227 72) 84),(R u84 (R u72 Z1227 72) 84)⟩,Z1811,(R Z2485 u104 104)⟩,⟨⟨(R u79 Z764 79),Z3517,(R u79 Z764 79),(R u79 Z764 79)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z4137,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170),(R u84 Z2686 84)⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),(R Z2910 u104 104),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u84 Z970 84),Z3866,(R u84 Z970 84),(R u84 Z970 84)⟩,(R u62 (R u32 Z1504 32) 62),(R u62 Z2341 62)⟩,⟨⟨Z504,(R u62 Z3178 62),Z504,Z504⟩,⟨(R u21 Z1130 21),Z4049,(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R Z1579 u15 15),Z2414⟩,⟨⟨(R (R (R (R Z640 u5 5) u9 9) u15 15) u45 45),Z3307,(R (R (R (R Z640 u5 5) u9 9) u15 15) u45 45),(R (R (R (R Z640 u5 5) u9 9) u15 15) u45 45)⟩,⟨(R (R Z1256 u9 9) u17 17),(R u33 Z4101 33),(R (R Z1256 u9 9) u17 17),(R (R Z1256 u9 9) u17 17)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R (R (R Z2565 u34 34) u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z777,Z3524,Z777,Z777⟩,⟨(R (R Z1389 u89 89) u123 123),Z4162,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,(R (R (R (R Z2195 u35 35) u44 44) u59 59) u171 171),(R u62 Z2768 62)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z2830 u39 39) u53 53),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 Z807 79),Z3559,(R u79 Z807 79),(R u79 Z807 79)⟩,(R u84 Z1429 84),(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u104 104),(R u122 (R u121 Z2976 121) 122),(R (R u72 (R Z404 u68 68) 72) u104 104),(R (R u72 (R Z404 u68 68) 72) u104 104)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3951,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,(R u62 (R u32 Z1516 32) 62),Z2362⟩,⟨⟨(R u79 Z555 79),Z3225,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1182,Z4057,Z1182,Z1182⟩,Z1597,(R u79 Z2424 79)⟩,⟨⟨Z671,Z3443,Z671,Z671⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z4121,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,(R u101 Z1997 101),Z2639⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2855 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z901,Z3747,Z901,Z901⟩,(R u21 Z1458 21),Z2255⟩,⟨⟨Z459,Z3052,Z459,Z459⟩,⟨(R u21 Z1078 21),Z3957,(R u21 Z1078 21),(R u21 Z1078 21)⟩,Z1543,Z2382⟩,⟨⟨(R Z562 u76 76),(R (R Z3258 u123 123) u125 125),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 (R u72 Z1220 72) 84),(R u33 Z4081 33),(R u84 (R u72 Z1220 72) 84),(R u84 (R u72 Z1220 72) 84)⟩,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2482 u104 104)⟩,⟨⟨Z720,Z3501,Z720,Z720⟩,⟨Z1358,Z4129,Z1358,Z1358⟩,(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),Z2678⟩⟩,⟨⟨⟨(R u72 Z287 72),(R u40 Z2875 40),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z936,Z3823,Z936,Z936⟩,(R u85 Z1487 85),(R u101 Z2317 101)⟩,⟨⟨Z478,(R u62 (R u57 Z3112 57) 62),Z478,Z478⟩,⟨(R u21 Z1085 21),(R u33 Z4036 33),(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u32 Z1558 32),Z2411⟩,⟨⟨(R u12 (R u4 Z576 4) 12),Z3295,(R u12 (R u4 Z576 4) 12),(R u12 (R u4 Z576 4) 12)⟩,⟨(R u57 Z1239 57),(R u33 Z4089 33),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z1813 u97 97) u100 100),(R Z2486 u104 104)⟩,⟨⟨(R u79 Z773 79),Z3519,(R u79 Z773 79),(R u79 Z773 79)⟩,⟨Z1372,Z4138,Z1372,Z1372⟩,Z2170,(R u84 Z2691 84)⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),(R u57 Z2925 57),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u84 Z971 84),Z3868,(R u84 Z971 84),(R u84 Z971 84)⟩,(R u32 Z1511 32),(R u62 Z2345 62)⟩,⟨⟨Z512,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z512,Z512⟩,⟨(R u21 Z1131 21),(R u33 Z4051 33),(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u79 Z1591 79),(R u79 Z2415 79)⟩,⟨⟨(R u79 Z645 79),(R (R Z3312 u96 96) u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1288,Z4114,Z1288,Z1288⟩,(R u101 Z1939 101),(R (R (R (R (R Z2615 u35 35) u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R u32 (R u12 Z789 12) 32),Z3525,(R u32 (R u12 Z789 12) 32),(R u32 (R u12 Z789 12) 32)⟩,⟨(R (R Z1390 u89 89) u123 123),Z4166,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,Z2201,(R (R Z2804 u117 117) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z2837,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u79 (R u72 Z812 72) 79),Z3610,(R u79 (R u72 Z812 72) 79),(R u79 (R u72 Z812 72) 79)⟩,(R u84 Z1435 84),(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u104 104),(R u122 (R u121 Z2980 121) 122),(R (R u72 (R Z405 u68 68) 72) u104 104),(R (R u72 (R Z405 u68 68) 72) u104 104)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3952,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,(R u62 Z1518 62),Z2366⟩,⟨⟨(R u79 Z556 79),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1205 u8 8) u20 20),Z4061,(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,(R u79 Z1598 79),(R u79 Z2427 79)⟩,⟨⟨(R Z695 u142 142),Z3488,(R Z695 u142 142),(R Z695 u142 142)⟩,⟨(R Z1335 u89 89),Z4123,(R Z1335 u89 89),(R Z1335 u89 89)⟩,(R u101 Z2000 101),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R Z2856 u117 117),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R (R (R Z904 u2 2) u17 17) u20 20),Z3752,(R (R (R Z904 u2 2) u17 17) u20 20),(R (R (R Z904 u2 2) u17 17) u20 20)⟩,(R u21 Z1462 21),Z2261⟩,⟨⟨(R u12 Z471 12),(R u122 Z3091 122),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u21 Z1079 21),Z3958,(R u21 Z1079 21),(R u21 Z1079 21)⟩,Z1553,Z2388⟩,⟨⟨(R u12 Z566 12),(R (R Z3259 u123 123) u125 125),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u84 Z1221 84),(R u33 Z4083 33),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2483 u104 104)⟩,⟨⟨Z721,Z3503,Z721,Z721⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z4132,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u84 Z2680 84)⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z2906 u104 104),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z954,Z3825,Z954,Z954⟩,(R (R Z1496 u89 89) u125 125),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z491,(R u62 Z3166 62),Z491,Z491⟩,⟨(R u85 Z1106 85),Z4039,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u32 Z1560 32),(R u79 Z2412 79)⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z3296,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u57 Z1242 57),(R u33 Z4095 33),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z1814 u97 97) u100 100),(R Z2487 u104 104)⟩,⟨⟨(R u79 Z774 79),Z3521,(R u79 Z774 79),(R u79 Z774 79)⟩,⟨Z1373,Z4145,Z1373,Z1373⟩,(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171),Z2753⟩⟩,⟨⟨⟨(R u79 Z343 79),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u84 (R Z1038 u68 68) 84),Z3945,(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,(R u32 Z1512 32),(R u62 Z2348 62)⟩,⟨⟨(R u12 Z522 12),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u21 Z1142 21),Z4054,(R u21 Z1142 21),(R u21 Z1142 21)⟩,Z1592,(R u79 Z2417 79)⟩,⟨⟨(R u79 Z647 79),(R (R Z3313 u96 96) u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1293,Z4115,Z1293,Z1293⟩,(R u101 Z1941 101),(R (R (R (R (R Z2618 u35 35) u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R u32 Z793 32),Z3545,(R u32 Z793 32),(R u32 Z793 32)⟩,(R (R Z1391 u89 89) u123 123),Z2205,Z2806⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2670125 ok2670125)
