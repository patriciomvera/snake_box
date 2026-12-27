import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2753630 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657945423896) (lf 57349) (lf 57349)) (lf 1384489) (lf 118211393151111) (lf 68726792429613)) (node (node (lf 6198790635083801870468) (lf 126456722931776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8781505959783715618958) (lf 15101206735) (lf 16712114405)) (node (lf 47832447000599) (lf 1107989974220062870) (lf 14564384981) (lf 1148555360443678910)) (node (lf 35736342700049) (lf 69823216672815) (lf 1008928926708973774) (lf 3195205))) (node (node (node (lf 10000375941) (lf 126454307012636) (lf 10000375941) (lf 10000375941)) (lf 792726454291169416) (lf 118761216049288) (lf 69826438291503)) (node (node (lf 113259362508934) (lf 139652339056726) (lf 113259362508934) (lf 113259362508934)) (lf 11879686313) (lf 5839167571) (lf 17114783927)) (node (lf 18143619768329) (lf 35738222026805) (lf 6376087635) (lf 3211529)) (node (lf 1008911880453062800) (lf 1144019321196298414) (lf 1013431976714764448) (lf 3244369))) (node (node (node (lf 13355786375) (lf 100066832859176) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 14832771277) (lf 16040730801)) (node (lf 369322658980085779) (lf 12550840499) (lf 696388) (lf 17114833147)) (node (lf 972861642219094152) (lf 95507501207548606221221916) (lf 139103053766813) (lf 3326245)) (node (lf 125906229469349) (lf 106115624304800) (lf 468429893160960036) (lf 3178861))) (node (node (node (lf 9740061023700435124228) (lf 136351522422836) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228259887) (lf 7449731087) (lf 2056437)) (node (lf 117108525703317) (lf 9002857884217955877012) (lf 52232641470535) (lf 139104127525053)) (node (lf 17594132414476) (lf 103915996946589) (lf 53332690034775) (lf 3309873)) (node (lf 56628540137479) (lf 117111747289221) (lf 468430992672604198) (lf 100065222246416)))) (node (node (node (node (lf 1106053) (lf 136349643374616) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 14564253893) (lf 1639378441399271468)) (node (node (lf 86321394720901) (lf 117661971955796) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622097) (lf 123709085573265) (lf 16980549845)) (node (lf 10256777044238822162438) (lf 4094124083) (lf 123709622509721) (lf 9408965512754617893054)) (node (lf 88521223381137) (lf 11732696719620923932718) (lf 1144036915530088654) (lf 3162439))) (node (node (node (lf 13221798021) (lf 1376296) (lf 13221798021) (lf 13221798021)) (lf 96768366002312) (lf 181425459019852) (lf 17114718439)) (node (node (lf 114910844559501) (lf 138553498501216) (lf 114910844559501) (lf 114910844559501)) (lf 106114751733905) (lf 5839151123) (lf 2039929)) (node (lf 17593863946248) (lf 68723570860085) (lf 16846135515) (lf 3162383)) (node (lf 29139809902597) (lf 35738356162593) (lf 1859683) (lf 3162451))) (node (node (node (lf 11208417415) (lf 123156577386536) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 13758931085) (lf 130857723101360)) (node (lf 14161191059) (lf 12550824083) (lf 121510330785941) (lf 17114816699)) (node (lf 1270064574820999186) (lf 106115557187765) (lf 139103322218701) (lf 3260711)) (node (lf 125906229436549) (lf 1613893) (lf 1099008066820260004) (lf 3162479))) (node (node (node (lf 10268778631) (lf 116560447045686) (lf 10268778631) (lf 10268778631)) (lf 7449468967) (lf 16040730831) (lf 2056439)) (node (lf 99516339626117) (lf 30239992635415) (lf 51682885648406) (lf 1139548160517701820)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 69825498701903) (lf 3195197)) (node (lf 100617059377319) (lf 1630279) (lf 1108016365720846534) (lf 123154966773776)))) (node (node (node (node (lf 2483101701) (lf 92369446043676) (lf 2483101701) (lf 2483101701)) (lf 468400752277372964) (lf 14564253833) (lf 16980484301)) (node (node (lf 112711552966797) (lf 136353669906516) (lf 112711552966797) (lf 112711552966797)) (lf 11215908654132681342992) (lf 14027432081) (lf 16443416757)) (node (lf 118207768879239) (lf 12819341499) (lf 15101272277) (lf 3227907)) (node (lf 123705863938193) (lf 140200686117051) (lf 53332622835744) (lf 3342663))) (node (node (node (lf 2617319431) (lf 1736788) (lf 2617319431) (lf 2617319431)) (lf 483375) (lf 14631420108) (lf 17114718383)) (node (node (lf 7674638247921714299016) (lf 138553766936676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1466419) (lf 14295916691) (lf 16712122584)) (node (lf 88520954929289) (lf 68723839311925) (lf 14967070875) (lf 3293463)) (node (lf 55528894341157) (lf 35738289045536) (lf 15436906723) (lf 3162463))) (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 1695823) (lf 1007715)) (node (lf 86321931657363) (lf 4026966066) (lf 134704470204565) (lf 68727732019261)) (node (lf 120407060603027) (lf 139100906021045) (lf 121510330736797) (lf 3195179)) (node (lf 1368103) (lf 1459221259950268420) (lf 1099008066820014244) (lf 3309935))) (node (node (node (lf 9731907717) (lf 126456051843126) (lf 9731907717) (lf 9731907717)) (lf 11879702695) (lf 16040845519) (lf 2056419)) (node (lf 6641530511650192507012) (lf 30239925518358) (lf 135804653068439) (lf 69827243532351)) (node (lf 8117414157133615890572) (lf 9298023808193998979228) (lf 12913288357382577635406) (lf 3326269)) (node (lf 127005875314855) (lf 1468229558850871302) (lf 1108016365720617126) (lf 139647641436176)))) (node (node (node (node (lf 306264566675865605) (lf 116558702215196) (lf 306264566675865605) (lf 306264566675865605)) (lf 97318121824421) (lf 972891882010476680) (lf 139104127590573)) (node (node (lf 1216014781417381894) (lf 125358687682646) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 12953460911) (lf 15101206673) (lf 16712130775)) (node (lf 819738705199775878) (lf 12819325083) (lf 16711950553) (lf 3318163)) (node (lf 123708011454617) (lf 140200551866551) (lf 123710025212065) (lf 3293515))) (node (node (node (lf 4765048839) (lf 1884262) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 5436448781) (lf 140203773255855)) (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 1744981) (lf 8389615707)) (node (lf 119307817394325) (lf 33538661785629) (lf 139103322218715) (lf 3277083)) (node (lf 99517413531813) (lf 106115691323553) (lf 59930430971973) (lf 3318163))) (node (node (node (lf 13745036271621) (lf 117659824472116) (lf 13745036271621) (lf 13745036271621)) (lf 15906218125) (lf 6375989319) (lf 811059)) (node (lf 117108525670547) (lf 846776247694688404) (lf 9002984002601856041108) (lf 8389492796)) (node (lf 119859250954395) (lf 139101174472885) (lf 8265136760400524181660) (lf 3326251)) (node (lf 56628540153895) (lf 15369674949) (lf 56631493189671) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 116561118134336) (lf 92919001391241) (lf 92919001391241)) (lf 11745419407) (lf 53331750412305) (lf 1859763)) (node (lf 30238247673875) (lf 855784546461073558) (lf 9076770979996205891734) (lf 69827176415294)) (node (lf 53328528777241) (lf 35738356211759) (lf 140202833862871) (lf 3309887)) (node (lf 819750800968704134) (lf 15503909063) (lf 66527500754985) (lf 98966247473176))))) (node (node (node (node (node (lf 155653) (lf 123155503644696) (lf 155653) (lf 155653)) (lf 26940786663461) (lf 127008023044231) (lf 68726792233005)) (node (node (lf 42333143965709) (lf 136352327729216) (lf 42333143965709) (lf 42333143965709)) (lf 1450033) (lf 1712335) (lf 16712114389)) (node (lf 47832446984211) (lf 9076653868811560468630) (lf 119311441764505) (lf 1148555360443547838)) (node (lf 53328528744465) (lf 11732417495893935570990) (lf 1144037465621479638) (lf 3227973))) (node (node (node (lf 11074117765) (lf 136349911810076) (lf 11074117765) (lf 11074117765)) (lf 96768366002340) (lf 647245) (lf 1648386740300070990)) (node (node (lf 113261375774854) (lf 125359358771296) (lf 113261375774854) (lf 113261375774854)) (lf 106114751766673) (lf 6107603027) (lf 16577781975)) (node (lf 17593863946248) (lf 35738222026781) (lf 6376087579) (lf 3293449)) (node (lf 1351717) (lf 1581121) (lf 1013431976714698912) (lf 3260753))) (node (node (node (lf 10134610055) (lf 105564391079976) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 15906513101) (lf 15906513073)) (node (lf 10134659219) (lf 12148170899) (lf 121510599237843) (lf 16980599003)) (node (lf 972865490711134344) (lf 95509714830349899919622172) (lf 123709890928845) (lf 3162407)) (node (lf 125905424130181) (lf 869299194305052832) (lf 486445941139210276) (lf 3195245))) (node (node (node (lf 84122371432583) (lf 138550545711156) (lf 84122371432583) (lf 84122371432583)) (lf 7449485359) (lf 4058707078566841466894) (lf 2007267)) (node (lf 99516071190661) (lf 1098981675319459988) (lf 52232641470487) (lf 1139548161054703836)) (node (lf 121506840682651) (lf 139100905971885) (lf 69825498701915) (lf 3326257)) (node (lf 10846928735012546469894) (lf 125907840311429) (lf 495453140528185382) (lf 105562780467216)))) (node (node (node (node (lf 1204357) (lf 138548666662936) (lf 1204357) (lf 1204357)) (lf 57727649128487) (lf 13356277897) (lf 16980484325)) (node (node (lf 95117487743109) (lf 123159530176596) (lf 95117487743109) (lf 95117487743109)) (lf 35737416605737) (lf 14027448465) (lf 16980549813)) (node (lf 100615582834835) (lf 8254890043) (lf 16711885015) (lf 3162371)) (node (lf 106113677893785) (lf 11732696719620923899950) (lf 1843297) (lf 3211591))) (node (node (node (lf 7231862348606289805445) (lf 1474612) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96768365985928) (lf 1695949) (lf 16040911055)) (node (node (lf 97317584773257) (lf 139653010145376) (lf 97317584773257) (lf 97317584773257)) (lf 12953460905) (lf 12470404365078758055954) (lf 16712122612)) (node (lf 2147688456) (lf 68723570860061) (lf 14832853147) (lf 3211543)) (node (lf 55528894308389) (lf 35738221944865) (lf 6913040483) (lf 3227987))) (node (node (node (lf 13355901063) (lf 125355600674856) (lf 13355901063) (lf 13355901063)) (lf 11879686309) (lf 15906611405) (lf 130857723101360)) (node (lf 10403111059) (lf 1482805) (lf 121510599237781) (lf 16846119099)) (node (lf 1270064576834273307) (lf 106115557187741) (lf 123709890863261) (lf 3309863)) (node (lf 810742502202318980) (lf 55531042086981) (lf 1062975421309026468) (lf 3211631))) (node (node (node (lf 11342520455) (lf 117659958689846) (lf 11342520455) (lf 11342520455)) (lf 4228243471) (lf 14966972615) (lf 2023651)) (node (lf 117108525670533) (lf 34638307581975) (lf 47834259308566) (lf 9335178535360133824700)) (node (lf 8117288054694580748428) (lf 9298023808194401697948) (lf 69825364451415) (lf 3244349)) (node (lf 96218610196615) (lf 56630687948871) (lf 1108016365720846502) (lf 125353990062096)))) (node (node (node (node (lf 4630585349) (lf 98966515908636) (lf 4630585349) (lf 4630585349)) (lf 468396903785332744) (lf 14564237449) (lf 16980484269)) (node (node (lf 918820095555379332) (lf 138552693194836) (lf 918820095555379332) (lf 918820095555379332)) (lf 106114751783081) (lf 15101206733) (lf 9298276040562678857908)) (node (lf 118209782161559) (lf 12685107379) (lf 123709622493337) (lf 3252619)) (node (lf 123708011454621) (lf 106115691372719) (lf 6510329888) (lf 3162443))) (node (node (node (lf 4764803079) (lf 1753174) (lf 4764803079) (lf 4764803079)) (lf 163831125229612) (lf 1679437) (lf 16040714415)) (node (node (lf 7674638256168252850316) (lf 139653278580836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691421747) (lf 14698602707) (lf 16712106200)) (node (lf 119307817394327) (lf 35738221912093) (lf 16846119067) (lf 3326231)) (node (lf 55528894275589) (lf 35738154827808) (lf 1876069) (lf 3211615))) (node (node (node (lf 13745036271623) (lf 100067638165556) (lf 13745036271623) (lf 13745036271623)) (lf 11611185293) (lf 5436465223) (lf 1007699)) (node (lf 99516071190675) (lf 3557179428) (lf 9003002018649834406084) (lf 8389607532)) (node (lf 120409073885339) (lf 139100906021021) (lf 139103053717661) (lf 3244331)) (node (lf 30239724216359) (lf 14295867589) (lf 1892455) (lf 3342703))) (node (node (node (lf 92919001325701) (lf 136351656640566) (lf 92919001325701) (lf 92919001325701)) (lf 12819243183) (lf 14966972559) (lf 2056403)) (node (lf 7822122132367603810436) (lf 34088551759894) (lf 9076798002144061571270) (lf 69826438225983)) (node (lf 1318945) (lf 1564735) (lf 123710025195735) (lf 3162431)) (node (lf 127004935774343) (lf 14430101703) (lf 9076870067985174806694) (lf 85772107743256)))) (node (node (node (node (lf 10000343173) (lf 117658213859356) (lf 10000343173) (lf 10000343173)) (lf 92919941079177) (lf 114362498449544) (lf 1135037413527748780)) (node (node (lf 96216999387271) (lf 126458199326806) (lf 96216999387271) (lf 96216999387271)) (lf 11879702673) (lf 1712273) (lf 16712130743)) (node (lf 963853893275631750) (lf 16845889723) (lf 15101272217) (lf 3326211)) (node (lf 123708011454609) (lf 140200551833775) (lf 123710025113761) (lf 3342667))) (node (node (node (lf 9597689991) (lf 2031736) (lf 9597689991) (lf 9597689991)) (lf 12483674284) (lf 7315497029) (lf 1144045712428351662)) (node (node (lf 1812127763) (lf 138555109113976) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 5704925252) (lf 8389615675)) (node (lf 720660063086346376) (lf 68723570810925) (lf 123709890977949) (lf 3178789)) (node (lf 95119098552453) (lf 106115557105825) (lf 59930162274341) (lf 3195235))) (node (node (node (lf 22541129293829) (lf 123157382692916) (lf 22541129293829) (lf 22541129293829)) (lf 8707709976289488437388) (lf 7449731143) (lf 679987)) (node (lf 117110136283283) (lf 1098981675319574692) (lf 9003002017000365523092) (lf 139105067180221)) (node (lf 119859250946194) (lf 106115557073053) (lf 9298167940976811278492) (lf 3178801)) (node (lf 56627600613383) (lf 14295801989) (lf 61029808136231) (lf 83572547584016))) (node (node (node (lf 10268844169) (lf 117660629778496) (lf 10268844169) (lf 10268844169)) (lf 16040452263) (lf 53331750395921) (lf 1728691)) (node (lf 47830433718291) (lf 1107989974220161190) (lf 9076798002144061472918) (lf 69826371108926)) (node (lf 35736342732817) (lf 69823350956087) (lf 140202833862863) (lf 3326271)) (node (lf 1035927981531660455) (lf 14430036103) (lf 66527500738601) (lf 100065759117336))))) (node (node (node (node (node (lf 155655) (lf 125354526933016) (lf 155655) (lf 155655)) (lf 22542605918217) (lf 1035945575865442438) (lf 1639378441399468076)) (node (node (lf 9887797121270329483268) (lf 138551351017536) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416622121) (lf 14027448465) (lf 16712114357)) (node (lf 47832446984199) (lf 1531963) (lf 15101272279) (lf 1148555359906676926)) (node (lf 53330676293657) (lf 96114251527134608856891438) (lf 1144037465621479630) (lf 3293509))) (node (node (node (lf 11074183301) (lf 138548935098396) (lf 11074183301) (lf 11074183301)) (lf 792726454291169416) (lf 745549) (lf 1648378493358686254)) (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 12953460909) (lf 5704933395) (lf 16577781943)) (node (lf 2147688470) (lf 68723839311931) (lf 549490837693284378) (lf 3195149)) (node (lf 29140078370853) (lf 35738356260913) (lf 1013431976446263456) (lf 3293521))) (node (node (node (lf 11208351879) (lf 116559507521576) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 14832738501) (lf 15973843152)) (node (lf 10403094675) (lf 12550856883) (lf 119311307530389) (lf 16980598971)) (node (lf 972865490711117960) (lf 95509714816837451367415836) (lf 139103322218709) (lf 3211559)) (node (lf 99517413499013) (lf 106115624206496) (lf 130307497681061) (lf 3309933))) (node (node (node (lf 9731907719) (lf 139650057355316) (lf 9731907719) (lf 9731907719)) (lf 4228243495) (lf 14027448519) (lf 2007251)) (node (lf 117108257235077) (lf 1499191) (lf 52232641372183) (lf 1139548161054703804)) (node (lf 121506840682645) (lf 139100905971869) (lf 53332690001999) (lf 3227955)) (node (lf 10847144907794660253702) (lf 125908377182341) (lf 131407143526599) (lf 116557896908816)))) (node (node (node (node (lf 1204359) (lf 139648178307096) (lf 1204359) (lf 1204359)) (lf 26940786647049) (lf 14564335815) (lf 15906676941)) (node (node (lf 95118293082253) (lf 125358553464916) (lf 95118293082253) (lf 95118293082253)) (lf 35737416572945) (lf 15101206733) (lf 16443547861)) (node (lf 118207768879251) (lf 8254906427) (lf 14564384921) (lf 3187075)) (node (lf 123705863938201) (lf 11732696719070832541742) (lf 53332689952801) (lf 3227975))) (node (node (node (lf 1105927) (lf 1490998) (lf 1105927) (lf 1105927)) (lf 385069) (lf 1794253) (lf 16040911023)) (node (node (lf 6493974569610265067656) (lf 126459138850916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879653521) (lf 14430150867) (lf 136905708437720)) (node (lf 88520954929301) (lf 35738221977645) (lf 14967070931) (lf 3227927)) (node (lf 55528088969221) (lf 35738289143856) (lf 194620404039779) (lf 3277139))) (node (node (node (lf 13356032135) (lf 126455112319016) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 15906480269) (lf 15973613744)) (node (lf 14161207443) (lf 33538661834789) (lf 134705007206597) (lf 1144052860663316666)) (node (lf 1270064576834265106) (lf 139101174472891) (lf 139103322218653) (lf 3326247)) (node (lf 1026915284316102788) (lf 55531042021381) (lf 1099004218327990436) (lf 3244399))) (node (node (node (lf 84122371432581) (lf 123157516910646) (lf 84122371432581) (lf 84122371432581)) (lf 7449600047) (lf 16040714439) (lf 2023635)) (node (lf 117110136348821) (lf 34088551858214) (lf 51682885550102) (lf 1139544861982818492)) (node (lf 8117414157133615939732) (lf 9298023808194401632412) (lf 69825364418639) (lf 3277117)) (node (lf 127005338443943) (lf 56630687883271) (lf 1071983720075411622) (lf 126453501706256)))) (node (node (node (node (lf 2483134469) (lf 100066027552796) (lf 2483134469) (lf 2483134469)) (lf 468400752277372936) (lf 14564335753) (lf 15906480301)) (node (node (lf 918828892453732493) (lf 139652204838996) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879702697) (lf 123709085556881) (lf 17114800375)) (node (lf 118209782145171) (lf 12685107355) (lf 16711885013) (lf 3260675)) (node (lf 106113677861009) (lf 140200686117047) (lf 53332622835744) (lf 3195211))) (node (node (node (lf 2617434119) (lf 1835104) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 5436448837) (lf 140203773452495)) (node (node (lf 7674638256168252850312) (lf 136354877866086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959857203) (lf 14430134419) (lf 2056315)) (node (lf 119307280507017) (lf 68723839311917) (lf 9224371956933029675162) (lf 3195163)) (node (lf 10773348923201055662084) (lf 106115691421873) (lf 59930162520133) (lf 3244383))) (node (node (node (lf 22541129293831) (lf 105565196386356) (lf 22541129293831) (lf 22541129293831)) (lf 15906218149) (lf 6376005711) (lf 1007667)) (node (lf 117108257235091) (lf 4026966052) (lf 8117540287063797563540) (lf 68727664902204)) (node (lf 102265051635858) (lf 106115557138605) (lf 139103053652125) (lf 3260715)) (node (lf 56628003282983) (lf 15369609413) (lf 61029808365639) (lf 3252619))) (node (node (node (lf 10268778629) (lf 138550679928886) (lf 10268778629) (lf 10268778629)) (lf 16040468655) (lf 8781650092566125265038) (lf 2056371)) (node (lf 7822230220957683957892) (lf 100617327796375) (lf 8191327264458147414166) (lf 69827176546398)) (node (lf 18143888220177) (lf 35738356244535) (lf 140202833862875) (lf 3211583)) (node (lf 127005875364007) (lf 15503843527) (lf 66527500755045) (lf 1245208)))) (node (node (node (node (lf 11074084997) (lf 123155772080156) (lf 11074084997) (lf 11074084997)) (lf 97318121824393) (lf 118760544960648) (lf 1957999)) (node (node (lf 113809185431687) (lf 136353804124246) (lf 113809185431687) (lf 113809185431687)) (lf 106114751766697) (lf 15101206673) (lf 17114783975)) (node (lf 963870385950048390) (lf 9224227824150620029082) (lf 136904298930329) (lf 3350935)) (node (lf 864779649611399312) (lf 864796144299327662) (lf 123709890961569) (lf 3178833))) (node (node (node (lf 10134560903) (lf 2064508) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 486432745389064204) (lf 16040960209)) (node (node (lf 3422740499) (lf 139654620758136) (lf 3422740499) (lf 3422740499)) (lf 11289668611578937106450) (lf 696402) (lf 8523833435)) (node (lf 7969714099905612644488) (lf 68723570810909) (lf 139103053766869) (lf 3227941)) (node (lf 125905692598437) (lf 869299194305052832) (lf 486445941139456068) (lf 3228003))) (node (node (node (lf 22541666164741) (lf 125356405981236) (lf 22541666164741) (lf 22541666164741)) (lf 1433647) (lf 5302181903) (lf 67076786634802)) (node (lf 86321931657349) (lf 1098981675319574676) (lf 9003002018649834291348) (lf 139105067049149)) (node (lf 1286173) (lf 139101174472877) (lf 9298154428528259072156) (lf 3211569)) (node (lf 30239724199943) (lf 15369543813) (lf 495453140528414790) (lf 85771570872336))) (node (node (node (lf 11342585993) (lf 123158187999296) (lf 11342585993) (lf 11342585993)) (lf 12819226767) (lf 1513254010252525584) (lf 9224480056518695862450)) (node (lf 30238247673863) (lf 1107989974220161174) (lf 9076798001593970114710) (lf 140203773386943)) (node (lf 53328528777233) (lf 69823350956079) (lf 140202699612375) (lf 3350935)) (node (lf 1035923583082487942) (lf 15503777927) (lf 1941613) (lf 105563317338136))))) (node (node (node (node (node (lf 141838207991812) (lf 126454038577176) (lf 141838207991812) (lf 141838207991812)) (lf 57727112241189) (lf 14027382981) (lf 1639370194458083372)) (node (node (lf 9887797121271134814221) (lf 139650862661696) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 26941189333009) (lf 15101206735) (lf 16980549861)) (node (lf 10256777027746147745798) (lf 4228358203) (lf 136904298930391) (lf 1148553160883421374)) (node (lf 53330676293649) (lf 11732696719620923932726) (lf 1144037465621446862) (lf 3342661))) (node (node (node (lf 13221666949) (lf 139648446742556) (lf 13221666949) (lf 13221666949)) (lf 92919873962120) (lf 745551) (lf 1648386740299874350)) (node (node (lf 44533509398537) (lf 136354475212896) (lf 44533509398537) (lf 44533509398537)) (lf 11879686289) (lf 6107619411) (lf 16577650871)) (node (lf 1677901832) (lf 33539064504349) (lf 14967087323) (lf 3326221)) (node (lf 55528357437477) (lf 35738356260897) (lf 1013430876934635680) (lf 3342673))) (node (node (node (lf 13355835527) (lf 117659019165736) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 15906480325) (lf 15973843120)) (node (lf 12013707411) (lf 12282388627) (lf 121510330785989) (lf 17114816731)) (node (lf 1270046982634954770) (lf 95509714830349899516968988) (lf 123709890928797) (lf 3227943)) (node (lf 125906229502117) (lf 106115489988768) (lf 1099008066820260036) (lf 3342701))) (node (node (node (lf 92919001325703) (lf 105565330604086) (lf 92919001325703) (lf 92919001325703)) (lf 3154436111) (lf 14966989007) (lf 2007219)) (node (lf 117110136316053) (lf 34638307680279) (lf 51682885648454) (lf 1139548161054572732)) (node (lf 121508719763613) (lf 139100905906333) (lf 69825498701911) (lf 3178813)) (node (lf 10847144912193109417990) (lf 1026937276964839556) (lf 131407143297191) (lf 117657408552976)))) (node (node (node (node (lf 9798992004) (lf 1277980) (lf 9798992004) (lf 9798992004)) (lf 216195324652584968) (lf 14027382921) (lf 15906676909)) (node (node (lf 112710479126669) (lf 126458065109076) (lf 112710479126669) (lf 112710479126669)) (lf 11215841098488869093392) (lf 1712333) (lf 16443547829)) (node (lf 100615582834823) (lf 4501284810151336230938) (lf 136903762043033) (lf 3195139)) (node (lf 106113677893777) (lf 106115691405495) (lf 6510329936) (lf 3293511))) (node (node (node (lf 1543577607) (lf 1572928) (lf 1543577607) (lf 1543577607)) (lf 483373) (lf 1794255) (lf 17114718415)) (node (node (lf 7674566190327676371080) (lf 136354743648356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953460881) (lf 14698586323) (lf 136905708437720)) (node (lf 119307280507029) (lf 35738221977629) (lf 16846151899) (lf 3277079)) (node (lf 29140078338053) (lf 35738289143840) (lf 15504023779) (lf 3293523))) (node (node (node (lf 7305658333200028598407) (lf 138549740404776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906250925) (lf 8707854109071898083468) (lf 15839396016)) (node (lf 7748434236364146507923) (lf 32988906012708) (lf 121510330671253) (lf 2072701)) (node (lf 102814874558611) (lf 103916399665309) (lf 139103053717709) (lf 3162411)) (node (lf 1026919682631049348) (lf 1459212463857246212) (lf 9003074083391570215076) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 125356540198966) (lf 92918464454789) (lf 92918464454789)) (lf 4058562945784431820814) (lf 13893165199) (lf 2023603)) (node (lf 117110136283269) (lf 34088551858198) (lf 122609976533143) (lf 2089087)) (node (lf 8117414157133615939724) (lf 9298010295745849426076) (lf 12913153249393756520526) (lf 3309885)) (node (lf 100616656707719) (lf 1468220762757849094) (lf 1108012517094375590) (lf 138548129792016)))) (node (node (node (node (lf 4630814725) (lf 105563585773596) (lf 4630814725) (lf 4630814725)) (lf 468400752277356552) (lf 118761216065732) (lf 139104127590605)) (node (node (lf 918828892453707908) (lf 123159664394326) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783057) (lf 1843409) (lf 16712130791)) (node (lf 118209782145159) (lf 16845873339) (lf 14564368537) (lf 3293443)) (node (lf 123705863905425) (lf 140200686117039) (lf 6510215200) (lf 3244363))) (node (node (node (lf 4764917767) (lf 1867876) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 7315529805) (lf 140203773452463)) (node (node (lf 7674638256168252833928) (lf 138553901154406) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 14698569875) (lf 8523849851)) (node (lf 88520954912905) (lf 68723839311901) (lf 123709890978005) (lf 3244315)) (node (lf 10773348927599370608644) (lf 106115691421857) (lf 59930162520101) (lf 3293535))) (node (node (node (lf 22541666164743) (lf 116560312827956) (lf 22541666164743) (lf 22541666164743)) (lf 15906349229) (lf 7449747535) (lf 811091)) (node (lf 99516339626131) (lf 103915996881045) (lf 9003002018649834406036) (lf 8389607484)) (node (lf 119857237680274) (lf 106115557138589) (lf 9298167940976811344076) (lf 3309867)) (node (lf 30239321546759) (lf 13758931077) (lf 61029808365607) (lf 3187075))) (node (node (node (lf 11342520453) (lf 139650191573046) (lf 11342520453) (lf 11342520453)) (lf 12819226791) (lf 1712209) (lf 1859795)) (node (lf 1237015) (lf 105015642742935) (lf 9076798002144061571222) (lf 69827176546366)) (node (lf 35736342732825) (lf 69823350956091) (lf 123710025162959) (lf 3277119)) (node (lf 127005875298439) (lf 13893165191) (lf 57731273498665) (lf 92369177608216)))) (node (node (node (node (lf 13221568645) (lf 125354795368476) (lf 13221568645) (lf 13221568645)) (lf 97318121808009) (lf 118761216065672) (lf 69826438291535)) (node (node (lf 95667176464518) (lf 138552827412566) (lf 95667176464518) (lf 95667176464518)) (lf 97318390276241) (lf 1728595) (lf 17114783959)) (node (lf 1253401) (lf 1548349) (lf 16711884953) (lf 3178761)) (node (lf 1008894837687255184) (lf 1144019871287689390) (lf 1013431976714764496) (lf 3211601))) (node (node (node (lf 11208302727) (lf 2080894) (lf 11208302727) (lf 11208302727)) (lf 3288703013) (lf 14027432133) (lf 16040960177)) (node (node (lf 5570224147) (lf 139654889193596) (lf 5570224147) (lf 5570224147)) (lf 12282405043) (lf 5704925252) (lf 8523833403)) (node (lf 972865490711134356) (lf 68723570745373) (lf 121510733455517) (lf 3309861)) (node (lf 99517145063557) (lf 106115624304816) (lf 486445941139456036) (lf 3342691))) (node (node (node (lf 22541666230281) (lf 126455917625396) (lf 22541666230281) (lf 22541666230281)) (lf 3288719399) (lf 7449862223) (lf 2023669)) (node (lf 99516339658901) (lf 1098977826827436180) (lf 1761367) (lf 139104664527037)) (node (lf 33537319477275) (lf 139101174472861) (lf 1826911) (lf 3244337)) (node (lf 56628540203047) (lf 125908377247941) (lf 495453140528414758) (lf 1179664))) (node (node (node (lf 11342651529) (lf 125357211287616) (lf 11342651529) (lf 11342651529)) (lf 16040583343) (lf 1513262256791076880) (lf 16980582645)) (node (lf 47830433718279) (lf 1107986125593821334) (lf 123709622509781) (lf 1148555360443678942)) (node (lf 53330676293661) (lf 69823216705591) (lf 140202699579599) (lf 3178821)) (node (lf 1035927981531652230) (lf 127008023109831) (lf 68726792429645) (lf 116558433779736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbe617c866f0601 0xb6616c866705c5 0xc0607481c506c2 0xb62460c2bf05f9) (w 0x1be2461c0e9037e 0x94c0b448c58d6e 0x194c25d48c784a2 0xe5c11d48c98da6)) (q (w 0x194c37c48cb8722 0x1a403a800e919b 0x1bb433086e8919f 0x1bb615982d08dd3) (w 0x13ca468c35705b9 0xbc2469c69f0afe 0x1a46ac5e10cb2 0x174246bc05700ba))) (q (q (w 0xbb22e5c5cb0cc6 0x6d4119838103a6 0x1c34389873b0ea6 0x1746003870b0e22) (w 0x236633786790bd5 0x2c246dc1010249 0x25e2188097013a 0x237633686730dfd)) (q (w 0x5ac0b8831502b5 0x238632a82ee91bf 0x3a471c65b09d1 0x199426a48e581b2) (w 0x19cc26b44d589ba 0xbba26ec6890dc6 0x1b0437148e78566 0x128425e48e98d12)))) (q (q (q (w 0x23ae34f84f68943 0x23b606980e3001d 0x13d627a866d09f5 0xb7227dc57707e6) (w 0xf6c26c48ef8cbe 0xb42479c0ef11e3 0x1f3c3a448f5865e 0x23de2d585dc8e93)) (q (w 0x23e628f85171121 0x23e440485150ffd 0x147c28d88a691f3 0x202428c880291f7) (w 0x1b0437348fb91f6 0x23fe07384d691fb 0x1ac6359865f0d61 0x213c425860b11d1))) (q (q (w 0x1e52359c84510a2 0x66441a49018fb2 0x167a482c1431207 0x1a2c47e4907892e) (w 0x222a485c3591213 0x21f2486c51b0a2e 0x6644174905920a 0x13a482c143120a)) (q (w 0x18a4380404f87f6 0x20fc35286c1072a 0x243e4168839107a 0x13e2488c51710f1) (w 0x194c37a491387f2 0x134a48bc4e7122b 0x146c41a491987a6 0x247636086e49237))))) (q (q (q (q (w 0x13d247fc69111fd 0x145c434491f87f6 0x248e1bd86f89243 0x1cd2492c5f51145) (w 0x62c40747358fb2 0x8ea494c82f124f 0x39c40c492b8372 0x37c415492d9026)) (q (w 0x24c63958106925f 0xbb2499c29d0475 0x1352133c26b04ce 0x125c2d3426b87a6) (w 0x246048816e926b 0x218a49bc2b305a5 0x1ba249cc6850cfe 0x1c64398493b8c16))) (q (q (w 0x19fc34488908e33 0x1d5c3dc87988e63 0x3a49ec2330852 0x18c411d40c7818e) (w 0x250634c86ac927f 0xb724a1c1ef05fd 0x251e06d89458586 0x245a4a4c0db001d)) (q (w 0xefa22ec45d08c2 0xfec00744618556 0x252e0dc82d8922f 0x253634583590dcd) (w 0x1d66119871d0eb1 0xbf24a7c4ad09ad 0x13411349518d42 0x255632c85c092a7)))) (q (q (q (w 0x255e1b2868b0dcd 0xec24acc6c50475 0x1f54396495b86e6 0x37c07088568e5b) (w 0x1a2426b492d925a 0x1544218495d8aa6 0x107a4b0c53f12bf 0x1cca4b1c41d087e)) (q (w 0x92c11d47338e3a 0x259e30886e892cb 0x36426a49698aaa 0x3a4b5c3d30aa2) (w 0xd9416e496d858e 0x25c60f482f892df 0x21524b9c3990475 0x21ea4bac85b0332))) (q (q (w 0x8aa4bbc8970332 0x63441a49798556 0x25f62fe86e892f7 0x1be24bfc573123d) (w 0x182c32249818d7a 0x19b433d82fe9307 0x261e3618534930b 0x191a4c4c5490b3d)) (q (w 0x1a8417f498b8c16 0x263e2a08430931b 0x8ca4c8c65b097d 0x1a5435647578eae) (w 0x1a242a288fc9327 0x265e0f98228932b 0xbfa4ccc46d0c75 0x7c435283fd12da)))))) (q (q (q (q (q (w 0x149c222843092db 0x266e2d285a708d6 0x14d24cec6670dc5 0x8aa0a8c4b702a2) (w 0xf124cfc29d0372 0xa8432749a18556 0x233427449a38c26 0x444086800e934b)) (q (w 0x62c06f8144934f 0x26ae4d388329353 0x25ba4d6c6a705fd 0x3a4b7c2bf0d16) (w 0x8a24d7c10f0216 0xd7c1e349b18556 0xcf436b49b38316 0x25260778948936b))) (q (q (w 0x10c24dbc1ab05a9 0x14a433e49b98896 0x26f62a8826a9377 0x35400749bf8862) (w 0x4f24e1c0e51383 0x14421049c580f6 0x1ec0a149c788ee 0x272e35b86d69393)) (q (w 0xbb24e6c37b0761 0x34400749cf86f6 0x5124e9c0dd13a3 0xf642e649d581ba) (w 0x1b2e365867c93af 0xf4c4ecc48f0841 0x277632d82d093b7 0x189421489010f95)))) (q (q (q (w 0x278632a892293bf 0x1c424f1c6c10dfd 0xd8c11d49e58faa 0x27a60d5821093cf) (w 0x1e5a4f3c35113cd 0x2796214800713ca 0x1e5a4f5c2b3059d 0x19442df49ed8faa)) (q (w 0x27c62b384e693df 0x171a037c06f0455 0x1b1433e49f38c2e 0xacc17649f58592) (w 0x27e604780ae93ef 0xd4e1a983670475 0x17024c7c555131d 0x1c7438d49fb8356))) (q (q (w 0x1c7616180ce8e37 0x27f625d86570b79 0x25124ffc2c50cf9 0x1ad437c494581ae) (w 0xb1411d4a0186e6 0x2816074896e9407 0x19f2503c37b13ed 0x18442184a098d86)) (q (w 0x28361c783c09417 0x10c2507c1850b25 0x193432384650c2a 0x193412786449423) (w 0x2856322861b1427 0x8ea508ca110475 0x4042764a178d92 0xa0c3264a198ace))))) (q (q (q (q (w 0x287623b85969437 0x1aaa50fc6b70da5 0x17f43694a218d0a 0x289632984bc9447) (w 0x1b5a513c3310dd9 0x28ae35b8a298662 0x1c4c3a9c7530465 0x1a516c0070e22)) (q (w 0x12f2517c7130e22 0x9c41df4a318cb6 0xa9411d4a3384ee 0x28de51882d2946b) (w 0x191c32684430c35 0x28ee18f86d69473 0x72a51ec4b30d95 0x1d643e94a3f8052))) (q (q (w 0x290e07b81249483 0xbf2522c43b0da5 0xb6a523c1f51406 0xc6c33e4a49857e) (w 0x7d411d8a47058a 0x29361b986f69497 0x1b4a527c1c71491 0x19541684a518d6a)) (q (w 0xbb2514ca290662 0x194c3694a538cb2 0x19442de4a55897a 0x1e5e3cb842894af) (w 0x8ea52cc3490475 0x1b5a52dc361069e 0x297e25d8a5d8ca6 0x1722530c2370739)))) (q (q (q (w 0x11043224a638c16 0x299e4c882d294cb 0x1aaa534c25105b9 0x1c4446b46978d2e) (w 0x18642e447118e26 0x6140bc88168e27 0x29ae32a86f891af 0x1c2e386870b000d)) (q (w 0x5e42c9470d81fa 0x29be08084ea94db 0x13b2538c3950e01 0x157c2c94a7381ee) (w 0x29de07e812894eb 0x1c0253cc2c50639 0xddc5204a7b8d82 0x1bd437c826d0c4a))) (q (q (w 0x29fe15982f094fb 0x1aba540c0510251 0x12c40074a838a2a 0x2a1e1f285cc950b) (w 0x1b5a544c08d0165 0xb42545c2d10caa 0xac417e4a8d8562 0x2a4615380b2951f)) (q (w 0x19f2549c3e509a9 0x164a54ac4b1058e 0x7c44214a978ace 0x1f043044a9990ce) (w 0x2a7607b813a9537 0x135a54fc0790169 0x272c41f4aa18aa6 0x2a9652086249547))))))) (q (q (q (q (q (q (w 0x13da553c45704da 0x24043d94aa9895a 0x2aae2b889018852 0xeca556c07f0289) (w 0xcf440b4aaf851a 0x2ace34286ae9563 0xdb252cc35514b1 0xab454f4ab584a2)) (q (w 0xdac11b8370953f 0xdc625684d886d7 0x2ade19b81770765 0xb4c55cc6590b7d) (w 0x193422186469577 0x2afe13c80a2957b 0x2b0627586570bb9 0xf141e0829714b1))) (q (q (w 0x141e28389409587 0x1b9433a824b05b5 0xa641e24941849e 0x2b1e24c8418958b) (w 0x2b2611a8237073d 0x2b2e1c783930475 0x2b3600580090235 0x141a567c6370475)) (q (w 0x15dc2794ad18d0a 0x12cc2b984f295a7 0x45425a84f895ab 0x152c0484ad78d4e) (w 0x2b6608a800e8123 0x2b6e1e3824b05b1 0x1a9c1ca85790e05 0xd2c1ad823a95bb)))) (q (q (q (w 0x2b7e15283c68697 0x1e7c3c0c7d90f01 0x2b8e28c86ae95c3 0x8dc16081cd05b5) (w 0x2b9e0c983c695cb 0x2ba6025804d05fd 0x2bae30f86211279 0x1ac2576c4970841)) (q (w 0x16bc2f54aef8a32 0x2bce01f814295e3 0x38c0a2801d05bd 0xf1c1c9834a95eb) (w 0xd2c5064af7878a 0x2bdc15282990476 0x2be614c8a58941b 0x169a56fc35515bd))) (q (q (w 0x2bf62a48afb891a 0x169257fc4870b49 0x1682580c4870aee 0x7f2581c5730a76) (w 0xbec17e8271021e 0x2c1e03a89d4960b 0x2c2630e83e90be5 0xbfa585c3731189)) (q (w 0x4fa586c1d101ee 0x2ad2587c1430036 0x2ad616f82dd0622 0x28d2588c67505b9) (w 0xf041e3838f0726 0x2c4e0fa82fa946b 0xbea58ac38f0475 0xb6258bc6a1072a))))) (q (q (q (q (w 0x107a58cc01b003a 0x1240fc4b1b8102 0x1b9258ec27705ee 0x9cc4b24b1f8c16) (w 0xb7417182c112cb 0x39c26c42e3878e 0x17cc33887009643 0x232c5624b238d3a)) (q (w 0x198c33c82da964b 0x2ca631486fe964f 0x2cae331867905bd 0x2cb634884ad1641) (w 0x169a597c2750e01 0x125c3264b318886 0x1c6e38d80069667 0x17ba59ac57309e9))) (q (q (w 0x2ce62d78b378d46 0x29c6330865f14e1 0x296259dc1f705fd 0x2cf61e383c50726) (w 0x7f259fc311073d 0x1c0417d86310c52 0xe6c4b94b418d42 0x1a3c0e482de92e7)) (q (w 0x2d1613d82fa9687 0x1a84360839b0e02 0x230413b82fe968f 0x16ac2ef4b49857e) (w 0x2c4e3528b129697 0x2cfa5a6c6a51181 0xb7a5a7c8c11692 0x15e44754a6994d2)))) (q (q (q (w 0x2c004811c96a3 0x2d564b988c096a7 0xb725abc5ab0bc1 0x2d525a7c2bf169e) (w 0x9543744b558d42 0xe5435088c096b3 0xafc5a389e696b7 0x2d7650b8700968f)) (q (w 0x13645afc3d90399 0x125c20f4b6185be 0x3400480f296c7 0x2d9e2a284d696cb) (w 0xd3411d83931589 0xd3411d4ac586ba 0x8e41b74b6986ba 0x19d43804b6b846a))) (q (q (w 0x2dbe2d785e896db 0x1bda5b8c01f09b1 0xff45b14b738d6e 0x21d419b881496eb) (w 0x1c0c3188a1696ef 0xcdc4104b798e0e 0x27b43c14b7b916e 0x28d23c1c3d10852)) (q (w 0x173a4f6cb3d15f2 0xf0257cc6e30ce2 0x1c1a171c35905c6 0x472382c7050cd2) (w 0x732383c2bf0586 0x2afa011c02304a6 0x141427d4253808a 0x2afe34d8a2089f7)))))) (q (q (q (q (q (w 0x2342596c5031659 0x19bc47748d181be 0x265e035899691df 0x1c4a4ebc68d13ad) (w 0x1a3454347138d0e 0x2c863488b20950f 0x250257cc68715f1 0x1a94523494186c6)) (q (w 0x11762b6845c948f 0x1a525c6a51495 0x1c3c00347178e2e 0x1e38a80068e1f) (w 0x8ca38ac74f0465 0x1d54119474f8ea2 0xaf63b282bc8467 0x10a23a8c7930851))) (q (q (w 0x1e6421447558f2a 0x10a63cd84288ecb 0x12aa3c9c7af0955 0x1eb425547958f56) (w 0x12ae3d484aa8f33 0x16b23cdc7bd0b59 0x1eec2d647a98f7e 0x1dce3eb87728b5b)) (q (w 0x1d0a394c7d70e51 0x1f5c3c447438fae 0x1eae3eb87b08f13 0x1c523d6c7d70f91) (w 0x1f5c3a847158fae 0x12ae3eb84aa8ea3 0x1da2392c7d90e49 0x1f643e147698fb2)))) (q (q (q (w 0x1c3e3ec870e8f5f 0x1d523a7c7d90e9d 0x1f642d647558fb2 0x1cf63ea873c8b5b) (w 0x1e323a3c7d50e8d 0x1f5415e478d8faa 0x1e563ea8794857b 0x1e8a3cdc7d50f35)) (q (w 0x1f3c00347a38f9e 0x8ce3e78232800f 0x1e12391c7b90e45 0x1ee43c747858f72) (w 0x1e963dc87a48f1f 0x1c5a3d8c7b90f6d 0x1ee43b247178f72 0x1e4e3dc87928ecb))) (q (q (w 0x1d023bdc77d0ef5 0x1df43a647418efa 0x1dc63be87708e9b 0x1d8a393c77d0e4d) (w 0x1a2c4a047638efa 0x1ede52382f88efb 0x2aea04bc009012d 0x18bc21847b98356)) (q (w 0x255416747bb91ba 0x15ec21847bd8356 0x12bc30887bb0f7f 0x1a242a284d709ba) (w 0x1eee0348b7489bb 0x12c43e1c3db001d 0x1a242a284d709aa 0xcbc19888248f93))))) (q (q (q (q (w 0xadc15a8a2c8f9f 0xb5416881a90fab 0x1f661ec84208faf 0x740e64941892e) (w 0x10824aac2df14d2 0x17ba523c49707ba 0x2cf60f88abb8d4a 0x1b9a5bec5750f7d)) (q (w 0x92c0e74b7f84ae 0x265e0f98997044e 0x1b24534836d05b9 0x25cc4a8436d8cea) (w 0x2e0e19783b29703 0x24f25c2c0e5001d 0x17041218b878876 0x9fc1ce4b898b7e))) (q (q (w 0xe7636089e30e06 0xb7a5c5c10f001d 0x2e3e15f8b8d837e 0x19841b64b918d16) (w 0x2e4e243859e86db 0x7c42f54b958af6 0x2c525ccc629172f 0xf1c1e082970546)) (q (w 0x2e6e1c983c4962b 0x2c5658a8b69052e 0xb045cec02505b5 0x9cc11d8ae595ca) (w 0xb8c1e383c10efa 0xb640118170973f 0x16fc32886d29743 0x129425189e49747)))) (q (q (q (w 0x2e9e4c882d0974b 0x1ba4373824f12b1 0x7540ed8a2c92b3 0x2eae36087029753) (w 0x2e7e1ac868b173d 0xb7401282550399 0x1ba4373867505b6 0x2ebe0e88210975b)) (q (w 0xafc52482fb0346 0xb0457282dc9763 0xa8c14b823a95cb 0x2ed607c8a2e9767) (w 0x1d5a5dbc3730779 0xbac1bf8211034e 0x158c4c04bb98702 0x85417581269303))) (q (q (w 0x2ef633984f89777 0x2efe093820905e5 0x8525e0c1d91695 0x1f825e1c12905d6) (w 0x1c5c5dc4bb39766 0x49402e805701f2 0x1c3974bb99786 0x63c40a472f8212)) (q (w 0x1a9c5d84bc38fc2 0x2f1621d84c09763 0x5245e3c4a30979 0x1ce41a386bf061e) (w 0x1c5c003876f0eae 0x74c09380f905d2 0x8540d381ad03ae 0x5e436782cb042e)))))))) (q (q (q (q (q (q (q (w 0xba607c81248293 0xc3e07c82bb05dd 0x290a1a3c1d30ea5 0x158c2c9476f82e6) (w 0x84458681249793 0x2f2e34f8baa961b 0xe1e1c382310715 0xe2e4168395107d)) (q (w 0xbba5e6c57d0861 0x1b143734bcf8cb6 0x2f4e119876c97a3 0x92c0e64bd5868a) (w 0x16fc0d683ce97af 0x68c5864bd98b7a 0x2c3635382bf1492 0x3b45edc50109ad))) (q (q (w 0x12b4345855317bb 0x2f861248bd497bf 0x135a5f1c1d90bc1 0xfcc4694be581da) (w 0x2f9e29e843091a7 0x135a5f4c54f1231 0x19541764beb81de 0x22403880b697db)) (q (w 0x2fbe1e1882e816f 0x1f7a5f8c179101d 0x3f45da4bf3831e 0x49a5fac2f1176b) (w 0x84c0d68bf505ce 0x16c4161867c85cf 0xfec45c81190d82 0x140427984f707f2)))) (q (q (q (w 0xd025fac4ad0d16 0xc2c5fbc7150ece 0x1b5c1838bf697f3 0xbb25dfcbbf144a) (w 0x834101875305ce 0x195432886bb0b7e 0x2fee119877685cf 0x2ffe1838bfd8712)) (q (w 0x2fe636c8bf90da5 0x272c36b86b91555 0x170c02e83ce9803 0x301635d86d69807) (w 0x1c5c39f4c078656 0x302e34f87089813 0x2b62479c69111e5 0x98c37b4ad9822e))) (q (q (w 0xf2c2604c0d84c2 0x3034148875d0eaa 0x303e0c181850486 0xd9434586b50dc9) (w 0x15a42b18c0e9823 0x303e2fe858f1822 0x304613082630df5 0x18243e387630522)) (q (w 0x90c60784370b1a 0x20fa2c6c183030a 0x17f42c68c0f923a 0x16365f883650d16) (w 0x18243e08bc70ea1 0x165c2c9843708aa 0x304c2c6883c9827 0x1874326458d8486))))) (q (q (q (q (w 0xf0c1b98a250dee 0xd940b987df0936 0x184c48e4c138306 0x20fc60bc8cb182b) (w 0x5cc3458c1317de 0x6144178365030a 0x232c5e54bef97e2 0x4aa609c91d0c26)) (q (w 0x1d543cf4c1980be 0x306c60c847c9837 0x16344fe83cb178e 0x2fbc2cb859308aa) (w 0x184c465458d8506 0x306e60d847c978f 0x2a6a2c6c58d1079 0x2a6e12184370ea2))) (q (q (w 0x2fc45efcbdf1061 0x2f7e5ef880e983b 0x303260ecc1d1079 0x2fb6130825f17da) (w 0xa4460fc7150eb5 0x30762c68c1c9843 0x308e35183f909e5 0x10d42de85ab1072)) (q (w 0x12b42808a9b1836 0x11542af85631062 0x309e1218608984b 0x20c441f869f17e9) (w 0x1ebc6138bd90b56 0x157c23e879f0f02 0x300c0954bf588aa 0x1ebc5248c270346)))) (q (q (q (w 0x11f45fa879f0f02 0xd643458455023e 0x170c106812a97eb 0x2fd4601c435086e) (w 0xfcc2184bf5984a 0xf3c38d8786984b 0x30ae15f82dc9853 0x165c2c98c1917e9)) (q (w 0x12b428084f697eb 0x306a617c831185b 0x11542b18c191806 0x30c631489e29807) (w 0x30ce43888770d46 0x1a9c41f8c311071 0x309c5ec85ab1866 0x11f43cf87810f5e))) (q (q (w 0x30ba618c4550abe 0x30cc09486a701ee 0x16f42e185ab041a 0x157c6188435086e) (w 0x4a410482f0985f 0x30ce02e812a9863 0x30c407c80fd0e1e 0x1ebc6138bd90cb2)) (q (w 0x2f6623e879f0f02 0x30d638787b30ae1 0x6b461880f901fa 0x10dc2de85c30cb2) (w 0x30bc5ec8425086a 0x1a7c6164bd988aa 0x4a443c888701ee 0x300c5ec805f051a)))))) (q (q (q (q (q (w 0x157c2cb858d17ea 0x21da2c6cc1d0b26 0x1c6c3c84bd99826 0xefc1aa8b7897eb) (w 0x19642f04c03872a 0x30b44798ad8983b 0x20f2617c4ad0a02 0x1d8c214458d8b1a)) (q (w 0x303412085ff0522 0x272c2b185690da6 0xd5c1de47638d6e 0x2fc44178c318716) (w 0xbca61bc18502e6 0x2efe5df826104be 0x84c3ae825f0521 0x13041e685bb0e1e))) (q (q (w 0x2efc09080f901fa 0x2efe61b8a550486 0x5e414182cb0ec6 0x28ba61cc183030a) (w 0x16dc09080fd0032 0x197417780870b6a 0x1d743af83090e4a 0x2ffc1488c21061e)) (q (w 0x6b410940198486 0x1db409080fd000e 0x97c1a0830f05e6 0x148400c823104c2) (w 0x17fc5558c010d72 0x98417640878486 0x195417382030b6f 0x1b643698ba30482)))) (q (q (q (w 0x2ffc18784aa85cf 0x1d6c35d86d70032 0x17fc12182911842 0xd04517876a8033) (w 0x195410986d7035a 0xbcc176812101fa 0x8c4130825f061e 0x21c21380190957)) (q (w 0x1d8c61b82e70486 0x5e40c281831872 0x24f2043c2830596 0x9046068763064a) (w 0x158c2cb84551396 0x306435b86d30bfe 0x1b4c2ff847c85cf 0x30843b086bb0f4a))) (q (q (w 0x90436c47638522 0x27f261dc6011873 0x11f261ec5ff0796 0x301261fc7570f4a) (w 0x30ec3b14c41864a 0x21a23b1c59708aa 0x5841a04c43985a 0x1e7c3928769010a)) (q (w 0x4ac392c05d08fa 0xb2c5558c010a46 0x1b4a622c59708aa 0x295e2ff843514ae) (w 0x30ec3b182311889 0x1d8e043859714ae 0x165c52b8455187d 0x2b8423e4c3f9882))))) (q (q (q (q (w 0x1d8c1428c3e95c3 0xb9c60c80871876 0x3082043c58d010e 0x272c4628c11060e) (w 0xa0c1658bbe85cf 0x1d8e0c1818502f2 0x1e9423e84270031 0x30ec1488bf90ec2)) (q (w 0x6461d84aa8033 0x295c0c1818502f2 0x60c1738763186e 0x21c2c9858f030a) (w 0xa0c165858d1876 0x21e01b85e08033 0xa46131825f1695 0xb9e3828629116d))) (q (q (w 0x2e92255c5ab0b7d 0x163625e84c10796 0x304a3b0ca5905b1 0x17723b1c68b06b2) (w 0x20925dfc45908be 0x30aa609c35906ae 0x21a61dc68b06b2 0x28bc3af4087806a)) (q (w 0x2f7e5ef883c8ebf 0xbb261fc435079d 0xfe459b4c4586e6 0x18a43264b379172) (w 0x31262d585bc988f 0x312e34583591491 0x3136213842508f9 0x149c225857f0861)))) (q (q (q (w 0x23f448e8bd9189f 0x219c43b868b06b2 0x1a9c17d4bd990ea 0x12b45ed4c51857e) (w 0x309c3ac87c697b7 0xddc35f86f8984f 0x3156314870498a7 0x18a462bc3f90bd1)) (q (w 0x316e2d5808698b3 0xfe462ec49b0835 0xeba62fc8b90fe2 0x8240954c61863e) (w 0x165422b86f48413 0x90436a4c638ad2 0xddc1d74c658c02 0x1a442568bdc98cf))) (q (q (w 0x13d4280888e97bb 0x3a634c04d03ee 0x2f744074c6b8052 0x27bc6324c6d9062) (w 0x184c0e649ef8c02 0x29de02b8a7698cb 0x1c5a00cc019106d 0x90c61c4c6f80ba)) (q (w 0x19cc1fc84fc9873 0x18a43844c718d3e 0x31a40fe8c7118e7 0x1a7c62182bf0606) (w 0x225407682d898d3 0x17410b4c71904e 0x30bc4494c75835a 0x14044894c2f8d4e))))))) (q (q (q (q (q (q (w 0x8141784c77895a 0x31ee35388c098f3 0x31f634f86290be1 0x8ea63fc55f1189) (w 0x184c05a83c304fa 0x1ba424d82af0d8a 0x20543f08bc312ae 0x3a640cc1310ea)) (q (w 0xa6411d409b8136 0x31b60bc8c6c9907 0x20ba642c6911061 0xdcc37c4c87830a) (w 0x304c41f8c898786 0x1ad43628c831917 0x304c37489570c26 0x1ad46454c8d82e6))) (q (q (w 0x32343ee82af0dce 0x5e4609883d11fa 0x247a645c1730306 0x49407b800f0a02) (w 0x157c5ed80ef01b6 0x310a48fc8310b26 0x158c07c88770d3e 0x3dc2af87550e1e)) (q (w 0x85419f834697b7 0x1e8423e805f1802 0x115453b82e9145e 0xd1e60385970b26) (w 0x16323d0cc85123d 0x1154619812b00ae 0x10d421b89fc923f 0x165c48f859293fb)))) (q (q (q (w 0x1f823d0c7a1123f 0x29de1c58c51055e 0x1be2621cc6d0f41 0x31445d94c6d8ad2) (w 0xbbc6368c370716 0xd040e88305060e 0x9242dd876b0422 0x129436986d7145e)) (q (w 0x12f4260865b0ca6 0xb2c02b81210b1a 0x31d40c1818502f2 0xd5c524882c98a3) (w 0x16ec2604bf197e2 0x8540e98bf9191b 0x30da5fcc217034e 0x1b4a53bc18314ee))) (q (q (w 0x2fe453b86b7191a 0x314410b821503a2 0x30de0c281790596 0x29245d88ae512c9) (w 0x15a42c64bb18402 0x320417881d918be 0x12f4260865b0792 0x23f402880570242)) (q (w 0x5e4609883d0d16 0xabc3f841218306 0x32045dd81489903 0x48410b81a317e2) (w 0x2fbc47e8c8b1762 0x30dc609883d0d16 0x60c0c2817918ea 0x643d08c43190e))))) (q (q (q (q (w 0x31c45218c688243 0x9945a582110346 0x974136837d06f2 0xc7c19a83730e9e) (w 0x8041d983b11882 0x6441785930abe 0x115452b847d0f3e 0xeca0a4c5970b26)) (q (w 0x148c39247a1866e 0x1e846008755067e 0x641658149180e 0x295c02f847d0f3e) (w 0x4ac2cb859308aa 0x30fc21a8ae08293 0x170c1328be08e4b 0x2f523d0c3070422))) (q (q (w 0x1e8c626857106fa 0xd143b3876d0f56 0xc1c22a87a1034e 0x11f439387a6868b) (w 0x1ce2042c439010a 0x2ec291814d000e 0xccc092808502c2 0x15c02f8725068a)) (q (w 0xecc1d883070256 0x164c22a8c750596 0x52400c882f0b2e 0x1b5c35c8570800f) (w 0xc3c0f340859396 0xd043878231060e 0x2e8c2e086010b56 0x2ee3b48c750422)))) (q (q (q (w 0x20545d98bc31861 0x1d545ed856305e6 0xd166428b0c8293 0xd0418283070291) (w 0xb2c05d81a7040a 0x17c02b83a318ea 0xfe463e40bb8ed2 0x16a443886f7166e)) (q (w 0x75413481d30da2 0x2e8c2e081d104ca 0x2f243aa41498422 0x165c22a8347070e) (w 0x2f243a843478b26 0x2d5c1a3826f0c46 0xcfc3a78149040a 0xc7c1a280bb180e))) (q (q (w 0x1eb404c83ef010a 0x1ca43a187890f56 0x11f43cf879d0ee6 0x31d402b805f0e4a) (w 0x295c1d1859308aa 0x492042c12b0b2e 0x115423e879f17b6 0x3e45dc8c348133)) (q (w 0x196410282f105da 0x109421b85bd0b86 0x17c39280570132 0x20b404ccc7508aa) (w 0x26443a40bb868a 0x157c05d8359185e 0x2ee35f86f68133 0x164c04280990255)))))) (q (q (q (q (q (w 0x1e00c80070b2e 0x20c4042c553101d 0x52646984308133 0x156a1a2c5a90b81) (w 0x278a1a3c4d9088a 0xd8c60a44258c5e 0x247c00344398d16 0x1d8c627891c800f)) (q (w 0x8ea291c3590d16 0x321c00345c38536 0x12b428081488c47 0x203c29f8551107e) (w 0x29da0a4c1791062 0x31445fc821503a2 0x5e409082cb0292 0x643118007030a))) (q (q (w 0x20f4291883e8293 0x48631181210292 0x192c1e1861d1499 0x17f43ef849b055e) (w 0x5cc5ef86b70da6 0x52625c818302f2 0x148e18f89cb1825 0x20c46288c8d042d)) (q (w 0x2fba368c6b70da6 0x20c441e87df055e 0x148c0a486d10306 0x1c311812102f2) (w 0x2322003c8370032 0x181a00cc435086e 0x10dc090c7650f8a 0x234309825a8293)))) (q (q (q (w 0x188e3c687968a47 0x20da368c5fd0c9d 0x10dc49e47258bf6 0x1e39280068e4f) (w 0x319a394c6290bd5 0xa2c3ab4739864a 0xdf41d84743850a 0x18b40fa85ea8ea3)) (q (w 0x1e00388328ec7 0xe5460182a516f1 0xe4c1df47698d42 0x28e05180b08edb) (w 0xe32003c0071075 0x19dc2f4438d8eee 0x1dce1fc862909fa 0xec23c4c31f1395))) (q (q (w 0x17fc369479d86f2 0x1e8e33887088f43 0x31f43b985e9163a 0x1e9e1fc86a30c52) (w 0x1eae3538ad909ed 0xb0c06d8a6916c1 0x13e23d6c8f30d22 0x247e35383fb022e)) (q (w 0x10c424783d30831 0x13cc27c857d007a 0xfec256869f11a6 0x10e44b98702949b) (w 0xccc3ab4a778d82 0x2c36629893c95c3 0xbba58ec4a30975 0x232c5bc49e193c2))))) (q (q (q (q (w 0xa644658b5c966f 0x16ac2e04b5d854a 0xd5c0768c2a96c3 0x1f443124bb18d22) (w 0x2ee615c82ee9767 0x17dc5e0845b0bc1 0x2af25ddc1d90b56 0x18a45ae8bc38c52)) (q (w 0x14042568c2297b7 0x3dc1f484f497bf 0x2fbe315843097c3 0x107a5f8c63f0dc9) (w 0x123c2184bf987f2 0x1b143724c018906 0x304e22a85929807 0x17c260ac37b1189))) (q (q (w 0x184c3724c238c5a 0x1d92617c23b13ce 0x1e72618c5690ac6 0x158c3cb479d850a) (w 0x187437d4c358ad2 0x310e32a89ce986f 0x320a23dc47b0b2d 0x10e44654c4d854a)) (q (w 0x314633a82de989f 0x319e07b83e909f9 0x31a627e86770bdd 0x31c6170802302d1) (w 0x23ca63ec29b0165 0xf5c2104c81895a 0x321635c86d29907 0x1072645c3f909e9)))) (q (q (q (w 0x27824b1c96307ce 0x9ec0fc49e186f6 0x107a647c5ef0bd2 0x105a648c0650936) (w 0x105a649c41f003e 0x36c26c4c9587ce 0x2e765ce82dc992f 0x106264cc1d90421)) (q (w 0x1a645594c9b807a 0x13d2003c0070a16 0x3a64ec3fb022e 0x1adc37a4c9f896a) (w 0x328e3178a149943 0x23a2652c6310e01 0x20ca653c6110a9e 0x296c16e4007800e))) (q (q (w 0x11442184ca981da 0x2e7463282da9957 0x3196334866f0dca 0xec251dc6b51475) (w 0x148432e4cad8522 0x2efe5df8594995f 0x1f12658c03907dd 0x1e1630383d10f0a)) (q (w 0x32ce2ff83cb1191 0x892609cc130b2d 0x77c1764cb580a2 0x7841784cb786f2) (w 0x1d4c38b8bb51973 0x114c2ee4cbb8eae 0x2efe5df8cbd88ae 0x1b6265fc1e905f5))))))))) (q (q (q (q (q (q (q (q (w 0x15f42794cc18bfa 0x316634f8c589987 0x1b52662c3cd0981 0x14dc2184cc78662) (w 0x32c0ad4cc98a86 0x1a6428786ac9997 0x1c543e08606999b 0x334628a86b0999f)) (q (w 0xeba669c17f0b25 0x11bc2024cd586f6 0x335e235840488df 0x51266cc069001d) (w 0x2b6a66dc07501c6 0xb8a56dc8cb06aa 0x1a8453d42e38d16 0x95430581cc99bb))) (q (q (w 0x151426a4cdf8dca 0x338e30586e299c3 0x2b1451a4ce58d0e 0x2cee3528b3a958b) (w 0x2d72673c113027d 0x10c2674c69d0c52 0x18343274ceb8926 0x33be2fe85bc99db)) (q (w 0x2472678c11309ed 0x18c45b483bf0c7e 0x184c3744cf394f6 0x9ec2f381fc99eb) (w 0x1b40a245e7809a 0x44c4c284f899ef 0x2b7c46583c099f3 0x4fc01e814499f7)))) (q (q (q (w 0x2d7e1ed8b5e99fb 0x33fe385877f07a1 0xb72680ca690399 0x71c2e44d038d22) (w 0x16bc2e44d058c1e 0x2d1613f8b449a0f 0x1352684c4ad09f1 0x313c6794b5f96be)) (q (w 0x342e02481fc99e7 0x23f2686c6810d55 0x1c6a687c35f0aa6 0x118a688c0fb01fe) (w 0x12b4269445d88ba 0x1abe28586ae88c7 0x134a689c299077d 0x2d7a68ac51107b2))) (q (q (w 0x7f25afc2df0a22 0x346617c8d1784e2 0x193a68dc5450dd1 0x66c58a4d1d892e) (w 0x347e1b08a4e962b 0x164a690c1171a11 0x30e41d94d238ac2 0x15dc5c94d25866a)) (q (w 0x34a624b85a49a4f 0x148425e4d2b8a0a 0x34be2d7867c9a5b 0x34c6269802709ad) (w 0x31aa699c1990b41 0x34d616c82dd0586 0x49269bc1790249 0x159c6694d39830a))))) (q (q (q (q (w 0x34f631887049a77 0x167a69fc51311fd 0x13526a0c4970a0a 0x168a6a1c0eb07b6) (w 0x1d45234d45893a 0x31ce34e8c729a8f 0x18d46a4c3f50bd1 0x1a745944d4b8d3a)) (q (w 0x35363518c569653 0x1c126a7c4870861 0x354e3178d518af6 0x13e258fc687163d) (w 0x9540e54d558d46 0x35661af86e89aaf 0x244a6adc07f0281 0xd7c37349138d46))) (q (q (w 0x357e1ec84d89abb 0x35861fc84971925 0x184464acc931929 0x358e68e84970a0a) (w 0x2d9a6b2c5af13ad 0x11ac27c4d678d12 0x111426c4d6989ee 0xd1c26b4d6b89ae)) (q (w 0x35b614683b0868f 0x272a6b7c61d0bb9 0x12c27b4d71866e 0x100427a4d7389e6) (w 0x35d602484f88803 0x357a60ac5671829 0x1a245f44d5f8d1a 0x35de256850117d3)))) (q (q (q (w 0x2a8634480e11541 0xb426bcc4ad0a06 0x120c2104d7b867a 0x35fe0b985929afb) (w 0x1ba26c0c6730dcd 0xacc6bd4b319662 0x12341ea84189af7 0x36162bc8d2a9b07)) (q (w 0x33a6c3c2ab0c9d 0x43406982c3096a 0x89c14a81fe9b13 0x25fc2184d8b8456) (w 0x12c426b497f89f6 0x300e3058c029b1b 0x10026c7c2730c95 0x36462bb84018222))) (q (q (w 0x4441fd8d8312fd 0x12c46af497f80d2 0x261e2b989869b07 0x343a6c9c37b0759) (w 0x1b1c29a4d0f8d12 0x11a43824d958aea 0x12bc6ca4d9788ce 0x366e33986e29b33)) (q (w 0x1a2421f844309a6 0x1a8c1fc85f09b3b 0x368625a89129b3f 0x2c7a4aac07f12a9) (w 0x19326d1c6c106ca 0x11a43234da58906 0x2240b44da78c9e 0x120c1ec84169b53)))))) (q (q (q (q (q (w 0x68c2e54dab87e6 0x36be31986469b5b 0xeba6d8c3f5083d 0x119c20c4db382fe) (w 0x44427a80691b6b 0x365e6cb864a9b6f 0x253e0738503129d 0x13da231c3d908c5)) (q (w 0x36ee2af8db98966 0x171a6dec6770b8d 0x199433b85cd1aae 0x36fe0f882269aaf) (w 0x50a6c1c0d51b05 0x370e0878dc180d2 0xc0a6e2c60f0b95 0x1b046714dc78d4e))) (q (q (w 0x9a43134ce38d0e 0x372e1ca82f89b93 0x134a6e6c07f0841 0x23a26e7c5450d12) (w 0x7c417f4dd18a8a 0x39c34882de9ba7 0x7c01381409bab 0xfc0208cf89baf)) (q (w 0x10b42c24dd98d4e 0x2aa63538aa89bb7 0x19226eec0e71875 0x1a3c16f443f887e) (w 0x25540a04ddf857e 0x10962bd842492ab 0x17226f0c74703cd 0x7046ef4de38c1e)))) (q (q (q (w 0x379e19883ae9bcb 0x105c649844707cd 0x10ac2438ca29bd3 0x37ae47182f09947) (w 0x13d427b8403193d 0x23c0b54c9f8d46 0xb0416d4ded8a96 0xa4c4994def8382)) (q (w 0x7b414a82289267 0x37ce35282fa9be3 0x108423680410809 0x133c1f34df5882e) (w 0x1a742f44df7804e 0x31de3518c769bf3 0x17c24ffc6a513fd 0x24f26fdc6290d3a))) (q (q (w 0x205a6fec37f0702 0x9a40f14dff86ca 0x1f7a700c5dd0bc2 0x6143fa4e03830e) (w 0x12c406d871c9c0b 0x14e425989869c0f 0x33764b98cdc930f 0x382608088e305dd)) (q (w 0x1b8c12b83110475 0x1f541684e0b8dce 0x118e34684628fab 0x330e34f84b31985) (w 0x512706c6b71369 0x4ea707c07f0a2e 0x142427a4e1180f6 0xd7c3724e138226))))) (q (q (q (q (w 0x246270ac6630ce2 0x91c36c49198a86 0x386619d82cf1c2f 0x386e1bd85671349) (w 0x32fa28cc5191325 0x1e2416e4e1d8726 0x2e3270fc69101ce 0x250a5c6c69101de)) (q (w 0x14046404943822e 0x38862bc8e129903 0x388e0df801b044d 0x2bc2712c51711e5) (w 0xfe459c4af183ea 0x245648a84e89673 0x50a713c5af18b1 0x184448e4dd99bb2))) (q (q (w 0x38ae33d82de9c53 0x38b625685011abd 0x18a4717c69d14f5 0x315e2d78c569c63) (w 0x3332719c1b90445 0x19cc27e46858d0a 0x1bd271ac709199b 0x308a71bc6b70ace)) (q (w 0x12c43d64c2383da 0x1a3c1a48dee8f5b 0x38e60ba812a9bdf 0x296271dc17314e9) (w 0x2b7e67d8adf164a 0x136a4d0c3951341 0x169a592c68d07b2 0x125c28885470326)))) (q (q (q (w 0x36963178da499f7 0x1a0e34185151325 0x8aa0c7c18f0785 0x146c49a49938376) (w 0x25f618f897c926b 0x4ea556c51b1559 0xc7c1df4e3d80fe 0x39062a686e69c7f)) (q (w 0x2d9a721c63116d1 0x1a2428985451b02 0x360623385a696cf 0x169a507c567141d) (w 0x2bc2722c4970a22 0x11dc2ca4af18d4a 0x36860868da09c8f 0x191c32784690c75))) (q (q (w 0x39263148cdc88d3 0x392e30884930c9d 0x2cc2726c50d1225 0x12742d24b318a92) (w 0xd7c4b44197832e 0x37de2228df69c9f 0x360a231c50108c5 0x1a444a74d838a2e)) (q (w 0x288634a8a20929f 0x25026d0c50d1b41 0x146c3dd49418a22 0x2d5e2fa8b568f77) (w 0x316a728c5f51695 0x1a745cc4e538bea 0x347e3478d1e9733 0x367268ac68d1a29))))))) (q (q (q (q (q (q (w 0x1a1c6014d9d8882 0x34863538d209807 0x2faa6a3c51b1a8d 0x1a9c4a14beb8d22) (w 0x37b60c88dec9287 0x1f226d5c5011b55 0x1b041b647c98a22 0x1dce34f877286db)) (q (w 0x33e272ac5f50955 0x14344bf4cf98d4e 0x395e2828d2692ff 0x29da4cbc009132d) (w 0x1a745ed4a778d42 0x29362808a4c97b7 0x3192654c6911951 0x1a2c5d64c658cbe))) (q (q (w 0x30be3458c2e975b 0x2d7a4f7c23f13dd 0x10bc2c34b5f94d2 0x19ac2f845838b06) (w 0x17dc5e045878bda 0x17c603589968bdb 0x2d7a4cbc68b19e5 0x9c4b14b5f8d22)) (q (w 0x17ec4564bc1883a 0x17d43f64cf38bf2 0x6ac49b4e598fd6 0x39760dc8c4a9cb7) (w 0x255a4fdc5ab13f5 0x154c07683651622 0x15ec37f4b118d12 0x397e330865f0c6a)))) (q (q (q (w 0x84a730c1b305a5 0x1aaa731c1db00ae 0x76417846ab8d36 0x1b0c2a089569ccb) (w 0x1f163d287c492af 0x2f9a223c4470dd1 0x12642d34e678a9e 0x12a407d84ea9cd3)) (q (w 0x1d7e3af828e9cd7 0x39b6183830905d9 0x984529ca530bbd 0x4040934e6f84c6) (w 0x39ce350867c9ce3 0xd8c3744e758d82 0x15242184e778c26 0x167a73dc5391cf3))) (q (q (w 0x13a273ec4970a22 0x2407a4e7f81f6 0xfac4f24e81801a 0x136c20484d69d07) (w 0x12cc27e44099292 0xaec1784e858d3e 0x291425d4e878206 0x3a2e39d81b69d13)) (q (w 0x4fa67bc0e319ed 0x37aa746c10d01a6 0x34046ea4e8f8202 0x512680c0e70d22) (w 0x3892748c5130332 0x882749cb8d0cf6 0x159c41f4e958556 0x164c74cc8331d2f))))) (q (q (q (q (w 0x3a760f582209d37 0x3a7e1dd821f0289 0x145c74f807f0451 0x9ec51c4e9f81ce) (w 0x3a7411d4ea18476 0xb0c00780671266 0xb6416f83550692 0x3a7674980e70d22)) (q (w 0x7041ac83491d41 0x3a8674e82190372 0xb7469a8b2d0e0d 0x86c0a080491d42) (w 0x3a7428b80e70d22 0x3c03389b08e0f 0x39c34882dd0586 0x1c1c74f87071d26))) (q (q (w 0x5f440747079d3a 0x36042d04e938fbe 0x1a7c2bc84fc9b03 0x124c2a585a29d3b) (w 0x3a8627f8dce9d3f 0x41a3ccc5210f31 0x3a8e17782ed006a 0x3a96024804d09e9)) (q (w 0x3a9e01e804109e9 0x2b5635183f915a9 0xfc2754c8e10ded 0x15b449e4eab8f22) (w 0xad41684ead8ad6 0x198c33b84da9d5f 0x3ace29385809d63 0x79275ac0f709d1)))) (q (q (q (w 0x21c275bc7170e96 0x161275cc86f0bea 0x236417f4ebb8a4e 0x2e5e2d78b969d7b) (w 0x3afe44c81ab108d 0x3b0612a824b0c91 0x3b0e030870b0e3d 0x78a604cc090369)) (q (w 0x1aaa0f1c7530e8e 0x159c37d46ab8cfe 0x184424786449d8b 0xecc1ba87429d8f) (w 0xd2c5734ec9875e 0x3b2e23087f695cf 0x1dfc4018c3f0b21 0x1c2c2c6855f0b32))) (q (q (w 0x178430e83ed0e0a 0x200474385ed1776 0x5cc2d585f70d3e 0x132c20b459183b2) (w 0xf0c2c686430ffe 0x17842c883e907da 0xb846fb85bd1776 0x76472a81a3035a)) (q (w 0x1a7c40487fb1002 0x265c33786950d42 0x3b2c40385f70b56 0x17f44858c4f1c62) (w 0x20141ac868b123a 0x16461ac86c1163e 0x1c2e17886590bbd 0x1dfe0ef838113ed)))))) (q (q (q (q (q (w 0x12d4353811509ed 0x3b2e305864e987f 0x11142234ecd892e 0x1ba43618558888f) (w 0x6ac1694ecf8dca 0x390e7218a7a9da3 0x88a769c077001d 0x267276ac229003a)) (q (w 0x5d4407499d8cea 0x66428485a69daf 0x3a94753804e9db3 0x44c17e4edb8222) (w 0x2aa276ec67b0cda 0x8cc1c64aa98226 0x3b7e0d882ce871b 0x1892770c50d1389))) (q (q (w 0x7a45014ee384c6 0x2d0a772c2f91702 0x25cc3844ee781c6 0x3bae12c80949dd3) (w 0x13526e9c6a51ba5 0x3bb61ed80e50a2e 0xf6c26a801b0831 0xacc08082ee9ddf)) (q (w 0x2e5e3528b969de3 0x2c82779ce991189 0x1e341f84b218cf6 0x44c17f47978f2e) (w 0x50c06181449deb 0x3be60ec89f69def 0x1a6634c86810d5d 0xbf2357c1d90429)))) (q (q (q (w 0xbca685c2fb1a16 0x3947484efb8de6 0x3bf607281449d23 0x1c0277fc19b0b4d) (w 0xfa42c34f018d3a 0x1c6e38d8eaa9e07 0x29ce18183e914e5 0x3aae178865b14dd)) (q (w 0x28fe2e48a3f0b8d 0x1972782c4a90cb9 0x37409d479b8f36 0x2bce0248af29e0f) (w 0x3c2608680d50281 0x3a785c1130285 0x2782062c027018a 0x34024f0c5670202))) (q (q (w 0x11544f24d01857e 0x3c3653582ec93cb 0x2f3e0808bcf14dd 0x34c2750c4ad1d41) (w 0x3c3e2a28689095a 0xbca788c2bf05f5 0x3c565ab8f1389ca 0x3c5e12282490b7d)) (q (w 0x3c66190832d0eb1 0x2ea278dc07b083d 0xec278ec2b5056e 0x30744e74f1f830a) (w 0x2fd41f74f2183b2 0x3c6e2868f1a97eb 0xaec498c70f1261 0xdcc07b83029e47))))) (q (q (q (q (w 0x76460e82ec9e4b 0x3c9e08982f8983b 0x3c32794c55f1e19 0x7641bd8f211e26) (w 0x35d60268d749e27 0x1b5210cc2190b95 0x68c16a4f2b8d6e 0x3cbe2b3858e9e5b)) (q (w 0x50a798c0e1027d 0x6ac1674f3380c6 0x3cde24f84bc9e6b 0xb3a79ccbb50ea5) (w 0x187c37a4f3b856a 0xf342e04f3d8ad2 0xfb45ab4f3f835a 0xddc05d41db83b6))) (q (q (w 0x3d0e13487589e83 0x28ba637cc6f0255 0x1c127a2c75303ae 0x6146f34f4786e6) (w 0xcc0188eaa9bcf 0x1d3c3a24f498202 0xddc3ab4f4b83ca 0x15346ac4f4d86fa)) (q (w 0x2a4e0758a929e9f 0xbca7a8c40b0b95 0x1fc5b14f5383a2 0x3d5e32885de9eab) (w 0x28ba7acc5611279 0x80c4fb4f5b820a 0x9b42ef4f5d875a 0x3940a04f5f84ca)))) (q (q (q (w 0x356e2868d5a9ec3 0x3cc27b1c4770831 0x61c6b64f318316 0x3d9651888f49adb) (w 0x3d9e02b80ff024d 0x12ea7b4c017042d 0x116c31344bb8796 0x116c6504f6b96ae)) (q (w 0x3dbe34e89e29edb 0x1b527b8c6b90dad 0x116438d4f738c02 0x37fe1ac8dfe9eeb) (w 0x3dde29d854b0861 0x30ec625802501e5 0x3dee02b81269ef3 0x2eb27bec37316e5))) (q (q (w 0x368c43b4f7f86b2 0x20d27c0c86f102a 0xdec37b4f838326 0xd9436088269f0b) (w 0x10a27c3c93b19ca 0x4c67f4f898ad6 0x3aa42ed82f29f17 0x1a9435088b89f1b)) (q (w 0xcbc16a4f8f85fe 0xd0a7c9c1ab1f23 0x6142cb4bd397a6 0xcb40d882d49f2b) (w 0xfc43c78bb29f2f 0x3dce19a8f729767 0x2e827ccc497082d 0x15d42184f9b86c2)))))))) (q (q (q (q (q (q (q (w 0x25be06f896e9f3b 0x217261bcc370b0d 0x3e7e431886519c6 0x19726f0cde10ea5) (w 0x4c7b44fa18616 0x1e5e22d87969ed3 0x1fe440585911019 0x3e8e1ca82fc8b23)) (q (w 0xbf27d2c1f70bdd 0xafc4c64fa79596 0x3eae0c689349f53 0x3eb60d2832d05a9) (w 0x17427d7c6bd0851 0x3ec60d582b3034a 0x3ece31485af1bf1 0xc0a7d1c6a11f45))) (q (q (w 0xd7c4334fb58d42 0x182c2e54fb7902a 0x3cee1948f3a9f73 0x3eee41e854d101d) (w 0x20aa7dec1a9126d 0xc3432e4fbf929a 0x1954369430d85da 0x1d863b0882a9f83)) (q (w 0xc7c7e1cf2d15f1 0x24fa7e2c60b1276 0x19ac5bc89e30622 0x1a1c7dc85c704a2) (w 0x3f1e3608b1f0c16 0x3eaa694c51b1a51 0xe545d54fab8a9a 0x2ea42ef4fc98d42)))) (q (q (q (w 0x69419c82d49f97 0x3f3e3148f009f9b 0x1b647e8c43b0c0d 0x1a742d787289fa7) (w 0x1a841ca87029fab 0x178e0ec85e29faf 0x14e42a484250861 0x214c7e488549fb3)) (q (w 0x19c42e34fdb90ca 0x3f7e30c81ca9fbb 0x187432c8c450e09 0x3f860ec85e30bc2) (w 0x19727f1c5af0b8d 0xae41864fe58572 0x3e8615c8fa0861b 0x20f27f3c43519fd))) (q (q (w 0x1aec7f24fe9943e 0x3fae48187f49fcb 0xf42468c68f11a1 0x1d5a7f6c7750f02) (w 0x9945b94fef86f2 0x2d147744ff184d2 0x3fd632a86d49fe7 0xb72431cfdb10c5)) (q (w 0x3c527edc2bf168e 0x17b40ec861d1e8e 0x3d1e03f8aec9e2b 0x29627c1cf83101d) (w 0x6f46f14ff783d2 0x37160de8dc49bc7 0x3fe6350897316f1 0x1182171c2e31055))))) (q (q (q (q (w 0x24ca7fdc359189e 0x3ff61e383c1071e 0xd345b489331735 0x1a2c7ed4b9b9ffa) (w 0x19bc160839c9fb7 0x3f6c34582dd1fff 0x400e30086d8a003 0xb3a802c3310db1)) (q (w 0xcb43ab50078caa 0x401c36b50098642 0x3d52806c5bb2017 0x37245ab4f558a36) (w 0x10d43c14dc991ee 0x3d1e28d8f468f07 0x3fce36086a11fe5 0x203a807c61d0e09))) (q (q (w 0x6243ef497b92f6 0xab41145011901e 0x405619283aea027 0x32fa68fcd1f1f35) (w 0x296c4a54cbf92e6 0x26324a5c39b12e6 0xa8411d498d83de 0x3f5c4164f9b852a)) (q (w 0x292280bc6c1105e 0x1ff280cc68f0382 0x11b437f501b8b22 0x160280ec40508d6) (w 0x407e5d58a7b08e2 0x279a772c9731dc9 0x3b1c372864f04ea 0x3b1e3458611091e)))) (q (q (q (w 0x2632810ca1312e5 0xa0c4ad498d857e 0x2e2e5c5887492b7 0x374a76fc32d1dbd) (w 0xa843235023858e 0x19e459e50258c52 0xafc6e950279ba6 0x40ae46d882ca053)) (q (w 0x40b61558df51665 0x7046f789330455 0x7ac0338220a05f 0x40ce3528b48a063) (w 0x88281ac51b1b85 0x189281bc9e704e6 0x2834417462584da 0x40ee60683aca073))) (q (q (w 0x339430586871fb9 0x3b540e782229fbb 0x25b64b69026a07b 0x409e16882450369) (w 0xd2a81fc1931419 0x2bde7fe8af70526 0xbec110824d12e5 0x3e9c5a74ffd8d42)) (q (w 0x2bda820c2bf14d2 0x9245fb4af78326 0x2962822c26d2087 0xb5c81b4e1d9c3a) (w 0x2408780f2a06f 0x279c55a40f38186 0xafc70e504785ba 0x4126202841a9c3b)))))) (q (q (q (q (q (w 0x404a389c1bd0e25 0x18b42f5501380fa 0x4136319864aa097 0x3d52827c6190475) (w 0x4924a9c07f12a6 0x296c16c505182ee 0x1340ff505381be 0x17042d58838a0ab)) (q (w 0x416628f86b0a0af 0x416e6f884111845 0xb7416c82c11255 0x41760c288da9257) (w 0x3a82fc5671189 0x1bda830cb071dee 0x6446a2506384d2 0x3dbe31a8f6e9a8b))) (q (q (w 0x419630683d50b95 0x2ca2833c5af14c5 0x9dc38250698abe 0x279c7cd86310452) (w 0x1562800d00106a2 0x41b6225906b8a4e 0xd2c1ad86311471 0x40ee1be903a86b7)) (q (w 0x107421084650809 0x41c630e8586a0df 0x1732839c37b11cd 0x11f283ac65f0cd6) (w 0x2ba40075077830e 0x41ee13881fea0f3 0x2ffa5dbc31f176d 0x41fe178907d84ca)))) (q (q (q (w 0x123c32750819de2 0x42160809072a107 0x106a843cde91a39 0x3a0a844c05107d2) (w 0x7845164e8387da 0x41c61f4907083c3 0x37cc1628acf11b1 0xb4c19681b4959f)) (q (w 0x1c5c7a641b585a2 0x423614483b0a117 0x423e45388fb15f9 0x1ba4848c6130475) (w 0x3fbe1ba8feea127 0x1a1c672867114c5 0x425e4b9901ea12b 0xb5284cd04b0475))) (q (q (w 0xacc47a509b8022 0x427e1228bd2a13b 0x2b2c1df50a1860e 0x1ba4851c2ab0c26) (w 0x429e1a986e6a14b 0x25627d8c1a91f61 0x42a61e383c104e6 0x2c7a720c35f1c81)) (q (w 0x16745d650ab8ce2 0x30622cec359173e 0x30c17f50ad8306 0x2b8e33f8ae2a15f) (w 0x342a858c31f05a9 0x10c2859c2fb1466 0x3f343eb50b58a4e 0x42e61ac882aa16f))))) (q (q (q (q (w 0x20aa720c67f1c81 0x18c466e4997932e 0x1ee285dc35306ce 0x161a4bec2d512fa) (w 0xf9c20d50bd8c56 0x81e1038936a17f 0x193260bcc171c61 0x1d478350c18c56)) (q (w 0x171c7ef85cc9e0f 0x2f1c3234fdf8d0e 0x430e67486291c62 0x43161ee81c90b99) (w 0x2c7c32386c317dd 0xf546d38430a18f 0x369e2e386c3189a 0x432641b85fb1051))) (q (q (w 0x37ca531c68714c5 0x24cc11450cb858a 0x300c3388da6a19b 0x369e3058687163e) (w 0x419a717c6371c5d 0x2472833c68f0382 0x369c41b506da0da 0x43461fa8586a19f)) (q (w 0x2da41ae88cb1c5d 0x434e72e8aca9c5f 0x2cca86ac1011059 0x7a481e50d78c5a) (w 0x436612e90b6a07b 0xefc86dcc031899 0x431a86ec1c71596 0x171c128824b088e)))) (q (q (q (w 0x182c2d785c9147e 0x17e443f88810d0e 0x42f2863c2010bf6 0x184c81250bd87ea) (w 0x27ce1ea89f2a04b 0x20ea860c4832181 0x1d8c84946978d2e 0x424e37386710d8a)) (q (w 0x437e309824d0c8d 0x14d275ec6a51d79 0x54e332866102a6 0x20ea6a4c62b1a91) (w 0x9c432350e18cfe 0x1a5e8708696a1c7 0x12aa870c4830861 0xdec77c44ab8bee))) (q (q (w 0x439e3198644a1cb 0x1c0a871c27b21c5 0x33744b9862f216a 0x247437386130c22) (w 0x193a85ac6a10d82 0x5dc40e50e98496 0x1b0c2a086eaa1d7 0x43be0e89070a1db)) (q (w 0x19c436287630475 0x8ec1828742a1e3 0x337431b8352a1e7 0x43de23c8594a1eb) (w 0x413a87cc7172011 0x19c451f504f8d8a 0x15c09450fb8dc6 0x43fe4d78142a1fb))))))) (q (q (q (q (q (q (w 0x413c3745101960e 0xda2827c3530dce 0x153482751038622 0x2bc631b8af0a09f) (w 0xb3a882cf9d0b41 0x14c40ad5107834a 0x3bae2268eeaa213 0x3a1256ac50515a9)) (q (w 0xafc5c64e858afa 0x315e3518c56971b 0x3b9a554c5031551 0x13fc7874ee7857e) (w 0x24a60ae89289e1f 0x3b6a4fdc5f713f5 0x140c7844edb8a1a 0x431634790c49e13))) (q (q (w 0x309a3b1c6a50ec5 0x17e43574c278486 0x3ba63508ee88d5f 0x413a634c6a318d1) (w 0x1a44204504f8d0e 0x3ffe15f8ffe8813 0x358a7f9c2351fe5 0x77c7374d639d9a)) (q (w 0x1a2c1b289449cdf 0x3e2e0198f8aa217 0xd6a886c33d1515 0x15345d6435b86be) (w 0xf54218510f86ca 0x444e13a823aa223 0x1b9c37486c52121 0x193288ac3532123)))) (q (q (q (w 0x106a88bc4830c66 0x39ec671511987ee 0x4476437911b884a 0x2b8a88fcdf50c89) (w 0x19d41814ae38d36 0x19c437551218cd2 0x4496034841ea247 0x4412893c1a905a5)) (q (w 0x15ec57f51059b02 0x423c57fd1051cf6 0x6143f9508f914e 0x2a0420d510582fe) (w 0x44ae0bf8cd4a253 0x44b6345835115c9 0x156413985270e09 0x33943058ec70c8e))) (q (q (w 0x2c7c4f386311b46 0x6645cf4da38d82 0x3e6c0f482289d8f 0x1a2c615835113ce) (w 0x44c64f3892aa25f 0x33cc42585f51099 0x1fdc2fc8806a267 0x392621c8e48a26b)) (q (w 0x214642885f91171 0x27c478690ef0df5 0x352421851378ace 0x279c3188644a273) (w 0x1b046d18b1f092e 0x19e417e4da38c16 0x94451f513b8cd6 0x25ca128c5af1a0e))))) (q (q (q (q (w 0x22e2812ce31204a 0x217a89ec8b30bea 0x229242ec85d0bea 0xdcc37d4925924a) (w 0x161c33c861d0606 0x13a41f480f70bde 0x44fe2b386a513e2 0x193a8a0c9af12d9)) (q (w 0x450e1d98283143a 0x37c2898c68b2261 0x201a6f8d13100fe 0x8ea8a2c8050bea) (w 0x2f4634589e717a2 0x39dc5e8829521ad 0x19c433186e6a1af 0x25cc86f90b4a28f))) (q (q (w 0x25f285ace310c52 0xadc169497d8356 0x452607d8124a1bf 0x3e5c16a81b30fa9) (w 0x79e01881e6a297 0x14447ef802519c1 0x33862d783d913ae 0x3f7e30582511275)) (q (w 0x25728a6c54f0861 0x35628a7c0d90962 0x38bc47e4d598aa6 0x454e316864ca2a3) (w 0x2a1c8aac02509a9 0xa5c4ac43e587ca 0x278c41f42978786 0x14f42a786a517de)))) (q (q (q (w 0x283c2c9855f1062 0x12844184bef8942 0xecc10682d4a2af 0x456e3529092a2b3) (w 0x455c3449159063e 0x2fbe415812b17de 0xdf42a988fd10ed 0x1d0c80488150762)) (q (w 0x1c5c18f8321065e 0x49402e915901f6 0x21a43448f670256 0x2fbe2508bef10a6) (w 0x1a243608b7f11d1 0x2fbe5f7882896ff 0x1b3c2c98567121d 0x23f2487c82f0ba6))) (q (q (w 0x20c441f8e2f0d12 0x243e5f7890ea2bb 0xc7c7db90d916d1 0x266250809897df) (w 0xd7c14b8a010dcd 0x1f7c40786890ace 0x321c04c883122ba 0x5e40c181730942)) (q (w 0xdcc5474099921e 0xc0a14bc3af05a2 0x116c38d490f8562 0x2b2c0fa890e8e37) (w 0xc7c1ae8b6905a2 0x2643fa490f8d4a 0x207419791588133 0x28062a2855310fa)))))) (q (q (q (q (q (w 0x19d417f86131495 0x1b9c3748a8f8ce6 0x456418f86a5228e 0x20c43448a01105e) (w 0x20a409580f70942 0x494416882b0132 0x3ede2fd87b89403 0x346c8a38a8f0dcd)) (q (w 0x2a3e2a286890d4a 0xdcc1d682850fa9 0xb5415881a905fa 0x20d4547831f05a2) (w 0x21fa547c6a51f5a 0x431c2a2897d1fbe 0x20c43448a8f10fa 0x3dc2508f670132))) (q (q (w 0x39a2547c82b0d2e 0x15143ef8e698a22 0x5cc04c9157106a 0x2a3c093805f1402) (w 0x238c7ba84ea951f 0x20a27bac65b056e 0x15147344a8f951e 0x21b443381810fc2)) (q (w 0x28040b98a8f10d2 0x135a500c4a10132 0x2a546988a8f81e2 0x431e34486c3095e) (w 0x1b9c4ac81f52241 0x26441a50d98786 0x436648790d8a2b3 0x17f430c8fb7106d)))) (q (q (q (w 0xe3c5b4823b1a36 0x1a2407b90d90726 0x33843f546198a8a 0x3dd416981ab1cd2) (w 0x1864093805f00ba 0x20ac7b385450ba6 0x17c3ef46199052 0x66c3f5c12b1052)) (q (w 0x456430c8ce182e6 0x1866500869722ae 0x40aa34bc3a317dd 0x151434b90a902e6) (w 0x21a44368f670d12 0x280430c884110a6 0x201230cc0990942 0x1a5e16a81ab1fbe))) (q (q (w 0x1ffc2a2868922b5 0x1a2434b4a018942 0x200c25087ff0a8a 0x18643fb87f90132) (w 0x1a5c18f8a008d2f 0x186404c88030ff6 0x3b5412a81ce8133 0x9cc11d46198446)) (q (w 0x1b9412a82228d2f 0xbe433a83b91596 0x28065cd81f11ba6 0x2fbe15590a30c9d) (w 0x154c40e8a0f104d 0xcbc76ad0931a37 0x21927b3d0250d4a 0xeba7bac85b141e))))) (q (q (q (q (w 0x3c960bb90511e4a 0x3d9c16882b11daa 0x40940f886a51eea 0x154c46b85929dab) (w 0x21f444390930ace 0x40948ab86a51daa 0x4ac1418cb49dab 0x61441a4cb58766)) (q (w 0x7c416a81a3196a 0x221c4ee913e9ecf 0x20aa7bac85510fa 0x3b5418f8f751ece) (w 0x16fa76ac1f1204a 0x3cb465a4f67984e 0xcbc5468f24996b 0x16bc0e18a869e4b))) (q (q (w 0x161c46c8a72950f 0x233437a83730c3a 0x1a942b3913f0ca6 0x29ce76a809891b3) (w 0x29cc76ac6891061 0x153440c4a738942 0x9fc1cf4f2d8a8a 0x451c36291210bd6)) (q (w 0x3cb40f886a50dce 0x3dc65a831f1eeb 0x7c479284a1024a 0x10342d14cb58d4a) (w 0xfa4276855f0b42 0x3dd48a380f7167a 0x161a59ec4a11e5a 0xfa411285a30c82)))) (q (q (q (w 0x238c27580510abe 0x20da112c65b024e 0x303413f914b172e 0xc4441f839f075a) (w 0x3dc07f830306e6 0xac432a81a3044a 0x2cf418f82d105aa 0x1a940f88f251e5a)) (q (w 0x89665a81730942 0x1b8c407825721e9 0x3cb411288fd0d82 0x7c435284a11e4a) (w 0x29cc04c882f1056 0x452a112c4a11daa 0xe9c8a54a73a012 0xc8c5704b3d86fa))) (q (q (w 0x129c35e852495c3 0x6c43ea4b978ad6 0x199c5004cb585aa 0x49407b8dd3121e) (w 0x8944158b9b02e6 0x4c2e040998132 0x26604c882c844b 0x1fd20a5c7350295)) (q (w 0x19e46f940998132 0xfa430e83730be6 0x13a42768915119a 0x3c0c5e745c18d4a) (w 0x3d4c0808ea90c3a 0xc1c7a546678202 0x1bb41328f49048a 0x24dc77882f11ce2)))))))))) (q (q (q (q (q (q (q (w 0x2452487c1010566 0x280650c8deb21de 0xacc49b8c79121d 0x174c738882b0202) (w 0x8fc1d940998132 0x280263cc32d05aa 0x305a500c5670202 0x2643fa4c179c5e)) (q (w 0x159c46691368133 0xbc401c84ec9ba7 0x154c8534e2f820a 0xf7c2184f038d12) (w 0x3cb60f888d887bf 0x42a27a4c185075d 0x15c38d4f538326 0x1c6e09484ed122a))) (q (q (w 0x3d4a7bac0ff21f9 0xf246774f5386be 0xebc1bb874299df 0x42ec4b44fdf8766) (w 0x428e25384e8a127 0x41c44f850a78ad6 0x273c46686fb03a2 0x27da838c37b0ace)) (q (w 0x139a854c38103a6 0x42c8114b099612 0x43c776800ea047 0x233458486faa1b3) (w 0x43be2a289349613 0x3cd287ac1991589 0x1a1c6834ab99572 0xf1c13b8b68a1fb)))) (q (q (q (w 0x184c5655121878a 0x357a89bc3bf0c9e 0x1a2430583d91b7a 0x14f425784d29b7b) (w 0xacc732513f8d12 0x456629e88fc9ccb 0x2f1e48e8bc7077d 0xaac5e3831f0dd9)) (q (w 0x396c41b515b8d12 0x1bb418f8b1f22bb 0x20bc360915b1052 0x407c7219158a2b7) (w 0x137c1c5882d0d42 0x4566377858b0d12 0x16024c5c98b1d71 0x1c1429e86e11b2e))) (q (q (w 0x365e0d58e548b03 0x4566417915b22b1 0x9428adc07f1361 0x195c27342518c16) (w 0x1fc4245864aa2bf 0x2c0e68760a2c3 0x407c337831d02ae 0x232c1558299189a)) (q (w 0x1b0458f84df178e 0x132c2c5891d0c26 0x343c85c88fd0a7a 0x16ac677400b8d12) (w 0x3e7c47484d310ba 0x390c2c0866d19c6 0x313411d88cb0c62 0xd641ae834d10be))))) (q (q (q (q (w 0x55e3448c170d9e 0x407c4158ffb18c9 0x14f43608b1f1196 0x55c48e861311fa) (w 0x2c34484df0b16 0x8d411b83a08017 0xd744658e4282af 0x1606257867c863b)) (q (w 0x16c41b483130cf9 0x14f42578ce316fe 0x1b043448e31203e 0x184c126864a8ec3) (w 0x219c1978814978f 0x1b9c7818760982f 0x407c53d853d0c62 0x2f1a3b0c6c10d12))) (q (q (w 0x8d45304bc788ce 0x185e30b843094c3 0x3082677c65b13e1 0x154c6ae4e4384be) (w 0x1b0c1ef4d5d8d12 0x43ba781cce51fba 0x15144be4f9f8332 0x20ec41b85fb1fbb)) (q (w 0x11c43254ffb9052 0x2da4626904ca2c7 0x25cc3b0434d869a 0x2f1c4f1504d8d42) (w 0x2f1e31786a119ba 0x2e528b2c5751651 0x7328b3c5450a22 0xd6415f8c4b173a)))) (q (q (q (w 0x45ae07382dca2d3 0x492763cec70fe9 0x45b62a28e4502e6 0x45c6416916f8202) (w 0x1a2473b91691d8e 0x137441f4ec78a8a 0x39f28b9c0e70a26 0x329c8b384310aea)) (q (w 0x45ce2a29173101a 0x10c28bac51109b9 0x2c448b381551b32 0x45d406d8ca70a8a) (w 0x41444134155a25a 0x2c440808155110e 0x5560aa883e9b33 0x15146b3867b16bd))) (q (q (w 0x42465b4909096bf 0x44de1558483226d 0x1c4c7cd8daf0475 0x1b1630586710d8a) (w 0x1b8a389c3971aa1 0x151434486c30c32 0x8d4155903c9aa3 0xf4c5be883e9b5f)) (q (w 0x3d1e2a28e7d1e8e 0x203481ecca71f39 0x3d1e2a28e7d1e8e 0xc541b490bb1059) (w 0x1a2447e84af1b2a 0x329c218854516fe 0x18c441f4369907e 0x39dc5e882951666)))))) (q (q (q (q (q (w 0x254c00751678a8a 0x73c25784d701aa 0x254e2888eed0b12 0x6723e6c7470f99) (w 0xa54156895906a6 0x11c42358b331eaa 0x15143448e451cfa 0x1b163628f0292b3)) (q (w 0x1c4a5f4c51717d1 0xdcc80746398c72 0x1c4e0808bcf1582 0x3c2560c5111725) (w 0x12342cf4b938186 0x7a45b44f038a22 0x1b9c18f82d0a01f 0x366c6e751758d12))) (q (q (w 0x151434483df0c2e 0x366e2af84ec8c2f 0x2f426e7c57b1edd 0x366c3894f6f9cee) (w 0x42c448e47138202 0x16ac0d585bf0bfa 0x154c66e8c168b7f 0xc7c48e86e70c26)) (q (w 0x78a66ec6c10d12 0x45de32d8d9b9dbe 0x20528bccd7f173d 0x2b84764517b82f2) (w 0x45f614283b09d93 0x203a3cec79d1d91 0x2b841d94ec982fe 0x4f42588cd8a2ff)))) (q (q (q (w 0x17f455c518189ae 0x1a2437388e9063e 0x2b12474c6c10356 0x21dc2c98ab982e6) (w 0x21c28c1d159110e 0x16fc594882f1f92 0x157c74c85fb0d82 0x1a2426f8e5b2306)) (q (w 0x20fc00588548b7f 0x20ba2dfc8290b7e 0x20fc7e4c2cb0016 0x46022dfc5bf2307) (w 0x20b28c0c5171dda 0x159c2c98173158a 0x20aa8c2ce5b105e 0x4614417856722f2))) (q (q (w 0x3bb468051799052 0x20dc8bc85be9a03 0x154c47445bf906a 0x17ec7c9883f101e) (w 0x20e2474c5bf1052 0x164c2af8b291e2a 0x2c44360880f02fe 0x449278ac82b107e)) (q (w 0x3c5441451258a2e 0x16062c0901e9e2b 0x160280fd04d10a5 0x1b0434486a1057e) (w 0x20b472489730b62 0xe8c26f8b7f203e 0x1a8421c90968b03 0x160429e882d1056))))) (q (q (q (q (w 0x23a478a883f09be 0x80c72845818b7e 0x9a422d8bb28407 0x29ac17689f10bb6) (w 0xdec08288cd0df6 0x4f2082c5671c36 0x3842a9914f21b2 0x20b4407851700f6)) (q (w 0x164c0b98e031c0a 0x4142b388291f26 0x205468087f291d3 0x2c4441548139026) (w 0x5fc042881316ff 0x4144748a97030a 0x20d441b85bf0b02 0x16fe8a48c6e8b03))) (q (q (w 0x1c6a409c74322fd 0x1400081db01fe 0x1662988130b7e 0xddc37982031711) (w 0x80e2d583b3075e 0x3954272820516ad 0x1ba42fe81250256 0x15ac2b68203063e)) (q (w 0xdf48be4203800a 0x20ac8ac883e8b7f 0xf647e2471ba306 0xd641ae90fa9027) (w 0x23a649d860b0d12 0x136c325848b07bd 0x1ff43f180e70536 0x191214dc8d702fa)))) (q (q (q (w 0x37fc14d859508ee 0x23a442a8b111ede 0x1b0c37a861d1026 0x339449d86730d6a) (w 0x1c6c2b3860b0d12 0x122e1a68e668537 0x1bd430e90db0c95 0x182c2458b1f0d6a)) (q (w 0xa6c2c78477105e 0xa6e2c0871b0ace 0xecc23b82830c95 0xb5c26d448b8b2a) (w 0x458226dc68915f2 0x18cc1d98283051a 0x3e1c0bf84db07be 0x1b3c35988651ede))) (q (q (w 0x19cc671860b0b66 0x24ec18f8ce50d86 0x18ce723864a89b7 0x122a359c8131055) (w 0x159c37a861d1d92 0x204c26d86b31622 0x339449d86b5063e 0x20fa245c60b0942)) (q (w 0x11dc32584310c5e 0xc7c1d985970506 0x14f4305808502fe 0x1a24607848b0a9e) (w 0x3b242c940858c16 0x122c2a980850ace 0x21641a85810536 0xa6e3f9817d0fb5))))))) (q (q (q (q (w 0x122e28b807b0841 0x3ad226dcdc3001d 0x145c590454f893e 0x7dc6f94581a2d6) (w 0x1c6e0ec870a8d67 0x25423edc5171abd 0x46023f1c2b101ee 0x153e28b84d70a9e)) (q (w 0xeca409c05d1a21 0x1bd2474c3330516 0x194c46686258c4a 0x2c8607084d495f3) (w 0x2c822a7c0e10a9d 0x209c1ec85170aa6 0xfa427291289643 0x303e2c580849767))) (q (q (w 0x20fc637c3a322b1 0x37fe0d189369a03 0xc7c1b98a6b05a1 0x164c0b983c7078a) (w 0x20ac60782ab1a02 0x221a680cc0f0e0e 0xc7c8a54e1ba2b2 0x154c88a86e704ba)) (q (w 0x20bc41b817f101e 0x34042c986c10d12 0x392641f82b31c5e 0x20ac0bf8b11101d) (w 0x39242c98d01105e 0x3924082882e9c93 0x1a843b04e499a02 0x445275ac83f105a)))) (q (q (q (w 0x3ad4407839b0aa6 0x44ba78ac689105a 0x3bdc5c24f8781ce 0x219c03f8e0f1b86) (w 0x153c4074b859222 0x2e140bf880f0aa6 0x1284724859302e6 0x153e6808c0f0d12)) (q (w 0x2e161ec85171b99 0x303c2ca8d0188ee 0x3406680858e9b87 0x124489f84850861) (w 0x1f741ec8517170a 0x303c680854e890b 0x1c1e383882a8a9f 0x3bdc07284db1059))) (q (q (w 0x5cc28b807f1c1e 0x40e0818f5a89b7 0x44c2680c707105d 0x450a6e6c82b01ce) (w 0x182c3608b1f063e 0x29de53b882a9c93 0x20ac6e682bf1fe5 0x154c6714dcd905a)) (w 0x27ce33b89f29def 0x340660791591a01 0x7adc6c122e9 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,172883549018029115284711195503370193575961),(3,8412530502476195242009),(5,5172640910973475265737183487254580),(12,68725181653069),(17,125355601207437),(39,7932847631706153353351),(55,792726454156796037),(66,9335061424722827747415),(67,468430992672219143),(72,68009641365164960433545370),(75,4422080338314117699579800034803847),(76,1139537711398584407),(77,788210208870621316),(81,515045322516465967765447049350),(91,7674638256169058181253),(93,69826370846779),(98,108312298430598),(99,98416291004548),(121,7822243731756700311687),(129,1787976884513071108),(130,572010484829003831),(144,4021840617514677665836),(164,4021840617514879008812),(165,1769964135472398363),(168,9224371956933029240979),(169,9039904516195933970589),(170,76472970819349933150503038),(171,139650796011693),(199,7121298999746992775313),(203,1013431976445812881),(218,88255274473445787856863236),(237,4464575992130506661895),(240,255033179546521786635035754500),(241,17531416839961858464342022),(243,10847144912193109417993),(257,189337173157071174381895406344287610059348850340241433),(259,472908201000771623),(260,220698924347031577),(268,8707894634869595381927),(274,3837377684772436910085),(281,220455974060076),(296,76473561142190686250369192),(297,13825794191),(307,30239925592079),(309,990910679573176468),(328,468430992873758767),(331,74355690090206354200764448),(333,5756068777312087449624),(350,14646976032994075500562),(364,103366241058964),(369,1139516819335446580),(371,9408974506756511072358),(372,30238717452307),(380,104465886920854),(384,99517413433477),(390,441397847418920998),(391,34088551653395),(398,1148557009710751933),(418,1022374296796299300),(419,5111771402567281864138860839272596),(421,106115557081245),(422,9335115465172194959549),(425,139100905914525),(429,9408866404422468894877),(436,626465669814996564478738284598),(437,1135012671898681500),(438,9408969986663605567636),(440,9002984003701568995476),(451,1432213955031851062),(453,106115690905654),(454,4648863265240792809516),(462,77078356160941473930887350),(495,1031444175731146949),(498,8449626720235536687237),(512,8191327264457945718919),(516,8117526774614909689990),(530,1148557009711014095),(532,224306412503116),(540,140204712566957),(543,1071986467445186736),(547,139101979844796),(558,38387453479846891496267846),(560,106115624304809),(561,125908847091925),(564,1144044063160664238),(567,1035945575395221638),(573,53331481591825),(578,626466878740649526128678240272),(581,959381082993795217),(592,712789),(597,486445391383175204),(605,55531042127949),(618,990910679573102740),(621,959359639630561313),(622,9408979012007151444116),(634,999917878962077846),(637,123709488226454),(643,136905574064343),(652,140204444647649),(657,76471494859125663271723153),(679,76472417092717965520650327),(704,9002970482455648575641),(705,139653010940118),(707,130857387475110),(710,454910296843141124),(712,7121127828872801714200),(718,76472970819352132979171496),(726,216060880781411),(731,247725470584791078),(735,571992889958408224),(736,69822218338743175975985174),(737,102266461061265),(741,129757741613220),(744,21103522817663573781386730943262277636),(753,4058752127206894788649),(755,131404995559591),(758,495452590638030889),(760,1040456870329131143),(779,76473007712840831697854670),(780,8744783610621226983590),(785,179776191578188),(786,110621398517228527652814911),(793,8781713125361339580448),(796,1148541613930717359),(819,8522967767039405907993),(833,17114800341),(834,136903627546777),(843,105015844151468),(844,16711983319),(853,16980582583),(855,4464575966839121977352),(856,2040024),(857,1040435979809603719),(866,9335183030712350187689),(869,74357940935341590908985522),(872,13960085613),(884,139104060407996),(886,4026982453),(898,140203706269886),(899,959372834844647476),(901,4058752127205888016406),(902,14351814601070975533060),(903,216055242866692),(904,1787951593732325385),(905,77072858387118536547295257),(906,213858904293420),(907,222652312633348),(908,3318039),(909,4058752127205888040982),(910,7748447747163028619411),(913,3318025),(914,125352446599209),(915,32946549363266367393218604),(916,1148553160413692070),(918,3252503),(919,3173083187703512612868),(920,139104663568468),(921,3350807),(922,3219739),(924,572025876515348512),(926,3252517),(928,3350821),(929,1819489987478298665),(931,3252519),(932,3285287),(934,3350823),(935,216057927548972),(936,571992890025566240),(937,217707194990636),(938,216060075294796),(939,222105241501740),(940,224854020571180),(943,121332028120386467543837097988),(944,5172640920948257372057795290448052),(945,127008761110703),(946,222657145061452),(948,1148539963723669685),(950,869298094457880751),(951,10805764121),(952,3350845),(953,1148544913472413846),(957,3350847),(958,139100369068205),(959,572013781216305199),(960,3219781),(961,3689754183243829649412),(962,4021840609817492029444),(964,12684615805),(966,3252551),(967,3318087),(969,14942268070955837972498),(970,14647120165776485146642),(971,4095636601008636354566),(972,14757823148216879308818),(973,14647264289761727758386),(974,14905261975772418277405),(976,68727664844877),(977,9408947493957323702462),(978,3318097),(979,1148544913472413864),(980,224307217989731),(981,8191327264458147291268),(982,972894629648466067),(983,3219821),(984,3318111),(987,1040435979809554582),(988,486445941139087401),(989,127008693756039),(990,3837377668281373466665),(991,1148541615004664012),(993,117111210000518),(994,2990417),(996,1139534415078260870),(998,3006759),(999,1134992872366907445),(1002,2213848004917117108228),(1003,2213848004917117394950),(1004,1031443076219535496),(1005,1031441426750316692),(1009,1148522370865455127),(1013,92368640671769),(1033,15089828488003660734473),(1064,9371981909726180876393),(1070,8486529193585601749044),(1073,67102024384000181699788852),(1120,1107989974220185750),(1121,846776247090651269),(1122,69827377741886),(1123,6383316631413488566420),(1124,68726725189700),(1125,140200686117036),(1126,69825297276990),(1127,10268852361),(1128,8449478080004806123673),(1129,1148536666665402575),(1130,3837386676579804168214),(1131,864776896871931929),(1132,8523220012053610373207),(1133,47832447057945),(1134,140203706269907),(1135,66498963579883003948712076),(1136,67624126308374),(1137,51682885394454),(1138,959353042293014660),(1139,34088551882774),(1140,292758717542432797),(1141,9408839395470833500310),(1142,99516071190662),(1143,135802303979668),(1144,9002984002601855647877),(1145,972894631594729605),(1146,35737685082141),(1147,495453140528439366),(1148,119305065365528),(1149,119305065463832),(1150,1148557009576755388),(1151,8117540287063797440665),(1152,192970331111500),(1153,106113677860960),(1154,7969682573058013659200),(1155,123709958095064),(1156,1148557007965880501),(1157,1148557007965921461),(1158,119307280056404),(1159,3763527634444456624153),(1160,977386682524008512),(1161,1040450275608510614),(1162,572017632124526614),(1163,118210855846020),(1164,9003024536647971258573),(1165,14563876960),(1166,1148557009576886460),(1167,972895731106373767),(1168,977381184965869622),(1169,572024229194113079),(1170,8486529217774857560160),(1171,106113677860892),(1172,88521223381056),(1173,9002857884217687482516),(1174,689132662241525788),(1175,86321931657268),(1176,3172948079714691497988),(1177,106115355779241),(1178,123709823385753),(1179,3691421732),(1180,136905640345652),(1181,139103590645948),(1182,3320765255823988736044),(1183,140203773083820),(1184,125909182619784),(1185,968374537145360519),(1186,1098981675319402643),(1187,1098995419684708499),(1188,117110136283270),(1189,77076068480927015890034836),(1190,1139548159443738805),(1191,990910129817165977),(1192,1148522370866495638),(1193,23204059493917212255306193431521979648229248409753),(1194,604183655912792297255614988436),(1195,139102919237789),(1196,9335065928325072945321),(1197,105015239254048),(1198,9335025395928627650708),(1199,995415378712182941),(1200,121510330744989),(1201,8412688191692588777604),(1202,105015844151461),(1203,139102986543292),(1204,139101979771037),(1205,972894631258988691),(1206,1040432130579153028),(1207,1139511323186667673),(1208,855784546259771542),(1209,140200551833772),(1210,6641553030194527731764),(1211,7895931627206777421888),(1212,106114214822024),(1213,88520954478620),(1214,9335043350396437700649),(1215,1031448024155627655),(1216,69825498669118),(1217,139104194699472),(1218,116010759012502),(1219,1139534415481462938),(1220,9335065933273479381197),(1221,626469599450991515338571325494),(1222,9408663735840825065607),(1223,139103053660317),(1224,5704810547),(1225,792728653515522181),(1226,1148557008301629628),(1227,1148557009710751796),(1228,1144045712428294318),(1229,8302007725051375820960),(1230,139104060407987),(1231,869294245496037512),(1232,1148524020133863584),(1233,139102180974761),(1234,572008835561537558),(1235,118207768879236),(1236,7969862734086948462728),(1237,84122774044758),(1238,968374537145335958),(1239,100615582834820),(1240,106114214838408),(1241,1139516820409262233),(1242,68727664451613),(1243,55529364168745),(1244,130306960736462),(1245,74357940935342691024781490),(1246,972894631258988692),(1247,8043753310768690602132),(1248,959350843269759108),(1249,117108257235078),(1250,7969714099905612644497),(1251,118760409800713),(1252,972865490711134353),(1253,8523849788),(1254,571992890495336480),(1255,571992890495352870),(1256,707149264137011332),(1257,86321931657350),(1258,7969714102104837128325),(1259,125909249728676),(1260,118761014722696),(1261,118761551667336),(1262,5570527285),(1263,4095636601008770613294),(1264,4685909891719199383577),(1265,1148557009711120606),(1266,28715308994614063085436932),(1267,139100905971886),(1268,3837377660034230853670),(1269,32989040255012),(1270,106115154485408),(1271,563007134804353069),(1272,572010484829143110),(1273,1139544861512982733),(1274,76473634987712128386293907),(1275,34088551882790),(1276,62871706505693199774892168),(1277,463926291520200745),(1278,468429892288651341),(1279,75566866777478066511241399),(1280,8522967772538641768473),(1281,100617327853740),(1282,1139511323186667653),(1283,571992890495377446),(1284,76473634987712128990462130),(1285,139104127500494),(1286,106115154313373),(1287,572010484829003801),(1288,8781632073218403991726),(1289,15973613741),(1290,1135037963283595468),(1291,140204578291884),(1292,4685909891719534927897),(1293,15973613617),(1294,14026547232),(1295,8523849836),(1296,17114800309),(1297,15905824890),(1298,1007701),(1299,68723839262773),(1300,8389140533),(1301,69827377504309),(1302,2140029502323630850052),(1303,218254266122244),(1304,696371),(1305,106115489980583),(1306,106115490046112),(1307,5704687652),(1308,1135037963283333292),(1309,16845873277),(1310,74357940935341591244529842),(1311,73753182891143742128226472),(1312,201764276387884),(1313,10133700633),(1314,68727664648261),(1315,1031448024222597253),(1316,1098981675453816996),(1317,604184562976222496840935071894),(1318,140202162692231),(1319,9003042535651304448173),(1320,16845348972),(1321,4058752127206357917734),(1322,8389492821),(1323,563007134804615245),(1324,106115557138606),(1325,103915996954781),(1326,8389287996),(1327,68725181546556),(1328,105565935550637),(1329,139103590695076),(1330,130857723207885),(1331,46733808017444),(1332,1098977826827509908),(1333,69825297104947),(1334,53332622417945),(1335,391858252256043033),(1336,1148552611127369911),(1337,14905424110857367175174),(1338,14966071328),(1339,1148557008100057140),(1340,9224227824150620070042),(1341,1148557009711120574),(1342,38387896237737305700835372),(1343,30240126844950),(1344,75318694191126),(1345,136905708437717),(1346,117112149426308),(1347,1040457422299537541),(1348,62870636653085369849487502),(1349,8389099573),(1350,12012978229),(1351,40545916536407217510681386156855279748),(1352,7674624745369370738828),(1353,8449599696438547423365),(1354,75566940623001156706558099),(1355,69825498636320),(1356,8523260544995784310824),(1357,4575283472122811891761),(1358,720660062952030231),(1359,7674606730971398152334),(1360,9335025395928627650713),(1361,17046675516),(1362,4095636594410358423596),(1363,4095636596059961507884),(1364,999917329071923353),(1365,4649007398023202455628),(1366,1013402835629580436),(1367,292766963879641105),(1368,7084252354570109820981),(1369,136905708208309),(1370,623995531359238162279860240532),(1371,562985690770677785),(1372,139101174423585),(1373,1040455772025577638),(1374,15973589168),(1375,16711606453),(1376,1013431976714739919),(1377,869299193835159697),(1378,139101174423712),(1379,8302007719553615929480),(1380,139650863194285),(1381,106115691372716),(1382,117657945956485),(1383,9408879913571680878758),(1384,136904298913973),(1385,74357239914028594649227462),(1386,127008694296791),(1387,972895730301067411),(1388,118209782145156),(1389,9408708777335462297748),(1390,9408965501208202059959),(1391,140200686035104),(1392,1819489987679600669),(1393,139104932864183),(1394,9003038032051945513128),(1395,1013416030843027613),(1396,1107994922022486151),(1397,38387490413869084560539692),(1398,123709555245192),(1399,2040033),(1400,1148544913941913775),(1401,972869339471618183),(1402,73752444805181622010978437),(1403,1013416031312748701),(1404,13503588675189469765710),(1405,1013430876934611104),(1406,1139534415280054432),(1407,9408979012007151370400),(1408,1013428677844263072),(1409,8302021240249377882269),(1410,609136019573621941037767655577),(1411,972865490979594373),(1412,609136323133165828765366542398),(1413,105011884302430),(1414,314465183056012789434441646124),(1415,972865490711134341),(1416,139102516584605),(1417,1040435979809603759),(1418,1139534413736370321),(1419,1148524020133937318),(1420,103366240837765),(1421,534852968419571580972435554436),(1422,6107603012),(1423,139105000005820),(1424,76776124629471672551850012),(1425,9408911461310067622054),(1426,1031445275242807444),(1427,124807187701924),(1428,140204511650014),(1429,124806717800596),(1430,968391031027835033),(1431,9408965512751396298927),(1432,9335065929974206136480),(1433,15973753008),(1434,8302021240249378193558),(1435,1148553159809441964),(1436,127008962699430),(1437,1040432131183132807),(1438,38387121307835979578744838),(1439,1144019871287713966),(1440,77078245228254011124416646),(1441,1031423832416747653),(1442,1108016912255041711),(1443,1148557005885464757),(1444,1107986125795221654),(1445,495453140528439334),(1446,1040435979809628310),(1447,628947897897755379059177734292),(1448,9408852906269715611798),(1449,117659959222405),(1450,1148518522441531542),(1451,544992186539229222),(1452,1139531664621674661),(1453,1148524020133961878),(1454,1148553160883183793),(1455,76472860098353094246858900),(1456,468430992873914404),(1457,123709555261576),(1458,954848893111279751),(1459,9335065928323797557396),(1460,139101174472878),(1461,1135011022027219100),(1462,1148553160883159219),(1463,1108016365720871110),(1464,73752444949314401467441285),(1465,69827377872958),(1466,1040455223477338247),(1467,9297978754048064987190),(1468,1148553159809417388),(1469,9298194926832661831741),(1470,140202833862860),(1471,139102516387892),(1472,1148518522240204950),(1473,292763116058705949),(1474,1031441426616230041),(1475,32946549349750620708782124),(1476,2109620692289712716710386317246500),(1477,76167972019532010070442038),(1478,959367338091946117),(1479,9002835366219214913669),(1480,9334876759545986842757),(1481,6641530511650326749316),(1482,1148541614803321039),(1483,69825095983130),(1484,1148544913740587177),(1485,1139516820879122592),(1486,1098981675319574661),(1487,9335079428127093751968),(1488,564567155771003225575670390932),(1489,563009334029361188),(1490,3136320334185749331972),(1491,46733808074805),(1492,31131979875570177766735876),(1493,1148557009710989502),(1494,9335079442970970595496),(1495,752158315597078564),(1496,959372835784401053),(1497,62871374171527409349951513),(1498,1787959290313760772),(1499,869291495843684413),(1500,34088820334614),(1501,463926292258414633),(1502,9261373529272213880982),(1503,3837386691975785865248),(1504,8412688191692588884104),(1505,140203236368560),(1506,7315562573),(1507,1148557007093473463),(1508,69825498669088),(1509,1148557008100319422),(1510,1148540514956067020),(1511,391851654649405465),(1512,1139531664151920812),(1513,37479061866046405432672284),(1514,37478951172067865758367772),(1515,1026918033095172228),(1516,64986478234349958525878326),(1517,140203236368577),(1518,990910129817165981),(1519,127008492937429),(1520,999917878961037335),(1521,3837386691973973729321),(1522,73752592536779443454517405),(1523,1139532216055480524),(1524,1139527817807634585),(1525,8117540287063797440645),(1526,69822679752751),(1527,9334989356135016226985),(1528,9335178535360334889137),(1529,106113677893648),(1530,3173191300482848571396),(1531,19345063877848428137775132),(1532,1040450275608494216),(1533,175375997321260),(1534,4648867771589467684908),(1535,4648867771589669011500),(1536,1786065),(1537,139103590383803),(1538,8389099579),(1539,8389091357),(1540,30224768984008543076139012),(1541,9408965508355497582782),(1542,69827176046639),(1543,9335011860384760733783),(1544,69825296998447),(1545,6510207008),(1546,4686035998007800373303),(1547,7084369465202650300469),(1548,22542136057873),(1549,405368501919383568),(1550,3837386676580274069545),(1551,167679415926828),(1552,2361444477154332344336),(1553,1108012515215138985),(1554,119861197504711),(1555,4575283464424686755886),(1556,3099395315889243996164),(1557,1098981675453816980),(1558,1108007568553975958),(1559,1139548157161939118),(1560,1824027674583752780),(1561,22542136057861),(1562,1783495277937418316),(1563,8523287566048020906046),(1564,8389009453),(1565,1139516820879220884),(1566,563007134804648013),(1567,999917878961954963),(1568,8389140539),(1569,572024777003687974),(1570,105007051849766),(1571,140203236393136),(1572,486445941273698372),(1573,1139516820879220900),(1574,12953534641),(1575,1148557006153965749),(1576,1130537659036631188),(1577,69825297129531),(1578,140203236507838),(1579,130857387729111),(1580,140203236540631),(1581,468430992873545735),(1582,108864805675144),(1583,76774722528260949912895504),(1584,103908211408928),(1585,572024229395554336),(1586,9335165015761937146024),(1587,9076798001593969074199),(1588,8523395679381877997718),(1589,108312969494662),(1590,572024229395554366),(1591,77078356012306736932905013),(1592,40546078726349731936860903593536077972),(1593,1148555359436914878),(1594,3837377657284981891077),(1595,127008023158934),(1596,35737685041184),(1597,968378385771700374),(1598,7674633752568625479820),(1599,122604070346814),(1600,118211795656837),(1601,972891882479747205),(1602,8389492827),(1603,105559626096665),(1604,58337607564899076342235230),(1605,1040453574210543766),(1606,59930162405413),(1607,74357461319984127709347974),(1608,118760544542855),(1609,118761216065669),(1610,8412688191693260423366),(1611,73752444949314404689027219),(1612,3837386668332997222436),(1613,7969930297429825085575),(1614,999917878961954951),(1615,8523395679932774531204),(1616,69827377872990),(1617,1148556458747240655),(1618,1148555360443285679),(1619,140204712829133),(1620,959366238379032733),(1621,14631403599),(1622,31435871794158843363450912),(1623,549493036985049138),(1624,1468220762757849127),(1625,68726255427661),(1626,3726512548007116849156),(1627,463906499438460975),(1628,463901001544548359),(1629,2089231806845254059076751080964100),(1630,468430992672694351),(1631,77078097622773475076047017),(1632,15905824828),(1633,1148538315999994054),(1634,6778691589),(1635,563017030878896181),(1636,123709890928846),(1637,119859250946199),(1638,9261373532570748764310),(1639,4021840609816753848364),(1640,2040021),(1641,53332622712861),(1642,571992890830938144),(1643,1035950524204638342),(1644,84122438541444),(1645,972877036053012613),(1646,631425893375244116857440354357),(1647,76473782561643824523026564),(1648,1013416030306050073),(1649,140204712960220),(1650,139105000005852),(1651,7969961814378463568020),(1652,140203236270257),(1653,123709689569486),(1654,125908041703600),(1655,572010484829044787),(1656,74357129233564152391721113),(1657,1035953266741813289),(1658,139102986404013),(1659,7969808679346279424133),(1660,7969961822626344386713),(1661,123709353894045),(1662,972865490711117959),(1663,3689691126247949647876),(1664,631425892452636658164073947200),(1665,959370086871089300),(1666,1099004218327867565),(1667,1099008066954502308),(1668,9076770979996407218326),(1669,74357424264358147099312296),(1670,16712122597),(1671,1148557007496159389),(1672,1842020078028251140),(1673,106115624304815),(1674,1031448024491663570),(1675,1035925232349929606),(1676,69520245214845237038596230),(1677,5152358504695403008716067936895001),(1678,15839535280),(1679,544748932320315260028465684628),(1680,7969961830873688367239),(1681,53332421566496),(1682,68723839180832),(1683,1013430876934693071),(1684,123709957603481),(1685,123709958054048),(1686,6376087637),(1687,75566940623003906559590578),(1688,9003002018649834406021),(1689,8302034753247350628505),(1690,9002898420463094104198),(1691,53328260309014),(1692,53330676228118),(1693,572010484829003805),(1694,140202632265903),(1695,8302025742199402438809),(1696,123709958095063),(1697,990910679572783237),(1698,1013431976714281105),(1699,125909182128261),(1700,135255434215631),(1701,140203236540623),(1702,130857387704535),(1703,123709689569484),(1704,5132014198391944737256872925798566),(1705,140202833731774),(1706,8523368657784919343254),(1707,8449559153044570308740),(1708,1139540462392582301),(1709,968366838886088852),(1710,1139548158973976733),(1711,1031443076219551892),(1712,1040455223477985413),(1713,9335065929424920166576),(1714,127008962683044),(1715,9335065929974743187604),(1716,9076770979996205965462),(1717,9002984002601856114836),(1718,436884902143926289),(1719,1076417492459208774),(1720,69827377504285),(1721,9076798002144061571207),(1722,9076770979996205637767),(1723,139102651064525),(1724,1139528917520195737),(1725,68723168157725),(1726,118761148940424),(1727,10805321822),(1728,1013430876934627488),(1729,125908376821907),(1730,140202833797280),(1731,129756332302505),(1732,968373436022988947),(1733,8486322021958314688646),(1734,9003002018649833898131),(1735,1071986467646464175),(1736,8302007728900203028615),(1737,571992890830938160),(1738,9408852908469007302810),(1739,4464598511229094764585),(1740,344403642885939176440792098138301699383321),(1741,16782821947026167265237107175562993670),(1742,1139529467276435661),(1743,130857387614374),(1744,127008022667411),(1745,1148557008570056885),(1746,17114456240),(1747,139103590424764),(1748,56825417187140972093513861),(1749,125908511531215),(1750,129757741613093),(1751,8412584592957033013417),(1752,1040450275138723976),(1753,436884902144081949),(1754,8228220748206714683528),(1755,65289927291495658212761735),(1756,9076798003793396162710),(1757,9076784491345178968159),(1758,1139536614303375508),(1759,1040432130579267720),(1760,972865490711134343),(1761,5132016670642810464579004584878112),(1762,125907236135081),(1763,7932955736241568268438),(1764,906210194384796718875747663942),(1765,1148524020133838998),(1766,631425892784948293860524998708),(1767,1148557008704381135),(1768,1148557009039925461),(1769,8522967772538641825847),(1770,959366238378950809),(1771,972885831676248197),(1772,65289927183388373549236359),(1773,1144037465621381325),(1774,9335011874132817518745),(1775,1031424932129833108),(1776,30829748465705265861550086),(1777,1099004218327802025),(1778,1031424932129874068),(1779,4612122903329531928601),(1780,8744783630414852522182),(1781,423386197419933718),(1782,8301958157414907936913),(1783,1031430430090764457),(1784,9335092932328100667540),(1785,1040435979809603750),(1786,8818579613909079687364),(1787,125359158239381),(1788,1148548762367180998),(1789,140203236311206),(1790,38386715538020300621275180),(1791,11073413173),(1792,727940178971584252433408524294),(1793,79171347292193),(1794,83569393803297),(1795,959366236768223379),(1796,423386197889835033),(1797,9335178535359059845294),(1798,69827377405981),(1799,959359640101134484),(1800,720660063086346385),(1801,8302034750497363517593),(1802,1139540463332106397),(1803,68723503636517),(1804,68723033915437),(1805,626462042262414129292179406901),(1806,9076667382909313130665),(1807,7859128224799626616957),(1808,9408852905718818726041),(1809,815244452427899013),(1810,959382181498790021),(1811,140203236565207),(1812,1148557009576632508),(1813,1098994319703179412),(1814,125908511531156),(1815,423386197420032007),(1816,140204712976574),(1817,815248301188522150),(1818,631423777755100336306609701014),(1819,572025879535558743),(1820,15944596463624),(1821,14966595681),(1822,761196308224721044),(1823,106115624206397),(1824,9335178538108174475421),(1825,2361444477154198085648),(1826,123709823819936),(1827,114905475432480),(1828,9408979014198187532320),(1829,139103322087600),(1830,1040449725516685462),(1831,139101979811997),(1832,544996034964398118),(1833,544992186538844167),(1834,544994935452770340),(1835,123709823836367),(1836,8486529173794392449040),(1837,55529028624425),(1838,9334921796642577686697),(1839,1148552610657870031),(1840,55528894382085),(1841,3837386660635610390535),(1842,463901001746030614),(1843,139103053717710),(1844,1013430876732915857),(1845,47833453633555),(1846,33539064520742),(1847,468430989786751023),(1848,47832447000584),(1849,77078245471472032650027186),(1850,77078356151936474907336882),(1851,139102986346669),(1852,1139534415615705294),(1853,139103322218702),(1854,123709958095061),(1855,423386199231766547),(1856,954862087519248519),(1857,31133160660864922755940356),(1858,1148538315932745878),(1859,47832447107091),(1860,563017029335531597),(1861,14315123789751604518916),(1862,7969961813278951940243),(1863,423386197419933721),(1864,8301994206003068993669),(1865,85771571437601),(1866,869287647956467848),(1867,139644487065687),(1868,139652338819167),(1869,139652338819104),(1870,9408852905719624155286),(1871,1013431975707672733),(1872,1139534415213011140),(1873,84023517582450822507331602),(1874,999917878961823879),(1875,999917878961578119),(1876,572017629976780822),(1877,3210048751038498021398),(1878,38386900045993434027507756),(1879,4027015221),(1880,1022438075987951764),(1881,1008928926910300366),(1882,5132004291546862994775464639184950),(1883,30829305680793252013326340),(1884,8486529194685113376822),(1885,1144037465621504206),(1886,1071983717189468310),(1887,8412679160296561352741),(1888,130855843766437),(1889,1475820599486753849348),(1890,572017632325853246),(1891,626466576952114658966863413335),(1892,85768417058849),(1893,139103590547632),(1894,139103590686896),(1895,626471413061271037147977580700),(1896,55528894382121),(1897,92918531563654),(1898,16980549716),(1899,85764121763857),(1900,8302025743298779947161),(1901,999917325045055623),(1902,968389931113570457),(1903,454899300049502253),(1904,7932820611758193541265),(1905,1648378493358686257),(1906,1148518521837527190),(1907,1031424932129742981),(1908,9408965508355497320620),(1909,130302598054029),(1910,120960574496901),(1911,8117540287063663362181),(1912,391847256133115929),(1913,9371909829592087273534),(1914,9076766458802244731033),(1915,1148557008570065053),(1916,463904850171043881),(1917,4685972946511357853718),(1918,7969952794534355206277),(1919,8302025743848535761041),(1920,1148555359906750654),(1921,1013431976714739917),(1922,549493036447842323),(1923,720662262310944901),(1924,968391028141875336),(1925,7969961814378463568008),(1926,572008833883758630),(1927,1139534415213011077),(1928,1107989974220185766),(1929,38387232159450402621153321),(1930,42374274369935740311803620009892560924),(1931,468429893160902701),(1932,1842007985816510510),(1933,968388282382753937),(1934,31131795439656287464644612),(1935,436884902143983641),(1936,38387232159441056772317225),(1937,25993934493259411985842180),(1938,74355690162263947768733721),(1939,968378385771577497),(1940,1004372540053184550),(1941,69827377856572),(1942,8523220013702877814871),(1943,69825498636368),(1944,7969952812676565639318),(1945,7969714099905612619911),(1946,454896551270432809),(1947,1728597),(1948,17531453733450004876681220),(1949,68723436593188),(1950,572024229798355023),(1951,3837377684775725506565),(1952,69826370871355),(1953,1842033274382549031),(1954,143617668984422448746939432964),(1955,76472860084838446268399640),(1956,436884902144081945),(1957,30829748429675369062522886),(1958,1819524072808636460),(1959,1139540463197888669),(1960,1062975419496824969),(1961,9335151503315935174813),(1962,123708347064473),(1963,554003234286264358),(1964,240189082819664412155060797484),(1965,9408979009258169737266),(1966,19647332235249081842475045),(1967,468430992672546863),(1968,7969952790685863182469),(1969,972886384317628497),(1970,46733606690845),(1971,2515276312909971341079932716826660),(1972,468412297619251205),(1973,906210194384828244073138995238),(1974,572025878461669447),(1975,139102986346670),(1976,8389353532),(1977,563017030409134125),(1978,391835709717291015),(1979,123709890871453),(1980,626461740068109465145184551058),(1981,22541666271239),(1982,105011884302446),(1983,9335079442971306139816),(1984,76471273520688934074892316),(1985,106113677393948),(1986,572024230267854903),(1987,76472417227858944522920072),(1988,15053115173532311601228),(1989,3689691127350883926025),(1990,4685936904520669257750),(1991,6752310062980900307046),(1992,35737684967453),(1993,454899300049428509),(1994,53331683188761),(1995,55529699713069),(1996,123709555261636),(1997,12483698857),(1998,1148541615004565708),(1999,1139534415078629529),(2000,441397847553171511),(2001,1148524020133937302),(2002,9076838540037124972679),(2003,9076667379610442629270),(2004,1148518522441482390),(2005,139103321694361),(2006,35737685041193),(2007,1837538475210555468),(2008,314454301432251563378183651334),(2009,140203236565190),(2010,9408695262138332397718),(2011,544994935318159401),(2012,139103590449316),(2013,123709890199580),(2014,30240126869509),(2015,1139548159443738676),(2016,8389492787),(2017,76473265985273360309256245),(2019,1148557008570138820),(2020,5172640910973032543879414458015808),(2021,2231322579063310783879495375011844),(2022,29140078370845),(2023,140204511649982),(2024,1639370194458026028),(2025,13429792690594187280428),(2026,140203236565158),(2027,1148555358832697527),(2028,1148557009711014109),(2029,1148557005482795156),(2030,76472860084782366611382313),(2031,14905541204448148529184),(2032,77077211823232327721869353),(2033,1099008066954502340),(2034,563003834994483255),(2035,3689713644246086500356),(2036,16912474220),(2037,106113677393944),(2038,1436703261813415940),(2039,1819489987813892140),(2040,69827377356839),(2042,68726724984883),(2043,7121294493398921978023),(2044,140202632208556),(2045,76473708702630279631929397),(2046,631406548532830796058300022920),(2047,9408979010356273127603),(2048,631425892784853724866494496904),(2049,68726255222829),(2050,68726725025845),(2051,67623992074276),(2052,1819489987679658030),(2053,68723503702052),(2054,4612176966316739493941),(2055,9334921799941246754983),(2056,88520953921552),(2057,11342758033),(2058,562985691710447648),(2059,1148557008099082294),(2060,1031427681043259561),(2061,5608377720134768689176),(2062,77078245480481431196590214),(2064,1148548760823390391),(2065,1040432130579177619),(2066,1148557008704037033),(2067,88255274419400942389862404),(2068,1040432131384615062),(2069,100061396860953),(2070,569520428118585573869822156969),(2071,1031430429688012936),(2072,6494042136800291659911),(2073,1040432131384664214),(2074,1013410532210974855),(2075,626455393059973521956687487112),(2076,100616052645952),(2077,572024227247915055),(2078,9408979012007621206222),(2079,123708011634845),(2080,76775866442592144233513108),(2081,32945590042491546430193692),(2082,274855634311405921422960656412),(2083,604172774658078561908974387348),(2084,69521130771166710578872454),(2085,1108012517094187174),(2087,1139536614907035805),(2088,35736074264598),(2089,815247201072816281),(2090,1035937327917416615),(2091,1035885095678410788),(2092,2039961),(2093,1108012516490207401),(2094,436896996973273113),(2095,572025878663061566),(2096,7969714102104837128326),(2097,572024227046481959),(2098,15369609380),(2099,1139537714687156393),(2100,140204511649887),(2101,8265145769249046364316),(2102,5172640920343794502787276738101404),(2103,8486475169086804394118),(2104,69820151992636554038665266),(2105,571992890495377430),(2106,135805055565988),(2107,101553347880813606199631905),(2108,9076694401208206639236),(2109,1035927981732978822),(2110,4648867771589668995111),(2111,311980235037594166445973274646),(2112,20937105661722705870220209271324483606),(2113,15839371440),(2114,4685864843627626668057),(2115,68917073725761113961316528),(2116,114362363207689),(2117,38385793133245025526792196),(2118,292768063793922065),(2119,631425893744192491542287220760),(2120,1139544860908855470),(2121,1148557006959206557),(2122,139103590645924),(2124,9076838540036319576230),(2125,32988905676805),(2126,35737819324445),(2127,37479061866046405432614940),(2128,37479061875055253954797596),(2129,51683154124822),(2130,9335043399330544672937),(2131,69825095983126),(2132,571987392802971689),(2133,139103590703292),(2134,53329065615377),(2135,9076622340864584360083),(2136,12684009508),(2137,609136019684333936175377432744),(2138,1148557009576845495),(2139,2213848004916915970054),(2140,139101174472756),(2141,1148557005885464733),(2142,15503843494),(2143,68916594074382001775902852),(2144,15503843504),(2145,140204712976577),(2146,125909249466501),(2147,344406633669229441427248554629215322079384),(2148,125355600846953),(2149,1040435980078080166),(2150,869296994006646920),(2151,139101174464612),(2152,130857387548838),(2153,9334921801040758481065),(2154,100061396803607),(2155,9335092956520779260073),(2157,1139536612759666865),(2158,76473007568709148732727461),(2159,3557064723),(2160,14631444684),(2161,15839125671),(2162,4685936901221664596009),(2163,129756332417199),(2164,129756332138661),(2165,8264843959344669401113),(2166,9335151509363181977757),(2167,1139534415078359193),(2168,9335183040058936975532),(2169,14905752932454842638377),(2170,1139534413736370329),(2171,436900846203306001),(2172,19647295310230786880356356),(2174,1139540463600836772),(2175,7969817686545534091396),(2176,7969817686545802666120),(2177,7084410015749225414812),(2178,702645111263600673),(2179,270245118056177705),(2180,122608030015634),(2181,139100368904339),(2182,8389042205),(2183,9335079445719279796381),(2184,125908712800453),(2185,131404123218092),(2186,1139544860908699805),(2187,13892976815),(2188,936862535100989575),(2189,1148557009711046881),(2190,77078356160943122526535734),(2191,8707899149466822377668),(2192,1139516820409344160),(2193,9335151509363719110844),(2194,959381083128012935),(2195,29140413915141),(2197,4685909879624235933725),(2198,1139536062601142440),(2199,9334876759545986842760),(2200,1139510223205376148),(2201,1035953269896061033),(2202,8486258962214796730392),(2203,9334984852535388856489),(2204,1108012517094539468),(2205,124807321936022),(2206,9371981942711529709673),(2207,1139531116745236676),(2208,1040432130579177604),(2210,8486529178192438960152),(2211,139103456428220),(2212,47830903496723),(2214,1139532216391082190),(2215,1139529467276009619),(2216,9408979022453518598337),(2217,127007553093807),(2218,8117540287062857785477),(2219,1736791),(2220,77078356012253959703494709),(2221,106114214838425),(2222,125348016988201),(2223,54432134520902),(2225,1062972121566273712),(2226,1148555359436939483),(2227,9335065928323327926398),(2228,626471412765983504435714031784),(2230,1139534415077253142),(2231,9335065928317018759193),(2232,9335065928323394363417),(2233,9335065928323327574040),(2235,16783187047731402508026675650149801990),(2237,6715317457702084681753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753630,get4 s2753630 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753630 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203c2de8a9b1705 0x10842a985ab0792 0x1b3c5948f5b1072 0x1b042b085650abe) (w 0x303c2a7807f0a2e 0x340441b859708ee 0x16f66808e490566 0x154c8a7809b2229)) (q (w 0xab424d80b7016a 0x380c407851700fe 0x303c0bf81730d12 0x2de68085bd0137) (w 0x20ac03f80e72001 0x153c2af8c0f0746 0x137c74c80b71a02 0xcbc1d740b78a9e))) (q (q (w 0x3ad478a83730b7b 0xe8c2b3858b09be 0x157c05b90170596 0x303c26d8dcd0a9e) (w 0x3a6405b854f0abe 0x203a05bc4df0a9e 0x1fd441781791a1e 0x1b3c8ac901b11b6)) (q (w 0x1fd22a7c6ef016e 0x153c82e80b7816e 0x2a6e2ed890e8a9f 0x80454d8915107d) (w 0x2a6e08084ed181e 0x176c57c87cd03c9 0x80441f891508b6 0x13b401c84e9181e)))) (q (q (q (w 0x38246f582650202 0x3a5c05b81010a9e 0xf6420d454f8a9e 0xd8c65f89e68f9b) (w 0x20b265fc6a1057e 0xdcc3b04d018a9e 0x4ac0d982248ec3 0x218c8ac8e98844b)) (q (w 0x157c2a784df0d9e 0x1d7a431c5930ace 0xadc07f80a70022 0x4940958c7904c2) (w 0xcbc7a482d505a2 0x137c2cb8f151706 0x153c60782010b16 0x218c1d185930ace))) (q (q (w 0x164c26f8e99016e 0x434c23040a79056 0x290c5c0454f86b2 0xafc65f8a490372) (w 0x303c05386891a02 0x137c2c98e99016e 0x61455c882e814f 0x29e68080b7014e)) (q (w 0x2e3778c6f0015 0x26c420e827b20a9 0x24844c583d900fe 0x2de15585d31d72) (w 0x3a6a3afd13f0861 0x262e005886389be 0x221a55cc6ef1c35 0x262c42a8ab9152e))))) (q (q (q (q (w 0x262e54d8dea90ab 0x2a6e438890f10bd 0x392455cc5f5106d 0x1932680c855014e) (w 0x157c1d882831c8e 0x18a47188b2906e6 0x340436088551072 0x44f40828eb89b9b)) (q (w 0x42745904e098ba6 0x38246e1856710ee 0x21926e1c0a710aa 0x21546e18853020a) (w 0x1fec082880c9b87 0x373442a8dc31c13 0x21c408288b89b87 0xacc838883e9c37))) (q (q (w 0x392454b88769c93 0x21546e18dcd1c36 0x39261bd8dd29c37 0x386c429886510be) (w 0x214e6e18dcd10aa 0x215482e8a0f10ed 0x26454d8d0110a6 0x303c1008853023e)) (q (w 0x21563778fc890a7 0x217e0e083d91f71 0x29c2fa8c0f106e 0x21fc1ac90ce9537) (w 0x29c2fa8c0f10be 0x2a6e54d885290bf 0x1fd4680c0e71be1 0x214c60788391b87)))) (q (q (q (w 0x456a429d02b1536 0x21fa54dc2ab2242 0x262a6e6c8810bea 0x44f48a285670202) (w 0x21746e68c6f1536 0x43824c5c0a7181e 0x145c5c28be9227e 0x126c7494c6f87b2)) (q (w 0x31bc3fe8d871ab2 0x1a241ec85c70cee 0x303c0b9898b0c16 0x356424d87dc98df) (w 0x5e40c1882f1b0e 0x303c4c5860b18de 0x217c41c498b82e6 0x45ea42fc8531316))) (q (q (w 0x2dc30587fb1ab2 0x217c43388711d72 0x214c0538c0f0942 0x26454d882e816f) (w 0x2dc4298173181e 0x217e05b8c0f1b86 0x215441f8a011059 0x2dc42f811f0132)) (q (w 0x107c023846e816f 0x145c03f849b153e 0x2c82237d1451cb2 0x12142a98ce3020a) (w 0x3bdc7044105981e 0x11bc0bf81050fe6 0x214c0b98185030e 0x2dc26f8c0f014e)))))) (q (q (q (q (q (w 0x61426d87fa820b 0x214c05b8c0f020a 0x2dc04d8098820b 0x381204dc10510a6) (w 0x2dc082809b1a02 0x2fa204dc853181e 0x1074232843113e6 0x145c03f8b85227e)) (q (w 0x2a5a05bc3d90d12 0x2b1489e810582e6 0x26c0538dcd0016 0xbec8078da68017) (w 0x19ac33c882f1596 0x182c1ec8dc50b8e 0x26c60786890016 0x3bb489f914c8017))) (q (q (w 0x36fc2f8800f18d6 0x145c03f8d01217a 0x221a237c1f12046 0x11bc04c854f1e5a) (w 0x303c04d800b204a 0x419c8a0809888df 0x2c2378485950e 0xeba005c09b181e)) (q (w 0x1a841d184df0ec2 0x1b9c3178e6688df 0x1b04237831f19ba 0x11be1d182e50d12) (w 0x21742378a972279 0x29c26d800b0b16 0x3e1c607809b05ca 0x11be04d8c0f00fe)))) (q (q (q (w 0x3c5226dc4af0861 0x26c172858b09be 0x1d86377800b0746 0xcbc09280f7052d) (w 0x61404d86a10ec2 0x29c237914510ba 0x283c89e42978016 0x11bc8a282970ec3)) (q (w 0x1b9a14bc00b014e 0x32fc73a8fdb0992 0x1d8415f86890d82 0x16c42379145052e) (w 0x2c04d80a7181e 0x24745e38e66814f 0xa5e305868919c6 0x68c69d8f9110c9))) (q (q (w 0x1a2485886ea88df 0x346c3f944c98ce2 0x20ac2c584c90aa6 0x171c0d1829708de) (w 0x1a241ec80b71f72 0x29c305800b0136 0x7a411140b7981e 0x40641a889e71f36)) (q (w 0x303c05380b70382 0x154c0d040a78136 0x3c0728eed1c1e 0x26481185f12026) (w 0x7c400583a30b16 0x2de607809b014e 0x44bc81b90f117e1 0xf456485870452))))) (q (q (q (q (w 0x4094352800f0096 0x7c415f8df32052 0x308c20584d8852f 0x36c897913120b6) (w 0x1a9434482970962 0x2c1d180b7171a 0x1214607809b014e 0x2e04d8c0f014e)) (q (w 0xb5415b80ff1811 0xcbc168812518f2 0x29e84d812a8137 0x432a04dc32f0136) (w 0x21fa05bd0cd071e 0x3e7c4ba88431fba 0x3f743fc4297a1de 0xa5e14b87f7100a))) (q (q (w 0x1ff2205cf9f105d 0x396c42d446f9d8e 0x1216424886d1146 0x2c0429171052d) (w 0x1b0c88b8588852f 0x17c64a6890b0532 0x20a44158fdd106d 0x44cc00584850dd7)) (q (w 0x44941fb8588890b 0x34fc3e484dd095e 0x39f424b851101ce 0x102c04247618a8a) (w 0x45bc76388668817 0x44cc14b840b08de 0x33548b94297810a 0x2d9c18f882d0817)))) (q (q (q (w 0x11be0b9811f01ce 0xe8c2058cd51b31 0x205400281548817 0x102c420886f0ff6) (w 0x9742378bad063e 0x157c72281731ede 0x121458885451cfa 0xeba002c085052e)) (q (w 0x19cc68a429782e6 0x182c04285450dc6 0x20d2002c689000a 0x144c5af400b8016) (w 0x45a4417408581ce 0x2c89986ea8817 0x182c1ec911e88df 0x11bc73b840a890b))) (q (q (w 0x12142a280050d12 0x137c0058511092e 0x20dc101880e800b 0x1fd40aa85bf1072) (w 0x1bac58880851052 0x5cc2429133000a 0x151428884971c8a 0x105a002c4df0016)) (q (w 0x1622042c4210082 0x424481e827b1aa2 0xaac2a2868909be 0x3dba0aac471000a) (w 0x39f459981550be2 0x151400284df0556 0x3d1a0aac82f0016 0x335c7aa420392b2))))))) (q (q (q (q (q (q (w 0xfdc4a9440b9cfa 0x3d5420587611346 0x1a2426f84971cfa 0x1fd43778545000a) (w 0x5541d180050406 0x3e345e742038016 0x366a205c10106f6 0x23dc37a83ed0caa)) (q (w 0x11be1be83771696 0x13b42738e5322ed 0x3e5c0f144858bb6 0x1bcc5a588f707da) (w 0x28b2273c37d06ee 0x188476f8e5301f6 0x1bec6298a6b134a 0x16f60bb85bc8be3))) (q (q (w 0x17c65358e610be1 0x1bae101916f0015 0x2564375916706d1 0x140aa800b0746) (w 0x12a476f908a86d3 0x29ca375c4e911c6 0xfb437580fb0e2e 0x102c23784850bc2)) (q (w 0x11be1be83770b56 0x11bc0008b3d0449 0x102e2d5840b09ce 0x11be4078d450fbd) (w 0xb3432e84e30249 0xc843738b890d6a 0xec41d78291063e 0x60423742918b56)))) (q (q (q (w 0x157c2b6856b0522 0x16f42a286890be2 0x25c45e842918816 0x268c41580f721aa) (w 0xdcc2a2916d092e 0x18741418b32859b 0x157c0b986fb0762 0xa441668e7d1c8a)) (q (w 0x1400585450402 0x20dc0aa820306d2 0x12a473f41559572 0x26e0bb809a8407) (w 0xa462a286c519c9 0x20e40aa80050016 0x5561418d92800b 0x199a166c38f14f1))) (q (q (w 0xdf41d6436986f6 0x279c5ac8bd08817 0x12162888b5e88df 0xa5a11cc2391edd) (w 0x1a947884297863e 0x151486b44e383e2 0x1eec4e087c889cf 0x2c04c85451dda)) (q (w 0xff44a4456b800a 0x121432682710b0e 0x151424b8f6f0c5a 0x14005856b09ce) (w 0xa3a005c83b000b 0x33440054485983e 0x1afc1bf86f889cf 0x16f60898e4c8ad7))))) (q (q (q (q (w 0x17c62bc850509e5 0x1b243b18a110bd1 0x33a478086710d8e 0x300235fc3950c52) (w 0x13fc27946c59986 0x18ac5b746eb895a 0x1d8633284f28de7 0x12f23e4cc93001d)) (q (w 0x18ec76047f993ba 0x210611a842b091e 0x3d12421c0110421 0x17f4663485383a6) (w 0x32f422a915e90ab 0x21760ef8b4a90b7 0x17ac2f4804d03f1 0x219629c890690bf))) (q (q (w 0x254e43c800510f5 0x38e24acc0051061 0x6043ef497580be 0xc0a4d1c82f1317) (w 0xd7467a49a5809a 0x15cc28288649383 0x215c250885893bb 0x2da46728dae93e7)) (q (w 0x14e44a6865f0dce 0x1ac08d4a018d86 0x25c417d82c70452 0xedc1dd8b6903d2) (w 0x128476a4a118dce 0x12843984a739066 0x27745394731913a 0x34542d890c694e7)))) (q (q (q (w 0x200460c8846950f 0x66c0b98a9b8fce 0x29cc4ee81991422 0x2562508c6c30a72) (w 0x12bc5434a738942 0x26453988910a22 0x14e44a68a110942 0x284657181990d86)) (q (w 0x21844488d151ff5 0x2a6c4a684a114e6 0x2b8c508866d1402 0x5cc4ee86c30a72) (w 0x3f5a430c1990336 0x21845624a018aea 0xf041278aca90c3 0x211a127c35f1366))) (q (q (w 0x128444c8b9b1f6e 0x1cc44a689f30bfa 0xd7c37386871c82 0x64c3618d5d0a72) (w 0x26ce4ee88611e9e 0x2e6c89987b91089 0x26cc444888d0132 0x27cc3438731049e)) (q (w 0x64c6ae86e70bfa 0x2184720835f1e9e 0x1b0c29c894d13ba 0x21865cd8b9e849f) (w 0x15142a78daf2121 0x139c418494d8d12 0x312c1ac90dc89cf 0x222461f8f789367)))))) (q (q (q (q (q (w 0x3dfc2ce85450b32 0x139c4d98861221e 0x6ac2fd82128b3b 0x2244446885700be) (w 0x21863ff87e5108a 0x8d40e881fd18ee 0x141c08a8fa705fe 0xb1c006859d0d4e)) (q (w 0x22742fd897c9367 0x22642a28cd112fb 0x26cc42c8889108e 0x26ce58a859d09ce) (w 0x45417f81d110c1 0x197c33f86891112 0x167427382c71366 0xfcc2794861962a))) (q (q (w 0x3c3c0788d669367 0x22624eec4ad09fe 0x277442c884712fa 0x20c42a28cd11ea6) (w 0x167427388611daa 0x1eac2bb86168b3b 0x1eae25684ff1e1e 0x20ca42cc1730255)) (q (w 0x1674418824f0f56 0xa46148859d89ce 0xa46148894d0b39 0x93c22391370861) (w 0x106464e8ed2888f 0x15dc61f848107e6 0x1eac73d90a48f57 0xbea223c4470a0a)))) (q (q (q (w 0xedc5b481e9151a 0x1a9c42b8447063e 0x4547d344479736 0x111c15f8e5d1ef2) (w 0xa4444486a715ee 0x10c2148c4e70b3a 0x1bda223c4650886 0x128441944659eae)) (q (w 0x26ca148c29109cf 0x1ba22cec5770a0a 0x30fc3e447ab8776 0x141424083f3193a) (w 0x25a421848578aee 0x2e9c1e48fc290c3 0x253630586e9063e 0x10c44bec5051601))) (q (q (w 0x1eac72549b395fa 0x10c42a48afd0c22 0xa44282824f10ae 0x19dc2f9424fa1ea) (w 0x13ca148c6a309e6 0x1a7c4f147ab8cee 0x6645808e7a90af 0x33ac76c49dd8a12)) (q (w 0x27742d085731b02 0x10c22d0c5090332 0x124c76c49dd966a 0x28462b9886493e7) (w 0x17c23b0c65f0ec1 0x19a45de45f18d3e 0x25f43b784fa950f 0x13e429685848edf))))) (q (q (q (q (w 0xffc6fc452d89ea 0xcd41d94a9b8c6a 0x11ec2144a9f8516 0x349462087529593) (w 0xb14499839e95c7 0x2bde17c82ff04e6 0x2c4634f85791755 0x494095802f0b19)) (q (w 0x1ec3ef458d998a 0x3f52590c145162b 0x441a59acfb3009a 0x5f42c94b3d8676) (w 0xbc0098ba49697 0x49409584c1097a 0xc401985e096b3 0x33a5afce530252))) (q (q (w 0x2d9e25a82c7022a 0x2dbe337867b09e5 0x21ac5c2c4a110d1 0x2e9e250887a973f) (w 0x7d43db827f1d79 0xb146264bab846a 0x2f1e68583c5177b 0x172a5e8c0c30235)) (q (w 0xb440d1865510aa 0x222a42ac33105aa 0xb3a5f4c4a1000a 0x296449542cf8662) (w 0x14346ba87c89257 0x1f261fc86a31b42 0x2e943c5830d0e9d 0x90c108430d87de)))) (q (q (q (w 0x1d3a5d2c1a70956 0x21c3e582f10572 0xc36250830d0c4e 0xbb401980bd17e9) (w 0x39bc7af86af05e6 0x17c205ec30d03b2 0x43f25f8c57911ba 0x14242d24bf58c16)) (q (w 0x2406480856e9813 0x2c7a607c57910ad 0x116449e4b1f8d82 0x308e25284bc983f) (w 0x12f257dc54315f5 0x15e46044a5d94ba 0x188e31183ee9813 0x31be2ef8cb10bb9))) (q (q (w 0x3062658c54709a9 0xc40934cbf8302 0x33963c68c6e99bb 0x33d61e08965078d) (w 0x39ca680c69109a5 0x144c6584d1b857e 0x34ee2bb8d729963 0x3bfa6a8c5731ae5)) (q (w 0x39426c4d59893a 0x2d6c0248b169abb 0x43c4c64d67857e 0x340e0738d02931b) (w 0x32b62d58f5f1959 0x1bca557c187155d 0x9542344d9987fe 0x45526cdc2350496)))))))) (q (q (q (q (q (q (q (w 0xf646ab4daf8052 0x1a6e34d8d0c9b7f 0x1082686cdbf1abd 0x280c7d34dbf9802) (w 0x15c62b8858e9407 0x2b4e35183ff15a5 0x325a6e1c4fb0861 0x90c1d94c978d22)) (q (w 0x16bc55d4df18492 0x30c06581689bf3 0x383e19e82d49c13 0x325a0adc52b02b5) (w 0xacc1674c978962 0x164c22a847c859f 0x41fc1774e1b8b2e 0x2b965728c4c9c83))) (q (q (w 0x88a722c5731b71 0xfe47cc4e4d8556 0x35761ed8d5c9cb3 0x32c272ec53f09ad) (w 0x36c26b4cb181c2 0x31a739c6910962 0x7c54240c7804a 0x32c467e814509ae)) (q (w 0x165a542c18d0a8e 0x18548414cb18032 0x39de08684f89ceb 0x39fe215842f0ab5) (w 0x3c274bc0dd0279 0x6442d34eb58012 0x191414c863a9d73 0x1be154806e9d7b)))) (q (q (q (w 0xf0a154c4031a41 0xae44294d218696 0x2ef65de83be9d8f 0x2fda285c50b0d61) (w 0x193a769c37f0702 0x123c6764ebd9d7a 0xa645b490da99db 0x3b6623c858e9dab)) (q (w 0x366276fc2c9019d 0x18347f14d998d46 0x12b428184f29def 0x33c63538cf09dff) (w 0x1a8459b4f018a1a 0x3bfe3518efe9e23 0x32e2769c37b1da5 0x2da46d34cb9810e))) (q (q (w 0x23864708f849e2b 0x376a796cc6b0839 0xabc0c74ddb8856 0x18bc2bf88569e8b) (w 0x189631286f89e8f 0x32827a7c1850765 0x272c18386d3208a 0x2cda7a9c6b7118a)) (q (w 0x100c6aa4f558d3e 0x33560c28cd49aab 0x1a9c163811505fd 0x1ac1fb87cc9eb7) (w 0x3960728b709ef3 0x3d4a5b8c6a309ed 0x3d7c37b4f7f82f2 0x164c0c28f7e9f0f))))) (q (q (q (q (w 0x3ad60068eb49eff 0x31626980c50a69 0x1c0c705827f13c5 0x3e363448e0b8d82) (w 0x35b249fc93f1dd1 0x2b6463b4f9b86f6 0xfe47964fa787b6 0x216a796c50d1b42)) (q (w 0x93434b445388a6 0x1a5e110824d8622 0x216e0958011126d 0x18121e7c013079d) (w 0x39a2302c7150f82 0x26ea0c8c1910a8e 0x12dc36549bb896e 0xafc18882dc896f))) (q (q (w 0x1b2c0668b4c8d97 0x2d32064c68f0192 0xc5c18d8c2b0186 0x16bc35280c90cfa) (w 0x8ea064c68f057e 0x1a3c2d781f51a0a 0xafc85743178192 0xb8218dc6a5062e)) (q (w 0x1a3c0e385c904ae 0x32418b831b2132 0x32615f85af0d4a 0x1a940fb8ae91575) (w 0x32400782bf0b5e 0x3412064c5af218a 0x100c7d243178d1e 0x12cc504431b8d4a)))) (q (q (q (w 0x7241f185ce8807 0xd8c17043e38d1e 0x293a1b1c68f038e 0x173e3478acb14b2) (w 0x2cea365c10f1675 0x2e045a74a09822e 0x2002527c2bf14d2 0x211a59dc7ff0942)) (q (w 0x2212682c8450942 0x1f1c7e84e699562 0x2244250889c9f4b 0x134c29f8eb49f67) (w 0x259226cc4af09b2 0x9843934fc3858a 0x31041d983af0db2 0xc1c82147279a4a))) (q (q (w 0x3f262bc8d449f8b 0x1c22697c68d1a5d 0x35be35a86511ade 0x29067718bed1481) (w 0xcd41d682430da9 0x23141368ca08487 0x1cc633f87309fb7 0x21924a3c691128d)) (q (w 0xe4c4b848658aea 0x3c0e2a18f029fbb 0x302248cc5111231 0x1b1c5004c098332) (w 0x35462598d509403 0x396273bc4b51ced 0x19fc5414e598a0a 0x173e1c985ce8cff)))))) (q (q (q (q (q (w 0x942541c24f1079 0x1a442c042518d0e 0x1afe35086be8b03 0x43c26ecc10f1bb1) (w 0x23ec8474ff38cd2 0x2e962fb8ba491f7 0x2d7a7fdc50d027d 0x2ae441c4b5f8bea)) (q (w 0x22dc2fa88b09573 0x2b2c4998e32a003 0x38ce0f884e3071e 0x34a2807c497188d) (w 0xf5477b4d298332 0x17ac138885ea02f 0x1b1c8b2501f8c92 0x34a42938934a047))) (q (q (w 0x408c41f49358332 0x40ae2fc8838a04b 0x2a0c44250379052 0x40f66748c469507) (w 0x19c450b82710bd5 0x121c23a50438d3a 0x1f4c7c48624a08b 0x91c4f546259f5e)) (q (w 0x44427c4c33b1e56 0x2b5672c8d9915aa 0xbea7d7c4a11119 0x2e9c43c504d9596) (w 0x16de2db8210974f 0x32842c78aeb154d 0xf742e64aa7918a 0xc2418382ee8b9b)))) (q (q (q (w 0x415607182d88613 0x407a6c6c0d91b19 0x1a8c2f481c1080e 0x1a3c7f18d070b5e) (w 0x31f624e8c7c880f 0x341e2508005111d 0x3db2693cd270861 0x11546504f6d88b2)) (q (w 0x378c11d501f88ae 0xbf4162913b12e2 0x378e03a8e9692e3 0x3a5e20b84451929) (w 0x2bb2356c9390d59 0x2d940fe49399336 0x2d962a38d429337 0x416e2fc81d911a9))) (q (q (w 0x345625785371a29 0x7046f789330445 0x419e0c187ee9bdf 0x264a645c50d1915) (w 0x70c115499380ee 0x41c65b58a328387 0x2bd25c5c10b1715 0x21d283fc0e50cf6)) (q (w 0xfe478d4b8b9716 0x12bc29b8d3e9e37 0x420e60084189a7f 0x39c072801d1c55) (w 0x34c83c40e58d22 0x3142845c2bf01c6 0x14346e04c518cc2 0xafc4d64dc18222))))) (q (q (q (q (w 0x43425a8b50935b 0xba438b4b518a12 0x1e760bb8c330f3a 0x1d6c0958059051d) (w 0x2fb457087150e2e 0xccc07e80f9139a 0x61466a8d390646 0x1d6e42d90f88667)) (q (w 0x34e407e879d0665 0x1d343e98ee28667 0x39b47a08c6d03ca 0x2902185cbd50616) (w 0x1adc5b9832518da 0x904185824106f6 0x2fb469c80fd0eb6 0x33541bd830f139a))) (q (q (w 0x3122185c333030a 0x5cc74d474d8bea 0x7c405b475b958a 0x494409812a816f) (w 0x204e07081448f3b 0x96612c844d0c35 0x11363008f171e55 0x164c4e5815f1ea5)) (q (w 0x3f6a0afc567172e 0x3d0c3e949cd8ace 0x1f446e481209483 0x370483047d18eca) (w 0x27260ca89c895c3 0x342a1f0c3e109a9 0xa9c2e14b45968a 0x2e5e2368a148b87)))) (q (q (q (w 0x320a283c6810a0d 0x10bc2ab468180ee 0x744eb4c498856 0x3e92641c6771aae) (w 0x181c6424cd58eb2 0x3caa771c7c70852 0x3f1436b4f419be2 0x384a7a1c6b7143e)) (q (w 0x285c4ff4fa58aee 0x1c9c2cb49ff8476 0x3f167a38e668e4f 0x10dc3694fdb9f1a) (w 0x1f43e650618b1e 0x3b7478047cd8936 0x2ce04780b2a11f 0x3b8a0e1c0770385))) (q (q (w 0x24cc71f50978eb2 0x3f5c35a86c90dae 0x319c2f04933872a 0x196c24f865705e2) (w 0x38fe1bc871498cf 0x3f6a84cc60d0c91 0x2f841794fdb8d3e 0xdec0ec85f91e42)) (q (w 0x1eae3d58d4c97c3 0x3df26a6cb951f39 0x3bec7474f7d8c3a 0x3b545724efb8202) (w 0x2b9615583590d16 0x230249dc93b1759 0x16da5d6cee7135e 0xd3437245b783a6))))))) (q (q (q (q (q (q (w 0x2bf657e8afe869b 0x360422188650861 0x15146e885110b4e 0x1ba4126864a8887) (w 0x2b7c4154aff8c22 0x18a42d7885e9ba3 0x2964415485f8d3a 0x3e76718889a9dab)) (q (w 0x40f284dc4590bb9 0x125c816503d892e 0x166c2cc8afea05b 0x18a46e78b290862) (w 0x166e3608e312046 0xdec0ec8c430ded 0x310e002883c95ff 0x10c26e7c0f91975))) (q (q (w 0xc5a69dcd511a76 0xa8c1e143178b5e 0x14143d542a386aa 0x293a3d5c6a307f2) (w 0x3eba332c6650cda 0x23bc4604faf800a 0x127405a50a586ae 0x3d767ae89ea816b)) (q (w 0x3552857cfa70839 0xdb441550b18222 0x4d4098907e86db 0xaec76341318d22) (w 0x375615f8dd4826b 0x3b1e1ac8ae5078d 0x23c283fc5db1431 0x3f4426050c781d6)))) (q (q (q (w 0x432e36384309fa3 0x142c866d1571065 0x128444550cf99a2 0x128440c50d3912e) (w 0x128444a50d79066 0x24da86dc8a121b3 0xdfc07c80fd1f62 0x3ec60ec89f71cca)) (q (w 0x18840ef8e6f04dd 0x2ed286ec38104ce 0x2fb413750e190b6 0xe04133862103be) (w 0x15f40a8891684cf 0xca437641518d8e 0x1d943bc838904df 0x194c25383eb20c2))) (q (q (w 0x77c77884e909da 0x43c6159810105e2 0x427a87ac3291809 0xbc4177830904ca) (w 0x43f621d8784a1f7 0x16ec3c251078b76 0x24dc52a84c1002e 0xbc413281e08f0b)) (q (w 0x36e20f0c2b311ce 0x9aa887c69f0afa 0x146c073826b8a86 0x447e1fb8416a223) (w 0x4c21a80fd13c9 0x165c09584a50946 0x12f42608593024a 0x304c2c649e582f2))))) (q (q (q (q (w 0x1a4469a83708b1b 0x44866588e1a9827 0x44a6069810d1ab5 0x67a6f7cff71bdd) (w 0x1be0df88c300de 0x1062782c2b71e09 0x186a7fbc04d007e 0x34740e186811326)) (q (w 0x70e24b824f0556 0x280a340c5791ff1 0x1a9c63d82f920e2 0xc4c68549939596) (w 0x42ca189cb6b06de 0x13bc649436f977a 0x40fc4c98505092e 0x112c30d4b6b849e))) (q (q (w 0x342e1dd8d1c977b 0x1572649c3f91925 0x1bae2bb8e570dd6 0x18ec4cc842b085e) (w 0xfcc2bb8474a0e3 0x202c52a87fea167 0x167c07b8537024a 0x42cc21885731c8a)) (q (w 0x41c432585fd0c2a 0x2b2c1ca8393013e 0x5cc0cc819b0772 0x1a9c0048a3506de) (w 0x125c649824f207e 0x192a51ac5050386 0xe4c1da825720e2 0x1a9c24b824f1596)))) (q (q (q (w 0xa641dd8bc6876b 0x342e68583c4978f 0x95c5de8b6b1a81 0x2f1c6854b6b849e) (w 0x2f1e81f86a7076a 0x2b7438286751689 0x2b7635383950af2 0x724523801b1bbd)) (q (w 0x2f1c12b8b6b0626 0x40fc353824f06de 0x70c24b8c9315ba 0xed451a43138a0a) (w 0x70c81f8add0626 0xc4e24b85051926 0x1baa1dac33d1e55 0x1bae215842f07e6))) (q (q (w 0x206251ac33d101d 0x39d256eca371c1e 0x68c56e4b6b854a 0x2f1e19e89b695bb) (w 0x128440c8845111a 0x324e886881a908b 0x324c4228add20c9 0x1dc05b9048908b)) (q (w 0x2b761eb842b0012 0x125c56e903f1089 0x21161278313107a 0xf5c28d807515d9) (w 0x211c60c87e69927 0x27b40b9819b22ae 0x2b7459d88451056 0x21161898c93092e)))))) (q (q (q (q (q (w 0x3bbc2c48bdb0809 0x21142888f030a86 0x2424b842b085a 0x354c21848458626) (w 0x2bb2500c3951402 0x10c429b84d50036 0x3e6256ec3db0a22 0xee468c4c9387ea)) (q (w 0x34a42d28acd0c9a 0x2424b8cd708da 0xf6c56e8c930386 0x2c6441541c38a22) (w 0x272c18f833d0773 0x93c407883f107a 0x2d941ed81c30832 0x70e50084970a22))) (q (q (w 0x2b762d285270b4d 0x2c664448ebf146d 0xc4c42281c32199 0xc4e1e48dac8387) (w 0x20aa422c33d1545 0x203c42289ed93da 0x211667d824f107a 0x324e01f803d05f1)) (q (w 0xefc16382f7019d 0x95c007861902b2 0x186c035892b046e 0x131c266841f1bee) (w 0x37d42368e7d07b2 0x347488b90c108e2 0x93c67082ab1666 0x10c42888cfb092e)))) (q (q (q (w 0x131e8668a01108a 0xf02266c58b1fd5 0x23141b986d7063e 0x270c09f43c18d6e) (w 0xf044058b8b206a 0x20fc26685a50abe 0x144424b824f05ca 0xf068668a01098e)) (q (w 0x95431d81f11c99 0x2ccc68e861b046a 0x2c6a263c24f0556 0x2a3a0fbc1f70bce) (w 0x204331800d1492 0x1336352841f0bde 0x202c40683b50fe5 0x134406780f7024a))) (q (q (w 0x20ac1638a9515da 0x1794204800f0102 0x95412b84cd07fa 0x12bc67d85fd0c36) (w 0x14c42978add02e6 0x28540fb86a51cfa 0x10bc68a84c7049e 0x144449a85371ab2)) (q (w 0xb3462641f7892e 0x28040fb8d1d0776 0x14bc24b851115ba 0x7de29b8e7d0a62) (w 0x3af4263c2350c35 0x93c50a81f70c76 0x34542178a01092e 0x7de0e190cd0782))))) (q (q (q (q (w 0x30921e0ce450861 0x141408a8ad71c8a 0x35446e144cd8d4e 0x13463538505022e) (w 0x7dc26884cd001d 0x2dac4c941f78386 0x134656c824f207e 0x223a135c51104d5)) (q (w 0x179e44d85e58942 0x2e4c2c48d670235 0x2bec13581990186 0x10ac2888cfb1e06) (w 0x1da4415461b885a 0x186e30d90cc908b 0x2ccc5b58ee50c75 0x10ac155896d1fba))) (q (q (w 0x7f413d8a708c77 0x18ec5ed8fb51232 0x3c475a82c70962 0x6642c4839516b6) (w 0x33ec7818afb04d6 0x134430d90cd0a22 0x70c0fb842b085a 0x291425181208387)) (q (w 0x56c0b841f78982 0x2ec4415442d82d2 0x186e617882a89a3 0x18ee2a783591275) (w 0xb52495c7750705 0xcec795896d848e 0x268471d89329327 0x26866f790189267)))) (q (q (q (w 0xcac5758ce51869 0x17d44e587a1067e 0x1adc44d88990b56 0x28062b485630ace) (w 0x454007806f0779 0x1be15f894318f6 0xcac1b98aeb0ded 0x272c03787a1067e)) (q (w 0x28043c48839106e 0x47c1558e331342 0x181a3d0c5630d6e 0x181e21b847d0f8a) (w 0xcfc50f8597215a 0x20a400386d70b66 0x29b42b385690f42 0x1adc41581c302f2))) (q (q (w 0xef415787de8f43 0x924303859702e6 0xc7c2e78a1f215a 0x20a400386d70b66) (w 0x1f162b485670d6e 0x4544cf841109f9 0x3c5658c3f096a 0x250c1ab88c300de)) (q (w 0xafc74c880f0d4e 0x70c3e282ab0abe 0x1e847bf811f0dde 0x2a9a037c83d1056) (w 0xcfc195815f20c2 0x7f20afc6b71396 0x3c6ad87a19b42 0x376c1f347c591da))))))))) (q (q (q (q (q (q (q (q (w 0x14343e28c9d1fee 0x1a9c08982ff1692 0x71482a499f857e 0xfec241852c9343) (w 0x2d2428687c5133e 0xafc353811305fe 0x29642e78d031342 0x44c5a488c11406)) (q (w 0x173e37782bf0d4e 0x38447498b0b2149 0x1f160b986ef1d32 0xabc4628bb71395) (w 0x5cc3e280df1d26 0x173c3778e990b26 0x37e0e1882b0fea 0x5cc3e2c6ef1d35))) (q (q (w 0xabc749499f8b9e 0x71456587c5077a 0x3d4a0e2c9af20aa 0x267c3c481c502ba) (w 0x1fd42e780df1d32 0x70c1d1806f107a 0x3a037c6ef1056 0x1bc41a40df8f42)) (q (w 0x33a468b406f8386 0x19320e2c3bf08c2 0xd1c86945cf8936 0x67c09681330226) (w 0x29c4339852f0b9e 0x38741dd86311682 0x2c5c0e2835714b2 0x2b7c3b48b5b1ace)))) (q (q (q (w 0xafc45586a1072a 0x2b7c71d87688267 0x1d54301874e8777 0x178422d86270f96) (w 0x301c32886b90bbe 0x209c45c86d90dae 0x7a41dd8851117e 0x2964565825d1626)) (q (w 0xc7c09982bf03a2 0x20fa099c35506ae 0x4ce15f8133162e 0xe546b381c5162d) (w 0x70c0378133107e 0x3a037c82b057e 0x126c20c813380ca 0x251c265819f20f2))) (q (q (w 0x184c73a8ecf1bba 0x5946fb8c65039a 0x2b9431d8b9d1b4e 0xd646258c3b1d8e) (w 0xafc037868b0a9e 0x458a037c1c31056 0xe2a0b2c5850906 0x3004325861d0dee)) (q (w 0xb9437286b50d86 0x184c1c78c4d06e6 0x6ac51b43599596 0x14be8ab8b188777) (w 0x28dc41481ab106d 0x1bc1c98f151062 0x67a1acc3590d12 0x1fc2078abb1c2a))))) (q (q (q (q (w 0x11a424d80b703e2 0x184c1ac8b9b17de 0xe3c0e18acb189a 0x2de1c98b690726) (w 0xdba1acc01b001d 0xe3e05b84610d4e 0x20ca207cd071135 0x14be297854f800a)) (q (w 0x14ba2e7cbe9112d 0x2dc230806f071e 0x1d6c2e7438f9b4e 0xefc15287b70226) (w 0x451c31f85e88a5f 0x46c0b183f90dd2 0xb3406586b3033e 0xa9462687b7058a))) (q (q (w 0x1a9456283bf055e 0x2dac21841638a5e 0x19c43618ff31a92 0x70c1c786a502c6) (w 0x126c0504163816e 0xa0432683030086 0x18b40fa90c10cf2 0x2262050c6a50ec6)) (q (w 0x201a166c8471f6e 0xe3e3fb88051b2e 0x494095802f216d 0x228c425881f02f2) (w 0x2d7c1128cb48a5f 0x213440885ab02f2 0x26dc4244225936e 0xc7c899852f044a)))) (q (q (q (w 0x8965b4825d06be 0x161c2fe83f90599 0x18b40fa80990c8e 0xa64165811f044a) (w 0xa64050422596d2 0x226475f84aa8143 0x6ac68242cd908e 0xb340028faf1caa)) (q (w 0x2a3433e42cd881e 0x16c418f86db0dbe 0x149c4ce452f8d4e 0x14bc0b2c16505fa) (w 0x1a9c8478edd0226 0x28414c838f059a 0x44c0b240a196d2 0x5963538299211e))) (q (q (w 0xb363fb89b71009 0x22621c7c6330b9d 0x195479a452f9f5e 0x180e45088470dea) (w 0x1425089151129 0xbe429780f70c06 0x3a641c7861d04f6 0x2b140b281730b9e)) (q (w 0x89405085fd059a 0xa6418f80b70386 0x286037816316d2 0x191c33586791689) (w 0x1a1c3058251147e 0x2dc03782cb0142 0x58c5b4829906ba 0x456c809819e8143)))))) (q (q (q (q (q (w 0x2da40508b9b03d2 0x2860e1816306be 0x3aba05bc74f1255 0x40247ef41638642) (w 0x12dc21841658b7e 0x94671b8832844b 0x331a14ccaf113fd 0x2b9c40a42cd8caa)) (q (w 0x12de19a8758871f 0x2c4a166c2cd05a1 0x1c41546038736 0x18ee24b8938800f) (w 0x205231fca5b02e1 0x131c32446b399a6 0x143e28786b0898f 0x1b6e31583ff0b0d))) (q (q (w 0x350c33b8d4912c1 0x2b6448946dfa18e 0x15362a68eb88eab 0x1d6e16180db05c1) (w 0x428a099c0710265 0x25841f047638ac2 0xdd480a43e18862 0x1e860e88c688ed3)) (q (w 0x1ede8398a0701ee 0x4d6177813505e5 0x39723e2cc131055 0x3e6c3f2484b895e) (w 0x21362a9881a8fcb 0x20ca191c3231279 0x36bc71548518202 0x206a489cbeb01de)))) (q (q (q (w 0x2402495c87b066e 0x7446fd493988be 0x267e0bc858c933b 0x1b52112c2c90449) (w 0x2e5c21842c9867a 0x26861ba8e3e8dab 0x350a4ffc3db20dd 0xd5c4154a018aa6)) (q (w 0x28fe80e8eee86af 0x288a52cc5650b1d 0x288e37f864b0d6a 0x4fa538c0e11379) (w 0x20aa546c0e10a06 0x28442184a8f973a 0x2aee1f98db6954f 0x2f32562cf411e99))) (q (q (w 0x1a7c7a38f8d194e 0x23861bd88e095bf 0x2622573c0ed1055 0x363c3804b138926) (w 0xb0c4154b198c62 0x3b6076863e8587 0x3b1446685db13e1 0x52e0a587208c7f)) (q (w 0x401a390c17718f1 0x37c41d98cc7047e 0x44463b4b1b865a 0xd861b0882a9683) (w 0x20aa0dcc1b91055 0xb7c41542db85b6 0xc06180882a85bf 0x20aa460c8c11055))))) (q (q (q (q (w 0xd2441542dd85ba 0xd561aa882a8693 0x20aa073c0e71055 0xb6441542e185c2) (w 0x230e461882a85b3 0x20aa078c2cb01e1 0xb2c07a40e981d2 0x35e06b882a81eb)) (q (w 0x20aa069c0d31055 0x38c41540db81b6 0x3be077882a81c7 0x1a4a345c68b1055) (w 0x1a4441546938596 0x1a3e347882a8d23 0x20aa0dfc1bf1055 0xb0441542bf857e))) (q (q (w 0xd3e1a7882a8583 0x20aa1a8c3511055 0x71c41541c18382 0x7260e4882a838f) (w 0x73a0e5c2cb0395 0xb2c1b541cf8596 0xb5e16b882a86d7 0x20aa1b2c3651055)) (q (w 0x26a441548ff91fe 0x2926524882a9353 0x20aa502ca051055 0x2afc4154a5b94b6) (w 0x2cb6596882a957f 0x20aa3bec77d1055 0x2ad44154a6994d2 0x279e4f3882a956b)))) (q (q (q (w 0x20aa5a2cb4f1055 0x2d544154b47968e 0x2d265a4882a969f 0x20aa57acaf51055) (w 0x2b0c4154b439686 0x2c9e593882a9587 0x20aa595cb2b1055 0x2f644154b559722)) (q (w 0x2e2e63d882a96b7 0x20aa5c8cc3b1055 0x242441544398872 0x2e5e615882a9213) (w 0x20aa3d6c7ad1055 0x242c41548f391e6 0x25264a4882a9217 0x20aa5cdcca91055))) (q (q (w 0x2e844154adb95b6 0x2e86638882a973b 0x20aa5d8cc4f1055 0x34d44154bb797ba) (w 0x2f766c4882a97b3 0x20aa342c6851055 0x388c41548ed91da 0x2fae70f882a97d3)) (q (w 0x20aa4aac9551055 0x381c415471d8e3a 0x304e1658d5697df 0x20aa615cc811055) (w 0x37944154c2f9c4a 0x312e6ef882a9877 0x20aa4a7c94f1055 0x255c41544098812))))))) (q (q (q (q (q (q (w 0x313e746882a92af 0x20aa632ccf71055 0xb2c7404a219442 0x31c666d882a98d3) (w 0x20aa5c6cb8d1055 0x3e044154c7b9dce 0x25be4b7882a9903 0x20aa654cfa91055)) (q (w 0x2d344154cb5a082 0x331e7ff882a969b 0x20aa468c8d11055 0x40a44154cdba05e) (w 0x3396819882a99c3 0x20aa67bd0471055 0x347c4154d05a032 0x252e4a5882a9a17))) (q (q (w 0x20aa477c8ef1055 0x25144154d19a0a6 0x347e885882a928b 0x20aa69ad12d1055) (w 0x340c4154d51a18a 0x26616580989a07 0x440a6abcda31055 0xb2c30c4d598596)) (q (w 0x138e271882a8c33 0x20aa237c46f1055 0x8e441545818b02 0x356e7b7882a8473) (w 0x20aa5c9c2cb1725 0x34044154d899ce6 0x346e68d882a9a03 0x20aa4c6c98d1055)))) (q (q (q (w 0x325c4154ad195a2 0x251e4a3882a992f 0x20aa6b3cd671055 0x293c41540c98192) (w 0xf8e1f1882a949f 0x13621b1c3631055 0xb2c75a44d98596 0x34fe69f882a9b1f)) (q (w 0x20aa203c4071055 0x314441549ad935a 0x320e1658c8298a3 0x20aa6cbd0551055) (w 0x422c4154b8f971e 0x396072882a9b47 0x20aa5d6cbad1055 0x3b1c4154dad9baa))) (q (q (w 0xa8e151882a9b5f 0x20aa332c6651055 0x4c4415475b8eb6 0x2b96572882a8263) (w 0x343249dc93b1055 0x44a441542cb8596 0x36de888882a9a1b 0x20aa18bc3171055)) (q (w 0x244c4154ab39566 0x2f965f2882a9227 0x3982076c0ed1055 0x299a1e6c3cd1322) (w 0x2242415c0130022 0x3f47bd4dc3a19e 0x17362d785cc9bab 0x1adc37b89391189))))) (q (q (q (q (w 0x37765da81269273 0x3ce2480cd2d1201 0xdfc15982f12152 0x377e0d481a513ee) (w 0x226a6f2cabd0861 0x138a6e1cdc30942 0x14145fc44e39296 0xb041a782e09bdf)) (q (w 0x381e29581589be3 0x12da542c5131509 0x350c47244b7864a 0x15d429d8d449c2b) (w 0x12b428088d29c3b 0x36cc4748f4c9c3f 0x2bda711c17f0eca 0x105c32484ef043a))) (q (q (w 0x1bd41e9861d0842 0x17f44db84311052 0x1adc2af83311e56 0x167428288370d4e) (w 0x15cc2bc84ad0d4e 0x35dc417883f107a 0x30fc2668579091a 0x70c23185051b12)) (q (w 0x13be6bb883c843b 0x8422785fd0599 0xf4c6808331001e 0x70c41784ef095a) (w 0x247c10e848d04d6 0x241a010c505095a 0x167428284310ae6 0x8601084ad0d4e)))) (q (q (q (w 0xfec10ecc9b1a11 0x20f451a86ec859b 0x9aa277c82d089f 0x246432f82cd1c2a) (w 0x141424683d3095a 0x35dc01084ee859b 0x14141e984ad1a02 0x31421842cd859a)) (q (w 0x19a46988b9309f6 0xb3425685050cbe 0x391461284f8818b 0x12362828d3b0232) (w 0xfec28284fb13b9 0x13bc2788e7c89df 0x197c698800f09e3 0x842568505091a))) (q (q (w 0x3146dc46f5859a 0x30c27d84310ae6 0xb34282800d1b12 0x44427740c58dea) (w 0xb3477680d5001e 0x3c16684f089df 0x31406c85051a86 0x31406c848d09de)) (q (w 0xb3401084ad09de 0x34ec3e184d48043 0x12b401084d70cbe 0x14d2062c505059a) (w 0x10c42b98db90196 0x197c330859d018a 0x1414166802109ae 0xca40f04021895a)))))) (q (q (q (q (q (w 0xb4c0d881b30dda 0x31641b883d0566 0x78640a910d10e9 0xaac68e40c5818a) (w 0x20fc4e5883c859b 0x2dbc16e831f091b 0x15dc07b8761018a 0x151c05c8c251c3e)) (q (w 0x13ec0618e2d0a0a 0x150c26685370862 0x2b4c41c80210a8a 0x150c29b84310a0a) (w 0xd6205cc4ad0042 0x31626784191d4e 0x2e408c803d16c5 0x1a9c28283f309f6))) (q (q (w 0x3a08cc4ad0b3a 0x1d8425680c511e2 0x15dc08c840107e6 0x125c05c80210a0a) (w 0x3092010c0211992 0x1c2a05cc5390a92 0x455c44440c59df6 0x3bac1f180948233)) (q (w 0x2cac0c5819506aa 0x1d41ee82d90056 0x2dca015c1c918e2 0x158c1248aeb1bfa) (w 0x374204ac9cb143e 0x15f437f4359832a 0x369a1f1c69f0d8e 0x104c27944cda172)))) (q (q (q (w 0x93c41744139ea2 0xe0441e8835105a 0x39141ef44ef86fa 0x12b427f8ea11ad2) (w 0x13c6064800687bf 0x14d63b08b6f05bd 0x14e667881130cc9 0x19be32f866f05bd)) (q (w 0x1adc2608a450f09 0x29545e287848deb 0x5f60be847a8e17 0x12941788cb91261) (w 0x15746c044a58cb6 0x34ca3c2c42b085e 0x23c62bc8c090882 0x171a483ce7b0b4d))) (q (q (w 0x4f24eec3d50c1a 0x28d6034850d0222 0x24dc15a8f1d1bc1 0x16c02a89e91da2) (w 0x1560d585fb042e 0x18241a187710f8d 0xcbc426889e80b7 0x15c10b46098662)) (q (w 0x21360e085ca8ee3 0x29ee53d824d0c8d 0x1292569c3ab0421 0x9b44fb44a58cae) (w 0xb0c16e4af784d2 0xdc15d810696df 0x17e460e89cf05e6 0x1d4c552872d03b2))))) (q (q (q (q (w 0x11841b7472d86f6 0xc9c19c8f3886df 0x1f6e07087da9813 0x21d2304c60910f5) (w 0x1f6264dc815067a 0x1f666c188cf0a2e 0x1072698c4410ab5 0xf6434685c7088e)) (q (w 0x233c25786770a2e 0x1082223c7d91b06 0x3a4c2cb47d999b2 0x11dc3ed883519b3) (w 0x35743ec849b092e 0x145c2238d830d1a 0x443444f444787b2 0x60c2cb47d99036))) (q (q (w 0x202a3edc7f30fba 0x200a699c7ef1c72 0x34ee40e87e91c72 0x34ca14dc29b0b2d) (w 0x1f6c0288447221a 0x120c218853d1a76 0x11dc22084970936 0xf6420e841700a2)) (q (w 0x443440a47db888e 0x1a9449b81e09a67 0x14a46af80c71a5e 0x405c0d1855b095e) (w 0x1473f84051aca 0x162c3ed868d09be 0x7864e3812a818f 0x35dc3af49c78b2e)))) (q (q (q (w 0x271a3afcdab07b2 0x1d7c40589c782f2 0x111c1ec880f221a 0x206c4e388009a77) (w 0x111c1ec80c71a76 0x271e2a285ce818f 0x359469dc1a31c1d 0x22a440e8e7f080a)) (q (w 0x360606389c70fb6 0x19326c1c9a30255 0x72c218821f08da 0x41d42e3801d04aa) (w 0x125c1ec868d0cd6 0x36ae4a085431a2a 0x66c6af801b0101 0x335c81685a51906))) (q (q (w 0x250424b844707b2 0x37862d791389b73 0x360e028807d1b05 0x2042d280ab0c99) (w 0x37d466b84471b06 0x37846dc83d9092e 0x250468a85431b56 0x357a040c7db1b02)) (q (w 0xf6403b801b1906 0x150c04087f48a87 0x2062238d811282 0x171c35b85fd0591) (w 0x30b4475866b1156 0x8425683d90d1a 0x156c69d90648593 0x150c5c982c90a4e)))))))) (q (q (q (q (q (q (q (w 0x20743af88a91c5a 0x31c0408021088e 0x38b406182c88fb7 0xf8c1da88aa8593) (w 0x942e585fd0c7a 0x34c429382c9001e 0x22a440e87db0842 0x20471680210ebe)) (q (w 0x1012040c3d9018e 0x20ea063c42b202e 0x156a040d0cf0102 0x19dc03589dd1282) (w 0x13646af8dbd0596 0x1a3404080091b1e 0x3c2040c44707b2 0x135433b84b107ca))) (q (q (w 0xf64346808109a6 0x35f42184081888e 0x304c00789dd00d6 0x2a4c6c68677095e) (w 0x2041ec868d09a6 0x3c2418f7881e3 0xf6425884311826 0x10c4241911e8593)) (q (w 0xb244728d5e8597 0x3c42a8853f0596 0x36fa1dac3d90102 0x3c429f83b50a86) (w 0x3a040c3d90102 0x212c33b82cb1aa2 0x1a3457389bd1abe 0x3c61ec8081192e)))) (q (q (q (w 0xf640408c97001d 0xb2c2478084876b 0x354433b88f28597 0xf6416583b487cb) (w 0x200a1dac08107ca 0x25d4424429b8536 0xa6c66c881d0fd2 0x3454078844708ee)) (q (w 0xf9400780850936 0xed41ec8081192e 0x4354428886a89a7 0x2134321822889b3) (w 0x214020804d09a6 0x20464b83e5001e 0x3a4c3f444d387b2 0x11dc14d812b1dae))) (q (q (w 0x111c269841d00a2 0x21424d8d1501e2 0x325c1f283b5001e 0x1f7a040c3d90102) (w 0x126c22387f50306 0x2143f587f4810b 0x20ca042c4470936 0x20423b85011e5e)) (q (w 0xa6e1ec885481e3 0xc7c41788cb08c1 0xf646e2829b05aa 0x20fc04281c10346) (w 0x190c11540f181e2 0x21420a80f10b96 0x202a042c08107b2 0x60c3f340f1a0ce))))) (q (q (q (q (w 0x287407880051002 0x204280849b010a 0x2042888835088e 0x2042888834810b) (w 0xed6035911881e3 0x106c2358ee91b15 0x33b21dac62f076a 0xcc416a43e58556)) (q (w 0x11862af8b36882b 0x106c01f803d0605 0x150e4ee843089a7 0x2692321c6710d8e) (w 0x71c2e5475f8096 0x17f47f447db8c1e 0x227a424c60b0fd7 0x17f450f48f3943e))) (q (q (w 0x26966c3860892eb 0x172c0d189371099 0x172a426c3d91092 0x2a4e1ec88491bfe) (w 0x76410990890bc1 0x211c44d85f91727 0x17e40ec80c4908f 0x75c3cb40c58202)) (q (w 0x418450c8763122a 0x31445b86b71bd6 0x1441481010ace 0x30540af8f52818b) (w 0x142b380c51016 0x68c4268a93108e 0x171c7f185cb0b52 0x111c1ec868d1092)))) (q (q (q (w 0x3c404280810a02 0xf645c98838818b 0x75e81b8829010a 0xbc42ec86d3116d) (w 0x194432c810114de 0x1b4c40547978cae 0x16a42e385fd0f2e 0xf6434681d70ca2)) (q (w 0x8520ebc005088e 0x187420d80511436 0x7645f185df07d2 0x1e5e3fb8807226a) (w 0x1fde0808fc105e1 0x1fdc41481d91071 0x16a43cb883d0bfa 0x75c0d189d70b96))) (q (q (w 0x14042844707b2 0x3f541388c4683af 0x2140eb883f10be 0x2f9a0ebc2e5018a) (w 0x3f1c671864508e2 0x1e5e1ec860b194e 0x20ca3d1c66b0f45 0x75e040850103ae)) (q (w 0xb3e0d182cf0381 0x211e04085011065 0x3a52424c8510fe9 0x49c69c882f00a2) (w 0x1fd441e87f703a2 0x142e585fd1092 0x140407881d7108e 0x1fde1ec84470102)))))) (q (q (q (q (q (w 0xb3c417846121e1 0x16bc335883d1072 0x111c3fb87f50382 0xf646e280c501e2) (w 0xb3e423800503ae 0x31616780c5107d 0x702164c4af0591 0x3140eb89d71bfe)) (q (w 0x24fc1b58a78818b 0x14fc293852b1e22 0x172a0ebc9730d8e 0x111c3fa42cf9982) (w 0x192430e825086d7 0x20f41558a1f0bfa 0x2140408501107e 0x24cc416425181e2))) (q (q (w 0x21d40eb843088c3 0x9441f28da508c2 0xf646e280c501e2 0x182c6c342518556) (w 0xb52128c08504a2 0x3ee400281a3134a 0x20428083d90c16 0x266420d43e5810a)) (q (w 0x193c322821f052a 0x21d420a8866843f 0x86610c82fa882b 0x10c42a888d70249) (w 0x44ec32480f70c5e 0x10544b981d70432 0x19ac33c81a3043e 0x1a342e38fe30b96)))) (q (q (q (w 0xf646e280c5010a 0x94407883e506d6 0x1ad4369883c8433 0x19f415882d2843f) (w 0x68c10f85c50d1a 0xf9410c85fd0986 0x283c44244618102 0x1a8441f8a1f113e)) (q (w 0x314280841508c2 0x3c41f2836b0102 0x68c10c85fd04a2 0x157c4d18592882b) (w 0xed4317807d1dd2 0xed633881d70862 0xed474c8c870b25 0x401443343b58a02))) (q (q (w 0x35944eb83b510ea 0x8642fe860d082a 0x37141b5825107ca 0x3c4042808107b2) (w 0x18bc3804219818a 0x19c44b981d70862 0x20b441e8a1f107e 0x275c2e585fd0c1e)) (q (w 0xf6483a90651f72 0x1fac3224251818a 0x72c00e841b08da 0x20fc10c808507b2) (w 0xbd4525436b84a2 0x16bc46c86a51a5e 0x258420285290fb2 0x3c441f836b0862))))) (q (q (q (q (w 0x7420d80c70986 0x204280808507b2 0x86412881cb0012 0x2b3417e42f58d1a) (w 0x11b423587090cea 0x25cc35081d70862 0x7420d80c705ea 0xf6434681cb0012)) (q (w 0x20422380850a02 0x43a2063c21904a2 0x94404280c70c1e 0x254c7c8881a818f) (w 0x143cb85530142 0x20428084b9018e 0x20b412881a3010a 0x3a6465040c7818a))) (q (q (w 0x287c2fe86450c3a 0x14042a7883f107a 0x75e04080f1010a 0x130c346821f1a35) (w 0x75c3cb80c70102 0x20f210cc5fd010a 0x171416c831f0db2 0x2143cb84cb0432)) (q (w 0x17f404080c703ae 0x157c5d98d6e8433 0x2dec40885930bf2 0x1e8a10fc7f311ae) (w 0x381431785930abe 0x87c2a8853f0862 0x1b64369882f066e 0x15845d987d0843f)))) (q (q (q (w 0x164c6928bbf086e 0x20e470285f90b2e 0x16a437788290fea 0x171c41e821f105e) (w 0x25cc34688330432 0x32435083d90fb6 0x111c2658c3b0a02 0x1e5c07880c700de)) (q (w 0x20b4040808503ae 0x31441640c7818a 0x335c31787a2818b 0x183c87485ca83af) (w 0x134a10cc08507b2 0x11c20d421f8ebe 0xa540f4806b0502 0x275c11d81cb0c62))) (q (q (w 0xf6410f8679058a 0x8644b986a1010a 0x25c40e54047818a 0x8644b986a10d1a) (w 0x14040238bd1018a 0x1012128c4470102 0x44ec4eb41d783ae 0x111c0238bd104a2)) (q (w 0x8644b980810a02 0x75c20d4047818a 0x24012801b13ae 0x20428083d9008e) (w 0x31410c8973010a 0x11c2d78298808f 0x1314062868d0432 0x33bc16940478102))))))) (q (q (q (q (q (q (w 0x8663ec83e903af 0x1f34128ce930b25 0x3643ec85670432 0x182c0d180810a02) (w 0x72c0788047107e 0x941ec85c70c1e 0x94007868d13ae 0x26c443d421993ae)) (q (w 0xfa40eb889f0536 0x8640f7806b0836 0x20fc305860f0396 0x275c2e381a3004a) (w 0x3c404283d90d1a 0x2042808047018a 0x87c1b98ef283af 0x1f6444f80d9001e))) (q (q (w 0x19e433580c5010a 0x3c441f84c9004a 0x68c0408501008e 0x75c2e280c707b2) (w 0xdcc07b913a804b 0x942b386f911c6 0x75c06282d30caa 0x3c4023883f0346)) (q (w 0x3c1b9821e804b 0x44343f980d90df2 0x21435b86790cd6 0x3ee440581d7018a) (w 0x20042b383d9004a 0x203407880810a02 0x1fca10cc447008e 0x202c10c80eb221a)))) (q (q (q (w 0xf640128fb9088e 0x443450f88268433 0xa662b38a6c8503 0x1f6414088bf104a) (w 0x3bcc443429b81d6 0xa0217ac3731596 0xbd410f800f01b2 0x86414d883d10aa)) (q (w 0x3ee42e585fd0c1e 0x75c3358679004a 0x20428083d9008e 0x9606280f1010a) (w 0x3ba441f89f111e5 0x106c1f48cd708da 0x183c6a48009003a 0x136c16485fd0c16))) (q (q (w 0x27743368673093e 0x3ac459289d70b8e 0x14041ec868d004a 0x31c07880850102) (w 0x32fc3f74025818a 0x2dcc405884f110a 0x19401d84750c3a 0x25cc20d883f0b06)) (q (w 0x3c10f83f706e6 0x19b425884db0c16 0x30ec2e389dd1aa2 0x111c3468eb1164a) (w 0x1f6c06380850a22 0x9415f806f07b2 0xee0408501018a 0x3ee42e382d72245))))) (q (q (q (q (w 0x31c1ec868d0c16 0x20fa023c03b004a 0xdcc4b980c79de6 0x171c4ba883e81b3) (w 0x25220ebc66b0d42 0x1a3406c81d7043e 0xafc1ec87db010a 0x94078803b0a02)) (q (w 0x11c41e8081018a 0x20428a883b004b 0x11e4b987008077 0x2452040d0e713cd) (w 0x159c0af40858ace 0x36656283ae818b 0x1dec27481010705 0x3c64ef8625094e))) (q (q (w 0x78a0afcfc515bd 0x3a40b840398072 0x8fc4f541718112 0x78e876843083af) (w 0x299a10cc4551dc5 0x171c2e483c90346 0x19443c58c6e843f 0x8fe05d86f70e9e)) (q (w 0xa06606825f1ead 0x2fda14dc62116e5 0x3f418482f303ba 0xe040ee89f68593) (w 0x27dc01a88e683bb 0x130421a8b58806b 0x10c424787c885af 0x37ec62c857f0cee)))) (q (q (q (w 0xfe428687a71986 0x40148068a5e85eb 0x2c641a943098662 0x10c4247861112d2) (w 0xe0e3138c6e86d7 0x3c7a1dac78b0f96 0x28f473c43d98512 0x18a41ce8e0b0b62)) (q (w 0x303c53b868b198e 0xf962bc869f084a 0x26ca20ac54912cd 0x10c220dc5051422) (w 0x15e421acf471312 0x14145088497107e 0x144435888bc886f 0x22842508895000a))) (q (q (w 0x28fc0074461886e 0x24646c7866d0962 0x18e42188d9d04d6 0x242c8a88b6910ca) (w 0x15144ca85111a1e 0x433c39886c11f66 0x139c4ac446b823e 0x10dc230846b1066)) (q (w 0x146c0cc8afc886f 0x25dc22144618ffe 0x139c23080051002 0x10d2221c3a30b16) (w 0x14142bc8a11092e 0x110c5778808886b 0x66428c88fa88c3 0x10d4221873108c2)))))) (q (w 0x43bc44a44438b16 0x16840cc88a10942 0x10de21b8443101a 0x4662738f9f0231) (w 0x2cec00290cf1011 0x13ca08cc1191002 0x1ba433486730b32 0x4438dca))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139102516093015),(3,8412152194057900466201),(5,139104865656919),(12,68725181653069),(16,15101255893),(17,125355601207437),(18,15369674873),(21,69218973035656213433458740),(26,34088551882759),(28,21460573363691889757585447),(29,1876181),(35,9408965512754617573548),(39,7932847631706153353351),(42,299612016839578365799296213009),(45,307042075775552169938994429980),(55,106115153993780),(64,9335115465172194926644),(66,572017632325853206),(67,468430992672219143),(72,68009641365164960433545370),(74,2576175535807002440221877250506807),(75,4422080338314117699579800034803847),(76,1139537709519003701),(77,30226355516597670351446041),(80,1144053406526529657),(81,515045322516465967765447049350),(83,270245116848054277),(89,62871706577752443885592718),(90,8301827554674377605256),(91,2361467000100808409132),(92,1139534415615680711),(93,69826370846779),(94,6328060360181115262208229397959861173961996537315367418380292),(98,38388006895679900590964765),(99,1144031961485680702),(100,127008962437172),(105,84122639949876),(107,86321663205428),(108,14905541237433833062432),(109,117107988783156),(111,64986183027920525952336004),(113,84122639835188),(114,7969952790684990742580),(115,117108257234996),(116,86321663090740),(118,66498779175494311507755060),(119,117107988668468),(120,1416248422427171174350860178514279040777830425),(121,7822243731756700311687),(122,7822122130718134927413),(129,1787976884513071108),(130,88519209656407),(140,1139534415145738264),(144,4021840617514677665836),(152,7859002109165579575348),(153,9799082121),(154,2287643987311497232388),(164,4021840617514879008812),(165,1193503383168974875),(168,77077138554231571340304516),(169,9039904516195933970589),(170,797206957395509303),(171,139650796011693),(173,121508518387858),(175,140204712845525),(177,4362559541),(178,14905541204447678767136),(184,66497856775238581174181940),(190,53331481567249),(199,7121298999746992775313),(200,123709353599121),(203,1013431976445812881),(218,88255274473445787856863236),(220,95119098552372),(223,92919806599220),(224,125905424130100),(225,15101075639),(226,9408708776786176303238),(227,125905692565556),(228,125905155432500),(229,774711505958502453),(231,1026915284114505781),(235,270246217769164845),(237,4464575992130506661895),(238,571987392802971655),(240,972885277087629337),(241,76473561164696041010200733),(243,10847144912193109417993),(251,309521886080683929680843751468),(257,51682885181459),(259,472908201000771623),(260,220698924347031577),(268,123315045737122798183743532),(270,609131789255725618004038811783),(271,9003074083391569305653),(274,74357940935334443680751763),(281,220455974060076),(284,139102986395700),(287,2576138397908276654113774499119148),(289,563017027993190445),(294,12819341489),(295,139103321989303),(296,85771571437662),(297,13825794191),(300,138554371768461),(307,572013781216280623),(309,123709353992340),(311,68723436609589),(320,4685968447862754123823),(328,71939609662750368669941926),(331,103914653884478),(332,572010484828708889),(333,572025879065509935),(337,7121298991499581726772),(340,8523368657785120546951),(350,14646976032994075500562),(351,12282388532),(352,12550823988),(353,12013690932),(356,1298227737636726419469286296985607),(357,119861264547975),(358,129757473153193),(359,1031432077814243388),(363,382850503782170649),(364,103365100077108),(365,1098981675118133300),(366,1098981675118002228),(367,1098976176620339252),(368,9002857882567748780084),(369,1139516819335446580),(371,9408974506756511072358),(372,30238717452307),(378,1148544913002266777),(380,104465886920854),(384,95118292983860),(388,563005484463300661),(389,38387158345440414719606809),(390,94294533954879155141682130321672253728523651417161732),(391,34088551653395),(393,129757740572709),(395,127008962355252),(397,1040455773166428295),(398,1148557009710751933),(401,222852783929048801468572074013),(409,4685909879623900176409),(418,1022374296796299300),(419,5111771402567281864138860839272596),(420,106115557187636),(421,106115557081245),(422,76473782561670215486791873),(423,103916399468596),(424,139100906020916),(425,139100905914525),(426,106115557072948),(427,106115556941876),(428,1148524018120400948),(429,9408866404422468894877),(432,103915459944500),(433,9335083923479846879284),(434,139100905775156),(436,8522967767039607234585),(437,77078356178969068324896925),(438,9408969986661927780404),(439,9076834018295018913975),(440,9002984003701568995476),(449,7424169089927126147656722250580014),(451,1432213955031851062),(453,106115690905654),(454,4648863265240792809516),(455,68009198616287243846205468),(462,77078356160941473930887350),(474,970583075800442688314964295726),(476,103363288014900),(477,55531041890345),(480,74357239914028594380767382),(486,55531041890309),(487,1459212463857246217),(492,3578961118363446878225),(495,76473634920157584555679894),(496,65894427121817113412665477),(497,140203706245335),(498,77078356079878331449212980),(512,8191327264457945718919),(513,76473634987712128990503090),(515,71939794170730649237241908),(516,8117526774614909304884),(517,571992890830880815),(519,1139537163924217958),(521,4990057139416048119476405323202697),(522,139103322087612),(525,139103322169504),(530,1148557009711014095),(532,224306412503116),(534,56826376431345253139759244),(538,140204712927447),(539,139103321989246),(540,140204712501300),(543,1071986467445186736),(545,5132053815797969247824826254983329),(547,15369674905),(550,4686036001857030864941),(551,138548934533173),(553,468430991934496847),(558,38387453479846891496267846),(561,125908847091925),(562,4685968447862754230310),(564,1144044063160664238),(567,1139531663682084916),(573,53331481591825),(578,2140043014223769698320),(581,959381082993795217),(582,17047715900),(592,712789),(594,2109625640422907954463209425141764),(597,486445391383175204),(603,1842040971433844782),(605,55531042127949),(611,76171108312835801694470319),(614,139103590424628),(616,959372835784204340),(618,990910679573102740),(620,117659958190103),(621,117112150016204),(622,9408979012007151444116),(625,77077544220446314779017268),(627,1753173),(631,572025328839942191),(632,69822218027972258880102425),(634,999917878962077846),(637,123709488226454),(643,136904567431383),(645,2040023),(647,16711868569),(657,76471494859125663271723153),(662,628947897159993720095716720790),(663,1139536064412590180),(666,67103352950434544265363508),(668,549710667369932775469790429236),(673,1099004218328170702),(678,9335065929974407209105),(679,139102583955577),(693,69825297080375),(696,105785658232685275244003406),(704,959374485387157556),(707,130857387475110),(710,454916894382882841),(712,7121127828872801714200),(717,1148557008704381089),(718,1108009217821393103),(720,1139534415212847257),(726,216060880781411),(731,3837170492802037260324),(734,1040449725516931225),(735,571992889958408224),(736,69822218338743175975985174),(737,12483698833),(741,129757741613220),(742,1099005318040682629),(743,1139533865389334624),(744,21103522817663573781386730943262277636),(753,4058752127206894788649),(754,126458065109079),(755,126458200227942),(758,495452590638030889),(760,1148541614467727558),(769,1148544910854865071),(770,4575283477618826264620),(771,4021840612566875078672),(772,66801047699544089108652085),(779,76473007712840831697854670),(780,8744783608421733941301),(781,1139548157161881652),(785,3320801285721727492102),(793,8781713125361339580448),(797,1013428676770136200),(799,38387195238944507204976679),(801,1148555910065201358),(818,7785390790849267400756),(819,8522967767039405907993),(823,135800693096500),(831,139104933036245),(832,1148541614467506348),(833,17114800341),(834,136903627317300),(837,16980549684),(839,16443547700),(840,16443416628),(841,9298276040562678857781),(843,7047507509406495703176),(844,16711983319),(845,16711983287),(853,16980582583),(854,1121531561642000436),(855,4464575966839121977352),(856,2040024),(857,6715317457704769298486),(863,140203236270263),(866,1148536666665394374),(869,1040432131183157383),(872,13960085613),(874,9298185953725382230215),(877,127008023109798),(879,74357940957857939979477125),(884,139104060407996),(885,9298267022367435382940),(886,4026982453),(889,1108012517295775942),(890,4686035991408583024684),(898,140203706269886),(899,959372834844647476),(901,562996686356914220),(902,14351814601070975533060),(903,216055242866692),(904,1787951593732325385),(905,77072858387118536547295257),(906,213858904293420),(907,222652312633348),(908,3318039),(909,4058752127205888040982),(910,7748326147773932134452),(912,292763115857354777),(913,3318025),(914,125352446599209),(915,37782510936674313141977120),(916,1148553160413692070),(918,1416262035217067225583749476978046786330763288),(919,3173083187703512612868),(921,3350807),(922,3219739),(924,572025876515348512),(926,3252517),(928,3350821),(929,1819489987478298665),(931,3252519),(932,3285287),(934,544994935452770372),(935,216057927548972),(936,571992890025566240),(937,217707194990636),(938,8523368657784919220356),(939,222105241501740),(940,224854020571180),(941,9002970478055991173172),(943,9076694405056833142919),(944,1103503968993730758),(945,53332421566486),(946,222657145061452),(948,562985691509088288),(950,869298094457880751),(951,123709488226329),(952,3837138962656105013255),(953,1148544913472413846),(958,139100100599860),(959,572013781216305199),(960,3219781),(961,3689754183243829649412),(962,76170628643448888942133404),(964,12684615805),(966,3252551),(967,3318087),(969,14942268070955837972498),(970,14647120165776485146642),(972,14757823148216879308818),(973,14647264289761727758386),(974,1842020079102066713),(976,8523395679381877866535),(977,1148548762098712766),(978,3318097),(979,1148544913472413864),(980,224307217989731),(981,1071983720008499415),(982,972894628775878708),(983,3219821),(984,3318111),(987,571995401465826033167269027893),(988,486445941139087401),(989,127008693756039),(990,3837377668281373466665),(991,1148541615004664012),(993,117111210000518),(994,65289927318511755197464628),(996,8523364151436378431641),(999,1134992872366907445),(1002,2213848004917117108228),(1003,2213848004917117394950),(1009,1148522370865455127),(1010,524930102672417253277450035241),(1020,5704745013),(1033,7969952794534623781000),(1045,46732801024005),(1056,1144040762948034725),(1057,3837138962656239099909),(1058,1148539963723669556),(1061,9002997515050206601364),(1065,17531453724441157293981700),(1067,1148557009174118615),(1068,10804731912),(1069,247727118711201797),(1070,4058752127208975163439),(1072,1139530566318129309),(1073,139644487000096),(1120,1107989974219931700),(1121,846769649215381556),(1122,69827377741886),(1123,6383316631413488566420),(1124,68726725189700),(1125,140200686117036),(1126,69825297276990),(1127,10268852361),(1128,8449478078354129362996),(1129,1148536666665402575),(1130,3837386676579804168214),(1132,8523220012053610373207),(1133,47832447057945),(1134,140203706269907),(1135,66498963579883003948712076),(1136,572017630178107414),(1138,959353042293014660),(1139,34088551882774),(1140,292758717542432797),(1141,9408839395470833500310),(1142,84122639843380),(1143,135802303709236),(1144,77077323008161509956657305),(1146,35737685082141),(1147,495453140528439366),(1148,119305065365528),(1150,1148557009576755388),(1151,8117540287063797211188),(1152,3542202751401538994252),(1153,106113677860960),(1154,7969682573058013659200),(1155,9335065929974407610528),(1156,1148557007965880372),(1157,1148557007965921332),(1158,119307280056404),(1159,3763527634444456624153),(1160,977386682524008512),(1161,9003002018649833775156),(1163,118210855846020),(1164,1099002018432434381),(1165,14563876960),(1166,1148557009576886460),(1167,972895731106373767),(1168,977381184965869622),(1169,572024229194113079),(1170,8486529217774857560160),(1171,106113677860892),(1172,88521223381056),(1173,7896071240446439505981),(1174,689132662241525788),(1175,86321931657268),(1176,3172948079714691497988),(1178,123709756547225),(1179,3691421732),(1180,38388006891177951707627582),(1181,1139531664621633588),(1182,3320765255823988736044),(1184,125909182619784),(1185,968374537145360519),(1186,1098981673708707892),(1187,117110606028852),(1188,117107988676660),(1189,77076068480920418014887988),(1190,1139536614570762293),(1191,990910129816936500),(1192,1148522370866495638),(1193,9335016377178527531072),(1194,604183655912778772712636186676),(1195,139102919041076),(1196,139096341798996),(1197,105015239254048),(1198,9335025395928627650708),(1199,995415378712182941),(1200,121510330744989),(1201,8412688191692588777604),(1202,105015844151461),(1205,972894631258988691),(1206,59927410679853),(1207,1139511321576022068),(1209,140200551833772),(1210,15905841277),(1212,106114214822024),(1213,88520954478620),(1214,123709488226464),(1215,1031448024155627655),(1216,69825498669118),(1217,139104194699472),(1218,116010759012502),(1219,1139534415481462938),(1221,79169199546393),(1222,9408663729242681434164),(1223,139103053660317),(1224,5704810547),(1225,69827377405997),(1227,1148557009710751796),(1229,569516497559938136007869923477),(1230,140203236311079),(1231,454916894382858265),(1232,1751935993403334700),(1233,105562780213273),(1235,118207768879236),(1236,7969862720892540354612),(1237,84122774044758),(1238,968374536339898420),(1239,100615582834820),(1240,106114214838408),(1242,68727664451613),(1243,55529364168745),(1244,130306960736462),(1245,74357940935342691024519315),(1246,972894631258988692),(1247,8043753310768690602132),(1248,139102986444973),(1249,117108257235078),(1250,7969714099905612644497),(1251,9335047914476721348704),(1252,972883632652992657),(1253,8523849788),(1254,572025878663061551),(1255,571992890495352870),(1256,707149264137011332),(1257,86321931657350),(1258,7969714102104837128325),(1260,118761014722696),(1261,118761551667336),(1262,134155788370125),(1264,4685909891719199383577),(1265,1148557009711120606),(1266,436895896790343705),(1267,139100905914420),(1268,3837377660034230853670),(1270,106115154313268),(1271,563007134804353069),(1273,8302025743298578620569),(1274,76473634987712128386293907),(1275,34088551882790),(1276,62871706505693199774892168),(1277,463926291520200745),(1278,468429892288651341),(1279,69521204585168447445450885),(1280,1139529467276009605),(1281,9076667379610174193814),(1282,1139511321575858228),(1283,571992890495377446),(1284,1040449723704950919),(1285,139104127500494),(1286,106115154313373),(1287,572010484829003801),(1288,1139534415481471191),(1289,15973613741),(1290,1135037963283595468),(1291,140204578291884),(1292,4685909891719534927897),(1294,14026547232),(1295,8523849836),(1296,17114800180),(1297,77078097870495646051860605),(1298,1007701),(1299,68723839262773),(1300,8389140533),(1301,69827377504309),(1302,2140029502323630850052),(1303,218254266122244),(1304,696371),(1305,106115489980583),(1306,968361891083747463),(1307,5704687652),(1308,1135037963283333292),(1309,16845873277),(1312,1652882090032988199),(1313,10133700633),(1314,68727664648261),(1315,1031448024222597253),(1316,1098981675453677620),(1318,140202162692231),(1319,74357940782199408342237236),(1320,16845348972),(1321,4058752127206357917734),(1322,8389492821),(1323,563007134804615245),(1324,53332153073743),(1325,103915527053364),(1326,8389304380),(1327,68725181546556),(1328,105565935550637),(1329,139103590695076),(1330,130857723207885),(1331,46733808017444),(1332,1098976177224319028),(1333,69825297104947),(1335,391858252256043033),(1336,972894631258988697),(1337,16979533911),(1338,14966071328),(1339,1148557008100057140),(1341,9408979023553500119229),(1342,38387896237737305700835372),(1343,30240126844950),(1344,75318694191126),(1345,1135030813437427776),(1346,9003024534994945253524),(1347,1130522268155822230),(1348,62870636653085369849487502),(1349,8389099573),(1350,7933059306387204677782),(1351,1098981675117879348),(1352,7674624745369370738828),(1354,75566940623001156706558099),(1355,69825498636320),(1356,8523260544995784310824),(1357,1148544913740849359),(1358,720660062952030231),(1359,562985690569449504),(1360,9335025395928627650713),(1361,17046675516),(1362,4095636594410358423596),(1363,9335065929974877372620),(1364,999917329071923353),(1365,4649007398023202455628),(1366,1013402835629580436),(1367,436884902009708561),(1368,7084252354570109820981),(1369,136905708208180),(1370,623995531359238160629116338228),(1371,562985690770677785),(1372,126459139006569),(1373,7969961827575019020423),(1374,15973589168),(1375,16711606324),(1376,1013431976714739919),(1377,869299192425750580),(1379,8302007719553615929480),(1380,15052980062794107060241),(1381,106115691372716),(1382,117657945956485),(1383,9408879913571680878758),(1384,136904298913844),(1385,31434469661452060592472097),(1386,127008962781399),(1387,972895730301067411),(1388,118209782145156),(1389,9408708777334052913204),(1390,1013430327178821792),(1392,7969961801733878521992),(1393,1783494176277905440),(1394,139101174374452),(1395,117108525670452),(1396,1107994922022486151),(1397,38387490413869084560539692),(1398,123709555245192),(1399,2040033),(1400,1148544913941913775),(1401,972869339471618183),(1402,73752444791660927054290996),(1403,61026586763311),(1404,13503588675189469765710),(1405,1013428677710028960),(1407,4685968447310448222249),(1408,1013428677844263072),(1409,8302021240249377882269),(1410,609136019573621941037767655577),(1411,972865490979594373),(1412,609136323133165828765366542398),(1413,105011884302430),(1414,314465183056012789434441646124),(1415,972865490711134341),(1416,1148557008301646014),(1417,1139534415682797773),(1418,10268778512),(1419,1148524020133937318),(1420,9408965512754483560623),(1421,562985691106353184),(1422,6107603012),(1423,140204712960188),(1424,972865490711117840),(1425,9408911461310067622054),(1427,124807187562548),(1428,140204511650014),(1429,124805576818740),(1430,968391031027605556),(1431,9408965512751396298927),(1432,9335065929974206136480),(1433,15973753008),(1434,140203236565127),(1435,1148553159809441964),(1436,127008962699430),(1437,117661972496408),(1438,562979093835259945),(1439,1144019871287713966),(1440,1040449725718012039),(1441,1031422181135917108),(1442,628947897897755379057097343028),(1443,1148557005885464628),(1444,1107986125392363572),(1445,53332622417937),(1446,1040435979809374260),(1447,1148518521837371444),(1448,1148541614467260563),(1449,117659959222405),(1450,9334876752947507666996),(1451,544992186539229222),(1453,64986477986650875482259508),(1454,1148553160883183793),(1455,36573806527539157284364295),(1456,468430992873914404),(1457,123709555261576),(1458,1013428677709635717),(1459,968374535534575763),(1460,139101174472878),(1461,13758898349),(1462,1148553160883159219),(1463,1098981673104728116),(1464,8523395679932775022742),(1465,69827377872958),(1466,1040455223477338247),(1467,9297978754048064987190),(1468,1148553159809417388),(1470,140202833862860),(1471,139102516387892),(1472,1148518522240204950),(1473,292763116058705949),(1474,116560447070262),(1475,32946549349750620708782124),(1476,2109620692289712716710386317246500),(1477,968378385771446324),(1478,959367337286344756),(1479,9002835359620735737908),(1480,1139516820878950452),(1482,1148541614803321039),(1483,1098981675453546548),(1484,1148544913740587177),(1485,959364588843016244),(1486,564567155770944674382266662964),(1487,117661972742198),(1488,40546078726348824873525280700976234548),(1489,563009334029361188),(1490,463926289976598566),(1491,117661972824128),(1492,31131979875570177766735876),(1493,127005875363990),(1494,9076829513045654052916),(1495,752158315597078564),(1496,1148557006153965620),(1498,1787959290313760772),(1499,990910129816969268),(1500,34088820334614),(1501,463926292258414633),(1502,1135037413527888044),(1503,3837386691975785865248),(1504,8412688191692588884104),(1505,140203236368560),(1506,7315562573),(1507,563005482315620381),(1508,69825498669088),(1509,1148557008100319422),(1510,1148540514956067020),(1511,391851654649405465),(1512,963853893275656326),(1513,37479061866046405432672284),(1514,37478951172067865758367772),(1515,1026918033095172228),(1516,9002898420460879396916),(1517,140203236368577),(1518,968358592548855860),(1519,127008492937429),(1520,4503229787092090940668270696914985),(1521,3837386691973973729321),(1522,73752592536779443454320692),(1524,761199606491029556),(1525,7859114700255104311348),(1526,69822679752751),(1527,959351393092788276),(1528,1148548761964437702),(1529,106113677893648),(1530,139103724937380),(1531,19345063877848428137775132),(1532,1040450275608494216),(1533,175375997321260),(1534,4648867771589467684908),(1535,4648867771589669011500),(1536,1786065),(1537,139103590383803),(1538,8389099579),(1539,8389091357),(1540,151045309478398148029513392132),(1541,9408965508355497582782),(1542,69827176046639),(1543,1148557009174143191),(1544,69825296998447),(1546,4686035998007800373303),(1547,7084369465202650300469),(1548,22542136057873),(1549,405368501919383568),(1550,3837386676580274069545),(1551,28715308972093318854197292),(1552,2361444477154332344336),(1553,696339),(1554,119861197504711),(1555,4575283464424686755886),(1556,3099395315889243996164),(1557,118211795263540),(1558,1108007568553975958),(1559,959382179619577908),(1560,1824027674583752780),(1561,22542136057861),(1562,1783495277937418316),(1563,8523287566048020906046),(1564,8389009453),(1566,563007134804648013),(1567,999917878961954963),(1568,8389140539),(1569,117106310848599),(1570,105007051849766),(1571,140203236393136),(1572,1135030266232471759),(1573,1031424930988851252),(1574,12953534641),(1575,7969961801733610037300),(1576,137999716352052),(1577,69825297129531),(1578,140203236507838),(1579,130857387729111),(1580,140203236540631),(1581,468430992873545735),(1582,108864805675144),(1583,76774722528260949912895504),(1584,103908211408928),(1585,572024229395554336),(1586,7969714099905276977204),(1587,609133602643964089856338354214),(1588,954848892909838389),(1589,108312969494662),(1590,572024229395554366),(1591,98531513050719486512644174),(1592,972865490710994996),(1593,1148555359436914878),(1594,3837377657284981891077),(1595,127008023158934),(1596,35737685041184),(1597,1031424930250530868),(1598,8301823051074750234764),(1599,122604070346814),(1600,76471273272976657831329820),(1602,8389492827),(1604,58337607564899076342235230),(1605,1040453574142926998),(1606,59930162405413),(1607,74357461319984127709347974),(1608,118760544542855),(1609,104465886683271),(1610,8412688191693260423366),(1611,972894630654926900),(1612,3837386668332997222436),(1613,9297978754047796494389),(1614,999917878961954951),(1615,8523395679932774531204),(1616,69827377872990),(1617,1148556458747240655),(1618,1148555360443285679),(1619,140204712829133),(1620,1148518521434718260),(1621,14631403599),(1622,3837386693622905561120),(1623,549493036985049138),(1624,563003285440143392),(1625,68726255427661),(1626,76775866442592142153121844),(1627,463906499438460975),(1628,3837386691972967055367),(1629,2089231806845254059076751080964100),(1630,468430992672694351),(1631,35736879570961),(1632,15905824828),(1633,1148538315999994054),(1634,6778691589),(1635,9408979010356273111092),(1636,123709890928846),(1637,119859250946199),(1638,9261373532570748764310),(1639,4021840609816753848364),(1640,2040021),(1641,53332622712861),(1642,4021840605968463151148),(1645,1031430428882436148),(1646,21442154643463),(1647,76473782561643824523026564),(1648,1040432130579152948),(1649,140204712960220),(1650,1040432130981806132),(1651,7969961814378463568020),(1652,140203236270257),(1653,123709689569486),(1654,15369609392),(1656,8191327264458147291289),(1657,1035953266741813289),(1658,869298094659117216),(1659,604172774658065048909860995124),(1660,7969961822626344386713),(1661,123709353894045),(1662,972865490711117959),(1663,3689691126247949647876),(1664,8117540287063797563444),(1665,959370086669557812),(1666,1031427681043161140),(1667,1139537157682937943),(1668,9076770979996407218326),(1669,544748932025144832452728094772),(1670,968366838886064180),(1672,1842020078028251140),(1673,106115624304815),(1674,125909182669013),(1675,1035925232349929606),(1676,783716505653289012),(1678,15839535280),(1679,139098758209588),(1680,7121298993149788815517),(1681,53332421566496),(1682,68723839180832),(1683,8302025744948584440012),(1684,123709957873817),(1685,123709958054048),(1686,6376087637),(1688,9298167940976811319452),(1689,819740902477447221),(1690,1139536062601035828),(1691,53328260309014),(1692,53330676228118),(1694,140202632265903),(1695,1013430326977044532),(1696,123709958095063),(1697,990910679572783237),(1698,1013431976714281105),(1699,125909182128261),(1700,135255434215631),(1701,140203236540623),(1702,9408852910118341902540),(1703,123709689569484),(1704,125909249073204),(1705,140202833731774),(1706,8523368657784918950023),(1707,1148557008570056756),(1708,7084410015748688412725),(1709,139102986289204),(1710,9002984002601855688837),(1712,1040455223477985413),(1713,9335065929424920166576),(1715,1148524020133584948),(1716,9076770979996205965462),(1717,9002984002601856114836),(1718,436884902143926289),(1719,631423777164660360175984369734),(1720,69827377504285),(1721,9076798002144061571207),(1722,9076770979996205637767),(1723,139102651064525),(1724,1139528917520195737),(1725,68723168157725),(1727,10805321822),(1730,140202833797280),(1732,990910679572701236),(1736,8302007728900203028615),(1737,571992890830938160),(1738,9408852908469007302810),(1739,846766900167876660),(1740,127008962699471),(1741,139653413183653),(1743,130857387614374),(1744,127008022667411),(1745,9076694401206528942132),(1746,17114456240),(1747,139103590424764),(1748,56825417187140972093513861),(1750,959367336950964276),(1751,139101174235188),(1752,1040450275138723976),(1753,436884902144081949),(1754,8228220748206714683528),(1755,1013427027905290292),(1757,9076784491345178968159),(1759,119861264547976),(1760,118208238657671),(1761,1035945576267448422),(1763,7932955736241568268438),(1764,906210194384796718875747663942),(1765,1148524020133838998),(1766,8486529200182671515712),(1767,2089231806845254059076751081005060),(1768,140200685862964),(1769,8522967772538641825847),(1770,30239321432071),(1771,972885831676248197),(1772,7969961814378463568007),(1773,139653010940109),(1774,1787959290313637892),(1775,38385424153325907137044505),(1777,7969714102104837243013),(1778,130856515125424),(1779,4612122903329531928601),(1780,8744783630414852522182),(1781,423386197419933718),(1782,8301958157414907936913),(1783,1040455223410819208),(1784,9002853371271070253108),(1785,1040435979809603750),(1787,125359158239381),(1788,1040457421293019302),(1789,140203236311206),(1790,38386715538020300621275180),(1791,11073413173),(1792,727940178971584252433408524294),(1793,79171347292193),(1794,83569393803297),(1795,121508518396059),(1796,6936696433976968110220),(1797,9408979023553902657756),(1798,69827377405981),(1799,68723033800733),(1800,720660063086346385),(1801,8302034750497363517593),(1802,8117540287060240408710),(1803,68723503636517),(1804,68723033915437),(1805,1513262806210969616),(1806,1148541614735728785),(1807,140202162692303),(1808,9408852905718818726041),(1809,2576106207235092483328596299292701),(1811,140203236565207),(1812,1148557009576632508),(1815,423386197420032007),(1816,140204712976574),(1818,631423777755100336306609701014),(1819,572025879535558743),(1821,14966595681),(1822,761196308224721044),(1824,38083524775852071021019158),(1825,2361444477154198085648),(1826,9076811514592278274198),(1827,114905475432480),(1828,8522967772538641850423),(1829,139103322087600),(1831,139101979811997),(1832,544996034964398118),(1833,544992186538844167),(1835,123709823836367),(1836,127008694264004),(1837,55529028624425),(1839,1148552610657870031),(1840,55528894382085),(1841,3837386660635610390535),(1842,463901001746030614),(1843,139103053717710),(1844,9298023790044271583285),(1845,47833453633555),(1846,33539064520742),(1847,468430989786751023),(1848,47832447000584),(1850,13758759085),(1851,9076770979995400216723),(1853,139103322218702),(1854,123709958095061),(1855,1135030266232430748),(1857,31133160660864922755940356),(1858,1148538315932745878),(1859,47832447107091),(1860,563017029335531597),(1861,14315123789751604518916),(1863,423386197419933721),(1864,8301994206003068993669),(1865,85771571437601),(1866,869287647956467848),(1867,8412710711890688999622),(1868,139652338819167),(1870,9408852905719624155286),(1871,1013431975707672733),(1873,84023517582450822507331602),(1874,999917878961823879),(1875,999917878961578119),(1876,572017629976780822),(1877,3210048751038498021398),(1878,38386900045993434027507756),(1881,1008928926910300366),(1883,30829305680793252013326340),(1885,1144037465621504206),(1886,9372008965414309183681),(1888,130855843766437),(1889,1475820599486753849348),(1892,85768417058849),(1893,139103590547632),(1894,139103590686896),(1896,55528894382121),(1897,38385719337267581029810204),(1898,106115557081140),(1900,53332622827537),(1901,999917325045055623),(1902,968389931113570457),(1903,7748474768760792842387),(1904,7932820611758193541265),(1905,15053106169081231933484),(1908,9408965508355497320620),(1910,120960574496901),(1912,391847256133115929),(1914,9076766458802244731033),(1915,1099005318041018564),(1916,463904850171043881),(1917,4685972942113311342617),(1918,7969952794534355206277),(1919,8523395679382884892825),(1920,999917328870596761),(1922,549493036447866899),(1923,720662262310944901),(1924,968391028141875336),(1925,7969961814378463568008),(1926,572008833883758630),(1927,1139534415213011077),(1929,38387232159450402621153321),(1931,468429893160902701),(1932,1842007985816510510),(1933,1040449725382467729),(1935,436884902143983641),(1936,38387232159441056772317225),(1937,25993934493259411985842180),(1938,74355690162263947768733721),(1939,968378385771577497),(1940,1004372540053184550),(1941,69827377856572),(1942,8523364126693675565190),(1944,7969952812676565639318),(1945,7969714099905612619911),(1946,454896551270432809),(1947,1728597),(1949,68723436593188),(1950,572024229798355023),(1951,3837377684775725506565),(1953,38388006747047917942849564),(1954,869299194304897169),(1955,140204712845519),(1956,436884902144081945),(1957,30829748429675369062522886),(1958,1819524072808636460),(1959,436884902009765913),(1962,1148539965200146604),(1964,240189082819664412155060797484),(1965,118209782268051),(1966,2398355985748178935849),(1967,468430992672546863),(1968,7969952790685863182469),(1969,972886384317628497),(1970,46733606690845),(1971,2515276312909971341079932716826660),(1972,468412297619251205),(1973,906210194384828244073138995238),(1974,69827377619015),(1976,8389353532),(1977,563017030409134125),(1978,391835709717291015),(1979,123709890871453),(1982,131404458352765),(1985,106113677393948),(1986,572024230267854903),(1987,38387896273771601955930159),(1988,572025875844210733),(1989,3689691127350883926025),(1991,6752310062980900307046),(1993,454899300049428509),(1994,53331683188761),(1995,55529699713069),(1997,4685909879623900274705),(1998,9408979005958091751510),(2000,441397847553171511),(2001,1148524020133937302),(2002,8302003220901925413017),(2003,1040449725718372535),(2005,139103321694361),(2006,35737685041193),(2007,1139536058171293783),(2008,4685936895723972141081),(2010,9408695262138332397718),(2012,139103590449316),(2013,123709890199580),(2014,30240126869509),(2015,1139548159443738676),(2016,8389492787),(2017,860288146155643045),(2020,9408852908468738433169),(2021,2231322579063310783879495375011844),(2022,29140078370845),(2023,140204511649982),(2024,1639370194458157100),(2025,13429792690594187280428),(2026,140203236565158),(2027,1148555358832697527),(2028,1148557009711014109),(2029,1148557008100319445),(2032,77077211823232327721869353),(2034,563003834994483255),(2035,3689713644246086500356),(2037,106113677393944),(2038,1436703261813415940),(2039,1819489987813892140),(2040,69827377356839),(2042,68726724984883),(2044,140202632208556),(2045,968361891083763860),(2046,631406548532830796058300022920),(2048,9298194966416557285481),(2049,68726255222829),(2050,68726725025845),(2052,1819489987679658030),(2053,68723503702052),(2055,140203236532400),(2056,88520953921552),(2059,134155922612429),(2061,5608377720134768689176),(2063,69827377635407),(2064,1148548760823390391),(2065,140203236532443),(2066,127008694296702),(2067,88255274419400942389862404),(2069,126451958226985),(2072,6494042136800291659911),(2076,100616052645952),(2077,572024227247915055),(2078,140203236532417),(2081,9408970011955728621740),(2082,8781663611061588770958),(2085,1108012517094187174),(2086,9076667379610442629286),(2087,1139536614907035805),(2088,35736074264598),(2091,1035885095678410788),(2092,2039961),(2093,4464575975085928947734),(2094,436896996973273113),(2095,572025878663061566),(2096,563017030140936269),(2097,572024227046481959),(2098,15369609380),(2100,140204511649887),(2101,8265145769249046364316),(2102,5172640920343794502787276738101404),(2105,571992890495377430),(2107,101553347880813606199631905),(2108,9076694401208206639236),(2109,1035927981732978822),(2110,4648867771589668995111),(2111,314470321470447071964445335577),(2112,20937105661722705870220209271324483606),(2113,981903479311728776),(2114,4685864843627626668057),(2115,68917073725761113961316528),(2118,292768063793922065),(2120,1139544860908855470),(2121,1148557006959206557),(2122,139103590645924),(2123,37782621563094459889336364),(2124,1071982619355881648),(2125,4058752127208774164559),(2126,35737819324445),(2127,37479061866046405432614940),(2128,37479061875055253954797596),(2131,69825095983126),(2132,571987392802971689),(2133,139103590703292),(2134,53329065615377),(2135,69823436044575708527648904),(2136,8523368657784918974599),(2138,1148557009576845495),(2140,139101174472756),(2141,1148557005885464733),(2142,15503843494),(2143,68916594074382001775902852),(2144,15503843504),(2145,140204712976577),(2147,9002984002601855721605),(2148,125355600846953),(2149,140204578554060),(2150,1753300),(2151,249),(2152,130857387548838),(2154,100061396803607),(2155,117661972529180),(2156,139652204838999),(2157,139652339761278),(2158,4685941425712012869679),(2159,3557064723),(2160,14646962521644095184919),(2161,15839125671),(2162,4685936901221664596009),(2165,8264843959344669401113),(2169,14905752932454842638377),(2170,8389091381),(2171,436900846203306001),(2172,19647295310230786880356356),(2173,307028474806638644704122732566),(2174,490947339595644932),(2175,7969817686545534091396),(2176,7969817686545802666120),(2178,702645111263600673),(2179,490930295487635460),(2180,122608030015634),(2182,8389042205),(2183,1148538315999994006),(2185,131404123218092),(2186,1139544860908699805),(2189,1148557009711046881),(2190,77078356160943122526535734),(2192,12396775020818258460688),(2194,959381083128012935),(2195,29140413915141),(2197,4685909879624235933725),(2201,1035953269896061033),(2205,124807321936022),(2207,1139531116745236676),(2210,8486529178192438960152),(2212,47830903496723),(2215,1139529467276009619),(2217,127007553093807),(2219,1736791),(2221,106114214838425),(2222,125348016988201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753630 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162c08c8feb0835 0x11862828aa68233 0x3dc0b98a81083d 0xfcc24084fb12fa) (w 0x141408c861108c2 0x110c36e834c88d7 0x15dc4be8e570ec2 0x11ac28283f30902)) (q (w 0xc7c37690b8869b 0xd3423085490dd2 0x110e866834d88d6 0x1b3c33486ad1075) (w 0x110c28885451f7e 0x1186221834d0a9e 0x11c4235c2ab1665 0x11b622185451582))) (q (q (w 0x11d62888d150c2d 0x1b9c5b4827b0c31 0xaac23585890d86 0x11b423a8e7d059a) (w 0x15141a684370dde 0xb3623084430d12 0x1404c8e651169 0xb94867883309b2)) (q (w 0x110c1a68119023e 0x466166882908c2 0xb3634590b905b9 0xafc4aa434d8586) (w 0x418c4fb443781ce 0x1c5c0b244438702 0x1a5c17d41659866 0x187c2b6845c88c3)))) (q (q (q (w 0x6c1b8445da03e 0x11ae682882886e3 0x1c32236c49b1d81 0x398c0b2447581f2) (w 0x10ac21785588903 0x464127886a885f 0x4240018060891f 0x12dc60687508987)) (q (w 0x2f243b2842901b2 0x36635b818708f6 0x3422262c5691db1 0x132600789a707f6) (w 0xd5c1a48e0717b9 0x253c3488bd9001e 0x156a265c0e7165a 0x342429388ef2172))) (q (q (w 0x3cc40cc80411d4e 0x39c0888cfd0282 0x253c59684450a06 0x111611588288083) (w 0x134e2bc8adb0e05 0x134c1dc831f1545 0x20f400e8c510cde 0x6641718509028a)) (q (w 0xb8e41980e3106a 0x14240cc8c4f001d 0x14561ab82d889a7 0x20cc17184d31069) (w 0x134e744909685c7 0x2a1c6ed906b1f7d 0x112c48e451989ea 0x3292225d0b91216))))) (q (q (q (q (w 0x1a2c22543b7876e 0x149e0d182da8897 0x20a2294c2ab1051 0x240c6e041c18382) (w 0x132a171c83305c6 0xedc76a44cb81ca 0x84c0d182d918a2 0x20a417a883903b2)) (q (w 0x374409b8dd10d3e 0x301c04a42f580a2 0x249c41c8cb10b26 0x313c6d084c502e6) (w 0x1f7c41f8831001e 0x1ec26582f50a1a 0x20cc03a850d00d2 0x368441c409585c6))) (q (q (w 0xede03482f5801e 0xb7a262cda1001d 0x1a3c265c0d30586 0x1a42629133001e) (w 0x17e41db454980ea 0x2542a4801d1052 0xe4c06f40959066 0x20b408989ad1716)) (q (w 0x20cc04a807500d2 0x14d46358418812b 0x11dc088810d0a1a 0x76446a83e90b2e) (w 0x31c40b980f71072 0x20a4071802b2266 0x254037882d0a1a 0x5cc53a82e31066)))) (q (q (q (w 0x20cc171850d18e2 0x2caa015c833134e 0xfe43518c8f1e5a 0x444015800f01c6) (w 0x20cc04a806f021a 0x245c53a84f48057 0x50474980e301a6 0x14344d4802b1392)) (q (w 0xae04a82e31066 0x368c08981390a31 0x1a9c34590b9172e 0x37e069834c812b) (w 0x39c28180410f89 0x20dc25588388083 0x68c33a86e50bfa 0x367c0078d97151e))) (q (q (w 0x28cc13e827f1db6 0x34d421783a11d76 0x2b946d3893b077e 0x25406f868b1052) (w 0x162c85c80410316 0xac41e82e31b5e 0x1a7c4cb40419066 0x20cc015883d0082)) (q (w 0x10648b89628057 0x1fc4bc8cdb037e 0xac3838d0d0a1a 0x34c5b7402b9066) (w 0x37e0898b48812b 0x20cc342802b1075 0x4e60ca8f328057 0xb7213fc2932061)))))) (q (q (q (q (q (w 0xaa171c6610cea 0xe4e681834da2ae 0x232c11d8b2f077d 0x10be510883a876f) (w 0x68c82b83c90b01 0x20dc3149133069a 0xb041db81c70372 0x23bc217839305c6)) (q (w 0xedc12a864705b2 0xb6417188ef189a 0x222a1dbc3930582 0x414015425184a2) (w 0xaac4628373077a 0x20d401584df1d32 0x2d4c78342ab876e 0xb0474988d117ae))) (q (q (w 0xac26f8c4d055e 0xac6bf8a971912 0x3a6416c82ab0d6e 0xac26f83b7106a) (w 0x20ea155c3b7107e 0xaae82c82ab00de 0x456c66f8c2f1061 0x19ec16083a11466)) (q (w 0x2b945c882cd077e 0xaac41e84a10d16 0xedc16c82e30056 0x33d416083928557) (w 0xaae16c82ab0332 0x1eb46e887850b11 0x42e401584df023a 0x34a428d819906ae)))) (q (q (q (w 0x33f4155813f126a 0x47628d8199155a 0x3b543188cc10c8d 0xabe85c883d063e) (w 0x942166c4a10055 0x34f451c855f0076 0x3b5446583590c62 0xaac85c835506ae)) (q (w 0xd2462682cd023a 0x3a4c41a42518556 0x20d41b980c6859b 0x20f401584df1586) (w 0x94408e82ab2172 0x218c41a40c7832a 0x31c16682510056 0xae1558357023a))) (q (q (w 0xaa063c83b157e 0xd32015c0c700de 0x20a2015c02b01ce 0x152c4f9406780ce) (w 0x111c43740c78862 0x9460708a84823b 0x152155cf090991 0x1ee47e6843b184e)) (q (w 0x73c13f882913f6 0x156015823504ba 0x424429e8df70595 0xaac353882c84ff) (w 0x6ac74a88288557 0xb2e45889370346 0xb2c376833d124d 0x1a243468d750056))))) (q (q (q (q (w 0x4440a182ab0cbe 0x89e11388288597 0x1f7c41b805504fd 0x4e437683271072) (w 0x4440a0802b088e 0x26c441440558d9e 0x1bb419e883c8273 0x50c015892700aa)) (q (w 0x20ec2238ab90222 0xaac82c90b10596 0x1434784800f00ab 0x2a6c3388b2884ff) (w 0x74475542ab8afe 0x4042f485eb07d2 0xd261f4899c8597 0x1e8c1b98bcf05e6))) (q (q (w 0x1a7431481010596 0x1c044ad8abc8597 0x2ee18380ba869b 0x2d3a1acc62d1b3d) (w 0xa2c3ac43938226 0x3c641d783b306ee 0xa9412d43a18b7e 0xede22f8aa484b7)) (q (w 0x10be32a8a6b1f0a 0xebc39082610fa9 0x4ac09283b3005e 0x7a423044c9865e) (w 0x2d54547801b13ce 0x6e0df82bf0d16 0xafc17d81e914b5 0x22403680ac88c3)))) (q (q (q (w 0x43c0858279001e 0x2d3c2308b0505f6 0xafc1b08a5b12e6 0x143459045198d42) (w 0x340c41884a11066 0x24bc3ef82bf0a32 0x5fc0c38e05101e 0x14445b2451982e6)) (q (w 0x2ce24a80b28a6b 0x354c24e89f90861 0x9d42998ee88a93 0x5ac46f8b7d046a) (w 0x34054849501da 0x3512054cae70a8e 0x2a4057808f16fa 0x10b2047c547016a))) (q (q (w 0x8dc1b0808d1c12 0xa7c0dc822a8153 0x246c632407980f2 0x42c4c68173001e) (w 0x1fd428c8079169e 0xbdc23090d680f3 0x365c09d8ffd0226 0x38c0df8b8d00e6)) (q (w 0x2be3508173057e 0x3c08580d31c79 0x2be4c68173015e 0x2bc05ac17b0fbd) (w 0x433203cc7f500f2 0x1345798e210a26 0x1a845a48ca903fa 0x31942899156815f))))))) (q (q (q (q (q (q (w 0x43c0858833001e 0x20d43ef80af0226 0x1fd428c817302f6 0xa3410a40ed80f2) (w 0x31940a287df00a2 0x17dc17d81d11236 0x31ec180883712e6 0x24bc087810b001e)) (q (w 0x20d441c880f015e 0x3b441486a1057e 0x5cc28c87f500f2 0x1e40bb880e80f3) (w 0x15ec0598430815f 0x9e413d87050aea 0x2ce0fe8d170736 0xbfa076c8dd1d39))) (q (q (w 0x262c35081730166 0x2ce03c82bf015e 0x10c4244809d1521 0x276046853b0a96) (w 0x2740b791091a89 0x25cc1cc8361011a 0x3a142a4408d801a 0x23c41884a11066)) (q (w 0xc0c3af803f008a 0xafc4c580b3011a 0x2bc03c86a102e6 0xc0406b800e808b) (w 0xbfc5a7894b03de 0xafc05780451182 0x1e40c288350d42 0x15ec24485a2808b)))) (q (q (q (w 0x3346f68d950862 0x2b340078bd10196 0xf40479156811b 0x10e419808d0086) (w 0x20cc021854722ad 0x3f246a98f768087 0x3c07480a912e6 0x262c0218115022e)) (q (w 0x47c0c28045106a 0x5dc407817300f2 0x8dc023404380f2 0x8c0b482e31996) (w 0x24bc3018d1914b6 0x11606486a1057e 0xd84665809116f9 0x19c44b983990dfe))) (q (q (w 0x12402585f31646 0x18a481180450236 0x11602186a102e6 0x198c83c8be9171d) (w 0x1a8415f8b991bf6 0x116021804503e2 0x25cc52d88c705b1 0x15ec38440478736)) (q (w 0x5b43308f770c6a 0x268c3fa404b9742 0x15d42bd84311bda 0x12c52d86370e0a) (w 0x42c06584e3008e 0xe8c15f80450186 0x10c06486a102e6 0x203c0bb87f4808b))))) (q (q (q (q (w 0x20c42898c64808f 0x3c0bd84a10fbe 0x11c0b9880f1066 0x11c365810b0097) (w 0x11602182bf008a 0x56c31a86c90e11 0x2240b881691eee 0x296c31b870480f3)) (q (w 0x3a4054897300f2 0x11c3fa800f1316 0x44c2bc8115022e 0x10c3508173008a) (w 0x1e67028834808b 0x11403c408d8226 0x31cc1cc815a811f 0x31240118eb302d2))) (q (q (w 0x2e6c68c82e3173a 0x24bc30184e314b6 0xafc047810b12de 0x23402180c902e6) (w 0x3b2441a4023808a 0x8e0118045011b 0x11688290eb1005 0x20c2047c5790f4d)) (q (w 0x23c41984a10322 0x10c0118ce11316 0x23e03c80470fea 0x2a24048ce031069) (w 0x14ac12985570882 0x342c4b288c71892 0x25bc4978b9b1a32 0x33840b982bf011a)))) (q (q (q (w 0x8dc5a68ca919ca 0x10c011808f169e 0x293c72f8f76811b 0x3384350892f1a16) (w 0x1424025409d969e 0x1b2c332813f019e 0x23c046809d057e 0xe8c0b980430046)) (q (w 0x12c81181588097 0x8dc046809d11da 0x8c04786cb169e 0x5cc1d182bf0086) (w 0x144c28490cc8047 0x5ec03687de8087 0x514085880f001e 0x12e0b9813f19fa))) (q (q (w 0x26b403180b521ad 0x23b40798af30286 0x5cc021804b01ce 0x5cc021813e8097) (w 0x4332021c04b125e 0x10c08989af0262 0x4ec08990cc8087 0x5cc02181450a26)) (q (w 0x20ea021c04b125e 0x2fac418404b8a3e 0x20cc539883d0942 0x244632804b107e) (w 0x44c087810b001e 0x10c0118173057e 0x18e02188348097 0x242036c92f1d91)))))) (q (q (q (q (q (w 0x5cc031806d1c22 0x31f2021c04b0086 0x2d24237404b84f2 0x3c86681170d4e) (w 0x28145bf83651492 0x20f47dd868b1a3e 0x3cdc27e406382ba 0xdcc462806d8abe)) (q (w 0xafc08b8ae91182 0x1eac0fe408d907e 0x1c72047c4a11066 0x230c00780d7096a) (w 0x128441989ad011e 0x3c0748da8811f 0xe7c18c808f022a 0x20cc4c581730746))) (q (q (w 0x1b3c246831f0942 0x23142af8b730c3a 0x10c3fa806306e6 0x2b2047c023107e) (w 0x45400780890772 0x23c5a4827d04e6 0x262c0b9848d063e 0x1284419808d0d9e)) (q (w 0x8c02187f500c6 0x68c56989ca811f 0x230c16c88292192 0x2d0c044804b14b6) (w 0x4540e8800f01d2 0x23404788c105f6 0x5cc15f84a11066 0x10c3fa80631316)))) (q (q (q (w 0xb72025c023107e 0x20c43488ae70f12 0x20fc03182bf0096 0x144426b40238046) (w 0x1284418854715ce 0x197c33686a71066 0x8e02180790046 0x20ea025c04300f1)) (q (w 0x11c011804b15de 0x29143a640238086 0x34b42b740438bfe 0x12e0108830808f) (w 0x2d1c48e82551491 0x2263458b1112e6 0x2d245a28bf91335 0x4ac07b8051135a))) (q (q (w 0x125c2828021024a 0x8c1d180630112 0x20cc353868b023e 0x20f4355883b14e6) (w 0x1cbc611883080c7 0x49402b805d004a 0x1c01182e50256 0x18c41a8a731052)) (q (w 0x9641e86ab1076 0x8ea02bcc190fbd 0x34140dc85b113ea 0x2d2467089e71492) (w 0x6c0078115096a 0x20cc35380251286 0x1a2c355883b14e6 0x260a00dc2bf107a))))) (q (q (q (q (w 0x15f45054025892e 0x3d1c4b98bcb123a 0x2e7a031c68b0872 0x1fea044c86b000a) (w 0x2f24586408d9f2a 0xac2c8408f98c6 0x2a6348875a813b 0xf82056c40f1b85)) (q (w 0x144457d40af81d6 0x2d63488be48167 0x244a061c50d1575 0x145c6ae40cb8d22) (w 0x33e28488f0819b 0x3292075c3971a25 0xec6ab40f3872e 0x4ee15f904c8237))) (q (q (w 0x36fa0acc3670a45 0xac29c415b87ba 0x5ae0108d6282d3 0xa020b6c62110b9) (w 0x92402d417184c6 0x646223843680b7 0x40ea115c5f51b91 0x1b8404042738d6e)) (q (w 0x9ee1f5845c8103 0x20a213ec5ab16bd 0xa844144281853a 0x6ee0dd8828853b) (w 0x20a20dcc1b91051 0xab441442938526 0xa5614a8828853f 0x20a203ec07d1051)))) (q (q (q (w 0x1cc414407f80fe 0x1ae035882880e7 0x20a20dfc1bf1051 0x7ac41441e983d2) (w 0x7b60f6882883d7 0x20a20f9c1f31051 0x6f441441f183e2 0x1de03b8828837b)) (q (w 0x20a210dc21b1051 0x88c41441ef83de 0x88611088288447 0x7ea114c2291051) (w 0x8040fc41fb8402 0x7f610081fc83f3 0x72a0e6c2010399 0xae439641cb8402))) (q (q (w 0xa860f885ee8403 0xab6286807f0839 0x3e1a03ec07d18b9 0x111c43c42e38c42) (w 0x1a8441f430190fe 0xd860f7800e8607 0xdba09bc1370889 0x2db417d4367872a)) (q (w 0x77c2ef436f8d42 0x9dc0fc41df95ee 0xf8615f8d028773 0x2aca150c6a50541) (w 0x27bc72143eb8d2a 0xf12216c2170426 0x264c05b44378a52 0xcc47ba87d688bb)))))))) (q (q (q (q (q (q (q (w 0x11be606848488c3 0xbcc15c8269085d 0x3dc4393442f85de 0x2aaa242c59708aa) (w 0x164a244cc85143e 0x116c078448d890a 0x38dc50c90610ad6 0x159c60a905f139a)) (q (w 0x3dcc21740f18d6e 0x10be35b837b1f0a 0xb4a22dc511158d 0x3a24ac1270022) (w 0x7600e84d79eb6 0x8a226bc07309ad 0x1fc11344e380fe 0x146624b8dee89fb))) (q (q (w 0x89c6f981bb1595 0x148e7298cdc8a3f 0x1322295c6a71de9 0x5dc053c32f014e) (w 0x18a433885e88993 0x308c38b45339652 0x152614e84448a73 0x155e14e82950475)) (q (w 0x274c1fd81ef19f1 0x1fc28681130282 0x2428b89fe8ab3 0x15b603f841e8ab7) (w 0x14044ae891f1c29 0x2c5a2bdc4ad0aa6 0x2b9c28a458183e2 0x29bc2ec8a7e8a2b)))) (q (q (q (w 0x4fa2c1c6570202 0x1cc74840d581aa 0x35608580d48b23 0x166640580050ffd) (w 0x137c04c80050159 0xdcc33c8b08815b 0x170407b82f905fe 0x3a2d4c6a503e2)) (q (w 0x1d3a2e0d0ff00ce 0x37644e845c5a1ea 0x44c0c58ce7161e 0x15603380548b8f) (w 0x30a22ecc24f0ff5 0x13522f4c5fb18ea 0x12b4280891f11ca 0xcc01b812689ab))) (q (q (w 0xde1ca83c48067 0x5422f5c9611a85 0x387c2f58cc30a7e 0x14fe19889b682a3) (w 0x3d6c4a8839b03f9 0x1a40078da1058e 0x44c0a0807500fe 0x53e0a78ede8be7)) (q (w 0x7f2301c64107c5 0x32740fe46179d4a 0x10c42bf84f48c33 0x3a312d10f184a) (w 0x31ca313c07700d6 0x19dc62c463786e6 0xcbc54546398b7a 0x19646228c0a8c83))))) (q (q (q (q (w 0x7642f18be30c3a 0xff40f985868bc7 0x197e0df8dac8b0f 0x2c2332c0731ec1) (w 0x8a421082530892 0x2c6248842b053e 0x18940a182538342 0x7bc6e5444980fe)) (q (w 0xfe4857410f821e 0x2425680548c4b 0x19a6294844480ab 0x147a0e5c8410395) (w 0xa4c0e7823b058a 0x7c411482270502 0x7bc4e181408503 0x147e2ad8139135e))) (q (q (w 0x2612337c29f0121 0x16f608985bd03e2 0x14ac11482c50aad 0xac615888f48a57) (w 0x2f821eac3d513b1 0x3bf487f46859e52 0x38c0df82d88d1b 0x1aae25a89168d2f)) (q (w 0x135a00fc01f06e1 0x1a4465a437183e2 0xbf413b81fc89af 0x9de16381151eb6) (w 0x4fc0a180671385 0x50c03389d28d5b 0x41ec11346c3827e 0x3f0c11446c9888a)))) (q (q (q (w 0x8ea365c2f905fe 0x25cc16282f903d2 0x1fc28f42c59702 0x1b760e08c4a8a3f) (w 0x27a2372c1f10451 0xb1c7d146f98bf6 0x1c1e00b89368dff 0x13a6275845909d1)) (q (w 0x37e2275c10b0dfd 0x1b2c11346ff83e2 0x1c360f7806b0e13 0x1c7617d824d0445) (w 0x307a14dc37d0535 0x1bdc47b8ca11ebe 0x1cb635b85ab15d6 0xc72398c03b1249))) (q (q (w 0x71417d474d8d3e 0x7161ca82bf1ace 0xd5476a81e90275 0x279c2208b188277) (w 0x1b043088e290dc6 0x54c70546e38d16 0x1a7c2be8541073a 0x10c431883e282a7)) (q (w 0x3d1c34f86e313ce 0x1d463fc8878873b 0x1d34671831f0a7a 0x1d423adcb1f073a) (w 0xc7c3ad8431194e 0x2c7c1ce874d1e8e 0x184453d86e88ea3 0x1a7c31483e30862)))))) (q (q (q (q (q (w 0x14a4327475b9e8e 0x1d861dd88368ebf 0x11043af88310896 0x1d4465386110dd2) (w 0x3a12225c82f0e9a 0x33d2206d10f081a 0x96c206810d033e 0x1504327849b0126)) (q (w 0xe444e082a50c26 0x10c42be8bcb1eaa 0x3c417874d0896 0x11043af40939e8e) (w 0x4574308874d0dd2 0x15f42188751105e 0x68c364425b9e8e 0x22b21c8c077126e))) (q (q (w 0xe444fb81d91da2 0x1d4412d8bcb06e6 0x12cc780425b8566 0x155c6f243918afa) (w 0x38c431483990776 0x103665388790dc6 0x18446ac8a650dd1 0x11042aa875a8883)) (q (w 0x3d1c43f840d14c2 0x1b8c31483e31c62 0x245c742440d8d3e 0xe2c15982ef01ee) (w 0x2ec41b98009001a 0x1d4a177c57d1796 0x308c1938a2f03be 0x24dc73081b10ff2)))) (q (q (q (w 0x232a0d8c5ab0566 0x183c85f44418372 0x15f47428f55007a 0x3400489170862) (w 0x108c1f7400d8c7a 0x2ea467f878b0bc2 0x1304611870f0cae 0xc9c51b81a9097a)) (q (w 0xce62fc87f90672 0x1112225c6290b0d 0x7ac01f823b0372 0x15061f18430807f) (w 0x3cc380862903f9 0x3c9c0898fa30cea 0x88a079c69f072a 0x7a41b741fd8372))) (q (q (w 0x55c1df436f8c62 0x9fa1aec35d02af 0x336256807f019a 0x294a13fc1ed2095) (w 0xa34357455583b2 0x5a66d181688b0f 0x10041488279013d 0xffc8228509032e)) (q (w 0x93c434409f8aee 0x298a0cbc8790232 0x7040408279a156 0x15dc31587aa8523) (w 0x193e0e085ca8c7b 0x1d6e6a3897f001d 0xf5c2ae83910d91 0xfec48b8aed18d6))))) (q (q (q (q (w 0x125c282856d00fe 0x2fc21c8c18d16a2 0x14ec2188c250c5e 0xf5e2bc8d410a96) (w 0x2d5c47b8a410455 0x14ee50990428457 0xa8a2aec629188e 0x64c74f42a38336)) (q (w 0x354c86587028ebf 0x20823bdc69f0af2 0x3b23c2c8b71af6 0xbcc1f4861d01ee) (w 0x15e40ec8fe10aaa 0x64e0c98d2081db 0x168a01fc03f0445 0x353a29bc5370aea))) (q (q (w 0x408c2948c47157a 0x1a7429945a38c52 0x185432545338af2 0xffc21884930c2b) (w 0x16442e045338a66 0x356289819901aa 0x6645808b03018d 0x14dc3df85a4818f)) (q (w 0x2ce28880b3092e 0x25f456e89b90b4d 0x7fc11145378a0a 0x3d545b58255001a) (w 0x369468e903d0af2 0x125c294864d0c62 0x1fec60c87e0801b 0x19b433987008b23)))) (q (q (q (w 0x1c142ba84311232 0x11c42c445759aa6 0x2bec2d28add142a 0x19b6039800e8b13) (w 0x6ec1b0470180ce 0xb1c38041bb8d96 0x42c0698a4e8d97 0xafc57a85c08f17)) (q (w 0x32a407183608b83 0x1e5e350878b149e 0x45e0f781171359 0x1702246c3310919) (w 0x1e5c3c5812f025a 0x4b6350868f0dba 0x10c2097ca291079 0x31e46e745c18dc6))) (q (q (w 0x49442d8cb70f2f 0x123440588b702c6 0x28a440547a38566 0x3f023d1c7a3030a) (w 0xa2412f82ed0c0e 0x3b8c3ac83790762 0x32c4692859708aa 0x1112144cc410b26)) (q (w 0x37c414a803f0cda 0x1a3c265892f1a32 0x1324412466d8382 0x2fec1c247a79016) (w 0x1eae7ec8e0a870b 0x3d1c3098e7b0dd1 0x8ec18c89868f5b 0x10543d686310862))))))) (q (q (q (q (q (q (w 0x1eb65888c0f1e8e 0x1a7c43a911b07c9 0x1efe53b883c87cb 0x288a3e6cb7714b9) (w 0x1eaa3e8c4310c5e 0x88a3d5c69f0af2 0x1d341b347d583a2 0xb140dd84448e9b)) (q (w 0x202c3a687fa8fb3 0x1d4441b474d8d3e 0xdbc1a547db907a 0x1fec3f9839506ce) (w 0xdbe2ec880a8697 0x1a7c3a6910d0695 0x176630e8c0a8697 0x27523a6c67309e5))) (q (q (w 0x54c1b547eb8316 0x21d40a9c6c11e8e 0x219c7b288151452 0x94c612436b8d3e) (w 0x6f40dd8bc101a2 0xb14887829d026e 0xdac0898f0b0be6 0x4de286807f0d3e)) (q (w 0x54a0ddce77001d 0x386438541538d3e 0xdae44282538566 0x4be1728153025e) (w 0x4bc417909d101d 0x184c7fc412f826e 0x263c21886e90afa 0x4de84990bb1e8e)))) (q (q (q (w 0x1cba309c7fb1016 0x4ac415802f1846 0x137c30986e9824a 0x3d9403c880f091a) (w 0x12360978835105e 0xb943f981530f45 0x3fbc1d84613a13a 0x3e422287170506)) (q (w 0x31e40d18051005e 0x216c49b812b024a 0xdaa309c613030a 0x279440b82e502a6) (w 0x4921b5c6130ffa 0x54c4544613a1c2 0x21f484e8a27103a 0x4bc24682e506d6))) (q (q (w 0x15b405c8390825f 0x15e424b8d410b4a 0xe46097836b8a0a 0x1e9a246cf471cf5) (w 0x123451485a587ae 0x2092385c5791a82 0x12342d247a387ae 0x1c2a2d2c5791a82)) (q (w 0x16721c8c12f0722 0x16767bb84bd093e 0x12342ce8e690ff1 0x15e434f83911a82) (w 0x190440a412f825e 0x43d466790048723 0x17143ae828f08f6 0x2c6c7a783af04c2))))) (q (q (q (q (w 0x20c2147c331030a 0x1f4c1c1412f825e 0x4be09784e68707 0x146c0c6807f2201) (w 0x4be09788308b3b 0x16ac13e83ef1c01 0x190619b8a5c8b8b 0x15f4385ccc70805)) (q (w 0x46c37185b10862 0x46e34f868b1e8e 0x1e9e097875d907a 0x43436481bf001d) (w 0x24bc3e647ef8222 0x1fc28687ef0282 0x115416b47f78d9e 0x2340c288118b26))) (q (q (w 0x23643687f70ff6 0x4b42f98da31781 0x4b634f807f0a1a 0x164c22a82d70fe9) (w 0x15222f9c0230b2e 0x17cc41a45498372 0x4bc3d3808d025a 0x2794407408d905e)) (q (w 0x2d823d3c7f50be7 0x34b409047f78026 0x165c6928a5508aa 0x50c0b98cb10b26) (w 0xb9403f850d0fde 0x20447ca48298fea 0x20a641481851023 0x1a5c27a86ab11d5)))) (q (q (q (w 0x1aae03f850d0fde 0x2b8c3ac878d0705 0x1aac40385ab195a 0x157c22a8485063e) (w 0x12842c985971a4a 0xe0e17286ef1882 0x1fc28687ef0285 0xe0c0b980790d57)) (q (w 0x16321c1c82905ca 0x1d744148383030a 0x50449784488707 0xe0c41a44498fde) (w 0x1122046c08d025e 0xe0e3fe807f0a1a 0x236273808d105d 0x15e434f81691c41))) (q (q (w 0x172c1e484c082d3 0xdac3fa44498bfa 0x219c3e683e486d7 0x127c52184f68b1b) (w 0xdac6c28173097a 0xdae34f85790a0a 0x24ac36c408d811a 0x1c740f48a5a8ebb)) (q (w 0x1c7615f81c108d6 0x502046c08d09cd 0x1434096892f0fde 0x1e414447cd80fe) (w 0x45142fa871d0ff6 0x2343e68803100e 0x4bc08d883d0d3e 0x2c4612856c8f9b)))))) (q (q (q (q (q (w 0x1fbc88781a10936 0x1fc286812d0d56 0xcdc2428cd28d57 0x200c02287f3090b) (w 0x46c41e87cd0d56 0x4b41c146ab825e 0x4b609786ab0ffa 0x47c03c82891069)) (q (w 0x12242dc8b1c8513 0x164c7ca84551556 0x16cc6598925030a 0x1bbc41e882d0512) (w 0x1c7455c438389be 0x23434f811b0706 0x20921c1c12d025e 0x1226454887513ca))) (q (q (w 0x17d449289e51041 0x122441682890b66 0xa0c02884448513 0xc7c244c3b30256) (w 0xa2455c81c108d6 0x46c08f8383008a 0x20bc097808d025a 0xf24167404586d6)) (q (w 0xa54222408d94be 0x20c402284e68237 0xbdc1268220808b 0x89c02686c8825b) (w 0x16ac65c81b0809b 0x4be15987f3100a 0x6c616887e30249 0x183c22284130b95)))) (q (q (q (w 0x15f42598f55037a 0x14a46d28ced0862 0x104474241bd8d3e 0x3dc2188229221e) (w 0x27dc4738e7503a2 0xd6c1df83731196 0x8860de85291b4a 0xa2603f8dff0889)) (q (w 0xa244039145025d 0x20b429481bd0442 0x7fa097c4e7008a 0x3ac222822300d6) (w 0x96c04940eb8a52 0x1bbc727843105de 0x94c41e40938746 0x24e2948da50126))) (q (q (w 0x20b404985f31069 0x24e273812f008a 0x1fc27581130fb1 0xb94294834b0d42) (w 0x6c4022809309ce 0xd9c1e2831f02e6 0x14a404986a1072a 0x70c0064093808a)) (q (w 0x20c4022809309ce 0x66431d8b62801b 0x3aa049c07f0a36 0x1bc29483bf0882) (w 0x1140068529055e 0xab41ee84c4801b 0x11659c81f307f2 0x2b3a075c6130ea5))))) (q (q (q (q (w 0x13f4114824b12e6 0xd32097c1f100fe 0xf8c2188abd0cde 0x1a7441e86c11e8e) (w 0x15020d8c00d0c52 0x18a44428f47081a 0x7fe36287c8837b 0xfe43148d9f0a1a)) (q (w 0x6c2110cc590cee 0x94c0de41b19452 0x367c71381b11532 0x6c6273800d0c52) (w 0x19c42ae8a9b19d5 0x6f681185791652 0x6c600681b109ce 0x18a41f182ab0861))) (q (q (w 0x163c35a90688497 0x11dc2fe883d0da6 0x20d462386472186 0x6c400685290c52) (w 0x6c600681b10b46 0x96e7a386e30a81 0xaae3148289907a 0x285c31b42cf8d3a)) (q (w 0xa0c14e82951e3e 0x2aac64285fd0c92 0x32c423b855f08aa 0x1bbc0c28f950b26) (w 0x8843fa429d8c52 0x20bc16784df053a 0x8a2110c00d0362 0x20d20f6c29503da)))) (q (q (q (w 0x89400742218442 0x173413f8d4b0476 0xc5c0e0868f202e 0x896225869d0b5e) (w 0x2872110c22109cd 0x20d46e88c4702e6 0x6c400682210a52 0x9fe21285c08443)) (q (w 0xd340b9816f0eb9 0x19142fe84a1174e 0x96418c83110926 0x19142ab8bbd1f9e) (w 0x124c55e8a130aba 0x20f41128ca30862 0x18a481181bd04fe 0x8840d8800d0d3a))) (q (q (w 0x3600682210b46 0x7cc53f89d31539 0x34418416f83a2 0x25cc2ab81fc801b) (w 0xafc0f88df30732 0xfa466687028363 0x39947f0837301ee 0x13020f9c69f1df2)) (q (w 0x178a0fec2d30626 0x13dc27a867307d2 0x89607b82218d3e 0xdcc2ec42599cca) (w 0x9fe0ec82f30e36 0x17c214ec0231059 0x416c13f83e90ce6 0x15e411080f70af2))))))))) (q (q (q (q (q (q (q (q (w 0x17e4112827e8443 0x8941f4874c844b 0x8962fc869f1fc2 0x8820b4c50902d1) (w 0x2ff2110c5f90a0a 0x9fe17982f10572 0xbac08188430429 0x6a47b48a668207)) (q (w 0xbae7ce883c859f 0x17ec6798e311161 0x2f2c04442ef801a 0x4dc40742f794ee) (w 0xc46419883d105a 0xcbc41a817f0765 0x2422189c4a10622 0xbdc1d9831f20da))) (q (q (w 0x20f40bf815d0d16 0xc4c25088350622 0x10e41c942f786e6 0xc4e377883d2036) (w 0xc5e00387511079 0x3425088330626 0x22a41ce80628627 0x12844198b5b0626)) (q (w 0x1d443b040638dde 0x18e031883d001a 0x128417b83139066 0xd2e713886e85ef) (w 0xd360b98ee10121 0x21c21adca2905ed 0x2eb4679434b8696 0x20121b5c5f9100e)))) (q (q (q (w 0x1a7c1b580c90c72 0x400a1b5c00d0bf6 0x448834383866a 0x84410a8b1d190a) (w 0xe3422a82651556 0x165c6928cb10b26 0x1bbc620882d0046 0xbdc1ad84df001a)) (q (w 0xdac27888388727 0xe4c2fc85fb0696 0xd6c006837309be 0xdae815800c86b7) (w 0x228a1adc35b09cd 0x17e42fd88a50192 0xd6e1ad88348727 0x19440d28f5f0709))) (q (q (w 0xf0a1ccc6d72016 0xe766748fcf1476 0x3d7c1e2c6570979 0x43d41cc833b070a) (w 0x1afc713887e8733 0x219c01587fa881b 0x211471d89ec8823 0x109608988c08827)) (q (w 0x27a410b826503cd 0xcec7e841e78356 0xe640f38a8b14aa 0x1ddc3a487750f5e) (w 0x34377835b070e 0x103441c41e785ee 0x79c2fc85fb042f 0x79e1ad800d105a))))) (q (q (q (q (w 0x20b417bc413105d 0x139c1ad81e7070f 0x308c49841e7906a 0x3ef43578e65005e) (w 0xe66718883c86b7 0x341ad840d9072 0xd6e26f81e706e6 0xd6c0c28fad01d5)) (q (w 0x79c1bc8375001a 0x3d1c3718bcc86b7 0x20f4220c69f1796 0xd6e1b9835b09e3) (w 0x401452f8b3d19a9 0x13de19882b30612 0x385a27ec9a11d15 0x84400884fd066a))) (q (q (w 0x297a27ec6af03b2 0x8642cb451b9fa6 0x146c1d38cb10b26 0xdd44d087590f82) (w 0x3f5441b421986f2 0x91c10881d11072 0x13f410c83350db2 0xdd41bc835b09ee)) (q (w 0xc32123c00d03ce 0x16ac5ab8ba51e7e 0xc360ec85ed1776 0x165c22a8d2d1279) (w 0xdd452e83a70b26 0x91c1c18c3d06f2 0x2972123c1e706b6 0x91c2fd8219066a)))) (q (q (q (w 0x139c0f3800d06b6 0x12843ed88328433 0x79c10c82479cb6 0x128441984f1001a) (w 0x3f4452a435b86e6 0x6dc3a087c70707 0x115652e907d0422 0x2ff227ecf690981)) (q (w 0x195435d85bb0b6e 0x150636b8a5f0db2 0x8442aecc8d14a9 0x94c22a854120fa) (w 0x3fb41c4445589fa 0x13f452f86d90876 0x15c22a0c22d045e 0x1ec41e884230032))) (q (q (w 0xe243ba87790f02 0x15041248c851192 0x66116822f09fa 0x640d386011745) (w 0x43f4260401988aa 0x8b600c85fb14aa 0x8be38a87c10705 0x130400b8013041d)) (q (w 0xc1c116822f03a6 0x4e00c85fb14ba 0x4c52e824914a9 0x79c00686ef09be) (w 0x20d4273835b0432 0xdcc588883c8027 0x6625088330026 0xe3413285270421)))))) (q (q (q (q (q (w 0x1b5c18f8331064a 0x198400c800d0dde 0x1a7c38186b50cea 0x139c00983730af2) (w 0x3f3c29d900e8033 0x21d20f3c4970c52 0x2774437420f9506 0x21fa10cc6710cc2)) (q (w 0x198410c81c313ba 0x1c0c36384310ce2 0xdcc34f85791aa6 0x4c00c84a11066) (w 0x21c40e288808433 0xe1413286f91ca2 0x86436b831f060e 0x1ad430e800d0dde))) (q (q (w 0x1c14314820f0e06 0xdcc588869f0af2 0x4c00c84a11066 0x10cc66786d28033) (w 0x7142f68838838b 0x1ad43638431107a 0x1c14381861d0c52 0x354c34f8b110af2)) (q (w 0xdd41bc8833001a 0x71c16d41c586e6 0x71e440887f03e6 0xc7c0e382a5077d) (w 0x19d4330800d0dae 0x1c0c38286290d6a 0x20cc2bc869f16f2 0x5cc02b41c78942)))) (q (q (q (w 0x201c3c283c30546 0x33c3af82a5063e 0x342f688810dae 0x187435a8b791622) (w 0x1b1c21887050c52 0x20cc2bc869f0e06 0x33e0e38d530942 0x7144198b11107a)) (q (w 0xdcc00984a10032 0x33cc33086428033 0x1a7c2bc81bd0e06 0x179a0e2cd53001a) (w 0x342fc81c503ce 0x1a7c2bc8b78838b 0x6411e8833038f 0xdcc00984a1038a))) (q (q (w 0xec40bf83108027 0xcc414e4019906a 0xec41d6801903cf 0xd9a00cc4a10026) (w 0x38c4416882f063a 0x17820f9c69f107a 0x194c32b8a451f16 0x1be410a84bd0982)) (q (w 0x308c16790f51752 0x8b600c882e8433 0x315400682191071 0xb3e209882c8433) (w 0x7cc11688350432 0x283440742198032 0x164c0b9910d105a 0x8b441a82cf0abe))))) (q (q (q (q (w 0x7ce00c81f30432 0x110410ccef91071 0x34009883d1c62 0x76463384bc845b) (w 0xb6e3b98838859f 0x18741f480f71c69 0x7642aa8c1d05e6 0x3dc1a6431d8d3e)) (q (w 0x3b2427e892f026a 0xec403c83ad0662 0x4c116883500f3 0xb9a116c1f3001a) (w 0x1032173cbcb063a 0xd36278800d1df2 0x27dc87a8c2310a5 0x1b1c2a1800686b7))) (q (q (w 0x201c31786610ce2 0x220401587050e06 0x31541b3c69f001a 0xc7441a84fd06b6) (w 0x8b41a6800d0942 0x2f218ec01303e6 0x155460e84570baa 0x20ba05ec4a103b2)) (q (w 0x5cc05e8839073a 0x1bbc27e85930b1e 0x10cc2af800d0026 0x20d42be857f0862) (w 0x7cc116834d063a 0x4dc76440bd8026 0xec441a883d105a 0xe5444241378026)))) (q (q (q (w 0xe2c41741f390ea 0x2f409b822d8dde 0xec40f383ac826f 0x2f40098137045a) (w 0x18742aa8838826f 0x1b0400688571652 0x15f44308ec883cf 0xee20f3cf4703ce)) (q (w 0x20f218ecfd5166a 0xc7c1d881e700f2 0x4dc009800d075a 0x8640064079906a) (w 0x18a44f1883c8433 0x155210cc69f0432 0x20f444088570c3a 0x3418b86ef013a))) (q (q (w 0x1a7c25082190556 0x7446cf8838813b 0xa240068ef913ee 0x27634f809d0dfa) (w 0x3434f82cf05b5 0x11dc30a421981ee 0x163c21888cb16ba 0x15fc2be86fd105e)) (q (w 0x13f409a82190abe 0x3405e869f0026 0x20cc41a8079026e 0x79c41640798942) (w 0x20d4011883d1066 0xeb418f8335065a 0x1e425080130762 0x4de2508312817b))))))) (q (q (q (q (q (q (w 0x69409b833b2015 0x2f441a8387001a 0x232c41741e780f2 0x20cc04e834c8433) (w 0x924369409d8942 0x31cc1b342898dae 0x3f3c41c42ab9066 0x1ad417681d90432)) (q (w 0x4c04e82890caa 0x3405e8079047a 0x361203cc83503ce 0x4c03c83b102e6) (w 0x2f2c10740bd89ce 0x79e21a81f30af2 0x20520f9c3d7102d 0x44340f9875f0386))) (q (q (w 0x83e2bc877b03ce 0x5a608f81690821 0x13f461186571f95 0xf5c40b84bd180e) (w 0x71c11e81e71102 0x15e438286290c3a 0x2f400684a11066 0x5cc2c8421980f2)) (q (w 0xa941aa82a30786 0x83c0b48219108a 0x20cc2bc81c7001a 0x5a603c84a1017a) (w 0x232c1cb82a5071d 0x79c88681f3072a 0x7ce05e882e838f 0x5a60b486ef0716)))) (q (q (q (w 0x20cc2bc80cf05cd 0x14ca067c00d0942 0x408c0f988cb19d2 0x3b406788390c52) (w 0x1e405e883302d2 0x1e6009800d0942 0x1e205ece2705dd 0x42d2067c00d2056)) (q (w 0x389c4588c590cc6 0xd2a076c00d0bf6 0x342fd85f9042e 0xc74437416989ce) (w 0x85e35f882e83e7 0x6603c801902d1 0x8667e08e89199d 0xbb412e86550cb6))) (q (q (w 0x3f5459a81d103f2 0x1c94006425d85ca 0x39b419a825c8547 0x3f5458f81d1107a) (w 0xeb418f836b0546 0x3403c85fb0026 0x81c4fb425d8032 0x6400680790026)) (q (w 0x101c306824a8027 0xac40242078c52 0x137c103887f000e 0x139c103c00d0bf6) (w 0x97406780130547 0x1e400c82e5106a 0x6740388a468027 0x327461f875b001e))))) (q (q (q (q (w 0xf5c2828d850386 0x179c67988710af2 0x4c03c800d0bf2 0x7cc24b90208033) (w 0x342fd80190c52 0x660098079038a 0x22620f9cb510eb5 0x33c0de825d863a)) (q (w 0x12840e2801905ca 0x3403c85fb0026 0x6653a8bca8027 0x1e67b284a10621) (w 0x71627880cf9452 0x2c7c640831f1b65 0xa962d986ef10ea 0xa944b984391079))) (q (q (w 0x33c41a81c506e6 0x146c1d59120819f 0x1d5c38a87a50f82 0xa2c41a81c59882) (w 0x3414685b3050a 0x8ba067c0cf0026 0x8be87a80131872 0x98c12f83c50bbd)) (q (w 0x20840c7888084bf 0x2a2c18f825f0fda 0x4c141822f050e 0x63e116800d221a) (w 0x33c03185b3070e 0x54c40a40cf906a 0xf2c7b3415390ea 0x3cd43de8659056a)))) (q (q (q (w 0x1bf4385422d8356 0x1a2c371825b0862 0x8be41e8f470882 0x33c2d8869f00f2) (w 0xa7470d40798746 0xc2465987430f4a 0xa1414681c51882 0x1e441a825f8516)) (q (w 0x63a03cc013001a 0x10420c7c00d0776 0x63c131c00705ee 0x18c41a84a1001a) (w 0x29da031c0cf00f2 0x1e67b28cd30abe 0x18e25080631065 0x126c76581c5116d))) (q (q (w 0xa34142828b0fda 0x17ec6798169114a 0xa0c00680630bf2 0x6441e40638026) (w 0x4c77c83730752 0x279a00cc839001a 0x1a7c58f825b0c62 0x6600c883d019f)) (q (w 0x8bc0c7d15d0019 0xe8c34f80190b62 0x66031883509ce 0x13c4006824700c5) (w 0x20cc031809d06e6 0x6641a84a10032 0xd6c13084f717f9 0x8be61c8fbd21ea)))))) (q (q (q (q (q (w 0x714659830d1071 0x4c61c828d050a 0x862123c6ef001a 0x86632a865b0572) (w 0xbb45fe8bff1809 0x30e40ec8e6f0432 0x864659830c8433 0x1bbc12388391cde)) (q (w 0x6441a800d0026 0xa140e2401980c6 0x62031cc39051a 0x1a1c85a401986d6) (w 0xf8c5e18430838b 0x18a400982831e8e 0x56210cc019107a 0x25cc03c90d708da))) (q (q (w 0x2e7c175883d0fce 0xa0c006828d0432 0x6431485d30026 0x1e609b88350942) (w 0x3d7430883ab0c65 0xf8c1b9855f0862 0x3d1c718825b10ae 0x4de314869d0506)) (q (w 0x1e400c8013107a 0x5662508833001a 0x56404e83730731 0x1e641a80790032) (w 0x19843638ef70861 0x10c423b9098813b 0x5662af857d0b1e 0x274218860f087d)))) (q (q (q (w 0x2bc463986c7142e 0x18a46cc8159105a 0x27600982830032 0x20cc04e82170639) (w 0x34009807904be 0x191a04ec0190942 0x20dc0d58ba30bfa 0x1e400c86290506)) (q (w 0x98c04e800d0026 0x4c006825f013a 0x297204ec0790942 0x32cc3d28e1b0756) (w 0xa140318c410eae 0xaaa10bcc39051a 0x101c0ac85fd14a2 0x174c1418d99063a))) (q (q (w 0x20cc17280190c52 0x274377822f042e 0x1284006801300f2 0x143433b81fe82b3) (w 0x1ff46cf8c5907f2 0x2f6c12541ff8c52 0x20cc0ac800703fe 0x1bbc04e822f042e)) (q (w 0x128400c8013001a 0x1d4a03cc83500f2 0x3b41a5409d9bba 0x3b600685fb0ba6) (w 0x21ac41e81c51131 0x3b600685fb01da 0x4de71381371161 0x5662e9825d05d5))))) (q (q (q (q (w 0x4dc1b989f7040d 0x3b41728159017a 0x82c2fd80190942 0x2f6006801300f2) (w 0x18a09bc49b1e35 0x3400980790bf6 0x56603c8169017a 0xa8c4fb826117fd)) (q (w 0xb9461c806314ba 0x6437780bd02b2 0x4c03c820b0bf6 0x21d200cc835001a) (w 0x7cc2d24079a23a 0x1e43df88370032 0x20cc00c85790d3e 0x3e4c0a940798942))) (q (q (w 0x1e8a05ec3a307ca 0x8b418f832f0f5a 0x3405e87bf050a 0x642bc80790026) (w 0x20ca03cc4a11066 0x2f600c84a103ce 0x179c456848d19c5 0x17e42fd80ed116e)) (q (w 0x128400680bd00f2 0x63c34540798032 0x6424687ab19c6 0x1284419883d00f2) (w 0x1e41eb839080f3 0x183c68e40bd8032 0x1a041eb881f01db 0x4c141910d017a)))) (q (q (q (w 0x1f4205ec01900f2 0x16346a28e1d0a96 0x1a7c36787e1093a 0x19043ee41538af2) (w 0x54c076868082b3 0x1e41d1800d051a 0x2f400982830032 0x1c405140bd906e)) (q (w 0x56461f800f0116 0x125c2828c9d0dd6 0x54c340823507ae 0x1e436782830a7e) (w 0x4c006828d0746 0x2f400c85790d3e 0x4c141900e80e3 0x88440340138032))) (q (q (w 0xf5c11088208117 0x6403880790c82 0x139c00c81bd001a 0x1e60e3820e80e3) (w 0x15e44168845105d 0x1c4250883300f2 0x89441c40798032 0x12844198579001a)) (q (w 0x128441985090032 0x66c02b40a38032 0x8846c2888102e6 0x3403c80a30116) (w 0x6425080711066 0x1182006c8310026 0x159487b4013850a 0x1d4c08187630eca)))))))) (q (q (q (q (q (q (q (w 0x11ec19283791fde 0x2a7c1468aaf1ada 0x2c6c0094019830e 0x247a009c1851e9e) (w 0x15e1ca80f31dba 0xacc65b87971a71 0x216c3768321030a 0x3f6c0064071830a)) (q (w 0x34dc4054079907a 0x23dc458408b904a 0x5fc24240a3916e 0x245c4b58c24817b) (w 0x387c28085eb02a2 0x1b5c6b7883881db 0xcf476483af06e6 0x3cc376886681e7))) (q (q (w 0x20f441a880f067a 0x140427983e901da 0x347ed84ad0d3e 0x28c4738d3281e7) (w 0xf8c381861d06e6 0x30941f480ed0d8e 0x30b473a84f301ee 0x14a459b85010076)) (q (w 0x3f6c256869f01e6 0x2f7c00640a3801a 0x2ed453f40a38146 0xb0c4dd834681e7) (w 0x245c4a480ed0812 0x30ac6b984f30b62 0x1a7c28081038076 0x28c3488fdb095a)))) (q (q (q (w 0x28e0068bdf001a 0x34051803b1571 0x22a2051c00d17be 0x29c40e408b8116) (w 0xdc50e887d1006 0x3004301819f059a 0xf6c03b84210936 0x13cc61f800f01da)) (q (w 0x12b434f85011ae6 0xde051800d1552 0x293c16f81bf15b1 0x45c15f86911292) (w 0x340518037108a 0xde00680210d3e 0x22da051c2590f09 0x34ca053c87504b2))) (q (q (w 0x347ed80a70146 0x13cc67980ed006e 0x1a7c2808bdf0076 0x28e0068037095a) (w 0x29e40f853f102d 0x29a0a9c53f1009 0x276c61240a7a21a 0x3f5c33086c7003e)) (q (w 0x3c076808b014e 0x35cc2798c3f01ee 0x2aa4280803b185a 0xdc256869f0146) (w 0x1fd201bc00d1fb6 0x2f7c081408b8056 0x1a44256869f0a02 0xdc00680790d9e))))) (q (q (q (q (w 0x3201bc00d0042 0x15f4218883d194e 0x35aa03cc0370afe 0x1a44256850301ce) (w 0x29e6bb880a8147 0x140c081c07f13b5 0x15fc2be8431001a 0x2ac20acc7f5006e)) (q (w 0x14fc41b41698662 0x5fe03c800d088e 0x205a0c7c3f9082d 0x12e40bf8301178e) (w 0x15f4218850314e2 0x1e400680370afe 0x29c01d815282ff 0xdc2bf857d0862))) (q (q (w 0x5640bf87fd001a 0x5fe4db883682a7 0xcf464d8e5b103d 0x111c538805702fe) (w 0x140c653815900f2 0x15fc2be843102a6 0x135202bc00d006e 0xcf43f98551015e)) (q (w 0x201472d89b70ff6 0x140405381590076 0x15f4218805707a6 0x15e00680370afe) (w 0x252448b8d310439 0x35ac64b8d0115ce 0x14046158d7707a6 0x12b434f80570d22)))) (q (q (q (w 0x15f42188579001a 0x165202bc0370afe 0x140402b855f03c2 0x15fc2be843107a6) (w 0x87203cc00d006e 0x3b44de8e150922 0x1f7c28083d30aa2 0x1a7c0bc8183101e)) (q (w 0x1e42bf857d0862 0x20d401b800d00ae 0x20fc01bc0370af2 0x24dc84f86ec80af) (w 0x1ce406c846e80f3 0x20f4706880e814f 0xe0457b86fa815f 0x1304383870e81db))) (q (q (w 0xacc01a8ea30e56 0x14a41de41539846 0x566493831f06e6 0x3a05dc0bb17a5) (w 0x6941a1417f84ee 0x203a0cfc2d105a6 0xd487c41a59eca 0x6f6854837b1eba)) (q (w 0x71616890a105a5 0x4220e3c1130fe9 0x38544df41e1810e 0x140452688d302a2) (w 0x182c10f41e7895a 0x405c0f141f38b5e 0x9c40fd41e38c16 0x81e4c88ed083ff)))))) (q (q (q (q (q (w 0x2b82105d0e51059 0x2844693420f80fe 0xa4c3b642179626 0x876867883a8433) (w 0x1d4a063c509018d 0x257a10fc3290676 0x14040f38e1f02a2 0x196c89390fc82a3)) (q (w 0x289425e84c10da6 0x141427d83c083cf 0x11146358aec8443 0x5aa03bc00f00ee) (w 0x14145088e4b184a 0x2e605c8e96844b 0x72a04fc62b013d 0x72e1ea906500ea))) (q (q (w 0x143424183f30ad9 0x8be2848d90845b 0x10ac37984831929 0xc3c0b18cba848f) (w 0xcbc895424b8566 0x976010883484b3 0x97e08082b32101 0x160416386270501)) (q (w 0x9de7828cba84c7 0x44520c9d1530325 0x8661af85530432 0x39f2140d0bb11f9) (w 0x3d3484642878a8e 0x16451787170ea6 0x2d4c332405380a6 0x204a0e7c35d039e)))) (q (q (q (w 0x1b2c384428b8a2e 0xa4e35281f105fe 0x270a140c5530501 0x122a14ec1410e1a) (w 0x4342151c49b07b6 0x42c38042a58c6a 0x201c22388ac8217 0x12543b18e828557)) (q (w 0x80c15981011432 0x41fc6f542cd8ace 0x1202042c567010a 0xec45942cfa1be) (w 0x9ce13987d685b7 0x6147ba914902c9 0x164c83b858e85cf 0x8c40f28e6c85d7))) (q (q (w 0x1d9c38783430e8a 0x91487d847501f2 0x1d4c7a580f285db 0xbbe01a8f4a81e7) (w 0x206a17bc40f116d 0x153a184c825000a 0x21ea186c21d006e 0x3e40de4311891e)) (q (w 0x43d404e41bda0e6 0x65e0cb8892813b 0xe62ee80390bbd 0x227a189c1e905f5) (w 0x93c43b43118622 0x3fd4168424f8232 0x23141db8b72862f 0x464405431d816e))))) (q (q (q (q (w 0x2b641ef432986de 0x8721a1c6a71e1e 0xd2e419834780ae 0x21da1a6c0571065) (w 0x28221adc86b006e 0x88c00e831b0cf2 0x760f885290272 0xd7645c80371135)) (q (w 0x227a0f9c68703e5 0x23621afc8bf006e 0x2b441e436783e2 0x1e642138af8815b) (w 0x1804795436b8f2a 0x3df40c9436f8676 0xdc43d41938c9a 0x155c3ea4383910e))) (q (q (w 0x24dc1828e6d0346 0xe16159807905a2 0x20f441686890431 0x13fc2a282168433) (w 0x1ec430f8046842f 0x2dc3ab8b73118a 0x5c41be8f1e808f 0xacc65b8dce870f)) (q (w 0x22604488748713 0xc5a1c7c9531109 0x24da18bc33b12da 0x3a122c6ed048a) (w 0x75c6c9431b8636 0x3fc437c41d7865a 0xe4635b821d181a 0x16b426087931f41)))) (q (q (q (w 0x79438387450e96 0xc3c4fb80351d6e 0x15ac1bf86ed0ac6 0x398460486ec83cb) (w 0xbb21cac2b31a6e 0x1bb473081c5006a 0xb420e2c2b3126e 0x4aa1cbc2b5064e)) (q (w 0x225a1ccc125005e 0x65c44543118622 0xdc12788aa873b 0x3b0a127c35f0622) (w 0x130a1d4c12b10b6 0xeae092812b0732 0xeb61bd82ef140d 0x27da075c16301d5))) (q (q (w 0x1bb407583a705de 0xdc44c40eb82c6 0xba42e842ef9166 0xe541cb839910b6) (w 0xe5649b82b302f2 0xe540e281e500f1 0x534041816080f3 0x184c1d48737186a)) (q (w 0x6cc41b408382f2 0x1af4187808305da 0x110c076838103ba 0x68c5fa80790462) (w 0x20e15989370dda 0x284435414d9072 0x864407416190f6 0x31dc07b8d37105e))))))) (w 0x874377814d02c2 0x53641e88311072 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,139102516093015),(3,8412152194057900466201),(5,139104865656919),(6,17114497145),(9,309514329482496959272414683161),(12,309516445471715248288376889361),(13,824226905892225049),(14,1040449724376080424),(15,9002984003701568512133),(16,15101255893),(17,100609676443681),(18,139104194699489),(21,12953264180),(25,4764934151),(26,34088551882759),(27,17114521721),(28,2231322579063310783884993268908072),(29,1876181),(31,6862981519123384008744),(32,68916741679864183400759428),(33,4612235524109293625421),(34,1040457422433624104),(35,172884213672596778408614625709326139244588),(37,15101255764),(38,8486398590298805567528),(39,7932847631706153353351),(41,2576026969399917085296580452556809),(42,65289927318514504312086568),(43,14429438073),(45,37480722140570333244506140),(49,37782621648667801081487401),(51,84121834545192),(53,9195020328),(54,9076766467046702309461),(55,106115153993780),(56,3800466164085841895449),(57,84121834528808),(59,8302007707455632490536),(60,1416266117110311907899659135252925544078311449),(62,108864805675048),(63,10268778536),(64,9335047911177784369204),(65,23112570549249380179885985362569325417867627528217),(66,38387195238940656766492694),(67,468430992672219143),(68,963870384137904182),(69,12952436760),(70,1031414483010625596),(71,2576168106353267232478300077391904),(72,123154966519841),(73,123708011388968),(74,1098981673440272436),(75,4422080338314117699579800034803847),(76,1139537709519003701),(77,30226355516597670351446041),(78,309501634506926831462938378244),(79,1040455223410811033),(80,1144053406526529657),(81,968391031631585332),(83,21104030036372684855894208736691290144),(84,959370085729984564),(86,5608368711288796930101),(87,138548935122997),(88,972890229185773608),(89,140202833780896),(90,8117540287063797243956),(91,2361467000100808409132),(92,626466576952150700410548158672),(93,314474250737466603459238527004),(94,68725986828317),(97,968387732492722311),(98,38388006895679900590964765),(99,1013428126611644569),(100,127008962437172),(101,990910679572586548),(102,9002979499001087467560),(103,1148557008570081332),(105,84122639949876),(106,8301994206005082398760),(107,86321663205428),(108,4686035998007196393489),(109,117107988783156),(111,9076766458802043297844),(113,84122639835188),(114,7969952790684990742580),(115,117108257234996),(116,86321663090740),(117,252559415088166877983532187673),(118,572008833413980207),(119,117107988668468),(120,38388006918203397829484569),(121,16948833462204113462208488191410880516),(122,7822122130718134927413),(129,972894631258955816),(130,88519209656407),(133,824242854582886440),(135,9408708772935536533544),(139,968374534258720808),(140,139103321989175),(141,96218274398248),(142,959366786456518710),(144,4021840617514677665836),(150,57733181580107307199561768),(151,1148544910854660136),(152,7859002109165579575348),(153,9799082121),(154,2287643987311497232388),(155,127008022667409),(156,106114013265960),(157,9076667382909312073768),(164,4021840617514879008812),(165,1193503383168974875),(166,172884047498817371570520519579149281853465),(167,7748474770410060284051),(168,140202162692253),(169,3173222820734921252888),(170,797206957395509303),(171,9371815287538842992813),(172,7121132297833584853020),(173,1031444175931900037),(175,140204712845525),(177,4362559541),(178,314456416978594864540265103366),(180,864776898751209525),(181,1139534415212888240),(182,4685941425715099918383),(183,4685650138779482936293456611811368),(184,572014334193311791),(190,53331481567249),(191,74357424376948134830440489),(199,1040450275608494276),(200,73752444949299558396117044),(201,571996307901913836053288968317),(203,1013426472713093184),(207,782415583890212866594286411804),(210,85767611752501),(216,1148544910853832744),(218,88255274473445787856863236),(220,95118829191208),(221,74356907868122318575288452),(222,38385793097221177853812740),(223,90718635196456),(224,125905154768936),(225,15101075639),(227,118209782145048),(228,125905155432500),(229,628943061641182696814997315625),(230,1026915284114505769),(231,23204159847269110079056048370477774417929766871080),(235,571992890495377453),(237,4464575992130506661895),(239,3837386691972967079983),(240,688326097714452092432729432082),(241,76473561142190687391285405),(243,4612136425122926264361),(244,100617059360808),(245,96218475716648),(246,127005338173480),(247,100616522227752),(248,127005875298344),(249,1139537714686369845),(251,309521886080683929680843751468),(252,819750800901324841),(253,1035927981531652137),(254,1062975411845505074),(255,1035927981732978729),(256,1416262035217067225583749366279567945563971608),(257,51682885181459),(259,454910296172437545),(260,220698924347031577),(261,6715186856612164182057),(263,7969961801733878521896),(267,1139534415682789589),(269,91820295004200),(270,120),(271,1783494176009527342),(272,1108009217821343894),(273,96768164659240),(274,139103322169520),(275,91270472073256),(276,96768164429864),(277,2555883222985489329609869976092716),(278,118211392774184),(279,1013428127551135879),(281,220455974060076),(284,139102986395700),(287,2576138397908276654113774499119148),(289,563017027993190445),(290,3691421741),(291,9076838534540506554566),(293,2089249140121608737693235998302212),(294,12819341489),(295,58335319934425313177157696),(296,1099002018432000153),(297,68725181440053),(300,4685909879623900373021),(301,9408979023553499947060),(302,14430150752),(303,311987186397950438711348264985),(305,77077544423121493894275112),(307,572013781216280623),(309,123709353992340),(311,68723436609589),(313,314474551308696521685982322694),(315,1360485669730347099899032106072221965416079364),(316,139103590383780),(317,572025879065714767),(318,4464575992126815543303),(319,38083524748825525051768854),(320,9408979022452310335645),(323,123709958037661),(324,8389607469),(325,959354692097482888),(327,37782621648656805159829529),(328,76473007694820935024934952),(329,1040432129505411112),(330,11879702568),(331,103914653884478),(332,572010484828708889),(333,572025879065534511),(334,609131789181803503480588009512),(335,11879456808),(336,1040455772025577512),(337,117108257202309),(338,140203236384934),(340,8523368657785120546951),(341,1035945019129495576),(342,968382784690397224),(343,1148524020536574004),(344,98410653196317),(350,14646976032994075500562),(351,12282388532),(352,12550823988),(353,12013690932),(354,1148518521837371432),(356,1298227737636726419469286296985607),(357,9408879931157423513625),(358,314467903397401871777993760793),(359,2576123542324171673458086076743705),(363,382850503782170649),(364,103365100077108),(365,139652271947876),(366,1098981675118002228),(367,1098976176620339252),(368,9002857882567748780084),(369,4686022491058282971183),(371,38386973832963681216176153),(372,30238717452307),(373,12396648918378955243585),(374,1382785048149663707121974694913535420777152516),(375,1026889992394014806),(378,968358041517850726),(379,1035945570361876582),(380,104465886920854),(384,864775247806234688),(385,16577388670),(388,7896165816038547464220),(389,38387158345440414719606809),(390,17114833109),(391,34088551653395),(392,963838496421363776),(393,9076653868811560542248),(395,8389042221),(397,8523413693779380682884),(398,314474552673773600288448823340),(401,222852783929048801468572074013),(404,1013416029232005144),(409,4685909879623900176409),(412,2454426607916263622815762172059654),(417,9335083949321189236919),(418,1022374296796299300),(419,1761406),(420,140203235270695),(421,1032278),(422,8456708182),(423,103916399468596),(424,139100906020916),(425,139100905914525),(426,106115557072948),(427,106115556941876),(428,127008022847654),(429,819724409534857270),(430,1035897191648772182),(431,1134976383652405334),(432,824250550828695592),(433,9335083923479846879284),(434,139100905775156),(435,8523219990611120283688),(436,8522967767039607234585),(437,8113946876473259188664908760375314),(438,9408969986661927780404),(439,572025878931218477),(440,69823399006939383589814312),(449,864760405808562240),(450,37479061839022058889347100),(451,38387232159455900179226649),(452,2089249138912682918077506036883460),(453,106115690905654),(454,4648863265240792809516),(455,7896071222853985009728),(456,4686036000204541780009),(457,67706597951743497194602537),(459,3959857181),(460,2147688455),(462,954831297166606400),(464,15090008645184774283296),(469,688374454119849195419744804880),(470,2576118579078961000194774382510120),(474,970583075800442688314964295726),(475,4095636603756207259692),(477,55531041890345),(486,55531041890309),(487,1459212463857246217),(492,3578961118363446878225),(496,959370087005102132),(501,140204444418100),(512,8191327264457945718919),(513,76473634987712128990503090),(515,71939794170730649237241908),(516,8117526774614909304884),(517,571992890830880815),(520,819690320177823768),(522,139103322087612),(525,139103322169504),(530,9076766462650870865972),(532,224306412503116),(534,2535558722512368551832727704436744),(535,38388006918205595376345110),(539,106115624075304),(544,1148557007630352436),(545,572024226576769071),(546,96768030212136),(547,15369674905),(548,125905088127061),(549,140203235794984),(550,4686036001857030864941),(551,138548934533173),(553,468430991934496847),(557,8301994208754733817992),(558,314474551271816547086895587374),(561,125908847091925),(562,4685968447862754230310),(564,1144044063160664238),(565,1031427681042202664),(567,38387896039554180803002384),(570,1751930493294796804),(573,53331481591825),(580,6050824823140545462297),(586,238718269719232517),(592,712789),(594,2109625640422907954463209425141764),(597,486445391383175204),(603,1842040971433844782),(605,55531042127949),(610,1040449721691324548),(611,76171108312835801694470319),(612,35737684910105),(613,1098968479300739124),(614,139103590424628),(616,959372835784204340),(617,2535603288052326241976796079046700),(619,76775866302980553704636468),(620,117659958190103),(621,117112150016204),(622,9408979012007151444116),(625,96768164569128),(627,1753173),(628,47834259382294),(629,1148524020133732499),(631,572025328839942191),(634,999917878962077846),(643,136904567431383),(645,2040023),(647,16711868569),(650,959372834509135924),(652,127008694263944),(655,569517707961699952812503539752),(657,4464575992127285305351),(660,12953460776),(661,7932924201696649871400),(662,628947897159993720095716720790),(663,1139536064412590180),(666,123709353599109),(667,1067476821175042208),(668,222656808927236),(671,563005483121025065),(676,95116883034152),(678,9335065929974407209105),(683,12483698728),(684,968374535735943208),(685,8486466161334908158085),(686,68726255427621),(693,69825297080375),(694,972891882010124328),(698,9408938486757934670014),(701,1139528917520408733),(705,3800475183379724541977),(707,36573806365385931802943496),(708,5152356030024397845103364793827488),(716,5608368711287790272536),(717,1148557008704381089),(718,1013410532009648168),(720,1139534415212847257),(724,8523219990610918957096),(734,1040449723704746024),(735,571992889958408224),(737,12483698833),(738,3635421659530673657595164001299092140122701849),(739,7969961819877565243545),(743,1139533865389334624),(744,21103522817663573781386730943262277636),(754,126458065109079),(756,20106622167613720132766342092190531590),(758,495452590638030889),(770,4575283477618826264620),(771,4021840612566875078672),(772,66801047699544089108652085),(777,1787959292192882713),(779,69521425955105633276846121),(780,569519521424225352752196542505),(781,1139548157161881652),(785,3320801285721727492102),(786,8523368657785120546952),(787,9799016488),(798,127008694264015),(799,38387195238944507204976679),(800,68725181521949),(807,1062975419294580776),(815,7859137218253643218984),(819,8522967767039405907993),(820,106113879048232),(822,1031410636598706216),(831,139104933036245),(833,17114800341),(834,35893516918730857462395918892006711334),(837,16980549684),(838,7969952807179208827016),(839,16443547700),(840,16443416628),(841,9298276040562678857781),(843,846760851511083048),(844,16711983319),(845,16711983287),(854,7969952794534355320872),(856,2040024),(857,6715317457704769298486),(865,7969714102104837242920),(868,8486322019207656554536),(872,13960085613),(874,9298185953725382230215),(877,127008023109798),(878,1031424929914322984),(879,74357940957857939979477125),(881,1148557009710850100),(882,1040432131048800296),(884,3173222816336740352025),(886,4026982453),(890,4686035991408583024684),(895,1040457421293019176),(896,84122438541352),(899,37936842579973),(900,9076622334266440745000),(903,216055242866692),(904,1787951593732325385),(905,77072858387118536547295257),(906,213858904293420),(907,222652312633348),(908,3318039),(909,4058752127205888040982),(912,292763115857354777),(913,3318025),(915,37782510936674313141977120),(916,1148553160413692070),(918,2576175536109455283082613892792364),(919,3173083187703512612868),(920,8486511197329034125408),(921,3350807),(922,3219739),(924,572025876515348512),(926,3252517),(931,3252519),(935,216057927548972),(937,217707194990636),(938,8523368657784919220356),(939,222105241501740),(940,224854020571180),(941,1031448024155627666),(946,222657145061452),(948,562985691509088288),(951,123709488226329),(952,3837138962656105013255),(958,139100100599860),(959,572013781216305199),(961,3689754183243829649412),(964,12684615805),(965,74357940782199408543555636),(966,3252551),(967,3318087),(973,14647264289761727758386),(974,1842020079102066713),(976,8523395679381877866535),(978,3318097),(979,702645111263764535),(980,224307217989731),(981,1148557009576796375),(984,3318111),(987,571995401465826033167269027893),(988,486445941139087401),(989,127008693756039),(993,117111210000518),(994,65289927318511755197464628),(999,1134992872366907445),(1003,2213848004917117394950),(1010,524930102672417253277450035241),(1013,7969862720892540354693),(1019,3837386693620959092741),(1020,5704745013),(1032,436895897461456921),(1045,46732801024005),(1061,9002997515050206601364),(1068,10804731912),(1069,247727118711201797),(1122,69827377741886),(1125,140200686117036),(1126,69825297276990),(1127,10268852361),(1133,47832447057945),(1136,572017630178107414),(1139,34088551882774),(1140,292758717542432797),(1142,84122639843380),(1143,135802303709236),(1146,35737685082141),(1148,119305065365528),(1150,1148557009576755388),(1151,8117540287063797211188),(1152,3542202751401538994252),(1154,7969682573058013659200),(1155,9335065929974407610528),(1158,119307280056404),(1159,3763527634444456624153),(1160,977386682524008512),(1163,118210855846020),(1167,972895731106373767),(1168,977381184965869622),(1169,572024229194113079),(1171,106113677860892),(1172,88521223381056),(1174,689132662241525788),(1175,86321931657268),(1179,3691421732),(1180,38388006891177951707627582),(1182,3320765255823988736044),(1184,125909182619784),(1186,1098981673708707892),(1187,117110606028852),(1188,117107988676660),(1190,1139536614570762293),(1191,990910129816936500),(1193,9335016377178527531072),(1195,139102919041076),(1196,139096341798996),(1200,121510330744989),(1201,8412688191692588777604),(1205,972894631258988691),(1207,1139511321576022068),(1209,140200551833772),(1210,15905841277),(1213,88520954478620),(1215,1031448024155627655),(1216,69825498669118),(1223,139103053660317),(1224,5704810547),(1225,69827377405997),(1231,454916894382858265),(1235,118207768879236),(1237,84122774044758),(1238,968374536339898420),(1239,100615582834820),(1242,68727664451613),(1243,55529364168745),(1249,117108257235078),(1250,7969714099905612644497),(1251,9335047914476721348704),(1253,8523849788),(1254,572025878663061551),(1255,571992890495352870),(1264,4685909891719199383577),(1266,436895896790343705),(1267,139100905914420),(1275,34088551882790),(1277,463926291520200745),(1278,468429892288651341),(1280,1139529467276009605),(1281,9076667379610174193814),(1283,571992890495377446),(1287,572010484829003801),(1288,1139534415481471191),(1295,8523849836),(1299,68723839262773),(1300,8389140533),(1301,69827377504309),(1302,2140029502323630850052),(1303,218254266122244),(1304,696371),(1306,968361891083747463),(1307,5704687652),(1308,1135037963283333292),(1313,10133700633),(1316,1098981675453677620),(1319,74357940782199408342237236),(1322,8389492821),(1323,563007134804615245),(1324,53332153073743),(1325,103915527053364),(1329,139103590695076),(1332,1098976177224319028),(1336,972894631258988697),(1337,16979533911),(1342,38387896237737305700835372),(1343,30240126844950),(1347,1130522268155822230),(1350,7933059306387204677782),(1351,1098981675117879348),(1354,75566940623001156706558099),(1355,69825498636320),(1359,562985690569449504),(1360,9335025395928627650713),(1364,999917329071923353),(1367,436884902009708561),(1370,623995531359238160629116338228),(1371,562985690770677785),(1372,126459139006569),(1380,15052980062794107060241),(1384,136904298913844),(1386,127008962781399),(1387,972895730301067411),(1388,118209782145156),(1395,117108525670452),(1396,1107994922022486151),(1398,123709555245192),(1399,2040033),(1401,972869339471618183),(1402,73752444791660927054290996),(1407,4685968447310448222249),(1411,972865490979594373),(1413,105011884302430),(1418,10268778512),(1421,562985691106353184),(1422,6107603012),(1424,972865490711117840),(1427,124807187562548),(1429,124805576818740),(1432,9335065929974206136480),(1436,127008962699430),(1437,117661972496408),(1439,1144019871287713966),(1440,1040449725718012039),(1445,53332622417937),(1451,544992186539229222),(1456,468430992873914404),(1457,123709555261576),(1459,968374535534575763),(1464,8523395679932775022742),(1465,69827377872958),(1466,1040455223477338247),(1470,140202833862860),(1473,292763116058705949),(1474,116560447070262),(1475,32946549349750620708782124),(1476,2109620692289712716710386317246500),(1482,1148541614803321039),(1485,959364588843016244),(1487,117661972742198),(1490,463926289976598566),(1491,117661972824128),(1493,127005875363990),(1495,752158315597078564),(1498,1787959290313760772),(1499,990910129816969268),(1500,34088820334614),(1503,3837386691975785865248),(1504,8412688191692588884104),(1506,7315562573),(1508,69825498669088),(1511,391851654649405465),(1513,37479061866046405432672284),(1514,37478951172067865758367772),(1516,9002898420460879396916),(1518,968358592548855860),(1519,127008492937429),(1520,4503229787092090940668270696914985),(1526,69822679752751),(1527,959351393092788276),(1529,106113677893648),(1530,139103724937380),(1531,19345063877848428137775132),(1537,139103590383803),(1539,8389091357),(1544,69825296998447),(1546,4686035998007800373303),(1547,7084369465202650300469),(1549,405368501919383568),(1552,2361444477154332344336),(1553,696339),(1554,119861197504711),(1557,118211795263540),(1559,959382179619577908),(1560,1824027674583752780),(1561,22542136057861),(1562,1783495277937418316),(1563,8523287566048020906046),(1566,563007134804648013),(1569,117106310848599),(1577,69825297129531),(1579,130857387729111),(1581,468430992873545735),(1583,76774722528260949912895504),(1584,103908211408928),(1585,572024229395554336),(1588,954848892909838389),(1590,572024229395554366),(1591,98531513050719486512644174),(1594,3837377657284981891077),(1595,127008023158934),(1596,35737685041184),(1597,1031424930250530868),(1599,122604070346814),(1605,1040453574142926998),(1608,118760544542855),(1609,104465886683271),(1612,3837386668332997222436),(1614,999917878961954951),(1615,8523395679932774531204),(1616,69827377872990),(1617,1148556458747240655),(1619,140204712829133),(1621,14631403599),(1622,3837386693622905561120),(1623,549493036985049138),(1624,563003285440143392),(1625,68726255427661),(1626,76775866442592142153121844),(1628,3837386691972967055367),(1629,2089231806845254059076751080964100),(1630,468430992672694351),(1631,35736879570961),(1634,6778691589),(1635,9408979010356273111092),(1636,123709890928846),(1639,4021840609816753848364),(1640,2040021),(1641,53332622712861),(1646,21442154643463),(1656,8191327264458147291289),(1657,1035953266741813289),(1659,604172774658065048909860995124),(1661,123709353894045),(1665,959370086669557812),(1667,1139537157682937943),(1668,9076770979996407218326),(1672,1842020078028251140),(1678,15839535280),(1679,139098758209588),(1681,53332421566496),(1682,68723839180832),(1684,123709957873817),(1685,123709958054048),(1686,6376087637),(1691,53328260309014),(1695,1013430326977044532),(1696,123709958095063),(1700,135255434215631),(1702,9408852910118341902540),(1704,125909249073204),(1706,8523368657784918950023),(1709,139102986289204),(1712,1040455223477985413),(1716,9076770979996205965462),(1718,436884902143926289),(1720,69827377504285),(1724,1139528917520195737),(1725,68723168157725),(1727,10805321822),(1732,990910679572701236),(1740,127008962699471),(1741,139653413183653),(1744,127008022667411),(1745,9076694401206528942132),(1747,139103590424764),(1750,959367336950964276),(1751,139101174235188),(1752,1040450275138723976),(1754,8228220748206714683528),(1755,1013427027905290292),(1757,9076784491345178968159),(1759,119861264547976),(1760,118208238657671),(1763,7932955736241568268438),(1766,8486529200182671515712),(1769,8522967772538641825847),(1770,30239321432071),(1771,972885831676248197),(1773,139653010940109),(1775,38385424153325907137044505),(1777,7969714102104837243013),(1779,4612122903329531928601),(1780,8744783630414852522182),(1781,423386197419933718),(1785,1040435979809603750),(1787,125359158239381),(1789,140203236311206),(1790,38386715538020300621275180),(1792,727940178971584252433408524294),(1795,121508518396059),(1798,69827377405981),(1799,68723033800733),(1801,8302034750497363517593),(1809,2576106207235092483328596299292701),(1815,423386197420032007),(1816,140204712976574),(1824,38083524775852071021019158),(1826,9076811514592278274198),(1827,114905475432480),(1828,8522967772538641850423),(1829,139103322087600),(1831,139101979811997),(1832,544996034964398118),(1836,127008694264004),(1837,55529028624425),(1840,55528894382085),(1841,3837386660635610390535),(1842,463901001746030614),(1843,139103053717710),(1845,47833453633555),(1846,33539064520742),(1847,468430989786751023),(1848,47832447000584),(1853,139103322218702),(1854,123709958095061),(1855,1135030266232430748),(1859,47832447107091),(1863,423386197419933721),(1868,139652338819167),(1875,999917878961578119),(1876,572017629976780822),(1878,38386900045993434027507756),(1885,1144037465621504206),(1886,9372008965414309183681),(1888,130855843766437),(1889,1475820599486753849348),(1894,139103590686896),(1896,55528894382121),(1897,38385719337267581029810204),(1898,106115557081140),(1910,120960574496901),(1912,391847256133115929),(1916,463904850171043881),(1917,4685972942113311342617),(1919,8523395679382884892825),(1925,7969961814378463568008),(1926,572008833883758630),(1929,38387232159450402621153321),(1931,468429893160902701),(1932,1842007985816510510),(1935,436884902143983641),(1936,38387232159441056772317225),(1937,25993934493259411985842180),(1938,74355690162263947768733721),(1942,8523364126693675565190),(1946,454896551270432809),(1949,68723436593188),(1950,572024229798355023),(1951,3837377684775725506565),(1953,38388006747047917942849564),(1954,869299194304897169),(1955,140204712845519),(1956,436884902144081945),(1957,30829748429675369062522886),(1958,1819524072808636460),(1959,436884902009765913),(1964,240189082819664412155060797484),(1965,118209782268051),(1967,468430992672546863),(1969,972886384317628497),(1970,46733606690845),(1973,906210194384828244073138995238),(1974,69827377619015),(1977,563017030409134125),(1978,391835709717291015),(1985,106113677393948),(1986,572024230267854903),(1988,572025875844210733),(1991,6752310062980900307046),(1993,454899300049428509),(1994,53331683188761),(1995,55529699713069),(1997,4685909879623900274705),(2002,8302003220901925413017),(2003,1040449725718372535),(2005,139103321694361),(2006,35737685041193),(2007,1139536058171293783),(2008,4685936895723972141081),(2010,9408695262138332397718),(2012,139103590449316),(2014,30240126869509),(2015,1139548159443738676),(2016,8389492787),(2034,563003834994483255),(2035,3689713644246086500356),(2044,140202632208556),(2045,968361891083763860),(2048,9298194966416557285481),(2052,1819489987679658030),(2055,140203236532400),(2056,88520953921552),(2065,140203236532443),(2066,127008694296702),(2067,88255274419400942389862404),(2069,126451958226985),(2076,100616052645952),(2078,140203236532417),(2086,9076667379610442629286),(2087,1139536614907035805),(2088,35736074264598),(2092,2039961),(2094,436896996973273113),(2096,563017030140936269),(2105,571992890495377430),(2108,9076694401208206639236),(2113,981903479311728776),(2114,4685864843627626668057),(2115,68917073725761113961316528),(2122,139103590645924),(2125,4058752127208774164559),(2126,35737819324445),(2127,37479061866046405432614940),(2131,69825095983126),(2132,571987392802971689),(2134,53329065615377),(2136,8523368657784918974599),(2140,139101174472756),(2142,15503843494),(2144,15503843504),(2147,9002984002601855721605),(2150,1753300),(2151,249),(2154,100061396803607),(2155,117661972529180),(2156,139652204838999),(2157,139652339761278),(2158,4685941425712012869679),(2159,3557064723),(2161,15839125671),(2162,4685936901221664596009),(2169,14905752932454842638377),(2170,8389091381),(2171,436900846203306001),(2173,307028474806638644704122732566),(2174,490947339595644932),(2182,8389042205),(2185,131404123218092),(2194,959381083128012935),(2195,29140413915141),(2197,4685909879624235933725),(2205,124807321936022),(2207,1139531116745236676),(2215,1139529467276009619),(2219,1736791),(2222,125348016988201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753630 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5862af87a113ed 0x3b41c083f901ee 0x24dc03c889f21f6 0xacc04189e50dda) (w 0x308c00b8fe680f3 0x13041cc8a370b2e 0x20ba041c179133e 0x1bbc0e2c82d0142)) (q (w 0x79603c821d03bb 0x227c442801d10e9 0x20e40a6807903ca 0x396403e87e880f3) (w 0xfe40ba84c10792 0x13bc0b080ec80fb 0x184c092875301ee 0xe5c12e839d00fa))) (q (q (w 0x464451407d87f2 0xbb41e6814d90fe 0x24dc0f990fb01fa 0x1f412e839d0dda) (w 0x1f641e88390566 0x22dc44080a110e1 0x21f400e886c82c3 0x2b542949086803b)) (q (w 0x14140108497105e 0x1f40b083f9003a 0x87437780790622 0x43da03cc21d069a) (w 0x1f6804893d1862 0x20c20b0ca4318ed 0x20e441981610dd2 0x1fa20b0c1850616)))) (q (q (q (w 0x88c14f87e71a56 0x5cc0c089370346 0x3b45f6855f0762 0xb440e88321075a) (w 0x3b6159837b140e 0x141428c8ad70c4d 0x5d61fc882d106a 0x20ca0f2c98f0dcd)) (q (w 0x58441c80ed02ea 0xf6476140ed80f2 0x3ac1cc82e906f2 0x3ae0c2885b0256) (w 0x198c413835303c9 0x3c9436d83590ce2 0x3ac1ad81f10542 0xd7401b86a307f2))) (q (q (w 0x182447e40eb843a 0x1a241b98f49063e 0x3ac450800d1c62 0x3ae10e835d0746) (w 0x146420d805110b1 0x58610e835f106a 0x2284006859b0165 0xd7c075883502c2)) (q (w 0x87403c80ed06ba 0x74459c883680f3 0x1bfc43440eb94fe 0x586860843081db) (w 0x5d643c80a110d1 0x87401b80a11059 0x3b6076888c83cb 0x7ce41881850dd1))))) (q (q (q (q (w 0x1edc0e8855f186d 0x1e210cc37b140e 0x91403cc21d015a 0x144312882c815b) (w 0x31dc07b8501024e 0x7960f288668463 0xa8433c904d105d 0x1a8c11e81e503e2)) (q (w 0x3b20f2c83907f2 0xcb441c8f970ff2 0x20e41fc823103ca 0x1e641e80ad00f2) (w 0x26617b80991065 0x1e641e821d00f2 0xb44440831f1b4d 0x24dc45681a9037a))) (q (q (w 0xacc26f835d1cb6 0x68c5fa40ad843a 0xacc89381bc81db 0x15ac5e98f348353) (w 0x3dc2af8d3701d6 0xacc63b8bdf04ba 0x3e42e840eba152 0xacc89383971a6e)) (q (w 0x6f649b8dd51cb6 0x2f4c07b806d0ad5 0x6f4076888d21f6 0x1a8c72d893705a2) (w 0x3ac15990a907f2 0x396c076814c80db 0x1e4056806d126e 0x9141a380790352)))) (q (q (q (w 0x87401b81c480db 0x19743788592815b 0x3b4410687a91e3e 0x59415b90df017e) (w 0xe84092812b005e 0x36640f140bf830a 0x2fc05640eb8d0e 0x169a05fc06d00f2)) (q (w 0x2d8c73d816b0156 0x1f7428284990c7a 0x1532055c3f9103a 0x20d43ef8505092e) (w 0x2fc2648cbf0156 0x1b403c8839015a 0xdc05088868157 0x2fe10e84df06b6))) (q (q (w 0x2b6400f913f2105 0x31dc28086891f4e 0x81c177401f87f2 0xf245d5835301d6) (w 0x144264882718be 0x614092812b01ee 0xd6c00f8895197e 0x87426f803706ba)) (q (w 0x2b5c0998b62803f 0x1fc400f88ab0a0a 0xd6c1fc80bf197e 0xdc03c80ab06ba) (w 0x7e03684df043a 0x1b643780a110fd 0x87404c801f1079 0x216c516401f907a)))))) (q (q (q (q (q (w 0xe5c12280fd01f2 0xd6a03ccd3702f2 0xe1204cc3830142 0x7c159826700f2) (w 0x7f203cc21d069a 0x1b4055c60b1462 0x1e405640bf843a 0x2b601d889880f3)) (q (w 0x87453980791065 0x147d8834c80f3 0xad461040eb843a 0x3c5c8568ed102e2) (w 0x12ac21d89b70bd2 0x27ec2d58e6321be 0x17e401d806d0356 0x1e418680eb0972))) (q (q (w 0x1404c821d003e 0x1e418680eb043a 0xc1c0cf406d803e 0x11d404186ed0ece) (w 0x39947d89127112a 0x87400682b31df2 0xf2c15a805a8133 0x27ec76887b905aa)) (q (w 0x5d404180bf0356 0x26410e800d0bf2 0x16e00f807900da 0x75c1d783210711) (w 0x1712036c37b20e6 0x6d403cc5ab177e 0xeac0848059056e 0x1c643c7873d0e8e)))) (q (q (q (w 0xe643ab87530e46 0x58c63c81250256 0x20e1c38185043a 0x21ba04cc07109be) (w 0x453c231800f123e 0x203c28085531402 0x2642fa80bf895a 0x16c038821d0992)) (q (w 0x1c426f81f3003e 0x225204cc01f00b6 0x1324413857b0dd2 0xdc038809906b6) (w 0x61410e801f09be 0x216c036409980b6 0x8740028083030a 0x1b42fa80ac80db))) (q (q (w 0x16c866821d000a 0x2282036c099003e 0x1434483090502 0x87426480710112) (w 0x2b600690da8107 0x26403680838106 0x1b602d801f043a 0x26610e85f9059d)) (q (w 0x2ae43480ab10dd 0xdcc89d8a63106d 0x4ac07b820d0762 0x6ac0d18185024a) (w 0x2640d580bf0156 0x7c87281850992 0x7f2055c06d00b6 0x182c44483c91322))))) (q (q (q (q (w 0x6ac297803b1f72 0x61417380990346 0x16c00f80ab043a 0xd1c041406d80da) (w 0x7c02d806d043a 0x1c1c6118cba80b7 0x1b61cb82b30982 0x9e438783cd1145)) (q (w 0x34b42b782250f66 0x187c182856b0aae 0x2ec84f80fd01f2 0xc7c0d1806d21f6) (w 0x1bb449b824504ce 0x9741ce84df0566 0x28c481382d280db 0x87403681dc8107))) (q (q (w 0x20c29c873e80db 0xcc2918b568107 0x140cb4099843a 0x2ae2e783110942) (w 0x772036c21d00da 0x1b610e806d1f62 0x18840ea84ef08c9 0x93c1c140bb8bf2)) (q (w 0x87405584df00da 0x14c0f0812280db 0xadc7a6846f0e32 0x2e0c1d786550cb2) (w 0x427439088f5072e 0x248a029c32f02ee 0x10f421486bd195e 0xacc30f85d708fe)))) (q (q (q (w 0x194484d40bf940e 0xdec7c2823f0df6 0x2fc0c0885a81d7 0x398400a80eb0c0a) (w 0x3c6438b87a50e0e 0xc3c01a81632012 0x75c49b86ed21ba 0x1b426f82b306f6)) (q (w 0x380430f83ee802b 0x125432c80358072 0x1c6400180010212 0x1d3c3a287570f1e) (w 0x33742f0400182c6 0x1c5c01cc033010e 0x40da8659056e 0x58c3ab87150e76))) (q (q (w 0x1cbc76181268003 0x196415b81af0072 0xcb40c082d105aa 0xd2000c00118f2) (w 0x1d3c3a287570f1e 0x137c00a8000806b 0xc45ab403980da 0xd462d8033024e)) (q (w 0x137c0b18f970067 0xe42d5821d00da 0x5600f805b002a 0x31bc2b7878d0f69) (w 0x194435e85dd08b2 0x18841be86f70df6 0x128c2b788cc8073 0x5c30f87b1097e))))))) (q (q (q (q (q (q (w 0x24dc12580eb0eae 0x58c01c837b03ae 0xd67cb8034817f 0x1b426f80390029) (w 0x20ca00ac01f00b6 0x58c01a40eba10a 0x250444c80358b56 0x14d4313800f005a)) (q (w 0x222440d8511229e 0x8742e780eb00a6 0x14e10e895900da 0x1b402989590071) (w 0x26401a4053843a 0x128405f80390002 0x16c036801500a6 0x13240364001803e))) (q (q (w 0x222a00ac01f00b6 0xa5482740358e62 0x206444682250073 0x174c01a80150042) (w 0x87400085f500b6 0xbc0414015803e 0xd6092812b1056 0x141424b876f120d)) (q (w 0x5401a8173106a 0x87400085f500b6 0xe47664015803e 0x20cc002809b21ae) (w 0x17d400a85cf0a5e 0x16c036821d0002 0x431c0bf4001803e 0x12b4353891f103a)))) (q (q (q (w 0x21b426485010d12 0x439402585d31116 0x253441b401580da 0x5441a876f1cf6) (w 0x26486f87168073 0xe40d585ab1e7e 0x540b18fad0eae 0x87403685f90176)) (q (w 0x544ac8832802b 0x400a84e7043a 0x2252000c01f00b6 0x5601b88ab0042) (w 0x125c2cf8ca716f9 0x144e385111142 0x87400a80ad0b9e 0x7e250834c802b))) (q (q (w 0x16c0008015043a 0xc453f4001907a 0x43d4079809d176a 0x1e6a00ac6ed043e) (w 0x540018e6106d6 0x87c3a782330f96 0x1bb4159899321ea 0x264c37a86b70886)) (q (w 0x20ca00ac0010007 0x5600a88390462 0x13042ae801721f9 0x544188a55146e) (w 0x117200ac0011326 0x27344628017a1ea 0x400a890f0ace 0x206a00ac0011456))))) (q (q (q (q (w 0xd32018c827006e 0x98a01cc21d002a 0x20fc417882d0076 0x5401c8839121e) (w 0x16e006889480a7 0x5401c84a100a6 0x43d41c64053843a 0x3d3c58d8261121e)) (q (w 0x14c19881851bce 0x5600080150072 0x398465c80610139 0xacc13385f50b56) (w 0x20c201cc21d1f12 0xe441b80538076 0x1c7c30981830dea 0xacc13387150ea6))) (q (q (w 0x32ea01cc26f1f12 0x17d42d58e6103be 0x3e4419803705b6 0x1bb412290f51c82) (w 0x1b610e80390566 0x1b400682531129 0xca01cc21d0072 0x20dc55c85ab05c6)) (q (w 0x264c87a803b0ba6 0x5435b8039043a 0x15740fb40338002 0x20c425e8a55146e) (w 0x435b8f3d1326 0x8741a680150066 0xa3c2fa80788067 0x1d5c3a7878f0e8a)))) (q (q (q (w 0x2c6c038826121ea 0xcc40c28de71e9e 0x87400a80010066 0x418416680168067) (w 0x27342b38a2b118a 0x80c0a340178d6e 0x158425386b90a4a 0x159422985948073)) (q (w 0x181c7e082d280db 0x3b0a02cc0590022 0x8ac02c8d111592 0x164c2cb856109ca) (w 0x4ac87a801700da 0x87409280fb01fe 0x1b601d883680b3 0x16c02c80718bea))) (q (q (w 0x16610e84a1002e 0x30203cc1b30fed 0x3b0c03082b70296 0x1394270812700f2) (w 0x1e7a030c3ed0ac2 0x306c23e80390e6a 0x8ac030858f14ae 0xc5c87a8017221a)) (q (w 0x32f452c4039843a 0x16c03685ab0072 0x1640c184a1002e 0x16c038821d062e) (w 0x410e84a1002e 0xd3200ac0150066 0xd3200bc21d1c1a 0x64a001c21d0006)))))) (q (q (q (q (q (w 0x7424b882f0a52 0x20cc00b8003101e 0x541a680011072 0x12c41a4003843a) (w 0x764198253002f 0xd40b98d2b1069 0x3284132855f1ca2 0x74023862116e6)) (q (w 0x20cc18b90f5002e 0xc10e834d043a 0x20b2001c0150002 0x7641780178386) (w 0x544878033906a 0x125413b40358006 0x160c3bf8f8906fe 0x1adc1598ef10202))) (q (q (w 0x97c37640338066 0x3e0c21b4039862e 0x443400e887d0716 0xc01a80330072) (w 0x421a001c0150002 0x33ec40a401587f2 0x353414340338386 0x9ac2888547107e)) (q (w 0x28a40014035901e 0x2df473e40038002 0x11e01088328073 0xec73e8ca31991) (w 0x186006883e80b3 0x72038c1c3105d 0x377a00ec0011452 0x1e649b809d040a)))) (q (q (q (w 0xc5c00e8fbd0886 0x7600080030d6e 0xc5c7de90a900f1 0x10b4388821e80f3) (w 0x17ec1c889b721be 0x20d485688370356 0x87487a8a2b0076 0x26601d915c8107)) (q (w 0x27ec2558981170d 0x3cec18e80b71e7a 0x1adc0d5839106de 0x20c418b81e68137) (w 0x20c41a8a2b0136 0x1e400e80010006 0x9ca00ec0010006 0x741a640798662))) (q (q (w 0xcc4174083843a 0x874250805b04be 0x14fc4db8e0f0676 0x128402d806d0356) (w 0xc00e8083043a 0x4c45140338002 0x429f803b0662 0x4e01980830006)) (q (w 0x42b43ef406d905e 0x1b41c58f45106a 0xc7c19d825f101e 0x40d58e0f136e) (w 0xcc041801d0006 0x601d88370026 0x410e800d21b1 0x63fa801d0106))))) (q (q (q (q (w 0x189c5768b750f85 0x25ac0ce40038a22 0x328c21880b3053e 0x40f480785110006) (w 0x1662001c03b2046 0x1fac00740138942 0x1b0c08681110e02 0xce03f8518803b)) (q (w 0x1054725831f02a9 0x20cc019800080db 0x143410740839072 0x20e04188348137) (w 0x20f200ec01d0001 0x20c10e80051456 0x4049882e813b 0x12844188835013a))) (q (q (w 0x4bc41f409d8106 0x409421840ad8002 0x1fc5b1810307ea 0x4250805b0a26) (w 0x20c41a809d043a 0x27635680008107 0x40708d7b102d 0x40c5be8058816f)) (q (w 0x20c41c40598a26 0xab41ed84c48107 0x50205dc3f91682 0x20b405fc11306e2) (w 0x12b485880c19386 0x3ae00088330a06 0x140c15489c3017d 0x3b61b3882c817f)))) (q (q (q (w 0x1f3a056c0ad1059 0x3bb415283b312c2 0x5cc4d7883f0506 0x1a9434687090452) (w 0x3ac002882d03e2 0x403f8517043a 0x174c04180eb01da 0x14513883c81d7)) (q (w 0x8741a680eb043a 0x140c2568b7081db 0x9a437d855f1d32 0x273c1688321075a) (w 0x447380f703ae 0x1bbc15985d30106 0x3ae07680eb06f6 0x3b610e8c430695))) (q (q (w 0xf1a079c0eb105d 0xc7c6bd89270a52 0x407980ed0dda 0x3e60c5828a81db) (w 0x4fa056c0ed0159 0x24a46f580f71222 0x27347c488171e96 0x444280b71af6)) (q (w 0xacc71780050972 0x87404185670ad6 0x23140ac86ec816f 0x3b600085671af6) (w 0x2b407580b7107a 0x87400285d30106 0x159c2d48866816f 0x2dc2e98083015a)))))))) (q (q (q (q (q (q (q (w 0x2dc41640fd81d6 0xa4c08586e4816f 0x3f40008529016e 0x26ac5468832816f) (w 0x3f600080b700e6 0x407e816f0451 0x249c40780f30a52 0x1adc4da800101e6)) (q (w 0x73c22240fd815a 0x1fc44f80010a52 0x3cc28b84470176 0x1bbc00082e501fa) (w 0x219a056c0b7015a 0x20ca05dc87b017e 0x15406040bf816e 0x2b405d80bf0a06))) (q (q (w 0x15600080eb016e 0xdec6e981531111 0x408f8ba721b6 0x15400685d30106) (w 0x87402b8083843a 0xfe410c882e815b 0x4332041c0ad0106 0xa433440ad80aa)) (q (w 0x1fc1fc82ad12c6 0x20c056850d008a 0x20b202ac0550002 0x402a80ad0b7a) (w 0x20f4513882e80ab 0x20d2041c21d000a 0x3e422740938126 0x1fc10e80050106)))) (q (q (q (w 0x272041c8330002 0x276000868d0216 0x1c9a056c0831059 0x11e480840b78662) (w 0x348c05b85650b2a 0x145c04e8173017a 0x16441f40b78002 0x20bc05b8835000a)) (q (w 0x16600080ad043a 0x145c2ad89af0539 0x22445f86a100fe 0x20c02a800100b2) (w 0x3d8a02cc21d000a 0x3bb473f8597080a 0x43c275800f07b6 0x20d403f80f900aa))) (q (q (w 0x145c04e817301aa 0x2d2c3f840ad8002 0x140568e99104e 0x20d428b809d032a) (w 0x1fc07c882d01aa 0x87400080590106 0x28ac41740599066 0x3b4416408380b2)) (q (w 0x402c80830126 0x20e10e8005107a 0x428b81050139 0x16740b489ca8127) (w 0x20c02c8093106a 0x145c28f40598002 0x4041805500b2 0x20cc10e8005107a))))) (q (q (q (q (w 0x20e539883c80b3 0x3c32049ca2b1101 0x164866409d8c7e 0x20bc513882c80b3) (w 0x46bc880e815b 0x164417909d107a 0x20c2056c82d015a 0x137c000811f02a6)) (q (w 0x20b4056805906f6 0x87402c84df069a 0x3fec00040ad905e 0x249c00e880e816f) (w 0x7602c80010a1a 0x16400086890199 0x32e43838a2e8177 0x308c32b84c10ea6))) (q (q (w 0x1bb425e8245064e 0x20f400e80bb1062 0x15441c82b321ba 0x438c11440bb815a) (w 0x2ae4305852908d2 0xdc02a807f107a 0x2ec000821d00b2 0x383400e40bb815a)) (q (w 0x16402b80ad0176 0x309200ec82d043a 0x14b42c980b11b76 0x87401b822d0342) (w 0x3c2c0b986a70226 0x74000850d00fe 0xbf2056c58b00b2 0xcbc1d783730562)))) (q (q (q (w 0x1564056897b120a 0x143403f8f0b02e6 0x400e81130d4e 0x7a41cf40ad80b2) (w 0x12d47ad814f05fa 0x280a058c6a7058e 0x14ac22281e91b36 0x44c03f86a70a52)) (q (w 0x410e8055006e 0x760568059003a 0x1562d886930cf9 0x208202cc50d0001) (w 0x7440a881721ca 0x305c72d8300815b 0x2ee00e8001065e 0x1bb416a81ab0239))) (q (q (w 0x12e407080ad0176 0x21e205dc01d0002 0x107a05fc8690fca 0x13d42af859508ee) (w 0x50406880dd122e 0x306000814302e6 0x336434825910f1 0x15a443387070f05)) (q (w 0x3d945e485970982 0x2b406683bb0b26 0x50c0b980bb0182 0xd34000801d0282) (w 0x106205dc21d09be 0x30407a8dd71c8e 0x31dc0a181730282 0x322c2af83f91b42)))))) (q (q (q (q (q (w 0x20b205dc0bb0002 0x119c75d40c1a0e6 0x2f7c1ed8eed0832 0x30441740cd87f2) (w 0x137c05d80f7069a 0x82c41740bb843a 0x748a7883d0126 0x1f82049c0011b42)) (q (w 0x7412c832f155e 0x368404980ad105e 0x3e6c3ef40938002 0x2dc494801d105a) (w 0x2de000810d01a2 0x196c32b8cb90671 0x12f41dd888110ce 0x2fc05b80ad1eca))) (q (q (w 0x87400e84df0126 0x1a40078da100f6 0x24e00080bb00ea 0xd6c1c185870fe1) (w 0x3c6d080931172 0x14403d807500d2 0xdc26f80010176 0x143441a821d003a)) (q (w 0x2d9c48b407b8002 0x161475d85311dda 0xdc48f89c31552 0x12b46b48d09043a) (w 0x1ec35380010226 0x2b6233841e8127 0x1a464e83fb0a5a 0x44c353821d006e)))) (q (q (q (w 0xcb403e40b78002 0x20c47b2901080fb 0x35fc09e40a5814a 0x14c45b3800f00ea) (w 0x33c46b4855f0b0a 0x408986a7006e 0x2ee03d80b7043a 0x56c03e84bb106d)) (q (w 0x2f246b68aaf06ee 0x742df88310fbe 0x3c09e8173014a 0x127c25984b5119e) (w 0x408980b70176 0x2b203ec09300f6 0x3c27a852d00d2 0x406880dd122e))) (q (q (w 0x20c2052c21d006e 0x1a9c03e80a5034a 0x24c03d80010226 0x102a03dc835105e) (w 0xd1a03ec01d050a 0x1ee000850d00f6 0x747d6807d0fad 0x3dc060834c80fb)) (q (w 0x142410e84df027e 0x24e000807b031a 0x436681cb00a9 0x3eac00e821d0d52) (w 0x368416384b5029e 0x8840348de3001e 0x142409e8e45006e 0x44c010821d031a))))) (q (q (q (q (w 0x1ec04986a70002 0x10c4598883c80ab 0x14240a18ea70ae6 0xc7c088822f031a) (w 0x3c016807900fa 0x34406e801d1f5a 0xd3403d80550002 0x20f2016c21d09be)) (q (w 0x156016880f221a 0x1e6407909d1059 0x20dc1a187f91061 0x1e4407832f1f26) (w 0xb403d801d00aa 0x1a4000402d905e 0x14b4351883880ab 0xfec27a841f08ce))) (q (q (w 0x7410e85f9006e 0x1e602a80010222 0x47c2568d550555 0x7410e85f90bf6) (w 0x1e203dc0010222 0x50403d8c69031a 0x44402a80590286 0xf7441b40558002)) (q (w 0x20e41fc8059883a 0x7410e85f90bf6 0x1d417a4079805a 0x7410e85f90002) (w 0x1d603a84c480f7 0x1ec41c80790989 0x7410e80550bf2 0x1312016c001005a)))) (q (q (q (w 0x143401640559ac2 0x129425e402d8002 0x47c0ec88311f7a 0x111c416801d0002) (w 0x7203cc4df0002 0x20e403c882d22ba 0x30c62b83e680f3 0x327c2968ddb08e2)) (q (w 0x143400481111682 0xd12004c3f90d46 0x74441b85ef0356 0xf241ee80f714fe) (w 0x74123841d0a5a 0x3c06683f90d46 0x143400480751b42 0x20b4000821d006e))) (q (q (w 0x26d4407407980f2 0x40168079018e 0x1e42d0883d0d6e 0x137c1a6802d0002) (w 0x2840574079843a 0x4016850d0b8e 0x1ee10e803700f2 0xc488680a106bd)) (q (w 0x87401b84df00f6 0x4016850d0b8e 0x74815803180f2 0x1d402c4079843a) (w 0x36841fc8009001e 0x4286803700f2 0x87400e80310bf6 0x3af43dd80548063))))))) (q (q (q (q (q (q (w 0x34a424b85770a6e 0x4018850d0332 0xb6016821d006e 0xb410e8c431065) (w 0x15660a882e8063 0x2016c02d1065 0x1ca202cc837088e 0x1d641f88390d3a)) (q (w 0x20da03cc0990039 0x1e4416407b888e 0x1e48ab802c80f3 0x7429f805880f3) (w 0x24a481c40598062 0x203c02c80790002 0xcf44db807a80b3 0x400e80590062))) (q (q (w 0x601684a11062 0x2f8200ed0111641 0x764342402d8abe 0xffc0dd403186f6) (w 0x135a02cc6a32162 0x143c41d40798226 0x40e0909480f7 0x41a88c0280fb)) (q (w 0x17f459385c88127 0x40454099863e 0xb0c06d82de8117 0x31b40538f1e8143) (w 0x1adc1bd81850486 0x29e0008514814b 0x216080808501e1 0x1e2050c0010141)))) (q (q (q (w 0x1e600086a701ce 0x93464940ad8fea 0x2be0f78223044e 0x2d600085470169) (w 0x1ffa05bc449143d 0xfc00780d30982 0x279c1a88027052a 0x193c5938b2b0792)) (q (w 0x70401d860b14c6 0x68457940278002 0x13411386c91922 0x19b40e0804500fe) (w 0x1b2201fc50d0002 0x232022c00f00e6 0x2ee44a8827066e 0x2fe2c583a3007d))) (q (q (w 0x203450f80990119 0xec34780bf0ffe 0x20cc013883d0382 0xfc40440278002) (w 0x162c01d8027001a 0x2312013c8330746 0x3a016c37b005a 0x16bc6d08d510012)) (q (w 0x2dc1a6408d8002 0x2fe2fc8c988133 0xfbc08387330f21 0x187c2ea82bb010e) (w 0x2bfc79089cf05e6 0x20ea043c37b03b2 0x2fc41c40c1801a 0x20f403180990346))))) (q (q (q (q (w 0x162c04688310b66 0x13e2031c03b001a 0xf7400789170222 0x298c7dc866b0cee) (w 0x4286868f0996 0x34c48b841e8133 0x1443f881410936 0x2fc10989a7051a)) (q (w 0x14342fc81d90062 0x68c0e488390002 0x3404680630132 0x20b4000858b0076) (w 0x1fd441980271076 0x4015803e804f 0x21e201fc58b0fea 0x2032031c03b016e))) (q (q (w 0x26600083830056 0x333a01fc03f1065 0x39bc5fb8c2102fa 0x9240d182111cda) (w 0x17e40ec8a1f00c6 0xac04688810dae 0xec006858b0b66 0x20f43fa80010d6e)) (q (w 0x18e01d800d0132 0x236000802b105d 0x18c04684cd0ff9 0x4208803f0002) (w 0x2004015887a807f 0xfe013803f0002 0xfc404802b1105 0x279a013c001004e)))) (q (q (q (w 0x11459380670236 0x1a3c2658bf514c6 0x1aca01fc0010382 0x20f405d8567182a) (w 0x340e0866d007e 0x18e00080270076 0x3c4c033cdd31a0d 0x17e4033409986f6)) (q (w 0x305441e837b0132 0x18c86c803b170a 0x18e013803b001a 0x1fec4068c150025) (w 0x9c01d800d00c6 0x128443c40139076 0x18e000803b0056 0x18c01d84a10ffd))) (q (q (w 0x14a009c013004e 0xb5a013c1851022 0x18e2c985970ad2 0x18a013c0270025) (w 0x158c0a44063830a 0x19e63185930b2e 0x26046368bc50241 0x1b5c1448a1f1da6)) (q (w 0x16cc4f2883d0d6e 0x4e000801300a6 0x4c2668027105d 0xec03040138002) (w 0x20ec4168013004f 0x22ec067889c8027 0x401d88910942 0x4e86780128133)))))) (q (q (q (q (q (w 0x1f473d84870521 0x4009803f1006 0x2ee00082de807f 0xd5205fc00105b9) (w 0x417040c38002 0x33600082d8818f 0x34a068c00115cd 0x406d40d38002)) (q (w 0x36e00080e281ab 0xb0a06ec00101dd 0x41a040e18002 0x3ae000868a81c7) (w 0x1a3a076c0010d21 0x415f40ef8002 0x3ce00082c081e3 0xd4207ac001069d))) (q (q (w 0x40db40f98002 0x3fe00090b881fb 0x24b2082c00106c9 0x447f41078002) (w 0x42e0008a488213 0x3b52087c00114b5 0x43be411b8002 0x4860008a68823b)) (q (w 0x279a091c0011569 0x457a41278002 0x4ce000836c825f 0x186a09fc0010579) (w 0x45ea41438002 0x1e0008006828f 0x2a3a0a4c0011735 0x45db414b8002)))) (q (q (q (w 0x53e0008bd8829b 0x2f720a9c0011f7d 0x45f741558002 0x56e0008c2a82b3) (w 0x253a0b1c001185d 0x420441658002 0x5ae000895682d3 0x25ba0b7c00118f5)) (q (w 0x465a41718002 0x5de0008cc682eb 0x23ba0bec00119ed 0x44a2417f8002) (w 0x60e0008d1e8303 0x356a0c5c0010471 0x4681418d8002 0x6560008d888327))) (q (q (w 0x2b420cbc0011da5 0x44a341998002 0x6960008a4e833f 0x25220d4c00106c5) (w 0x406441ab8002 0x6be00084068193 0x3d0a0d9c0011359 0x46d141b58002)) (q (w 0x39600080e4836f 0x1f120ddc0011b59 0x46d741bd8002 0x71600088ec8387) (w 0x2a2037c00100dd 0x409840a98002 0x7260008db68263 0x1342062c0010189))))) (q (q (q (q (w 0x469f41cb8002 0x35e00080d6839f 0x39a0eac001125d 0x406540e78002) (w 0x75e00083568197 0x202074c00101d1 0x416440818002 0x70600081c083bb)) (q (w 0x6a015c0010055 0x404a401b8002 0x6fe00081be812b 0x642011c0010045) (w 0x40dc41918002 0x77e00083ea8373 0x132a06fc00101bd 0x437141e18002))) (q (q (w 0x796000846a83c7 0xf820f3c0010db9 0x434b41f38002 0x7f600082ae83ef) (w 0x1522102c0010f15 0x408b42078002 0x4ee000813a822f 0x1102105c0010cbd)) (q (w 0x4067420d8002 0x83e000825a819f 0xe4a10cc0010821 0x4051421d8002) (w 0x6c600081b08147 0x112000c0010849 0x70407781e112fe 0xfe01f883c808b)))) (q (q (q (w 0x8ea10fc031114d 0x9d407080d30352 0x3b34012875b0126 0x20cc287850d043e) (w 0x20f400980530942 0x386015882f007e 0x1ff440485050061 0x200c59d83290a0e)) (q (w 0xfc009803b01c2 0x33c1a688bc807f 0x33e25088330a1e 0x200c59d87ab1019) (w 0x4c01d80ef019e 0xfe01f8053107a 0x4c41a804509cd 0x11602987f50ba6))) (q (q (w 0x15a009c0131069 0x20ec04685090062 0x90c10040cf8a1e 0x2bfc310861f139e) (w 0x436c5d386b706f6 0x3860ec800d0942 0x20ea0d4c6b11075 0xac07081a90a3a)) (q (w 0x11400980cf0076 0x134a01fc053007e 0x3db4121865b0572 0x3c841bd89cf0536) (w 0x1162fc86b703b2 0xeda01fc03f0fe9 0x23145b98325066a 0x2b5441c40cf9396))))))))) (q (q (q (q (q (q (q (q (w 0x1284419803f0026 0x141c41d403f80a6 0x18744ba81ae81c3 0x39ea0d4c37b16e6) (w 0x20f403e82790102 0x1f600981c1092e 0x1f401d80b71061 0x15c41d407d8382)) (q (w 0x1f6009850700fa 0x273c32d84bd1061 0x444a040c1d90076 0x24c0128ecd023a) (w 0x2de56a88b7004b 0x2da074c0e9001d 0x941af40818102 0x2dc04c88bc816f))) (q (q (w 0x20628384df0102 0x20c40d480451071 0x1f4040803b0b66 0x15c00980e10026) (w 0x11600985071076 0x11402bc03b2199 0x20f408c882e808b 0x96012888480fb)) (q (w 0x9601281191079 0x287c2fe876f1d79 0x344178081892e 0x941a68ad50076) (w 0xfc26f80450026 0x15c00985071076 0x3cc11d4013905a 0xfe02d8890804b)))) (q (q (q (w 0x11644e800d1141 0x71202bc3831105 0x70401d87ff015e 0x16e00981e703ca) (w 0x3bc0b781e1001d 0x45c3fa80130382 0x16e02d84e70026 0x79418f81c10911)) (q (w 0x16e02d80130046 0x14a408d81e90445 0x70401d88790133 0xee02d801303ca) (w 0x794353813b105d 0xea057c05b0026 0x264057887b0942 0x16c00981c103ca))) (q (q (w 0x41e454381428077 0x26bc102850901be 0x1a9c07880ef02de 0x68202dc0930026) (w 0x3c83c8dc11922 0x5bc0b882050a1a 0x4c35380f101de 0x6c41e83a30fea)) (q (w 0x16c3fa40938026 0x4c41e801b0746 0x19c50f405b8126 0x7540d240678d6e) (w 0x71c0338803103a 0x3bc2d986d7066e 0x2a7c35b86a70746 0x19e01d80130046))))) (q (q (q (q (w 0x229410e8e630a71 0x24e01d80130192 0x24c6588c310b25 0x1cf40338c3301fa) (w 0x1ce42df87530eae 0x14c01185b3153e 0x384a033c03b0026 0x1a9c078816f20f2)) (q (w 0x8141b98c7f0026 0x4c35380ef0002 0x19e03383a30fea 0x398c3b883a5019d) (w 0x1cf407e87570a72 0x16cc36b8c330ea6 0x16fc39c8a9f0d6e 0x4c011805300ce))) (q (q (w 0xec064902b0076 0x20ec02d80270026 0x128401f40278d32 0x9e01388328077) (w 0x9e01384a100a5 0x9c417806f0025 0x4e009869b1076 0x7ec0ff8235012d)) (q (w 0x28d4034804f0342 0xc540e680a8804f 0x5940aa8e07046e 0x11cc013404f8026) (w 0x13c00781110802 0x28c073815b0906 0x9e0b2853d1cce 0x9c0b2822d1ccd)))) (q (q (q (w 0x20b4016883a804f 0x512027c839105e 0x8b44b0405382ce 0x35c4407405b82ca) (w 0x6f4072805280cf 0x16c02790b100b2 0x140c07384ad12c2 0x19c417404f82ca)) (q (w 0x682027c83d009e 0x514233864b0b86 0x39477f80f90dc2 0x16431583ff037a) (w 0x2a8473380272162 0x39c0b28503009e 0x20c441987f5095a 0x13e052882c804f))) (q (q (w 0xccc40785530299 0x1c027883d105a 0x20bc41988310026 0x2b2013c835004e) (w 0x52c007404f8dde 0x6a029c0ed033e 0x45c029831f1396 0x4c078804f000e)) (q (w 0x6fc05d404f9062 0x69202cc0ed01ba 0x16456c800f01aa 0x13c013405b822e) (w 0x3c402d404f9066 0x20d202dc6a701da 0x1c3fe404f809e 0x21f443d807900b6)))))) (q (q (q (q (q (w 0x1bbc013804f10f2 0x25402040278026 0x4c03f850d03ee 0x414895880e8083) (w 0x12e40758041063e 0x364808809a8083 0x1adc05e8c6d101e 0xdec3fa8041107a)) (q (w 0x1f7c09b88388083 0xdec0208d6d010e 0x388a020c7f5105a 0x9a027c9fd0646) (w 0x318406640418082 0x4dc7968bc10122 0x143403f800907f2 0x1fd441b8ab90bf6))) (q (q (w 0x12e4377837b0026 0x264168041004e 0x34c06d89171781 0x4c286807f0282) (w 0x2600488348083 0x9c00480631069 0x18e12081468013 0x2641780091075)) (q (w 0x65c61a81dd145d 0x1adc4e58cb30512 0xc3a033ccc513ca 0x272c1448067032e) (w 0x18a033c9e50d6e 0x314c66988c51822 0xbf41b983b1075e 0x8c35380f1038e)))) (q (q (q (w 0x1fc0e2814080c7 0x1a608b81130a1a 0x33418c81b90475 0x7dc00780d302aa) (w 0x21e03487f480f3 0x51c6e381a7175d 0xa346b68aaf06e6 0x16fc6b6837701e2)) (q (w 0x4c41b40918046 0x1adc25b86d68127 0x2540488c1a812b 0x24c2fd89fd0852) (w 0x57403185690b2e 0x8c5e485bf038e 0x322c30c81b28123 0x25635380df0a1a))) (q (q (w 0x17ec474804f0b2d 0x15a404a88050fe6 0x71c04880630abe 0x4c0118bc90b7e) (w 0x8c2c9404f810e 0x32c406c8c1a80c7 0x18c2b4801b1f2a 0x9c02780231792)) (q (w 0x2641788350012 0x20ea013cb3f00f1 0x399a004c8330012 0x5fc0a984cf1b6a) (w 0x189c68484f5150e 0x56c07f819f122e 0x13c0248138809f 0x56c2808627001e))))) (q (q (q (q (w 0xefa024c0ff033e 0x332027c0ff0a52 0x67c0d5800f037e 0x1ac0f5813880c7) (w 0x45c09d805280f3 0x20f2029c0f10d4e 0x12641880090092 0x3cc0dc80790475)) (q (w 0x6fc00780d1017e 0x3b40eb8181014e 0x2ae40b64079901e 0x2f7c3b287571072) (w 0x15a419f832b0bfe 0x287c41b855f0ac6 0x4c0bc85931396 0x14e0298079105a))) (q (q (w 0x20c203cc1bf001d 0x24045804900a6 0x1c0454049906a 0x4c024800900a7) (w 0x188c5ab4049906a 0x22c00440878c3e 0xa240cb88c48123 0x19e35b86d700ce)) (q (w 0x9f423d80871ca1 0x5cc5f981d11302 0x13c0e1813906e6 0xac3d381830c4e) (w 0x582027c013106e 0x20e42948e4f02d6 0x20f401587a7009e 0x1e9c41b815d00ce)))) (q (q (q (w 0x24009802b0746 0x20b2024c0490122 0x35c074404f80de 0x24024804e80cf) (w 0x4c0294049906a 0x1dac7f280e280a7 0x148458e8bb50b6a 0x65c4628939026a)) (q (w 0x272c66286d30512 0x20d2043ccb30d6e 0x20cc024800900a6 0x5d2004c50b1076) (w 0x2441940498226 0x3ebc60a883c8013 0x14e00988af10fe 0x65426d83f7001d))) (q (q (w 0x40c776856d0212 0x2c00440918a2e 0x2e9c1bd809c812b 0x254004856709be) (w 0x30540044095907a 0x3140b681b4812f 0x159c4418dcd118a 0x25c00985d30012)) (q (w 0x14e0048053012a 0x49c11d80f30325 0x22d403f81ed040e 0x2560048053000a) (w 0x137c5d38e49111d 0x25440440978012 0x20f40298097000a 0x522029c0090942))))))) (q (q (q (q (q (q (w 0x960f68207004a 0x14e02980550011 0x128426f89e1071d 0x2564f0888280ab) (w 0x14c04a808500a9 0x8c54b40538012 0x254c26f808900ab 0x20ec41e84a109be)) (q (w 0x138a04ac0530012 0x3c40a481e9052a 0x3d343d282ea812f 0x328430f844d20c2) (w 0x159c2fa85ab118a 0x15443740998d6e 0x9202ac0130132 0x25e04b887100fe))) (q (q (w 0x3c40f881231be5 0x39c04b88151042 0x159c66986cf01da 0x159c2d485e4812f) (w 0x1543fa8097105a 0x82c4d7819080ab 0x12845d3891101da 0x1543fe886709be)) (q (w 0x7a458582f880ab 0x5641b040978ace 0x5240be831505f2 0x4844d780970476) (w 0x3b4073820b03e6 0x1284448409781e2 0x1544398809012e 0x14e0298009012a)))) (q (q (q (w 0x14c4178a0f0011 0x455c004405399a2 0x2c41e405380a6 0x128441880558012) (w 0x59c06540958012 0x32ac53e4097960e 0x2647b9884b14e2 0x159c43787fb1242)) (q (w 0x305407684b90d6e 0x23a04cc01301a2 0x1adc83089cd153e 0x264359408f8ace) (w 0x159c60a808f0046 0x6d204cc83b0012 0x23140628ca104da 0x2402985670132))) (q (q (w 0x23c0044099812a 0x2644178185011f 0x2e7a04cc09500a6 0x137c60a808f0046) (w 0x25404c8ba70012 0x14e029800909be 0x14a047c1210399 0x14e004915719a2)) (q (w 0xe8c404806f0431 0xa6441140958056 0x21404580528133 0x13c02ac0550012) (w 0x72c04c409b80a6 0x15404a809b10e6 0x224202ac00900a6 0x15400484a10106))))) (q (q (q (q (w 0x214027883a80ab 0x14c00480550116 0x2e22004c835219e 0x6b463a865d094e) (w 0xfc2027c717027e 0x3ec2548e6b09d2 0x1b421840539eea 0x125c05c8d4080ab)) (q (w 0x1b600982170a0a 0x155c2bb8e7b0315 0x39ea042c22500da 0x1240c681b71f4a) (w 0x2407586ef01be 0x43403c40498d4e 0x1fc02083fb009a 0x142401084970ada))) (q (q (w 0x13600482e50083 0x134508809f00a9 0x20f43fa80090a12 0x105414b85a6809b) (w 0x27c73d84310926 0xc42848a111072 0x1fd41bd80090a12 0xc6419883d009a)) (q (w 0xc43fa80491059 0x102018c83d1066 0xce00482e50066 0x20cc01980691059) (w 0x440178f228067 0x74c10a8211139e 0xb4067842f050a 0x24c2fd803106f6)))) (q (q (q (w 0x157c2e986168023 0xbfc1b988c5019e 0x44c2df800101be 0x142407880230d4e) (w 0x1424008882d0012 0x20cc01980310012 0x1ec3fa40118fea 0x4604680111066)) (q (w 0x1fd2016c0c302ad 0x1b441e40118022 0x15cc02a883c805f 0xbe004802f0aee) (w 0x242c58cb31201 0x24c5b988c508be 0xbc004804b06f6 0xbc00d882c805f))) (q (q (w 0x12c00440318022 0x6fc07a80cc8067 0x19c03b800f0aae 0x10408a80b08083) (w 0x1414377880f00ce 0x190441681170012 0xbc01883a30066 0x12613e85388083)) (q (w 0x1d5456b86770635 0x12e2828d6107f2 0x1d5c02580491071 0x8c39c85bf1866) (w 0x3dcc0048033105a 0x24c00880410d6e 0x1f4017c031005e 0x1b4450f40318012)))))) (q (q (q (q (q (w 0x2424b882f0a52 0x1cb40c788388083 0x301c26084a30792 0x162c0438289097a) (w 0x1adc00484970a0a 0xc40198041187a 0xc6049802f0022 0x20bc80085290029)) (q (w 0x4c2828497010a 0x37a41fc8080802b 0x125c41785291a3a 0x12e400486ef0a0a) (w 0xcc25c80150026 0x24c00480310bf6 0x20ba008c02f0022 0x5c0044015805e))) (q (q (w 0x464198011002a 0xec402882830dc9 0xbfc07b80230252 0x1a940f882fb06e6) (w 0x4441d401581e2 0x440cc80088023 0x37c01340119066 0xac08b86a70002)) (q (w 0x20c407682508003 0x5e00880090942 0xebc0b9817b1641 0x20f428980e7066e) (w 0xdec5398831101e 0x9e00880090942 0x140f987891079 0x1284013882d1062)))) (q (q (q (w 0x5e3fa80170022 0x5c013c08d0fe9 0x176c5e7402f9076 0x23841bd8efb085e) (w 0x4354049882d0063 0x4441780830022 0x176c1b482f68067 0xdec75482f3179e)) (q (w 0x10626f80890202 0x24c00881010061 0x4400d80408063 0x80c09f865c8083) (w 0x24f47568753094e 0x16ac021829b04f6 0x8c00a87391072 0x3dcc01883a30066))) (q (q (w 0x10404980110d6e 0x162c055883c8083 0x37f45dc404989be 0x20b4049816d127a) (w 0x16ac021827b089a 0x4404990a70d6e 0x13608d83be8097 0x199c028837303da)) (q (w 0x20b429488391ce2 0xcc00890d50096 0xdcc316804c8097 0x28e430e8b731072) (w 0x14a4016804b0bea 0x1b3c04986ef0066 0x1c4004402d8026 0x124020802d0097))))) (q (q (q (q (w 0xbc00880090082 0x20c008402d9076 0x3ab4101804e805f 0x17ec2d5804304f6) (w 0x1d4c00886b70126 0x30cc51740418eae 0x1d4c3c8804100a6 0x1ce40088f750eb2)) (q (w 0x1adc7b980230b7e 0xe8c01980310126 0x5e016802f002e 0x5c00880490011) (w 0x84c1e78b60805f 0x1d5c3c38717035a 0x5c01340318eb2 0x66c2888588804f))) (q (q (w 0x39c402f87df093a 0x2436784df0dde 0x44019882d0026 0xbc01388310096) (w 0xb400884a1002e 0x23c05d40119076 0x2bbc00440178026 0x1b542b640098022)) (q (w 0x144424b81cf0392 0x6fc09640118026 0xb603f828a804f 0xbe40080371019) (w 0xce0048f6b1ca1 0x24419815f1179 0x20f40058009069a 0xbe004802e8017)))) (q (q (q (w 0xde004800b00c1 0x1bf421881770805 0x83c1068f4703c6 0x16c41d1869f01d6) (w 0x2400988bd0ba6 0x2c01f84e7006e 0xd3201bc009107a 0x241da40418012)) (q (w 0x12e020883a8093 0x2d41358b9509b5 0x136288854701a2 0x20fa024c74f0091) (w 0xfdc0a7404f8012 0x2442b6842102ce 0x1fc42584310906 0x3b428b8a71005a))) (q (q (w 0x34947ac402d81a2 0x32b45df847b0b26 0x1462fa85ab0ed2 0x128401f802d0fe9) (w 0x142016c0090096 0x41c28b801d030e 0x7625080bd0fe6 0x20d43fa86cf0021)) (q (w 0xfc01b802d003a 0x24049804b0942 0xd441a401d905a 0x240ae905d01a2) (w 0xb4828880e805b 0xfc00e882d0202 0x20ec004804b0942 0x22844d782c4803b)))))))) (q (q (q (q (q (q (w 0x16c07380590242 0xb600480f101da 0xb400680010089 0x600483a3005e) (w 0x6ac00781331529 0x26bc18181a4801f 0x3b402c87f501ce 0xec016c00901e2)) (q (w 0x2400e83a30002 0x3c41cd83128003 0x3b400740358d42 0x290c17f400f8d42) (w 0xd40a4800f03de 0xe8c02c804f0d42 0x8c07885d30b62 0x60098001003a))) (q (q (w 0x24000801f007d 0x6e4096810a8003 0xbfc17d803d12e6 0x1640a4800f03de) (w 0xd435080f101da 0x6000883a801f 0x37ec85e896102d1 0x8e0008838803b)) (q (w 0x12c4050821b0039 0x3b4012844b0c4e 0x8e407800d0046 0x201c05e80031069) (w 0x1441e80230002 0x140084003801a 0x4405e88348023 0x1441e80230006)))) (q (q (q (w 0xe0278041001a 0x157c747834909d9 0x20e4008c1010596 0xc020804f0002) (w 0x32001c83b105a 0x8e00488b9005a 0x26bc039802703ed 0x7c47c78df30fea)) (q (w 0x8e00480f10046 0x16c445c800f0019 0x8c00a80130012 0x3600183a30002) (w 0x3445e81b11169 0x433c00480010006 0x81c4654001905e 0x7f403183bf00d6))) (q (q (w 0xfc02780010a52 0x12e406040018012 0x68678001009e 0x2c41e86950cfd) (w 0x41643ff4003809e 0x122005c009007e 0x2712006c37906ea 0x35b407b87e70312)) (q (w 0x7645d2800d05e6 0x3600085fb0b56 0x44940fc8271098d 0x341ae90bd07ea) (w 0x10c422884830c5e 0x227428b884b14e2 0x34436780ed00ae 0x24000801302a2))))) (q (q (q (q (w 0xbcc7af827e801b 0x3e000800903b2 0x145c0688b150279 0xc200ac15d2022) (w 0xde41ba86550086 0x5407b82f305e2 0x3a1c5d2882f0032 0x42fb81db03b2)) (q (w 0x2c049800d1076 0x20bc00c8000802b 0x20e458a8db08033 0x3b442584310906) (w 0x6428b8a7101a2 0x5a00cc0010bf6 0x10c436f8d490cf2 0x22d44258a710d3a))) (q (q (w 0x3400a801911f2 0x2c068809301da 0x2022006c7f50002 0x2f44074015805e) (w 0xc0068835105e 0x22c41a804f0016 0x23e40ef4003905a 0x13c001800d8d52)) (q (w 0x58c2578dbe8007 0x5c01481310a2e 0xac07381bb034a 0x435080f101da) (w 0x145c04b4015802a 0x39c07680170033 0x7cc05e880f0002 0xa8c0d0402381e2)))) (q (q (q (w 0x244400cc12f0032 0x20d4002883d0046 0xac00b81f3002a 0x13c00580e701da) (w 0x56000800301e2 0x5c00a88f90031 0x3b401580e703e6 0x4005800301e2)) (q (w 0xe027800d0fea 0x72421884dd1945 0x162c073890d039e 0xe009804f0006) (w 0x2d429a867b002d 0x428880ed01a2 0x2c00187f4801b 0x482e80068007))) (q (q (w 0x2e94007400b8026 0x1c4c38d85d5106e 0x44679883903b2 0x400381010016) (w 0x42b4000400b8026 0x13c005882c801f 0x20ea005c8350006 0x2c008c04f0d06)) (q (w 0xdcc1048f1e8017 0x61407881d11f6a 0x1f4a00ac00101ee 0x32b400a80330f3a) (w 0x1c41b85fb030a 0x7200ac0130002 0x1d46fd867707fa 0x84200bc0091072)))))) (q (q (q (q (w 0x68c760871721e6 0x43c09580c700ba 0x18a400b81d103ea 0x1f7c24d80151072) (w 0x3b441b85fb001e 0x3440c28f7501e2 0xc00380fb009e 0x61409280130002)) (q (w 0x6c00140078006 0x1c407400f8016 0x20bc005800f017a 0x4441a800b00de) (w 0x2e46d8874800f 0x1d2007c8db1029 0x441688370bda 0x18c40fd80130012))) (q (q (w 0x403c2ba85b10c3a 0x2adc1d7828306e6 0x14005800f066e 0x2cc0b9804701da) (w 0x20ec0098001001a 0x1c02780030d06 0x20bc0cd87de800b 0x5cc26c812900be)) (q (w 0x1400080210166 0x6003804f0006 0x192c12a8257018d 0x3fe466482a70c5e) (w 0x3b41358b7d1cfa 0xe2002c49701e2 0x2e00983d31bee 0x1940058ae908b5)))) (q (w 0x1340ce80050356 0x3c4001811f0166 0x1c02780010d42 0x1c00080710746) (w 0xe25c80019062 0x22f40008009003d 0xc86780c10012 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  intro h10 h15 h28 h36 h44 h46 h58 h59 h64 h79 h92 h116 h120 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753630 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3930,(R u1 Z3 1),(R u1 Z3 1)⟩,Z989,Z1809,Z2771⟩,⟨⟨Z188,Z4072,Z188,Z188⟩,Z1180,(R u100 Z2042 100),(R u121 Z2974 121)⟩,⟨Z522,(R Z1392 u92 92),(R u100 Z2251 100),(R Z3259 u128 128)⟩,⟨Z794,Z1571,(R Z2430 u79 79),Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3954,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1036 u92 92),(R (R u100 Z1870 100) u116 116),Z2824⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4132,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u120 Z1221 120),(R u57 Z2067 57),(R u121 Z3038 121)⟩,⟨Z570,Z1501,(R u37 Z2287 37),Z3352⟩,⟨(R Z827 u79 79),(R Z1605 u79 79),(R Z2484 u128 128),Z3691⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4018,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1078 21),(R u101 Z1933 101),(R u120 Z2895 120)⟩,⟨(R (R Z429 u10 10) u137 137),(R u121 Z1268 121),(R (R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨(R Z615 u92 92),Z1521,Z2365,Z3496⟩,⟨Z924,(R (R Z1655 u92 92) u128 128),(R (R Z2565 u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4047,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1131 21),(R u37 Z1974 37),(R u121 Z2931 121)⟩,⟨Z498,Z1339,Z2181,Z3204⟩,⟨(R (R (R Z693 u10 10) u46 46) u142 142),Z1543,Z2383,Z3550⟩,⟨Z956,Z1756,(R (R Z2618 u59 59) u179 179),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3937,(R u65 Z19 65),(R u65 Z19 65)⟩,Z995,(R u100 Z1846 100),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z284,Z4114,Z284,Z284⟩,Z1190,Z2046,(R u121 Z2978 121)⟩,⟨(R Z538 u15 15),(R u21 Z1452 21),Z2256,Z3263⟩,⟨Z814,(R Z1577 u15 15),(R Z2434 u79 79),Z3642⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3963 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1040 u92 92) u116 116),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2837 120)⟩,⟨⟨Z395,Z4139,Z395,Z395⟩,Z1225,(R u57 Z2080 57),Z3052⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1507,(R u101 Z2310 101),Z3382⟩,⟨Z897,Z1614,Z2488,Z3697⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4025,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨(R u65 Z441 65),(R u121 Z1280 121),Z2150,(R u121 Z3144 121)⟩,⟨(R (R Z640 u5 5) u15 15),Z1527,Z2369,Z3503⟩,⟨Z929,Z1712,(R Z2589 u116 116),Z3818⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4054,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1142 21),(R u101 Z1987 101),(R u121 Z2935 121)⟩,⟨Z502,Z1355,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3208 u128 128)⟩,⟨Z718,Z1547,Z2390,Z3599⟩,⟨Z967,Z1765,(R Z2641 u116 116),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3943,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1011 u28 28) u148 148),(R u100 Z1853 100),(R u120 Z2793 120)⟩,⟨⟨Z293,Z4121,Z293,Z293⟩,(R Z1206 u56 56),(R u100 Z2050 100),(R u121 Z2982 121)⟩,⟨Z547,(R u85 Z1475 85),(R u100 Z2260 100),Z3321⟩,⟨Z818,Z1583,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3970 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1050 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2841 120)⟩,⟨⟨Z402,Z4146,Z402,Z402⟩,Z1235,(R u121 Z2100 121),(R (R (R Z3103 u92 92) u116 116) u128 128)⟩,⟨Z596,Z1513,(R u101 Z2317 101),Z3428⟩,⟨Z901,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3750⟩⟩,⟨⟨⟨Z141,Z4033,Z141,Z141⟩,(R u85 Z1107 85),Z1958,(R u57 Z2923 57)⟩,⟨Z486,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2163,Z3167⟩,⟨Z651,Z1533,Z2373,Z3519⟩,⟨Z936,(R (R Z1735 u33 33) u36 36),(R Z2593 u116 116),Z3824⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4058,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1156 85),(R u101 Z1998 101),(R u121 Z2939 121)⟩,⟨Z506,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2215,Z3227⟩,⟨Z723,Z1552,(R Z2408 u15 15),Z3604⟩,⟨Z971,(R (R Z1788 u33 33) u36 36),(R Z2645 u116 116),Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3950,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z1016,(R u100 Z1866 100),Z2797⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4125,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u120 Z1217 120),(R u100 Z2055 100),(R u121 Z3028 121)⟩,⟨(R Z559 u79 79),(R u85 Z1487 85),(R u100 Z2266 100),Z3326⟩,⟨Z822,Z1592,Z2465,Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3974 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),(R u37 Z1909 37),Z2852⟩,⟨⟨Z406,Z4153,Z406,Z406⟩,(R u57 Z1248 57),Z2117,(R u57 Z3111 57)⟩,⟨Z604,Z1517,Z2358,Z3446⟩,⟨Z920,Z1640,Z2553,Z3756⟩⟩,⟨⟨⟨Z152,Z4040,Z152,Z152⟩,(R u85 Z1112 85),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨Z492,(R Z1335 u92 92),Z2167,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R Z668 u69 69) u79 79),Z1539,Z2377,Z3525⟩,⟨Z945,(R u100 Z1752 100),Z2610,Z3868⟩⟩,⟨⟨⟨Z184,Z4068,Z184,Z184⟩,(R u85 Z1167 85),Z2020,(R u121 Z2943 121)⟩,⟨Z515,(R Z1388 u92 92),Z2220,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z790,Z1558,Z2414,Z3611⟩,⟨(R Z983 u81 81),(R u100 Z1799 100),Z2656,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3931,(R u1 Z5 1),(R u1 Z5 1)⟩,Z990,Z1811,Z2773⟩,⟨⟨Z262,Z4076,Z262,Z262⟩,Z1182,(R u120 (R u100 Z2043 100) 120),(R u121 Z2975 121)⟩,⟨Z528,Z1393,Z2253,(R Z3260 u128 128)⟩,⟨Z795,(R Z1574 u15 15),(R Z2431 u79 79),Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3958,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1037 u92 92) u116 116),(R u37 Z1873 37),(R (R Z2827 u53 53) u56 56)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4133,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1222,(R u57 Z2070 57),(R u121 Z3039 121)⟩,⟨(R (R (R Z586 u10 10) u28 28) u140 140),Z1503,(R u37 Z2291 37),Z3357⟩,⟨Z883,Z1606,(R Z2485 u128 128),Z3692⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4019,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1080 21),(R u101 Z1934 101),(R u120 Z2901 120)⟩,⟨(R u65 Z434 65),(R u121 Z1271 121),Z2144,(R u121 Z3137 121)⟩,⟨(R Z616 u92 92),Z1524,Z2366,Z3498⟩,⟨Z925,(R Z1656 u128 128),(R (R Z2567 u58 58) u178 178),Z3811⟩⟩,⟨⟨⟨Z172,Z4048,Z172,Z172⟩,(R u21 Z1133 21),(R Z1983 u167 167),(R u121 Z2932 121)⟩,⟨Z499,(R Z1340 u92 92),Z2183,(R Z3205 u128 128)⟩,⟨Z701,Z1544,Z2385,Z3551⟩,⟨(R Z957 u17 17),Z1757,(R (R Z2619 u59 59) u179 179),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3938,(R u65 Z21 65),(R u65 Z21 65)⟩,Z996,(R u100 Z1848 100),(R u120 Z2790 120)⟩,⟨⟨Z285,Z4115,Z285,Z285⟩,Z1193,(R u120 Z2047 120),(R u121 Z2979 121)⟩,⟨Z541,(R u21 Z1456 21),(R u100 Z2257 100),Z3317⟩,⟨Z815,(R Z1578 u15 15),Z2435,Z3644⟩⟩,⟨⟨⟨Z87,(R (R Z3964 u15 15) u79 79),Z87,Z87⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1889 101),(R u120 Z2838 120)⟩,⟨⟨Z396,Z4140,Z396,Z396⟩,(R u120 Z1226 120),(R Z2086 u33 33),(R (R (R Z3100 u92 92) u116 116) u128 128)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1510,(R u101 Z2311 101),Z3424⟩,⟨Z898,Z1620,(R u57 Z2490 57),Z3701⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4026,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1103 85),(R u101 Z1939 101),(R (R u120 Z2909 120) u128 128)⟩,⟨(R u65 Z443 65),Z1288,Z2156,(R u121 Z3150 121)⟩,⟨(R (R Z642 u5 5) u15 15),Z1529,Z2370,Z3505⟩,⟨(R Z930 u81 81),Z1729,(R Z2590 u116 116),Z3820⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4055,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1143 21),(R u101 Z1995 101),(R u121 Z2936 121)⟩,⟨Z503,Z1358,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3209⟩,⟨Z719,Z1549,Z2394,Z3601⟩,⟨Z968,Z1782,(R Z2642 u116 116),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3944,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1013 u28 28) u148 148),(R u100 Z1859 100),(R u120 Z2794 120)⟩,⟨⟨(R Z295 u69 69),Z4122,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1213,(R u120 Z2051 120),Z2998⟩,⟨Z548,(R u85 Z1478 85),Z2262,Z3322⟩,⟨Z819,Z1584,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3971 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1905,(R u120 Z2842 120)⟩,⟨⟨Z403,Z4147,Z403,Z403⟩,(R u57 Z1239 57),(R u121 Z2102 121),(R (R (R Z3104 u92 92) u116 116) u128 128)⟩,⟨Z598,Z1514,(R u101 Z2322 101),Z3430⟩,⟨Z903,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2541,Z3752⟩⟩,⟨⟨⟨Z146,Z4034,Z146,Z146⟩,(R u85 Z1108 85),(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨Z488,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2164,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z654,Z1536,Z2374,Z3521⟩,⟨Z941,(R u100 Z1749 100),Z2594,Z3825⟩⟩,⟨⟨⟨Z181,Z4062,Z181,Z181⟩,(R u85 Z1157 85),(R u101 Z1999 101),(R u121 Z2940 121)⟩,⟨Z507,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2217,Z3231⟩,⟨Z777,Z1553,Z2409,Z3606⟩,⟨Z972,(R u100 Z1796 100),Z2646,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3951,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1018,(R (R u100 Z1867 100) u116 116),(R Z2804 u117 117)⟩,⟨⟨Z332,Z4126,Z332,Z332⟩,(R u120 Z1218 120),(R u120 (R u100 Z2056 100) 120),(R u121 Z3029 121)⟩,⟨(R Z560 u79 79),(R u85 Z1488 85),(R u100 Z2267 100),Z3327⟩,⟨Z823,Z1597,Z2470,Z3670⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3978 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1911 37),(R Z2858 u117 117)⟩,⟨⟨(R u1 Z417 1),Z4165,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1251 57),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R Z612 u92 92),Z1518,Z2359,Z3488⟩,⟨Z921,Z1646,Z2560,Z3767⟩⟩,⟨⟨⟨Z153,Z4041,Z153,Z153⟩,Z1128,(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨Z495,(R Z1336 u92 92),Z2168,Z3193⟩,⟨(R (R Z670 u69 69) u79 79),Z1540,Z2379,Z3545⟩,⟨Z946,(R u100 Z1753 100),Z2613,Z3895⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4069,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1168 85),Z2026,(R u121 Z2944 121)⟩,⟨Z516,(R Z1389 u92 92),Z2221,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z791,Z1560,Z2416,Z3612⟩,⟨(R Z984 u81 81),(R u100 Z1800 100),Z2662,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3932,(R u1 Z9 1),(R u1 Z9 1)⟩,Z992,(R Z1817 u97 97),(R (R Z2775 u53 53) u56 56)⟩,⟨⟨(R Z270 u5 5),Z4077,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1187,(R u100 Z2044 100),(R u121 Z2976 121)⟩,⟨Z532,Z1447,(R u100 Z2254 100),(R Z3261 u128 128)⟩,⟨Z796,Z1575,(R Z2432 u79 79),Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3959,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1038 u116 116),(R u37 Z1875 37),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z353,Z4134,Z353,Z353⟩,(R u120 Z1223 120),(R u57 Z2074 57),(R u121 Z3040 121)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1504,(R (R Z2299 u46 46) u173 173),Z3373⟩,⟨Z894,Z1608,(R Z2486 u128 128),Z3694⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),(R u101 Z1936 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨(R u65 Z437 65),(R u121 Z1274 121),Z2147,(R u121 Z3138 121)⟩,⟨(R Z617 u92 92),Z1525,Z2367,Z3500⟩,⟨Z926,(R (R Z1657 u92 92) u128 128),Z2574,Z3816⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4049,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1140 21),(R u101 Z1985 101),(R u121 Z2933 121)⟩,⟨Z500,Z1341,Z2188,(R Z3206 u128 128)⟩,⟨Z710,Z1545,Z2387,Z3557⟩,⟨(R Z959 u17 17),Z1758,Z2632,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3939,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,(R u100 Z1849 100),(R u120 Z2791 120)⟩,⟨⟨Z287,Z4116,Z287,Z287⟩,Z1199,(R u100 Z2048 100),(R u121 Z2980 121)⟩,⟨Z542,(R u21 Z1462 21),(R u100 Z2258 100),Z3318⟩,⟨Z816,(R Z1579 u15 15),Z2444,Z3645⟩⟩,⟨⟨⟨Z88,(R (R Z3965 u15 15) u79 79),Z88,Z88⟩,(R u21 Z1044 21),(R u101 Z1891 101),(R u120 Z2839 120)⟩,⟨⟨Z400,Z4141,Z400,Z400⟩,(R u120 Z1227 120),(R u121 Z2093 121),(R (R Z3101 u92 92) u128 128)⟩,⟨Z592,Z1511,(R u101 Z2313 101),Z3425⟩,⟨Z899,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3703⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4027,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨(R u65 Z447 65),Z1293,Z2160,(R Z3155 u117 117)⟩,⟨(R (R Z644 u5 5) u15 15),Z1530,Z2371,Z3506⟩,⟨(R Z932 u81 81),Z1732,(R Z2591 u116 116),Z3821⟩⟩,⟨⟨⟨Z178,Z4056,Z178,Z178⟩,(R u21 Z1144 21),(R u101 Z1996 101),(R u121 Z2937 121)⟩,⟨Z504,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3210 u128 128)⟩,⟨Z720,Z1550,Z2399,Z3602⟩,⟨Z969,Z1785,(R Z2643 u116 116),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3945,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1014 u28 28) u148 148),(R u100 Z1862 100),(R u120 Z2795 120)⟩,⟨⟨(R Z297 u69 69),Z4123,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u120 Z1215 120),Z2052,(R u121 Z3026 121)⟩,⟨Z554,(R u85 Z1481 85),(R u100 Z2263 100),Z3323⟩,⟨Z820,Z1586,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3972 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),(R u37 Z1906 37),Z2849⟩,⟨⟨Z404,Z4151,Z404,Z404⟩,(R u57 Z1242 57),(R u121 Z2106 121),Z3105⟩,⟨Z600,Z1515,Z2325,Z3443⟩,⟨(R Z906 u17 17),Z1634,Z2547,Z3753⟩⟩,⟨⟨⟨Z147,Z4035,Z147,Z147⟩,(R u85 Z1109 85),(R u37 Z1960 37),(R u57 Z2925 57)⟩,⟨Z489,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2165,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z665 u69 69) u79 79),Z1537,Z2375,Z3522⟩,⟨Z943,(R u100 Z1750 100),Z2606,Z3854⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4063,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1159 85),Z2009,(R u121 Z2941 121)⟩,⟨Z510,Z1381,Z2218,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z788,Z1554,Z2411,Z3608⟩,⟨Z980,(R u100 Z1797 100),Z2649,(R (R Z3919 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3952,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1021,(R (R u100 Z1868 100) u116 116),Z2806⟩,⟨⟨Z333,Z4130,Z333,Z333⟩,Z1219,(R u120 Z2057 120),(R u121 Z3036 121)⟩,⟨(R Z564 u79 79),Z1496,Z2268,Z3328⟩,⟨(R Z824 u79 79),(R Z1600 u79 79),Z2474,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3979 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,(R (R Z1931 u46 46) u166 166),(R u120 Z2888 120)⟩,⟨⟨(R u1 Z420 1),Z4166,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1256 u17 17),(R (R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨Z613,Z1519,Z2361,Z3491⟩,⟨Z922,(R Z1653 u92 92),(R (R Z2562 u58 58) u178 178),Z3769⟩⟩,⟨⟨⟨Z155,Z4042,Z155,Z155⟩,Z1129,(R u37 Z1971 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z496,(R Z1337 u92 92),Z2169,Z3194⟩,⟨Z671,Z1541,Z2380,Z3546⟩,⟨Z953,(R u100 Z1754 100),(R (R Z2615 u59 59) u179 179),Z3896⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4070,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1169 85),(R (R Z2034 u36 36) u56 56),(R u121 Z2945 121)⟩,⟨Z520,(R Z1390 u92 92),Z2222,Z3257⟩,⟨Z792,Z1562,Z2420,Z3613⟩,⟨(R Z985 u81 81),(R u100 Z1801 100),Z2753,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3933,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z993,(R u100 Z1845 100),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R Z271 u5 5),Z4078,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1188,(R u120 Z2045 120),(R u121 Z2977 121)⟩,⟨(R Z534 u15 15),(R u21 Z1449 21),Z2255,(R Z3262 u128 128)⟩,⟨Z797,(R Z1576 u15 15),(R Z2433 u79 79),Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3960,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1039 u92 92) u116 116),(R u37 Z1879 37),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z372,Z4138,Z372,Z372⟩,(R u120 Z1224 120),(R u57 Z2076 57),(R u121 Z3041 121)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1506,(R u101 Z2304 101),Z3380⟩,⟨Z896,Z1609,(R Z2487 u128 128),Z3696⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨(R u65 Z440 65),(R u121 Z1277 121),Z2148,(R u121 Z3143 121)⟩,⟨(R (R Z639 u5 5) u15 15),Z1526,Z2368,Z3501⟩,⟨Z927,(R (R Z1658 u92 92) u128 128),(R Z2588 u116 116),Z3817⟩⟩,⟨⟨⟨Z175,Z4050,Z175,Z175⟩,(R u21 Z1141 21),(R u101 Z1986 101),(R u121 Z2934 121)⟩,⟨Z501,Z1353,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3207 u128 128)⟩,⟨Z713,Z1546,Z2388,Z3598⟩,⟨(R Z962 u17 17),(R Z1763 u97 97),Z2639,Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3940 u15 15) u79 79),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z1010 u28 28) u148 148),(R u100 Z1851 100),(R u120 Z2792 120)⟩,⟨⟨Z288,Z4117,Z288,Z288⟩,(R Z1205 u56 56),(R u120 (R u100 Z2049 100) 120),(R u121 Z2981 121)⟩,⟨Z546,(R Z1470 u157 157),Z2259,Z3319⟩,⟨Z817,Z1580,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3649⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3966 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1046 21),(R u101 Z1895 101),(R u120 Z2840 120)⟩,⟨⟨Z401,Z4145,Z401,Z401⟩,(R u120 Z1228 120),(R u121 Z2096 121),(R (R Z3102 u92 92) u116 116)⟩,⟨Z595,Z1512,(R u101 Z2316 101),Z3427⟩,⟨Z900,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3704⟩⟩,⟨⟨⟨Z139,Z4032,Z139,Z139⟩,(R u85 Z1106 85),Z1957,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨Z455,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2161,Z3158⟩,⟨Z650,Z1532,Z2372,Z3517⟩,⟨(R Z934 u81 81),(R (R Z1734 u33 33) u36 36),Z2592,Z3823⟩⟩,⟨⟨⟨Z179,Z4057,Z179,Z179⟩,(R Z1154 u151 151),(R u101 Z1997 101),(R u121 Z2938 121)⟩,⟨Z505,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2214,Z3211⟩,⟨Z721,Z1551,(R Z2404 u15 15),Z3603⟩,⟨Z970,(R (R Z1787 u33 33) u36 36),(R Z2644 u116 116),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3946,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1015 u28 28) u148 148),(R (R u100 Z1865 100) u116 116),Z2796⟩,⟨⟨(R Z298 u69 69),Z4124,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1216,(R u120 (R u100 Z2054 100) 120),(R u121 Z3027 121)⟩,⟨Z558,(R u85 Z1482 85),(R u100 Z2264 100),Z3325⟩,⟨Z821,Z1588,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3665⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3973 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),(R u37 Z1908 37),Z2850⟩,⟨⟨Z405,Z4152,Z405,Z405⟩,(R u57 Z1245 57),(R u121 Z2109 121),(R u57 Z3106 57)⟩,⟨Z602,Z1516,Z2356,Z3445⟩,⟨(R Z908 u17 17),Z1635,Z2548,Z3755⟩⟩,⟨⟨⟨Z149,Z4039,Z149,Z149⟩,(R u85 Z1111 85),(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨Z491,Z1331,Z2166,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R (R Z666 u69 69) u79 79),Z1538,Z2376,Z3524⟩,⟨Z944,(R u100 Z1751 100),Z2607,Z3866⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4064,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1166 85),Z2011,(R u121 Z2942 121)⟩,⟨Z512,Z1384,Z2219,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z789,Z1557,Z2413,Z3610⟩,⟨Z982,(R u100 Z1798 100),Z2651,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3953,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1027,(R (R u100 Z1869 100) u116 116),Z2823⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4131,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,Z1220,Z2064,(R u121 Z3037 121)⟩,⟨Z565,Z1500,(R u100 Z2269 100),Z3351⟩,⟨(R Z825 u79 79),(R Z1603 u79 79),(R Z2482 u128 128),Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3980 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1077 21),(R u101 Z1932 101),(R u120 Z2889 120)⟩,⟨⟨(R u1 Z421 1),Z4167,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1265 121),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨(R Z614 u92 92),Z1520,Z2362,Z3495⟩,⟨Z923,(R (R Z1654 u92 92) u128 128),(R (R Z2563 u58 58) u178 178),Z3774⟩⟩,⟨⟨⟨Z158,Z4043,Z158,Z158⟩,(R u21 Z1130 21),(R u37 Z1972 37),(R u121 Z2930 121)⟩,⟨Z497,(R Z1338 u92 92),Z2170,Z3202⟩,⟨Z674,Z1542,Z2382,Z3547⟩,⟨Z954,Z1755,(R (R Z2616 u59 59) u179 179),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4071,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1170 85),(R (R Z2036 u36 36) u56 56),(R u121 Z2973 121)⟩,⟨Z521,(R Z1391 u92 92),Z2250,(R Z3258 u128 128)⟩,⟨Z793,Z1566,Z2425,Z3632⟩,⟨(R Z988 u81 81),Z1808,Z2770,Z3929⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
