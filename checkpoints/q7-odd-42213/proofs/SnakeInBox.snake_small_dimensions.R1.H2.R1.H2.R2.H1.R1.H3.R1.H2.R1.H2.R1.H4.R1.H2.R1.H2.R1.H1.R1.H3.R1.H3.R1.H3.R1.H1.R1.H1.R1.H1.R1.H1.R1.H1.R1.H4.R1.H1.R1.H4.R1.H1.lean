import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2720617 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85771570872336) (lf 155653) (lf 155653)) (lf 303139) (lf 14027382981) (lf 69826572574767)) (node (node (lf 92919001391241) (lf 123158187999296) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 14027448465) (lf 8523833435)) (node (lf 117108257235091) (lf 1098981675319574692) (lf 14967087323) (lf 3375385)) (node (lf 3959660571) (lf 69823216672815) (lf 1585320401457348688) (lf 3211601))) (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 6241787981) (lf 1657386792661942320)) (node (node (lf 918828891648401540) (lf 131955623329876) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452239) (lf 6107619411) (lf 1720444884026638398)) (node (lf 7822230220957683957892) (lf 1107989974220062870) (lf 6510321741) (lf 3227941)) (node (lf 88521223397525) (lf 11806208975238779502624) (lf 59930162274341) (lf 3178845))) (node (node (node (lf 13221798021) (lf 2031779) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 15906480269) (lf 2007251)) (node (node (lf 7674638256168252833928) (lf 16644882534) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 1531274456545656852) (lf 141304358772929)) (node (lf 5838921751) (lf 4094124061) (lf 1008927826794610844) (lf 3359031)) (node (lf 2214830105) (lf 811075) (lf 9076870067985174806694) (lf 3408231))) (node (node (node (lf 13355901063) (lf 17047027838) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 13893165199) (lf 16443547829)) (node (lf 46731190509587) (lf 12550840499) (lf 122609976631447) (lf 3416479)) (node (lf 10330320810210796666888) (lf 103915996946589) (lf 8523604055) (lf 3178821)) (node (lf 35736342700049) (lf 117111747289221) (lf 1925347) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 85772107743256) (lf 1204357) (lf 1204357)) (lf 1368227) (lf 745549) (lf 140203907735727)) (node (node (lf 6198790635083801870468) (lf 16644571200) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449485359) (lf 16174948557) (lf 1144052309766652090)) (node (lf 86321931657349) (lf 1499191) (lf 14967070875) (lf 3490073)) (node (lf 120407060603027) (lf 140200686117051) (lf 1585320401323032608) (lf 3473749))) (node (node (node (lf 2483200005) (lf 1376291) (lf 2483200005) (lf 2483200005)) (lf 8412526037914533249156) (lf 7315497029) (lf 17248952497)) (node (node (lf 5301739535) (lf 126458199326806) (lf 5301739535) (lf 5301739535)) (lf 62126769446959) (lf 14295916691) (lf 140203773386943)) (node (lf 47830433718291) (lf 4228341787) (lf 6241755165) (lf 3162411)) (node (lf 8117414157133615939732) (lf 141300197744801) (lf 1603336999258325028) (lf 3440993))) (node (node (node (lf 2617319431) (lf 12886278208) (lf 2617319431) (lf 2617319431)) (lf 792726454291169416) (lf 6376005711) (lf 2023603)) (node (node (lf 82814444134824463330082835) (lf 17046683755) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751733905) (lf 1098999269653364932) (lf 1157564758855909600)) (node (lf 100615582834823) (lf 4362575917) (lf 6510338139) (lf 3506487)) (node (lf 2214797329) (lf 1859779) (lf 1892521) (lf 3539303))) (node (node (node (lf 13745036271623) (lf 123157382692916) (lf 13745036271623) (lf 13745036271623)) (lf 4094009381) (lf 8781650092566125265038) (lf 16712130743)) (node (lf 29138736029701) (lf 12550824083) (lf 1108007568553951430) (lf 3547567)) (node (lf 1261025489527668744) (lf 4362592315) (lf 123710025162959) (lf 3211591)) (node (lf 88521223381137) (lf 56630687948871) (lf 62129722662989) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 16644243480) (lf 1335431) (lf 1335431)) (lf 29140078338053) (lf 1794253) (lf 9372026984762366017710)) (node (node (lf 42333143965709) (lf 15436636262) (lf 42333143965709) (lf 42333143965709)) (lf 11879702695) (lf 132505178579089) (lf 208915397443644)) (node (lf 117108257235077) (lf 1396149973036613654) (lf 6510321755) (lf 3440925)) (node (lf 119859250946194) (lf 140200551866551) (lf 1153045214564942032) (lf 3408215))) (node (node (node (lf 10000343173) (lf 12886237248) (lf 10000343173) (lf 10000343173)) (lf 10846928735012479320070) (lf 100344827939109294114897932) (lf 1007667)) (node (node (lf 113259362508934) (lf 125359358771296) (lf 113259362508934) (lf 113259362508934)) (lf 62125695672337) (lf 8043744303020015894674) (lf 9445881521099197104318)) (node (lf 30238247673863) (lf 16845873339) (lf 121510733455517) (lf 3522861)) (node (lf 4228079639) (lf 869299194305052832) (lf 1892455) (lf 3539297))) (node (node (node (lf 4765048839) (lf 14362673238) (lf 4765048839) (lf 4765048839)) (lf 876603) (lf 5302181903) (lf 1859795)) (node (lf 12013723795) (lf 1466419) (lf 9003002017000365523092) (lf 3162371)) (node (lf 118209782145159) (lf 4094009373) (lf 69825498701903) (lf 3350935)) (node (lf 6509830161) (lf 55531042021381) (lf 1974441) (lf 3441009))) (node (node (node (lf 92919001325703) (lf 116560447045686) (lf 92919001325703) (lf 92919001325703)) (lf 7315234829) (lf 62128917192781) (lf 16577781975)) (node (lf 46731190509573) (lf 1387141674136125476) (lf 1108007568553853078) (lf 3293453)) (node (lf 720660063086346376) (lf 69823350956087) (lf 140202699579599) (lf 3195211)) (node (lf 123705863938193) (lf 14430101703) (lf 7315693645) (lf 3539325)))) (node (node (node (node (lf 873787397950718084) (lf 98966515908636) (lf 873787397950718084) (lf 873787397950718084)) (lf 10773132750418740527108) (lf 1925339) (lf 62129856946225)) (node (node (lf 95118293082253) (lf 117661971955796) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 1728595) (lf 2089087)) (node (lf 117110136348821) (lf 855784546461073558) (lf 6241869853) (lf 3490079)) (node (lf 85835946946058649289785356) (lf 1581121) (lf 1153045214430625952) (lf 3539287))) (node (node (node (lf 11074117765) (lf 15033720928) (lf 11074117765) (lf 11074117765)) (lf 100616656707719) (lf 14832738501) (lf 1666398938913718322)) (node (node (lf 6493974569610265067656) (lf 16644833376) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 1531274456545771588) (lf 141304358969569)) (node (lf 5838659603) (lf 1548349) (lf 121510330736797) (lf 3424565)) (node (lf 10551960982613844508694) (lf 1153027620096835744) (lf 1612345298024710182) (lf 3457381))) (node (node (node (lf 13355786375) (lf 1376363) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 14966989007) (lf 16712114405)) (node (lf 15944596496403) (lf 3959873587) (lf 1540282755446358038) (lf 3260675)) (node (lf 963870386017198214) (lf 103916399665309) (lf 6376087639) (lf 3473729)) (node (lf 53328528777241) (lf 13758931077) (lf 909419) (lf 3359091))) (node (node (node (lf 9731907717) (lf 16644489270) (lf 9731907717) (lf 9731907717)) (lf 11879686285) (lf 12396644407632502292496) (lf 2056315)) (node (lf 83418980732527781374738436) (lf 1387141674136010772) (lf 6241869907) (lf 3522835)) (node (lf 87971199107208) (lf 4228341815) (lf 1843297) (lf 3440973)) (node (lf 123708011454617) (lf 127008023109831) (lf 69826572574823) (lf 3441023))))) (node (node (node (node (node (lf 155655) (lf 11275468816) (lf 155655) (lf 155655)) (lf 319523) (lf 1712327) (lf 69826438291535)) (node (node (lf 10268844169) (lf 125357211287616) (lf 10268844169) (lf 10268844169)) (lf 1433647) (lf 132506252353743) (lf 8523833403)) (node (lf 99516339626131) (lf 1098981675319574676) (lf 16846135515) (lf 3408153)) (node (lf 6107144219) (lf 8523341879) (lf 1585320401457348640) (lf 3375445))) (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 7315529805) (lf 1657386792527724592)) (node (node (lf 918828892453732493) (lf 16644735060) (lf 918828892453732493) (lf 918828892453732493)) (lf 8781505959783715618958) (lf 5839151123) (lf 141304358887647)) (node (lf 1237015) (lf 9076653868811560468630) (lf 6510321693) (lf 3309861)) (node (lf 121506840682645) (lf 1441187619047604256) (lf 1603340847750594628) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 17046986878) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 2007219)) (node (node (lf 1543675923) (lf 139653412798566) (lf 1543675923) (lf 1543675923)) (lf 132503030833321) (lf 121510330785989) (lf 141303956250849)) (node (lf 47832446984199) (lf 35738221977645) (lf 1826911) (lf 3408183)) (node (lf 2214830097) (lf 1614019) (lf 1974503) (lf 3424615))) (node (node (node (lf 13356032135) (lf 105565196386356) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 16040845519) (lf 16443416757)) (node (lf 46732801122323) (lf 12148170899) (lf 118211661586583) (lf 3449251)) (node (lf 1261025489527685140) (lf 864795044787617948) (lf 8523604047) (lf 3227973)) (node (lf 53328528744465) (lf 125907840311429) (lf 2056427) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 11275534360) (lf 1335429) (lf 1335429)) (lf 1466531) (lf 12175328519692063703106) (lf 140203773452495)) (node (node (lf 1155085) (lf 139650862661696) (lf 1155085) (lf 1155085)) (lf 4228243495) (lf 14027432081) (lf 8255152189)) (node (lf 99516339658901) (lf 1396149973036711974) (lf 9224371956933029675162) (lf 3522841)) (node (lf 102265051635858) (lf 106115691372719) (lf 141302345490653) (lf 3490133))) (node (node (node (lf 4630683653) (lf 1376419) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 5167947789) (lf 9445818464107209818288)) (node (node (lf 3154239495) (lf 14362173526) (lf 3154239495) (lf 3154239495)) (lf 62125695688721) (lf 14698602707) (lf 9445881521099734106334)) (node (lf 1677910023) (lf 94905178124558541550665754) (lf 105180088500219139439820828) (lf 3244331)) (node (lf 8117414157133615890572) (lf 106115557105825) (lf 1603340847750348836) (lf 3473761))) (node (node (node (lf 4764803079) (lf 1376323) (lf 4764803079) (lf 4764803079)) (lf 385069) (lf 7449747535) (lf 2056419)) (node (node (lf 10134659219) (lf 16644964464) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 990909030104334484) (lf 1157564758855909568)) (node (lf 118207768879239) (lf 4362575901) (lf 53332690001999) (lf 3522871)) (node (lf 4362346521) (lf 1613893) (lf 2040037) (lf 3285391))) (node (node (node (lf 13745036271621) (lf 16644472884) (lf 13745036271621) (lf 13745036271621)) (lf 3020201997) (lf 1712209) (lf 17114783975)) (node (lf 46730922074117) (lf 1482805) (lf 999917328870719638) (lf 3383707)) (node (lf 88520954929301) (lf 69823350956091) (lf 140202833862871) (lf 3227975)) (node (lf 106113677893785) (lf 56630687883271) (lf 62129722662957) (lf 3441021)))) (node (node (node (node (lf 1597575) (lf 139648178307096) (lf 1597575) (lf 1597575)) (lf 55528894341157) (lf 1695939) (lf 8855513644349823500462)) (node (node (lf 9887797121270329483268) (lf 2031683) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819243183) (lf 16175079633) (lf 208915397312572)) (node (lf 117110136316053) (lf 11437260579116744491030) (lf 53332555816989) (lf 3490077)) (node (lf 1286173) (lf 140200551833775) (lf 1013431976714698912) (lf 3424599))) (node (node (node (lf 11074084997) (lf 1597603) (lf 11074084997) (lf 11074084997)) (lf 100617059377319) (lf 14832771277) (lf 811091)) (node (node (lf 113261375774854) (lf 126458870415456) (lf 113261375774854) (lf 113261375774854)) (lf 62126769446929) (lf 1744981) (lf 9445881518900173848766)) (node (lf 47830433718279) (lf 12819325083) (lf 123709890928845) (lf 3277107)) (node (lf 6375858203) (lf 1153027620231151792) (lf 56631493189671) (lf 3375461))) (node (node (node (lf 9597689991) (lf 15033761888) (lf 9597689991) (lf 9597689991)) (lf 10994736881380318609442) (lf 7449862223) (lf 1859763)) (node (lf 14161207443) (lf 3691421747) (lf 1098999269653250196) (lf 3187075)) (node (lf 819738705199775878) (lf 95507501207548606221221916) (lf 6510338127) (lf 3375425)) (node (lf 6510092321) (lf 11953868503918561476612) (lf 2039977) (lf 3457393))) (node (node (node (lf 10268778631) (lf 117659958689846) (lf 10268778631) (lf 10268778631)) (lf 90673421238059478307602444) (lf 53331750395921) (lf 16577781943)) (node (lf 46732801187861) (lf 1387141674136125460) (lf 9076798001593970114710) (lf 3326221)) (node (lf 720660063086346376) (lf 4362592303) (lf 1144037465621479638) (lf 3244363)) (node (lf 123708011454621) (lf 13893165191) (lf 7315693613) (lf 3359103)))) (node (node (node (node (lf 1089541) (lf 105563585773596) (lf 1089541) (lf 1089541)) (lf 10773348923200854310916) (lf 1053962173398220994) (lf 62129856716849)) (node (node (lf 112710479126669) (lf 123159530176596) (lf 112710479126669) (lf 112710479126669)) (lf 11745419407) (lf 5839167571) (lf 1720444884832075870)) (node (lf 117110136283269) (lf 1107989974220161190) (lf 53332555767885) (lf 3522847)) (node (lf 85837127663781805736280084) (lf 35738356260913) (lf 1859683) (lf 3359067))) (node (node (node (lf 13221601413) (lf 15436374118) (lf 13221601413) (lf 13221601413)) (lf 127005875314855) (lf 15906480325) (lf 2023669)) (node (node (lf 7674566190327676371080) (lf 139653010145376) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 1531274456545771540) (lf 141304358969537)) (node (lf 47832446984211) (lf 35738222026805) (lf 1008927827197329564) (lf 3473717)) (node (lf 10551960982613844508686) (lf 565315) (lf 13208364209366475784230) (lf 3506533))) (node (node (node (lf 10134610055) (lf 1925288) (lf 10134610055) (lf 10134610055)) (lf 1532067) (lf 16040730831) (lf 16712114389)) (node (lf 29138736029715) (lf 3691405331) (lf 1540278906820018198) (lf 3293443)) (node (lf 963870385950048390) (lf 106115557138605) (lf 8523604059) (lf 3506497)) (node (lf 35736342732817) (lf 15369674949) (lf 1007723) (lf 3391859))) (node (node (node (lf 92919001325701) (lf 139650191573046) (lf 92919001325701) (lf 92919001325701)) (lf 12684992677) (lf 12396716465226540220432) (lf 1040507)) (node (lf 83418980840616371454885892) (lf 103915996995749) (lf 6376087635) (lf 3178773)) (node (lf 87971199090824) (lf 69823216705591) (lf 53332690051153) (lf 3359055)) (node (lf 123708011454609) (lf 118211393151111) (lf 62129856897103) (lf 3473791))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123154966773776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 417827) (lf 114362498449544) (lf 69826438291503)) (node (node (lf 11342585993) (lf 126456722931776) (lf 11342585993) (lf 11342585993)) (lf 3288719399) (lf 123709085573265) (lf 17114816731)) (node (lf 117108525670547) (lf 1098977826827436180) (lf 14832853147) (lf 3424537)) (node (lf 10404369013426366930962) (lf 8523341871) (lf 12986944728738600452128) (lf 3391829))) (node (node (node (lf 2483134469) (lf 16644276252) (lf 2483134469) (lf 2483134469)) (lf 125906229436549) (lf 5436448781) (lf 17248952559)) (node (node (lf 918828892453707908) (lf 139652204838996) (lf 918828892453707908) (lf 918828892453707908)) (lf 1450033) (lf 14430150867) (lf 141304358756543)) (node (lf 1677910035) (lf 4228358203) (lf 6241820749) (lf 3326245)) (node (lf 6936696433977169445004) (lf 1441187618913386528) (lf 1603340847750594596) (lf 3375457))) (node (node (node (lf 1105927) (lf 12080971828) (lf 1105927) (lf 1105927)) (lf 8486322021408760414342) (lf 1695823) (lf 2056439)) (node (node (lf 1812111379) (lf 2031723) (lf 1812111379) (lf 1812111379)) (lf 106114751766673) (lf 134705007206597) (lf 141303956119745)) (node (lf 100615582834835) (lf 35738221977629) (lf 53332690034775) (lf 3424567)) (node (lf 4362346525) (lf 1630403) (lf 16175128745) (lf 3457383))) (node (node (node (lf 7305658333200028598407) (lf 13087703092) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288702989) (lf 14966972559) (lf 17114800375)) (node (lf 29139004497941) (lf 12550856883) (lf 122609976533143) (lf 3514795)) (node (lf 1261021641035644936) (lf 1564735) (lf 123710025195735) (lf 3293509)) (node (lf 53330676293657) (lf 8412670172895966150788) (lf 1941613) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 98966247473176) (lf 1597573) (lf 1597573)) (lf 1859747) (lf 1695949) (lf 140203773452463)) (node (node (lf 15944059559941) (lf 14362894422) (lf 15944059559941) (lf 15944059559941)) (lf 7449468967) (lf 132506252353741) (lf 7315628093)) (node (lf 117108525703317) (lf 1396149973036711958) (lf 1810525) (lf 3326235)) (node (lf 119857237680274) (lf 140200686117047) (lf 123709890896033) (lf 3539285))) (node (node (node (lf 4630814725) (lf 12080930868) (lf 4630814725) (lf 4630814725)) (lf 56628540203047) (lf 7315628109) (lf 1007715)) (node (node (lf 113809185431687) (lf 16644751446) (lf 113809185431687) (lf 113809185431687)) (lf 35737416605713) (lf 14430134419) (lf 9445881521099734106302)) (node (lf 3691192343) (lf 12819341499) (lf 123709890978005) (lf 3309867)) (node (lf 4228128795) (lf 141300197728433) (lf 15369543845) (lf 3490145))) (node (node (node (lf 2617434119) (lf 1597608) (lf 2617434119) (lf 2617434119)) (lf 483375) (lf 6375989319) (lf 2056403)) (node (node (lf 10403094675) (lf 17047683198) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 1098999269653364884) (lf 1157564758318907584)) (node (lf 118209782161559) (lf 4094074925) (lf 69825498701911) (lf 3359035)) (node (lf 6509830169) (lf 55531042086981) (lf 1876137) (lf 3375473))) (node (node (node (lf 1188959098322862084) (lf 139650057355316) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7315234853) (lf 62128917192783) (lf 17114783959)) (node (lf 46732801155093) (lf 33538661834789) (lf 1108007568553951382) (lf 3178761)) (node (lf 88520954929289) (lf 35738356211759) (lf 140202833862863) (lf 3293511)) (node (lf 123705863938201) (lf 12027664488512300269574) (lf 7584194637) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 10940022812) (lf 1335443) (lf 1335443)) (lf 55528357404677) (lf 1794255) (lf 1974385)) (node (node (lf 86321394720901) (lf 2031811) (lf 86321394720901) (lf 86321394720901)) (lf 11879702671) (lf 15101206673) (lf 1711434935858593852)) (node (lf 99516339626117) (lf 100617327796375) (lf 6241869909) (lf 3522845)) (node (lf 51129505521685) (lf 1144019871287689390) (lf 1153045214564941984) (lf 3473751))) (node (node (node (lf 13221568645) (lf 14228414548) (lf 13221568645) (lf 13221568645)) (lf 96218610196615) (lf 15906513101) (lf 811059)) (node (node (lf 1187857) (lf 15033262176) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 51132995625029) (lf 9408965512754617893054)) (node (lf 47832447000599) (lf 16845889723) (lf 123709890928797) (lf 3375413)) (node (lf 6375858199) (lf 1153027620231151776) (lf 1612349146651181126) (lf 3391845))) (node (node (node (lf 10134560903) (lf 15302197348) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 100949364644900102929432590) (lf 1728691)) (node (lf 7748434236364146507923) (lf 3959857203) (lf 1761367) (lf 3227907)) (node (lf 963853893275631750) (lf 106115557187765) (lf 8523620447) (lf 3408193)) (node (lf 18143888220177) (lf 11953940561512599404548) (lf 1117024664420122792) (lf 3482023))) (node (node (node (lf 11342520455) (lf 123157516910646) (lf 11342520455) (lf 11342520455)) (lf 11879686309) (lf 62127843418129) (lf 16577650871)) (node (lf 46732801122309) (lf 1387137825643986964) (lf 1794139) (lf 3358995)) (node (lf 87971199107220) (lf 69823350956079) (lf 1144037465621479630) (lf 3293515)) (node (lf 106113677861009) (lf 15503909063) (lf 1080994218402152620) (lf 3383707)))) (node (node (node (node (lf 872488965) (lf 13087506460) (lf 872488965) (lf 872488965)) (lf 99517413531813) (lf 1679437) (lf 1657386792662171728)) (node (node (lf 112711552868493) (lf 125358553464916) (lf 112711552868493) (lf 112711552868493)) (lf 16040452263) (lf 6107603027) (lf 1720444884832075838)) (node (lf 6641530511650192507012) (lf 1107989974220161174) (lf 6510321749) (lf 3178789)) (node (lf 85837127663781805736280076) (lf 1441187619047702576) (lf 6913040483) (lf 3391835))) (node (node (node (lf 11074183301) (lf 1925283) (lf 11074183301) (lf 11074183301)) (lf 127004935774343) (lf 13758931085) (lf 2056437)) (node (node (lf 7674638247921714299016) (lf 126459138850916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607919) (lf 1531270608053633044) (lf 141304358904033)) (node (lf 3691175943) (lf 4362575931) (lf 1008927827197264028) (lf 3506485)) (node (lf 10551960982613844475918) (lf 581699) (lf 15504007367) (lf 3539301))) (node (node (node (lf 11208351879) (lf 16107503728) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430754) (lf 14966972615) (lf 16712114357)) (node (lf 46730922074131) (lf 92484965266054652776169490) (lf 1540282755446259734) (lf 3326211)) (node (lf 1253401) (lf 106115557138589) (lf 69825364418639) (lf 3522881)) (node (lf 53328528777233) (lf 14295801989) (lf 1941739) (lf 3252619))) (node (node (node (lf 10268778629) (lf 13087801408) (lf 10268778629) (lf 10268778629)) (lf 11611185293) (lf 15101206735) (lf 1007707)) (node (lf 86321931657363) (lf 134702859460773) (lf 6376087579) (lf 3277077)) (node (lf 1269787) (lf 8523341883) (lf 53332689952801) (lf 3457359)) (node (lf 864779649611399312) (lf 127008023044231) (lf 62129856897071) (lf 3506559))))) (node (node (node (node (node (lf 1106053) (lf 16644177936) (lf 1106053) (lf 1106053)) (lf 1351843) (lf 647245) (lf 140203907735759)) (node (node (lf 11342651529) (lf 15772155968) (lf 11342651529) (lf 11342651529)) (lf 4228259887) (lf 15101206733) (lf 17114816699)) (node (lf 117110136283283) (lf 1098981675319459988) (lf 14967070931) (lf 3473689)) (node (lf 102814874558611) (lf 106115691405495) (lf 1585320401457250336) (lf 3424597))) (node (node (node (lf 4630618117) (lf 139648446742556) (lf 4630618117) (lf 4630618117)) (lf 8412490009117514285188) (lf 6241755205) (lf 16175194289)) (node (node (lf 1171471) (lf 125358687682646) (lf 1171471) (lf 1171471)) (lf 35737416622097) (lf 14698586323) (lf 140204578824415)) (node (lf 30238247673875) (lf 4094124083) (lf 6241820701) (lf 3227943)) (node (lf 8117288054694580748428) (lf 106115691421857) (lf 13134568224772871192612) (lf 3408225))) (node (node (node (lf 1543577607) (lf 12215189558) (lf 1543577607) (lf 1543577607)) (lf 11342766245) (lf 5436465223) (lf 2023635)) (node (node (lf 1812127763) (lf 2031851) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 121510330671253) (lf 141303419248833)) (node (lf 118207768879251) (lf 4362575925) (lf 69825498701915) (lf 3473719)) (node (lf 6509830173) (lf 1728707) (lf 2040039) (lf 3506535))) (node (node (node (lf 1122313) (lf 116560312827956) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 16040714383) (lf 16712130775)) (node (lf 46731190542357) (lf 12282388627) (lf 135804653068439) (lf 3522821)) (node (lf 1261025489527685128) (lf 35738356244535) (lf 140202833862875) (lf 3162439)) (node (lf 53330676293649) (lf 1630279) (lf 7584194661) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 105563317338136) (lf 1204359) (lf 1204359)) (lf 1351717) (lf 1679555) (lf 140203773255855)) (node (node (lf 24740957921293) (lf 15033983072) (lf 24740957921293) (lf 24740957921293)) (lf 7449600047) (lf 123709085556881) (lf 208915397443676)) (node (lf 99516071190661) (lf 1396146124410372118) (lf 53332555817045) (lf 3391773)) (node (lf 119859250954395) (lf 140200686117039) (lf 141302345474209) (lf 3359063))) (node (node (node (lf 78582687194285503361908741) (lf 12215148598) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540137479) (lf 7315496973) (lf 1007699)) (node (node (lf 113811198713999) (lf 139652339056726) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446957) (lf 14698569875) (lf 9445881521099733975230)) (node (lf 5838675991) (lf 12685107355) (lf 123709890977949) (lf 3326251)) (node (lf 6375858209) (lf 141300197728417) (lf 9003074083391570215076) (lf 3514795))) (node (node (node (lf 4764917767) (lf 14228455508) (lf 4764917767) (lf 4764917767)) (lf 876591) (lf 7449731143) (lf 2056371)) (node (lf 10403111059) (lf 8855234388183685070992) (lf 1098995421161226388) (lf 1157561459784024256)) (node (lf 118209782145171) (lf 4094074909) (lf 6510338135) (lf 3178813)) (node (lf 4362346513) (lf 55530505150469) (lf 2040049) (lf 3408241))) (node (node (node (lf 9731907719) (lf 13087719478) (lf 9731907719) (lf 9731907719)) (lf 7315365933) (lf 62127843434513) (lf 17114783927)) (node (lf 29139004465157) (lf 11363464594523139899412) (lf 1108003719927611542) (lf 3211529)) (node (lf 88520954912905) (lf 4362592311) (lf 140202699612375) (lf 3162443)) (node (lf 106113677893777) (lf 12027736546106338197510) (lf 7584194605) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 11275567132) (lf 1597587) (lf 1597587)) (lf 55528894275589) (lf 1794243) (lf 62129856946257)) (node (node (lf 112709673787525) (lf 17047249022) (lf 112709673787525) (lf 112709673787525)) (lf 16040468655) (lf 132506252353681) (lf 208914457788476)) (node (lf 117108525670533) (lf 105015642742935) (lf 51133398294557) (lf 3359007)) (node (lf 51131384569877) (lf 1144019321196298414) (lf 1153045214564843680) (lf 3490135))) (node (node (node (lf 10000375941) (lf 14362632278) (lf 10000375941) (lf 10000375941)) (lf 127005338443943) (lf 14027432077) (lf 679987)) (node (node (lf 44533509398541) (lf 131956428636256) (lf 44533509398541) (lf 44533509398541)) (lf 97318524493969) (lf 51132995510293) (lf 141304358969585)) (node (lf 3691175955) (lf 9224227824150620029082) (lf 123709890863261) (lf 3391797)) (node (lf 10551816850932691550222) (lf 1153027620231053472) (lf 1612349146651181094) (lf 3424613))) (node (node (node (lf 11208302727) (lf 15436415078) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 14027448519) (lf 9224480056518695862450)) (node (lf 1220629) (lf 3557187603) (lf 1540282755446358086) (lf 3252619)) (node (lf 963870386017198226) (lf 106115557187741) (lf 69825364451415) (lf 3440961)) (node (lf 35736342732825) (lf 14295867589) (lf 893035) (lf 3539313))) (node (node (node (lf 84122371432581) (lf 126456051843126) (lf 84122371432581) (lf 84122371432581)) (lf 12685025453) (lf 62128917192721) (lf 140754200477940)) (node (lf 83417800140907063963435012) (lf 11363464594523139899412) (lf 6376104027) (lf 3490067)) (node (lf 84122707067016) (lf 8523358271) (lf 1144037465621446862) (lf 3342667)) (node (lf 123705863905425) (lf 14430036103) (lf 1957999) (lf 3408255)))) (node (node (node (node (lf 1409359877) (lf 116558702215196) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 5436448837) (lf 1657386792662171696)) (node (node (lf 112710479093893) (lf 126458065109076) (lf 112710479093893) (lf 112710479093893)) (lf 16040583343) (lf 5704933395) (lf 1720444884831944766)) (node (lf 7822122132367603810436) (lf 1107986125593821334) (lf 53332555767837) (lf 3195173)) (node (lf 85837127663781805736230924) (lf 1441187619047702560) (lf 8634112179769926238370) (lf 3490139))) (node (node (node (lf 13221666949) (lf 2031651) (lf 13221666949) (lf 13221666949)) (lf 127005875298439) (lf 14832738445) (lf 2007267)) (node (node (lf 7674638256168252850312) (lf 16644866148) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766697) (lf 12544200348022960848916) (lf 141304358904001)) (node (lf 5838659591) (lf 4094124085) (lf 995415378645057692) (lf 3522869)) (node (lf 1318945) (lf 680003) (lf 15503777959) (lf 3359079))) (node (node (node (lf 11208417415) (lf 2031784) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 16040714439) (lf 16443547861)) (node (lf 29139004465171) (lf 12282405043) (lf 12617996332616565440534) (lf 3350935)) (node (lf 10330320810210796666888) (lf 106115557073053) (lf 6376054863) (lf 3547567)) (node (lf 53330676293661) (lf 15369543813) (lf 1958123) (lf 3449251))) (node (node (node (lf 11342520453) (lf 116561118134336) (lf 11342520453) (lf 11342520453)) (lf 12684992653) (lf 16174948559) (lf 1007675)) (node (lf 99516071190675) (lf 846776247694688404) (lf 104576584825608357357961242) (lf 3326229)) (node (lf 1946378259) (lf 4228309039) (lf 53332555735073) (lf 3178833)) (node (lf 1008911880453062800) (lf 8486466157489704943750) (lf 69826572574799) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x233e0e2836f073d 0x23461f4854b09ad 0xc6618c86490641 0xc8638287df0f51) (w 0xbfe17f8643060d 0xbfa183c2df0639 0x1a7a3d4c115043e 0x23561c188d38cf6)) (q (w 0x97246bc49b09b1 0x1a7a46cc389071e 0x1fa43da48db8c5e 0x137246fc7cf11bb) (w 0x3b417948e18a9e 0xc0a472c2d311c7 0x15c427448e786ba 0x1fd43c748e98cda))) (q (q (w 0x1d063fa874091d7 0xb4c0b1830d0e02 0x2352477c0ed11db 0x1fa43f348f18aaa) (w 0x1a3c47ac7a711e7 0x17c429088f78b06 0x1b4c38e821a91f3 0x58a47dc0050da2)) (q (w 0x17e434e48fd826a 0x29405680bc91ff 0x193435540ad8836 0xcbc0c849018c8e) (w 0x1c020d3c1a70356 0x18c4186490391d6 0x1d24483c69f120b 0x1e5c37186e50ff2)))) (q (q (q (w 0x18dc26c49098f26 0x134c32084ca9217 0x504169830c8997 0x243624d84ba89a7) (w 0x1fca487c66d09d9 0x244e3f289118fea 0x19ec2b086930d3e 0x158448484d8922b)) (q (w 0x13c248bc49b0282 0xfc4275c4eb0c8e 0x18ec18144f18ad2 0x246e1ee84ce9233) (w 0x23cc3e7491d8236 0x248630e868f123f 0x2382491c0e505e5 0x16742da48e1825e))) (q (q (w 0x1c3e3f4870e924b 0x1e0a493c1130999 0x1c42494c78f0fea 0xbbc0cf87390fbe) (w 0x1bac3ec863885df 0x24ae3f487548fb3 0x1e92496c4930b21 0x24c63f9892f8fea)) (q (w 0x1b042ca49338b0e 0x24de3ef8738926b 0x24e63e287d50f29 0x1e1249dc7410e69) (w 0x24fe3d3893d8fd2 0x2506370873705e9 0x16223c7c92f0f1d 0x24be3c286e10f4e))))) (q (q (q (q (w 0x1eb24a1c78f09ad 0x25163ad87ad8f5e 0x13ba4a3c92b0e6d 0x19ec34d494987ea) (w 0x25363f786929297 0x1c444a7c7df0f0d 0x1322388c19f097e 0x19ec34e495187ae)) (q (w 0x249e331892692a7 0x1a7a4aac3f709d5 0x256633d895786e2 0x1d4a4adc56b12a9) (w 0x1d4c1d1495d8fea 0x1f92375c7f30dd6 0x1d043a9495f8fea 0x2064089881e92c3))) (q (q (w 0x259615f825c92c7 0xbd24b3c3d70995 0x44c422496985a6 0x1fd43e6496b909e) (w 0x228a4b7c7bf12db 0x1c4a4b8c86b0226 0x1fa43e747138dca 0x1cb43d1877492e7)) (q (w 0x19da4bac2530816 0x8e418f49778cce 0x25ee334867692f3 0x41c4bec2e30605) (w 0x260616583b292ff 0xbfa4c1c3f70031 0x1b7c3974985843a 0x1294266472f84a6)))) (q (q (q (w 0x2626337831c930f 0x219a4c5c2e70639 0x219e4b1810b021a 0xc0a4b1c5f90d41) (w 0x9d412e498d85be 0x26463f48736931f 0x225642088950031 0x1e2c4c9c7af0e79)) (q (w 0x14e408284ca932b 0x8cc18c499787ae 0x266e1c8825c9333 0x1a824aec95d0fe5) (w 0x17e449046a18dd6 0x13024cec67b0bce 0x1ebc3c5492f925e 0x260e1e28982933f))) (q (q (w 0x22060f681eb1101 0x1efa4d0c1ed02e5 0x195418f49a38fea 0x19bc18f49a58c8e) (w 0x26a631b84bc934f 0x19da396c72d04a5 0x25b43f949ab8cca 0x142a4d6c69d12db)) (q (w 0x23fa0c4c4af0312 0x236c26c49af8dd6 0x7ac085817a9363 0x26d6291819e9367) (w 0x82c4178675063d 0x51400c49b78412 0x225e44b887b0292 0x1faa4dcc961073d)))))) (q (q (q (q (q (w 0x1f7c3f54937926e 0x26f649b86929377 0x1a4a4dfc5e70d2d 0x140c32b49c18a46) (w 0x271629c89669387 0x161205cc0950171 0x20c0bc49c783ba 0x272e48986909393)) (q (w 0x27361b889b90615 0xe7c495c92b0fcd 0x2746084817a939f 0x1fe43c9c7df0f25) (w 0x1fe43ef874493a7 0x27563ee86d48e8b 0x1dca4ebc0050e56 0x2756205800513aa))) (q (q (w 0x276637087e70d25 0x16244edc8f50d25 0x277e16982f093bb 0x16924f0c7dd0ee5) (w 0xb7c18249e38c5a 0x279e1b883a293cb 0x2ca4f4c2d30615 0x24c434f429b8536)) (q (w 0x1b7636f86dc93d7 0x1ed425c86330b45 0x160236fc6e10f0a 0x1e5a3dac7fd0f5a) (w 0x27b63a487978f5e 0x9724bec10312f9 0xdc44f449ef85ca 0x147c07984ba93e3)))) (q (q (q (w 0x27d633d869293e7 0xe7a4fbc8f50b11 0x160a4fcc583128a 0x273c34949439286) (w 0x251e4a3839e93f7 0x3b448649fd85e6 0x276e4ed858293ff 0x972500c78f0b05)) (q (w 0x24ac3484a038d0e 0x281e1a383a5140b 0x1a42504c9ed061d 0x18643484a0b8bde) (w 0x1c2e374870a8c33 0x2062506c4770b0d 0x253c3f54a0f81ce 0x1a4c31784ba9423))) (q (q (w 0x1b943f5878b1427 0x1b9639c873d0dc6 0x1b5636b86d50009 0x18dc37187870975) (w 0x1b9434982f30fd6 0x1b8e07683470daf 0xc02214c4290d1d 0x1ba43a5473985be)) (q (w 0x1e1e07689688e97 0x94a374c6e90e7d 0x88c39c473f93ae 0x1e2e37282f28447) (w 0xd1c07689698c62 0x212442286e38dc6 0x1cae395825293af 0x1a3c50aca110975))))) (q (q (q (q (w 0x12ec317868e942f 0x168a50cc7830fca 0x1dcc2054a1b8c5a 0x28761aa825c8ee7) (w 0xd661b0835904b9 0x1a5a443c8871036 0x18bc3494a1f9256 0x1e143f384b91443)) (q (w 0x1f543e947858dc2 0x188c511c7ab0fa7 0x1fa43814a258b12 0x9ec1814a278e6e) (w 0x28ae07682f49453 0x2f2507c0ed141d 0x18c44ab4a2d8166 0x28be318869e92af))) (q (q (w 0x12518c93d0e05 0x195a368c6d30da2 0x240c26d46d381a6 0x240e24d813511fa) (w 0x136a519c1d90b05 0x178c5014a099412 0x12ec51881629407 0x28de51884ba946b)) (q (w 0x1c1251cc12d061d 0x58c3ab87058fbe 0x28f606b81629477 0xbca51fc36f0621) (w 0x22ba520c6e10e6e 0xdc44fd48af8a9e 0x1f9c3474a438cf6 0x3a40b44a458dc2)))) (q (q (q (w 0x26e64dc89e8948f 0x27a617986310d25 0x1b8637087370fce 0xbca39bc3471371) (w 0x264e0b187091326 0x1e3e26e878f0b0d 0x26e625482e70cad 0x29263f7873d13d1)) (q (w 0x2ea525c9450b11 0x48c0b84a4d80ee 0x245e1c18916949f 0x1e2e1a780f30f15) (w 0x1a3a4a3c94705e1 0x12942764a518bce 0x17bc1a6869094a7 0x295e041817a94ab))) (q (q (w 0x136a52cc08702f5 0x74c2c14a5b93da 0x28761ad8a1c94bb 0x187a13dc27b06c5) (w 0xbca52fc69b12da 0x2584188493b9276 0xf2c2654a618746 0x299651d83a494c7)) (q (w 0x1e2a533c4a5099d 0x1fd43d9478b8a4e 0x15841bb869e94d3 0x29b631a85a494d7) (w 0x16d24d6c9ad0c3d 0x2872537c4db0c66 0x29c61db83b50576 0x29ce07385271219))))))) (q (q (q (q (q (q (w 0xed41dc82c511b1 0x29de2fc869a94eb 0x25d253cc5270975 0x1fca53dc1810306) (w 0x1f7c3fc47f394d2 0x29f632d867694d3 0x29fe004800702a9 0xed414b8277059d)) (q (w 0x1b144bb4a81876e 0x1eda542c65d1507 0x15a427449bb9376 0x12ac2b284e8950f) (w 0x2a2e25684ee9513 0x2252546c675029e 0x9d417f4a8f829e 0x15ac3574a918772))) (q (q (w 0x12ea549c675071a 0x972494c8d71252 0x58254ac35706be 0x257c3df4a37946e) (w 0x179c2db86910f7f 0x2854349495f8b3a 0x39c33d8527142b 0x184031831e952f)) (q (w 0x2a6e10782fe9533 0x225254ec53f0b21 0xc0c39c80cb007a 0x18144ba4a9f85be) (w 0x1f7c3e84aa18c06 0x90a3e8c7c30c3e 0x269418e8aa38532 0x1f442db4aa58caa)))) (q (q (q (w 0x2a9e02b81788fa3 0xc7c18e8a991545 0x257a551c14d09de 0x1f424afc67b0bf2) (w 0x2aa62ce85f90bce 0x43c0bd80330609 0x2ab62b088d49557 0xeda557c8df0c3d)) (q (w 0xe2c54a4ab1857a 0x1662559c3b70772 0x284434a4ab5890e 0x1eda55cc4bf156f) (w 0x60c0cd47b78fbe 0x29a653487c29577 0x26da3e2c7d50f89 0x165a551caa3029a))) (q (q (w 0x165255ec4830ad2 0x274255fc5650a5e 0x179c3484ac180fa 0x13bc2df831e9587) (w 0x1ee2562c14d0b7f 0xc40ba47b98faa 0xcb413d4ac782f2 0xeda13dc3050606)) (q (w 0xe1c12e42918522 0x2b2e1e584049593 0x2b36337838d0635 0x2b3e018803305fd) (w 0x902549c6c11525 0x90614c831700be 0x2b4645085f9113d 0x20924c7c293131d))))) (q (q (q (q (w 0x2b4e06b810b14f2 0x1ab256ac113099d 0x192e33585c10c96 0x18fe31f86530609) (w 0x194e33184a515a9 0x1256bc3831229 0x23c53d46dd8dba 0x2b660e1819b033e)) (q (w 0xed256dc56509d5 0xc6a56ec33906ca 0xe52148c38b0522 0xddc48a4adf865a) (w 0x266e1c9899a922b 0xd8a570c5270d25 0x149c34b4ae384b2 0x198c45f88a30bce))) (q (q (w 0xa7418d4ae58cc2 0xc1c14c831e95cf 0x16742db429985be 0xc1c14c8ade95d3) (w 0x28a6514830495bf 0x56a575c56b121d 0x2a6a576c009000e 0x25cc30f4a9b8672)) (q (w 0x17dc35a47e78fce 0xd2c293891492e7 0x1d763af875c922b 0xc1a577c7ff0742) (w 0x16742dc4af19336 0x29ac4e984d895e7 0xc0a4e9c67b0ac2 0x2bc256fc2df15be)))) (q (q (q (w 0x19bc1834af18cde 0x280c3564af5871a 0x133c1ed822695ef 0x1b144bd4af9860a) (w 0x2a5e24d8a9695f7 0x55e0ac800f02ad 0x1f0a0acc05f0635 0x150c2ca47c38fbe)) (q (w 0x2bf60798a788fbf 0x133a494c49b1251 0x287c1d04aff806a 0x2bbc5354b018bce) (w 0x1c6a577c3770cf6 0x272c469471b8ebe 0x2c0e33d8a6a9397 0x1acc35786091405))) (q (q (w 0x2c1e1b286ae960b 0xf5420589e10ec5 0x27862f385ed0ec7 0x1bae58183770dd5) (w 0x2c261ad82c70771 0x1ac635886450d65 0x1ace16f82e302b5 0x89a585c56111a5)) (q (w 0xa6a586c03904fa 0x824120405d80ba 0xa6e1038b0c8483 0x1a22122c2090489) (w 0xf141ff45e38bc6 0x184e2ef861287ff 0x167a2efc5df0c21 0xf1c25843c98792)))))) (q (q (q (q (q (w 0xf961e183e48963 0x17d2121c2090485 0x81c113459f8bba 0x8a61038228844f) (w 0x27922eec669060d 0x81c4c745f58cba 0x1a2608588e68c23 0x8c2473c6491231)) (q (w 0x81416e42038406 0x8c61dd83d4840b 0xfba16ec3bd07d9 0x80410c43d5877a) (w 0xf4e1dd83d28433 0x225a10dc2010435 0x20c444343ed9086 0x210e3318ad487df))) (q (q (w 0x2a92443c141147d 0x19c456248978c8e 0x263e32e8ae49233 0x2a824f0c5d713c1) (w 0xc2455149e58bb2 0x2b600980ac9543 0x12100c20111f5 0x1b6400246db8db6)) (q (w 0xbe373802e800b 0x32236cc6f50191 0x1be406446e78dee 0x94e39482528193) (w 0x812139c73104e5 0x1d3419542058e66 0x1bd63b7840a8657 0x102a37bc7710815)))) (q (q (q (w 0x1ddc20546f98eea 0x10c63bc84308817 0x1152394c77b08a9 0x1e6c27f44558efa) (w 0x1cce3ce84fe8e63 0x18e227fc79f09fd 0x1fd438b46398fb6 0x1b663fa86d88e2f)) (q (w 0x1ca2195c7f50655 0x1fd439847298fea 0x1cce3f487328e63 0x115231cc7e90c71) (w 0x1ebc38444558faa 0x1c663d787188e13 0x13fa373c7af0dcd 0x1d7c38a44ff8f5e))) (q (q (w 0xbe3af802e8e2b 0x9ca064c75f0191 0x1f843b342738ebe 0x94e3f082528e9b) (w 0x1c7a37ac7e10de9 0x1f8c37b471f8fc6 0x1c863ee87208def 0x1daa393c7dd0e4d)) (q (w 0x1f2c002475f8fba 0x1bc63d186f0800b 0x1db23b2c7a30ec9 0x1e8c36d47678f46) (w 0x1be63d186f88db7 0x1c32392c7510e49 0x1d4437f470d8ea2 0x1bce3a886f28dff))))) (q (q (q (q (w 0x62209c4130031 0xf0c00c43c7878e 0xf161e280188787 0x62207c40f0031) (w 0x213400c4417882e 0x1dae43e80188ea3 0x623b6c88d0031 0x224400c476f90de)) (q (w 0x1dd644780188ee3 0x623bbc8650031 0x5c20d4019903a 0x1de6419841a802f) (w 0x106a006c00d0835 0x20f43bc40138026 0x83610683c88837 0x1daa1e4c82b0ea1))) (q (q (w 0x20dc3b647519062 0x1db6417876e8ed7 0x1dd23b7c83b0ee1 0x20b43bb47719072) (w 0x6640a80188eeb 0x2a823bbc3bb13c1 0x1c05647798cea 0x5240a28750815b)) (q (w 0x1a5c2f285ae8ea3 0x132c267850d0ca2 0xb5439f477b8cbe 0xcc113477d85ae) (w 0x22523cdc3051452 0x231c0068013002e 0xe9437087548f3b 0x1e7e07983450a4e)))) (q (q (q (w 0x1e8e0a481451129 0x1ebe1b781410619 0x1f2e3ff874b0619 0x4a3eac27b0635) (w 0xc0a3edc5670ada 0x193c3438a2906c6 0x1f864cd89888fbb 0x1f8e08081110791)) (q (w 0x1fa62af85590df1 0xc123fac2d30f5d 0x207616f8815843e 0x1b623eec63d0fb9) (w 0x134a36cc2d702fe 0xf22417c2d31276 0x1dd2419c149028a 0x16923bac149028a))) (q (q (w 0xe3c1db48378f72 0xaec1628ac8907b 0xc02426c3b9076a 0x1d841e94865807a) (w 0xbfc14d81aa90df 0x1694316868e8357 0x275243ec8dd11e6 0x1302446c49f093a)) (q (w 0x26a4179488f9462 0x1b5a448c991127a 0x199c53e46d792d2 0xb1415d825c91f7) (w 0x26a609386d492d3 0x278623684710815 0x160a53ec64d09dd 0xb6439f4aa18a92)))))))) (q (q (q (q (q (q (q (w 0x2a8e38587d68e7f 0x21044638969100d 0x2b164988582954b 0x49c564c2db0619) (w 0x143e2878aa0824f 0x2a8606e812502c5 0x24f448888db0975 0x236e2c187a70f4a)) (q (w 0xc3256ac56f0f39 0x24f43a084bb0c6e 0x4b40b187030e02 0x1bf600286fc95cb) (w 0x29213ac275044d 0xfcc202443d887a 0x2c3e08c84cc961b 0x1332588c3f111d1))) (q (q (w 0x17e42da4b138236 0x1e40604b158b3a 0x11c42c44b17812a 0x2c6e1be869e9633) (w 0xc32098c1311351 0x244448349a9825a 0x241e3d887a50e96 0x2b0a58ec51d0b11)) (q (w 0x1d3c1a94b1f8cf6 0x179c28e887c86a7 0x2c862ed868e8e9f 0xd04591c67f0d25) (w 0x2c9e33686b4964b 0x2a3a48ec6631239 0x1bd43bf4a8f82a2 0xfd4274447b88f6)))) (q (q (q (w 0x175c5904b298ce2 0x2cae13186969643 0x1b7e2f883cd0dbd 0x3ea591c33d1645) (w 0x13c2dc40fb8dfa 0xa241428ae8809f 0x114e22985b48dfb 0xf4a027c04d009d)) (q (w 0x16742d14b2d883e 0x198c2528b0e965f 0x2cc650d8690961f 0xe7a599c0410785) (w 0x2caa59ac33d06d2 0x12944a4426784ce 0x2cde33a83069657 0xe8a599c2071665))) (q (q (w 0x1a0c34e4b3986e6 0x133c21c853c9677 0x2cfe00b83c4967b 0x2d0633a8a8f09d9) (w 0xb8c0838a2915f1 0x13ba57cc91d0cc6 0x2d0e33a83f702a2 0x1e7424483d70809)) (q (w 0x13a4277856f00aa 0xfdc252866d1622 0x1c143ab839e968b 0x24444ab830c968f) (w 0x236458249578e82 0x236457b4b058d7e 0x2bde35f82c7057a 0x198c1ae81191319))))) (q (q (q (q (w 0x2d2e488869e9693 0x1a3c5a6c9bb0b45 0x2ca22f8c5f1083e 0x12243ce4b29894a) (w 0x1d14478447f88fe 0x273e4e789f48e8b 0x54a562cac511a5 0x2d3e27684e900c2)) (q (w 0x15545a8c67b13b5 0x2d563a587c896a7 0x27ee291834b13f5 0x1be2502ca05073d) (w 0x1dca5abc5510a8e 0x160a2a3c5510a8e 0x1c240af4945928a 0x2d6e2f3862296b3))) (q (q (w 0x16225aec51d0b05 0x148c2c1447388e6 0xb1c15e825c96bf 0x82c1038300857b) (w 0x2d863278304858f 0xbfa5b1c1ef0771 0xfdc59f4b6586ba 0x27842c44b3f87e2)) (q (w 0x2da63a0830c96cf 0x129448e4b6b8ea6 0x2dbe33e868e96db 0xd242f78a1f0749) (w 0x255e1b8895696e3 0x133a106c5e10419 0x26dc44b45e1820e 0x12ea4dbc30909c6)))) (q (q (q (w 0xc0a5b9c583127e 0xa7c309486590ca 0x2dde02a840496eb 0x26ba5bcc5f715d1) (w 0x140c2f149af8cf6 0xfdc0a884ea8a07 0x2df625683c696f7 0x1a6a5bfc33913b5)) (q (w 0x1012498c5831262 0xd641814b8187ca 0xa9c59c4b838232 0x2e160738a789673) (w 0x8625c3c6fd0745 0xdbc1864b898e42 0x14416e4b8b825a 0x1d4c3188b68971b))) (q (q (w 0x4b41b788cf13f6 0xdb4116830a96d3 0x4c4117830e8617 0x4c6396872b0db6) (w 0xdb622584470b69 0x13a25c7c2330635 0x4b451f4b918ade 0x2e4e1a38690947f)) (q (w 0x14ee2a084110a75 0x15060ec852311ed 0x1fda5cac47d0b2d 0x19ec52f4b978c72) (w 0x23cc5614a5f8bf2 0x1ae44d54b998fee 0x2e7632d84ce9737 0x26b62f3867b1359)))))) (q (q (q (q (q (w 0x2e7e03e810f02f5 0x1b0446c835b1521 0x2e862f38b309523 0x2ae631686331571) (w 0x18bc3dd899f097d 0x2ae655c86950b46 0x211a5d1c14d02e9 0x1aec4d54ba5922e)) (q (w 0x1e9447584d89357 0x2ea647a8584974f 0x2eae18f805702ed 0x1a5a5d0c3471741) (w 0x2eb61a385e7169a 0x13b25d3cba70b05 0x27643fb4baf829a 0xd3c5d8c8d30cf6))) (q (q (w 0x18bc4ed4bb38a46 0x24f457e834f176b 0x2ede28e85830f4e 0x235a5dcc07702f5) (w 0x1bcc4f04bbb91d6 0x5344d284ee977b 0x2f0623b8622977f 0x28925e1c073078d)) (q (w 0xed25e2c2b308ee 0x235a5e3cb0911b2 0x16b41134bc98a9e 0x26ec34b4bcb8082) (w 0x5d402a817a979b 0x5ec1d782fe979f 0x2e9a01ac0350082 0x2f4e4ed8bd18c5e)))) (q (q (q (w 0x2f5636887610461 0x89a4fbc9f70d2d 0xc0a5ebc3051452 0x7444014bd98cc6) (w 0x3f408483c897b7 0xa7e14f8ae697bb 0xf22573c4a509dd 0x41c1e44bdf8206)) (q (w 0x5642ee4be18236 0x21420acc2df0cd2 0x17c12148fb91f6 0x27ae4f5858297c7) (w 0x187249cc9390b71 0x17e453b896d92da 0x2f9e1e584c897cb 0x280a5f4c4a50991))) (q (q (w 0x266c35886af053e 0x2fb65148bca97d7 0x29be47589a314dd 0x234a5ddcbbb0e01) (w 0x1a725f7c7970ffa 0xd841114bf194d2 0x2fce2ce85a48447 0x2e9a5efc11517bd)) (q (w 0x14442a28bf58942 0x2fe613383a497ef 0x8b439f4bfb8692 0x1cfe188830d024e) (w 0x12ea5fec4930b2d 0x136a27dc4f709f6 0xccc3084bff826a 0xbca199c3b9076a))))) (q (q (q (q (w 0xfc2664c0185a6 0x301632d8c038992 0x212a447c88f02c5 0xb8c5994c078ba6) (w 0xe8a599c2ff0606 0x186434e4c0986de 0x1d543fb87e5073a 0xb4c1a386390fb2)) (q (w 0xdc433d83c1077e 0x18664ca82f28783 0x2e9a4cac1d11419 0x30362a78c0b838e) (w 0xf742654c0f8282 0x88417f4c11822e 0x27e04f81a69827 0x69e2b4847d0b25))) (q (q (w 0x133a60ac56d0d61 0x3cc1794c1787b6 0x306e0f581749833 0x1dea60ec67109dd) (w 0x21c0bb477b87b6 0x25263388948983f 0x2fa199c33305fd 0x129460b4c2183de)) (q (w 0x1d2c5c54c238cbe 0x13b422e84ee984b 0x30a60fc8174984f 0x160a615c66709d9) (w 0x7941b7812d120e 0x26a616989a8920f 0x30b62668439099d 0x224a59ecb3d0999)))) (q (q (q (w 0x2dac1cf4c07980e 0xc0a617c34716d7 0xe0c4d44c318cba 0x30ce32e8b9a9353) (w 0x30d6274806109d9 0x13aa61bc257044d 0x129461a43fb87f6 0x1c643a44c398cce)) (q (w 0x4b45c5836f0372 0x1c6602f84ee8373 0x237e2d188df0c39 0x30ee3558b750d5d) (w 0x305a61ec67b14ed 0xb4c31c4c178cbe 0x31062438592987f 0xdbc621c1cb073d))) (q (q (w 0xb8c25680d4988b 0x1332623c14701fe 0x52c1fd4c498952 0x282e1a48a0a87f7) (w 0x2522625c4ab1869 0x26c0604c4d895a 0x77c1cf44918922 0x31462a78582989f)) (q (w 0x6a60f5810b0351 0x261a629c1d3073d 0xf6c5f44c558226 0x316625584ec98af) (w 0x5e262dc347073d 0x317e0a48c5d80e6 0xc625d5c1491755 0x24445814c61871a))))))) (q (q (q (q (q (q (w 0x318e33d8ac30fca 0xc12632c23b063d 0x2efa633c1130cc6 0x15e33a805700b2) (w 0x294a634c4110ae9 0x5344a44c6b8cea 0xb7c33083049293 0x31be043817898db)) (q (w 0xcda636c22118d9 0x1e42024c71830e 0x13b41fe8b7c98e7 0x25925bec67109d6) (w 0x19cc18d4965856a 0xfc26383e498eb 0x10b427b840a87cb 0x131e3388b2a885b))) (q (q (w 0x2cae28e867b11ed 0x1b7263bc65d12ed 0x1e1263cc0e301ea 0x121c0094c7b8a3a) (w 0x242c1864c7d88fa 0x31fe4758741026a 0x315a3bec77d05e5 0x12ac5c8465f8cbe)) (q (w 0xd3c4e04b918cda 0x14cc4a849c18cf6 0x315e136869692a3 0x320615084670c25) (w 0x26441a68c5705e1 0x193c1484c5791e6 0x126c28e8ba68523 0x20a2641c54f03a6)))) (q (q (q (w 0xd2c4ed48298ba6 0x8ec18d4c858a46 0x2d1e5a38162990f 0x13ba644c38b171d) (w 0x24643bc4c8b829a 0x198c08d88149233 0x25e60a88978902b 0x2662414c829107d)) (q (w 0x7141cf483f8716 0x323e02b8178991b 0x13ca648c6550609 0x1a6a649c6b50c9a) (w 0x243264ac67b0a9a 0x12a457c490d8a3a 0x287446c8ab095f3 0x3142558cbc71612))) (q (q (w 0x7342c34b09839a 0x146e28d8b18978f 0xe7a58cc4590b31 0x147436b4c5186ee) (w 0x326603d817a992f 0x29da626c1471899 0x125458b4c9b94d2 0x10e41f24c9d83e2)) (q (w 0x261e32d898687cb 0x3152615c4a51855 0x19841114c558cc6 0x2c4e3318b128447) (w 0x6a24bcc67512f1 0x175c21641a986ba 0x1b6606f86d8885b 0x1b7a57cc01515f1))))) (q (q (q (q (w 0x19d45df46df8a4a 0x2ce60e78b38977f 0x17c24fdc1df13f5 0x198c5c145f18842) (w 0xd601f80349707 0x6e2558c6bf1561 0x19cc2df41b98396 0x2dc61578b708b7f)) (q (w 0x15da5f5c66f17d5 0x201a2b9c573082a 0x2252042c85f010a 0x2a2a2bbc85f00ea) (w 0x85c17a4a8b8196 0x2f564148bd4993f 0x319a650c1351251 0x191c324884317da))) (q (q (w 0x16625f6c1130cee 0x2eec0b14ca3892a 0x1a4c5088a789777 0x195a508c6310c6e) (w 0x1241014ca58cde 0x329e09484d88093 0x32a600780070241 0x135c09483e913a9)) (q (w 0x12e226bc82911ae 0x23cc49e85250852 0x1b4437d80f693ab 0x43c5dc40f79052) (w 0x51c07f81749773 0x32b60fc817a9957 0x205640a86551239 0x105c1e1853d09a1)))) (q (q (q (w 0x155445744d1881e 0x32be2918824915f 0x2b0a11ac2350491 0x174c45c49e393c6) (w 0x23742f385a69963 0x16740df85850f4e 0x153c46588c108ee 0x201c45685d10b92)) (q (w 0x5dc45f81f50296 0x143404385d314b2 0x133c49383cb0786 0xbfc32a82e3041e) (w 0x198c6098303058e 0x2f345f945a78226 0x232c46085e7179b 0x209429185d10b92))) (q (q (w 0xd7419c85d3117e 0x205465885a7041e 0x8d412e4c138442 0x134420c807112ca) (w 0x82c32a82e3167a 0xd541ae8c13060a 0x44c33185a706b6 0x200211accb1102a)) (q (w 0x165220cc1c703a2 0x24cc53b44d19632 0x15402c84ea8b4f 0x19c41fa8a88902b) (w 0x2c661ee8c729267 0x304e34085570d35 0x31ce097855909b1 0x59a471c2d511c5)))))) (q (q (q (q (q (w 0x160a658c12f0396 0x29ea659c5870842 0x20a456c4a7b9052 0x279641489e495b3) (w 0x12368c8290da1 0x20a444640059052 0x1b7641486dc911b 0x1b6a36ac8290da9)) (q (w 0x20a439646db9052 0x1cbe414872e8e5b 0x94a395c8290e55 0x20a44ba42539052) (w 0x3ee41480fa92eb 0x1cfa098c8290261 0x20a43be473f9052 0x20a64148c788efb))) (q (q (w 0x2252621c3771885 0x234a63cc0fd0212 0x1cb265ac3770aaa 0xab44ba4cb78db6) (w 0x4fc26c42ad88f6 0x1ffc3ae839e9973 0x74c1bb8cb51977 0x1b436886ec996b)) (q (w 0x1cac39382028ddb 0x236e2a688da997b 0x102a65fc1351775 0x77c5af4cc18dba) (w 0x19d40a784ec96bf 0x10cc2024cc3895a 0x30b46018031198b 0x39440f4cc787ae)))) (q (q (q (w 0x5346354cc981da 0x1bd43d0852a98d7 0xbcc01482008a57 0x4bc5dd420185e2) (w 0x30c07b47a18396 0x152c2a2877281ef 0x1f8411989ee9777 0x3cc4f449ef8632)) (q (w 0x27a647989910a4e 0x28a665c99b0d69 0x258446742818502 0x333e1b7830d199b) (w 0x3192668c3451831 0x147452e4c658ce6 0xf7408884ca99a7 0x132c018840499ab))) (q (q (w 0x4d41864cd787ba 0x4bc26c4cd985a6 0x1d2c2694cdb8ac2 0x1dcc3af83d499bb) (w 0x5e4065817a87ab 0x216e2e9885a99bf 0x26b2670c67b11fd 0x17bc4ba49ad8bf2)) (q (w 0xc6c5f1831c99c7 0x1f40888cac97c7 0x339e088817a99cb 0x18e2674c66b0d59) (w 0x17c5534ceb8946 0x51c0808176954f 0x33be0a6817899db 0xfe01f80cd0789))))) (q (q (q (q (w 0xe8a1cec3470739 0x13b2678c3770396 0x1841ff4cf3934a 0x33d62f58cbc80c3) (w 0x33de2d283d10431 0x9be134826f0b49 0x1cba67cc28f12e9 0x10b267dc33b0686)) (q (w 0x190c18d442d9052 0x1b8e28e86e29053 0xe8a67ec34912e9 0x1c843954cff83ca) (w 0x14543474d018432 0x2cb65968d038cfa 0xc02682c12f11ad 0x1c62683c63b0c92))) (q (q (w 0x17f44ba471980c6 0x342e15789749a13 0x802686c3471969 0xb4c179830d0186) (w 0x27c45058ac3045e 0x1ba43a5867b068e 0x33843fb88f30ffe 0x7342d340c386e2)) (q (w 0x2e6434e42018aaa 0x23fa4f8c5f90cf6 0x1fec561861f0736 0x268c3e288f30f9a) (w 0x19ec2fc85e70f82 0x2e6608681748737 0x25d24a2c9450749 0x1f2a2f4c5eb0bd2)))) (q (q (q (w 0x256448487cb9216 0x1a6a687c371026a 0x164a301c5510c06 0x14444f0469b892a) (w 0x1a42688c5830b0e 0x2352689c67f067e 0x79462d4d159222 0x14740768ca09a2f)) (q (w 0x28ce2918a329943 0x58a68cc0510db9 0xdac3964d1b825e 0x216c463436b86ea) (w 0x216e1b28b0a86eb 0x16da269c36509a5 0x231e2fc8a770c5a 0x1eba68ec083017d))) (q (q (w 0x347e2a781411216 0x347a239c52108e5 0xa3c2db4d2191d6 0x4440bb428f8516) (w 0x349623584049a47 0x1b525ccc1eb1731 0xd2c5704d2781ea 0x94410287d89a53)) (q (w 0xfa422942058bb6 0x1b54102877309ae 0x268c475849b000a 0x81633f8690800b) (w 0x1d8a128c3710d39 0x136c0b2844d0046 0x12f421388d709f6 0xbe2229c49b0976))))))))) (q (q (q (q (q (q (q (q (w 0x6aa26bc3430426 0x8120d5c10b06ba 0x7ac0d545db867a 0x1d8e1c6831c8357) (w 0xe1c1c5820904b9 0x8261ba831d063e 0x1872695c2df134d 0x2c6a696c447089e)) (q (w 0x20c44cd4b1b8d06 0x1dca697c375071a 0x1caa698c5250a2a 0x2f52699c36906e6) (w 0x34d625d84bd084e 0x1aba69bc6310d1d 0x1b9a69cc66f071a 0x2b2209cc17f0272))) (q (q (w 0x2a441da413b8276 0xe7a373c37503f2 0x23620cac197032a 0xdd412e419786ea) (w 0x2b61ba80ac84bb 0x28721acc37506b1 0xdd454a48d986ea 0x2a461ba8ab2943b)) (q (w 0x266a308c3750c21 0xdd4578499b86ea 0x29c61ba8a70952b 0x323f0c3750fc1) (w 0xdd4426400d86ea 0x29d61ba8a74909b 0x4a4b4c37512d1 0xdd400b401386ea)))) (q (q (q (w 0x1f6e1ba87da802f 0x2c12559c37515ed 0xdd45c14ac986ea 0xaf61ba82bc95e3) (w 0x2cfa558c3751561 0xdd45f54af786ea 0xcce1ba8332960b 0x31f24b2c37512c9)) (q (w 0xdd46654b3f86ea 0xdd61ba89ee9707 0xbfa3ecc2d90fb1 0x19fc3ec49ef91b2) (w 0x7ac0fc88208fb3 0x1a26330868897d7 0x3de603813f01ed 0xd4a54dca9b0d2d))) (q (q (w 0x87c4f7435384a6 0x332e2e888b698fb 0xee469dc35b032d 0x65c1da4d3d876e) (w 0x34f415a82bf11b2 0x34fe0338a369a7b 0x65a6a0c23311b1 0x350e1da83b9057e)) (q (w 0xf226a2c1f914b1 0xeda6a3c00d002e 0x25926a4c19712ca 0x352e1dc83b5070e) (w 0xbc26a6c3470d2d 0x346426d4d4f8c62 0xdbc0a088870276 0x34662af85590816))))) (q (q (q (q (w 0x354619d83430e59 0x29626a9c34b102d 0x353c3494d5583da 0x82c10383049aaf) (w 0x356e2ce85a89ab3 0x283c40480f31019 0x3576040817a941f 0x357e36081f31a79)) (q (w 0x16aa6b0c10b1aa9 0x1b0469e45ab8bce 0x35961e888549ac7 0xd841f7899b171d) (w 0xd86418866f05be 0x26121f7c7211a61 0x20c61c9899b06b2 0x35224c2c239134d))) (q (q (w 0x1b046a1835706be 0xae4161825c86af 0xd5e0f9835686bf 0x1ce25c7c69b1005) (w 0x822110c6610442 0x350e17f88e7043a 0xffc22e845f0d55 0xdd64cd83749a93)) (q (w 0xd5a506c1e71419 0x359e4348863105a 0x34d26b4c67d0e65 0x17f430f4d35805a) (w 0x351e0098d469ad7 0x18821c3c38704b9 0xb7c63246218bfa 0xe1e1c5838698cb)))) (q (q (q (w 0xe2e06e80eb0db9 0x2872134c2690435 0x352e6a58a91056a 0x2bf4293834f156d) (w 0x1f5616f87d4956f 0x81c41685f51081 0x209407388109adb 0x97406783369adf)) (q (w 0x1ea431e821d112a 0x8e41ac898d05fe 0x20c4183831b0466 0x35c616f88cd0cde) (w 0x174c4354d738ba6 0x35de6b68d731aeb 0x1ad425884150c25 0x9dc4cd44b18cae))) (q (q (w 0x35e6337831b0492 0x232c3e088f3131d 0x167435e85f70b6e 0xc5c46086af0d6a) (w 0xbfc6bc822b0476 0x1e8c03d821f060a 0x19bc63688bf05be 0x35bc3ee834b183e)) (q (w 0x35c1cc88cd104a 0x19a412387d4931f 0x263c123c5f50cba 0x22e24c7c39901ae) (w 0x39c4094d7b8a9e 0xc2456f83ed104e 0x1b4c25843ed81ae 0x1adc14f823b041a)))))) (q (q (q (q (q (w 0x266c5828b830faa 0x87c1f687dd152a 0x19a432e85f51452 0xb7c636898f1af6) (w 0xe6406b84d50966 0x15846bb8d750a86 0x2302258c0d71ada 0xf4401488dd1ab6)) (q (w 0x4bc07b87f718ca 0x126c4e98a6b0246 0x19ec0c98c6d117e 0x5d440840f781ae) (w 0x1b4e09189d28d6f 0x3dc6b7849b183e 0x126c4e940f781ae 0x1a6432e8adf0246))) (q (q (w 0x3dc06b83990cd2 0xf6420240f79aea 0x8ec1ff83d9890e 0x1ec10f82ff1af2) (w 0xb7c26a87a30292 0x15b42b3879d183e 0x35c12388cd1ade 0x1f563d18a94848f)) (q (w 0x91e1cc8247131d 0x1b7446088d10815 0x19f44658cb90b8a 0xd2c34b86930bce) (w 0x23ac3d388f31126 0xf340ef85830f4a 0x160c3d3893d0972 0x3c4070851f03be)))) (q (q (q (w 0x126c45f88251172 0xf1a070c0d718da 0x8ec106865701a6 0x2a544cd81590636) (w 0x28a410f83ed0fba 0x384334865d0bea 0xb7c6368d73048e 0x2e9a069c39901ae)) (q (w 0x23ac68240e183a6 0x35d2078cb5d0f4a 0x35b425880f701a6 0x31c40aa40d381ae) (w 0xc6c119823904ba 0x1e5c3fe88d306ca 0x82409187a311ae 0x239c3d4863d043a))) (q (q (w 0x13541ae898d05fe 0x48c60540f785be 0xa6410e89ee848f 0x239a14cc2df0412) (w 0x5d414c81bf16fe 0x149c6a288b9048e 0x19ec07b88251ade 0x158406b849b1112)) (q (w 0x1e5c3fe869e8533 0x48c18d88d706ca 0xd6456f82330cf6 0xb7c181869906ba) (w 0x28a41048ade87db 0x350418d44b185be 0x234c29383651036 0xce416f867b0d26))))) (q (q (q (q (w 0x1e443cb88f30ffa 0xfb4258812311ae 0xa64334865d0606 0x35c6b682df0ac2) (w 0x32643ba42998d32 0x35d21f6cc2903f2 0x8cc63e42998532 0x35bc57a8acd0f46)) (q (w 0x35c4668d711112 0xd8444544b185be 0x203a1b0c19306ba 0x206c54a80e70ea2) (w 0x322446c44b99116 0x87c1b084b90b8b 0x19742fa83031452 0x35c16f84b10cd2))) (q (q (w 0x20342a780f086c3 0x359c6a581bf03d6 0x3c6431886d0d76 0x26aa123c2470ec5) (w 0x153c12384b18c86 0x283c1f688690a3e 0x218c33480f11032 0xa641b0886b10da)) (q (w 0x126c06b8d6d01a6 0x6fc1bb88da81a7 0x355445c81750a3a 0x274a078c49b0da6) (w 0x3c44088247825e 0x91a078c0d30936 0x3c408588110936 0x3c448a882481e3)))) (q (q (q (w 0x237467b84bc81e3 0xcf46844299927a 0x1d543e783a10c3e 0x149469887210532) (w 0x342214cc59d0bce 0x1f4c2d1861f079a 0x2c043c4833d0f72 0x157c2ac82990976)) (q (w 0xd862ce85e70936 0xfa405485fb08a9 0x14543ca829908de 0x23041b0892911ae) (w 0xb0446588070b92 0x92445f82a506be 0x97c10e82230396 0x1541b283911336))) (q (q (w 0x8e418f831b0246 0x40c08a8811112a 0x34c24d8d710216 0x19bc420889305be) (w 0x25ca111c0f1119a 0x268c4948ae90a86 0x8ec18b87831182 0x35e42938a790456)) (q (w 0x48c3d1807b043e 0x19bc42082df0936 0x10bc1f48a7a8533 0x2ba42dc86970512) (w 0x1fbc1d0819b033e 0x267c3ae87151346 0x149c53c878d0f06 0x230411583650b3a))))))) (q (q (q (q (q (q (w 0x31944d3898904be 0x126c19c829906ea 0x714420889305be 0x1f5214ccc6d117e) (w 0xd7e420821d043e 0xe643ee829905fd 0x225214cc35f104a 0x43c07f87a3130a)) (q (w 0x1214cc2df0532 0x5fc217801d07d6 0x66c0cf84db0d2e 0x156438a88eb0fde) (w 0x24a43c68783133e 0x126c2938a79146e 0xc24460859d000b 0x48c63688bf1126))) (q (q (w 0x35e42938d3e86bf 0x8ec63a899b043a 0xb7c24d812306be 0x121b0c3391082) (w 0x3194460859d025e 0x224c184833906c2 0xd7a1b0cc6d117e 0xd2c54a899b190e)) (q (w 0xb7c1b082ff043a 0x20940eb866f1082 0x32c53f811e86bf 0x25321b0c4d50966) (w 0x29e4002899f0c5a 0x224c24d83390a4e 0xd2c0024375825e 0xdd411088bf0b3a)))) (q (q (q (w 0xd8463288c1025e 0xa6440881d706be 0x3c44668223104a 0x174c06983091126) (w 0x3c60878a7e800b 0x32c0038149023d 0x35c42b080f6823f 0x216c18d40f79082)) (q (w 0x33d2111c2df0c76 0x258c4638bf3070a 0x8741c38c751182 0x232c1118301041e) (w 0x1f143fe8b1b0ba2 0x1e443ca879711ba 0x2b34466856111ae 0x40c44a80450472))) (q (q (w 0xb7c184812301ee 0x88445f87a91082 0xb7c6a140f786ba 0x341c10e83868443) (w 0x225411c831f0632 0x1ea407b82210206 0xb7c420888906ba 0x15845f788d681ef)) (q (w 0x142e980f68447 0x19ec56688cc81ef 0xce446c86930466 0x88214cc84105be) (w 0x97444a8337019e 0xe1c18d82330472 0x239c31e821d043e 0x1fbc14c898d05fe))))) (q (q (q (q (w 0xb7c2938a79133e 0x3c444a42219082 0x135425980cb023e 0x126c44488250442) (w 0x23641c3899881e3 0x2444585429986b6 0xc1c53c83650f06 0x2bd4466849b0c76)) (q (w 0xcdc066889486bf 0x266418c825d0472 0x87410483870c8a 0xa641af88650e72) (w 0x2224412822101e2 0x174c16f849b1082 0x3c616f85c4819b 0x34c00280f70199))) (q (q (w 0x247c56140059aea 0x34e297879c819b 0x1407bc91710f1 0xa6651888fc8443) (w 0x34621afc49b097a 0x1d044758c7f0dbe 0x2d1c3a9875501d6 0xdbc09a849b188a)) (q (w 0x1cfc1ea43618396 0xf4438080450e82 0x23f448188950a4a 0x35c0818ae506be) (w 0xd7e2ac855f026a 0xa14117801f196d 0x221c09d8cb102c6 0x1d743a5870b0746)))) (q (q (q (w 0xdbc09a8bf30f7a 0x172446043758396 0x1e821bac5e706ea 0x83c17f80d706be) (w 0x1ea42e888cb06ea 0xd8419c833d0692 0x3584408836f0396 0x21e46038d5f1112)) (q (w 0x88446680051082 0xd860a08bc886bf 0x3821bac93917fd 0x320c45c40e18a9e) (w 0x1d3c3c843d58246 0x2ac446b820f1196 0x42c0f5854f05fe 0xf54444835d02ae))) (q (q (w 0x22e426a88410246 0xf560a080e082af 0x35c0df81cd0d6d 0x5042a78929174e) (w 0xd7c45c851d02ae 0x233400288790936 0x75c14c41578442 0x126c6b7881114f2)) (q (w 0x2b4c52c4299904a 0x1fac403894f03ee 0x179c58086970566 0xdbc0e285d11196) (w 0x149c24d834b0532 0x1fa43914299904a 0x16942d18219079a 0x294434b862d04de)))))) (q (q (q (q (q (w 0x1fbc2e888cb0bce 0x1ac3c4899f0f72 0x201c53c8929146e 0x7ec0a08d6f1022) (w 0x22246b181bf03f2 0x21e4603849b0532 0x88446680051082 0x8860ab88250a4e)) (q (w 0x149c1108c0f1171 0x21e424d8157104a 0x78c4034005800a 0x8860e68ba682af) (w 0x24f4384879708a5 0x22fa137c7430e92 0x50464142998b9a 0x16002829886bf))) (q (q (w 0xec214cc2b31601 0x286c52843ed83de 0x114e4888ce0885f 0x174c00244558fca) (w 0x11be3ae87d6800b 0x187a25cc51f181d 0x2e5c59d451f84c2 0x9722d1c68305b2)) (q (w 0xc0c17f82e1043a 0x11b41f4878e8b8b 0x147451a46838a96 0x17f411685b68d6f) (w 0x1b4e2f68ce28bfb 0x1c862978537002d 0x882002c0051ae9 0x112c30f42218a9e)))) (q (q (q (w 0x1c2c658444b8c46 0x34e29b80d28e7f 0x1d462b3856d0f39 0x58a3b1c1d51469) (w 0x9bc66c47758396 0x121c3ce426f826a 0x1e8648582f28f2b 0x29723eac0d70dad)) (q (w 0x1fbc3d687d78a9e 0x20360f38bc48fd3 0x2fca407cbf115d1 0x14544ba4813841e) (w 0x185c50b48198a4a 0x147424d867b192a 0x24f448887a70b02 0x147424d84bb0f06))) (q (q (w 0x11dc2c446178a9a 0x1fcc61e41e383c6 0x12ec49f85809037 0x218e246859890b7) (w 0x28d43c681af19b9 0x3b424d84bb1252 0x72c1b788ee90d3 0x222e3d387d690db)) (q (w 0x236e0f58a1d0771 0x3302473c54f1941 0xe8a477c3eb07d2 0x972485c1e70566) (w 0x1bba15bc2c1056e 0x50443c46ef8e3e 0x8bc1f58a088e3f 0x247e154861e922b))))) (q (q (q (q (w 0x258a49cc2b31781 0x34d417c493f86ee 0x22464c8893d1122 0x161a3bac12f0ee9) (w 0x24522c3c61d1446 0x189c55941438286 0x245614e83188c4f 0x21624a6c29d0c25)) (q (w 0xa5c30949738ba6 0x67c0488ad8930b 0x266601e8228931f 0x9a63c3826911c9) (w 0x1923c3c95d145d 0x2abc5f949a780e6 0x27be16a897493a7 0x1c02507c2a91aa1))) (q (q (w 0x17ec6844a1b98fe 0x1e1e3c389fc9447 0xa0201dc03b0879 0x1b0c5fe42818882) (w 0xefe1df888c887b 0x2f52220c4a118e5 0x196c5f6488d8776 0x28c63378b82945f)) (q (w 0x4e252ec67519e5 0x15544ca41398946 0xb1e16385c494d7 0x1b9a2e2c5271421) (w 0x175c36946e78d82 0x175e2eb85e88da7 0x21b21dec3bd11dd 0x176451145e9825a)))) (q (q (q (w 0x168e1bd85a28bb3 0x882436c34f13d1 0x12146a34221825e 0x23be0e58810890b) (w 0x58a4f4cb550b71 0xf942024a1183ae 0x15b45ca43e582f6 0x1e1e3c3839e9447)) (q (w 0x202253fc0e7102d 0x2822404c1df03ca 0xdd609a83750c6a 0x79c23b8a4b1215) (w 0x292e53f880a8c6b 0x29fe15782a90e5d 0x1df254ac371108d 0x135e26b82f9042e))) (q (q (w 0x1cb2190c32102c5 0xf4265477d8de2 0x2abe2278cf8807b 0x283e1cf8a0f0745) (w 0xa4c12e4ab386d6 0x2b4e3ba88888527 0xdaa3c3c3770f0d 0x354426b4ad9855e)) (q (w 0xe7c56c83a4960b 0x16a601185a895b3 0x2acc56c824b1aa1 0x2b6616a82f29567) (w 0xe92585c1051129 0xd0e1a182f904c2 0x3e258dc41d12e9 0x1bee60386d10df6)))))))) (q (q (q (q (q (q (q (w 0x30025bfc2b31005 0x1e82513c163144e 0x1c0c380899111d6 0x1d0469047a182c6) (w 0x95412b83969707 0xb6c06281b8872f 0xc3c31989e8818b 0x6e61ba86371412)) (q (w 0x305216dc135144d 0x4bc3d0430f871e 0x6e609a81b886eb 0x1642187c60f061d) (w 0x32c08e460f88fa 0x24ee49d8cd88c67 0x1dd24f4c41b078d 0x204a504c36f1436))) (q (q (w 0x1f2c4d8481391ba 0x1f2e1c181411212 0x24265c187a50fad 0x23f24d8c1c7102d) (w 0xfa449248fd83b2 0x17e46094a1b8bf6 0x3a406d86dc972f 0xbb61768bf29783)) (q (w 0x16a652382170b51 0x1f2a523c4750c39 0xd1464647cb8ac2 0x15840a08956978b) (w 0x4cc1f584dc9793 0x128e2518ca697ab 0x29ba34dc1f10d35 0x1dc25f6c13307d6)))) (q (q (q (w 0xd9463a4bef80e2 0x2a5654a886097e3 0x184a5ffc3451969 0x15ac2744c0b88be) (w 0x19d4549864d1827 0x2ca62b58b289853 0x2312632c07d1a45 0x1294274497392e6)) (q (w 0x1fc43ae8c4298db 0x31ce5c9834718e3 0x58a63ec64109d1 0x25ea0dac1af036a) (w 0x19744bd4c838cb6 0x32360768162990f 0xaf2650c5e71655 0x161215ec3b3066e))) (q (q (w 0x1612653c72f13c2 0x23cc34b4cb18aa6 0x8b44074cb98bce 0x186457e43818702) (w 0x96c0c5461981e6 0x18dc16b8890901f 0x1df63be80929123 0x20a2407c015101d)) (q (w 0x159c69c48298c76 0x33661f884e895fb 0x2cba671c5690c1d 0x16f41064cf391ba) (w 0x33622dec4e90cae 0x15a45ca4cd98ad2 0x322e33a8c8a972b 0x19c427486510b81))))) (q (q (q (q (w 0x33de4c88c0099eb 0x304a63ec63b18f9 0x191453e4c138cda 0x13bc283857494fb) (w 0x8c260450789d6 0x1ec438580eb02d2 0x58a2bac7a7127a 0x6e200fc167003e)) (q (w 0x1caa0b3c22f07d6 0x33e65fd81b99646 0x341632186551859 0x12ec0238023077d) (w 0xefe0b181690982 0x11ea025c04b0b71 0x352153c2a70552 0x130625682e7029e))) (q (q (w 0x16e6324865509d1 0xce41a588670605 0x174c427486785d6 0x2d2e5a587529a0f) (w 0x1a4c684c67d0da5 0x342268cc523164a 0x176430e4d098cfe 0x7cc50e83b49a43)) (q (w 0x55606581549a47 0x2fba49dc2d31275 0x23641634bef80f6 0x34c63af872a858f) (w 0x20aa69ac5d30791 0x1a5a69fc8410ba6 0x319a6a0c4cb0a1a 0x3502105c2070416)))) (q (q (q (w 0x20b22d0c3cb0b42 0x14dc620420b8416 0x11362268974905b 0x19b423084671925) (w 0x31060718d2688cf 0x338255ac5331569 0x15ac2cb4c938706 0xdec59d4d278d82)) (q (w 0x16dc5c685b486f7 0x2dbe2888b6e9677 0x327a316c62d106d 0x85c4c888dd14da) (w 0x29b62b58a52906f 0x17e433d80cd0c3d 0x14b42ca40cd8bce 0x12dc34b4b8d8aca))) (q (q (w 0xacc0f083a4896f 0x350629a8b0e993f 0x2d9a617c2d3185d 0x34d444a4b678a1e) (w 0x37407586da9a6b 0x35163af8b3a9a87 0x352e1da86110771 0x32326a8c6630991)) (q (w 0x18bc5284d55839a 0x285c31687889abf 0x84c6a7462d8976 0x329250bca55069a) (w 0xcd45f14ca585be 0x15a461a433584b2 0x35862b28c349a9f 0x136a49ac1f91269)))))) (q (q (q (q (q (w 0xe3c1b14d638c5e 0x133a1c7c32d04aa 0x17c5664d678222 0x1daa6b8c2df15ea) (w 0x2f623b5c1450292 0xa3c5c34bd98226 0x1bbc0364b878b3a 0x600180010432)) (q (w 0x5c001c00d1a69 0x159c036c487167e 0x1ae42ca84d10b32 0xdd607683748ddf) (w 0xbdc31886371429 0x23cc6ab46e58dca 0xd3c30c4a159322 0x25d259fc49b0c33))) (q (q (w 0x174c4664d578a52 0x35d629085889ae7 0x8a26b9cd7310c1 0x132a114c0410b5a) (w 0x8a611485cb1332 0x1e9a01ec0410079 0xaec50e4999942a 0x251e1a38946942b)) (q (w 0xbc4561c6311585 0x1ef43dc86e90fda 0x2e726bbc5e717e6 0x118c2754b9d894a) (w 0xd34098446388be 0x14e4298800c9af3 0x19c41fc8a869af7 0x178633185e087f3)))) (q (q (q (w 0x642431c53310c5 0x12a42f041918a0a 0xd442f786968bc3 0xee13e803a950f) (w 0x76e1a581db0749 0xbda6bec56518b1 0x1ee437487ed1586 0x35fe2f38bf30f7a)) (q (w 0x13326b3c3dd1acd 0x41c2664d818a62 0x2ada6c1c6630952 0xbe255bc6310c6e) (w 0x2d426c2c26304c2 0xfc40064b518a9a 0x18c45024af795ee 0x2b744d64d87999e))) (q (q (w 0x11543484add819a 0xee41db833906ca 0x19ec2f38add054a 0x104429b809e95bb) (w 0x2bbe1598aee813f 0x273a50fca1f03b5 0x244c52849cf86ee 0x21126c4c67b11aa)) (q (w 0x1fcc67048458ba6 0x273e1a589ce8fe7 0x18c45b54d8b8a4e 0x2a043564d8d940a) (w 0x363e2ff88189503 0x36226c8c39b1629 0x1e945844d938aaa 0x1a0453b4c7f98fe))))) (q (q (q (q (w 0x1da43af86f70a8e 0x1d7e6a2872a8a8f 0x4723b4c9570ea5 0xddc4d74d45800e) (w 0x36562f38b2e935f 0x365e28e849b16e5 0x261635689850765 0x366624d851d0441)) (q (w 0x20f60f5883d11b5 0x236e47b862f16e5 0x24442a3c5471675 0x28544264d9b9346) (w 0xba406a484d9522 0xba6068865681ab 0x2eba50ac3210b11 0x24044744baf8cea))) (q (q (w 0x358e6b1869291d3 0x115e22d845711d1 0x25d26cec66718d9 0x18dc4ea4d9f91a2) (w 0xdc4128830d13ca 0x11dc4e349d58cf6 0x2f1e2aa8bc6938f 0xc5632a831509e5)) (q (w 0x10126d0caf709d5 0x24141284da380e6 0x32f60288cbc920b 0xcaa5e1c07d1785) (w 0x1034634432b85b2 0x18ae354862a98d3 0x362213fc27f0149 0x19b456446a98ac2)))) (q (q (q (w 0x30761fe8c1c9593 0x19d4173814f063d 0x2bfe0888afe9b13 0x2e72679ccf30f9d) (w 0x25bc30e4da587ba 0x268608689a092df 0xf126d3c39b1249 0x367461c8c2b0196)) (q (w 0x30e60078d449857 0xfe264803f0a15 0x30ea6a2ca1d0761 0x196c2644d9d8d0a) (w 0xe941b98cfc9b53 0x33f60f28b3519fe 0x12946028c2b130d 0x36b60f885929b57))) (q (q (w 0x2cc646e88f31661 0x27a679ccf30c3d 0x27e0f680090212 0x24fc534ca691629) (w 0xb743a6877e927f 0x14422382b308f2 0x16dc6d38be514be 0x19ec2ce85f90736)) (q (w 0x193c18d40518bce 0xa4a16ec66f0d6a 0x3212149c32d04ee 0x25c221432d83be) (w 0x4ac36a409787c2 0x14d46514125824a 0x12bc4e1474d83e2 0x8941f185ae895f))))))) (q (q (q (q (q (q (w 0x158435043e38cc2 0x28a43f08ade8b5f 0x45469a46a185be 0x3cc2e241038206) (w 0x1e2c40b41158f16 0x1ae464345c5909e 0x40408884128eff 0x14b42998d468827)) (q (w 0xa1c21189748f17 0x2c8c1d2839f0d2e 0x34fc0cb442397f6 0x29b63368a6c9387) (w 0x188667c82a90c41 0x2b7e29685330f39 0x126c09a8a5b0621 0xc3e360830e8623))) (q (q (w 0x25fa3b5c14d0ed5 0x7e4693497f8cc6 0x2bf63428afc94b7 0x3582233c46508cd) (w 0x15c422b4bfb8956 0x30e1e080c288af 0xcd21e0c149191d 0x15c4474433585ca)) (q (w 0x4561a7811491d3 0xa9a350cd590d41 0x153c63f424f849e 0x287e1a58a1e854f) (w 0xab24c7c1c3131d 0x2c84211424f849e 0x2ec14a80b2855b 0x2adc30c42958182)))) (q (q (q (w 0x2ade24184688847 0x1db2571c25515c5 0xf1e1e283c71916 0x13de33e84f70d25) (w 0x1db6581895d1885 0x95c12c86131461 0x31fe33d8a509643 0x1dc2491c34f1245)) (q (w 0xc32642c1470296 0xbfa193c327064a 0x15ac61a4c8b821e 0x32ec1284c8f8cda) (w 0x3122651c1d706e2 0x2d2c6284c49820a 0x16be1bb85ae9697 0x90a5accb590e79))) (q (q (w 0x139454c831f0b7e 0x1d2c3fd89048487 0x16fe1b887c90f8a 0x279a482c2d313f9) (w 0x18254cc1e10566 0x5e41f284e508ba 0x125404185970b32 0x1862e385cb03ee)) (q (w 0x13bc10482550485 0x1e6c02084048487 0x1e6e2e582df0bea 0x2622628c5351821) (w 0x195444b8b7b0d4a 0x35c52748978b8e 0x2a0414882ce949f 0xe341db83b504ee))))) (q (q (q (q (w 0xa4631e8b6084ef 0x3172167c6411921 0x12b45754b618296 0x225c48c4b7b828e) (w 0x246663b814d05be 0x2f3267cc9bb17e5 0xc0c1828339041e 0x27846ba4bcd8bce)) (q (w 0x34442a585450816 0x349e086817a9a23 0x356623b81d10b11 0x76a6b0c6bd1259) (w 0x7d44e441db8566 0x21be37a886e9aeb 0x2cb26d3c1e51639 0x107c39689750eca))) (q (q (w 0x2cb62a68d0e8ecb 0xb6619e82d916d5 0x2f8a1f0c3e10995 0x350c3964daf853e) (w 0x36c62938a429a87 0x23dc3d886311849 0x30960e9851d16ba 0x27aa4eac91113a9)) (q (w 0x19ec1bb81d30aaa 0x225c32086769b67 0x36d6333814d09de 0x250c3d3862f13b1) (w 0x2bf23ebc54f0fae 0xaa467e49438d82 0xd2c156858893b3 0x7c1de42ad8a46)))) (q (q (q (w 0x36da6dcc4dd1b6f 0x734470812f0946 0x1ddc34b48e18a9e 0x213413b47778056) (w 0xab213bc6c106ae 0x10546ce435783be 0x2116422886a9b3b 0x1184435c41b15ed)) (q (w 0xb8c07f8c309b6f 0x2ac655888449b77 0x10a246cc8d91089 0x353c0094429884e) (w 0xac4374d4f97f6 0x19ac34286ae8057 0x148c28e881e8cd7 0x4dc09e86fa903f))) (q (q (w 0x251c4fe8b6b0052 0x97237dc36f05a6 0x15c456a43318662 0x36f660e8d3495ab) (w 0x21126dfc53307c1 0x18bc4ee47dd8fba 0x1e9c49e834f13e6 0x21724eec51d0b12)) (q (w 0x2eca6e0c5cf0ba6 0x5ac1834bb38706 0xb7c1d483af1862 0x36726e1c669190e) (w 0x147425d4dc58ade 0x304462484169b8f 0xcd619a85030bc6 0x26e469a81171b49)))))) (q (q (q (q (q (w 0x34fc2528b43066a 0x19a42e5820d0cb6 0x45c48d43358b8e 0x140e33d89ca882f) (w 0x23922f1c0ed192d 0x1c044c887411af2 0xde424f83d10e06 0x28d44478c8d06fe)) (q (w 0xb4c0e6812d15ca 0x26a248dc51d01da 0x239c42747458e8a 0x272e4298851108e) (w 0x272c30c81f3102d 0xb4c42788510936 0x18dc4a04619908e 0x3b464686b70e06))) (q (q (w 0x190c12184ec9283 0x90e33489770c82 0x1a142b781891305 0x7cc29a85948313) (w 0x19b42b78c589397 0xd3c29389bc9893 0x259e2998966992f 0x32ac6bccb611a69)) (q (w 0x2f3c69a4da5973e 0x198c5998a669b93 0x3fc0a38c1e94cf 0x313425687789b97) (w 0x31bc5638d3505ce 0x33aa3bcc14d16c2 0xfd42ea4c4d85ae 0x31be243853319ae)))) (q (q (q (w 0x33ae0a8814f1a69 0x14fa6e6cdc11195 0x31b62b48ce318da 0x11a61f8856908d1) (w 0x103420a83f118d9 0x373e567884498db 0x53c5468d7d15ed 0x344c4ba4dd18cea)) (q (w 0x2d265a488449ba7 0x375660681c71769 0x238a279caf709e5 0x26642c14dd78676) (w 0x1d543188a409333 0x108c40b4a07940e 0x18c45c94423909e 0x376633d8c729483))) (q (q (w 0x137251dca3b19fd 0x2d5c5594a019402 0x19f42a288f69567 0x290652082f296af) (w 0x218413bc1f304ed 0x2bea67fcd3f1092 0xcb407d4afb8cb6 0x7c0b188d70c5e)) (q (w 0x128c3d8870b174e 0x7942c187a511d6 0x36f66758dbc9bb7 0x26926eec6dd1a21) (w 0x8fe6de8d35047e 0x2f3c0a280771a69 0x36f60f4817502f6 0x179c46e88f313c5))))) (q (q (q (q (w 0x377e0e58b4693c7 0x1e1a6f0c3470ed9 0x257446947878396 0x222e49e888a9bc7) (w 0x25d2156c4f70559 0xb3c26644f78652 0x23cc2174de58cb6 0x2112217c5e711ba)) (q (w 0x196c5f44035806a 0x211408c8b6497d3 0x346bd83e096cb 0x23cc3ad8bf887c3) (w 0x2fe61a487030e12 0x2daa6f3c36705b1 0x29546e94de986de 0x37ae4dd8c7e9ba7))) (q (q (w 0x30526f6c14b1a69 0x197433b4c158c16 0x37b66f68b7c8cef 0x2df2533ca671089) (w 0x37225becded028e 0x42c1ae8cab159e 0x27aa6f6c1eb1366 0x27ae2aa8383038e)) (q (w 0x29c653a8d3b14e1 0x278a69dc4a71b01 0x23cc2f38b310b42 0x278e61888448b43) (w 0x179c4798a9b0e9d 0x43440b4a9b8a3a 0x74c0a08b6a9863 0x3606169834706de)))) (q (q (q (w 0x32ac0858bb91b91 0x27a26f7c1e9108a 0xf464849e9801a 0x212201ecb130236) (w 0x9e40524b139aa6 0xa052c0bf0176 0x1c8429780038026 0x5c00142798a6e)) (q (w 0x1c862478dac8007 0x2fd24f4c01313d1 0x1b4a289c5450a26 0x1d044d445ff8bfe) (w 0xcec4fe4bf58e6a 0xc861908b1c8677 0x30ba58ec2c916c5 0x24dc6004b6386de))) (q (q (w 0x7344294c918d22 0x1bbc51182789aa7 0x116c54e46ef8d72 0x367461d86ab081a) (w 0x288e4898b1e88b7 0x1d544674a9d987a 0x85c3b24dad90da 0x2f945978d131a5a)) (q (w 0x179c58a8bf30702 0x1f0c46e85f9180e 0x29543fd87d30ff2 0x30f43fb88f30cf6) (w 0x2cc425b82f28ecb 0x249225bc99111e6 0x149440c85d91a5a 0x179c34b85db1a06)))))))))) (q (q (q (q (q (q (q (w 0x188c21085d89a27 0x7cc56e4df18c3e 0x1d9c130836a95bb 0x2cec6708bf30c3e) (w 0xdb448887b70fa6 0x24843f287eb0fda 0x17e41cd859d18fe 0x2eb21b5c67b0bce)) (q (w 0x2b0c25b47678b3a 0x338225bc5e711e6 0x25761bb8c4312ba 0xe0c3a587ff19c1) (w 0xdc461749a99352 0xb4c1b889fc9587 0x1f942388d9a9be7 0x17e42f38a511242))) (q (q (w 0x31fa6cdc67b0b3a 0x1f0413188f31032 0x8ac58a8aa912be 0xdf463e882907ce) (w 0x150c2b18365070a 0x151a131cc3d19c2 0x366c290857b12de 0x19ec2ce8c3d0c06)) (q (w 0x2cba1c2c5f90bce 0x7b437745478796 0x25be0e588488af7 0x351a554c3e71595) (w 0x16642ca84870aca 0x19b46ce4acb972a 0x37de32d89aa9beb 0x21126fcc35d1089)))) (q (q (q (w 0x39c3b14dfb94e2 0x129466c47638936 0x159c6ce4dfd8cce 0x23ea6ffc5c70cca) (w 0x211c36288610f96 0x23ee32d8b9b15f6 0x179c30c86ef0845 0x173c42e85cb10aa)) (q (w 0x23ec42788510936 0x38061b2882e8c33 0x205c540834f01e6 0x202c2bd806103f2) (w 0x1b142e788510c32 0x18f447d884f0cca 0xc245cd865d108a 0x2c442b58c3a8af7))) (q (q (w 0x108a30cc6410c7a 0x15ec24d884719fe 0x1974422861910a2 0x213c2e383991736) (w 0x21542f3869911f6 0x217436286650b96 0x9e456544238b9e 0x1fdc436881703e6)) (q (w 0x1b142e38857187a 0x108c43088fb109e 0x2a1442285cf10ba 0x165c2018c7c8af7) (w 0x1b1440581f912ee 0xf9c53482628807 0x2a0c2e58c7d10aa 0x212c20189a9108e))))) (q (q (q (q (w 0x21742e3885710b2 0x218447d884f0b9e 0x98e54288450846 0x98c2a185690af5) (w 0x215456e881684c7 0x25ec422865910da 0x23ec42786c5190e 0x21442b08c3d0fee)) (q (w 0x2174211886104c6 0x2e942e388570b9e 0x108c43088fb109e 0x30f2131c26310a2) (w 0x1c8c13444038f6a 0x98c6a942698db6 0x2b3c5e783c88847 0x36ec4d889b30216))) (q (q (w 0x15ee0df826310a6 0x214c2bd835d1361 0xaec41e457b84c6 0x74443088030d76) (w 0x51c4238851122e 0x20ac50e83c91066 0x2f3c08a88171836 0x211419c86d701ae)) (q (w 0x98c429851d0af6 0xaee21181bf1016 0xaec32cc07717b5 0xce436b80d702f6) (w 0x15ec42281bf0a3a 0x98c42984231016 0x42432c817a8577 0x4260df826310a6)))) (q (q (q (w 0x35c5b0892910a1 0x337c0bd81231a6a 0x214c2be80831aea 0x29d22bec1bf04c6) (w 0x155420146598d76 0x200c2be865910c2 0x205c15d810903a2 0x202c2bd8845022a)) (q (w 0x215c41581bf0846 0x14742e7885d0b8e 0x2152084c26310a6 0x212c6cd82bb8b96) (w 0x14742e3885710b2 0x108e2aa89308807 0x21842bdc5f90cf6 0x215c41586590afb))) (q (q (w 0x14742e7885d0b8e 0x1966084826310a6 0x19ec49885510805 0x205c4308a970bf2) (w 0x211432e835d1356 0x21742e388570bc6 0x98c429851d0b9e 0x21821aec3390212)) (q (w 0x98c429851d16a6 0x1f540bd45518212 0x1aec5388083108a 0xce41ae880b0aa2) (w 0x214c28e882b0cb2 0xcfc690435d84c6 0x1b7c50b8b6f096e 0x19dc42a88450bce)))))) (q (q (q (q (q (w 0x212c35d86650b96 0x1ec437485c710ae 0x1eac3e987a711e6 0x214c28e81090b12) (w 0x15462e7885d04c6 0x19ec64a86030805 0x171c42b88610bf2 0x11dc2c487a51222)) (q (w 0x1474084835d1006 0x173c42e826310a6 0xd7440184770aa2 0x98c42985cf10ba) (w 0x211c091824286bb 0x246c23b832110a2 0x202c40180ed1b32 0x45440b81eb03de))) (q (q (w 0x172c32e8855108a 0x216442586bb1356 0x98c42985c710ae 0xd7408485cf10ba) (w 0x21742e388570afa 0x98c429851d0b9e 0x2d5451c41098212 0x213a121c22d0bfa)) (q (w 0x21121aec1091bee 0x43452b4403945e 0x74440588171006 0x98c42981cd038e) (w 0x15460df8109109e 0x172c46e8d9510a9 0x21441e58c950fee 0x215c2fc89870996)))) (q (q (q (w 0x108a2bec85d0b8e 0x17e442988170a46 0x218433d85c710ae 0x214c28684228c07) (w 0x19ec2e388570bf2 0x98c1ae855110c2 0x2142211c5cf10ba 0x1c2c3c9833511c2)) (q (w 0x11c428887ff0ff2 0x8044988c3d108e 0x202c42285550e8a 0x108c2be810d0232) (w 0x17e433d85510c06 0x424427835d10c2 0x214c2e3885710b2 0x4262e7885d04c6))) (q (q (w 0x8061c2891318fd 0x1f8c21983f71b45 0xf5c2528b3d0992 0x25ac47e880a84c7) (w 0x4344e2433581ae 0xe166d2884486bb 0x108e5298c1119d5 0x133a2a8c8651089)) (q (w 0x351a2bec63d0c9a 0x8bc6a14603890e 0x42442f4659845a 0x17ac28f85a48d8b) (w 0x121669d84848a3f 0x30b46638a8b0791 0x15466245eb894a 0x2b9c1eb85eb0992))))) (q (q (q (q (w 0x1294588866d1a8e 0x2c4c6d845eb9722 0x2172391c849102e 0x212406187b58b9e) (w 0x217c2e3810910ae 0x1f560968dde8187 0x212440b81c50e45 0x14543a089d49067)) (q (w 0x2b941a487030e02 0x72c3ea82d902c6 0x4645898b4685b3 0x35c0968ac3108a) (w 0x37ca3eac3990706 0x1f54405896b068e 0x202a3eac84f01ae 0x1f540e581c51862))) (q (q (w 0x350442247d5909e 0x1f54362884890cb 0x4b41c182d88fab 0x212c42f85c710ae) (w 0x1b1442487d501ae 0x42c061884485b3 0x1b1441982d91016 0x9c65b40c38faa)) (q (w 0x26d425f869704e2 0x24f447981370616 0x1d5466787410e1e 0x18c4317867f0ea6) (w 0x214c02289fb189e 0x43c32e8b9b0792 0x2164425884501fe 0x215c1b7886101ae)))) (q (q (q (w 0x714589885f0b8e 0x149c06186c51092 0x2c4c0e28905102e 0x21241b780d7102e) (w 0x52c4ad42718d8a 0xb64629885285b3 0xbcc42889910eaa 0x21141698347105e)) (q (w 0x35c138810b17ba 0x1b14424836f10c2 0x147457242718186 0x2f7c5fd860285b3) (w 0x164422b85e9108a 0xc2e2b5866d0d72 0x12f41de85cb1ac9 0x214409d849b1206))) (q (q (w 0x217c2e3830b10ae 0x1454292893d0e82 0x2b9438187010a1a 0x4b4430885902c6) (w 0x202c0e582d910a6 0x1b14424836f04e2 0x361a09dc0d70186 0x149c57242d98bce)) (q (w 0x202c0e5813b102e 0x21241b780d704e2 0xb6442e413b8d8a 0x21240e5812d06de) (w 0xb6632d8b9a84e3 0x30c185c86110be 0x2112061c13b109e 0x2c4c1a385e98232))))))) (q (q (w 0x4b45a346039092 0x214c0e9836f01ae 0x213c30188490186 0x25aa3eac6c50276) (w 0xe7c405875519ee 0x214c0e986030faa 0xdbc09d884f0186 0x30e06b86c51092)) (q (w 0x4ee6248c271a8d 0x19b4616830d0246 0x30c3d78851094a 0x1f56422866306de) (w 0x143462a8d1f10a1 0x1d043ea86310d26 0x2444478886111d6 0x3eac80b108a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1918659562391637983241),(1,14631420108),(2,761166616981053492),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,1261025489527685125),(21,262470492258846274375257702421),(23,130868728892618215167950853),(26,9482513769126442344500),(29,108312969576589),(30,1098999269653127301),(31,340322912878049595222002457726033773895814),(36,1324087980348203017),(37,13208332681416278089735),(39,1612345298024325127),(40,2576145825246207169560265739567169),(43,968374535467376775),(46,13825794191),(48,1153058408905253009),(54,123709689569486),(66,16644120592),(75,71334740884036637108084869),(79,1013422626637553797),(82,515044717463179285298995593348),(86,4422080338314117699579800034803847),(92,53198639728292136364343429),(97,11275509815),(98,3468280650071422443539),(100,130869245464505973024653331),(102,4685981958111746293808),(105,1117016417478754461),(106,7748474768760792842387),(112,3579082729299630366742),(120,74356059200793093166407842),(123,1116992771669549141),(125,207993875794555023565875363844),(129,99516339626118),(132,16711688360),(138,5704687645),(143,7822243731756700311687),(146,1787965337627713540),(147,1396149973036507155),(152,3456759802610970293228846808983953707041439748),(156,15827698255900113534995),(157,77078097766906257284071574),(161,3800421137435417001991),(170,963853893275656326),(171,1116971878934913049),(172,1121500773102297223),(179,463918594066161671),(196,631415919036265032420110344324),(200,121508518387858),(202,11806335077677747380245),(203,1148524020670759074),(211,1013430876867518624),(212,8117436686676624883865),(213,68916889154720540321357977),(218,1261060126694121492),(220,119697676144776449953742892),(237,1441214007527841809),(241,12987016787981905371153),(256,2576145826152975343767180265832514),(257,1324087980348203014),(258,208914457526331),(260,9076667379610442629270),(261,117108928356404),(262,15436906723),(268,1315079681447600132),(269,1315106069726666756),(272,436899747228958745),(273,572004987136622614),(275,1026915284316102788),(276,9187469457735447543973),(280,1459221259950268420),(282,8265100717857529208985),(287,8523364136589078970500),(288,105014636109975),(289,34155954874775461760983065),(290,1035927981128999046),(291,572004986935320601),(295,18611342099260499994968268333807779889),(296,14093884496544365289527),(297,1751958533056086060),(302,102266259734690),(305,4949462606322997662134701097451673),(307,208913383694381),(308,51177306289149382257757807293560307716),(311,17614299400537759427590288122937810964),(312,594269253494884939469779345433),(313,130870204740245898366582796),(314,1026918033095172228),(315,631423777828900811304695251101),(316,123709890871453),(317,73751559406503730701631636),(319,918838238302544004),(320,130302598054029),(327,1612345298024652847),(328,138000857333908),(329,105016045478050),(330,62871743399174749788635270),(332,279804977649934889141087240209),(333,125355601207437),(335,1108016912255041711),(339,3579082729298288107545),(342,517287690242252263013759275439646008672285),(347,837766848812695697),(349,16711483492),(350,5192915901399372249449100794413210),(355,73751596254952032952402068),(359,116010624778388),(364,140204444491989),(365,26296350433634148407255060),(366,9408911456361728368806),(372,75566940623001156504969363),(374,107598382906348208862437427),(375,1866130252360779871084523250941964),(383,103366241058964),(387,1107989974220185750),(389,123709353689214),(391,1148541613930717359),(392,26297272838396777641328665),(394,74357129229051205103542439),(396,104465886920854),(400,29319587432452852163985428),(403,1396149423549374486),(405,124826092160020613624684570),(406,549492487161913373),(408,1130507421997170850),(409,77378373745324965554774164),(410,5679490681911733447332183637655581),(413,19647332230744382502076436),(417,96725429056282854917668884),(425,262462633392378466706752110620),(427,7708187255892936311700969948192797),(428,851279847053607069),(430,117111746961561),(431,436896998315532343),(432,1540284404713824311),(437,314470926044064373018119028801),(438,1612345298024800335),(442,28412966877251568299933721),(445,1720444884026351671),(448,38387896273771052065546287),(450,118208238657588),(451,869299743725289634),(453,15089819494548301324294),(455,1148522921024938140),(459,139650796011693),(461,13245334264205454123073),(462,1441187619047645232),(478,262474421489161483201370275844),(479,56497869158019043824780075127055523860),(480,968374535937269895),(481,887298196832829572),(482,896305396087570564),(483,64985740238497216365363254),(484,92368775725188),(489,1459212463857246212),(490,3579082729299630366775),(492,1013422629388877957),(496,8043739796118229385349),(497,8707894651364148945029),(498,68916926115772027462951048),(502,7121298999746992775313),(503,10810269459887294103618),(508,1040455223410835663),(509,999917328669024391),(511,1035945575865442438),(513,9445854479155769581620),(517,15053020595190753755202),(519,923326993851793540),(521,7859245309593845407878),(523,1098995421160906885),(524,85771571437601),(525,119860593524899),(529,74357129251578551102529693),(532,208915397189701),(534,2211017883516157902312198535028742),(535,1878063173799215172),(536,126941195970631135958433804),(542,1121528813467713696),(544,188022595969049),(549,1657386792527716400),(550,2150170653798176453410861072367660),(553,1860056472676524094),(554,1715941284600668222),(555,1153061706769506511),(557,42540468498610616544949476626693521564),(561,131406069620886),(563,9408807865323961368719),(564,8781663607213365256334),(567,3023169),(569,1585320400316006417),(573,277330608654923736974124138512),(575,136355616866513),(578,4949465080691697556895341562986641),(584,72845344589573134576918664),(593,1540282755445891091),(599,74357940935342691024519315),(600,140204444229811),(603,15385093519762700861493),(604,3579060210201981804573),(608,968374535534575763),(611,127008023158934),(613,120960574849172),(616,1153045214430617760),(617,1396220893684228149),(619,51177428023221085793878941840464576518),(629,122060220711062),(632,123709488226454),(633,609133602755144512689226924182),(635,2150158270771006118244576347389979),(637,1531276106215890964),(639,129661795582611912733114394),(641,572016532612694076),(643,76775866352537745550262422),(647,1585320401255964704),(649,3579078225696647258134),(653,12987016787981436035104),(655,111234309995293603084910637),(661,2150173130585465956269840052797468),(669,123160135106716),(672,4501491996077509025817),(675,1603389776487833701),(680,1098981675117879348),(697,139653010940118),(698,13023815693936053395461),(699,136349240860804),(701,4685981958111478120480),(702,138003005079700),(707,34156213174251582665654304),(719,131957302001836),(720,15385543905565840547900),(721,4685968444562810036279),(723,314473646385412920766806753312),(724,881497936505247464562423439365),(725,1603343596529418276),(727,4685968438514355142688),(732,122060220711091),(734,619044377583634487889329012914),(735,13245334262553636167702),(738,954855490448695346),(747,279807395833728110513388732462),(748,279808000370424893023302664236),(749,208914457567291),(750,1121500773102297238),(751,1144046262788341934),(752,117111143178387),(753,436895897126084633),(756,117108525670452),(757,9408938474112745521320),(760,549494686453735501),(762,1121496924677243028),(766,13208377720165357772847),(767,314470926228558829303919755310),(769,959372285021691965),(775,1153045214564942031),(776,105015844151461),(777,1080995317645164718),(779,4685981954812272091156),(780,633902378212016731488876503255),(784,539070414997285359554971246174053209743392),(787,9408947495604309074082),(789,633902378027508749007809142960),(790,32644723786275777511981076),(793,6641530511650326749316),(794,4169401060404111065105),(796,1878068121400131634),(799,124806717800596),(805,77380661366797577248817318),(809,968391031027835033),(812,17614360242809067532637432951517421589),(815,125908847091925),(821,9445881510652762874046),(827,140754200477877),(833,34155954870289456265691158),(836,8449478080004806123673),(845,1013431976714281105),(848,74357940782199410422628500),(852,4685981957011630907447),(856,1153061708313116862),(857,963869838073323654),(859,29319587441460051418726420),(866,1581224),(872,1751936540138848260),(873,34156176199688194714189870),(874,1787965337157812228),(875,414377898989232148),(876,15237379929192538488851),(877,1823994134176776196),(878,1842008532686258180),(879,229254953082957),(880,1878051626175340564),(881,436895897461628953),(882,3394583748519789887508),(883,631417429234187251788138356884),(884,3547445),(885,572004985794330656),(886,2435051291319650533380),(887,1148554809277939869),(888,3318029),(889,3350797),(890,14352044320389790793794),(891,14499618272979467206722),(892,14942340130748496445506),(893,207993573858369639870999265304),(894,1612345298225864751),(895,3350805),(898,3449113),(900,3514649),(901,3547417),(902,3350811),(903,3416349),(904,1866192158128120523177374324523020),(905,3514653),(906,3547421),(907,3383583),(908,1108003719927357575),(909,3547423),(911,136351656370199),(912,8302034753246612136081),(913,58034638150142333358104608),(914,3350821),(915,3252519),(916,124825649582289029129879566),(917,1783483730447679532),(918,1819512527466643500),(919,1842030525603495980),(920,124826092304153396034289690),(921,126035018123768025208995866),(923,2398355982999265525792),(924,1098981675453816996),(927,1950106471769513992),(928,3383607),(930,572010482681421849),(933,3547447),(934,1153045213960446097),(935,15385093519763506372644),(936,1148554259522642124),(942,3547457),(943,59485184138905808780496886024922054700),(945,27808503967427209403219985),(946,314470926044064373018252992565),(947,34155954888306602816315445),(948,11843381704155617222678),(949,824242854582845526),(950,572004985794428953),(951,1035908187637710950),(952,1008886589873487968),(953,14610298737421724516418),(954,1261055728781828116),(955,940868585405899398612125188117),(956,118209782218905),(957,14020556937442922496060),(958,262466260059102798556430442500),(959,1148554809278128309),(962,1878051627853185084),(963,38386863053417298377515028),(965,1013431426489106600),(967,29319919505397767626555414),(969,3449175),(970,1117016417277452494),(971,3514711),(973,5050924168919885556009171296616581),(974,136354073264332),(975,3136239255646682480669),(976,232759023736076107084845989908),(977,1116993323170717828),(980,846776247090651269),(982,3514721),(983,1396163717603188786),(986,16711483504),(987,3449189),(988,3481957),(991,3121511),(993,3449191),(994,3481959),(997,8523538487),(1000,34156213174254881468710950),(1001,3481969),(1002,68629103125458904772377068239298396184),(1003,29319845718415974894895136),(1004,1860040527677186103),(1005,1148541615004549255),(1006,9408969986661927780404),(1007,1153045214430232671),(1008,9408663734191759048854),(1009,959359089875525766),(1011,1715933587817988144),(1012,1715924790516834369),(1017,1607854893543776318),(1018,1396163717603188789),(1028,702645111263600673),(1030,4169450602750603173905),(1031,10940022939),(1033,1878091761571389541),(1034,122060220211335),(1036,262471398990104467996261335084),(1037,1607854893543776350),(1038,9002835366219214913669),(1039,116558702321757),(1044,134702926586022),(1046,1013431975707672733),(1048,631407152995754114171500994708),(1051,15385071001762416197637),(1054,77380661164105355031191705),(1055,869295345141883030),(1057,959382182505652377),(1058,1474612),(1062,77378373722796522057474193),(1069,29319919527918515348176916),(1073,9445818456958840709280),(1074,1013428127953821748),(1075,73751153519571914463911997),(1076,27808503967441504933453846),(1077,981902930092851399),(1078,229253879078941),(1079,262470492258846274375257702404),(1086,1878060425020145700),(1088,725165861937872960),(1091,1396163717603188774),(1093,1535780805422014529),(1094,3689691126247949647876),(1095,27808430103891370167156756),(1096,8458012418422712550114701357514758),(1098,136349240836228),(1099,5213210692822080164217141331247254),(1111,139652338819167),(1123,115465624213973144219402278),(1127,1441187618913443869),(1128,12618036870511105556559),(1129,210015244501054),(1130,210015244501047),(1131,1540282755446382614),(1132,869298643609600052),(1133,32644576221334235582300180),(1134,3416421),(1135,34156213174253781957345348),(1137,11363577188362718978073),(1138,11363577188362450542617),(1139,3579060210200169848857),(1140,9445881514500583710918),(1141,3383639),(1142,18740379584583234373206036),(1143,136349642924065),(1145,3416445),(1146,3121505),(1147,4501491996077509541920),(1148,4501460470880117825568),(1151,14093884496544566927422),(1152,1153061708313116883),(1153,26297272838392927807021076),(1154,19647332235249081842401300),(1155,38386973864503722820165657),(1156,436899747228819511),(1157,11806425167262682431505),(1158,1531277205459083284),(1159,1148539965200285846),(1160,3383679),(1162,1076464776828543126),(1163,69824827531319),(1164,631424683600739160808672739481),(1166,117112082702469),(1167,13577312605488510672943),(1168,4501514521223411499088),(1169,1387137825643929625),(1170,1612349146651205702),(1171,990909030104211609),(1173,3121473),(1174,1153054010859307228),(1175,29319845709414273399390228),(1176,38387896273767753061204000),(1177,127008694296791),(1178,9408852909568585900185),(1179,3121461),(1180,13577312604388260847633),(1181,26296424243129542303227924),(1182,3416405),(1183,38387564200851427920756801),(1184,29319587310857861718024214),(1185,1148541614736023735),(1186,29319919527907518755242016),(1187,2398355981899552555040),(1188,1040449725516931225),(1189,210015244632158),(1190,1080995317645164711),(1191,3449173),(1192,1099002018432434381),(1193,210015244632126),(1194,122060220317831),(1195,15237582613718174720022),(1196,1720444882952658999),(1198,4685981958109330374681),(1199,4685981958111746293798),(1200,2629943),(1201,14093884491596093440062),(1202,869296994543542434),(1203,123709353992340),(1204,869296994543485073),(1205,756688860037677108),(1206,1724940787072729168),(1207,105564390826009),(1208,1116976830227316788),(1209,107),(1210,262470492037476332793191841836),(1212,968374537145360519),(1213,140754200461495),(1214,1098981675319402643),(1215,117110606307475),(1216,9445818439365111021737),(1217,968383332164452484),(1218,42540468498610616544949466179386720444),(1219,1121517267924459668),(1220,1148522370866495638),(1221,1107989974219931795),(1222,1098981675453816980),(1223,47189744013587044282383003896950980625),(1224,3416373),(1225,18135842874288826065534996),(1226,1585329197751713809),(1227,117111746961555),(1228,29319919527904769506312224),(1229,1148522920622260386),(1230,4685981958111746555984),(1231,3514709),(1232,8301994186211859808392),(1233,3383655),(1234,116010759012502),(1235,7305658334849832960135),(1236,4685981958108659228697),(1237,140204444647617),(1238,4685981958111746310192),(1239,4685981958109330276384),(1241,869294244422164616),(1242,85837312131222542831747084),(1243,69521167678161807717236870),(1244,75566940623001156706558099),(1245,3121509),(1246,169882734526524),(1247,1711429987586506812),(1248,1711437683899146269),(1249,140200686117036),(1250,117111746961556),(1251,106389641527148872808505361),(1252,87971199107217),(1253,9445746397715535241373),(1254,38385793119740276106379296),(1255,572007734573269021),(1256,720662262310830213),(1257,34156213174254881670037540),(1259,7084360464602545954841),(1260,435580207154417300728231668213643884224537),(1261,4501442454832206544928),(1262,3579051200252001648669),(1263,1387141674270367780),(1264,123314603042287727034376258),(1265,1121499673254854708),(1266,314470321470415540720478142508),(1267,11806488200064608370720),(1268,981900731069595794),(1269,4686022487209253724189),(1270,2810167),(1271,2150158270771006118239079124811820),(1272,4685981958111746310204),(1273,12544222866021097578525),(1274,208915732856892),(1275,3984933619668022165536),(1276,29319919527907518889558048),(1278,19647332235247982129446932),(1279,12544200349122673680409),(1280,29319919527919614054105110),(1281,1148555905367113890),(1282,4501491978483175751712),(1283,794790148616690706173118382100),(1284,3468379734762796032020),(1285,1711434936193916973),(1286,12987016787982039916561),(1287,1000352269977598010409617891360),(1288,10330469431197724491796),(1289,14021056770475804819476),(1290,29319845686869884097708052),(1292,1855542426279256084),(1293,13208377720165559361615),(1294,869298643609600157),(1295,3984911086824330600465),(1296,208913383972924),(1297,1724948483855392828),(1298,34156139337732942207516704),(1299,18135916674775919785852948),(1300,1098977826827509908),(1301,11363577184513824161817),(1302,515045322516465967765447049350),(1304,77078245444448234050519202),(1305,1585320401456832537),(1306,27808430166941764950343700),(1307,227806659927586938473215590408),(1309,240180014953544966570481205268),(1310,1261089811427696662),(1311,1396151622304055321),(1312,114859316544163674591764500),(1313,4685887361626099081248),(1314,229256362557532),(1315,13577312605488510771217),(1316,1927591222076416020),(1317,756690509506453525),(1318,62870046267194771252543621),(1319,720660062145798165),(1320,1711434936194211932),(1321,1108007568553975958),(1322,1711434936193818669),(1324,92919471218836),(1325,9408852905719489896601),(1326,999917327058518166),(1327,4685981960860659859504),(1328,19647332212727234408218646),(1329,120960574455877),(1330,19647258394216945212899348),(1331,7933059321779763331124),(1333,1585336895406874641),(1334,1148541614467752086),(1335,15237506057473788264470),(1337,1531271707766267929),(1339,14093884496544566927454),(1340,1531270608053313556),(1341,262466865186185465618499870747),(1342,138003139313814),(1343,15089945617330784911409),(1344,42540468498610616544782824195403022480),(1346,1121520016703365301),(1347,1711429986982141981),(1348,1108009218089869510),(1349,1108003719121903763),(1350,118210789040275),(1351,1117010917370028164),(1352,77378373722804218773110941),(1353,9408965501208202059959),(1354,1144014372185055295),(1356,96718751551107551914565649),(1357,126037195082774648357396565),(1358,4685981958111746572348),(1359,74962403673992326500507782),(1360,1261054627055607827),(1361,3023129),(1362,1116998822943662096),(1363,91819959591047),(1364,114358336675909),(1365,9002826357370088792197),(1366,210015244443703),(1367,2251609936497299083896645445173292),(1368,9408924951215812640820),(1369,435582533445409076593525453312685498605600),(1370,1153045213960839328),(1371,72846562295392469364818062),(1372,940867074580675284699907063828),(1373,85837127803408787548905492),(1374,9445818456958974943392),(1375,9445746396066401747101),(1376,87971467567237),(1377,4685765758938131988502),(1378,4685909895569302077472),(1379,87971199107205),(1380,77077913330993465621053602),(1382,1148524020133937318),(1384,8855473099851636269140),(1385,10331293679543891730452),(1386,1148554259388358860),(1387,572007736049893431),(1388,1387141674538803220),(1389,1013430327111630998),(1391,1117016417478811854),(1392,1711434934314827805),(1393,105565801275548),(1394,27808430076882417256439828),(1395,1108003720128938134),(1396,1612349146651205670),(1397,1148541614467727510),(1398,117659959222405),(1399,38387564128774040391516177),(1400,7859128224801036189853),(1401,1612345298226036774),(1402,1148524020133961878),(1403,981902929958592674),(1404,117110136438931),(1405,1121520016569147575),(1406,9445881507354026451127),(1407,9002970490149880799365),(1408,279804977649934889141087371296),(1409,210015244443713),(1410,67132261031769992436841700808414363654),(1411,9445881521099733975103),(1412,1585320401323089945),(1413,9150544413602230616196),(1414,936862535100989575),(1415,990910129817165981),(1416,140202162667727),(1417,105564391833661),(1418,13208440776058035019846),(1419,7674638256169058181253),(1420,959381083127947397),(1421,507587455961990950708201242668),(1422,9445602263832808628369),(1423,1711437684973281340),(1424,5172633491494854327308035040927906),(1425,208913383825467),(1426,208913383776285),(1427,9408965508355497582782),(1428,1148544913673740501),(1429,4685959436814605000736),(1430,4685909891719199383577),(1431,1603340847884836932),(1432,1878060425019949116),(1433,9002898420463094104198),(1434,175926223003680),(1435,968378385771700374),(1436,175926222905361),(1437,108210888628097960200814670),(1438,73752740119739232385466516),(1439,391859900382593053),(1440,9150584977888808198276),(1441,118211594346631),(1442,9408956502805040504967),(1443,19647332235236435579551764),(1444,959372835784204340),(1445,38387896201692564689485856),(1446,1715930838434857028),(1447,74357129229057802105979026),(1448,4685909894469454888992),(1449,572010485164507168),(1451,3984933619668760584224),(1452,11400231966485950660616),(1453,1657386792057962544),(1454,1585320401457291296),(1455,1585320401457127453),(1456,118208238657671),(1457,292764215905878038),(1458,959372834509135924),(1459,8276094662233603991440655213150240),(1460,29318849472630556088049689),(1461,19647332235249081641074710),(1462,118211795656837),(1463,208914457829467),(1464,508957339790188576),(1465,29319919527918515347783700),(1466,1080995317645164735),(1467,936857587298787463),(1468,1612420065151197222),(1469,1148541614467260563),(1470,8523395679379461972100),(1471,756683909819277361),(1472,68916594074382001775902852),(1473,1860039978256965687),(1474,1531270608053313561),(1475,108210667235642776568061984),(1476,1787957642321502212),(1477,1396151622304153625),(1478,9445746396066402181280),(1479,8302034753244129132560),(1480,140202431144134),(1481,1711434935858372661),(1482,1153045214095073440),(1483,14093884491596093415511),(1484,959372834039341206),(1485,140204444647649),(1486,1121514519011033236),(1487,99516540985477),(1488,114861087454132540591841333),(1489,968374535937269908),(1491,29319919527919614859411478),(1492,14056855885013754445856),(1493,9076622340863711936647),(1494,34155881087819509095997493),(1495,999917328870596761),(1496,572008835897081916),(1497,4685909895566818975773),(1498,3579091739247731245088),(1499,3579091735397427052573),(1500,815239503753126021),(1501,119687567288493311217205314),(1502,81304430810679363213336642),(1503,968382783818088601),(1504,15089733919008555704326),(1505,950348592085876873),(1506,1441187619047645213),(1507,1585336894332993561),(1508,1860056470931382327),(1509,108313439436965),(1510,604169449632310621235699294300),(1511,87971199090823),(1512,37178048044889095121666070),(1513,29319919527919613383016470),(1514,12618036868861837647879),(1515,73752887527039391577047172),(1516,959370086871089305),(1518,756691059329900678),(1520,959366237707739270),(1521,74357424264358147099312296),(1522,38387896287284599861264464),(1523,1098999269653364805),(1524,1121517267924459716),(1525,869283249036984348),(1526,15237506057473787895815),(1527,8264902537481343279200),(1528,1040432131183263807),(1529,1603340847884836900),(1530,1391682107537268761),(1531,436899197472735254),(1532,1265562077188431904),(1534,1153054010859307168),(1535,572010483352510493),(1536,1387141674270367764),(1537,1098999269653364869),(1538,1121517267790217349),(1539,67),(1540,1441187618577842208),(1541,1080995317645107374),(1542,3579082729299630071830),(1543,3579082729299630284829),(1544,120960574529669),(1545,1148541614467727558),(1546,9445881510652964102334),(1547,125908377288852),(1548,11363577188362316300317),(1550,1040449725516660871),(1551,92919001432212),(1552,62871263855893024783581320),(1553,125908511531156),(1554,32644576221330385949614105),(1555,1108003719927685270),(1556,9408852905718818807991),(1557,75263823593770421912248452),(1558,1098995421161300116),(1559,2398355982999265476630),(1561,140204444491957),(1562,1108007568553951367),(1563,1026923530653311108),(1564,810733705035423879),(1565,633902378359595187678180262094),(1566,1720444884228038750),(1567,15385134050509878386741),(1568,14647097636781151133702),(1569,1441221704109490201),(1570,1441187618913443865),(1571,968373436022988947),(1572,140202431144086),(1573,1108007568822427783),(1574,15385134050510213914643),(1576,123709353599109),(1578,990910129817165977),(1579,1878051625705553965),(1580,1108007568822427798),(1581,1441187619047645216),(1582,87971199107207),(1583,100616052613255),(1584,1148524020133838998),(1585,4685981957011295182908),(1586,117108257243269),(1587,959366238378950809),(1588,139653010940109),(1589,999917329071923353),(1590,9445840974957111795868),(1591,5030631861841544968928933786747013),(1592,1715941281379090457),(1593,4686022493254755721241),(1594,1040435979809603750),(1595,140754200223925),(1596,1116979029519540358),(1597,1878054376632254524),(1598,134705074331846),(1599,1711437684973281372),(1600,131957436235919),(1601,140754200207543),(1602,8265109703064537825376),(1603,140754199961781),(1604,9076667379610442653865),(1605,846776246755074181),(1606,10330559516384881221654),(1607,1148541614467727495),(1608,4501491975733926862868),(1609,1720444884228038711),(1611,1391679360771465245),(1612,761196308224704645),(1613,13245334269153927553118),(1614,1013406683718885509),(1615,11806425149670160539665),(1616,38387564191842029642883104),(1617,314473646274561299195126587417),(1618,77078245471472032650027189),(1619,3925084980185476507737997389529068100477354016),(1620,954862087519248519),(1621,968373436425642131),(1622,1013416029299310728),(1623,136349911621725),(1624,12986944727638283509792),(1625,1585320401457225760),(1626,69825498456124),(1628,1878063173799215164),(1629,1724914395572043808),(1630,32039153918684608174850087),(1631,28412966877248818111520788),(1632,262470492037476332790507159556),(1633,122060220588179),(1636,954848886466486293),(1637,123156644626528),(1638,1400655222267109405),(1639,2398346975799809384470),(1640,11363577191111095369757),(1641,1585320401457291329),(1642,120960574496901),(1643,990909029970133125),(1644,1108009217821393103),(1645,1540300897388216345),(1646,1950106471568433205),(1647,87971199082632),(1648,1720444884228038718),(1649,1153045214430683343),(1650,1013427027099984005),(1651,959354691828908165),(1652,9445881521099197178046),(1653,118209782145156),(1654,968391028141875336),(1655,968374535937269896),(1656,1441221704109391897),(1657,34156213174254881670201392),(1658,8781690632659889864870),(1660,1715930838569099300),(1661,15089914069593136472110),(1662,53171270007002193323556708665327484953),(1664,32038674276312695781498884),(1665,208914457780309),(1666,117111747141780),(1667,16711843924),(1668,4538408008819061309486),(1669,18777495598732707710884520403124232238),(1670,69825498456117),(1671,4685896380920317272089),(1672,1010265461698437987236072407072),(1673,34714767711028600868410363129114135442632739242028),(1674,227057674731575),(1675,11806353092076257058841),(1676,7707595456783320861208086200041501),(1677,1261055726567235604),(1678,7674638256168789745806),(1680,61146779985817524438604509915531132972),(1681,77379554359468629844836509),(1682,108864805601361),(1683,959354692097482888),(1684,1711434934314868765),(1685,1148518522441482390),(1686,1657386792527716423),(1687,1148522920622260288),(1688,1472735356159115308),(1689,1783483730917580844),(1690,9798992004),(1691,208914457788467),(1692,9445881521098123124919),(1694,77380661164108104280064160),(1695,163),(1698,58337681351883070110957725),(1699,119860593524904),(1700,633902378359595182179548192902),(1701,9445602263833949544608),(1702,1711427238203236405),(1703,9076811512392852275335),(1704,990909030104334517),(1706,10330613577174004998166),(1707,2150165702038093076343659325390877),(1708,1585329197751697425),(1709,1603338098971279396),(1710,761196308224704657),(1711,1711429987586506835),(1712,1148550411231936732),(1713,114860570850715188102397974),(1715,1098995421160874117),(1716,15385007946422381330458),(1717,13577312604388663361583),(1718,100616253898804),(1719,1116978479696093205),(1720,1148524020133961863),(1721,2080894),(1722,106113140965521),(1723,4169428086949341995044),(1724,968361891083731076),(1725,995412629462950021),(1726,1108009218089869462),(1727,34155954888289009623400468),(1728,436896996973273141),(1729,120960574726291),(1730,1387137825576951828),(1732,118209782268051),(1733,572003886282571805),(1734,32643395485580735895830550),(1735,21103786620225480808157291788160581676),(1736,4685981958111746375745),(1737,4685981957011966492727),(1738,1603343596663906372),(1739,3579091736499086163988),(1740,53332153114649),(1742,77380661402831324217852123),(1743,3813571725788089097428966604677465285943738412),(1744,8191336271656999207062),(1746,118209648001177),(1747,12986944723789992697881),(1748,1121517267790217412),(1749,9187478468785342161058),(1750,3136239259495443111965),(1751,74357756485899307592335528),(1752,38386531012023971739861021),(1753,69825498677313),(1754,631424683600806715902594924697),(1755,981902929958592655),(1756,3813808562814048273380929668880884341988835346),(1757,1121499673456222355),(1758,824245053740449937),(1759,1013427027905249413),(1760,2039920),(1761,9187347844052901175449),(1762,77380661402831324217827543),(1763,1531277205324840980),(1764,720660062952112260),(1765,968373437029621907),(1766,1966192),(1767,103363288014900),(1768,8302003219251651166355),(1769,517249470738941896732370571442872218198062),(1770,29319919527919613382991894),(1771,11363577191111498047513),(1772,572016530666463257),(1773,16118796223202112016328080707928899590),(1774,58488323989294119036182413722093928452),(1776,572004985794371609),(1777,176480139853886),(1778,9187469457735514620052),(1779,292766415063351318),(1780,2398346975799809409046),(1781,1607854893543759964),(1782,968380034904727705),(1783,968360241816281140),(1784,61146779985817524549330004855967055916),(1785,38385793119740276307656724),(1786,77380661375804228358594775),(1788,106115556941876),(1789,77380661164097658315481140),(1790,1121520016703529167),(1791,9445881520549575532763),(1792,7047048082313670205460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720617,get4 s2720617 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720617 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f54427851d1425 0x264460088f3127a 0x20ce35c8676905f 0x211433688e190be) (w 0xe7c3aa89911802 0x17e42e3885691e3 0x23ee430885d0d96 0x165447d86c310bd)) (q (w 0x234c28681ed0a86 0x19ec521872304a2 0x24441cc88f110c2 0x2182128c39f0ea6) (w 0x21445e4885f1866 0x3004422875304a2 0xdbc1cf87551322 0x249c32388e084a3))) (q (q (w 0x218431886930a1a 0x1d4c3a08bc90f5e 0xdbc1cf875511e6 0x290c588886091c3) (w 0x129462a850d0f16 0x94442788e110a2 0x1d544c88c01108a 0x20bc429836f073e)) (q (w 0x202c1cf87530eaa 0x2e243a7425186de 0x21642e588550c42 0x2dc437185c710ae) (w 0x23cc3d8875d0aea 0x16243d587d30f4e 0x42442481e50a3a 0x2b9432c8a3e8aeb)))) (q (q (q (w 0x15d4427462186de 0x1bb23c5c5cf10ba 0x5a40638047003a 0x1c544da819b02c6) (w 0x28845c240478e16 0x292c023878d0fe2 0x147442588171626 0x31e42481e502ba)) (q (w 0x1c244ba875b13b1 0x7945b883bf09f6 0x276439743bf8a3a 0x7945b88b670a1e) (w 0x14743f88b230f62 0x4ac38b81b689f7 0x1d4c0c283730156 0x13ec386872f0716))) (q (q (w 0xefc06e8b670a1e 0x1ec43f88b5d1646 0x14740f28b710f1a 0x2d0c0a888968157) (w 0x172c42a8bcd0206 0x18844238c8705be 0x2ac3ae874b166a 0x11b423b80c70326)) (q (w 0x216442588610f16 0x10742e388571056 0x173c42e81e516e2 0x14744eb865d1092) (w 0xaea063c84f0212 0x216442580c70402 0x217426a85c710ae 0x31e2e7884f0a3a))))) (q (q (q (q (w 0x3760848db31091 0xdbc4fc41858a3a 0x30ec4bd8543108e 0x74c2e3864d0c82) (w 0x211a0c9c1091092 0x25141b78b7f1b7a 0x42442481d313f2 0x211c1698de8836f)) (q (w 0x150c2768baf0246 0x35c0e98193036e 0xd1c08a86d7102e 0x4244248c77108a) (w 0x64e28e885d0cce 0x1524479877718f5 0xe7c4fc87550aa6 0xdbc28e81d304a2))) (q (q (w 0x37ba128c1091092 0x200c1288b13068e 0x424424836f0c6a 0x26da128c80b0a3a) (w 0x2ebc52e84eb00c6 0x2f740db4063829a 0x195438c83470b8a 0xc7418c884505a2)) (q (w 0x18c2a186a5060e 0x171c1288847029a 0x147433381091092 0x64c0dbc80b109e) (w 0x2174206818510c2 0x31c40585cf109e 0x64e25b8754818f 0xe7c5bf81e91625)))) (q (q (q (w 0xdbc54d87550746 0x24646d288470186 0x21742e588551056 0x946084884903a6) (w 0x10442bc810d04c5 0x31c32d84a5185a 0xe941548a7a84c7 0x161423681e516e2)) (q (w 0x24c00d8c2b0a86 0xca4154872d0de2 0x1d5468b8c9f074a 0x1eb44da819b0dc2) (w 0x29245b888170e26 0xf5c5f4850d0a72 0x107441588591096 0x1294616860301ae))) (q (q (w 0x42442481e50cb6 0x56462288468823 0x424424839f06ca 0x21841fb85ea89db) (w 0x13b43a98911187a 0x46c5f08c2b0a86 0x202c0f28411108a 0x1294616860304c6)) (q (w 0x173c42e80c70cb6 0x21242e388571056 0x1c143ba40c78212 0x214408488490eae) (w 0x1ec42a58a3284c7 0x144c3858bf912ea 0x211c09a8367066a 0xe941b2828702b2)))))) (q (q (q (q (q (w 0x20242918263073e 0x4645f0880b102e 0x212c06b860312d6 0x2144084884910b2) (w 0x205a0acc8450966 0x5645198263938a 0x19a43504335883a 0x48c09a8411908e)) (q (w 0x128c6dc44ed8212 0x1ec43d2870b11d6 0x13b45fb8859066a 0x196c422841d02b2) (w 0x21240f285c710ae 0x21442a788510212 0x233c4234335818e 0x205c13d8ae317c6))) (q (q (w 0x191c5e584cb0a72 0x2f646338a2910ce 0xcd44058d05185a 0x12cc08488490b8e) (w 0x31c0ac88450cb6 0x1f544234335883a 0x14e413d8ae317c6 0x219c3238bcb0996)) (q (w 0x30b45ec8c671452 0x21242e3880b1a0a 0x211432d84b30212 0x1d4c20e80c702b2) (w 0x9ee19a875511e6 0x148c06c83bd1ac5 0x107442c88171626 0x7942e3885717ee)))) (q (q (q (w 0x31c42881091092 0x13b40b1801f138a 0x23cc382827b03ca 0x1d4c3aa875711d6) (w 0x21244228159066a 0x31c428841d0212 0x7436a40d98cb6 0x26d409981291776)) (q (w 0x1c4c0b181691466 0x1b8452487030f4e 0x367a094c52301ca 0xe9431b82d5050e) (w 0xbcc1a185111a2e 0x264437088eb0eb6 0xd1c38187010e12 0x35c68d813383ca))) (q (q (w 0x7940948817138a 0x171c42b88591096 0x4244248347083a 0x152c13284f684f7) (w 0x26d40cd82870a8a 0x1c4c1cf83a516be 0x1b8452487550f4e 0x205a132c3470a46)) (q (w 0x2164425826506ba 0x202c0848849083a 0xd1c3eb427b84f6 0xcb219ac1091092) (w 0xcd41de867d0a8a 0x216429180df01de 0x42442485c710ae 0x9ec20e80d704c6))))) (q (q (q (q (w 0x212406c81d310a2 0x212206cc0c70212 0x203206fc10903a6 0x48c20840ef8bce) (w 0x42442480e107aa 0x126c131c8450cba 0x364427827b8a3a 0xef219ac0c710a2)) (q (w 0x153c3eb89db0cfa 0xd1c36b80e301ea 0x4244248859066a 0x14742e38857083a) (w 0x31c42880d9109e 0x222c486433581be 0x214428e81091092 0xf56085884486bb))) (q (q (w 0x1b5a208c0d706b9 0x104419a44a3868e 0x31e06380d9109e 0x2c4c0ef82ad16bd) (w 0x128c422810b102e 0x23ac3d387ef11a2 0x1e0c49e899f0eba 0x126c28e890d0f1a)) (q (w 0x21242e388571096 0x67a06cc0d70212 0x1e9c3898589084a 0x77c13286e11492) (w 0x180c08688170a46 0x212c06c884f12d6 0x35c084884910b2 0x15bc686886081b3)))) (q (q (q (w 0x30d40a58c271a8e 0x213c4b584a50fc6 0x173c12886cc84cb 0x199c33b85790212) (w 0x77c28e8b5284a3 0x77e0848849102e 0x31246a3857107f5 0xf240a581df10c2)) (q (w 0x43c08580ff1626 0x99428e84a3108a 0x212406c88510cce 0x36606b80c70212) (w 0x31246a385711b41 0x11241df410b9056 0x173c591858310ba 0x107c49e88f30f62))) (q (q (w 0x58c19087030e16 0x212c0858123111e 0x42442481e510b2 0x36cc43041df8a3a) (w 0x35c063851d03be 0x42442480d91016 0xddc2aa8de284cb 0x42430188491886)) (q (w 0xdcc0d98ca6855b 0x2cd41d2819b055e 0x1e9c389885d1a2e 0x1b8452485cf0eaa) (w 0x205c29e850d09ea 0xf244228117180a 0x212c065815117c2 0x79406b857910b2))))))) (q (q (q (q (q (q (w 0x42430184a51092 0x31c40580c3108e 0x4ec06c8265109e 0x213c25282ad10c2) (w 0x202c063866704ca 0x1774422413b81b2 0x2d1c42387a106ca 0x79409780c30a9e)) (q (w 0x213c30188511092 0x6ce08480d706ba 0xd5c23980470fe1 0x1b8420487550f4e) (w 0x11e0f285230252 0x67c2c4842502b1 0x21644258523008e 0x180c428884903ca))) (q (q (w 0x42406b835d109e 0x1c2c3d887030e1e 0x4cc29086e0808f 0x11c40b41298e06) (w 0x21140ac8119080e 0x215c42c884b0252 0x180c42888490b8e 0x42406b835d109e)) (q (w 0x58c09181b2808f 0x21240f280d7008e 0x364405813b0212 0x1e9c36f82ba808f) (w 0x36428d87b481b3 0x466128884481b3 0x2d8a094c185109d 0x36d427588470246)))) (q (q (q (w 0x20ac6a38af70ae2 0x3712099c1091092 0x202c08c8133036e 0x31c06f86670b8e) (w 0x4a443085cf10ba 0x166c2dd4119909e 0x3443a386570f8a 0x54c31085d90cb2)) (q (w 0x5745b883091bce 0x8942de41338246 0x211c2fa82df19d6 0x2e4462583e70266) (w 0x351c27a856f0d0a 0x215c42c884b1622 0x217433388490b8e 0x4ce08489d70cba))) (q (q (w 0x15d4675846b0f35 0x1d2c59a8621108e 0x351c22280ab0eba 0x39c09984ab09c6) (w 0x275c08581df0cba 0x173c42e8b710232 0x147406c812910c2 0x215c42c884b109e)) (q (w 0x37c08488490b8e 0xf22055c0c7008e 0xfdc3428c4905d2 0xf742f5820d1a8e) (w 0x171c2528c231622 0x2e7432d8667018e 0x37206cc0470156 0x11c05589870a1a))))) (q (q (q (q (w 0x2942055c0d910c2 0x173c42e85e7169a 0x19e42e388570b3a 0x3762bc857281b3) (w 0x133c1e580d90cad 0x199432d84a901a2 0xb7c3d7884681a3 0x195c3a1884505a2)) (q (w 0x130c06c842f175a 0xf2402a84050796 0x19942e780d110ba 0x2144084884901ba) (w 0x1674106850d0cb6 0x116422e85cb10aa 0x2e9a068c5c710ae 0x2c6424c880303ce))) (q (q (w 0x212409180d1082e 0x196c2a188510212 0x34622c845d0a1a 0x200c2e780ef10b9) (w 0x215408488491632 0x203440140dd8b96 0xf2442e806f0bce 0x133c20284a90b9e)) (q (w 0x215432d81091092 0x1cfc3d840df8b96 0x1cc40581e50b06 0x150c084884900ce) (w 0x3294443884681cf 0x2114463886101b2 0x2eb43a187c10fee 0x173c115885d085e)))) (q (q (q (w 0x42442480e700ca 0x834232865b0a86 0x11742e588550b3a 0x2112073c5c710ae) (w 0x195c5d680ef85c6 0x19942e780d910ba 0x167432d81091092 0xf242b985c710ae)) (q (w 0x37c1e584c301ce 0x215410680d101ba 0x214402385c70b96 0x15e429e850d0156) (w 0x14046a3845908ba 0x16b45eb40d1818e 0x249c265865501b3 0x211432d8de5007a))) (q (q (w 0xf406c82ce81bb 0x196c26686550996 0xf2206fc84501b3 0x1b7402280e79822) (w 0x3a429088170816 0x1e845d380db01ca 0x212c0f2812f17ee 0x21241a3854310b2)) (q (w 0x3132085c4450212 0x25d410d867f0b3a 0x3e416b82f104c2 0x3e620586ff0e4a) (w 0xf244ef8bab108d 0x212c07c801b0052 0xd1c2e3885710b2 0x3e640581091092)))))) (q (q (q (q (q (w 0x3e41a189ef05e5 0x1ba41cf83a5050e 0x14843cc87910eba 0x2fdc5d384d90a46) (w 0x21241a388591096 0x2f0c0bb40f98212 0x196c26684a91056 0x19f428889da8233)) (q (w 0x3e409181188253 0x195432384b30a86 0x12a4085880b088a 0x214432d84cd0932) (w 0x13342538d4703a6 0x212432d80d101be 0x2ac02380c70212 0x26641308d32818f))) (q (q (w 0xd1c0e989f9128a 0x126c070813f1882 0x212c068c51d0946 0x150c084884910b2) (w 0x213c24d851d04c6 0x2ac4288047018e 0x1ebc2178742818f 0xb7c42188470796)) (q (w 0x21745e682d10caa 0x14342e588550b9e 0x21242e3885701ba 0x213c422865d0212) (w 0xfac6ed40df84f6 0x3862a781d31402 0x13b4070850d01b1 0x9ec42780df1016)))) (q (q (q (w 0x215c42588450cba 0x36608488490b8e 0x21741e58ba110a9 0x8a42e784cb0ef6) (w 0x13743c888dd11e6 0x21642868521077a 0x4a417585c710ae 0xd1c3d080e901b6)) (q (w 0x88206fc1091092 0x74c09780df176a 0x153c068884f068e 0x424424884b10b2) (w 0xd946d786b481bf 0x133c1cf864d0caa 0x2eb42d083cb0eaa 0x21746c0859d108e))) (q (q (w 0x74c2e585cf10aa 0x2184332865b068e 0x364068884f1a1a 0x21242e388570a9e) (w 0x38642588590212 0x12a44238bab01cd 0x133440b86fb0caa 0x202c070850d0a46)) (q (w 0x218432d866501be 0xd1c0688d0d109e 0x212c0e9854f01b2 0x346084884910b2) (w 0x1fb415785db12e9 0x1f043dc83a5170e 0x179c2d08b2f0eaa 0x214406380d081b3))))) (q (q (q (q (w 0x26ba023c0470156 0x36fa063c857039e 0x1b0422b40d18222 0x1fc450940df94b6) (w 0x173442f40e18f1a 0xe7c0d88a1081cf 0x1c540cd870b0eba 0x67a07cc34b03ae)) (q (w 0x42e29380e10e2a 0x211208cc21d1089 0xc1442241298602 0x4ee18388448267) (w 0x21120acc3031089 0xd6c422418586aa 0x44e08988448363 0x21120d9c2ff1089))) (q (q (w 0xbac08e41b78f52 0x4861758120823b 0x211207fc0ff1089 0x43c4224107820e) (w 0x46e08d8844821f 0x21120efc65d1089 0x198442241e78cc6 0x87610f88448437)) (q (w 0x211210fc2df1089 0xb84422422985f6 0x896112884484a3 0x2112130c2fd1089) (w 0x1ce442242639366 0x9ee1ac884484cb 0x2112143caf51089 0x28a442242ad8ca6)))) (q (q (q (w 0xb4654f88448577 0x211216bcaab1089 0x1acc42242df8c7e 0xb8e59b884485c3) (w 0x2112174c98d1089 0x247442242f195f2 0xbf6578884485f7 0x211217fcb9f1089)) (q (w 0x2ccc4224301961e 0xc1619988448607 0x2112183cc471089 0x6a4422433398ee) (w 0xcd65b688448353 0x21121aacc551089 0x32ac4224235846a 0xd665dc884486af))) (q (q (w 0x21121adc2eb1951 0x6ac422435d8dce 0xefe69588448357 0x2112078c0f11089) (w 0x34f442243fb8d12 0x10264188844880f 0x2112208c97d1089 0xb1c422441797b2)) (q (w 0x107e6438844858f 0x211222bc2eb0c65 0x3544422445d9b06 0x11ce542884488cb) (w 0x2112261c5e11089 0x35c442244d992fe 0x138e3bf884489bb 0x2112276c6a11089)))))))) (q (q (q (q (q (q (q (w 0x40c42243e387c6 0xbae1758c388207 0x2112148c2911089 0x322c42242cf859e) (w 0x13ee40e884489ef 0x21122a2cdc31089 0x372c42245499b76 0x15ce6f688448a97)) (q (w 0x21122baca9b1089 0x20cc422403d807a 0x12f431b8a2a8b37 0x2d8a25ec0230042) (w 0x3dc46645bb8282 0xb4c60c45bd915a 0x17762e886c48b8b 0x17862ce85f91675))) (q (q (w 0x17ae40885d31015 0x17d60378b191129 0xbea310c5cb01cd 0xe40cf80e5059e) (w 0x29605d80a50116 0x118446085470809 0x209445f80a50b92 0x2940ed8806814b)) (q (w 0x1d7438a87b710be 0x2b7c34b87f10fd6 0x179c4b385930a1a 0x75c1a588cb117e) (w 0x76a052c889104a 0x20941a585a10eaa 0x172442f42fb9112 0x84c1478d568a8f)))) (q (q (q (w 0x2f145d68a1b166a 0x79c45680e51afe 0xf2c1ee84cd1682 0x1e7426584f5094e) (w 0x224c462896715be 0x21e43e0859d03ae 0x23042d08755188a 0x362319c8890696)) (q (w 0x1fb434b85290a32 0xd2c2f38b2f0f72 0x18f426740d983ae 0xfc422f89011a92) (w 0x132c202858f07e6 0x18cc22280d90796 0x1d5462288790cde 0x2942a388c10b42))) (q (q (w 0x232c44988c50bd6 0x188445f89670ea2 0x29644488250696 0x117205ac0b50109) (w 0x1a4428686311246 0x1d544c888f30d2e 0x1fc03a889503b6 0x179c05a880710be)) (q (w 0x2224412834b117e 0x125417d8806816b 0x22fc2f580b5014a 0x1d52052c8cb0c42) (w 0x1a6c4038c9f0b42 0x22244b387510a6a 0x36632a8158816b 0xce41a381e7099a))))) (q (q (q (q (w 0x22240528535016a 0x232c31088bf0bd6 0xd3c0728e00814b 0x18ec0f388ad0d5e) (w 0x10042668c1310f2 0x164434284a715fa 0x209456f879d0996 0x1b044b387511396)) (q (w 0x1cf4389898e816b 0x39449d8c0106fe 0xb1c42f42fb869e 0x224c46283f385f6) (w 0x7ec403830f088a 0xce41a782e88803 0x2cbc3dc87ed0d2a 0x34e460a86791182))) (q (q (w 0x13142008879071a 0x143441285e70796 0x22b423e85970c1e 0x272c45f80b518da) (w 0x100636089670ea2 0xbec0f382c70ba9 0x34e435588790c16 0x31b445684010afa)) (q (w 0x232c44988c51a7e 0xc3c22289cb104a 0x7ec403860f0a1a 0x1b0405a847d0b2e) (w 0x22b2163c9670ea2 0x19bc336887907e6 0x7ec40382c70c76 0x183c18785970a1a)))) (q (q (q (w 0x209405a844508fa 0x1d4405286c11396 0x17ac69f88c51126 0x195a052c62112ce) (w 0x29205ac68704a2 0x2c4c37040a585b2 0x19c091815f0e06 0xa5c14e80bd0646)) (q (w 0x33246408b750c26 0x21242f38a04858f 0xd9442e8b1310aa 0x107c2e982c70d62) (w 0x171c22d86790c9e 0x10fc206850d0cca 0x14fc2438597037e 0x1b2163c6b91bfe))) (q (q (w 0xb1c0fe406d88fa 0x37fc03685910b2e 0xdd442742c78d72 0x15ac4b78b1310a2) (w 0x1ae420f82c70a86 0x9c442342c78ba6 0x174c5898855102e 0x9c62f580a5058e)) (q (w 0x327a16cc5d31091 0x217442a88030326 0x20620c9c84f068e 0x18c469b85fb1416) (w 0x23cc3e98b8b0c3e 0x1d4c3aa87590e82 0x379c53083a3045a 0x2dfc2f3836f025a)))))) (q (q (q (q (q (w 0x215c42e8855108e 0x138c603884f10b2 0x6fc0f882d90326 0x171c2e982710dde) (w 0x10ba0c9c0a50bd6 0x340c40c8975079a 0x217a138c5e711e6 0x17c69a42d98326)) (q (w 0x4ec18d81b7019e 0x34fc3378409043e 0xa7e14f861285f7 0x6dc45684c11129) (w 0x17c13d800505f6 0x87c09d831b0466 0x231469f866f0812 0xacc5038c9e80bf))) (q (q (w 0x344a0dbc34703c2 0x84c31882f3126e 0x12dc3e787c11aee 0x12402542f3868e) (w 0x1cac027872702be 0x1fc437488e309ae 0xaa41798c911726 0x167407685e7074a)) (q (w 0x1c0c3aa8d770426 0x1261a384b70f82 0x2092025c961147d 0x14140c7404f83e6) (w 0x1b44998df485e7 0xbee2b5859717fa 0x34c55f87950b31 0x197c451430f972a)))) (q (q (q (w 0x1a4c45f850d0a4e 0xa8a191c67b163e 0x9641b1838f0756 0x33d412086b486c7) (w 0x1934275860b0b92 0x9061fa867109d2 0xe3e1a682131aed 0x232c1f9c5d110bd)) (q (w 0x1404219879c8803 0x148c5d489c08813 0x11f66088b0a88bf 0x12de59789bb1571) (w 0x2902260c4a51621 0x3582262c99111e6 0x95451644d78ad6 0xf5c6d4888889c7))) (q (q (w 0x2a7420044e9894a 0x197c1a788bf1182 0x12941eb84651b52 0x2a2c1fa8cc30a86) (w 0x36a446689670cea 0x254431e8a9307ae 0x36a44cb8825094a 0x2092282c4a507ae)) (q (w 0x12945a1889518a2 0x18f4601454795f6 0x129446688951526 0x17ee2528b4315f6) (w 0x182e66b8a8900d9 0xf9c19187bf1629 0x17ec20083f51182 0xcd41a7865f117e))))) (q (q (q (q (w 0x12945a188950a8e 0x19d444a860b15f6 0xc8e57d84a51686 0xc8c00a85051ba1) (w 0x23343c388108647 0x36a406b8101068e 0x15ac1eb896709d2 0x11746618dd10a86)) (q (w 0x141619184a5002a 0x25c15b84e30b3d 0x7f45908031006e 0x164c69f8d3518de) (w 0x2ca426b8423175e 0x33645a1865f0ad6 0x121c28283230cea 0x18f41eb8da912ce))) (q (q (w 0x31ca04bc4a512a2 0xdc40884430bca 0x233444a867b19aa 0x13a46d48465012e) (w 0x2d0c24383d712ce 0x25e2828323094a 0x2f43148b210d95 0xade2c8859303fa)) (q (w 0x2c840fe86cb0b29 0x2cc15b8493092a 0xc401b818b04b2 0x18f426585650a16) (w 0x335460183dd001a 0x2d0c0058c0518a2 0xc8c252867519b2 0x2d0c69a80970a0a)))) (q (q (q (w 0xa006c505094a 0x336404b800d1266 0x2302006c4a50cea 0x24cc2b2883b1b56) (w 0x37f41fc88c0812f 0x25c0014259894a 0x36a4460409784b2 0x966252809707ae)) (q (w 0x32c20280551a69 0x96426383f50c16 0xf5c4b389510c76 0x25e2528097090e) (w 0x9661fb8b7715cd 0x32c69a8cd502a5 0x18ec12c8967001a 0x121c1eb84a512a2))) (q (q (w 0x23343b28878856f 0x150c46588c5117e 0x197c15b8a6d14a6 0x11946d48097001a) (w 0xf5c25289510c76 0x40469f840e856f 0x2fd4491432399aa 0x11f4412842385a6)) (q (w 0x3440888cd10f2 0xadc26b84651b52 0x254431d82590646 0x259c24383d7094a) (w 0x294c065815284b3 0x5401f8016856f 0x115c08e84f109d6 0x129431d86451806))))))) (q (q (q (q (q (q (w 0xec094403f84b2 0x16c31480bd04fe 0xfdc40a864909d6 0x225401dc4931a9e) (w 0x24b42c986c703fa 0x150c12c84930b9e 0x1294232833503ce 0x1fcc6ca427f88ba)) (q (w 0x21e446588cd0706 0x34d46d58c8f117e 0x11741e5827f1a7e 0x197c252833508ca) (w 0x9fe2a18097001a 0x9fc175803f056d 0x13ba13fc00d0a86 0x353c0a98d7d10d6))) (q (q (w 0x159428542b799b2 0xf0c278880f0836 0x54e15b864502a6 0xfdc2788adb0025) (w 0x1b1c01d81fc8647 0x964249892d0b26 0xee25284c91806 0x35cc45f881b0b55)) (q (w 0x373420dc129041e 0x62e1e5818b065e 0x7f46e683af0835 0x177c12a8297015a) (w 0x1b467181a708d2 0xec0c5850b0006 0xc8c273805500b6 0x132408e83cb02a6)))) (q (q (q (w 0x1924333866d1806 0x129415b863b0c8a 0x25c2d8800d0cbe 0x316201dc27f04b2) (w 0x13c400b8565007e 0x964007845d0196 0x353c69a403b8076 0x40466a8259094a)) (q (w 0xf0c0a58322807f 0x34fc01f863b0992 0x9642528cd50202 0x232c4d488cc807f) (w 0x199c336881110f2 0x25c01f803b10ca 0x2adc0094097801a 0x164c0d086250a16))) (q (q (w 0x16c04b8493125a 0x12941fb832309ce 0x191401f803b04b2 0xec0828c111a6a) (w 0xec08282b7007e 0x96400684a5007e 0xf744c38894801b 0x133431d8d4f0996)) (q (w 0x4e12c84a5001a 0x159462c80cf0a15 0x18f466c8013002e 0x96400684cd0c76) (w 0x108c466400d894a 0x4e4088879104a 0x51c00985d105e1 0x546e88dfd0982))))) (q (q (q (q (w 0x14b400b84f10a6a 0x3652009c00d0a66 0x22fc46588cd1bd6 0x133c1e580131182) (w 0xfe40658c7d1846 0x37f426084f10ad2 0x129400a801715ee 0x34299852d0a1a)) (q (w 0xdec28f8d308027 0x24443db87d30bc2 0x1f943f587ed1346 0x17e42ce8c7f0702) (w 0x104c04440158cf6 0x173440a80310bea 0x22fc1ed8c17080a 0x21e446588cd002a))) (q (q (w 0x34fc25284d5118a 0x19d446084c1088a 0x37f42b483f919b2 0x34fc001806d15ee) (w 0x14cc296850d094a 0xfca006c013001a 0x3600680138b9e 0x2aa200ac7cb1131)) (q (w 0x213c4928d95010e 0x1fac23589a30f6e 0x2b4463f89210fca 0x22842f3867b0b62) (w 0x2c940168d00802f 0x179c479887d085e 0x1aac1d486b48063 0xa041f180a28077)))) (q (q (q (w 0xb7c0f581f50362 0x1f41ef81b30086 0x4ca01fc22505fe 0xd62044cc7d0b72) (w 0x1924099409783ee 0xd3c57040ad8c76 0x105429f84d0820b 0x10cc49a4153881a)) (q (w 0x2daa0c5c56b14b6 0xa1a0d0c2d3068a 0x2bb456341a78ed6 0x22b42e9885083fb) (w 0xd9422a8b9284b3 0x8ac18f8319043e 0x17e433d839b15d2 0x3bc0ac427f8bce))) (q (q (w 0xade1ea817a8503 0x117a16fc5cb10bd 0x129c4f442f18aaa 0x1fa434b42ff8952) (w 0xcbe08381328647 0x8821d4c54f1159 0x8862f6868f0c5e 0x1c243d6801f1bb9)) (q (w 0x886290822087b7 0xf6e3cb8bd507b5 0x153c65988f50441 0xf7e023885e8443) (w 0x3442943e390a6 0x372055c85f0156 0x1ae443040dd8226 0x1254589859112ba)))))) (q (q (q (q (q (w 0x21242e388570d36 0x1b42c843f38212 0x199435c8d9d07f3 0xfcc5bf86eb10c2) (w 0x42442485c710ba 0x6fc42f80ab10a2 0xfcc361892c87e7 0x5040d043f390be)) (q (w 0x2bbc42e41a186de 0x320c35c86c310c2 0x205c1a281a1108e 0x7dc06e81ed1006) (w 0x21240df83f31016 0x217c05588510212 0x2c4c247848481bb 0x16bc1cf8b7f0c06))) (q (q (w 0x1ffc3ae83770cb6 0x212405588511606 0x2e3a1f9c85f0212 0x218442e83f3039e) (w 0x165435c86c311f6 0x42442480dd0b26 0xddc65d40dd90be 0x2144589830b1606)) (q (w 0x14d440b81c50156 0x37442f81091092 0xc2e023885281bb 0x1ffa06ec85f01ba) (w 0x218454a88d319ba 0x3742a180ab10a2 0x211c42f81091092 0x196c64184031736)))) (q (q (q (w 0xfce42f804710a6 0x4244248d0f10c1 0x211c42f80dd0a86 0xfcc40580ab10a2) (w 0x351c06189668807 0x211c201856d0ace 0x217c023885301ba 0x104e2e7885e8807)) (q (w 0x19c1f383d90239 0x200c0af84df0e9a 0x13140db87030f22 0x254406b84990952) (w 0x104c42e85e70326 0x159c4b78d47025e 0x2ac428865b0ada 0x202c42a80dd0a86))) (q (q (w 0x100c20f834707e6 0x424424804710a6 0x1db4430411d90be 0x100c20f8347023a) (w 0x42442483f31016 0xb7c42f80ab10a2 0x36543018a628157 0x237442e858b153a)) (q (w 0x42447d894b0fee 0x2ac35c88610d86 0x3742a1804710a6 0x11e42f85c710ae) (w 0x11e02382df10a9 0x2ae0f88b7f19e1 0x1f3206ec6b910bd 0x424424837708a6))))) (q (q (q (q (w 0x200c15980c6823b 0x171c21e869b10ba 0x382063c1091092 0x91c43040f981f2) (w 0x51c56083c8836f 0x7b45ee817503da 0x91e1f181ed16c2 0xf2657b860711d1)) (q (w 0x175437781a305b1 0x91c16f82790482 0x9062b586c50826 0x15ac12080dd0b21) (w 0x24cc06e8d9c8483 0x104c2b5824100da 0x37642f830b0cda 0x90642b85c710bd))) (q (q (w 0xb7c42a854300a2 0x37c2028c85d09aa 0x212c2e38857023a 0x14434d8b7f10be) (w 0x282c68185db0a4a 0x214c023884f18fe 0x179c362884907be 0x104c42e82df10aa)) (q (w 0x14606e88610cf6 0x215c61e8543018d 0x2444055885f0b8e 0x1443f887e50eba) (w 0x104c42e82471016 0x1b1442483df10a6 0x902028c0dd10c2 0x2164028850d06d6)))) (q (q (q (w 0x217426a82df10aa 0x212406e88610826 0x37e40d940518d8a 0x68c6ff83f88157) (w 0x6dc0c986ef0d72 0x424424849b0a86 0x214416f841310be 0x574023884f00a2)) (q (w 0xabc19e8270818f 0x286c06ec7f70552 0x17e44a58a5f153a 0x211a08ec5e70736) (w 0x6fc65f8049083e 0x64c37786b901ae 0x574063811d10c2 0xb7c42a884b10b2))) (q (q (w 0x42442485c710ae 0x2144023884f10be 0x31e209885d00a2 0x1bbc43085610239) (w 0x2174063880b03da 0x42442b88490826 0x212c42c885f0b8e 0x14442882df10aa)) (q (w 0x1461f18047109e 0x364443086b900c1 0x20c24a840507ce 0x3654401880b0796) (w 0x253c3db81db14e6 0x1a5c3f887eb0eba 0x215c42483e31626 0x179c42f85c70212))))))))) (q (q (q (q (q (q (q (q (w 0x2154293841310ba 0x205c023884f05be 0x1ba42e2406180a2 0x1a5c43087f10b36) (w 0x216458985e706d6 0x11c42782df10aa 0x215c3338051102e 0x214408488490b8e)) (q (w 0x11c427852700c2 0x2182041c051102e 0x18c0a6856b04fe 0xb7c42a8083108e) (w 0x215c03088510cce 0x217408488490b8e 0xdac163886080c7 0xb7c42a88590a4e))) (q (q (w 0x14440b8047109e 0x21242e3885700c2 0x18c405885d0212 0x213c391886080c3) (w 0x18c40581d7008e 0x4244248051102e 0x64a023c061108e 0x18442380470186)) (q (w 0xc2c08482df00c6 0x18bc64b8cd0808f 0x29244cf84bf0c6e 0x217c2e7804680a3) (w 0x1e72030c2b5008f 0x8740d940638aca 0x30e0e281a08107 0x3472063cc9b1629)))) (q (q (q (w 0x52c4aa410983ea 0x64e2e98046823b 0x16dc2da82a91979 0x68e11d80468343) (w 0x6de23b81dd0b11 0x11a0edc1f91931 0x25b434e40818102 0x8ee076899283bb)) (q (w 0x6ea028c0f300a1 0x11a0ddc5630152 0xbcc1834241846a 0xc0c1e18df9030a) (w 0xab41aa81e70416 0x140429e42478226 0x5dc5cc81f9102a 0x10e4089814b179e))) (q (q (w 0x90213fc355055a 0x9fc1238aff195a 0x9640f38113094a 0x22ec4af8cca848f) (w 0x8dc14e88b30d5a 0xe9c02382490456 0x2b419c88d90756 0x10401a81b30522)) (q (w 0x22c4087817b0016 0x158c1178cc08017 0x2354579817f0306 0x268c48888b3033a) (w 0x1fc43f283f50e2a 0x31a404483e70d26 0x28c293867b083a 0x10c19c81b10116))))) (q (q (q (q (w 0x22d400d8c070366 0x2fac0fa81bf04c6 0x53443a869902f6 0x11a01ac10f02ee) (w 0x22c401a8041843a 0xcca01ac00b1136 0x139420240898d76 0x10dc1d7866d0d5e)) (q (w 0x10c0d883a70146 0x22ec02081b30522 0x7d4131800b006a 0xfc087817702f6) (w 0x2fbc023400b821e 0x11a005c0090016 0x2c12c40358106 0x76c023400b848e))) (q (q (w 0x34d2005c10f0016 0x1dc2021c1f906ae 0x964005804306ae 0x2b243358d9c8147) (w 0xcac4ba40ad8cda 0x6ec0ce8091011e 0x1fc43f2871b0e2a 0x22ec33d83830d26)) (q (w 0x13d42848875015a 0xebc0c7828305c6 0x6c40c288d9074e 0x5f445a88390672) (w 0x307c11340ad837e 0x11a0bec1b3190a 0x86c0be819d8232 0x149c05681b302b2)))) (q (q (q (w 0x22040fa8beb100a 0x32141cc8c070146 0x3fc07783071136 0x96412380430ee2) (w 0x1c4023400b8016 0x31fc31088b08087 0x150c61e87f711e6 0x149c0a583f709d6)) (q (w 0x8f4023407197d6 0x141c32884630b82 0x22cc3388c1d07fa 0x1c634c814b00e2) (w 0x226c0388013116d 0x10ec21a840480e3 0x99c68185d88147 0x188c30e87d90fda))) (q (q (w 0x16943e787b30f72 0x22cc2ce85e710fa 0x11c2e685c91162 0x10142358489116e) (w 0x1cc20e889b180e 0x22cc2e188b6815b 0x1e243dc8d5b0b56 0xf2c2d684bf1162)) (q (w 0x126444d820f015a 0x27a4039817701ae 0x312400784eb0ae2 0x2b60a5866d09de) (w 0x1ab414e82a100c9 0x19646c83af074e 0x4403980ad0252 0x1904293865514fa)))))) (q (q (q (q (q (w 0x22ec0a5866d09de 0x1ce5f5889b00e2 0xb3c094816f00c9 0x19632a86410022) (w 0x69c43a83f700e5 0x2c00380711176 0x2c5b0824704b2 0x7e462e407184b2)) (q (w 0x964005814b00e2 0x1c632080d88017 0xb8a039c3d50155 0x13da055c14d071a) (w 0x9fc53340ad844a 0x65c1d840d98226 0x307c0878d3482fb 0xc140d441a78a96))) (q (q (w 0x207c1ea8df903d6 0x6ee28685790d92 0x155463f88f5138d 0x22fc0dd8825100e) (w 0x37342b988cd03ea 0x8d42e983850b9a 0x174412c800b0af2 0xed412886108377)) (q (w 0x7ac03983fb0772 0x2d841ab889480e7 0x8f607f828083b7 0x13ba123c359100d) (w 0x22540a588411306 0x51c0a5889484c7 0x6ee0dd804684cf 0xfa13fc251066d)))) (q (q (q (w 0xebc1c2403f821e 0x2fcc10782910d5e 0x179c34b87eb0f6e 0x19b4087803f117e) (w 0x232c46081970672 0x2240d888411592 0x20541d78178807f 0x193425683c50d5e)) (q (w 0xfc133890f09d6 0x21040d881970cda 0x2246fc88250a46 0x2a9c02982a2807f) (w 0xeb41d786a302f2 0x1ca41f389a680a7 0x23cc34b8d190152 0x11dc4e387a70f4a))) (q (q (w 0x232a054c523180e 0x7d440380a90c12 0xa5c14e82a1076e 0x29f2054c2830bee) (w 0x14c05486ad1306 0xce43368267081e 0x6c40cb882511b2 0x22456a85431082)) (q (w 0x6146fc818f060e 0x5da054c03f0ade 0xa8a140c10f00fa 0x2ac454083ad0d46) (w 0x5b412282910162 0x236403d803300ee 0x43c00381b1032e 0x926124804682db))))) (q (q (q (q (w 0xa5e14886ad053a 0x83432b86a706c5 0x8941308229048a 0xeac0588297043a) (w 0x5b40bd81f5075e 0x1c087828109c2 0x19b401f85710152 0x65c6fc88d90156)) (q (w 0xfe04488410362 0xebc3258237008d 0x18340d8819702f6 0x22442088d9007e) (w 0x1f6272807d021e 0xebc019829119d1 0x43c03e8ac702ee 0xfc30681b1032e))) (q (q (w 0x1f6044884111b2 0x3074029864d19d1 0xc1c03e8267081e 0x37e42b78ad5031e) (w 0x18340d88197030a 0x22442088d9007e 0x193c1d782d680a7 0x2df435a86b10c7a)) (q (w 0x19b401f860d00a6 0x21040d8819711b2 0x9640dd800b0112 0xe244c08226807f) (w 0x8f40c7821b04ae 0x2252029c6bf060e 0x188445f407d823a 0x271c3d3874f0153)))) (q (q (q (w 0x19340328807041e 0x98c0ed8d751306 0x150c41288410cda 0x228c28e8573047a) (w 0x224005803f01b2 0x9640a580070376 0x9640dd80891196 0x19608780348017)) (q (w 0x210456a800b081e 0x8f412c81bb0112 0x19411e807d007e 0x9640dd8089007e) (w 0x6cc61b818e8017 0xfdc0d380ff060e 0x190410d84ef04c6 0x1941338c490016))) (q (q (w 0xfc04485730cda 0x14a005c2590376 0x15cc13388951892 0xd60d980350112) (w 0xd408780ff1129 0x189c31540358112 0x193456a82bd0146 0x98c08e898308fe)) (q (w 0x3c35f88410cda 0x19540a58c49000e 0x1c336816f04c6 0x15cc0a58c49031a) (w 0x2ac401f8035001e 0x6ec04488410016 0x1c4277400f84b2 0x52c007817700b2))))))) (q (q (q (q (q (q (w 0x19b401f800b006a 0x228a005c2590376 0x193c0ac400f8482 0x48c60640358c7a) (w 0x126c6078879050e 0x17c42f403f8a3a 0x464164817c80a7 0x2e9c0e8885f100e)) (q (w 0x126c02988790282 0x20940f5854f0a3a 0x81c1ae88b9007e 0xfe4f1800b0366) (w 0x11ac170805b0211 0x201c552858102ea 0x2e9c47581d10f4a 0x14740a083610a9e))) (q (q (w 0x352c35d88b910f2 0x6cc103835d09aa 0x87c128800b0936 0x12e44124053807e) (w 0x16624d88b910f2 0x87c02981eb1356 0xd74005803f0c86 0x6aa01fc1b3040e)) (q (w 0x3a029c1a50322 0x6cc103835d0962 0x105c451405f807e 0xfe01f805f13c6) (w 0x3a02fc54f1135 0x3e005819300b2 0x22fc2a681c71941 0x232c41288cd1146)))) (q (q (q (w 0x278c20b821b1172 0x2c007821f05d2 0x2c74050400f807e 0x69401c829b087e) (w 0x352c18282570352 0xe60f581b300e6 0x15240f580831b91 0x6cc14d805280e3)) (q (w 0x2b46e4405383d6 0x1524128807100a6 0x7ac01f86c913c6 0x228a007c00f0072) (w 0xe5c1d840398b7a 0x51410d8275044e 0xcc1708d3502b2 0x13545e7817b02ea))) (q (q (w 0x7e401f81b30016 0x3c0fc8a59001e 0x209429189ea801f 0x226a019c67b10f2) (w 0x245c01fc047046a 0x14e00588bb10ea 0x3e02385d1001d 0x1c60fc8a59008d)) (q (w 0x2a039c1df1355 0x3c0398df900b2 0x82c41a405980e2 0x20e0a08bd280fb) (w 0x226c438805f103e 0x9046fc83390016 0x65c03883b7037e 0x3c02c807d0362))))) (q (q (q (q (w 0x20840e1880480bf 0x259402340898832 0x16403e805f030a 0x149c56b4059801e) (w 0x17e45d88751042 0x2ec443d8c0f104d 0x126c26a851d115e 0x7d46ae405f80be)) (q (w 0x207a050c04700fb 0x37e419c8b510482 0x148c04140a38016 0x22bc051887b104e) (w 0x37e419c800b09aa 0x284044805900a6 0x14e0078df900e2 0x37e419c805f007d))) (q (q (w 0x2c43a83830d32 0x22e201fc071001e 0x1c401f88bb0d76 0x148c6ea403f80a6) (w 0x21e4412854f0282 0x37e419c800b0d76 0x16601f800f00a6 0x48c5e9807d0831)) (q (w 0x11c11a8175103e 0x135401f8059115e 0x1c46fc83390016 0xfe0078053075e) (w 0x11a029c8c50009 0x3c40234005800a 0x17e68388a280b3 0x18ec33484fb0f45)))) (q (q (q (w 0x23640238c89107e 0xfc10f800f1ada 0x1b042038046801f 0x22940ef8b9a807f) (w 0xfa03ec11312e2 0x2a01fc1f91a7e 0x1f401f88c9000a 0x25c400580f7001e)) (q (w 0x34d40fc8c5f001e 0x64c007810f01fe 0xfe2a28c5e800b 0x1f602385d11b99) (w 0x11c00585d300a5 0x1cc00b88a48107 0x226c40f807d0c2a 0x173444e83d5000a))) (q (q (w 0x11c00781130106 0x16007808312e2 0x5e0058053008d 0x227a029c3e50b31) (w 0x1400781130b92 0x22f200bc017008e 0x230c43b86a90b96 0x1dbc039803f1b82)) (q (w 0x2c293810f01fe 0x171c44f83d51046 0x140078113002e 0x2e33d8104800b) (w 0x3e1a785230d2d 0xf1c0a5898315cd 0x21e200bcced1a7e 0x5e0c980170cea)))))) (q (q (q (q (q (w 0x5e40fc8bb31171 0x150c0028b99104a 0x2b9c33688cd09d6 0x52c0088ced1306) (w 0x31e2008c0170326 0x171c454401796c2 0x1ce1238894807f 0x43c07f81c50031)) (q (w 0x2260e288248107 0x73c00c80771001 0x2f3c0bd8145038a 0x22200cc1bf02ea) (w 0x47c553831f0cd2 0x87c00c81130106 0xf540ba4019837e 0x1ca00cc1bf0032))) (q (q (w 0x34d2039c1bf039e 0x1cc10f81df05ae 0x6fc00c8149028a 0x87c4bc80468033) (w 0x640c988ee80e7 0x1de11c80468033 0x20e41281d71021 0xc52044c4590811)) (q (w 0x19b46e240a18c92 0x2ae08b83e08147 0xf2056c5370e41 0x7bc426403d83ce) (w 0x3660e58c088163 0x2c82078c6050701 0xeec43740f784b6 0xae1dd802a820b)))) (q (q (q (w 0x1312084c6010bfd 0x33ac11f4117868e 0x4762888b568233 0x9ba08fc1cd0441) (w 0x79451d414b81da 0x3ae07584bc82db 0xd2028c34f00a1 0x193c31e82bb0662)) (q (w 0x5f615f804682df 0x11a0c2c2c1008d 0xb24023418d8586 0x6461658046831f) (w 0x11a0cbc5c9008d 0xae402341a5859a 0x21e0438046834f 0x11a03dc07b008d))) (q (q (w 0x8cc023407580ea 0x11e03f80468353 0xc6203fc3871a89 0x8417a41ab8346) (w 0x3e2074c0e902ca 0x20444128d6f0696 0x20946b78aba81f3 0xbbc31b87108363)) (q (w 0x760108023003a 0x972011c555120d 0x36820c6c18d034e 0x69e20a840d1082) (w 0x2efa0ddc51d1a99 0x5dc63c83f700ee 0x32c20e1c087029a 0x179c11841d788da))))) (q (q (q (q (w 0x15a403141db8bda 0x77e0d18acc80c7 0x3e6412852701f1 0x5ea103c36f1b19) (w 0x4040ba420b80f6 0x5e40a48d348437 0x51410d421d99be 0x86e0218d34828b)) (q (w 0x5160a28ce5043a 0x3040d4809900fd 0x34d203fc18f0492 0x2b1c1e0822181fa) (w 0x10c00842259746 0x1dc0a883188023 0x5d402b822082a3 0x34d202bc14d02f2))) (q (q (w 0x35ec60842218202 0x2e442988188844f 0x5da0c4c4c1044e 0x61c06a4229810e) (w 0x61e1b7890481ab 0x8c60a4807718c1 0x2692008c0070021 0x8ce0a689490346)) (q (w 0x87211ac34b1b61 0x694248423799ce 0xc640d4825c834b 0x8e63f0899b05ca) (w 0x22e211ec33f15b1 0xdcc685423f8326 0xb545a38a650a4a 0x3b4251855f0ab2)))) (q (q (q (w 0xd1c09783750476 0x252c147844c8477 0x16744f2869d124a 0x84c2d242418cf6) (w 0x6441d942458be6 0x83c1244191871a 0x5461c68150848f 0x62e051818b0005)) (q (w 0x62a128c1fb1bf5 0x218c00140df81be 0x5160fc81448317 0x62e55e8b8d0315) (w 0x165c2ca852d00d9 0x15b42b3800284af 0xa7a12bcab504ae 0x2a4c35883f50c9e))) (q (q (w 0x19b42b5838d1852 0x10c03d8d3484b7 0x98e53f840a84c3 0x1a34690426f99fa) (w 0x274213ac5110a42 0x270c691428183d6 0x1b0441e817d00c2 0x2b0466f8d788523)) (q (w 0x1bb459c872a852f 0x3ac550812b024a 0x3b41a18dd7180e 0x21c560821c8537) (w 0x1a346f8421d83da 0xf24001429d8a2a 0x24b469f85370a5e 0xada14fc56b0d7a)))))))) (q (q (q (q (q (w 0x28846e342a183da 0xa8e28e893d11e6 0x922156c0870541 0xa149c3170526) (w 0x34fc3428a03015e 0xad60c783ec815f 0x150c4d18b79164d 0xedc0308d22856f)) (q (w 0x54c1ff42b983e6 0x37c0fc823100a6 0x19bc13b86c1010e 0x14e4a1806d1a7e) (w 0x4c206fc12d1aa9 0x293c5d34153848a 0x126c23b81d110b6 0x87c0ef41d18a9e))) (q (q (w 0x9162a7899483bf 0x337c0bd81fd0241 0xe4c48a8a308243 0x302c05041fd84aa) (w 0x7f418c8989164e 0x33ac03c80b88143 0x1ad44b48c811892 0xe34336868501ee)) (q (w 0x17416e40b983de 0x1761c680bb1902 0x1e40378cc31a69 0x26c245805c80df) (w 0x1760f780b90006 0x2ec32a80990411 0xe34336846709e6 0x120420a840d03de)))) (q (q (q (w 0x32040578a3080f3 0x25458b80bb058a 0x1034240807919d6 0x1760f7806f00ba) (w 0x37c2037c64f0141 0x33b44c140798a2a 0x48c51e857c812b 0xf5c3368a531876)) (q (w 0x28626080a30006 0x9ba057c7d304e9 0x25427740b9966a 0x12940a6808718ca) (w 0x19b4037831c812b 0x265c57b406f9a7e 0x130411381891306 0x44469a40f79a7e))) (q (q (w 0x33ac4c58d3483fb 0x30413e838684df 0xcea03fc07f056a 0x3ac0b4427585aa) (w 0x4944c8893d0e0a 0x283c0b687550eae 0x9d437c877304c6 0xbda075c0ed03ca)) (q (w 0x264458288910422 0x29943aa812b024a 0x98c4ba8cfb074a 0x11b44f086f90ee6) (w 0x1b52092c1e501da 0x27143ce412b826e 0x2d14588818908fa 0x21e209bcd3f094a))))) (q (q (q (q (w 0x271454780d7030e 0x3dc0c4879d15ce 0x74c466866d1622 0x304469f84a5196a) (w 0x148c1a388a3104a 0x5b60c9850d0a3a 0x84640387cf1271 0x3ac1b983690249)) (q (w 0x21c14b40eb88da 0x34451412583da 0x64c0b688b904fb 0xaee2e188c0852f) (w 0x254c17c826d13ca 0x1d4c3aa89111322 0xddc6ec8c4304ea 0x2044076889311de))) (q (q (w 0xa5c2928515068e 0x24444a9426d8326 0x310c13a87530212 0x232c47783771bb2) (w 0x224c1a3851504da 0x64c408829701da 0x230402480a88213 0x23bc14f88cb032e)) (q (w 0x204414b8109119a 0x224c462816d1172 0x73c5a540498326 0x26840408109900e) (w 0x15a42b280ab04ce 0x9b61bb867b0a86 0x48c40381cf1585 0x31ac529849710f2)))) (q (q (w 0x18ec466826d0b26 0x62c26686bd068e 0x62e0f684a5021a 0xddc08480810349) (w 0x15ac03188cd0cf6 0x2061a381ed0a86 0x2d2c02685630859 0x37cc4e68ac3140a)) (q (w 0x73c5d7887905a6 0x201c33d83770956 0x123424b88cd0f3a 0x16542c986bd0906) (w 0x62c45183470102 0x22e402481ed1126 0x1360c9850d02da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1918659562391637983241),(1,14631420108),(2,12953264180),(5,1711437683093839901),(6,15101255893),(7,1711427238538682397),(8,968391030826279047),(9,241),(10,963886877013344311),(11,9150553422451289825429),(12,100609676443681),(14,1866192151478474986872263139205125),(15,1261025489527685125),(17,4685909894467978453017),(21,32039855012066195602448405),(23,130868728892618215167950853),(24,8458044611211885939178449555259421),(25,1116992773616033889),(26,138001326964788),(28,1144050659156983990),(29,77078245480485829779923105),(30,120960574332980),(31,136903559790678),(32,11074052148),(33,10268778631),(35,1122437),(36,7932807100405729730613),(37,1445691218205130777),(38,8892299003765792972853),(39,1117016415599337500),(40,3394583752918641844253),(41,5172608729671680297203767103119513),(43,7932924198398383562884),(44,9076667382909312974900),(46,42374010713468591236943382798914527377),(47,1736788),(48,12953460911),(49,1117016417613045964),(50,103364361756724),(54,15101280465),(55,631421964071223009182957887638),(56,123708011389076),(57,118209782014004),(58,1122439),(59,12282290311),(60,61146779985817524549307486857830203436),(61,10268778629),(62,112),(63,34563842860982087089424743090464366728),(65,1116978479695929377),(66,16644120592),(67,1253513),(68,136354408931537),(74,9076766475295254659225),(75,1013394038529761332),(79,1013422626637553797),(80,46528172780752554450484786790641434649),(81,9445881515601102069975),(82,9408920465211793801364),(84,2031716),(85,981901830580838533),(86,1013431975707648145),(87,70617529443403836362141369471638913068),(88,9445602261083559796881),(90,77078097897519442973646900),(92,435580207154417300728231668213643884101657),(97,391848905400557597),(98,3468280650071422443539),(99,38387896287281850947977286),(100,130869245464505973024653331),(102,4685981958111746293808),(104,1013427027905290373),(105,1117016417478754461),(106,7748474770410060284051),(108,1441187618577842201),(110,63639082472961876895771366305397448753),(111,10330613577174139445273),(112,1945605622263676948),(115,2031845),(116,93097618525725993520513029),(117,153825244086824922074707079235743999500313),(119,12013690932),(120,4686022490508392587311),(123,1148536116775280797),(124,1116978479696093249),(125,207993875794555023565875363844),(127,84122639949876),(129,86321663098932),(130,32039855012066195602448388),(131,117107988783156),(133,3136216726102398369804),(135,84122639835188),(137,117108257234996),(138,5704687645),(139,1878060422603907092),(140,1040449723704688772),(141,117107988668468),(142,486442092177580064),(143,508960090045915161),(144,529902416597917837545916399669),(146,123709487816857),(147,1396149973036507155),(148,1098981675118133300),(149,14647012062338903752708),(152,3456759802610970293228846808983953707041439748),(153,1098976176620339252),(155,77078171670981640730615965),(156,15827698255900113534995),(157,1107989974219931700),(161,3800421137435417001991),(162,1013427027100229785),(165,2150183032292206961375767593132057),(168,1148536115432972423),(169,2182505629416499868398780233500046081049745605006635188228),(170,963853893275656326),(171,1116971878934913049),(172,1098981675118002228),(179,463918594066161671),(182,968327252440260661),(183,1130499174854459444),(190,12953460909),(194,11879686289),(195,2398346975800010735636),(196,9408825884122060963997),(198,132503634845858),(199,12953460881),(200,9445881516148374601911),(201,249),(202,11806335077677747380245),(203,231),(206,11611185204),(208,487303127007551872439725161050508355837996),(209,15503646887),(211,1117014767808667798),(212,12282355879),(213,127006345191574),(216,5760818392850275138567514049970208),(217,103365100077108),(218,1261060126694121492),(219,12987016787981905403921),(220,119697676144776449953742892),(221,14020011938111033974837),(225,1117010917370077337),(232,3245564387343935862153476865433617),(235,12987016787981905813536),(237,1459228408990441476),(238,38387896287285699708321854),(239,1148544911525994548),(241,12987016787981905371153),(243,16443416628),(254,959350843269857414),(256,2576145826152975343767180265832514),(257,1324087980348203014),(258,208914457526331),(259,3984789486886082314262),(260,9076667379610442629270),(261,87971199090821),(262,15436906723),(264,125737435473562470103916609),(268,1315079681447600132),(269,84122438541444),(270,123707340333209),(271,12282388532),(272,959350843269759108),(273,572004987136622614),(274,7932924198398383562902),(275,117111814070405),(276,10268885140),(280,1148524020133732487),(281,127008022913177),(282,4685855836428371755037),(283,959367336682528904),(284,1148518521837469846),(285,2292174754798240078908346274676761),(286,169328750534676),(287,1835104),(288,520010942184133841243005992726611813154860),(289,34155954874775461760983065),(290,1585329197751656465),(291,96768164429861),(292,96768164659336),(295,18611342099260499994968268333807779889),(296,77380661308229888955785268),(297,1751958533056086060),(299,1153061707440627872),(300,1753174),(301,633902377990565716866308251831),(302,102266259734690),(304,10268852361),(305,2292174755704676234238833057022001),(306,1098981675453677620),(307,1117010915356762244),(308,51177306289149382257757807293560307716),(311,9076766462650870710404),(312,69288301455047769355612546311119028268),(313,130870204740245898366582796),(315,631423777828900811304695251101),(316,123709890871453),(317,851275997957562420),(318,136354543099988),(319,9224227824150619832372),(320,869281050014056581),(323,1148524020133707828),(327,1612345298024652847),(328,9408852893621774688409),(329,57733181580107307937882248),(330,62871743399174749788635270),(332,279804977649934889141087240209),(333,3791562296360821910171569200845878275413827593),(334,61146779973435101546671171214850261036),(335,1148550411231879325),(336,1013396238089912372),(337,1878054376632188948),(339,3579082729298288107545),(342,123705595469876),(346,869299194304897169),(347,8377266591293972110636992688807974),(348,9445746381771072880797),(349,16644972646),(360,74962403673992324487102516),(365,26296350433634148407255060),(373,702645114753835061),(374,107598382906348208862437427),(376,4685909887870103191581),(381,1153061707440644256),(382,7859114711802325475380),(383,117112150016204),(384,990910129816969268),(391,9445849982156366151837),(392,26297272838396777641328665),(396,104465886920854),(400,29319587432452852163985428),(401,3984933619668491968572),(403,1396149423549374486),(406,549492487161913373),(407,9002970472558433034292),(410,118211795263540),(425,262462633392378466706752110620),(426,990910129816936500),(427,968361891083739188),(429,954848892909838389),(431,436896998315532343),(432,1540284404713824311),(438,1612345298024800335),(445,1720444884026351671),(450,118208238657588),(451,869299743725289634),(453,15089819494548301324294),(455,508963389520125997),(461,13245334264205454123073),(462,1441187619047645232),(468,136353803935839),(478,262474421489161483201370275844),(479,1148518521434718260),(489,1459212463857246212),(490,86321931657268),(492,1013422629388877957),(493,4783663670329027200572989040990183928629477394),(503,10810269459887294103618),(512,2031728),(517,15053020595190753755202),(520,1098981673708707892),(532,208915397189701),(535,1878063173799215172),(536,126941195970631135958433804),(544,188022595969049),(549,1657386792527716400),(553,1860056472676524094),(557,42540468498610616544949476626693521564),(558,120960574447668),(562,990909030104334388),(567,3023169),(569,1121520016703365172),(573,277330608654923736974124138512),(599,74357940935342691024519315),(603,267426182052153896868315103252),(608,140202162692303),(609,117111142899764),(617,1396220893684228149),(620,117110606028852),(622,1148524020133584948),(630,74357940782199408342237236),(632,123709488226454),(639,129661795582611912733114394),(641,572016532612694076),(647,1585320401255964704),(649,3579078225696647258134),(653,12987016787981436035104),(655,111234309995293603084910637),(661,2150173130585465956269840052797468),(669,123160135106716),(672,4501491996077509025817),(680,1098981675117879348),(698,126035977440033199230722100),(699,136349240860804),(701,4685981958111478120480),(702,138003005079700),(707,34156213174251582665654304),(720,15385543905565840547900),(721,4685968444562810036279),(723,314473646385412920766806753312),(724,881497936505247464562423439365),(733,391848905400557600),(735,13245334262553636167702),(747,279807395833728110513388732462),(748,279808000370424893023302664236),(749,208914457567291),(750,1974465),(753,436895897126084633),(756,117108525670452),(757,1245208),(760,549494686453735501),(766,13208377720165357772847),(775,1153045214564942031),(777,1080995317645164718),(779,4685981954812272091156),(780,633902378212016731488876503255),(784,229),(790,32644723786275777511981076),(796,1878068121400131634),(812,17614360242809067532637432951517421589),(815,125908847091925),(833,34155954870289456265691158),(845,1013431976714281105),(859,29319587441460051418726420),(872,1751936540138848260),(873,34156176199688194714189870),(875,414377898989232148),(876,15237379929192538488851),(877,1823994134176776196),(878,1842008532686258180),(879,229254953082957),(880,1878051626175340564),(881,436895897461628953),(882,3394583748519789887508),(884,3547445),(886,2435051291319650533380),(889,3350797),(890,14352044320389790793794),(891,14499618272979467206722),(894,1612345298225864751),(898,3449113),(900,3514649),(901,3547417),(905,3514653),(906,3547421),(908,1108003719927357575),(909,3547423),(911,136351656370199),(914,3350821),(915,3252519),(918,1819512527466643500),(919,1842030525603495980),(920,124826092304153396034289690),(921,126035018123768025208995866),(923,2398355982999265525792),(928,3383607),(930,572010482681421849),(933,3547447),(936,1148554259522642124),(942,3547457),(943,59485184138905808780496886024922054700),(945,27808503967427209403219985),(947,34155954888306602816315445),(948,11843381704155617222678),(953,14610298737421724516418),(956,118209782218905),(958,262466260059102798556430442500),(962,1878051627853185084),(967,29319919505397767626555414),(969,3449175),(971,3514711),(974,136354073264332),(975,3136239255646682480669),(976,232759023736076107084845989908),(977,1116993323170717828),(982,3514721),(987,3449189),(988,3481957),(993,3449191),(997,8523538487),(1000,34156213174254881468710950),(1001,3481969),(1005,1148541615004549255),(1006,9408969986661927780404),(1007,1153045214430232671),(1011,1715933587817988144),(1018,1396163717603188789),(1033,1878091761571389541),(1036,262471398990104467996261335084),(1044,134702926586022),(1046,1013431975707672733),(1051,15385071001762416197637),(1074,1013428127953821748),(1076,27808503967441504933453846),(1078,229253879078941),(1086,1878060425020145700),(1091,1396163717603188774),(1094,3689691126247949647876),(1095,27808430103891370167156756),(1127,1441187618913443869),(1131,1540282755446382614),(1133,32644576221334235582300180),(1134,3416421),(1135,34156213174253781957345348),(1138,11363577188362450542617),(1139,3579060210200169848857),(1141,3383639),(1142,18740379584583234373206036),(1143,136349642924065),(1145,3416445),(1147,4501491996077509541920),(1148,4501460470880117825568),(1151,14093884496544566927422),(1152,1153061708313116883),(1153,26297272838392927807021076),(1156,436899747228819511),(1157,11806425167262682431505),(1160,3383679),(1163,69824827531319),(1167,13577312605488510672943),(1169,1387137825643929625),(1170,1612349146651205702),(1173,3121473),(1175,29319845709414273399390228),(1176,38387896273767753061204000),(1177,127008694296791),(1180,13577312604388260847633),(1181,26296424243129542303227924),(1182,3416405),(1183,38387564200851427920756801),(1184,29319587310857861718024214),(1185,1148541614736023735),(1187,2398355981899552555040),(1190,1080995317645164711),(1191,3449173),(1193,210015244632126),(1195,15237582613718174720022),(1196,1720444882952658999),(1199,4685981958111746293798),(1201,14093884491596093440062),(1209,107),(1210,262470492037476332793191841836),(1217,968383332164452484),(1218,42540468498610616544949466179386720444),(1220,1148522370866495638),(1223,47189744013587044282383003896950980625),(1227,117111746961555),(1229,1148522920622260386),(1230,4685981958111746555984),(1231,3514709),(1233,3383655),(1234,116010759012502),(1236,4685981958108659228697),(1238,4685981958111746310192),(1242,85837312131222542831747084),(1244,75566940623001156706558099),(1246,169882734526524),(1247,1711429987586506812),(1249,140200686117036),(1250,117111746961556),(1251,106389641527148872808505361),(1252,87971199107217),(1255,572007734573269021),(1257,34156213174254881670037540),(1262,3579051200252001648669),(1264,123314603042287727034376258),(1267,11806488200064608370720),(1270,2810167),(1272,4685981958111746310204),(1273,12544222866021097578525),(1274,208915732856892),(1275,3984933619668022165536),(1278,19647332235247982129446932),(1279,12544200349122673680409),(1280,29319919527919614054105110),(1282,4501491978483175751712),(1284,3468379734762796032020),(1285,1711434936193916973),(1286,12987016787982039916561),(1290,29319845686869884097708052),(1292,1855542426279256084),(1293,13208377720165559361615),(1294,869298643609600157),(1295,3984911086824330600465),(1297,1724948483855392828),(1298,34156139337732942207516704),(1299,18135916674775919785852948),(1306,27808430166941764950343700),(1307,227806659927586938473215590408),(1311,1396151622304055321),(1313,4685887361626099081248),(1314,229256362557532),(1315,13577312605488510771217),(1316,1927591222076416020),(1318,62870046267194771252543621),(1320,1711434936194211932),(1322,1711434936193818669),(1327,4685981960860659859504),(1328,19647332212727234408218646),(1333,1585336895406874641),(1335,15237506057473788264470),(1337,1531271707766267929),(1339,14093884496544566927454),(1340,1531270608053313556),(1341,262466865186185465618499870747),(1347,1711429986982141981),(1350,118210789040275),(1351,1117010917370028164),(1352,77378373722804218773110941),(1356,96718751551107551914565649),(1358,4685981958111746572348),(1360,1261054627055607827),(1361,3023129),(1366,210015244443703),(1367,2251609936497299083896645445173292),(1369,435582533445409076593525453312685498605600),(1378,4685909895569302077472),(1379,87971199107205),(1382,1148524020133937318),(1385,10331293679543891730452),(1386,1148554259388358860),(1391,1117016417478811854),(1394,27808430076882417256439828),(1395,1108003720128938134),(1396,1612349146651205670),(1397,1148541614467727510),(1408,279804977649934889141087371296),(1409,210015244443713),(1411,9445881521099733975103),(1412,1585320401323089945),(1414,936862535100989575),(1416,140202162667727),(1421,507587455961990950708201242668),(1423,1711437684973281340),(1426,208913383776285),(1429,4685959436814605000736),(1430,4685909891719199383577),(1431,1603340847884836932),(1432,1878060425019949116),(1434,175926223003680),(1438,73752740119739232385466516),(1439,391859900382593053),(1442,9408956502805040504967),(1444,959372835784204340),(1445,38387896201692564689485856),(1447,74357129229057802105979026),(1449,572010485164507168),(1452,11400231966485950660616),(1453,1657386792057962544),(1454,1585320401457291296),(1458,959372834509135924),(1459,8276094662233603991440655213150240),(1460,29318849472630556088049689),(1463,208914457829467),(1464,508957339790188576),(1465,29319919527918515347783700),(1469,1148541614467260563),(1472,68916594074382001775902852),(1473,1860039978256965687),(1477,1396151622304153625),(1483,14093884491596093415511),(1492,14056855885013754445856),(1499,3579091735397427052573),(1502,81304430810679363213336642),(1504,15089733919008555704326),(1505,950348592085876873),(1506,1441187619047645213),(1507,1585336894332993561),(1512,37178048044889095121666070),(1513,29319919527919613383016470),(1514,12618036868861837647879),(1522,38387896287284599861264464),(1523,1098999269653364805),(1526,15237506057473787895815),(1528,1040432131183263807),(1529,1603340847884836900),(1531,436899197472735254),(1535,572010483352510493),(1536,1387141674270367764),(1537,1098999269653364869),(1539,67),(1542,3579082729299630071830),(1544,120960574529669),(1552,62871263855893024783581320),(1554,32644576221330385949614105),(1559,2398355982999265476630),(1562,1108007568553951367),(1565,633902378359595187678180262094),(1566,1720444884228038750),(1567,15385134050509878386741),(1570,1441187618913443865),(1572,140202431144086),(1574,15385134050510213914643),(1579,1878051625705553965),(1581,1441187619047645216),(1585,4685981957011295182908),(1590,9445840974957111795868),(1592,1715941281379090457),(1594,1040435979809603750),(1596,1116979029519540358),(1599,1711437684973281372),(1606,10330559516384881221654),(1609,1720444884228038711),(1614,1013406683718885509),(1615,11806425149670160539665),(1617,314473646274561299195126587417),(1623,136349911621725),(1628,1878063173799215164),(1631,28412966877248818111520788),(1638,1400655222267109405),(1639,2398346975799809384470),(1641,1585320401457291329),(1642,120960574496901),(1644,1108009217821393103),(1645,1540300897388216345),(1647,87971199082632),(1648,1720444884228038718),(1650,1013427027099984005),(1654,968391028141875336),(1655,968374535937269896),(1657,34156213174254881670201392),(1660,1715930838569099300),(1668,4538408008819061309486),(1672,1010265461698437987236072407072),(1674,227057674731575),(1682,108864805601361),(1683,959354692097482888),(1684,1711434934314868765),(1686,1657386792527716423),(1687,1148522920622260288),(1690,9798992004),(1691,208914457788467),(1692,9445881521098123124919),(1695,163),(1702,1711427238203236405),(1708,1585329197751697425),(1711,1711429987586506835),(1715,1098995421160874117),(1716,15385007946422381330458),(1717,13577312604388663361583),(1719,1116978479696093205),(1722,106113140965521),(1726,1108009218089869462),(1727,34155954888289009623400468),(1730,1387137825576951828),(1732,118209782268051),(1733,572003886282571805),(1734,32643395485580735895830550),(1735,21103786620225480808157291788160581676),(1736,4685981958111746375745),(1737,4685981957011966492727),(1738,1603343596663906372),(1739,3579091736499086163988),(1740,53332153114649),(1747,12986944723789992697881),(1750,3136239259495443111965),(1755,981902929958592655),(1767,103363288014900),(1769,517249470738941896732370571442872218198062),(1776,572004985794371609),(1779,292766415063351318),(1784,61146779985817524549330004855967055916),(1788,106115556941876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720617 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c13381ed1391 0x1240b688b900c6 0x34543a940818326 0xacc02b88790746) (w 0xddc0408807039e 0x15ac03188cd013e 0x22e402481ed0a86 0x64c02688cb02da)) (q (w 0x18e0a6822480af 0x1341cc86990d95 0x7b428680570b2a 0x64c024816d1172) (w 0x5cc0918c2e809b 0x201c0e7818701ae 0x2dec13083470d36 0x21e4026836f119a))) (q (q (w 0x1240f6805700c6 0x5b40c988b90a1a 0x2094293827c8093 0x5b445c8049009b) (w 0x7dc4e440498326 0x18e2fc81dc80af 0x17bc52a8d850fcd 0x193c4a686ac8103)) (q (w 0x1c1a04fc9890632 0x289c0b1833f015e 0x4260cb88c0815f 0x201c0e684770b4e) (w 0x15543a288790162 0x148c41280491112 0x1b2469f88cb0cf6 0x1a640c988b91022)))) (q (q (q (w 0x6ac037416d8026 0x148c608882482e7 0x64c45c851d1146 0xe3413741878a1a) (w 0x2ba0a8c66d02a2 0x35c1c7840508d6 0x27141eb88c10aee 0x22fc3ce8197132e)) (q (w 0x39c07b84c10312 0x4b40e688cb1126 0x61c408815110f2 0x148c412816d119a) (w 0x222445c851d1146 0x2be69f81930092 0x23b419f837f12e9 0x4b42058bc1144e))) (q (q (w 0x2f041a68a26830f 0x61e096840b030e 0x228c29181371049 0x2bc28688b90a3a) (w 0x2be0c9816d119a 0x2a8c0da404d809a 0x2f942fc80630c3a 0x65c2c988c108d6)) (q (w 0x143431088bf0bce 0x3b40f988cb0cf6 0x2334026800d1146 0x2bc02488891022) (w 0x1f0c37e8818826f 0x297c3fc833f088e 0x30f454e80c717ca 0x179c0cb88c1071e))))) (q (q (q (q (w 0x4dc2a18621117e 0x224c462800d1146 0x2bc46588cd0cf6 0x5b669f8276826f) (w 0x1b0402681f305f5 0x2bc0248889026e 0x4de2b18974809b 0x13a0c5c6011b1d)) (q (w 0x124c45185990a4e 0x134363850d001a 0x13605780491112 0x34fc548817d070d) (w 0x1360c9804c809f 0x982057c07b04cd 0x1340bd8175028e 0x209408681eb034b))) (q (q (w 0x22e428e85231146 0x6ae0248889009a 0x6d60088ce50441 0x228c29380171049) (w 0x6ac0fc81a5036a 0x64c0248889009a 0x12632f88be802f 0x228c3f8800f0bce)) (q (w 0xd3c49185e30dd2 0x804024404d85a6 0x224c462801709aa 0x10740c181048093) (w 0x2b540cd8d9503ae 0x1ad438a87b70f5a 0x184c3f887eb0fde 0x20a42f381a9001e)))) (q (q (q (w 0x130460188bf0c7a 0x5441c6801b0cbe 0x228c2528049119a 0x3940ec88c5002e) (w 0x21e433a834f1182 0x2ef2024c8cb009a 0x940cd809309fa 0x1c54238847704d6)) (q (w 0x27740858bb70dca 0x65c1a7804901c2 0x232c44988c5002e 0x209407288b903b2) (w 0x17f43af40259022 0x75c0c186f48093 0x365421583d30ec2 0x1edc3d689b50336))) (q (q (w 0x1fc43f587ef0e2a 0x179c6bf800f042e 0x5c46080e7117e 0x3940ec8893118a) (w 0x2a2026c34f0966 0x1320d2c00f0bce 0x2094012853b032e 0x9646588b91022)) (q (w 0x13640887451171 0x35c2bb8d251429 0x1e744e283d7132e 0x2c4407b8189044e) (w 0x34fc2528017025a 0x1d0409840f7839a 0x1c041bf849f005a 0x2b9451a888f1282)))))) (q (q (q (q (q (w 0x231400b812d01be 0x3b446082d31126 0x228c2f1834d067e 0x22e401281cd01ee) (w 0x65c02688cd1022 0x13040c480aa809b 0x5c2bd88cd02a2 0x34fc46081cd1196)) (q (w 0x2944214888c8157 0x12ec034862f093e 0x1c2c49e88f302c2 0x78c49787b10f4e) (w 0x174091880708ee 0x23341c680ed00de 0x232c0e688c10af6 0x2a202ecd3f002e))) (q (q (w 0x1e9c31788f314a2 0x1742a18b5d16e6 0x15ec46681510036 0x230405588a301da) (w 0x65c0e688cb002e 0x2044012804d10f2 0x3002012c0131172 0x14c4001404d937a)) (q (w 0x284466405d8a72 0x160c0cb85431566 0x11c43ae870b0f5a 0x35344fb87f10fde) (w 0x1b3c45f83470bce 0x224c462801701ce 0x22e444488cb03ca 0x162428780ea80d3)))) (q (q (q (w 0x5a2037c1e50a36 0x1ba449e8c8d0536 0x1ec43d3875d0e16 0x1a445180ed00de) (w 0x224c46280171196 0x2044012888903ca 0x3002012c0131172 0x1a61a780e516b2)) (q (w 0x232c40889a90211 0x28663f80a880df 0x125403f40ab91e6 0x19c0e48807031e) (w 0x34fc0f9816502c6 0x150c53b810880cf 0x35f4069806d0b26 0x1fdc033812309e2))) (q (q (w 0x21e433a80ab0e06 0x209419c81f300de 0x232c00b81150dae 0x204400688a301da) (w 0x9444488cd0cf6 0x96c026887880cf 0x116c636834f0cf2 0x65c17d81f3104a)) (q (w 0x5c336856b0d82 0x9400688a301da 0x13644480671022 0x9ea033cd3f04b9) (w 0x34fc50e406f9a7e 0x37e69f899a80ff 0x2c2075cd3f05f9 0x34fc5e140b19a7e))))) (q (q (q (q (w 0x45669f898281ef 0xa42098cd3f02dd 0x34fc15c41519a7e 0x5a669f829282cb) (w 0x9420b7cd3f0319 0x34fc02c41899a7e 0x63669f823880b3 0x13204acd3f0129)) (q (w 0x31c44fa404d8026 0x9c215877c8357 0xe7c0cd819f0652 0xacc15487550e26) (w 0x1e7c028886d1492 0xd1446288cb16e2 0x5c41280830026 0x3445180ed009a))) (q (q (w 0x1d9a028c811004a 0xfc445f84050796 0x1a6c46080d30c42 0xc3c365856b032e) (w 0x201c04281f1092a 0xd1c3708755193e 0x1341cc80171196 0x9400688a301da)) (q (w 0x6aa069c0511022 0x34c14f88cd068e 0x94026801700a2 0x71c17840259022) (w 0x5ec01b8266809b 0x7d40c78d750182 0x21c2358477100e 0x150c2fb803a806f)))) (q (q (q (w 0x1e9c3e785850c3a 0x179c2d0817b0c7a 0x34d445f81111ace 0x129400880e719da) (w 0x463368037010e 0x18740eb828914f5 0x1f4c3d6819b16b6 0x1fb43f783cd0e2a)) (q (w 0x3c25b82130fe2 0x188445f85e71afe 0x233400888a301e6 0x5c01b81c7009a) (w 0x944448893118a 0x209446088cb069e 0x3532008c8b9032e 0x179c46780379256))) (q (q (w 0x232c00b80e7117e 0x15c40d3403b868a 0x27424580bc809b 0x614026879d0166) (w 0x634624825503fe 0x5dc1ad8bff119a 0xe640438779012a 0xec43c814d0cea)) (q (w 0x9441288b90022 0xee6d688a28023 0x2c3f289111925 0x1b0417d404d90f2) (w 0x1de4026810880a3 0x22240fc8051119a 0x3445180251196 0xd14006803a809b))))))) (q (q (q (q (q (q (w 0xee4128011009a 0x1f94488837711fd 0x146465800b0cf6 0x22fc40383650531) (w 0x18840df81f702e6 0x3dc2b588cb19de 0x23340a68b7b15d6 0x228c00b88c100a2)) (q (w 0x940268345001a 0x4401d88790466 0x460098825004a 0x5e40ba80fd04c1) (w 0x99c13082808077 0x440f5803b028e 0x4aa01dc889004a 0x315c0dc404d827a))) (q (q (w 0x8b43aa804d11e6 0x30bc62d89fd0052 0xdbc1a389470e6e 0x70c43c82d303a6) (w 0x944628893002e 0x230401d88b90022 0x65c0128011024a 0x5e2228d088023)) (q (w 0x1b72008c1930021 0x1c2c46e8c4d0b52 0x1fdc1f5857f13c2 0x31c2ce8be50ffe) (w 0x231444988c114ee 0x2334288854d0cf6 0x65c2f38011115a 0x9646580e7117e)))) (q (q (q (w 0x268c5f682030b6d 0x1dcc3938dd30fca 0x1f3414584528053 0x92c1558df10fa2) (w 0x17e433d8029049a 0x25d2014c5150a4a 0x1fc4374823d0102 0x1e4c66d403b9ba6)) (q (w 0x1362b08c3d0ff2 0xec4af82850199 0x19ec29580e5069e 0x237a028c5e70bf2) (w 0x18a040c4270842 0x201c23c82b506ca 0xa0c078807f0052 0x3b4293803b104a))) (q (q (w 0x224c37b80510f02 0x19ec00888ad118a 0x17e42f3859d0102 0x15740634029919a) (w 0x18e201dc67b07d2 0x2a743fb88dd05da 0xa42ab84f9172e 0x22fc2f3859d0076)) (q (w 0x222400888ad01ce 0x9408488cd0cf6 0x132012c8111196 0x378446640298936) (w 0x944088011115a 0x1364ff88a2804b 0x17c4028c02d0209 0x16744ce8d9517e6))))) (q (q (q (q (w 0x12cc07388bf0bce 0x1574026867b118a 0x24444a787b7187a 0x4445687e50fd6) (w 0x9408488110142 0x1fda026c8cb119a 0x4240268b970156 0x23340128011115a)) (q (w 0x441d440259196 0x1fe0b68824809b 0x4d40e68683030d 0x144429081670103) (w 0x1ee409c8152812b 0x1cec39e83790e82 0x248c49d806b0e6a 0x2094403834f00d2))) (q (q (w 0x7cc0fd80d70486 0x1b0412b80a5037e 0x22fc2ce80951172 0x232c462889301ce) (w 0x42409a82d31112 0x20440128011115a 0x157c0d7818680d3 0x1ba40748268812b)) (q (w 0x6b43cc80c90e16 0x52c04a8cbf11ae 0x3b409a88c51126 0x22b4169849b0286) (w 0x1f7c45c40958022 0x4445688a311ce 0x1a2c472409d9022 0x1e643c886e9187e)))) (q (q (q (w 0x2542ce809d11ae 0x22e441286c103e6 0x126c59f85250a2a 0x143403488a311ce) (w 0x42409a82d31112 0x20440128011115a 0x2565e888f680d3 0x73408f8bf70101)) (q (w 0x59c09a88c51126 0x2092040c011115a 0x7cc06b82db069e 0x1b0412b80a5037e) (w 0x222446580811172 0x9400888ad0212 0x21a445140819022 0x204409a80690102))) (q (q (w 0x3652034c011115a 0x1c0c46e8837020a 0x20634185e702c6 0xac1ed87bb165d) (w 0x1a0c2f3808101b6 0x148409781cd0a9e 0x22b446288930a22 0x232c07388bf0966)) (q (w 0x20600888110212 0x20942a1834f0f41 0x7cc06b8591025e 0x95c052806d037e) (w 0x20445c86c11286 0x21e42868889115a 0x44408802500d2 0x2062b6809e80db)))))) (q (q (q (q (q (w 0x1474293807f1171 0x19bc444806d1146 0x1b6012806910f2 0x22fc2f381cd0129) (w 0x232c00888ad01ce 0x13400888ad025e 0x262203fc81100da 0x1b041c68d390c9e)) (q (w 0x7cc17581550102 0x22e43608257014a 0x4242d8801100fe 0x21e43378889071a) (w 0xef2040c02500d2 0xfac00e86ed0122 0x1b6426d8161033e 0xd3c09784410382))) (q (q (w 0x1c2c4628893104a 0x1e0c475878d0e2a 0x22b424d80ed0976 0x1fc45c816d0022) (w 0x19bc03680811146 0x2224084806910f2 0x2e200ec0251022 0x7940158b310eaa)) (q (w 0x113c2c3402b8bce 0x794015846d0f1e 0x231444987a10bce 0x39c45f85e7023a) (w 0x22b41a381e50dc6 0xea409788cb0022 0x4445688110a42 0x22fc2f38323003a)))) (q (q (q (w 0x22b4465834701ce 0x2b4a015c01d0022 0x35c2f381170e06 0x22b407380a5117e) (w 0xe6440880251196 0xac45c8011003a 0x228c477823a804b 0x224c465801d004a)) (q (w 0x204400888ad118a 0x5f4033401d8026 0x3c23b8ba8804b 0x7d441288070a46) (w 0xae00e81bf03d6 0x22c23580bb100d 0x1eb44da8585138e 0x3c3f887ef0e2a))) (q (q (w 0x209402d8523038e 0x337c06b810d02b6 0xac0bd823702f2 0x39c45f85e70a9e) (w 0xae00888ad003a 0x27cc4cf87ef0349 0x228c00888ad0936 0x16e00e80870056)) (q (w 0x235c45f8cb90f21 0x228c28e854f0c42 0x22b446580870056 0x4c00e88890022) (w 0x2334118871e80d3 0x5c406b8c790c2e 0x16c451882503d6 0x48c00888ad0056))))) (q (q (q (q (w 0x2224200801d010e 0x13c01c402b80d2 0x7ac04383b51a4e 0xce42bc86c91112) (w 0xac1a788250022 0x134c15a4039803a 0x7443cc88070e96 0x22b4465833906c2)) (q (w 0x349c451851d0022 0xd3c41281eb010e 0x13e00e88890056 0xe3415a81d1100d) (w 0x228c28e804f10f2 0x232c19c80871a4e 0x20940f58011115a 0x74444802b069e))) (q (q (w 0x7f2015c0130072 0x16ec45640398202 0x74c43c802b0022 0x1284398404f8056) (w 0x11c44f08a7b0cfa 0x75c2c283730e5e 0x1d743d68bc5166a 0x2dc43f887e50fde)) (q (w 0xda007c523001e 0xacc66a83a50a1a 0x7a40bb88070f46 0x224c0078825021a) (w 0x13400888ad118a 0xd1c0438237037e 0x74015804f0bce 0x3e07388bf1196)))) (q (q (q (w 0x1b440dd876103b5 0x3d409f88f30f0a 0x365c5e987a701c6 0xd1c28e81d319a6) (w 0x232c026800f1146 0x44456802b1126 0x288c556400f8026 0xde36082568057)) (q (w 0x188445f802b119a 0x7e443c8011115a 0x22241a788cb003a 0x482015c00f1172) (w 0x44412802b010e 0x22e4444801d03f2 0x434038402b801e 0x270a026c8b91112))) (q (q (w 0x16cc084404f82fa 0x30fc3c9831309be 0x1ffc3fb87f90e96 0x19ec55683830ac2) (w 0x50424d82d3119a 0x13445688a310f2 0x7400780110056 0x3c45c802b02a2)) (q (w 0x35a2015c01d1112 0xaa026c5590306 0x2092015c8890bba 0xac43c88ad0186) (w 0x5c349405b8022 0x1a6c28682791a9a 0x2334060809b0ea2 0x2c0c24a82a50552)))))))) (q (q (q (q (q (q (q (w 0x1d4c3ff8807073a 0x1d043a581cf11e6 0x1fd41b785bb0e86 0x16c0f68087068e) (w 0x4445688931196 0xac00788b9003a 0x2cc200bc01310f2 0xa643aa850d17ce)) (q (w 0xc7c1b286430742 0xe403b89a50632 0x21c11b81bf02ee 0xa62015c5e70566) (w 0x14342c7857d160e 0x34466a83dd0ea2 0x19bc01587a302d6 0xd144038c63119a))) (q (q (w 0x22fc44481bf03ee 0x22b43108145046e 0x209404388cb0022 0x5c00788b9043a) (w 0x30f4084402b803a 0x2c2b087e51222 0xac45188cb119a 0x8744128011115a)) (q (w 0x7400b800f1172 0x65c31080528017 0x3c45c801d0016 0x2302005c02b002e) (w 0x268c0d1898f1436 0x1fc43f283190e2a 0xa646a6836506e6 0x201c31088bf0bce)))) (q (q (q (w 0x232c462889300ae 0x7141a7852701e6 0x3c45c821d104a 0x44456801d002e) (w 0xac451800b1112 0xdcc2258a7a8073 0x224c1598299011e 0x14e2f381c5118a)) (q (w 0x7dc14a84611499 0x14c4038495080a 0x12fc045842b0796 0x253c3e9819f0336) (w 0x1fc43f587ed0e2a 0x188445f85e71a9a 0x71401c87a30292 0x149c1a7800b1112))) (q (q (w 0xac451849b01e6 0x232c043821d104a 0x3c45c8011115a 0x64c009801d002e) (w 0x3e24080028017 0x4602380751a69 0x9200bc1a90635 0xb9c104401d80c2)) (q (w 0x291a012c675029e 0x3a015c9750bae 0x6a41ca400f8916 0x12b46c480d5063a) (w 0x13201cc67505ce 0xcba023c4a10a32 0x2c5b2404d81de 0x15e360818880a7))))) (q (q (q (q (w 0x13202dcccd147d 0x2c02b404d8016 0xe2c1178a6080af 0x379c572840b049e) (w 0x1124096836f0a1e 0x1860f285831b4e 0x127423686d31489 0xdfc1bc87030c5e)) (q (w 0x2b940b186b70642 0x1a60e6812d0a3a 0x4ca036c00b0251 0x2c09d40718016) (w 0x206005815880ff 0x17a2045c00b0365 0x2c07f40958016 0x27600581068137))) (q (q (w 0x46a04fc00b021d 0x2c07740a18016 0x2ce00582188157 0x87a05cc00b03cd) (w 0x2c13240bb8016 0x1be005806e817b 0x373a061c00b050d 0x2c16840c78016)) (q (w 0x33600587dc8193 0x3aa068c00b01f5 0x2c2a840d38016 0x36e005830081ab) (w 0xd52071c00b0669 0x2c1ab40e58016 0x3a600583be81cf 0x1042075c00b06a5)))) (q (q (q (w 0x2c43240ed8016 0x3ce005845c81df 0x11ca07ac00b08c9 0x2c26140f78016) (w 0x3f600584d881f7 0x207fc00b09b9 0x2c27640018016 0x41e00583848203)) (q (w 0x15d2086c00b1691 0x2c1ea410f8016 0x44e00581128223 0x37e201ec00b0079) (w 0x2c08141178016 0xc600580308207 0x2d204bc00b012d 0x2c00240b58016))) (q (q (w 0x46e0058130800b 0xd2090c00b04fd 0x2c02040358016 0x6600580188083) (w 0x192092c00b0339 0x2c15640658016 0x4ae00582a08253 0x162039c00b00e5)) (q (w 0x2c0ef40598016 0xd2c0e28a428017 0x20c11a41318a4e 0x206451a4083904a) (w 0x1cca099c22d0cb2 0x156c28b849d0306 0x3dc45141398d02 0x3dc460413b90fe)))))) (q (q (q (q (q (w 0xfc456413d910a 0x1b6c035815e807f 0x18c4505872d0cb2 0x23cc382830d024e) (w 0x1d5c116822f0e82 0xe8c53087530eaa 0x49e0f08de70566 0x1d5431888f31a51)) (q (w 0x4cc1f48902827f 0x4ce09a849b0cb2 0x7b409580af02e9 0x13c1dc40af8222) (w 0x1b0408b81f302ca 0x233c09f8cce809f 0x34d2095c34b0282 0x4fe05c80fd01aa))) (q (q (w 0x50e04e80a11a69 0x2e4050804100e1 0x2740a78100828b 0x2ec03981451a6a) (w 0x21e204ec6750172 0x39428688bf1b26 0x122080c6211022 0x1c6c19381bd08a2)) (q (w 0x24fc2df87ff0e96 0x23042fc859d12c6 0x18841b888bf118a 0x7944f382af032e) (w 0x15544ab8753188a 0x10040808879025a 0x222445c88ad1146 0x40645688a3013a)))) (q (q (q (w 0x201c09187691215 0xdc408881e902ee 0x51c0988824828f 0x20442aa8087020e) (w 0x21e400988cb1172 0x147401141078202 0x40408388791172 0x27c69a40239112)) (q (w 0x53404381770136 0x1474562410780e6 0x22e400c83770aaa 0x22b408080231112) (w 0x406020808a8047 0x16409f41479a6a 0x4fe05d867500e6 0x28669a80a10201))) (q (q (w 0x34d2080c103028d 0x1cc0928041004a 0x28607e80a0804b 0x143428e80db1145) (w 0x7342aa8383158a 0x3f645c80051022 0x51e1a883410e5d 0xc2445c80fd0065)) (q (w 0x232c12082ba8067 0x4e44d189110682 0x2d4c2f985e7104a 0x2cac08187a70f4a) (w 0x22c47c8b5d0a3a 0x7342aa80591146 0x19d4039813f004a 0x2314449803310f2))))) (q (q (q (q (w 0x22fc33d80051022 0x8c45686211172 0x201c0c78c208047 0x2f1c53580a708d6) (w 0x1ff438d87ad037a 0x4b41c1869f0ffe 0x8a019c0051022 0xd4455740238326)) (q (w 0x2b144988a01064a 0x148c2898bd311f2 0x29e33d854d03b2 0x201c02181e91a4d) (w 0x1eb419c8a0d0142 0xcb43fe8503104a 0x179c444895906e2 0x19ec2a688110152))) (q (q (w 0x10c59688888087 0x2302021c07d0046 0xce454e850317e2 0x34c04a81a90102) (w 0x21e419680bb104a 0x10c05485e71112 0x19ec03e80230a9a 0x245c45140438172)) (q (w 0x21e400c8b2a8103 0x2a42f388891146 0x8c02180810a9a 0x2042021c19300fa) (w 0x7340194081800a 0x209408b80ed0022 0x153446288bf014e 0x20409a867b0172)))) (q (q (q (w 0x10c603802300fa 0x150441240338c42 0x2a42f38879021a 0x8c2a680810066) (w 0x64c33d804300fa 0x1600285ea8067 0x5626a89170029 0x209459580b102ad)) (q (w 0x179c2a088a310f2 0x1a6436480150152 0x1433d86150a9a 0x8c03e80430066) (w 0x86a002c23f0326 0x5da00ac179158e 0x1434072402384ce 0xd2c0e288a31486))) (q (q (w 0x1405788250262 0x646c5805e8067 0x2bc43c8825013a 0x4da021c0050732) (w 0x14a428c85f3051a 0x281402d8ca31696 0x2a3c01c8d3480b7 0x16a01cc0730206)) (q (w 0x19ec1a589cf1bce 0x16e1c1812d0382 0x96202fc0811111 0xce43c88110066) (w 0x96440883090085 0x82a019c1930066 0x39c00a8267013e 0x20c0f8830e802b))))))) (q (q (q (q (q (q (w 0x1b2c002800d1146 0x1a641cc807d0c2a 0xcc02d88248087 0x22fc43c88c5180e) (w 0x10c403405b8c42 0x10e03e815d1532 0x282c63f85db0315 0x1d5448888f312a6)) (q (w 0x1f42f3867b0ea6 0x16c07788a30086 0x22fc462887906e2 0x18840198005180e) (w 0xe400481008067 0x281419c834b104a 0xe6434c807306ee 0x22fc2f3867b0032))) (q (q (w 0x26019862100fa 0x22019c4470091 0xe645680098326 0x18c157833d0065) (w 0x36441cd89ad13e2 0x171c45485f90b3a 0x1f433d85e70072 0xdc400488ab114e)) (q (w 0xce00488730c42 0x26b419e83490341 0x8ac18d8365140a 0x17e42ce839b15d2) (w 0x179c456803f0cd2 0x22ac453807d0cf6 0x6405d83090012 0x2ca004c6210066)))) (q (q (q (w 0xa019c2530e3a 0x31c32083d919b2 0xfd4546811901aa 0x19d405d80051266) (w 0x22fc07b88828007 0x64c44440398c42 0x12021c009007f 0xdec024405b801a)) (q (w 0x324c03e40498a3e 0x12d42d180ea80c7 0x1f4c6ca851f163e 0x1fdc3fd88dd11e6) (w 0x17e4462852700c6 0x1f401c80f10b3a 0x3dc02d813b0cf6 0xdb4024405b800a))) (q (q (w 0x268c48887b70fa6 0x26743f287eb0fda 0x3dc462805b18fe 0x2401c859d0bf2) (w 0x4f2024c07d000a 0x3dc43c8049032e 0x10e00280090086 0xa3c1e8851f0065)) (q (w 0x2fcc2fc859d06fa 0x1f4c4608ce11b2a 0xc4d189110f6e 0x31fc3f287eb0fda) (w 0x22c08188250a4e 0x4fc01280590276 0x19d4039803f01ee 0x2401c85e712e6))))) (q (q (q (q (w 0x964021807d000a 0x64c43c87cb0007 0x18844168b80800b 0x1fdc40980bc8013) (w 0x1454e8a770672 0x22fc03e85e70cf6 0x16405040258c42 0x23042b080248073)) (q (w 0x9605c8003032e 0x29dc52f80dd00bd 0x23142b08029153a 0xec2f3867b1126) (w 0x188403e88bf0006 0xa014c0251146 0x48c01288a30446 0x68c18d8365063e))) (q (q (w 0xa446086730176 0x652001c193000a 0xa9c5c18a090ea6 0x342002c36f0a9e) (w 0x282438080c5003e 0x4d42a780051706 0x38c011400583ca 0x43c10840238226)) (q (w 0x962f3811103d2 0xf9c580861b1249 0x3c4fb840506de 0x365449c83cb100e) (w 0x1fb44d187b70fa6 0xd2c34b87e50fd6 0x21c43c8025104a 0x28c05485e70a3a)))) (q (q (q (w 0x228c00988cb0d9e 0x21c0e980150046 0x204446685b10732 0x3e0018579115a) (w 0x228c46585270531 0xdbc1a5800d0026 0x2bc41281c510f2 0x22e400a81f7100e)) (q (w 0x2a440888ad001e 0x5602e80da801f 0x133459e80ab095d 0x8e05c81431a6a) (w 0x2b9c2f38123040d 0x8c5a283f71196 0x79400a88250696 0x38c25284c11172))) (q (q (w 0x2334456866d001a 0x1eb403040258006 0x14743a187490dbe 0x17cc1a48d8c8053) (w 0xa451f86590077 0x4b41b78ae51bce 0xe7a014c51d03ca 0xa201fc33d06ce)) (q (w 0x9445188c5180e 0x834054800f10f2 0x1d0a014c6210b62 0x154c1548a3f04e2) (w 0x1a461280d90cb2 0xfc28e8b710bce 0x1964025403f83ca 0x4b4034803f1bce)))))) (q (q (q (q (q (w 0x79428e802916e2 0x9445188c5180e 0x834054800f10f2 0x36da014c6210b62) (w 0x1a6c05f80090a5e 0x32740f88495015a 0x49c1528807010a 0x2314603836f01b2)) (q (w 0x83405480251146 0x21e4096856b0b62 0x22e414f88cb001e 0xc45688cd0052) (w 0x143469b40098c42 0x1d04479869b1716 0x49c3a98755100e 0x232c2f3836f0012))) (q (q (w 0x22e414f856b025a 0x23344628c070052 0x21e401288a3115a 0x16c410680a9001e) (w 0x228c07c86210006 0x2a42d8820d004a 0x188443c800f02ba 0xd2c0f28b688013)) (q (w 0x24e4237890a801f 0x7a446588070bce 0x21e41b780a90026 0xa60948810804b) (w 0xfe46585e71b19 0x240128caf1211 0xd2c01f402590f2 0x22e40148013104a)))) (q (q (q (w 0x6fc091836f004a 0x2a4089817b02ee 0x96408808710f2 0x228c43c835f1171) (w 0x2092014c009004a 0x228c01481290256 0x204443c8009004a 0x25400980a4804b)) (q (w 0xdbc009803e8053 0xa4412834b11de 0x221a01fc003119a 0x153c1178bd513da) (w 0x301c01488b9000a 0x21e4012815d119a 0x1600184b30012 0x574007803f1171))) (q (q (w 0x4d40548005104a 0x160048879004a 0x7c55084410779 0x1d2436f87090f2e) (w 0x4cc44383110e86 0x72c09a8de70076 0x228c4628c0706de 0x2a443c8009000a)) (q (w 0x3344dc4005804a 0xe4c00b40099a6a 0x22007c66f0176 0x2633780b90286) (w 0x37c09281690179 0x1dc18f831b00aa 0x2e40a280d30012 0x26007866f0176))))) (q (q (q (q (w 0x5e00281071021 0x4940208a8f0319 0x22a00fc003119a 0x11ea012c10300de) (w 0x109405b818104c6 0x143c6d3819b0aa6 0x1e9c38a83a119a6 0xa8c070810b0eaa)) (q (w 0x22e2014c5270696 0x12b41b2802915d6 0x645478d3500fe 0x35bc3378893118a) (w 0x94412801702ba 0x3c4568073003e 0x1446680091146 0xc1cc85b1041a))) (q (q (w 0x176448f40298c42 0x16940c0826b0066 0x1f4c0d8819b033e 0x1fb41e687150f6e) (w 0x1a5c25b87f10fd6 0x231400c88cb0bce 0x35bc45f859d1126 0x149c1a5801702ba)) (q (w 0x1cc00f8025104a 0x24451800f115a 0x16c41068005119a 0xc014801b0732) (w 0x8a200bc0130c42 0x3a403b8d350136 0x7e00188cd0f46 0xa603d809f02ed)))) (q (q (q (w 0x232c2f382b3143d 0x22e404b8013100e 0x22fc0148123181a 0x1bc41285270936) (w 0x3c408801f00ca 0x233400488a3002e 0xe642d8820d000a 0x9200fc6210006)) (q (w 0x63418f812500ee 0xa6007866f0176 0xfa41e883ef0165 0x1f345378cf313a6) (w 0x179c19e829d0bb2 0x1e201dc5250a2a 0x1d6447987d30bb6 0x179c01d83a10eaa))) (q (q (w 0xcc3e98d6a8077 0x18b43c48021067a 0xec25d8a371602 0xa940b788cb0bce) (w 0x494045824901ae 0xd941c880df04be 0x2ec03b80750636 0x19bc44988c50032)) (q (w 0x22fc00b801f0936 0x1446680091146 0xc1cc85b1041a 0x48403340218c42) (w 0x46c067812501be 0x840aa8d35004a 0x1354007806f0052 0x14466812f02ba))))))))) (q (q (q (q (q (q (w 0x860018017003e 0x1fbc00989bf1195 0xd2c2938a73133e 0x7c45f8021104a) (w 0x1446680091146 0x5c1cc85b1041a 0x1bb2010c6210006 0x136c1de83eb0122)) (q (w 0x4bc0d8817f146e 0x23ac24d8893118a 0x1c540cf819b0f06 0x20942938a730f1a) (w 0x6c00c815d1ade 0x10401288250696 0x228c0078021000e 0x83400288cd0012))) (q (q (w 0x7c00b83990b62 0x52002c6210006 0x1b7c3d340078982 0x1540b4400f8a36) (w 0x2e4026806d1a6a 0x1408440158176 0x1445f940058326 0x5e2f38d951436)) (q (w 0x1012001c0031199 0x4408a8c350112 0xce407d80f50142 0x23cc21786970796) (w 0x179c071866d094a 0x4631088bf0006 0x7403a8719048d 0x230405a802317e6)))) (q (q (q (w 0x1444480b9041a 0x38c3368007094a 0x188445f80030bce 0x2a1c0eb8b1a8033) (w 0x2b542fe8b6f164a 0x30d43d387c10fda 0x8c2ce80110f72 0x65c10688c10032)) (q (w 0x20942f381d90a46 0x1294003866d01c6 0x22fc46285790006 0x1e310800500be) (w 0x230446e89a3002d 0x9140cb87a70f4a 0x270c08e82b5100e 0x14c09281cd023e))) (q (q (w 0x22244628003022e 0x228c2f3800500be 0x582008c621117e 0x1b4438582ab0002) (w 0x11406b87b1144a 0x2840458d1113c2 0xcc19c871d0e4a 0x1a5c016820f0166)) (q (w 0x10bc43e8b25150e 0x76408e852311e6 0x2c2402f40018bce 0x1e9a00cc523000a) (w 0x4441280190002 0x21e400388ad026a 0x1f446288bf00be 0x188460388a3000a))))) (q (q (q (q (w 0x23cc54380308003 0x24423a8430800f 0x1a008c5ed0a52 0x237400b85fd0a52) (w 0x34b426f40198b3a 0x3d408284990abe 0x6e1e5850d0a52 0x34dc116837f0625)) (q (w 0x1e5c3e6801b000e 0x1f243e389a30e96 0x36545f9802d0032 0x11c47988dd0bce) (w 0x1f6c30782fe800f 0x5c1e5841d01ea 0x240407a40199b2a 0x107400887db0796))) (q (q (w 0x2c9401589750bee 0x1ee43db87ed150e 0x1fba00cca1b0032 0x60c2ac8a5109fe) (w 0x34d200ec4a10cfa 0x6601e80f30032 0x6a00fc3410409 0x6e3e787910a32)) (q (w 0x642c68b0d15bd 0x23141e5801b003a 0x3445688bf0bce 0x18843e787c11146) (w 0x1b740bf81988033 0x25d42058351011e 0x7628c801c8037 0x1fb4008801f0035)))) (q (q (q (w 0x1ef43dc87b70e2a 0x179c46280191b2a 0x1f0450d801d008a 0x22fc451800d115a) (w 0xf3c00b40198c42 0x8544ba40179b2a 0x46046802f0022 0x25d41a882b104e5)) (q (w 0x7c00883cf005a 0x1ef43dc87b70fda 0x64046806b002e 0x1c3e08a1b0bfa) (w 0x179c4628c070b3a 0x50402b880703aa 0x1d406b88790d82 0x57430a80a50286))) (q (q (w 0x34456801d00be 0x13c41288a3006e 0x445c80031112 0x188403e88bf000a) (w 0x52000c1971182 0x31d418f8d2f024a 0x51433780050346 0x3fc01c40078176)) (q (w 0x19bc003820d0012 0x188400188a30002 0x12ec06b810e8003 0x24f44798a510c5e) (w 0x22e4465851d117e 0x270a003c6210002 0x7bc15a80c10132 0x201c042846b031e)))))) (q (q (q (q (w 0x1c3d38d590b12 0x17c4448117039a 0x22e4465851d000a 0x29e2003c0030002) (w 0x2649e88f31abe 0x1edc049826b17e5 0x42c25b87eb004e 0x16742fe81470d2e)) (q (w 0x1bcc2f38a191346 0x23145b381971182 0x6dc0ec800f1126 0x5746b780090f4e) (w 0x1402f851d117e 0x188400088251172 0x21e400988cb000e 0x366cc88ac8013))) (q (q (w 0xce41078cf90d29 0x2d3c065803500e2 0x1934327867915d6 0x65c30c8c3b1182) (w 0x5742b5866d18da 0x209429386c100be 0x232c2f38889009e 0x400488bf0026)) (q (w 0x3e31080050006 0x3c45681350ec5 0x17c02b880710f2 0x222402788250a4e) (w 0x1400180010012 0x3e35f81908013 0x35bc46d82b71431 0xe340ae8007039a)))) (q (q (w 0x18f405d8acd0456 0x22e428e805f0bce 0x2c460800f1196 0x3fc33780590192) (w 0x2400288890186 0x18840018001117e 0x1402f88b9001a 0x15b435740018002)) (q (w 0x3c00086c1130a 0x2c02c80c90c7a 0x19bc06180ff071a 0x1400188890012) (w 0x326 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h44 h58 h59 h60 h62 h64 h79 h92 h100 h108 h116
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720617 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3896,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R u1 Z836 1) 21),(R u100 Z1845 100),Z2815⟩,⟨⟨Z184,Z4070,Z184,Z184⟩,(R u85 Z1112 85),(R u100 Z2044 100),(R u57 Z3117 57)⟩,⟨Z489,(R Z1336 u92 92),(R u101 Z2304 101),Z3432⟩,⟨(R u15 Z621 15),Z1571,(R (R Z2456 u44 44) u64 64),Z3690⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3952,(R u1 Z38 1),(R u1 Z38 1)⟩,Z924,(R u37 Z1907 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z296 u69 69),Z4120,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1171 85),(R u57 Z2076 57),(R (R Z3236 u59 59) u64 64)⟩,⟨Z510,(R Z1392 u92 92),(R u62 Z2343 62),Z3491⟩,⟨Z698,(R Z1630 u64 64),Z2560,Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4012 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z983,(R u101 Z1941 101),(R u121 Z2933 121)⟩,⟨⟨Z405,(R Z4151 u60 60),Z405,Z405⟩,Z1220,(R (R Z2143 u44 44) u58 58),Z3300⟩,⟨(R u15 Z531 15),(R u62 Z1510 62),(R Z2381 u126 126),Z3572⟩,⟨(R u15 Z778 15),(R u37 (R u1 Z1678 1) 37),Z2646,Z3786⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4033 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),(R u101 Z1997 101),(R u121 Z2981 121)⟩,⟨Z466,(R u121 Z1268 121),Z2209,Z3331⟩,⟨(R Z587 u44 44),Z1543,(R u15 Z2401 15),Z3632⟩,⟨Z794,Z1756,(R u101 (R u85 Z2745 85) 101),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3918,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z868 65) 85),(R u37 Z1875 37),Z2841⟩,⟨⟨Z188,(R Z4076 u60 60),Z188,Z188⟩,(R u21 Z1133 21),(R u100 Z2049 100),(R Z3155 u126 126)⟩,⟨Z496,Z1341,(R u101 Z2317 101),Z3437⟩,⟨Z651,Z1583,(R (R Z2461 u44 44) u64 64),Z3712⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3981 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,Z933,(R u37 Z1911 37),(R u116 Z2903 116)⟩,⟨⟨(R u15 Z309 15),Z4126,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1191,(R u121 Z2100 121),Z3257⟩,⟨Z516,(R u21 Z1461 21),(R u62 Z2349 62),Z3517⟩,⟨Z720,Z1642,(R (R Z2565 u52 52) u58 58),Z3760⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4019 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1036 u92 92),(R u37 Z1960 37),(R u121 Z2938 121)⟩,⟨⟨Z429,Z4160,Z429,Z429⟩,Z1225,(R Z2164 u108 108),(R Z3311 u126 126)⟩,⟨Z546,(R u62 Z1515 62),(R u15 Z2386 15),Z3578⟩,⟨(R u15 Z782 15),(R u101 (R u65 Z1704 65) 101),(R u116 (R u100 Z2683 100) 116),Z3792⟩⟩,⟨⟨⟨Z146,Z4041,Z146,Z146⟩,(R u21 Z1081 21),Z2009,(R u121 Z3029 121)⟩,⟨Z473,(R u121 Z1280 121),(R Z2217 u108 108),Z3339⟩,⟨(R (R Z591 u28 28) u44 44),(R u15 Z1556 15),Z2413,Z3644⟩,⟨Z814,Z1782,Z2765,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3937 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z900,(R u101 Z1891 101),Z2854⟩,⟨⟨Z262,Z4090,Z262,Z262⟩,(R u85 Z1156 85),Z2053,(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨Z500,(R (R Z1366 u28 28) u59 59),(R u62 Z2332 62),Z3454⟩,⟨(R (R Z670 u69 69) u79 79),Z1592,(R Z2482 u108 108),Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3988,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z957 u20 20),Z1931,(R u57 Z2925 57)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4133,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1198,Z2112,Z3261⟩,⟨Z520,(R u85 Z1482 85),Z2362,Z3534⟩,⟨(R u15 Z736 15),(R Z1653 u92 92),Z2594,Z3764⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4024 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1057 21),(R u37 Z1971 37),(R u121 Z2942 121)⟩,⟨(R u65 Z446 65),Z1235,Z2168,Z3317⟩,⟨Z558,(R u62 Z1520 62),Z2390,Z3613⟩,⟨(R u15 Z786 15),Z1732,(R u116 (R u100 Z2692 100) 116),Z3828⟩⟩,⟨⟨⟨Z175,Z4054,Z175,Z175⟩,(R u21 Z1086 21),Z2025,(R u121 Z3039 121)⟩,⟨Z477,(R (R Z1310 u28 28) u58 58),(R Z2221 u108 108),Z3378⟩,⟨(R Z612 u92 92),Z1560,Z2425,Z3663⟩,⟨Z818,(R u100 Z1796 100),(R u62 Z2770 62),Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3944,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z904 u20 20),(R u101 Z1901 101),Z2863⟩,⟨⟨Z287,Z4114,Z287,Z287⟩,(R u85 Z1166 85),Z2064,Z3211⟩,⟨Z504,(R Z1388 u92 92),(R u62 Z2339 62),Z3465⟩,⟨Z692,Z1606,(R Z2487 u108 108),Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4000,(R u65 Z67 65),(R u65 Z67 65)⟩,Z970,(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z400,(R Z4138 u60 60),Z400,Z400⟩,Z1215,(R (R Z2138 u44 44) u58 58),Z3296⟩,⟨(R u15 Z525 15),Z1500,Z2373,Z3566⟩,⟨(R u15 Z747 15),(R Z1658 u92 92),(R (R Z2618 u52 52) u59 59),Z3780⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4028 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R u101 Z1986 101),(R u121 Z2974 121)⟩,⟨Z460,(R u57 Z1248 57),(R (R Z2193 u44 44) u59 59),Z3323⟩,⟨(R Z563 u79 79),Z1532,(R u15 Z2395 15),Z3617⟩,⟨Z790,(R u100 Z1751 100),(R u37 (R u21 Z2716 21) 37),Z3833⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4062 u60 60),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1105 85),(R Z2033 u36 36),Z3105⟩,⟨Z481,(R (R Z1314 u28 28) u58 58),(R u37 Z2281 37),Z3410⟩,⟨(R (R Z616 u92 92) u108 108),(R u15 Z1565 15),Z2435,Z3674⟩,⟨Z822,Z1808,Z2811,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3900 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z842 1) 21),(R u116 (R u100 Z1850 100) 116),Z2823⟩,⟨⟨(R u100 Z185 100),Z4071,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1129,Z2045,(R u57 Z3118 57)⟩,⟨Z491,(R Z1337 u92 92),(R u101 Z2310 101),Z3433⟩,⟨(R u15 Z622 15),(R u15 Z1572 15),(R (R Z2458 u44 44) u64 64),Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3954,(R u1 Z39 1),(R u1 Z39 1)⟩,Z927,(R u37 Z1908 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z297 u69 69),(R Z4121 u60 60),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1180,(R u57 Z2080 57),Z3245⟩,⟨Z512,Z1393,(R u62 Z2345 62),Z3495⟩,⟨Z710,(R (R Z1631 u28 28) u64 64),(R (R Z2562 u52 52) u58 58),Z3756⟩⟩,⟨⟨⟨Z87,Z4016,Z87,Z87⟩,Z985,Z1957,(R u121 Z2934 121)⟩,⟨⟨(R u1 Z408 1),Z4153,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1221,Z2148,Z3307⟩,⟨Z532,Z1511,Z2382,Z3574⟩,⟨(R u15 Z779 15),(R u101 (R u65 Z1692 65) 101),(R u116 (R u100 Z2679 100) 116),Z3787⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4035,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),(R u101 Z1998 101),(R u121 Z2982 121)⟩,⟨Z469,(R u121 Z1271 121),Z2211,Z3333⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1550 u126 126),(R u15 Z2402 15),Z3635⟩,⟨Z795,Z1757,(R u101 (R u85 Z2746 85) 101),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3922 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z873 65) 85),(R u37 (R Z1888 u5 5) 37),Z2849⟩,⟨⟨Z247,Z4078,Z247,Z247⟩,(R u21 Z1140 21),(R u100 Z2050 100),(R u62 Z3168 62)⟩,⟨Z497,(R (R Z1363 u28 28) u59 59),Z2325,Z3439⟩,⟨(R (R Z665 u69 69) u79 79),Z1584,Z2464,Z3713⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3982 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,Z936,(R u37 Z1912 37),Z2909⟩,⟨⟨(R u15 Z317 15),Z4127,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1192,(R u121 Z2102 121),Z3258⟩,⟨(R u15 Z517 15),Z1470,Z2351,Z3521⟩,⟨Z723,Z1646,(R (R Z2567 u52 52) u58 58),Z3761⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4020 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1044 21),(R u37 Z1961 37),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z434 65),(R Z4162 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1226,(R Z2165 u108 108),(R Z3312 u126 126)⟩,⟨Z547,(R u62 Z1516 62),Z2387,Z3579⟩,⟨(R u15 Z783 15),Z1712,(R u116 (R u100 Z2687 100) 116),Z3823⟩⟩,⟨⟨⟨Z152,(R Z4047 u60 60),Z152,Z152⟩,(R u21 Z1082 21),Z2011,(R u121 Z3036 121)⟩,⟨Z474,Z1288,(R Z2218 u108 108),Z3341⟩,⟨Z592,Z1557,Z2414,Z3645⟩,⟨Z815,Z1785,Z2766,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3939,(R u65 Z27 65),(R u65 Z27 65)⟩,Z901,(R u101 Z1894 101),Z2855⟩,⟨⟨(R Z270 u5 5),(R Z4097 u60 60),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1157 85),(R u100 Z2054 100),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨Z501,(R Z1367 u59 59),Z2333,Z3456⟩,⟨Z671,Z1597,(R Z2483 u108 108),Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3992,(R u65 Z64 65),(R u65 Z64 65)⟩,Z967,(R u101 Z1933 101),(R u57 Z2926 57)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4134,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1202,Z2117,Z3262⟩,⟨Z521,(R u85 Z1487 85),Z2366,Z3559⟩,⟨(R u15 Z740 15),(R Z1654 u92 92),Z2610,Z3775⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4025 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R u121 Z2943 121)⟩,⟨(R u65 Z447 65),(R u57 Z1239 57),(R Z2169 u108 108),Z3318⟩,⟨(R Z559 u79 79),Z1521,(R u15 Z2391 15),Z3614⟩,⟨(R u15 Z787 15),(R Z1734 u36 36),(R u116 (R u100 Z2693 100) 116),Z3829⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4055,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1102,Z2026,(R u121 Z3040 121)⟩,⟨Z478,(R (R Z1311 u28 28) u58 58),Z2222,Z3380⟩,⟨(R Z613 u108 108),(R u15 Z1561 15),(R Z2431 u79 79),Z3665⟩,⟨Z819,(R u100 Z1798 100),(R u62 Z2771 62),Z3880⟩⟩⟩,⟨⟨⟨⟨Z35,Z3946,Z35,Z35⟩,(R Z906 u20 20),(R u101 (R Z1904 u69 69) 101),Z2869⟩,⟨⟨Z288,Z4115,Z288,Z288⟩,(R u85 Z1167 85),(R u57 Z2067 57),(R (R Z3232 u59 59) u64 64)⟩,⟨Z505,(R Z1389 u92 92),Z2340,Z3467⟩,⟨Z694,Z1608,Z2488,Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4004,(R u65 Z68 65),(R u65 Z68 65)⟩,Z971,(R u101 Z1937 101),(R u121 Z2930 121)⟩,⟨⟨Z401,Z4140,Z401,Z401⟩,Z1216,(R (R Z2140 u44 44) u58 58),Z3297⟩,⟨Z528,Z1501,(R Z2378 u126 126),Z3568⟩,⟨(R u15 Z748 15),(R u37 (R u1 Z1666 1) 37),(R Z2620 u59 59),Z3782⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4029 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1069 85),(R u101 Z1987 101),(R u121 Z2975 121)⟩,⟨Z462,(R u57 Z1251 57),(R (R Z2194 u44 44) u59 59),Z3325⟩,⟨(R Z564 u79 79),Z1537,(R u15 Z2398 15),Z3618⟩,⟨Z791,(R u100 Z1752 100),(R u37 (R u21 Z2720 21) 37),Z3835⟩⟩,⟨⟨⟨Z181,Z4064,Z181,Z181⟩,(R u85 Z1107 85),(R Z2034 u36 36),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z484,Z1319,(R u37 Z2287 37),Z3412⟩,⟨(R (R Z617 u92 92) u108 108),Z1566,Z2437,Z3680⟩,⟨Z823,Z1809,Z2812,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z847 1) 21),(R (R u100 Z1866 100) u108 108),Z2824⟩,⟨⟨(R u100 Z186 100),Z4072,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1130 21),Z2046,(R u121 Z3143 121)⟩,⟨Z492,(R Z1338 u92 92),(R u101 Z2311 101),Z3434⟩,⟨(R Z643 u5 5),(R u15 Z1573 15),(R Z2459 u64 64),Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3958 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,Z929,(R u37 Z1909 37),(R u116 Z2890 116)⟩,⟨⟨(R Z298 u69 69),Z4123,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1182,(R u121 Z2093 121),Z3247⟩,⟨(R u15 Z513 15),(R u21 Z1449 21),(R u62 Z2346 62),Z3496⟩,⟨Z718,(R (R Z1632 u28 28) u64 64),(R (R Z2563 u52 52) u58 58),Z3758⟩⟩,⟨⟨⟨Z88,(R Z4017 u20 20),Z88,Z88⟩,Z986,Z1958,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z411 1),(R Z4156 u60 60),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1222,Z2160,Z3309⟩,⟨Z541,Z1512,Z2383,Z3575⟩,⟨(R u15 Z780 15),(R u101 (R u65 Z1698 65) 101),(R u116 Z2680 116),Z3789⟩⟩,⟨⟨⟨Z139,Z4037,Z139,Z139⟩,(R u21 Z1079 21),(R u101 Z1999 101),(R u121 Z3026 121)⟩,⟨Z471,(R u121 Z1274 121),Z2214,Z3337⟩,⟨(R (R Z589 u28 28) u44 44),Z1553,Z2409,Z3639⟩,⟨Z796,Z1763,Z2753,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),Z2850⟩,⟨⟨Z258,Z4084,Z258,Z258⟩,(R u21 Z1142 21),Z2051,(R u62 Z3178 62)⟩,⟨Z498,(R (R Z1364 u28 28) u59 59),Z2329,Z3449⟩,⟨(R (R Z666 u69 69) u79 79),Z1586,Z2476,Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3984,(R u1 Z45 1),(R u1 Z45 1)⟩,Z954,(R u37 Z1913 37),(R u57 Z2923 57)⟩,⟨⟨Z333,(R Z4130 u60 60),Z333,Z333⟩,Z1196,(R u121 Z2106 121),Z3259⟩,⟨(R u15 Z518 15),(R u85 Z1475 85),Z2356,Z3524⟩,⟨(R u15 Z727 15),Z1647,(R u116 Z2583 116),Z3762⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4021 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1050 21),(R u37 Z1969 37),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z437 65),(R Z4166 u60 60),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1227,(R Z2166 u108 108),(R Z3314 u126 126)⟩,⟨Z548,(R u62 Z1518 62),Z2388,Z3589⟩,⟨(R u15 Z784 15),Z1729,(R u116 (R u100 Z2689 100) 116),Z3826⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4049,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u21 Z1083 21),Z2019,(R u121 Z3037 121)⟩,⟨Z475,Z1293,(R Z2219 u108 108),Z3351⟩,⟨Z596,Z1558,Z2416,Z3649⟩,⟨Z816,(R Z1787 u36 36),(R u62 Z2767 62),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3942,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,(R u101 Z1895 101),Z2859⟩,⟨⟨Z284,(R Z4098 u60 60),Z284,Z284⟩,(R u85 Z1158 85),(R u100 Z2055 100),(R u62 (R Z3183 u58 58) 62)⟩,⟨Z502,Z1381,(R u62 Z2335 62),Z3458⟩,⟨Z684,(R Z1603 u79 79),(R Z2484 u108 108),Z3721⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3996,(R u65 Z65 65),(R u65 Z65 65)⟩,Z968,(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨⟨Z353,Z4135,Z353,Z353⟩,Z1213,Z2122,Z3263⟩,⟨Z522,(R u85 Z1488 85),Z2368,Z3563⟩,⟨(R u15 Z743 15),(R Z1655 u92 92),(R (R Z2615 u52 52) u59 59),Z3776⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4026 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),Z1983,(R u121 Z2944 121)⟩,⟨Z455,(R u57 Z1242 57),Z2170,Z3321⟩,⟨(R Z560 u79 79),Z1527,(R u15 Z2392 15),Z3615⟩,⟨Z788,(R Z1735 u36 36),(R u116 Z2695 116),Z3830⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4056,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1103 85),Z2027,(R u121 Z3041 121)⟩,⟨Z479,(R (R Z1312 u28 28) u58 58),Z2276,Z3401⟩,⟨(R (R Z614 u92 92) u108 108),Z1562,(R Z2432 u79 79),Z3668⟩,⟨Z820,(R u100 Z1799 100),(R Z2801 u126 126),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3948,(R u1 Z36 1),(R u1 Z36 1)⟩,Z920,Z1905,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z289,Z4116,Z289,Z289⟩,(R u85 Z1168 85),(R u57 Z2070 57),(R (R Z3233 u59 59) u64 64)⟩,⟨Z506,(R Z1390 u92 92),(R u62 Z2341 62),Z3488⟩,⟨Z695,(R (R Z1628 u28 28) u64 64),(R u57 Z2490 57),Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4008,(R u65 Z69 65),(R u65 Z69 65)⟩,Z972,(R u101 Z1938 101),(R u121 Z2931 121)⟩,⟨⟨Z402,Z4141,Z402,Z402⟩,Z1217,(R (R Z2141 u44 44) u58 58),Z3298⟩,⟨(R u15 Z529 15),(R u62 Z1504 62),(R Z2379 u126 126),Z3569⟩,⟨(R u15 Z749 15),(R u37 (R u1 Z1672 1) 37),(R u116 Z2623 116),Z3783⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4030 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),(R u121 Z2976 121)⟩,⟨Z463,Z1256,(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨Z565,Z1538,Z2399,Z3619⟩,⟨Z792,(R u100 Z1753 100),(R u101 (R u85 Z2736 85) 101),Z3854⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4066,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1108 85),(R u100 Z2042 100),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z486,Z1332,(R u37 Z2291 37),Z3417⟩,⟨Z618,(R u15 Z1569 15),Z2444,Z3684⟩,⟨(R Z824 u79 79),Z1811,Z2813,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3915 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z862 65) 85),(R u37 Z1873 37),Z2840⟩,⟨⟨(R u100 Z187 100),Z4074,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1131 21),(R u100 Z2048 100),(R u121 Z3144 121)⟩,⟨Z495,(R Z1340 u92 92),(R u101 Z2313 101),Z3436⟩,⟨Z650,Z1580,(R (R Z2460 u44 44) u64 64),Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3960,(R u1 Z42 1),(R u1 Z42 1)⟩,Z932,(R u37 Z1910 37),(R u116 Z2892 116)⟩,⟨⟨Z300,Z4125,Z300,Z300⟩,Z1190,(R u121 Z2096 121),Z3251⟩,⟨Z515,(R u21 Z1452 21),(R u62 Z2348 62),Z3501⟩,⟨Z719,Z1635,(R Z2564 u52 52),Z3759⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4018 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u116 Z1019 116),(R u37 Z1959 37),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z417 1),(R Z4157 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1223,Z2161,Z3310⟩,⟨Z542,(R u62 Z1513 62),Z2385,Z3577⟩,⟨(R u15 Z781 15),(R u101 (R u65 Z1703 65) 101),(R u116 (R u100 Z2681 100) 116),Z3791⟩⟩,⟨⟨⟨Z141,Z4039,Z141,Z141⟩,(R u21 Z1080 21),(R u101 Z2000 101),(R u121 Z3028 121)⟩,⟨Z472,(R u121 Z1277 121),Z2215,Z3338⟩,⟨(R (R Z590 u28 28) u44 44),Z1554,Z2411,Z3642⟩,⟨Z797,Z1765,(R u62 Z2764 62),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3925,(R u65 Z25 65),(R u65 Z25 65)⟩,Z883,(R u101 Z1890 101),Z2852⟩,⟨⟨Z261,Z4086,Z261,Z261⟩,(R u21 Z1144 21),Z2052,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨Z499,(R (R Z1365 u28 28) u59 59),Z2330,Z3452⟩,⟨(R (R Z668 u69 69) u79 79),Z1588,Z2477,Z3716⟩⟩,⟨⟨⟨Z61,Z3986,Z61,Z61⟩,Z956,(R u37 Z1915 37),(R u57 Z2924 57)⟩,⟨⟨Z336,Z4132,Z336,Z336⟩,Z1197,(R u121 Z2109 121),Z3260⟩,⟨(R u15 Z519 15),(R u85 Z1481 85),Z2359,Z3525⟩,⟨(R u15 Z734 15),Z1648,Z2592,Z3763⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4023 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1052 21),(R u37 Z1970 37),(R u121 Z2941 121)⟩,⟨(R u65 Z443 65),Z1231,(R Z2167 u108 108),(R Z3316 u126 126)⟩,⟨Z554,(R u62 Z1519 62),(R u15 Z2389 15),Z3598⟩,⟨(R u15 Z785 15),Z1731,(R u116 (R u100 Z2690 100) 116),Z3827⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4052,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1085 21),Z2021,(R u121 Z3038 121)⟩,⟨Z476,(R Z1309 u28 28),(R Z2220 u108 108),Z3352⟩,⟨Z602,(R u15 Z1559 15),Z2420,Z3661⟩,⟨Z817,(R Z1788 u36 36),(R u62 Z2768 62),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3943 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,Z903,(R u101 Z1898 101),Z2862⟩,⟨⟨Z286,Z4102,Z286,Z286⟩,(R u85 Z1159 85),Z2057,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨Z503,Z1384,Z2336,Z3460⟩,⟨Z690,(R Z1605 u79 79),(R Z2486 u108 108),Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3998,(R u65 Z66 65),(R u65 Z66 65)⟩,Z969,(R u101 Z1935 101),(R u57 Z2928 57)⟩,⟨⟨Z369,Z4137,Z369,Z369⟩,Z1214,Z2135,Z3295⟩,⟨(R u15 Z524 15),Z1496,Z2370,Z3564⟩,⟨(R u15 Z745 15),(R Z1657 u92 92),(R (R Z2616 u52 52) u59 59),Z3778⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4027 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),(R u101 Z1985 101),(R u121 Z2945 121)⟩,⟨Z459,(R u57 Z1245 57),(R (R Z2191 u44 44) u59 59),Z3322⟩,⟨(R Z561 u79 79),Z1529,Z2394,Z3616⟩,⟨Z789,(R u100 Z1749 100),(R u37 (R u21 Z2710 21) 37),Z3832⟩⟩,⟨⟨⟨Z178,Z4058,Z178,Z178⟩,(R u85 Z1104 85),Z2031,(R (R Z3101 u92 92) u108 108)⟩,⟨Z480,(R Z1313 u58 58),(R u37 Z2278 37),Z3408⟩,⟨(R (R Z615 u92 92) u108 108),(R u15 Z1563 15),(R Z2433 u79 79),Z3670⟩,⟨Z821,(R u100 Z1800 100),Z2806,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3950,(R u1 Z37 1),(R u1 Z37 1)⟩,Z923,(R u37 Z1906 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z291,Z4117,Z291,Z291⟩,(R u85 Z1170 85),(R u57 Z2074 57),(R (R Z3234 u59 59) u64 64)⟩,⟨Z507,(R Z1391 u92 92),Z2342,Z3489⟩,⟨Z697,(R (R Z1629 u28 28) u64 64),Z2537,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4011 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,(R u101 Z1940 101),(R u121 Z2932 121)⟩,⟨⟨Z404,(R Z4145 u60 60),Z404,Z404⟩,Z1219,(R Z2142 u58 58),Z3299⟩,⟨(R u15 Z530 15),(R u62 Z1507 62),(R Z2380 u126 126),Z3570⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R u116 Z2630 116),Z3784⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4031 u20 20) u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R u101 Z1996 101),(R u121 Z2980 121)⟩,⟨Z465,(R u121 Z1265 121),(R Z2196 u59 59),Z3328⟩,⟨(R Z586 u28 28),Z1540,(R u15 Z2400 15),Z3620⟩,⟨Z793,(R u100 Z1754 100),(R u101 (R u85 Z2742 85) 101),Z3861⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4068,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1110 85),(R u100 Z2043 100),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z488,(R Z1335 u92 92),Z2299,Z3420⟩,⟨(R u15 Z619 15),(R u15 Z1570 15),Z2450,Z3689⟩,⟨(R Z827 u79 79),Z1817,Z2814,Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
