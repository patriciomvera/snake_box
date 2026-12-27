import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2550356 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1387141674136010772) (lf 7584194661) (lf 136353804124246)) (node (lf 84672462880915) (lf 1153027620231151792) (lf 3187075) (lf 84672462880915)) (node (lf 120409073885339) (lf 6510223439) (lf 3408225) (lf 120409073885339)) (node (lf 127004935774343) (lf 123709890863261) (lf 15033720928) (lf 127004935774343))) (node (node (lf 10000343173) (lf 12819325083) (lf 131407143362735) (lf 15435956326)) (node (lf 99516339626117) (lf 5839118407) (lf 3244315) (lf 99516339626117)) (node (lf 6375563287) (lf 1744981) (lf 3449251) (lf 6375563287)) (node (lf 1532079) (lf 8523604059) (lf 16644374648) (lf 1532079))) (node (node (lf 13356032135) (lf 864795044787683500) (lf 17249018073) (lf 13356032135)) (node (lf 5838921751) (lf 1695939) (lf 3391797) (lf 5838921751)) (node (lf 35736342732825) (lf 122060287959190) (lf 3539327) (lf 35736342732825)) (node (lf 7449485359) (lf 1585320401457348640) (lf 15772074038) (lf 7449485359))) (node (node (lf 95117487743109) (lf 106115691372719) (lf 141304358887647) (lf 95117487743109)) (node (lf 1261025489527668744) (lf 15906611405) (lf 3244363) (lf 1261025489527668744)) (node (lf 319523) (lf 6376104027) (lf 10201464856) (lf 319523)) (node (lf 11216124826914795126800) (lf 130857387475110) (lf 1925315) (lf 11216124826914795126800)))) (node (node (node (lf 1597573) (lf 1396149973036711958) (lf 130307497500845) (lf 15033262176)) (node (lf 29139004497941) (lf 565315) (lf 3326211) (lf 29139004497941)) (node (lf 33537319477269) (lf 7584096337) (lf 3539297) (lf 33537319477269)) (node (lf 8486285992611741450374) (lf 1008927826794610844) (lf 917539) (lf 8486285992611741450374))) (node (node (lf 7231862348606289805445) (lf 4094124085) (lf 62129856946225) (lf 1925232)) (node (lf 1677910035) (lf 127008023044231) (lf 3178789) (lf 1677910035)) (node (lf 10551960982613844475918) (lf 12544200348022960848916) (lf 3219847) (lf 10551960982613844475918)) (node (lf 4094042157) (lf 8523604047) (lf 116560312827956) (lf 4094042157))) (node (node (lf 1677795333) (lf 69823350956091) (lf 1007675) (lf 1677795333)) (node (lf 100615582834823) (lf 1925339) (lf 3359031) (lf 100615582834823)) (node (lf 53330676293657) (lf 136903762043093) (lf 13087408144) (lf 53330676293657)) (node (lf 7449600047) (lf 8302034753247350751392) (lf 116561118134336) (lf 7449600047))) (node (node (lf 112710479093893) (lf 140200551833775) (lf 140754603065534) (lf 112710479093893)) (node (lf 720660063086346376) (lf 7449862223) (lf 3375445) (lf 720660063086346376)) (node (lf 1351717) (lf 6510321755) (lf 100066027552796) (lf 1351717)) (node (lf 97318390276241) (lf 925799) (lf 16644595832) (lf 97318390276241)))) (node (node (node (lf 1335443) (lf 12752183462) (lf 69826572574823) (lf 139653010145376)) (node (lf 46732801122309) (lf 1630403) (lf 3514795) (lf 46732801122309)) (node (lf 6936696433977169445004) (lf 123709085556881) (lf 3342703) (lf 6936696433977169445004)) (node (lf 792726454291169416) (lf 6510338139) (lf 12080971828) (lf 792726454291169416))) (node (node (lf 4765048839) (lf 4362575917) (lf 1666398938913718322) (lf 16643981424)) (node (lf 3691192343) (lf 4765294601) (lf 3309863) (lf 3691192343)) (node (lf 4362346525) (lf 1540282755446358086) (lf 3441021) (lf 4362346525)) (node (lf 11879686309) (lf 140202833862871) (lf 12080513076) (lf 11879686309))) (node (node (lf 84122371432581) (lf 4362592303) (lf 208915397443644) (lf 84122371432581)) (node (lf 118209782145159) (lf 7315529805) (lf 3522871) (lf 118209782145159)) (node (lf 123705863938201) (lf 136903762043033) (lf 136349106503696) (lf 123705863938201)) (node (lf 16040452263) (lf 9445746396616225063072) (lf 12885819456) (lf 16040452263))) (node (node (lf 113261375774854) (lf 35738356260897) (lf 141304358969569) (lf 113261375774854)) (node (lf 972865490711134344) (lf 14966989007) (lf 3539285) (lf 972865490711134344)) (node (lf 125905424130181) (lf 53332555767837) (lf 125354795368476) (lf 125905424130181)) (node (lf 3691421747) (lf 991333) (lf 126458065109076) (lf 3691421747)))) (node (node (node (lf 4630585349) (lf 104465886920854) (lf 69826438291503) (lf 15301738596)) (node (lf 117108525670547) (lf 5704818693) (lf 3408153) (lf 117108525670547)) (node (lf 8117414157133615890572) (lf 6107603027) (lf 3252619) (lf 8117414157133615890572)) (node (lf 96768365985928) (lf 69825498701903) (lf 14362673238) (lf 96768365985928))) (node (node (lf 13355786375) (lf 4094074909) (lf 1876181) (lf 13355786375)) (node (lf 47832447000599) (lf 1695949) (lf 3309867) (lf 47832447000599)) (node (lf 6509830169) (lf 122610110881991) (lf 3383707) (lf 6509830169)) (node (lf 15906218125) (lf 1008928926708973774) (lf 116560447045686) (lf 15906218125))) (node (node (lf 756683911430455428) (lf 69823216672815) (lf 1720444884832075870) (lf 756683911430455428)) (node (lf 10330320810210796666888) (lf 15906513101) (lf 3506497) (lf 10330320810210796666888)) (node (lf 106113677861009) (lf 136904298930329) (lf 117657945423896) (lf 106113677861009)) (node (lf 1450033) (lf 131407143297191) (lf 15033983072) (lf 1450033))) (node (node (lf 7674638256168252833928) (lf 1441187619047604256) (lf 141304291852512) (lf 7674638256168252833928)) (node (lf 6107144219) (lf 13893165199) (lf 3490135) (lf 6107144219)) (node (lf 10847144907794593103878) (lf 6241820749) (lf 136349911810076) (lf 10847144907794593103878)) (node (lf 33538661834773) (lf 1007723) (lf 139652204838996) (lf 33538661834773))))) (node (node (node (node (lf 1106053) (lf 103366241058964) (lf 7584194637) (lf 139652339056726)) (node (lf 1220629) (lf 1153027620231151776) (lf 3227907) (lf 1220629)) (node (lf 119859250954395) (lf 7583965263) (lf 3440993) (lf 119859250954395)) (node (lf 127005875364007) (lf 121510330736797) (lf 15301640227) (lf 127005875364007))) (node (node (lf 11074084997) (lf 1548349) (lf 1076488969238724782) (lf 136354877866086)) (node (lf 6641530511650192507012) (lf 6912925767) (lf 3522845) (lf 6641530511650192507012)) (node (lf 10551816850932691550222) (lf 1531274456545771588) (lf 3506553) (lf 10551816850932691550222)) (node (lf 1053944579064430754) (lf 69825364418639) (lf 17047027838) (lf 1053944579064430754))) (node (node (lf 1122313) (lf 1564735) (lf 17181909208) (lf 1122313)) (node (lf 47832446984199) (lf 1794255) (lf 3424565) (lf 47832446984199)) (node (lf 53328528777241) (lf 118761685827734) (lf 85771570872336) (lf 53328528777241)) (node (lf 4228243495) (lf 1585320401457250336) (lf 12214730806) (lf 4228243495))) (node (node (lf 95118293082253) (lf 140200686117047) (lf 141304358887615) (lf 95118293082253)) (node (lf 119307280507029) (lf 15906480269) (lf 3293515) (lf 119307280507029)) (node (lf 811043) (lf 14832853147) (lf 136349643374616) (lf 811043)) (node (lf 106114751783081) (lf 7584145509) (lf 917571) (lf 106114751783081)))) (node (node (node (lf 1204359) (lf 1396146124410372118) (lf 130307833233612) (lf 15772418144)) (node (lf 29138736029701) (lf 680003) (lf 3350935) (lf 29138736029701)) (node (lf 51131384602653) (lf 6510223377) (lf 3178861) (lf 51131384602653)) (node (lf 97318121824421) (lf 1826911) (lf 1335408) (lf 97318121824421))) (node (node (lf 1543577607) (lf 35738221977645) (lf 1007699) (lf 16643981419)) (node (lf 30238247673875) (lf 963883583311200390) (lf 3227941) (lf 30238247673875)) (node (lf 1318945) (lf 1531274456545656852) (lf 3375485) (lf 1318945)) (node (lf 4094009381) (lf 123710025195735) (lf 117659824472116) (lf 4094009381))) (node (node (lf 1677860873) (lf 35738356211759) (lf 8523833435) (lf 1677860873)) (node (lf 118207768879239) (lf 1053962173398220994) (lf 3408183) (lf 118207768879239)) (node (lf 53330676293649) (lf 119311441764505) (lf 116557896908816) (lf 53330676293649)) (node (lf 16040468655) (lf 9445746397716005191840) (lf 117660629778496) (lf 16040468655))) (node (node (lf 112711552966797) (lf 1144019871287689390) (lf 140754602934462) (lf 112711552966797)) (node (lf 7969714099905612644488) (lf 7449731087) (lf 3391829) (lf 7969714099905612644488)) (node (lf 10773348923200854310916) (lf 53332555816989) (lf 116558702215196) (lf 10773348923200854310916)) (node (lf 106114751766673) (lf 991335) (lf 117661971955796) (lf 106114751766673)))) (node (node (node (lf 1597587) (lf 12752183446) (lf 69826572574799) (lf 126459138850916)) (node (lf 86321931657363) (lf 1613893) (lf 3547567) (lf 86321931657363)) (node (lf 8117288054694580748428) (lf 123159329751244) (lf 3359091) (lf 8117288054694580748428)) (node (lf 96768366002340) (lf 53332690001999) (lf 12886278208) (lf 96768366002340))) (node (node (lf 9597689991) (lf 4362575901) (lf 2040037) (lf 17046683760)) (node (lf 5838675991) (lf 663623) (lf 3162411) (lf 5838675991)) (node (lf 6509830173) (lf 1540282755446358038) (lf 3506557) (lf 6509830173)) (node (lf 12685025453) (lf 140202833862863) (lf 136351522422836) (lf 12685025453))) (node (node (lf 92918464454789) (lf 69823350956079) (lf 208915397312572) (lf 92918464454789)) (node (lf 819738705199775878) (lf 7315628109) (lf 3375425) (lf 819738705199775878)) (node (lf 106113677893777) (lf 136904298930389) (lf 139647641436176) (lf 106113677893777)) (node (lf 12819226767) (lf 1876069) (lf 136352327729216) (lf 12819226767))) (node (node (lf 6493974569610265067656) (lf 1441187619047702576) (lf 141304358969537) (lf 6493974569610265067656)) (node (lf 972865490711117960) (lf 14027448463) (lf 3359063) (lf 972865490711117960)) (node (lf 8412526040113556504708) (lf 6510321741) (lf 126454307012636) (lf 8412526040113556504708)) (node (lf 3959857203) (lf 991345) (lf 15772319828) (lf 3959857203)))) (node (node (node (lf 2483200005) (lf 4228358203) (lf 110620845065368920025317422) (lf 136354743648356)) (node (lf 86321931657349) (lf 954875284410613892) (lf 3424537) (lf 86321931657349)) (node (lf 6375612439) (lf 5704933395) (lf 3375481) (lf 6375612439)) (node (lf 10994736881380318609442) (lf 6510338127) (lf 15302197348) (lf 10994736881380318609442))) (node (node (lf 10134610055) (lf 106115557187741) (lf 1876149) (lf 10134610055)) (node (lf 47832446984211) (lf 1679555) (lf 3326251) (lf 47832446984211)) (node (lf 4362346513) (lf 119311441649815) (lf 3408255) (lf 4362346513)) (node (lf 8707709976289488437388) (lf 1843297) (lf 117659958689846) (lf 8707709976289488437388))) (node (node (lf 24740957921293) (lf 8523341879) (lf 1720444884832075838) (lf 24740957921293)) (node (lf 1261025489527685140) (lf 14027432077) (lf 3522881) (lf 1261025489527685140)) (node (lf 123705863905425) (lf 1117015867454570708) (lf 125354526933016) (lf 123705863905425)) (node (lf 62126769446959) (lf 15973802182) (lf 15301640259) (lf 62126769446959))) (node (node (lf 1543675923) (lf 1441187618913386528) (lf 141304291852480) (lf 1543675923)) (node (lf 10404369013426366930962) (lf 16040845519) (lf 3539287) (lf 10404369013426366930962)) (node (lf 127005338443943) (lf 6241820701) (lf 139648446742556) (lf 127005338443943)) (node (lf 1387141674136125476) (lf 1941739) (lf 125358687682646) (lf 1387141674136125476))))) (node (node (node (node (lf 1204357) (lf 1499191) (lf 7584194605) (lf 125359358771296)) (node (lf 29138736029715) (lf 1153027620231053472) (lf 3252619) (lf 29138736029715)) (node (lf 119859250946194) (lf 62128917192783) (lf 3490145) (lf 119859250946194)) (node (lf 127005875298439) (lf 1008927827197329612) (lf 15302156388) (lf 127005875298439))) (node (node (lf 13221601413) (lf 35738222026805) (lf 1144045712696787118) (lf 139653412798566)) (node (lf 7822230218758660702340) (lf 5839052807) (lf 3490079) (lf 7822230218758660702340)) (node (lf 10551960966120767406094) (lf 1531274456545771540) (lf 3539321) (lf 10551960966120767406094)) (node (lf 1417261) (lf 6376054863) (lf 100067638165556) (lf 1417261))) (node (node (lf 13745036271623) (lf 35738356244535) (lf 1040507) (lf 13745036271623)) (node (lf 100615582834835) (lf 1925327) (lf 3506485) (lf 100615582834835)) (node (lf 53328528777233) (lf 122060220711062) (lf 10939924496) (lf 53328528777233)) (node (lf 3154436111) (lf 1585320401323032608) (lf 136351656640566) (lf 3154436111))) (node (node (lf 112710479126669) (lf 140200686117039) (lf 141304358756543) (lf 112710479126669)) (node (lf 119307280507017) (lf 7449747535) (lf 3342667) (lf 119307280507017)) (node (lf 1351843) (lf 122060556427418) (lf 139648178307096) (lf 1351843)) (node (lf 106114751783057) (lf 8121016421) (lf 1597552) (lf 106114751783057)))) (node (node (node (lf 1335431) (lf 1396149973036613654) (lf 130307833036972) (lf 15033303136)) (node (lf 46732801155093) (lf 811075) (lf 3416479) (lf 46732801155093)) (node (lf 85837127663781805736280084) (lf 62128917192721) (lf 3309933) (lf 85837127663781805736280084)) (node (lf 92919941079177) (lf 53332690034775) (lf 16643981347) (lf 92919941079177))) (node (node (lf 2617319431) (lf 35738221977629) (lf 1007667) (lf 16644923512)) (node (lf 47830433718291) (lf 1035941177349128326) (lf 3162407) (lf 47830433718291)) (node (lf 2214830105) (lf 990910679573102740) (lf 3391869) (lf 2214830105)) (node (lf 7315234853) (lf 140202833862875) (lf 125356405981236) (lf 7315234853))) (node (node (lf 92918464454791) (lf 4362592311) (lf 7315628093) (lf 92918464454791)) (node (lf 118209782161559) (lf 1679437) (lf 3424567) (lf 118209782161559)) (node (lf 88521223381137) (lf 136904298930391) (lf 117657408552976) (lf 88521223381137)) (node (lf 12819226791) (lf 9445746397716005126304) (lf 125357211287616) (lf 12819226791))) (node (node (lf 3154255887) (lf 1144019321196298414) (lf 1153061708313116862) (lf 3154255887)) (node (lf 972865490711134356) (lf 100949364644900102929432590) (lf 3424597) (lf 972865490711134356)) (node (lf 99517413531813) (lf 6241869909) (lf 117658213859356) (lf 99517413531813)) (node (lf 106114751733905) (lf 8121098341) (lf 123159530176596) (lf 106114751733905)))) (node (node (node (lf 873787397950718084) (lf 12282282134) (lf 69826572574767) (lf 15301697636)) (node (lf 117108257235091) (lf 5704884293) (lf 3383707) (lf 117108257235091)) (node (lf 8117414157133615939732) (lf 114912791199888) (lf 3391859) (lf 8117414157133615939732)) (node (lf 92919873962120) (lf 69825498701911) (lf 1597608) (lf 92919873962120))) (node (node (lf 10134560903) (lf 33538661785629) (lf 2040021) (lf 139654620758136)) (node (lf 30238247673863) (lf 663621) (lf 3195179) (lf 30238247673863)) (node (lf 2214797329) (lf 1540278906820018198) (lf 3539325) (lf 2214797329)) (node (lf 12684992677) (lf 140202699612375) (lf 139650057355316) (lf 12684992677))) (node (node (lf 92919001325701) (lf 8523358271) (lf 208914457788476) (lf 92919001325701)) (node (lf 1253401) (lf 14027432133) (lf 3408193) (lf 1253401)) (node (lf 123705863938193) (lf 123709622493337) (lf 85772107743256) (lf 123705863938193)) (node (lf 16040583343) (lf 129757741613220) (lf 139650862661696) (lf 16040583343))) (node (node (lf 7674638256168252850316) (lf 1441187619047702560) (lf 141304358772929) (lf 7674638256168252850316)) (node (lf 1269787) (lf 14966972615) (lf 3408215) (lf 1269787)) (node (lf 1368103) (lf 53332555702301) (lf 15771861020) (lf 1368103)) (node (lf 3557187603) (lf 893035) (lf 14227996756) (lf 3557187603)))) (node (node (node (lf 4630814725) (lf 12819341499) (lf 140203773452495) (lf 139653278580836)) (node (lf 117108525703317) (lf 1026932878448541828) (lf 3490073) (lf 117108525703317)) (node (lf 6375858209) (lf 6107619411) (lf 3408249) (lf 6375858209)) (node (lf 1433773) (lf 8523620447) (lf 1925288) (lf 1433773))) (node (node (lf 11208351879) (lf 106115557073053) (lf 2039929) (lf 11208351879)) (node (lf 3691175943) (lf 1794253) (lf 3211569) (lf 3691175943)) (node (lf 6509830161) (lf 122609976533143) (lf 3441023) (lf 6509830161)) (node (lf 3288719399) (lf 1585320401457348688) (lf 123157516910646) (lf 3288719399))) (node (node (lf 42333143965709) (lf 106115691405495) (lf 1720444884831944766) (lf 42333143965709)) (node (lf 1261021641035644936) (lf 14832738501) (lf 3547567) (lf 1261021641035644936)) (node (lf 123708011454617) (lf 1008925627905638552) (lf 126454038577176) (lf 123708011454617)) (node (lf 62126769446957) (lf 15973802150) (lf 15302418532) (lf 62126769446957))) (node (node (lf 10134659219) (lf 141300197744801) (lf 141304291655872) (lf 10134659219)) (node (lf 102814874558611) (lf 14966972559) (lf 3318163) (lf 102814874558611)) (node (lf 100616656707719) (lf 123709890977949) (lf 1376419) (lf 100616656707719)) (node (lf 1387141674136125460) (lf 1958123) (lf 15772336214) (lf 1387141674136125460))))) (node (node (node (node (lf 1335429) (lf 1396149973036711974) (lf 110016382146554406048989228) (lf 126458870415456)) (node (lf 46732801122323) (lf 1153027620096835744) (lf 3293443) (lf 46732801122323)) (node (lf 1286173) (lf 62128917192781) (lf 3514795) (lf 1286173)) (node (lf 6715398561535624495238) (lf 1008927827197329564) (lf 1925283) (lf 6715398561535624495238))) (node (node (lf 11074183301) (lf 33539064504349) (lf 62129856946257) (lf 917611)) (node (lf 1237015) (lf 127008023109831) (lf 3522847) (lf 1237015)) (node (lf 10551960982613844508694) (lf 1531270608053633044) (lf 3187075) (lf 10551960982613844508694)) (node (lf 3288703013) (lf 8523604055) (lf 105565196386356) (lf 3288703013))) (node (node (lf 1677795335) (lf 4362592315) (lf 1007707) (lf 1677795335)) (node (lf 118207768879251) (lf 1794243) (lf 3522869) (lf 118207768879251)) (node (lf 53328528744465) (lf 123709622509781) (lf 11275468816) (lf 53328528744465)) (node (lf 7449468967) (lf 9445746397716005191888) (lf 139650191573046) (lf 7449468967))) (node (node (lf 112711552868493) (lf 140200551866551) (lf 140754603065566) (lf 112711552868493)) (node (lf 119307280490633) (lf 5302181903) (lf 3359055) (lf 119307280490633)) (node (lf 1368227) (lf 1810525) (lf 98966515908636) (lf 1368227)) (node (lf 106114751766697) (lf 843877) (lf 16643981379) (lf 106114751766697)))) (node (node (node (lf 1597575) (lf 11437260579116744491030) (lf 1957999) (lf 136354475212896)) (node (lf 46732801187861) (lf 1614019) (lf 3449251) (lf 46732801187861)) (node (lf 85837127663781805736230924) (lf 123709085573265) (lf 3211631) (lf 85837127663781805736230924)) (node (lf 97318121824393) (lf 69825498701915) (lf 16644333688) (lf 97318121824393))) (node (node (lf 2617434119) (lf 4362575925) (lf 679987) (lf 17047576702)) (node (lf 1677910023) (lf 581701) (lf 3211559) (lf 1677910023)) (node (lf 2214830097) (lf 1761367) (lf 3416479) (lf 2214830097)) (node (lf 7315365933) (lf 123710025162959) (lf 15772057652) (lf 7315365933))) (node (node (lf 92919001325703) (lf 69823350956087) (lf 208915397443676) (lf 92919001325703)) (node (lf 118209782145171) (lf 5436448837) (lf 3506487) (lf 118209782145171)) (node (lf 106113677893785) (lf 123709622509721) (lf 9664593936) (lf 106113677893785)) (node (lf 11745419407) (lf 9445746397715736690848) (lf 15772155968) (lf 11745419407))) (node (node (lf 113809185431687) (lf 1581121) (lf 140203706269886) (lf 113809185431687)) (node (lf 972861642219094152) (lf 14027448519) (lf 3490133) (lf 972861642219094152)) (node (lf 125905692598437) (lf 6510321749) (lf 123155772080156) (lf 125905692598437)) (node (lf 797232803100295312) (lf 925797) (lf 125358553464916) (lf 797232803100295312)))) (node (node (node (lf 1409359877) (lf 104465886920854) (lf 69826438291535) (lf 15772450916)) (node (lf 99516339626131) (lf 6778691653) (lf 3375385) (lf 99516339626131)) (node (lf 8117414155484147122316) (lf 5839167571) (lf 3506547) (lf 8117414155484147122316)) (node (lf 96768366002312) (lf 6510338135) (lf 14228455508) (lf 96768366002312))) (node (node (lf 11208302727) (lf 4094074925) (lf 2039989) (lf 11208302727)) (node (lf 47830433718279) (lf 12175328519692063703106) (lf 3244331) (lf 47830433718279)) (node (lf 4362346521) (lf 1540282755446259734) (lf 3359103) (lf 4362346521)) (node (lf 15906349229) (lf 140202699579599) (lf 105565330604086) (lf 15906349229))) (node (node (lf 92919001391241) (lf 4228309039) (lf 2089087) (lf 92919001391241)) (node (lf 18143619768341) (lf 14832771277) (lf 3440961) (lf 18143619768341)) (node (lf 123708011454621) (lf 136903762026649) (lf 116558433779736) (lf 123708011454621)) (node (lf 16040452239) (lf 1892455) (lf 14362894422) (lf 16040452239))) (node (node (lf 7674638256168252850312) (lf 11806208975238779502624) (lf 141303956119745) (lf 7674638256168252850312)) (node (lf 3959660571) (lf 16040714439) (lf 3424599) (lf 3959660571)) (node (lf 56628540137479) (lf 6510321693) (lf 10469900316) (lf 56628540137479)) (node (lf 1482805) (lf 909419) (lf 136353669906516) (lf 1482805)))) (node (node (node (lf 9463472261) (lf 12685107355) (lf 140203773452463) (lf 15772467302)) (node (lf 117108257235077) (lf 1630279) (lf 3522841) (lf 117108257235077)) (node (lf 4228079639) (lf 5839151123) (lf 3424633) (lf 4228079639)) (node (lf 1532077) (lf 6376087639) (lf 1376368) (lf 1532077))) (node (node (lf 13355901063) (lf 103915996946589) (lf 3080313) (lf 13355901063)) (node (lf 5838659591) (lf 1925325) (lf 3375413) (lf 5838659591)) (node (lf 6510092321) (lf 122060287959238) (lf 3506559) (lf 6510092321)) (node (lf 4228259887) (lf 12986944728738600452128) (lf 125356540198966) (lf 4228259887))) (node (node (lf 86321394720901) (lf 140200686117051) (lf 1720444884026638398) (lf 86321394720901)) (node (lf 1261025489527685128) (lf 13758931085) (lf 3195211) (lf 1261025489527685128)) (node (lf 303139) (lf 1117012018962530456) (lf 15771828248) (lf 303139)) (node (lf 62126769446929) (lf 15503769766) (lf 15435874371) (lf 62126769446929))) (node (node (lf 10403111059) (lf 869299194305052832) (lf 3162371) (lf 10403111059)) (node (lf 120407060603027) (lf 16040714383) (lf 3375457) (lf 120407060603027)) (node (lf 127005875314855) (lf 123709890928797) (lf 14362632278) (lf 127005875314855)) (node (lf 1387137825643986964) (lf 1941613) (lf 14362214486) (lf 1387137825643986964))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c431bc24d04e9 0x18ee15183308c73 0x18f624d85210a05 0x96c31fc44508b9) (w 0x190e18b83328c83 0x1916227842b0645 0x97e12f82650345 0xcda323c42b08b9)) (q (w 0x37c24b849509e6 0x7c404681fc8c93 0xede1db833e8c97 0x1322326c53909e5) (w 0x82424b864f8a72 0x194e0f880db0ca3 0xe743204655811a 0x1966297852c8caf))) (q (q (w 0x1976227865b8a02 0x12a40b5465f8782 0x1986000847f0902 0x412331c41108b5) (w 0x19960898119043e 0x199e199864d092d 0x822334c04b01be 0x133c335c45d085a)) (q (w 0x13e424784910a7a 0x10bc199466d89ee 0x19c60f882088cdf 0xc5c19246738182) (w 0x19de29c85368ceb 0x30419a46798a56 0x19b4199467b862e 0x19f618b80c1074e)))) (q (q (q (w 0x13a233fc08903f9 0x10c2340c4f30a72 0x1352289c4950a26 0x14a426f46838a5e) (w 0x1a1629c84fe89bf 0x1a261e186878a6e 0xc5c1988681064d 0x1a3623a83ca8d17)) (q (w 0xf0a347c5210985 0x14141e1469189fe 0x12fa349c4d90922 0x14bc27546958c9e) (w 0x10fa34cc5010d2f 0x140c34dc48f0a3e 0x1a1634284f28a07 0x14041e2469d877e))) (q (q (w 0x1324103469f891a 0x1a7e34f84ea8d43 0x1412351c6850661 0x1a9e26c86a58a0e) (w 0x1162354c6830981 0x148427646ab888a 0x1abe21584588d5b 0x125435046b18662)) (q (w 0x123428e843e8d43 0xc9c35ac4eb0d67 0x93c22e46b7862e 0x1aee29c84d28d73) (w 0x1af613c869b09ad 0x14dc24a84d304f1 0x1b0632784d28d7f 0x1302361c1e70345))))) (q (q (q (q (w 0x7c40ff46b38d66 0x12e427e84e28d8b 0x852363c19b056e 0xbac35846c982fa) (w 0x122c25d42e785ce 0x98c10942eb8336 0x1ac632383308977 0x52365c52f0981)) (q (w 0x13122f4c58f0bd2 0x68a366c4ef0a0e 0x1aec29b426784ce 0x1afe35f845e8d77) (w 0xcaa367c6a904f5 0x141c277469f8d3e 0x5940b381948da3 0x112e225845c8da7))) (q (q (w 0x66a36ac42f064d 0x3fc1b244b98972 0x1b6632383328daf 0x1b6e24a84f30a6e) (w 0x1b7606580c70029 0x14c236fc6c104e9 0x1484298468f8d1e 0x1b8e34784528dc3)) (q (w 0x1b9622a84010bfd 0x114c103864f0a55 0x9d2373c445049e 0x1ba6095849509a6) (w 0xdbc2f784010be9 0x52375c45308a2 0x3b4376c09b0126 0x172423985f88ddf)))) (q (q (q (w 0x93c36f82068de3 0x1a0e341852c8de7 0x26c07946f584ea 0x1be60bf85968def) (w 0x106c15b84df0a1d 0x14f427c86b089bf 0x1334267848f0922 0x143e1278395040e)) (q (w 0x14f4358c52109ed 0x10b421786b90662 0x1332287c3950a1e 0x81c266c53d0a42) (w 0x146424146b988ba 0x125429b86568df7 0x437d84e08dfb 0x19741de46fb856e))) (q (q (w 0x196e32d84528cbb 0x7c40fd46ff878a 0x1c0e1ca83308e03 0x1c2382c1f1040d) (w 0x122c24441cf839e 0x156c1f785608913 0x1bf4295448b8866 0x14fc35283bc8e0f)) (q (w 0x14aa384c657073a 0x13e2385c44f0c9a 0x1c3e267870d8a0e 0xf0422982710c7d) (w 0x123c27f852b0a7a 0xcc427984f7092a 0x9c61b78445062e 0x1c12388c445089d)))))) (q (q (q (q (q (w 0x23c1924713849e 0x1114229471586e2 0xe7412d86b88e2f 0xce42214719888a) (w 0xf0238ec4670e37 0xa5c2e646a38d46 0x1c8634c83c08e3f 0xbd4391c2910555)) (q (w 0x170a38dc0410e36 0xcc2392c5bf0802 0x1bd42294727862e 0x7f435482748deb) (w 0x125426487048e53 0xc241e2472b8a56 0xf6438d84668e5b 0x1cbe32d83c08e37))) (q (q (w 0x16e2398c6850781 0x1a0c22846f98df2 0x1c3e387820a8d07 0x1142399c40508a1) (w 0x124c24f47358852 0x1cde0f88718893f 0x1ce60ba817f0b72 0x165a39dc30d0785)) (q (w 0x10d421b85a90e72 0x1ce638d84350bf2 0x16c239ec2970655 0xdbc383844f0802) (w 0x111421b817f0b4a 0x16b22d2c4370b6a 0x14c22d2c5a50866 0x10ac19246ad8d5a)))) (q (q (q (w 0x14c4277870788a6 0x130c262848f0922 0x1754117864b0923 0x1cf639e85be8e7f) (w 0x1204254829702d5 0x82c05a800108fe 0x8dc0af801d0e7a 0x10bc18d81fd03fe)) (q (w 0x13b419583250512 0x125424784c90986 0x1cf6046852b0a62 0x120e24284830001) (w 0x1c94242c1750e6d 0x5d4222873d089e 0x1cf60bf873786de 0x192a3a0c4010c65))) (q (q (w 0x90c26182810446 0x1cae298872b091e 0xa0427482430d41 0x11542158223064a) (w 0x2341b7872b089e 0x1a8630e874103e2 0x51c18682970d3d 0x1a840f685530c66)) (q (w 0x171c046836f02ea 0x169439e861d02fe 0x171c39f8433086e 0x169404684330e7a) (w 0x51e1b7817f086e 0x10bc24784ed0649 0x124422981fd0a62 0xc9434087028aa7))))) (q (q (q (q (w 0x10bc19245a5862e 0xfbc2cf469f83fe 0x1cae219859a8d43 0x1ce40a386a18d42) (w 0x154a0a3c48b0e36 0x144239cc08d045e 0xa5c2df451185d6 0x5fc14b859a8e7b)) (q (w 0x2342c8473f8e7a 0x1d0e24984d08e83 0xcaa3a2c17b0345 0x14c424784ed0e82) (w 0x10042cf448f889e 0x10cc24784ed8b36 0x1cfa247c17f088a 0xdbc102848f0866))) (q (q (w 0x1b1604686c4891f 0x16c2249c493098d 0x1cdc263c5ad07de 0x123e245848f0866) (w 0x10b4248c49103f9 0x1ce4117808d0e6f 0x18cc1f7861c8e73 0x17341f785d08e7f)) (q (w 0x1cfc3a3c4730e83 0x7dc39c848f0e93 0x10cc0a3836f0916 0x12de25b819a891f) (w 0x14ac192842b089d 0x138415b474b89d2 0x15c41f7857689c3 0xc8c21584528e9b)))) (q (q (q (w 0x1d3e24684eb0a5a 0x131a3a8c3ef0b35 0x123e219848f086e 0x36a263c4370b69) (w 0x14bc24c47538162 0x2340ff47558982 0x1d6602f81188eaf 0x12623adc42d08b9)) (q (w 0x11fc000475d8d2e 0x1c3c19a447f8902 0x1c3e05c81f10903 0x36a138c39504e1) (w 0x82a3afc3250eba 0x1d8624a84c90162 0x1b943b1c4330bf5 0x13cc19a46e58a5a))) (q (q (w 0x125619284e9092a 0x168a2c9c17f0b25 0x148424d476582fe 0x1c0a3b3c4d70937) (w 0x1c0a398c3950e62 0x17fc3198703862e 0x1dae0f8820a8ed3 0x37a3b6c3970c05)) (q (w 0x1bd23b3c27b0ece 0x13fa37ac445049e 0x1d861c583c30ec2 0x90c3b7c6df0e09) (w 0x5240f8876108de 0x1c642fc86f1045e 0x16e40f885f50612 0x16a40a3859702fe))))))) (q (q (q (q (q (q (w 0x123c24583d902ea 0xfbc2df4147886e 0x1c660318074891f 0x114a3b0c3970785) (w 0x14b43b8c1fd085a 0x9d23b9c48d0982 0x8bc3b7477589aa 0x1dde280872c8edf)) (q (w 0x1a141e1448d891a 0x523bdc3370ef3 0x164c2db401f803e 0x51e21a81468b27) (w 0x1dc629984c50ee1 0x1cc03b80650625 0x1a9c1e2477d829a 0x1dfe184877a8d4f))) (q (q (w 0x170c38183090ef1 0xc4a3bcc3950b72 0xc4e03b807305b6 0x1e062ff850f0b85) (w 0x5d4287813f0ef1 0x15c03b450f853e 0x9e40ec81df0a9a 0x5342a64779827e)) (q (w 0x9e411681df0ada 0x134c3bc812b0de6 0x93c38984c90a72 0xbbc28785bb03e2) (w 0x10414882ab05f2 0xbe60ba829f0f02 0x1c12287c25b0cf9 0x13e433d454d849a)))) (q (q (q (w 0xa7c2a684cf0a0e 0x124233ec6030b8e 0x17e2379c239011e 0x1cfa242c435090a) (w 0x10cc3a44779888a 0x15c37685428e93 0x4f405380f101da 0x83c11c84ed0256)) (q (w 0x1344375844f0782 0x14e426e852b09fe 0x195c12d85370a82 0xa440b38175073a) (w 0x110421a84330082 0x1de41b7874903e2 0x4fc3ba44d18866 0x114c296852f049a))) (q (q (w 0xdbc3bc84d1045e 0x12162198147090a 0x1346117813f0e5d 0x140429bc3090779) (w 0x170c227852d0a5e 0x11141b7839d0e4a 0x10cc24285b90b8e 0x7c08b4485886a)) (q (w 0x9ac110821d0102 0x1bb407680ef029e 0xd9c1b783770ad6 0x8e4099872e803f) (w 0x15ac13e86ee822f 0x1c7c191421d8b92 0x14bc29f84eb0c8e 0xf0428285010a0e))))) (q (q (q (q (w 0x1bb4076812b029e 0x45c10e874d0486 0xa44109801f09a2 0x111422084350866) (w 0x13b4385401f873a 0x16642cb833706de 0xe7400f80a7019a 0x111421a8433053e)) (q (w 0x1004227401f8b46 0x5fc0c1801e843b 0x51c0208167090a 0x106c0b18510803f) (w 0x7e417281c90862 0xfd40d784270452 0x114c1de84590c7e 0x13fc29e8517089e))) (q (q (w 0x14e429085070a56 0x169427984f709f2 0xdbc22283170e06 0x1a141de4163872a) (w 0xcc20fcc3970cf6 0x4fc351426b8d62 0x7e42c9427d872e 0xc5c13e85d10612)) (q (w 0xdbc00f8473053e 0x4fc24686e483f3 0x7e42ff85cb045e 0x7e61b7801f08e6) (w 0x1c9a13ec21f0481 0xef427f853909e6 0x106e21a85c885cb 0x109e0fc801f08e6)))) (q (q (q (w 0x5d4126813f0edd 0x10d437c4427884e 0x16e20fcc1f9084e 0x141c26c86370426) (w 0x119409f83c30a0a 0x1b7a213c38b067a 0xd04053820d027e 0xd440ba846f0486)) (q (w 0x3341a04441845e 0x109c22085b9090b 0x8bc1a885f50612 0xd04066848e884f) (w 0x1212220c3510866 0x11042e1448586a2 0x132437480f28883 0x1b74106818700aa))) (q (q (w 0xd0412181cd014e 0x7c4248808308de 0x59c0ba84850882 0x11061b7822f06a2) (w 0x141428384cf0a99 0x20c076812b0782 0x8bc0ba81f10922 0xf02242c38b06de)) (q (w 0x84c39e448d827e 0x114c21583230866 0x141c297853309d6 0x121424685050a02) (w 0x11041c5833d08ca 0xd44020829106de 0x109c3784441845e 0x10cc2e6442788ae)))))) (q (q (q (q (q (w 0x1104232c5d107de 0x11cc0fc8435084e 0x7e0a383d9003e 0x16c421983ef0b59) (w 0x7c213c43703f3 0x11061f785fa803f 0xbe42d544858bfe 0x59c0c3829f04e2)) (q (w 0x19f42da42718082 0x172a138c17504e2 0x9c42d385d502c6 0xbe42fc4271853e) (w 0x61c13885a90b92 0x45a138c04102ce 0xbe6222811786ee 0x17ac2fc856b072a))) (q (q (w 0x1c0c220448f8b52 0x14b429784f50ed2 0xdbc14f844508a6 0x8ec24784918e7e) (w 0x514397448f8446 0x152c1ca844506ee 0x12442f585f90ad6 0x6d40d9819900ae)) (q (w 0x88c24781a3047a 0x8841364145858a 0x1bb40a781150506 0x11141bb865c8333) (w 0x15ac1ca83090802 0x17ac2f785f90bea 0x16940848730836b 0x8e42d585b5062e)))) (q (q (q (w 0x58c2b6410986de 0x124408485670af6 0x9c40a28199036a 0xb0c17a838508ce) (w 0x10cc1a882ab0572 0x61c21b84350886 0xa4414f83d702ce 0x51c1dd83d90082)) (q (w 0x58c2c84109803e 0xd4414f83d70b32 0x119c2cb81458b46 0x10dc1a882ab05ea) (w 0xa440bf84350886 0x7c0a383d90082 0x61e17a82aa82c7 0x5120ccc4350b2d))) (q (q (w 0x11a40cc8443086e 0x58c084817b039a 0x7e1ec8147003e 0x1844084c3590885) (w 0x1c740c38466828b 0x51602081450522 0x7f20a3c3170e1d 0x132c2a641638d2a)) (q (w 0x17e20c3c4c10a5e 0xd341a98603028e 0x171c263829f0886 0x1c6c0ba85650c22) (w 0x1d941ec801f028a 0x10ac19341458e36 0x141c29884ef08a2 0xa5c26184c50a42))))) (q (q (q (q (w 0x17e4200808d0c96 0x171c21984350c3a 0x8bc31985a302fe 0x7c30884770baa) (w 0x5d40c34147828a 0x180c18b8480830f 0x3b402a80a70dba 0x23c2bd815101e6)) (q (w 0x7c40c381fd0106 0x17e42d1817f0b8e 0x51c2b28359086a 0xa7c0b38175045e) (w 0x184423b85d50522 0x51e2638145003e 0x18120c3c37b0de5 0x18340ccc43307de))) (q (q (w 0x5140a38471036b 0x95422e4145803e 0x1ab42294147874e 0x8e4047837b0cea) (w 0x9b61bd8324839b 0x3de07b80f90d8d 0xa0c0e581b303dd 0xec423540f9850a)) (q (w 0x1a0419241b384c6 0x8f40d141ef8c86 0x10410a42718476 0xbdc21242ab807e) (w 0x105c20c86c68573 0xc5c1518494882f 0x12061d386408833 0xa14143826104e1)))) (q (q (q (w 0x12462008450891f 0x86078802101d9 0x125622986e10a3d 0x68a260c64d0a35) (w 0x98c10844c384ba 0x13261a38340898f 0xf7a0d9c4750365 0x122400044d18072)) (q (w 0x43c02d80f68913 0x170a02dc12f021a 0x9a413340f78182 0x9a60e8821084cf) (w 0x136a26cc3b10681 0x150413b84db89ba 0x13ae047826c84ef 0x9aa0f7c31703dd))) (q (q (w 0x51a135c53d074e 0x9de12a844504ee 0x51a253c4dd094d 0xf40e74147888a) (w 0x73e1fe8422807b 0xa6a148c2910559 0xa3c14e429b851e 0x6260b38188851f)) (q (w 0x102a14ec3fd0849 0xfec20642ad87f6 0x5960b2817287f7 0x101a0b9c3fd0571) (w 0x5840bc42b987ea 0x5ae0af816a82c3 0x105a0bcc3a305cd 0x57c33042e787ee)))))))) (q (q (q (q (q (q (q (w 0x6243800082bf 0x66a203c4b30335 0x138c15b419b896a 0xade27282b68817) (w 0x10c2176c4e705d9 0x14e4176440d8a2a 0x1036297840c85db 0x129220bc5070939)) (q (w 0x137425144238a0e 0x10c629384ac884b 0x66a203c527080d 0x1464255419b8a52) (w 0x627e8000890f 0x52205c4fd0815 0xb0400a449d8bc2 0xaee15d80148583))) (q (q (w 0x52163c2c70029 0x177400a44a38b2a 0x12ae2f28014894b 0x52256c5d70029) (w 0x152400a44b38bb2 0x4e00982ca802b 0xb2a004c0090595 0x161c24e400f801e)) (q (w 0x12762be84a28597 0x12aa251c5850949 0x15fc25644a58b16 0x12b62c084b28957) (w 0x17a200ac5450029 0x18b4004800f0026 0x93406082088967 0x13760bf83de896b)))) (q (q (q (w 0x1504271c7430411 0x7c412d848109cb 0x99c10944818182 0x95412685c684cf) (w 0x16fc1f685c289cf 0x7c40b1867287db 0x5fc1ee4163849a 0x13be132828489db)) (q (w 0x130a279c6cf03f5 0xa1c14181e503d6 0x13d60a4872c8987 0x13de18d83190df5) (w 0x7f227cc75d0655 0x13f636586970daa 0x68a282c7370aa5 0x112a283c1eb03ca))) (q (q (w 0xc1c15b444b871e 0x141c2a84305860a 0xcaa183c58f0c5a 0x191c192401d803a) (w 0x140427f86970cee 0x10bc10445118782 0x125c34b864f064a 0x145605880db0932)) (q (w 0x37a28bc06300e5 0x2c41044519815e 0x1d0c33b866a8a3f 0xf12290c50909fe) (w 0xfe4228452786de 0x111424843f987ea 0x112422945298bde 0x6fc0e0845a8a5b))))) (q (q (q (q (w 0x4c00784a28a5f 0xb4432245398012 0x143415c42cf859e 0x135c13a453d8816) (w 0x133432b449b8936 0x150e341827489af 0xe3e1cc838f0815 0x18ba2a2c36f0781)) (q (w 0x8222a4c3fd08ce 0x73a2a5c4d30c9e 0x19408c41cf83aa 0x1596343863e8aa7) (w 0x8222b3c5030789 0x15fe058857d849a 0x115c1ed814507b9 0x114611784508b03))) (q (q (w 0xe1a03fc07f0209 0x1242082c389057a 0xe2629d83878cb2 0x3b229fc53f08bd) (w 0xdc2684587819a 0x13fc3268332806f 0x1646215833289a3 0xbe2268c4d10781)) (q (w 0xdc428842f9873a 0x190a2cac08f0b27 0x3341a145998c9a 0xd0417a82908b4b) (w 0x14424e45a78686 0x16ae1cb8642893b 0x3ca2dac0c10c85 0x167a01ac0ed006a)))) (q (q (q (w 0x3042cc45c787e6 0xf6c00f83dc8b33 0x1044386853e803f 0x4fc3b0453f8c76) (w 0x9a60ea82688baf 0xcda0c2c18507bd 0x5e417645d98546 0x19dc32684130542)) (q (w 0x110c21a835c82f3 0x1776068834285db 0xc8a260c4c1087d 0x7c40fe45e18d6a) (w 0x13e627c80da8bcb 0x176a2fdc0550ded 0x176e21985e307de 0x36a308c08901b5))) (q (q (w 0x1cd422d46378292 0x135429d852b04e6 0x7c4117840d0a26 0x93c222828d0516) (w 0x103636681fc851b 0x1342289c13d0e75 0x19ea31dc3970266 0x191621f851b0c9a)) (q (w 0x176c2f383f30bc5 0x195e26083308bb7 0x11b2034c0690cc9 0x23c0fe465d8766) (w 0x1996291843e8cc3 0x19ae05882430411 0xd0a271c4e309f5 0x147a17ac34105ea)))))) (q (q (q (q (q (w 0xa9c1db44fb83e2 0xbb623982ec8a3f 0x152e117854b04e9 0x19f61ac84770885) (w 0xf3227dc25b09f5 0xfc1a0468182ae 0x4fc13c4683867e 0x108c2674685849a)) (q (w 0x1a1e15483de8847 0x73e23381cf08d5 0x1a5621f86fd0a35 0x49e09384230411) (w 0x12c06f84170cc9 0x199609b82748847 0x1d4a1fdc1b907f5 0xeb41b241418282))) (q (q (w 0x8c6118873286cb 0x1a8e0f8824f0411 0xcfa22fc68908bd 0x29c2be46898522) (w 0x1ac60bf82148afb 0x85a35ac22f04e9 0xe42d246cd84c6 0x3fe07f80808b4b)) (q (w 0xa72367c66f0415 0x78c36146d58396 0x1c5409987208d87 0xd8415b437186e2) (w 0x24424446dd85a6 0xdbc3a746e1810e 0xfac1f986208dcb 0x2e433782088dd3)))) (q (q (q (w 0x1842375c64d0c9e 0x4f41e14611825a 0xd6c07646ed8616 0x7ec0d684548ddf) (w 0x1bc632c86cb046e 0x6860ce81a10481 0x304267870d0c85 0x10cc2c146f38ce6)) (q (w 0xc5c1b784d08b07 0x84237cc397027e 0x126c06d46fb82fe 0x34606886c88937) (w 0xcca0c1c18307b9 0x169407846af8d5e 0x5b60b681928d93 0x1166222839508b1))) (q (q (w 0x82a37ec36f0ce9 0xbdc391470b8182 0xfbc2c4470f87ba 0x1acc0fd45838b06) (w 0x1c6e17883d08d67 0xf2a38ec34d0885 0xfcc2c6471f8762 0xfea2c1c5890b06)) (q (w 0xfd436e42e385c6 0x2e00585a687f7 0xb3a0bcc3a302f1 0xe5429f42cf86f2) (w 0x5e618181788747 0xc0e327864d0d9d 0x10bc22986ad04d9 0x185c29c426d885a))))) (q (q (q (q (w 0x2b605683328a73 0x14fe027817d0329 0x16261aa815d01e5 0x18a22c6c39d0ed9) (w 0x18622d3c62d07e6 0x153a356c3f307e2 0x1b62367c3090616 0x1b7606083a704b6)) (q (w 0x10fa38dc71b0795 0x160c02d4495892a 0xb9e2c182e680b7 0x13da23fc58308fd) (w 0x160c24444f78b06 0x120e2c184828913 0x12e2000c5830001 0x160c17544b98b06))) (q (q (w 0x12de2c184b685d7 0x66a203c583080d 0x160c363419b8b06 0x160e2c186e08d8f) (w 0x1c5a332c2550cc9 0xd2c30046e1845e 0xd5c2ac47218ac6 0x17a21a4c7210692)) (q (w 0x5822acc0930136 0x18fa258c0010962 0x1ac2390c255073a 0x2343944725819a) (w 0x1cbe18486308e4f 0x1c842a084db04e9 0x12b2390c13f04aa 0x182c0098009001e)))) (q (q (q (w 0x1cce24482b6895b 0x8e0cb80230325 0x1cd60e6842d030d 0x6de0dc81b70231) (w 0x57a0dcc1670e89 0x6e0fd81fd0036 0x144283806100e5 0x1a1e0c0868682bf)) (q (w 0x93410486c10c71 0x198611686608c73 0x1232360c2950e65 0x2e4104448d86de) (w 0x2cc199473783e2 0x1704131862f074e 0x13a43a1864d0e6e 0x1a7a39dc24309e2))) (q (q (w 0x149428e84930d2e 0xe601c87228d3f 0xf6a39ec7430ce5 0x1d161fe83dd0082) (w 0x15223a4c0cd0429 0xee616482c50772 0x3ca2a4c3e90c51 0xee23a7c0f100fa)) (q (w 0x12b42fe83170746 0xd5c1ac83510be6 0x90c16482c5057e 0x198e22286628773) (w 0x116c31f83a105cd 0xe8609a80de85cf 0x1b1a3aec08d01b9 0x11a43174761880a))))))) (q (q (q (q (q (q (w 0x1da623984688ecb 0x3ca2c4c09f0b11 0x11dc38e476d813e 0x7c391860b0e3b) (w 0xb141fe83db0e8a 0x1b722a4c5490c3e 0xc0a36ec64d0cee 0x15242d347458172)) (q (w 0x1dd605c83368edf 0x12b633e801f0959 0xcca3bcc09b01d1 0x32439140bb8176) (w 0x8bc1c384ca8f03 0x18a422285af0e0a 0x13b21c3c617086e 0x4fc35e478387fa))) (q (q (w 0x19dc3ad82068d7b 0x81e292851b0e86 0x25c165475b887e 0x8cc10185750142) (w 0x11bc12182730446 0x1dbc2e781d907fa 0x25e2ce818b0302 0x81c13c811b0419)) (q (w 0x5d404b862f049e 0x136c3b785cf03b2 0xff41ee85250e86 0x7641178272812f) (w 0x28626d876f0b9e 0x90c127846f0c5d 0x2842d7418b87fa 0x62c21f80970a4a)))) (q (q (q (w 0xe1a04bc76f0b9e 0xf7431781750866 0x62c04b862d0b02 0x25e3b785cf07fa) (w 0x25c050c7830b81 0x1041ee40978b3a 0x93435e404187fa 0x25c0ec83b10c16)) (q (w 0x1d6a0c5c76f0b9e 0x173c0c5862f049e 0x5d404b838b0ede 0x1ae20c5c3fd07ba) (w 0x10dc2d7844503e2 0x62c3168145049e 0x173c1fe83dd02ea 0x28404b838b0ede))) (q (q (w 0x167416280410e46 0x1041fe83da8083 0x25e1f4861e8083 0x9ca020c6290082) (w 0xdbc39c40a18d52 0x80e36f87368317 0xff4121824f0ec9 0x18bc0958730840f)) (q (w 0xc5c1518769050a 0x17cc2fe83b906de 0xd5c1a8861f0c16 0xb1415f84ad0cfa) (w 0xff402086290592 0x19ac14042338886 0x14143a582230c9e 0x17cc200808d06de))))) (q (q (q (q (w 0x10cc21a81f10c2e 0x10431484370b5e 0xa12140c2330abe 0x15d419381570e76) (w 0x185c39a808d052e 0xc5c21b84330b5e 0xd4c1a685f30bfa 0x8cc2af82810c16)) (q (w 0xb92020c4430082 0xe8c31784670716 0xc5c184861f0546 0x17cc2fe801f06de) (w 0xd641ab83510c16 0x8ce22183fd0c52 0x10d42d7818b0be5 0x81c119855f086e))) (q (q (w 0x132a140c0410b9e 0x23439b829709fa 0x10cc2d78617045e 0xd342f985fd086e) (w 0x157c140860b06a6 0x173c10384430466 0xf8c30f40418082 0x185c2ce8783040f)) (q (w 0x1042e086290866 0xff400f80968083 0x8bc39040978c52 0x82403d801a8467) (w 0x12440bb81f103fa 0x111411787130462 0x19642a084930e86 0x1ee12786630a76)))) (q (q (q (w 0xf742e081750e25 0x1d0c10383fd0f06 0x18bc22284910a6a 0x10dc2d7822f08e2) (w 0x182c31485490b9e 0x1062ce8041012e 0x10602084330c2d 0x116a04bc3970a89)) (q (w 0x5de20884450712 0x81e18483950779 0x1392118c08d09f9 0x23428242818cde) (w 0xb161ca8774857f 0xc12164c22f0cc9 0xb2e1e083c306d2 0x1ada172c6770c81))) (q (q (w 0x52435a43538526 0x5840cd84ae86af 0x94c12484b886b3 0x10602085a68493) (w 0x12d21c3c0550ef1 0x19341cb80c10cde 0xe8e0ba83de8713 0x3721dcc24f08b5)) (q (w 0xc5c19383350562 0xa6415087328563 0x9840b381a28783 0x104109821504ba) (w 0xde41b684e082cf 0x91c12884b687fb 0xa5415283c08823 0xcd405f85828783)))))) (q (q (q (q (q (w 0xc5c14a83c1056e 0x1ac08c4295810e 0xa9405f833480d7 0x97e020825e817f) (w 0x9c20d1c0410345 0x10424742718082 0x99e02082668783 0x130a004c0410011)) (q (w 0x10428344678082 0x3e020800e891f 0x1b0a009c0410025 0x1040af44ad8082) (w 0x10602081b882bf 0x97a0dcc4750c19 0x12be141828703ce 0x12d612f84ad0509))) (q (q (w 0x9ca261c22f08a9 0x13860fd801b034e 0x1396112822b0971 0x16c227ec2a50669) (w 0x13f2282c561011a 0x15c07944fd8186 0x8ec11e84b48a0f 0x37a11dc475095e)) (q (w 0x55c11d4045808a 0x6e043801a8477 0x58225ac25d0345 0x98425a41618386) (w 0x12d614c86c084c3 0x13b229dc41508b5 0x9ca2a4c4dd02e6 0x120c1fe452f8a5e)))) (q (q (q (w 0xc9c19180870122 0x8c0b28192864f 0x6ae0d5816a87fb 0xf722afc70f07bd) (w 0xb8c014457582e6 0xe5c307402987aa 0x167601c81968b07 0x12ca135c26b028d)) (q (w 0x143c2e245a786fa 0xc3c18884b28b5f 0x16ae06085aa8b83 0xac22e7c13909a1) (w 0x30437c42b18e1a 0x12e02585508be7 0x16022fec15304fd 0x100c3b0460b883e))) (q (q (w 0x157c00181648807 0x6c60ca81970362 0x185e1be83810025 0x116a2e7c3970b9d) (w 0xb425841c7838e 0x169e1c085a68c3f 0xece1d683b30965 0x14ba2b7c37b0add)) (q (w 0x11c06e425384a6 0xf8620783e08a5f 0x1c8a314c42908a1 0x124c270462d883a) (w 0x5fc2af44e189b6 0x18be26e803f0abf 0x130a246c3970919 0x130e1bd86610d1e))))) (q (q (q (q (w 0xc9a335c50f0c65 0x1a5c3868295017e 0x132c26783a5073e 0x58c12686730de6) (w 0x2fe2f3822f062e 0xef20b1c4830821 0x154214ac3250d32 0x47439e4327826a)) (q (w 0xc940f7875f09e2 0x6c208ec08d062e 0x10cc0bf855f006e 0x4dc1268654806f) (w 0xe7e13884ae8363 0xa1e0a78271050d 0xa121cfc14f073d 0xe7e1cf826503c6))) (q (q (w 0x156a0b2c02302c9 0xe7a32ac6050cfa 0xa7c1f0439f829e 0x19be1b8857887c3) (w 0x19ce0a581df04f1 0x19ca271c4e30c85 0x190e186814b0d26 0x175a347c1dd04f5)) (q (w 0x1d0c35145d789fe 0xa2614484b48d27 0x3041d3825b09c5 0x105436344b583e2) (w 0x186c1f7863089c7 0x1b4c25681968d33 0x1af620f83dc8d53 0x16d20f7c0f703dd)))) (q (q (q (w 0x16a2c6c32f0b1a 0x60a02dc10f00ba 0x15d41ef405d8396 0x1b140d5864a821f) (w 0x174210859c8307 0x13742a484ed02fe 0x68c02086bc80bb 0x6ae0ba83e08083)) (q (w 0x1d620e5c1db09c9 0x2840fe41db8136 0xd12050c1f1049e 0xa2c27b4549876a) (w 0x13de1ce85128517 0x57a136c37b04d9 0xfd4201415f800e 0x6c605881b08807))) (q (q (w 0x173a0afc15902bd 0x4dc2b145758166 0xc3435386728b3b 0x23c2b8414b8296) (w 0x105435f430d8b5a 0x16b60a58550882b 0x1892260c4c10b69 0x12e21f2c61d07ca)) (q (w 0x8941158249082a 0x18f406d42498396 0x123e2478074882b 0x72e13a81cb04f1) (w 0x16d611382350971 0x7f22e7c2d5051d 0xf84357463d83e6 0x1a9e3268677066e))))))))) (q (q (q (q (q (q (q (q (w 0xb1418181ab0d5d 0x8040d3827a8357 0x19dc0d5422b8456 0x6ae1ca80b90c9a) (w 0xb1612681370405 0x2dc02382a50c91 0x1abe36b80128607 0x2ea35ec31d0665)) (q (w 0xc541e440bb863e 0x36c3aa85e48d7f 0xe2632783888d83 0x1b6203ec07d0145) (w 0x96c060866d0502 0xa061f985d08147 0x122604580850911 0x170a336c3f10b99))) (q (q (w 0xfcc31946c387e6 0x1b4e1f985768d8b 0x1aa6354825d0421 0x2b2051c3a70145) (w 0x95432140ad863e 0xe161b18384863f 0x189a321c3f30c4d 0x1856219861507de)) (q (w 0x185630a86430c55 0xcfa24ac36f0929 0x1a6c2984643868e 0x14d426d86648a63) (w 0x114234dc451045e 0x18a422d46d987fe 0x12fc24986770a6a 0x11140f881fd0142)))) (q (q (q (w 0x18a61f785f48143 0x1b7e0a386790a51 0xac620b86d10561 0x1036047840d09d5) (w 0x34a275c3e90c45 0xa9c1ed40d38006 0xf8419846f3883a 0x5c06d43318d56)) (q (w 0x64145401781be 0x38419583250056 0x1bec2cb428b81b6 0x17e4221858108c6) (w 0xd4421b803687c3 0x165a01bc59707c2 0x7c134817309ba 0x17aa134c03708ae))) (q (q (w 0x8bc36f85970e4a 0x17b433e84330b92 0xdc21b85a904d2 0xfa42f840378bea) (w 0x1dfa01bc5f5006e 0xfbc2f742698546 0x55c13882828547 0x10b436c83d487c3)) (q (w 0x8bc10081fd02d2 0x16a611786b28b2f 0x12941f784330b09 0x163c008800d000e) (w 0xf3e1a783ce8b0b 0x16162c283f30b15 0xf3e23a83b1079d 0x163a2c5c3f30bd1))))) (q (q (q (q (w 0x128a359c3f30866 0x1c00886b307de 0xec42644007801a 0x460f8854a801b) (w 0xf7c1ed81d10539 0xfbc219853883a3 0x1c16382bb0582 0xeac34140078b16)) (q (w 0xb060ae868c8577 0x18d2163c42b0669 0x32425543358146 0x8e420644a3818a) (w 0xf12255c317081b 0xbcc03944c986e6 0x152e0a9853980f2 0x2e4380875501bd))) (q (q (w 0x7960f282708b17 0x1a361c983010ef5 0x5c05682570961 0xcfa00bc6eb0e8a) (w 0x1462056c3db05f6 0x1140f042fb808e 0x66c00084bd016e 0x9ec13a81bf0972)) (q (w 0x44c13e8118808b 0x66e1d58340816f 0x147424986590b2d 0xb3c2b341bf8a4a) (w 0xe0403441e186de 0x75c0384069857a 0x190433c821c83af 0x3e4234421d888a)))) (q (q (q (w 0x9f615485dc81f3 0xb3e18b836f0ae9 0x11a61b7865b0779 0xa1e0a784ef050d) (w 0x119a1fec19d07f9 0xf120f2c3c103ca 0xfcc2d84467882a 0x75e17f81d68973)) (q (w 0x11e02480470905 0xb54147c439051d 0xbbc1db42ff865a 0xe6418083bc85df) (w 0xede15483428603 0x16ca067c0cf0429 0x74c03844bd8972 0xce619c846e89df))) (q (q (w 0x1a20eac1d50539 0x1a60a880050136 0x9601282df0535 0x58a14dc6290bdd) (w 0x101a0b1c0a9015e 0x1292123c251048e 0xaa40c24007800e 0x61c047826c830b)) (q (w 0x15dc25585fe830f 0x171c2d0426d8bea 0x99c0b7853e853b 0xba41b084de85bf) (w 0x117422d81c10852 0x19dc29284db04e6 0x114416983f90a36 0x19641178717088a)))))) (q (q (q (q (q (w 0x161412f41c18a3a 0x8240b0820a85a7 0x1ac4148834282c3 0x724355429181a2) (w 0xd0e06684a28393 0x76a0afc19f02bd 0x5741e741db829a 0x1ee146807a86c3)) (q (w 0x1b22056c2a70159 0x8e40c3428d8192 0xf3e150868c830f 0x5b202dc12f00b5) (w 0x1bec12e8261095a 0xf92097c58502fe 0x4bc131816d8876 0x10fc1a981be825f))) (q (q (w 0xb8c0db80b6837f 0xe2c2cc851a816f 0x1a7c21f425d887e 0x1b4c1ea808f02d2) (w 0x12e41b3838105c2 0x157a171c6ad0876 0x1b4a155c4dd0556 0x97c2354353881a)) (q (w 0x17440dcc1b907cb 0xf540b4816f0b52 0x14140a880b68947 0x6e42e881bf0106) (w 0x16141dd84a30812 0x1b0c0f8835305c6 0x1ba421d84b90556 0xc5c21e829d0d5a)))) (q (q (q (w 0x1a0205bc3f3065e 0x5441af41b988ea 0x6a0dfc3cd078e 0x69411f84b903e2) (w 0x464111821f0082 0x10f414e85850226 0x176c37486ad07a6 0x158200dc0830d86)) (q (w 0x5442a780f70846 0x13f400d812b02aa 0x149428d84930c9a 0x1b0c18b843f0d6e) (w 0xdec2f0401b87e6 0x9416e801b0da6 0xc5c19080b70526 0x10f414e86e90556))) (q (q (w 0x10ec25c401b865e 0x2de35681870083 0xaac361825d0035 0x1ba421e829d065e) (w 0x137414f86568037 0x3dc26086c281ef 0x10f418b829d0dd2 0x6fc0aa831481ef)) (q (w 0xdf410c84630796 0xbdc16f800f06be 0x5fc276855f007e 0xa7c322411389ba) (w 0x2dc36981130d86 0x1ba400d80f70716 0xc842c2829d0d5a 0x1a0d2c43d065e))))) (q (q (q (q (w 0x7c402040098012 0xf7c0ba870b0d5a 0x1d0c08986c3034a 0x10fc05b85250da6) (w 0x1ba400d80f70716 0xcbc2c2829d0d5a 0x1b0a00dc43d0642 0xa74197855f0a1e)) (q (w 0xcc2020c6e9087a 0x19dc0208181074e 0x1b1421f851b0c9a 0xc5c21e829d0dd2) (w 0x1aec332401b8036 0x8e433f4041828e 0x3de1d88682816f 0x44e18783af0791))) (q (q (w 0x141a0a3c1f10af9 0x7c439441a582b6 0x3e613180f8837f 0x140438182b3077d) (w 0xe5427486970c9a 0xad434e87028433 0xc5c10c8323055e 0xc6c1444219872a)) (q (w 0x87e19583250632 0x8fe1a780c709b1 0x132212ec17f0d51 0xe4c1c682b7060a) (w 0x4f41e242898596 0xabe16c83d48557 0x113a165c0bd0001 0xb461b983bd05a2)))) (q (q (q (w 0x11d411d81e501f1 0x796126867281f3 0x12f216cc0b50a5d 0xb0c0e741f983f2) (w 0xb8e21d81f885bf 0xba4363853b0a79 0xeda182c63f08b6 0x10ac31d43198196)) (q (w 0x16e41bb81170182 0x45e01b856b072e 0x8e438a842b0dfd 0xdbc1e285010d2e) (w 0xb7e1da82de8647 0x13ea192c39d0a21 0x1334320433189ae 0x96c338435389f6))) (q (q (w 0xdec37143a7814e 0xe6c14543b58472 0x2341b7854503c2 0x1a5c292849f0272) (w 0x148c352851d0cb2 0x6b60d6820083c3 0x168a097c12f0b45 0x4be097816d0df6)) (q (w 0x11aa0b6c42d08a1 0x111434d428b875a 0xcec23184428737 0x1ac417b862f03aa) (w 0x5fc10884dd07ba 0x16fc1f785c283ab 0xf420eac1d50866 0x10cc3a842118622))))))) (q (q (q (q (q (q (w 0x7f21dec1d5076f 0x55c07c416d82da 0x7541de859e81f3 0x106117804083ab) (w 0x1cfa1dec2f90ad9 0xe1408843bf8866 0xe161c686bc8223 0xe360bd81e30325)) (q (w 0x13fc24f864d002d 0x5e05c85db0a12 0x5c1e183090ba1 0x7541eb83970606) (w 0xa2402240178272 0xfe413d81a705d6 0x105c35284d303f6 0x133c32786cb0cb2))) (q (q (w 0x22c04281490996 0xfec2294045845e 0xfe416382eb08a2 0x69c1c986590c9a) (w 0x1d9c3248499092e 0xb401880df0b16 0x914022820b0962 0x176c11782030496)) (q (w 0x2140f881490172 0xf5c0ea80170116 0x18dc1c484968063 0x5c01881d50172) (w 0xc612681d4802f 0x109a022c3890bad 0x70c30f4017802e 0x3541768016834f)))) (q (q (q (w 0x5e19783bb077e 0xfbc1ae839f0619 0x1a5c15186fd0776 0x10d419785850a02) (w 0x10dc23984430866 0x12bc09580968387 0x15c204bc55504e2 0x61c04b839f07de)) (q (w 0xe7c08b409788e6 0x16140e180970aae 0x11cc3058433086a 0x7ba04bc43703f2) (w 0xe7c1b78577011e 0x25c2b083970bea 0x11cc21b843503f2 0x25e0ea8585040a))) (q (q (w 0xcda08bc4350be9 0xee2061c0c3054a 0x5d433b83dd081e 0x111438b86e70a56) (w 0x11618480448387 0x10d408b84330545 0x25c28783be83df 0x11020fdc1ef03aa)) (q (w 0x17fa0fdc1fb0866 0x17fa04bc1fb012e 0x7ec04b83bf0a1e 0x7ba04bc1ef03aa) (w 0x18320fdc1d50a1e 0x19541f785610cfa 0x19aa04bc0970866 0x15840ea810908e2))))) (q (q (q (q (w 0x80e30685ff03de 0x80a122c4330c09 0x70c1df41998332 0x7540f8844308e2) (w 0xfbc10141c3845e 0xefc25a81d48407 0x92e3b181ef03f2 0x11c408484330ab5)) (q (w 0x10dc0cc82030496 0x66621984848213 0x10cc0ea85f30e81 0x4240f780970332) (w 0x4261b781ee812f 0x13ca002c00501a5 0x9c079812b045e 0x8c0ca81d902d2))) (q (q (w 0x514063800700aa 0x1604230833f0682 0x110c0ea81f1077e 0xff2011c68706a2) (w 0x34e0b986d507b2 0xee421482e909bd 0xfe4228827304a6 0x1d0c32c84d30a82)) (q (w 0x1c4c35c84cb0c9e 0xdb406983dd02ea 0x8bc0e1844506f2 0x176c1eb81d108fa) (w 0x10cc0fc81f104de 0x75412784570886 0x122c1a880ad0046 0x25c0f7843703f2)))) (q (q (q (w 0x1d1c06981d08047 0x10cc2218437003e 0x122c1a880ad0046 0x8c232401f812e) (w 0x2b61f7860c8047 0x7c011871d0caa 0x1a00fc0970866 0x107432e40238196)) (q (w 0x34e00f859e812f 0x34a011c0230681 0xd0200fc01f076e 0x22011c023018e) (w 0x185c1be8009801e 0x4c004400f8702 0x4e0aa82108013 0x1812069c41308bd))) (q (q (w 0x28c1df40ad815a 0x5ce34b821e828b 0x1ca20cac22506b1 0x105c3a941c3844a) (w 0x7540f880b7098a 0x7c0a184270112 0x22405880dc83a3 0x7c405b84c5082e)) (q (w 0x7be00f81d5084e 0x2c410581a70ce1 0x1034195831b0032 0x2242ed83d706f6) (w 0x131436884bf0c9e 0x75421381f1016e 0x5042e44019803e 0x642f685eb0e3a)))))) (q (q (q (q (q (w 0x131420b808903de 0x109c0f881d1016e 0x6621a801f03aa 0x4e405bc4150a4d) (w 0x109c00f8309011a 0x174400f81d50162 0x106c213801f0316 0x7c42bf801e8283)) (q (w 0x134c32781d5084e 0xc4213801f06ae 0x5941c640318282 0x5060ce817b03c6) (w 0x7c2138331077d 0x2c405b416583aa 0x186425783090256 0x2342cd814104e2))) (q (q (w 0x109c0fb85ef0ae2 0x161400f843503aa 0x12ba05bc16508e6 0x4e427c414188e6) (w 0x2341b782970162 0x2dc00f81d5084e 0x10cc05b84350c52 0x2b2018c0190062)) (q (w 0x17b205bc4330e3a 0x4dc3934165886a 0x69e127822f03e2 0x150c29a80d70d25) (w 0x17d420080a10a52 0x8bc12781a70bde 0x7c0ea84450e82 0xa6a06bc0b7084e)))) (q (q (q (w 0x4ac3a0822f0e4e 0x3c23583cb0486 0xefc23883b10a3e 0x75421381f101ae) (w 0x2dc3a6834d003e 0xc421980ad086a 0x6621984850032 0x5c0d583950d21)) (q (w 0xc2400c801f03aa 0x23421a85ee8063 0x6405c84270d82 0x512056c1d5003e) (w 0x8e42e685710476 0x10cc30280ad045e 0x16140ea80310e56 0xc600c83ef084e))) (q (q (w 0x1732056c1fb0031 0x192c111822f0282 0x17bc04682b1098a 0x166c05683bf086a) (w 0x109c2c281d50172 0xc400f80190256 0x22018c3ef0866 0x4c1e5871b075a)) (q (w 0x2b605683be8027 0x7c0568457002d 0x8ec2e840178032 0x167c262864b045e) (w 0x17d4136808d0562 0x7c400b860d086a 0x7c00c80b9065e 0x1614213803103aa))))) (q (q (q (q (w 0xa4c2cb4017815a 0x199435d86628033 0xaaa00fc22f04aa 0x1a8414e40318616) (w 0x12404580dc815b 0x35e1778360816f 0x50627885350e0d 0x902052c1f70149)) (q (w 0x7dc0d0414583ee 0x69e0fb85048343 0x7e203ec1f700f9 0x5c2f8412f825e) (w 0x16bc31a41ab8bee 0xfcc2ff41d18c02 0x7be1b1810283ab 0x5b20fbc2d70965))) (q (q (w 0x18c20b6c6cb0cb2 0xb9a0fcc62307d2 0xa042e941fb888a 0x15c24e4203802e) (w 0x1bbc0798035018a 0xad4159868a8417 0x8461b78317052a 0x4f400a85fb0a8d)) (q (w 0x82c05380c509a2 0xcbc0a780ed006a 0x12ec0974015872e 0x18ec09980a70432) (w 0xdbc1cb831706e2 0x158400a8576806b 0xdbc1088083006a 0xd6c18b82cf072e)))) (q (q (q (w 0xfcc190832f0036 0x1b0c1f9801b0c1a 0x97420e8038802b 0x188c27684dd00ba) (w 0xd631885a107d2 0x5600a85c5065e 0x1641888067091d 0xbd403882910966)) (q (w 0x5741a7819b01e2 0x59c0cf819d0b1e 0x4cc2c94039819a 0x20c2ac857900bb) (w 0xe74109824301da 0x12ec31a80390c1e 0x23c02e4067819a 0x7dc38c405d873a))) (q (q (w 0x1c62097c19d00e2 0xa9c1a282f105fa 0x3fc0318119025e 0x17a406680e700b2) (w 0x4be2ac80e881cf 0x1742bc823d01ce 0x84c12184bb0c6a 0x62403380390c1e)) (q (w 0x17a40b3819d019e 0x191c3374067819a 0x13fc07486770ab2 0xc1c0f586ed00b2) (w 0x90c0b3819f00ce 0xe4307839d0426 0x16606684bb0c6a 0x15c2a885650dd9)))))))) (q (q (q (q (q (q (q (w 0x1742bc855901d2 0xe74109824300b2 0x12ec31a80390c1e 0x16542bc4059819a) (w 0xe7402c812b029e 0x18d412180390c1e 0xe606684bb0426 0x67c2a883070a2d)) (q (w 0xe406885a080b3 0x1761c385a08073 0x15e4099872f0645 0x841a7860f00ba) (w 0xc8a01cc039019a 0xc2c0a785790256 0x57430781590aa2 0x542e286010072))) (q (q (w 0xd8416b82c0802b 0x66430040398762 0xddc3b9405d83aa 0x14c438840678472) (w 0x39e1cb860081a3 0x101c1c781c90895 0xc04285850d0a7a 0x18e20b3c44d0572)) (q (w 0xe0c2a94189814e 0x86c0d781668333 0x12541b780d105a2 0x8c2068c4450c7e) (w 0x1964117808d0032 0x1c1401786708033 0x9416e8110805f 0xed43304105820a)))) (q (q (q (w 0x1b44194842f0856 0x78c05641118ee2 0x66e19a860082cf 0x12ca0d7c5d90c01) (w 0x6942a841c98756 0x1c120d2c1df015a 0x9643278677038e 0x5be0b780ac838f)) (q (w 0x2b20f1c3f30ac1 0x2d423f417f82fe 0xb40b040ab8156 0x10c4055876b0eba) (w 0x16e2016c1830952 0xdbc0d540ab86de 0x18b41ef40b587ae 0x41408c416187ba))) (q (q (w 0x127c249802c820b 0xb621f85250e86 0x16f42dc801b0b75 0x1474249801883ef) (w 0xb200cc43f0a4a 0x15c056402d83e2 0x82e27680ac80af 0x2b2088c08f0221)) (q (w 0x846078804f809e 0x18320c0c1810159 0xb8c356421987e6 0x87e1f7861a8437) (w 0x18c2112c21b084e 0xb8c10d8225084e 0x31c06585e8844b 0x6460c880ac8477))))) (q (q (q (q (w 0x17da0bdc17b0159 0xfa40d541d183a2 0x92e1f985f48483 0x1c2129c3a50665) (w 0x7ac0af807905e6 0x1460288159033a 0x5c1f783e70c41 0x5c063800a82b3)) (q (w 0x10cc30c400b86a2 0x10cc309415f82b2 0xfa40af41eb802e 0x18720acc15903d6) (w 0xc640fc415f87c6 0xc6437441eb82b2 0xd3c06b41eb83d6 0xfa41f9862281af))) (q (q (w 0x5f60be80ac84bb 0xe201dc03b09dd 0x5c0e74039869e 0x1460018050839f) (w 0x5b2009c1550025 0x8bc050416d845e 0x44611c81108143 0x2b20f3c1e70159)) (q (w 0x7b405641e983d2 0x63e0c780ac83db 0x2b202ac0550159 0x134056405380a6) (w 0x5c60b880ac809b 0x2b20c6c18d0159 0x65c05641938326 0x65e1fa8304815b)))) (q (q (q (w 0x1bd2136c17f07bd 0x5fc10b4273845e 0x1540678006842f 0x7261d781c88513) (w 0x84a148c17f098d 0x9b41308723007e 0x8bc16285628427 0xe2c0598648852b)) (q (w 0x1e401980748537 0x1d623a86c48067 0x75403a80a30d85 0x180419a85c480eb) (w 0x1d623b847500ea 0x3b214ec4390c35 0x1542c442a3812a 0x3c40648006854b))) (q (q (w 0x31415142b18e9e 0xac402780068547 0x852151c2a3054a 0xace0bf86a7014e) (w 0x1a15ac1710325 0x8414682b98126 0x9540e0428d8b0e 0xb0602b80f08383)) (q (w 0x3c407685a50571 0x25400342b9819a 0x47c090845c858b 0x4360fe810d085a) (w 0x6fa07ec0fd0101 0x5f4366411f849a 0x1db415840c98192 0x5f60bf82888243)))))) (q (q (q (q (q (w 0x183a0dfc1c1087d 0x6d630681b507e6 0x18f2028c06100a1 0x31425d40618452) (w 0xec407b86888383 0xa262e7832c81ef 0x8c18a805107c9 0x35c1a783610072)) (q (w 0x3da01cc3b10b0a 0xd1c321846d05ee 0xa2c00440518762 0x5741514097812e) (w 0x15400340d786aa 0x40e540f7809e 0x20c082428b82c6 0x94372832b0446))) (q (q (w 0xa8e1b786970526 0x1dc032806f0011 0xc3c00440338066 0x58a019c0330622) (w 0x64a037c1dd0092 0x53c37b407782ea 0x48c1c880fa82c7 0x7b40c840fb8252)) (q (w 0x4a60f685fc8247 0xf820c8c01b03a9 0x59e0ab828502ce 0xf741ef82a903ad) (w 0x6a40ca403d807a 0x1a140de8275005e 0x17442a6813f049a 0x1d0c26d83f30c4e)))) (q (q (q (w 0x1b0c1eb843f0a4a 0x1d22017c2190dd2 0x6560f1819382fe 0x6f601781a98dd2) (w 0x6f4140818b0431 0x58401f82148317 0x62c01fc17f07be 0x51a017c6e9005e)) (q (w 0xd3c29284d90e86 0xfcc2e18561087e 0x6c43614147805e 0x7543748203028e) (w 0x6520a3c02f0036 0x1ab40a386e90032 0x6c0ea86e90406 0xcf40784019805e))) (q (q (w 0x9fc0c7846f0672 0xf741ed817b04e2 0xa44361402f829e 0x1da0a3c0190dd2) (w 0xb203bc1e702de 0x15840d38757003a 0x1b3c155854e803b 0xbc20f82710252)) (q (w 0xb4c03b8704805b 0x14943a1802d0486 0x7421f85230d4a 0xfcc2bb86ad07e2) (w 0x6437483d70b0a 0x149424985db03e2 0x61c21f851d0d2e 0x7610c836f028e))))) (q (q (q (q (w 0x19340da85ab00b9 0x740a3843f0a36 0xb623a8038803b 0x46402986d70149) (w 0xc4403180730012 0x2c40f1400f801e 0x1d0c23582430ce2 0xb40a3843f0a4a)) (q (w 0x7423a81910762 0x5ec05640198032 0xbe281848c803b 0x12c200cc0190435) (w 0xe612b80c30176 0x92a02ec3970a25 0xf43be40198032 0x1524154800680ef))) (q (q (w 0x14b2052c0090d5e 0x14c00340ad8452 0x2a4145404d809a 0x2a60a9831280a7) (w 0x2ee35684390031 0x1a039c1e900e5 0x26c003409f813e 0x51e06680e88187)) (q (w 0x1b0a0a9c1e1087d 0x54e30a81530352 0x1a540b0c0bb0d89 0x5c41ea415382a6) (w 0x54e0a9824a8317 0x34a0c7c1f30385 0x34e22f84e30732 0x64626d84930455)))) (q (q (q (w 0x17dc0cac4390d31 0x9020d8c36f0353 0x10d41b785f506de 0xbbc0e741bd8362) (w 0x70e23883b1078e 0x155c1a6801f0bf2 0x10d40d585f50bda 0x17e4238871e839f)) (q (w 0x17b42dc815100f6 0x10d401b81ab0bea 0x6f41b381cf06a2 0x18341f1824483af) (w 0x5c0de81dd8c0e 0x101433b819683c3 0x6b40fd419789a6 0x134c26a86770d96))) (q (q (w 0x9541cd8665031e 0x178c0d38561026e 0x9540bb41a7845e 0x10cc00f855b02ef) (w 0x65a00fc22f034e 0xe6c332818f0802 0x1884046813704aa 0x111400f85df0aba)) (q (w 0x70a09bc22f002e 0x57c312418f869a 0x4dc0c786330866 0x32c0614137802e) (w 0x2c07b80f101e6 0x7841a6813702a2 0xd9c0eb836d06f2 0x15cc00f857a8017))))))) (q (q (q (q (q (q (w 0x15bc0c7837b06f2 0x5c0de8367039e 0x1ec2fc401f8016 0x10d40d580370b72) (w 0xde0b2818f022e 0x15ec2bb81770ae1 0x10cc117837b0ae6 0x7c01b856f031e)) (q (w 0x6f41b380170016 0x1a00fc1a90017 0x55429c803300be 0x1940044033809a) (w 0x5542e0803300f2 0x1bc0704009809a 0x126413a827b01b6 0x2bc24d403389aa))) (q (q (w 0x5ac254847f048e 0x804202829903ea 0x1b2c0b6823103fa 0x179c31583ef0066) (w 0x18c41178563011a 0x7e005801f0b3a 0x8ec0a8834f0581 0x6f430781c900d2)) (q (w 0x134a019c00b003e 0xae42e2827905ca 0xcc2a8813b03be 0x72431a806904aa) (w 0x5441a7838b0762 0x18c40de860f003e 0x33414640338016 0x9bc22b847a806f)))) (q (q (q (w 0x5441b380330796 0x7c0de860f069e 0x1c4039404d8016 0x76c02f81a1028a) (w 0xd9415d81010046 0x5441e481130b82 0x17e11f80f7069e 0x20c07580a70021)) (q (w 0x17c2a8813b023e 0x18d411f80f7045e 0xdc2e2804d049a 0x7c1a781510066) (w 0x2c307826f06ce 0xdec0d44011837a 0x2e00580110af2 0x179403082370d8d))) (q (q (w 0x5c08481dc8023 0x7c0d8860e803f 0x8a412b86c6803f 0xadc24486c10ca6) (w 0x8dc36040338162 0x2c415b80330912 0x13624381828067 0x1b2c2a0853b0021)) (q (w 0x96c1d484cb0e86 0x46222835309f6 0xa9c00386d50569 0x9b40c280cf07ba) (w 0x171412e806182fe 0x179c315801100cb 0xde41b6808d0c62 0x158c31a81950bee))))) (q (q (q (q (w 0x1f414440118d32 0x6cc1e380050872 0xdec2fb8347001a 0x11d41d883670af2) (w 0x1600f800b0ba6 0xaba037c58501f1 0xf4007831505aa 0x97c0f3823d02de)) (q (w 0xec40fc86f308d6 0x1a642c2847502ae 0x55c0dc83cb068e 0x441d88475000a) (w 0x7c00585d306ce 0xf040f38260800b 0x1c74002400f8b0a 0x140058465003e))) (q (q (w 0x4618c8558800b 0x3cc07680c701ed 0x2740a7801f800a 0xddc2fb85790692) (w 0x354197860f06de 0xf600585d3000a 0xd3c0f582a50589 0x156411d821080e7)) (q (w 0x17dc1bd85790136 0x5741a7801f00e6 0x2c2e98005007a 0x19c3bb400582b2) (w 0x183c0a18631000a 0x2e2b185790112 0x95c10681c501f5 0x2b402384a1096e)))) (q (q (q (w 0x129c32c86f101be 0x14040428743093e 0xc2439684670a12 0x18ac00280b103e2) (w 0x158c08386310bce 0x183c00585630272 0x186c200865e8017 0x18d40308445073a)) (q (w 0x4e400282910c62 0x158c00585c503f2 0x1b8c2f2400b8c1e 0x8a411b84b6803f) (w 0xac0248052807b 0x524233819101c2 0x13d428484db093e 0x183c2e986310612))) (q (q (w 0xae002862b0bce 0x94420884e50d1d 0xbec00084830396 0x524015808b010a) (w 0x13d428484db093e 0x179c30785d30c62 0xc92000c0050c56 0x2c000402b84aa)) (q (w 0x43430840018ac6 0x1094249849f0112 0x115429586770a6a 0x10042b1812d0472) (w 0x142005c0050c62 0x18d423a829104c6 0x124c2f285c50016 0x186c20084550a6a)))))) (q (q (q (q (q (w 0x22431880050872 0x42bc82390ac6 0x17dc0c385788017 0xa64026400b8016) (w 0x1a5c0e3832b007a 0x7c24c84970d96 0x132a00fc445011a 0xd4c27d83a902e6)) (q (w 0x234315801f05b2 0x142b185f707de 0x18d41f7861b00ca 0x29200fc1950c62) (w 0x169c03882df0006 0x152c2e083110076 0x374021807900b2 0x4d42a880630ca2))) (q (q (w 0x9940f380b10a2a 0x7c4235824304be 0xec423a806f0b8a 0x6542fb808d003e) (w 0x2c0ab8563000a 0x62c280010ba6 0x9c2001c5850345 0x1614109400b8b0a)) (q (w 0xee2c28166803f 0x99a01ec585050d 0x1ce42fb40438b0a 0x158c0008005032a) (w 0x11e10280148003 0x6542fb81330645 0x18c430785790612 0x5d409185508093)))) (q (q (q (w 0x23c013820f00b6 0x842fb80f3014e 0xea401182a500aa 0x96c320853b0716) (w 0xd3c2f3862b03e2 0x14d4212874302ba 0x1114229852b0cee 0x14318802d0c6a)) (q (w 0x17da010c0010472 0x842e2801501ae 0x32010c0010ba6 0x4c4139400d8312) (w 0x186a013c5c5000a 0xa4c14b83ff0316 0x342fb81110986 0x9c31a83b10046))) (q (q (w 0x8b4000834f000a 0x3601085c503e2 0x32010c17f0429 0x12400081f90326) (w 0x24c07b400d8af2 0x58a013c0f101da 0x9c063823b01ee 0x174c000800d029e)) (q (w 0x52024c34f005b 0x18c418480050e12 0xb41a585f70ba6 0x5630786350002) (w 0x136154818107bd 0xf52028c0ff0965 0x5ec0c68003036e 0x2c035800280a7))))) (q (q (q (q (w 0x14e02983dd083e 0x5bc1ee841f0005 0x14c17083d5031a 0xa8c30d86f300a2) (w 0x1544018850107de 0x3a407b805701fa 0x7e4002804d0ab2 0xd2c2fb85d3029e)) (q (w 0x40068015005a 0x412018c6310c1e 0xa420f80250016 0xcec34c817107b6) (w 0xc407180e50476 0xb40a7834b002a 0x7e400680010ba6 0x15441ce831e802b))) (q (q (w 0x93c0a54025829a 0x15c0be85510b8a 0x7e40008005009e 0x20c09f802a8053) (w 0xae1a585f70c6a 0x92404880870595 0x1c841e285110a42 0x1714273813f073a)) (q (w 0x18ac2f3802b028e 0xd2c2fb80250612 0xa40028001001a 0x183c31880150c6a) (w 0xa400880ea8057 0x431a802b004a 0x5431881f9001a 0x1342ac40118c1e)))) (q (q (w 0x40a685ac804b 0x1712014c005001a 0xa4121824d042e 0x1bcc03b402983f2) (w 0x1a140a581d90aa2 0x136c0a385c5049a 0x9409f83c50a12 0xa4000800d03f2)) (w 0x18c418480150022 0x8c0050c1e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1117010915289399349),(1,12483674284),(2,118205553811509),(3,9798992004),(4,614086269606475075234286411896),(5,106115557081245),(6,1117010915557834805),(7,9445602265483015618717),(8,74961665925808423095435317),(9,77380661308244735986737297),(10,9150593985082022166581),(11,2040039),(12,17114497145),(13,123703179010133),(14,127005405601928),(15,8523359645636721303724),(16,15503646870),(17,999917878961709188),(19,972865490979594390),(23,544988887064944705),(25,17614096554156082120623544488285118470),(26,1117010368285565048),(27,7969961814378463600793),(28,6936836652629852294250864142770180),(29,1153045212618539165),(30,9445881489758954430617),(31,140203236442295),(32,572004985794371609),(33,140200014872726),(34,508960090045816887),(35,74960522083562313220792373),(36,74961702819298218707779637),(37,1116971880478351369),(39,10268778631),(42,10268778629),(43,10268844169),(46,1585329197751656465),(47,2843682610309680642642933476255409108339851317),(48,1144041314314805431),(52,1013422626637553797),(58,1157548813655220406),(63,119859250946199),(75,9445881510652964077758),(79,959350843269857414),(80,38387564029693198986551316),(81,8523538487),(84,554659404400796448865003880584),(85,954863183070994486),(90,1040448070208987229),(91,1261037034399776773),(93,2089081),(95,614054531171238658752819683381),(100,1148524020133732487),(104,4259959620605676826669092030561878352836862018),(105,11601929382713601264145401872846676276594642092064),(107,1013427027100229785),(115,1117010363385913439),(123,10268852361),(135,139653480300710),(142,27808503967441504933453846),(144,7969952807179208827016),(147,28412044404934395033763862),(148,869299194304897169),(151,614066622311299973877240742008),(160,1945605622263676948),(169,968390476238168117),(172,249),(176,1032313),(177,7969862720892540354693),(188,1860056472676393039),(190,8523364136589280223366),(191,15503646887),(195,5704687645),(201,127008022913177),(202,16644743288),(204,64382863906313925882445969),(205,1144050659156230199),(210,5030594720010932315737876614094897),(212,16643981396),(215,103372308125947652242915350),(218,1835104),(220,77077323035185856701276317),(223,4686017986356660674613),(224,1148524020133732499),(230,549486988999696413),(232,9372062999814012846200),(234,14362288214),(241,10201538584),(242,11806425167262682374161),(243,12953460909),(245,118761685459079),(246,12953460881),(247,121508518396059),(251,7896161326732369723446),(252,16644882552),(259,12987079847173117673559),(261,15973802167),(270,4685981957011765166135),(271,136354743648369),(274,52),(281,69825498456117),(287,1148541614467260563),(297,1540278906820091926),(302,16644882545),(308,34155954870293305093259286),(309,572004986935361601),(310,15503769783),(313,4685887361625763520544),(315,4685864843627962171424),(318,1040450275608289415),(327,117111680180356),(328,140203236270263),(330,74959009166785204938268725),(333,8227639708527095914504),(334,136353737015396),(338,1013427027099984005),(342,15906668748),(345,15238051037011849756759),(351,414377898989232153),(356,1441221704109432857),(361,140200686117036),(380,69825498357789),(383,8117540287063730061444),(385,423386195876323335),(403,1116971880478416921),(417,824242854582845526),(450,1540284404982276118),(464,1261021641035620360),(465,15503769639),(467,1396198906136027189),(473,9408956494009484279928),(478,7895909094915056517173),(487,436896997912608790),(502,125356540370998),(513,34156176199688194714189870),(517,14942340130748496445506),(523,3514649),(524,3800443658184345960468),(556,1720444884026662999),(564,4501442454831736946748),(576,69824827285557),(584,1711434936194211900),(591,3547417),(595,3547423),(621,3547457),(624,71946493676246669305866396131615981574),(629,136354877866097),(635,1585336895406874641),(637,1396185707164639257),(647,69824827531319),(667,1585329197751713884),(705,1117015860944035927),(710,12618716914054838526007),(712,1540298698834763798),(723,9150598491985956544632),(730,14905446626656480772125),(749,67),(806,3383639),(809,18740379584583234373206036),(812,3416445),(819,1265563178176757782),(820,28412966863725374375903249),(822,125357211459648),(826,1531274456680013844),(827,3383679),(829,1540278907021344823),(842,69827109330999),(849,11437553318590417379350),(850,3514721),(854,1867897),(858,1441187619047645216),(863,557140121178950018838906011792),(865,12214804534),(866,17046683769),(867,262470492037476332793191841836),(869,3416373),(872,3514709),(873,10469974044),(877,15237582613719651172374),(878,227057674674231),(880,1711437683563700277),(884,1884281),(885,15237433991081979469849),(886,193520556818449),(889,140203236450511),(891,7969714102104837128325),(907,208915732856892),(923,11437373172956055117849),(929,3547447),(930,15237433991081509568537),(960,7896134314484615553175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2550356,get4 s2550356 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2550356 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x5f42a881e50b89 0x136c008804f00ae 0x1409f83c50a12 0x54000830903f2) (w 0x1ad2008c60f0c62 0x9341e2850909b6 0x4406685c5027e 0x143188309002a)) (q (w 0x822008c60f0002 0x14d43a184e1017a 0x8bc12681f10e2e 0x1a402f86be802b) (w 0xec437980230b4e 0x179c00280150c6a 0x9bc1a780370b8a 0x4006815103f2))) (q (q (w 0x12400840158022 0x46c35140258002 0x14d400a8743043a 0x2841398717010e) (w 0x9340d48631000a 0x5441a780370b8a 0x8bc008800d0002 0x1bdc0114005804a)) (q (w 0x18d411f83b101ee 0x340a8834f000a 0x184a000c0110002 0xf9c30c400587de) (w 0x462198000801b 0x4400b83e90009 0x10cc00640058002 0x400b80050c42)))) (q (q (q (w 0x7a002c19b0003 0x43c1ee819d0842 0x4275800d82fe 0x174c00285c50c62) (w 0x18040208634800b 0x1600285630002 0x39a008c47508d5 0x124414e40158002)) (q (w 0x4d433380d8802f 0x1544025838b0166 0x11d40ab80130796 0xc5c1bd860f0af2) (w 0x17dc1af80b5011a 0x42e98601032a 0xd9c00286230ac6 0x7e21c821e8027))) (q (q (w 0x4c0ca82bf0bed 0x160c30040238ac6 0x10e415640258002 0xc4403181690376) (w 0x4d4365855103fe 0x1cdc32981e70996 0x7c4008824305a6 0x430085c50172)) (q (w 0xe82008c37f0372 0x133c2a8804b082e 0x90c169873700c6 0x20c08c82db012e) (w 0xdfc0ab81b90022 0x141c5802508ea 0x158c2e280b90ba6 0x15e411180010c02))))) (q (q (q (q (w 0x2dc01c40258472 0x127c32686eb0e8a 0xa605c850909fe 0xa6c18e82a10065) (w 0x12c09a86690606 0x2e431585e70aa2 0xb3400086010b8a 0x7b4004402b8766)) (q (w 0xecc01581990132 0x55c0028563075a 0x18c19381268013 0xb6c04b824305a6) (w 0x20c08a811901ea 0x55c00480110372 0x14dc307847506fe 0x18c42f380250052))) (q (q (w 0x4c31185d3000a 0x158c2e280b903e2 0x15e411180010c02 0x17da004c0230472) (w 0x171405c8009023a 0x4c2b180010c02 0x188c0008005007e 0x1712004c63107d2)) (q (w 0x43008009052a 0x2401f80048013 0x972002c6230002 0x16318800507ae) (w 0x1114234801f0bed 0xc240008601072a 0x164422940098c62 0x140427f86590c9a)))) (q (q (q (w 0x10ac00b40118a6e 0x13fc32c864d0666 0x18c4009c6ed0a02 0x4a400e800a802f) (w 0x5c2a8401d83da 0xddc2bc801d002f 0x430086310022 0x4640318016803b)) (q (w 0x7413282d30016 0x15e40a7809d06ce 0x1804318801106ee 0x1542005c0050002) (w 0x7e400580570026 0x43008631000a 0x42004c0090c6a 0x5400485f706de))) (q (q (w 0x430086310ba6 0x171400080348013 0x174c00086010182 0x53c09740098012) (w 0x102c0bc84fe8017 0x16d41ba836b0786 0x4618483950216 0xdd41b5825901a5)) (q (w 0x89c11a80110216 0x2a2008c309072a 0xc03f81d30586 0x4a403180e90442) (w 0xe0a7805703da 0x1b6c2a884ff09ed 0x45412d80030182 0x15e40a7809d0232)))))) (q (q (q (q (q (w 0x18ac2f383670022 0x2411185d3000a 0x143c2fb83950776 0x18d400086010c62) (w 0x81c36e84fe8023 0x430086310022 0x3c14140118c6a 0x4ac085857908f2)) (q (w 0xacc27f82070786 0x18c418483e90c46 0x18d41ca83bb0446 0x174c00885c50c02) (w 0x492007c0010012 0x142436384a700da 0x154409e805d079e 0x45408c80f50006))) (q (q (w 0xda41b985f7013a 0x18ac2f3836706de 0xe5c318814f0776 0x95c1d1820e8007) (w 0xa8422780118806 0xcdc311842b053e 0x19340d783850666 0x140427f87430cb2)) (q (w 0x30400185370a12 0x174c2f385c503e2 0x15e411b82290446 0xe5c00280090472) (w 0xe00086010c62 0x1544053813d04d1 0x3dc094800b0c46 0x70413180c90522)))) (q (q (q (w 0x174c00283970006 0x8e42bc800f0446 0x430086310012 0x2604a809e8007) (w 0x2e31a82330005 0x3e318803f04b9 0x180400180450b89 0x2c00786310002)) (q (w 0x4431140038002 0x19ec20c8253053e 0x1d0c326853308aa 0x111c22484e90da2) (w 0x179c0e686750282 0x23c18b823903e2 0x18042e280c106f6 0x15e40ca85f70002))) (q (q (w 0x1d41e8400b8c62 0xdfc152809d05fe 0x183c2e9815d06aa 0xec0f382d28023) (w 0x440e88075007a 0x183c2e980010016 0x17da005c0050006 0x18043158195017e)) (q (w 0x2e000800b0b8a 0x77c13b800f0c69 0x1804090815b0aa2 0x8b400083550c62) (w 0x35c2e985790262 0x183c00580050bee 0xaf414740118006 0x67c0f78103065a))))) (q (q (q (q (w 0x20413b86350086 0x15404a80c5034a 0x8b4098801101ee 0x18c400086010af2) (w 0x17dc06b85d306aa 0x14001860f0016 0x48406280f68023 0xd540088151004e)) (q (w 0x2c001860f0bee 0x11c0054003800a 0x9b2002c003000a 0x18d413584eb053e) (w 0x430083170016 0xc00285d3001e 0x564318800b0002 0x32001c3f30003))) (q (q (w 0x1b0c2e8800580c2 0x2e1f986e90d5a 0x2a006c1e30001 0x13ec13780010176) (w 0x18cc21f85250e86 0x1742005c0010176 0x149426d800b0592 0xc05d8633087e)) (q (w 0x1822005c00d0002 0x1872006c3f708b2 0x2ec319400f8176 0x4e13685b88023) (w 0x200ac36f0dc1 0x1e0401040178d5a 0x9b40c982f7003b 0xfcc310800b0416)))) (q (q (q (w 0xe9c013401f8002 0x10fc0a885250e86 0x10e42fa81870da6 0x41a780110b86) (w 0x17fc00b860d0016 0x58c0034011803e 0x9c06380cb01ee 0x41f98010800f)) (q (w 0xd0c02a86f68023 0x2a00fc00b004e 0x176c0df4007800e 0x8e36180008043) (w 0x2a00bc439002d 0x4c10582f7003a 0x17e4240800103ee 0x6c19780170032))) (q (q (w 0x1ba40008011036a 0x5f407740118002 0x5840004013819a 0x9f40048012802f) (w 0x8cc00b401b8696 0x3a00bc3d70022 0x3e000843907e2 0x10e4336401d8146)) (q (w 0x1ab2012c0170002 0x422b8023000a 0x16012801d001e 0x41eb86950021) (w 0x1a011c00f003b 0x6c2db4007829e 0x754000401b8b96 0x1c2b44025800a))))))) (q (q (q (q (w 0x7ac004801305f2 0xf5c00880250696 0x14011801b001e 0x180a002c00b002e) (w 0x193400c85f90b1a 0x44000843f0a36 0x54c00e800507ae 0x400283d70022)) (q (w 0x16dc00a85b8800f 0x147428d86590566 0x441ca8005000e 0x26000843f07ae) (w 0x180a007c0210b95 0x642fc85d5005e 0x400283d70022 0xf5c00780090027))) (q (q (w 0x1b12004c0130002 0x3e00080050032 0x2ac10383d301a1 0x1a9400685b907da) (w 0x148c32c86770566 0x176c21f851d0a36 0xe5400083bb000e 0x141eb8011001e)) (q (w 0x2c0a7801e801b 0x342dd835b077a 0xeec21e8009001e 0x400283d70022) (w 0x440028153000e 0x1882002c00107ae 0x41f580050006 0x44a)))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h44 h52 h58 h59 h62 h64 h79 h92 h120 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2550356 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1314 u28 28) u58 58),(R u62 Z2764 62),Z4130⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1654 u92 92),Z3318,(R (R Z455 u89 89) u105 105)⟩,⟨Z654,(R u36 Z2016 36),Z3759,Z654⟩,⟨Z972,Z2370,Z4000,Z972⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1487 85),Z2851,(R Z4150 u120 120)⟩,⟨Z502,(R u36 Z1770 36),Z3445,Z502⟩,⟨(R u15 Z737 15),Z2117,Z3861,(R u15 Z737 15)⟩,⟨(R u85 Z1066 85),(R u15 Z2398 15),(R Z4031 u20 20),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1548 u126 126),(R u122 Z3090 122),(R u65 Z130 65)⟩,⟨(R u15 Z531 15),(R u101 Z1894 101),Z3564,(R u15 Z531 15)⟩,⟨Z789,(R (R Z2219 u105 105) u123 123),Z3886,Z789⟩,⟨(R u21 Z1133 21),(R (R Z2458 u44 44) u64 64),Z4060,(R u21 Z1133 21)⟩⟩,⟨⟨Z285,Z1584,Z3245,Z285⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1939 101),Z3665,(R (R Z591 u28 28) u44 44)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z2278 37),(R Z3936 u120 120),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1205 u20 20),(R (R Z2645 u116 116) u123 123),Z4094,(R Z1205 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1364 u28 28) u59 59),Z2798,Z4135⟩,⟨Z471,(R u37 (R u1 Z1666 1) 37),Z3327,Z471⟩,⟨Z683,(R u36 Z2028 36),Z3764,Z683⟩,⟨Z985,(R Z2381 u126 126),(R Z4009 u120 120),Z985⟩⟩,⟨⟨Z87,(R u62 Z1507 62),Z2863,(R Z4155 u120 120)⟩,⟨(R u15 Z513 15),Z1811,Z3488,(R u15 Z513 15)⟩,⟨(R u15 Z749 15),(R Z2142 u58 58),Z3868,(R u15 Z749 15)⟩,⟨(R u21 Z1078 21),(R u15 Z2402 15),Z4039,(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 Z156 36),Z1557,(R u62 (R u57 Z3112 57) 62),(R u36 Z156 36)⟩,⟨Z546,(R u101 Z1901 101),Z3572,Z546⟩,⟨Z796,Z2252,Z3905,Z796⟩,⟨(R u21 Z1144 21),Z2483,Z4068,(R u21 Z1144 21)⟩⟩,⟨⟨Z291,Z1597,(R (R Z3259 u123 123) u125 125),Z291⟩,⟨(R Z612 u92 92),(R u37 Z1972 37),Z3707,(R Z612 u92 92)⟩,⟨Z883,(R u62 Z2332 62),Z3945,Z883⟩,⟨Z1220,(R u52 (R u36 Z2653 36) 52),Z4098,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2811,Z4140⟩,⟨Z479,(R u101 (R u65 Z1698 65) 101),Z3337,Z479⟩,⟨Z718,Z2052,Z3825,Z718⟩,⟨(R Z1036 u92 92),(R u15 Z2386 15),(R Z4017 u20 20),(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z104 1),(R u62 Z1515 62),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4162 u120 120)⟩,⟨(R u15 Z518 15),(R u36 Z1822 36),Z3505,(R u15 Z518 15)⟩,⟨(R u15 Z780 15),(R (R Z2191 u44 44) u59 59),Z3876,(R u15 Z780 15)⟩,⟨(R u85 Z1103 85),Z2414,(R Z4046 u120 120),(R u85 Z1103 85)⟩⟩,⟨⟨Z178,(R u15 Z1561 15),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z178⟩,⟨Z558,(R u37 Z1908 37),Z3579,Z558⟩,⟨Z816,Z2259,Z3915,Z816⟩,⟨(R u85 Z1168 85),Z2487,(R Z4075 u120 120),(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1609,Z3296,(R (R Z352 u69 69) u79 79)⟩,⟨(R Z616 u92 92),(R u101 Z1986 101),Z3715,(R Z616 u92 92)⟩,⟨Z925,Z2342,Z3953,Z925⟩,⟨(R u57 Z1239 57),(R u52 (R u36 Z2661 36) 52),Z4117,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1393 u89 89) u123 123),Z2824,(R Z4144 u120 120)⟩,⟨Z492,(R u36 Z1727 36),Z3433,Z492⟩,⟨Z723,(R u57 Z2070 57),Z3854,Z723⟩,⟨(R (R Z1041 u92 92) u116 116),Z2390,(R Z4024 u20 20),(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z118 65),(R u62 Z1519 62),(R u122 (R u121 Z2980 121) 122),(R u65 Z118 65)⟩,⟨Z522,(R u101 Z1889 101),Z3524,Z522⟩,⟨(R u15 Z784 15),Z2201,Z3881,(R u15 Z784 15)⟩,⟨(R u85 Z1112 85),(R Z2430 u79 79),Z4054,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z190 u100 100),Z1571,(R (R Z3232 u59 59) u64 64),(R Z190 u100 100)⟩,⟨(R Z587 u44 44),(R u101 Z1934 101),Z3618,(R Z587 u44 44)⟩,⟨Z820,Z2268,Z3930,Z820⟩,⟨Z1182,Z2639,Z4086,Z1182⟩⟩,⟨⟨Z405,(R (R Z1631 u28 28) u64 64),(R (R Z3311 u120 120) u126 126),Z405⟩,⟨(R u15 Z622 15),(R u101 Z1997 101),Z3722,(R u15 Z622 15)⟩,⟨(R Z959 u20 20),(R u62 Z2346 62),Z3958,(R Z959 u20 20)⟩,⟨Z1294,(R u37 (R u21 Z2720 21) 37),Z4123,Z1294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1335 u89 89) u92 92),(R u62 Z2767 62),Z4132⟩,⟨Z459,(R Z1655 u92 92),Z3321,Z459⟩,⟨(R (R Z668 u69 69) u79 79),(R u36 Z2017 36),Z3760,(R (R Z668 u69 69) u79 79)⟩,⟨Z980,Z2373,Z4001,Z980⟩⟩,⟨⟨(R u65 Z64 65),Z1500,(R Z2855 u120 120),Z4151⟩,⟨Z506,(R u36 Z1773 36),Z3458,Z506⟩,⟨(R u15 Z745 15),(R (R Z2138 u44 44) u58 58),Z3863,(R u15 Z745 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2399,(R Z4033 u20 20),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z141,Z1553,(R (R (R Z3103 u92 92) u116 116) u123 123),Z141⟩,⟨Z532,(R u101 Z1895 101),Z3566,Z532⟩,⟨Z790,(R (R Z2220 u105 105) u123 123),Z3896,Z790⟩,⟨(R u21 Z1140 21),(R (R Z2460 u44 44) u64 64),(R Z4061 u120 120),(R u21 Z1140 21)⟩⟩,⟨⟨Z287,Z1586,Z3246,Z287⟩,⟨Z595,(R u101 Z1941 101),Z3668,Z595⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2311 101),Z3937,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1213,(R u52 Z2648 52),(R Z4095 u120 120),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1365 u28 28) u59 59),(R (R Z2800 u120 120) u126 126),Z4136⟩,⟨Z473,(R u37 (R u1 Z1677 1) 37),Z3328,Z473⟩,⟨Z687,(R u36 Z2029 36),Z3810,Z687⟩,⟨Z1016,Z2382,(R Z4010 u120 120),Z1016⟩⟩,⟨⟨(R u1 Z90 1),Z1511,(R u57 Z2924 57),Z4156⟩,⟨Z515,(R Z1813 u100 100),Z3491,Z515⟩,⟨Z777,(R (R Z2143 u44 44) u58 58),Z3873,Z777⟩,⟨(R u21 Z1081 21),Z2409,Z4040,(R u21 Z1081 21)⟩⟩,⟨⟨(R u36 Z159 36),Z1558,(R u57 Z3117 57),(R u36 Z159 36)⟩,⟨Z547,(R u101 (R Z1904 u69 69) 101),Z3574,Z547⟩,⟨Z797,Z2253,Z3907,Z797⟩,⟨(R u85 Z1159 85),Z2484,Z4069,(R u85 Z1159 85)⟩⟩,⟨⟨Z293,(R Z1603 u79 79),(R (R Z3260 u123 123) u125 125),Z293⟩,⟨Z613,(R u37 Z1974 37),Z3708,Z613⟩,⟨(R Z906 u20 20),Z2333,Z3950,(R Z906 u20 20)⟩,⟨Z1222,(R u52 (R u36 Z2655 36) 52),Z4114,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2814,Z4141⟩,⟨Z486,Z1712,Z3339,Z486⟩,⟨Z719,(R (R Z2058 u100 100) u120 120),Z3833,Z719⟩,⟨(R (R Z1037 u92 92) u116 116),Z2387,(R Z4019 u20 20),(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z115 65),(R u62 Z1516 62),(R u122 (R u121 Z2974 121) 122),(R Z4164 u120 120)⟩,⟨(R u15 Z519 15),(R u52 (R u36 Z1824 36) 52),Z3517,(R u15 Z519 15)⟩,⟨(R u15 Z781 15),(R (R Z2193 u44 44) u59 59),Z3878,(R u15 Z781 15)⟩,⟨(R u85 Z1104 85),Z2416,Z4047,(R u85 Z1104 85)⟩⟩,⟨⟨Z179,Z1562,(R (R u62 (R Z3181 u58 58) 62) u64 64),Z179⟩,⟨(R Z559 u79 79),(R u37 Z1913 37),Z3614,(R Z559 u79 79)⟩,⟨Z817,Z2261,Z3917,Z817⟩,⟨(R u85 Z1169 85),Z2541,Z4076,(R u85 Z1169 85)⟩⟩,⟨⟨Z400,(R (R Z1628 u28 28) u64 64),Z3297,Z400⟩,⟨(R Z617 u92 92),(R u101 Z1988 101),Z3716,(R Z617 u92 92)⟩,⟨Z934,(R u62 Z2343 62),Z3954,Z934⟩,⟨(R u57 Z1242 57),(R u52 (R u36 Z2664 36) 52),Z4119,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1449 21),Z2829,Z4145⟩,⟨Z496,(R Z1760 u100 100),Z3434,Z496⟩,⟨(R u15 Z731 15),(R u57 Z2074 57),Z3858,(R u15 Z731 15)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u15 Z2391 15),(R Z4026 u20 20),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1529,(R u122 (R u121 Z2981 121) 122),(R u65 Z125 65)⟩,⟨Z528,(R u101 Z1890 101),Z3525,Z528⟩,⟨(R u15 Z785 15),Z2205,Z3882,(R u15 Z785 15)⟩,⟨Z1128,Z2435,Z4055,Z1128⟩⟩,⟨⟨Z261,(R u15 Z1572 15),(R (R Z3233 u59 59) u64 64),Z261⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1935 101),Z3619,(R (R Z588 u28 28) u44 44)⟩,⟨Z821,(R Z2270 u100 100),Z3932,Z821⟩,⟨Z1191,(R (R (R Z2641 u113 113) u116 116) u123 123),Z4087,Z1191⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1632 u28 28) u64 64),(R (R Z3312 u120 120) u126 126),(R u1 Z408 1)⟩,⟨(R Z643 u5 5),(R u101 Z1998 101),Z3724,(R Z643 u5 5)⟩,⟨Z969,(R u62 Z2348 62),Z3960,Z969⟩,⟨(R (R Z1310 u28 28) u58 58),(R u101 (R u85 Z2736 85) 101),Z4125,(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1341,(R u62 Z2768 62),Z4133⟩,⟨Z462,(R Z1657 u92 92),Z3322,Z462⟩,⟨(R (R Z670 u69 69) u79 79),Z2019,Z3762,(R (R Z670 u69 69) u79 79)⟩,⟨Z982,(R Z2376 u126 126),Z4002,Z982⟩⟩,⟨⟨(R u65 Z68 65),Z1501,(R Z2856 u120 120),Z4153⟩,⟨Z509,(R u36 Z1774 36),Z3465,Z509⟩,⟨(R u15 Z746 15),(R (R Z2140 u44 44) u58 58),Z3864,(R u15 Z746 15)⟩,⟨Z1076,(R u15 Z2400 15),Z4034,Z1076⟩⟩,⟨⟨Z146,Z1554,(R u62 (R u57 Z3106 57) 62),Z146⟩,⟨Z541,(R u101 Z1896 101),Z3569,Z541⟩,⟨Z792,(R (R Z2222 u105 105) u123 123),Z3899,Z792⟩,⟨(R u21 Z1141 21),(R (R Z2461 u44 44) u64 64),Z4062,(R u21 Z1141 21)⟩⟩,⟨⟨Z288,Z1588,Z3247,Z288⟩,⟨Z600,(R u37 Z1961 37),Z3670,Z600⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2325 u105 105) u125 125),Z3939,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1216,(R u52 Z2649 52),(R Z4096 u120 120),Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1366 u28 28) u59 59),(R (R Z2803 u120 120) u126 126),(R Z4137 u120 120)⟩,⟨Z475,(R u37 (R u1 Z1678 1) 37),Z3331,Z475⟩,⟨Z694,Z2031,Z3816,Z694⟩,⟨Z1018,Z2383,Z4011,Z1018⟩⟩,⟨⟨(R u1 Z91 1),Z1512,(R u57 Z2925 57),Z4157⟩,⟨Z516,(R Z1814 u100 100),Z3498,Z516⟩,⟨(R u15 Z778 15),(R Z2165 u105 105),Z3874,(R u15 Z778 15)⟩,⟨(R u21 Z1083 21),Z2411,Z4042,(R u21 Z1083 21)⟩⟩,⟨⟨Z173,(R u15 Z1559 15),(R u62 Z3178 62),Z173⟩,⟨Z548,Z1905,Z3575,Z548⟩,⟨Z814,Z2255,Z3908,Z814⟩,⟨(R u85 Z1166 85),Z2485,Z4071,(R u85 Z1166 85)⟩⟩,⟨⟨(R u15 Z308 15),(R Z1605 u79 79),(R Z3262 u123 123),(R u15 Z308 15)⟩,⟨(R Z614 u92 92),Z1983,Z3710,(R Z614 u92 92)⟩,⟨Z920,(R u62 Z2335 62),Z3951,Z920⟩,⟨Z1225,(R u52 Z2658 52),Z4115,Z1225⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2815,Z4142⟩,⟨Z489,(R u36 Z1723 36),Z3341,Z489⟩,⟨Z720,(R (R Z2060 u100 100) u120 120),Z3835,Z720⟩,⟨(R (R Z1039 u92 92) u116 116),Z2388,(R Z4021 u20 20),(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z116 65),Z1517,(R u122 (R u121 Z2975 121) 122),Z4166⟩,⟨Z520,(R u52 (R u36 Z1830 36) 52),Z3519,Z520⟩,⟨(R u15 Z782 15),(R (R Z2194 u44 44) u59 59),Z3879,(R u15 Z782 15)⟩,⟨(R u85 Z1107 85),Z2420,Z4049,(R u85 Z1107 85)⟩⟩,⟨⟨Z181,(R u15 Z1563 15),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z181⟩,⟨Z565,(R u101 Z1932 101),Z3615,Z565⟩,⟨Z818,Z2262,Z3918,Z818⟩,⟨(R u85 Z1170 85),(R (R Z2590 u113 113) u116 116),Z4078,(R u85 Z1170 85)⟩⟩,⟨⟨Z403,(R (R Z1629 u28 28) u64 64),Z3300,Z403⟩,⟨Z618,(R u101 Z1995 101),Z3718,Z618⟩,⟨Z936,Z2344,Z3956,Z936⟩,⟨(R u57 Z1245 57),(R u37 (R u21 Z2710 21) 37),(R Z4120 u120 120),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1475 85),Z2849,Z4147⟩,⟨Z498,(R Z1761 u100 100),Z3437,Z498⟩,⟨(R u15 Z734 15),(R u57 Z2076 57),Z3859,(R u15 Z734 15)⟩,⟨(R u85 Z1060 85),(R u15 Z2392 15),(R Z4029 u20 20),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1540,Z3052,(R u65 Z126 65)⟩,⟨(R u15 Z529 15),(R u101 Z1891 101),Z3546,(R u15 Z529 15)⟩,⟨(R u15 Z786 15),Z2214,Z3883,(R u15 Z786 15)⟩,⟨(R u21 Z1130 21),(R (R Z2456 u44 44) u64 64),Z4056,(R u21 Z1130 21)⟩⟩,⟨⟨Z262,Z1580,(R (R Z3234 u59 59) u64 64),Z262⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1936 101),Z3620,(R (R Z589 u28 28) u44 44)⟩,⟨Z822,(R Z2271 u100 100),Z3933,Z822⟩,⟨Z1197,(R (R (R Z2642 u113 113) u116 116) u123 123),Z4088,Z1197⟩⟩,⟨⟨(R u65 Z434 65),Z1642,(R (R Z3314 u120 120) u126 126),(R u65 Z434 65)⟩,⟨Z650,(R u101 Z1999 101),Z3756,Z650⟩,⟨Z970,Z2359,(R Z3982 u20 20),Z970⟩,⟨(R (R Z1311 u28 28) u58 58),(R u101 (R u85 Z2742 85) 101),Z4128,(R (R Z1311 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1363 u28 28) u59 59),Z2776,Z4134⟩,⟨Z469,(R Z1658 u92 92),Z3325,Z469⟩,⟨Z671,Z2025,Z3763,Z671⟩,⟨Z983,(R Z2378 u126 126),Z4008,Z983⟩⟩,⟨⟨(R u65 Z69 65),Z1506,Z2862,(R Z4154 u120 120)⟩,⟨Z512,Z1808,Z3467,Z512⟩,⟨(R u15 Z747 15),(R (R Z2141 u44 44) u58 58),Z3866,(R u15 Z747 15)⟩,⟨(R u21 Z1077 21),(R u15 Z2401 15),Z4035,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 Z150 36),(R u15 Z1556 15),(R u62 (R u57 Z3111 57) 62),(R u36 Z150 36)⟩,⟨Z542,(R u101 Z1898 101),Z3570,Z542⟩,⟨Z795,Z2250,(R Z3900 u20 20),Z795⟩,⟨(R u21 Z1142 21),Z2482,Z4064,(R u21 Z1142 21)⟩⟩,⟨⟨Z289,Z1592,(R (R Z3258 u123 123) u125 125),Z289⟩,⟨Z606,(R u37 Z1971 37),Z3680,Z606⟩,⟨(R u85 (R u65 Z868 65) 85),Z2329,Z3944,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1219,(R u52 (R u36 Z2650 36) 52),Z4097,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1367 u59 59),Z2806,Z4138⟩,⟨Z478,(R u101 (R u65 Z1692 65) 101),Z3333,Z478⟩,⟨Z697,Z2046,Z3820,Z697⟩,⟨Z1021,Z2385,Z4012,Z1021⟩⟩,⟨⟨(R u1 Z102 1),(R u62 Z1513 62),(R u57 Z2928 57),Z4161⟩,⟨(R u15 Z517 15),(R u52 (R u36 Z1821 36) 52),Z3500,(R u15 Z517 15)⟩,⟨(R u15 Z779 15),Z2170,Z3875,(R u15 Z779 15)⟩,⟨(R u21 Z1085 21),Z2413,Z4045,(R u21 Z1085 21)⟩⟩,⟨⟨Z175,Z1560,(R (R u62 (R Z3179 u58 58) 62) u64 64),Z175⟩,⟨Z554,(R u37 Z1906 37),Z3578,Z554⟩,⟨Z815,Z2256,(R Z3914 u120 120),Z815⟩,⟨(R u85 Z1167 85),Z2486,Z4074,(R u85 Z1167 85)⟩⟩,⟨⟨Z333,Z1606,(R (R Z3263 u123 123) u125 125),Z333⟩,⟨(R Z615 u92 92),(R u101 Z1985 101),Z3713,(R Z615 u92 92)⟩,⟨Z922,(R u62 Z2341 62),Z3952,Z922⟩,⟨(R Z1231 u120 120),(R u52 (R u36 Z2659 36) 52),Z4116,(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1392 u92 92) u123 123),Z2823,Z4143⟩,⟨Z491,(R u36 Z1726 36),Z3432,Z491⟩,⟨Z722,(R u57 Z2067 57),Z3840,Z722⟩,⟨(R (R Z1040 u92 92) u116 116),(R u15 Z2389 15),(R Z4023 u20 20),(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z117 65),(R u62 Z1518 62),(R u122 (R u121 Z2976 121) 122),(R u65 Z117 65)⟩,⟨Z521,(R u37 (R Z1888 u5 5) 37),Z3521,Z521⟩,⟨(R u15 Z783 15),(R (R Z2195 u44 44) u59 59),Z3880,(R u15 Z783 15)⟩,⟨(R u85 Z1111 85),Z2425,Z4050,(R u85 Z1111 85)⟩⟩,⟨⟨Z184,(R u15 Z1570 15),Z3211,Z184⟩,⟨Z566,(R u101 Z1933 101),Z3616,Z566⟩,⟨Z819,Z2265,Z3929,Z819⟩,⟨(R u85 Z1171 85),Z2594,Z4084,(R u85 Z1171 85)⟩⟩,⟨⟨Z404,(R Z1630 u64 64),Z3309,Z404⟩,⟨(R u15 Z621 15),(R u101 Z1996 101),Z3719,(R u15 Z621 15)⟩,⟨Z956,(R u62 Z2345 62),(R Z3957 u120 120),Z956⟩,⟨Z1288,(R u37 (R u21 Z2716 21) 37),Z4121,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1481 85),Z2850,Z4149⟩,⟨Z500,Z1765,Z3439,Z500⟩,⟨(R u15 Z736 15),(R u57 Z2080 57),Z3860,(R u15 Z736 15)⟩,⟨(R u85 Z1062 85),(R u15 Z2395 15),(R (R Z4030 u20 20) u120 120),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1543,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u65 Z129 65)⟩,⟨(R u15 Z530 15),(R u101 Z1892 101),Z3563,(R u15 Z530 15)⟩,⟨(R u15 Z787 15),(R (R Z2217 u105 105) u123 123),Z3885,(R u15 Z787 15)⟩,⟨(R u21 Z1131 21),(R Z2457 u44 44),Z4057,(R u21 Z1131 21)⟩⟩,⟨⟨Z284,Z1583,(R (R Z3236 u59 59) u64 64),Z284⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1938 101),Z3663,(R (R Z590 u28 28) u44 44)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2273 u100 100),Z3935,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1202,(R (R (R Z2644 u113 113) u116 116) u123 123),Z4089,Z1202⟩⟩,⟨⟨(R u65 Z443 65),(R Z1653 u92 92),Z3317,(R u65 Z443 65)⟩,⟨Z651,(R u101 Z2000 101),Z3758,Z651⟩,⟨Z971,Z2368,Z3998,Z971⟩,⟨(R (R Z1312 u28 28) u58 58),Z2753,(R Z4129 u120 120),(R (R Z1312 u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
