import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s2751260 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3288703017) (lf 59930430971941) (lf 13087506460)) (node (lf 1171471) (lf 69823216705591) (lf 2056403) (lf 125356540198966)) (node (lf 7896026202252887867526) (lf 1794255) (lf 3359031) (lf 7896026202252887867526)) (node (lf 8412490009117514285188) (lf 120960574963908) (lf 3342703) (lf 8412490009117514285188))) (node (node (lf 4630814725) (lf 12550856883) (lf 13208364209366475784230) (lf 1597475)) (node (lf 10403094675) (lf 1859779) (lf 1720444884831944766) (lf 1925187)) (node (lf 1286173) (lf 15906611405) (lf 3293509) (lf 1286173)) (node (lf 6715398561535624495238) (lf 1794139) (lf 3539325) (lf 6715398561535624495238))) (node (node (lf 4765048839) (lf 12819292327) (lf 1925347) (lf 1335420)) (node (lf 117108257235091) (lf 1630279) (lf 3383707) (lf 14362173526)) (node (lf 6509830173) (lf 1712209) (lf 3490133) (lf 6509830173)) (node (lf 876591) (lf 68725987057749) (lf 116557896908816) (lf 876591))) (node (node (lf 9731907719) (lf 16845856923) (lf 16040911055) (lf 12080144436)) (node (lf 47830433718291) (lf 13356277897) (lf 3408169) (lf 15436054630)) (node (lf 1368227) (lf 5839151123) (lf 3539297) (lf 1368227)) (node (lf 3288719399) (lf 69825364418639) (lf 13087473688) (lf 3288719399)))) (node (node (node (lf 1597573) (lf 11879702673) (lf 13134568226422339960868) (lf 125354795368476)) (node (lf 13892706439) (lf 105015844192430) (lf 137454121795762) (lf 12214829110)) (node (lf 1261025489527685140) (lf 5436448837) (lf 3506487) (lf 1261025489527685140)) (node (lf 25841275035655) (lf 1761367) (lf 3506547) (lf 25841275035655))) (node (node (lf 13221568645) (lf 1482805) (lf 130857387704486) (lf 14362001443)) (node (lf 7748434236364146507923) (lf 11953868503918561476612) (lf 3227907) (lf 1032259)) (node (lf 990878240020267148) (lf 6376005711) (lf 3342663) (lf 990878240020267148)) (node (lf 57727649128487) (lf 14967087323) (lf 3441023) (lf 57727649128487))) (node (node (lf 13355786375) (lf 1499305) (lf 13429720636300764741676) (lf 100066832859176)) (node (lf 86321931657349) (lf 12027736546106338197510) (lf 3522833) (lf 15301640288)) (node (lf 6509830161) (lf 1712335) (lf 3424599) (lf 6509830161)) (node (lf 1532077) (lf 68725718556749) (lf 126453501706256) (lf 1532077))) (node (node (lf 9731907717) (lf 434221) (lf 1958125) (lf 12080382004)) (node (lf 47832446984211) (lf 114362498449544) (lf 3162411) (lf 1032299)) (node (lf 29140078370853) (lf 14295916691) (lf 3424613) (lf 29140078370853)) (node (lf 4228243471) (lf 53332690051105) (lf 125354526933016) (lf 4228243471)))) (node (node (node (lf 1335443) (lf 3959857203) (lf 125909249589412) (lf 10469998620)) (node (lf 82209907429036952849072136) (lf 1597507) (lf 8523833435) (lf 14362001475)) (node (lf 10268893333) (lf 6241755205) (lf 3408193) (lf 10268893333)) (node (lf 56627600613383) (lf 1540278906820018198) (lf 3187075) (lf 56627600613383))) (node (node (lf 13221666949) (lf 12148056213) (lf 197919140266084) (lf 15301640227)) (node (lf 46732801122323) (lf 13758931077) (lf 3326211) (lf 125358553464916)) (node (lf 855771900466610318) (lf 7449862223) (lf 3293515) (lf 855771900466610318)) (node (lf 10920940892388331929636) (lf 16846151899) (lf 83572547584016) (lf 10920940892388331929636))) (node (node (lf 13356032135) (lf 1384601) (lf 15906480301) (lf 117659019165736)) (node (lf 117110136316053) (lf 15503909063) (lf 3408153) (lf 1015904)) (node (lf 88521223381137) (lf 14027432081) (lf 3359067) (lf 88521223381137)) (node (lf 401453) (lf 121510666272924) (lf 9664708624) (lf 401453))) (node (node (lf 11342651529) (lf 1024045) (lf 130857723101360) (lf 15772057652)) (node (lf 14429659287) (lf 745549) (lf 3326251) (lf 14429659287)) (node (lf 55528088969221) (lf 8043744303020015894674) (lf 3457383) (lf 55528088969221)) (node (lf 11745419407) (lf 1585320401323032608) (lf 10201563160) (lf 11745419407)))) (node (node (node (lf 1409359877) (lf 92484965266054652776169490) (lf 61029808136231) (lf 12080021539)) (node (lf 7674638256168252833928) (lf 811075) (lf 138004414546106) (lf 15301640259)) (node (lf 1270046982634954770) (lf 15906513101) (lf 3522881) (lf 1270046982634954770)) (node (lf 127005875314855) (lf 122060220809414) (lf 3416479) (lf 127005875314855))) (node (node (lf 4764803079) (lf 1396149973036711958) (lf 876643) (lf 1925155)) (node (lf 46732801155093) (lf 125908377247941) (lf 3457285) (lf 14228111444)) (node (lf 999903581216882830) (lf 16040714439) (lf 3342673) (lf 999903581216882830)) (node (lf 11879653543) (lf 53332555817045) (lf 98965710602256) (lf 11879653543))) (node (node (lf 22541666164741) (lf 4228341811) (lf 69826438291503) (lf 15771959336)) (node (lf 117110136283269) (lf 118211393151111) (lf 3522841) (lf 15301836900)) (node (lf 319523) (lf 5839167571) (lf 3408225) (lf 319523)) (node (lf 11879686309) (lf 53332690001999) (lf 92369177608216) (lf 11879686309))) (node (node (lf 95118293082253) (lf 8523341883) (lf 811091) (lf 13087719478)) (node (lf 118209782145171) (lf 1679555) (lf 3391797) (lf 118209782145171)) (node (lf 125905424130181) (lf 1531270608053633044) (lf 3309933) (lf 125905424130181)) (node (lf 16040452239) (lf 15504023779) (lf 92369446043676) (lf 16040452239))))) (node (node (node (node (lf 1106053) (lf 3288702993) (lf 59930162274341) (lf 116558702215196)) (node (lf 9731956871) (lf 69823216672815) (lf 1859795) (lf 126456051843126)) (node (lf 1253401) (lf 1794243) (lf 3408183) (lf 1253401)) (node (lf 8412526037914533249156) (lf 120960574963860) (lf 3482023) (lf 8412526037914533249156))) (node (node (lf 78582687194285503361908741) (lf 12282388627) (lf 127008828350631) (lf 1335363)) (node (lf 12013707411) (lf 1613893) (lf 1720444884026638398) (lf 1597547)) (node (lf 720662262378037388) (lf 8707854109071898083468) (lf 3342661) (lf 720662262378037388)) (node (lf 8486285992611741450374) (lf 6376104027) (lf 3359103) (lf 8486285992611741450374))) (node (node (lf 79187223900077411688054791) (lf 12282290327) (lf 2056427) (lf 1032227)) (node (lf 99516339626131) (lf 56630687948871) (lf 3178761) (lf 15772336214)) (node (lf 2214797329) (lf 53331750412305) (lf 3539285) (lf 2214797329)) (node (lf 10994736881380318609442) (lf 53332555767837) (lf 117657408552976) (lf 10994736881380318609442))) (node (node (lf 10268778631) (lf 1126004372998078618) (lf 16040911023) (lf 13087703092)) (node (lf 30238247673863) (lf 14027366537) (lf 3424553) (lf 15436071014)) (node (lf 1466531) (lf 6107586579) (lf 3342691) (lf 1466531)) (node (lf 4228259887) (lf 14967070935) (lf 116558433779736) (lf 4228259887)))) (node (node (node (lf 1204359) (lf 11879686289) (lf 125909316706469) (lf 126454307012636)) (node (lf 927837190414786694) (lf 516145) (lf 8523849851) (lf 12214845494)) (node (lf 1261021641035644936) (lf 6241787981) (lf 3522871) (lf 1261021641035644936)) (node (lf 56628003282983) (lf 52232641372183) (lf 3539315) (lf 56628003282983))) (node (node (lf 11074117765) (lf 1387137825643986964) (lf 127008761233574) (lf 14362632278)) (node (lf 1220629) (lf 11953940561512599404548) (lf 3252619) (lf 1597566)) (node (lf 990879889489035404) (lf 7449747535) (lf 3162443) (lf 990879889489035404)) (node (lf 57727112241161) (lf 14832853203) (lf 3473791) (lf 57727112241161))) (node (node (lf 13355835527) (lf 1499289) (lf 13429788191944845393964) (lf 11274838056)) (node (lf 99516339658901) (lf 14430101703) (lf 3178773) (lf 15435874400)) (node (lf 10805813401) (lf 14027448465) (lf 3473751) (lf 10805813401)) (node (lf 1532079) (lf 121510733455517) (lf 9664552976) (lf 1532079))) (node (node (lf 10268778629) (lf 434205) (lf 1958097) (lf 125356405981236)) (node (lf 47832446984199) (lf 13289160840) (lf 3195179) (lf 1925246)) (node (lf 55528357437477) (lf 14698602707) (lf 3539301) (lf 55528357437477)) (node (lf 7449600047) (lf 1585320401457348688) (lf 126454038577176) (lf 7449600047)))) (node (node (node (lf 1597587) (lf 3557187603) (lf 129757741613220) (lf 10470015004)) (node (lf 7674566190327676371080) (lf 565315) (lf 8523833403) (lf 14362894422)) (node (lf 10805780629) (lf 7315497029) (lf 3440961) (lf 10805780629)) (node (lf 56628540203047) (lf 1540282755446259734) (lf 3219847) (lf 56628540203047))) (node (node (lf 13221798021) (lf 99517749035156) (lf 1925227) (lf 15302156388)) (node (lf 46731190542357) (lf 15369674949) (lf 3350935) (lf 126458065109076)) (node (lf 999887088542466190) (lf 14027448519) (lf 3342667) (lf 999887088542466190)) (node (lf 10920940888539839889416) (lf 14967070875) (lf 9663963152) (lf 10920940888539839889416))) (node (node (lf 1122313) (lf 100067639099544) (lf 1067481769849749676) (lf 11275075624)) (node (lf 99516339626117) (lf 14430036103) (lf 3424537) (lf 1032288)) (node (lf 88521156264080) (lf 14027432081) (lf 3391835) (lf 88521156264080)) (node (lf 7315267629) (lf 1826911) (lf 85772107743256) (lf 7315267629))) (node (node (lf 6198790635083801870468) (lf 1024029) (lf 1007715) (lf 12080611380)) (node (lf 118207768879239) (lf 745551) (lf 3178801) (lf 118207768879239)) (node (lf 88255274378863047984037892) (lf 1744981) (lf 3539303) (lf 88255274378863047984037892)) (node (lf 16040452263) (lf 1859683) (lf 10201579544) (lf 16040452263)))) (node (node (node (lf 2483101701) (lf 12282405043) (lf 13208364209916567371846) (lf 12080930868)) (node (lf 1543675923) (lf 1614019) (lf 1711436586065690716) (lf 15302418532)) (node (lf 10537361555) (lf 14832738501) (lf 3547567) (lf 10537361555)) (node (lf 127004935774343) (lf 122060220809366) (lf 3441021) (lf 127004935774343))) (node (node (lf 1543626759) (lf 1396146124410372118) (lf 1007723) (lf 1335403)) (node (lf 46732801122309) (lf 125907840311429) (lf 3514795) (lf 14362083414)) (node (lf 1318945) (lf 16040845519) (lf 3375445) (lf 1318945)) (node (lf 11342766217) (lf 68725987057755) (lf 100065222246416) (lf 11342766217))) (node (node (lf 22541666230281) (lf 12819325083) (lf 69826438094895) (lf 11275305000)) (node (lf 6641530511650192507012) (lf 127008023044231) (lf 3293467) (lf 15301853284)) (node (lf 417827) (lf 6107603027) (lf 3440993) (lf 417827)) (node (lf 11611185293) (lf 69825498701911) (lf 98966247473176) (lf 11611185293))) (node (node (lf 112710479126669) (lf 4228309039) (lf 811059) (lf 116560447045686)) (node (lf 14429642887) (lf 1794253) (lf 3473717) (lf 14429642887)) (node (lf 125906229502117) (lf 1531274456545656852) (lf 3342701) (lf 125906229502117)) (node (lf 1450033) (lf 8634112179769926238370) (lf 98966515908636) (lf 1450033))))) (node (node (node (node (lf 1204357) (lf 3288670225) (lf 13134568226422340206628) (lf 117658213859356)) (node (lf 11745239183) (lf 12819325111) (lf 1859763) (lf 12214689846)) (node (lf 18143619768341) (lf 1053962173398220994) (lf 3424567) (lf 18143619768341)) (node (lf 1368103) (lf 117112082825364) (lf 3359091) (lf 1368103))) (node (node (lf 10000343173) (lf 12550824083) (lf 131407143297191) (lf 1597603)) (node (lf 12013723795) (lf 55531042086981) (lf 3162371) (lf 1015875)) (node (lf 8117288054694580748428) (lf 1695823) (lf 3211591) (lf 8117288054694580748428)) (node (lf 1384489) (lf 6376087635) (lf 3383707) (lf 1384489))) (node (node (lf 10134560903) (lf 855784546461073558) (lf 1941613) (lf 1335422)) (node (lf 117108525670547) (lf 56630687883271) (lf 3326221) (lf 14362312790)) (node (lf 53328528744465) (lf 53331750395921) (lf 3359063) (lf 53328528744465)) (node (lf 1433773) (lf 68725987057741) (lf 9664462864) (lf 1433773))) (node (node (lf 11342520455) (lf 483381) (lf 131407143362735) (lf 116560312827956)) (node (lf 47830433718279) (lf 13960265924) (lf 3457321) (lf 1015915)) (node (lf 1859747) (lf 14430150867) (lf 3375461) (lf 1859747)) (node (lf 7449485359) (lf 14967038159) (lf 117657945423896) (lf 7449485359)))) (node (node (node (lf 1335431) (lf 1466419) (lf 129757741859012) (lf 10469859356)) (node (lf 1187857) (lf 516129) (lf 8389615707) (lf 14227767363)) (node (lf 1261025489527685128) (lf 7315529805) (lf 3350935) (lf 1261025489527685128)) (node (lf 30239321546759) (lf 1540282755446358086) (lf 3252619) (lf 30239321546759))) (node (node (lf 13221601413) (lf 12148170917) (lf 130857387475110) (lf 786467)) (node (lf 29138736029715) (lf 14295867589) (lf 3260675) (lf 117661971955796)) (node (lf 14966595739) (lf 6375989319) (lf 3195211) (lf 14966595739)) (node (lf 57727649128457) (lf 16846135515) (lf 3506559) (lf 57727649128457))) (node (node (lf 11208417415) (lf 1482921) (lf 15906676941) (lf 13087604776)) (node (lf 117108525703317) (lf 15503843527) (lf 3277079) (lf 876640)) (node (lf 10805813393) (lf 14027448465) (lf 3490135) (lf 10805813393)) (node (lf 1925295) (lf 121510330736797) (lf 15771762704) (lf 1925295))) (node (node (lf 11342520453) (lf 1024053) (lf 1941713) (lf 126455917625396)) (node (lf 10256777044238822162438) (lf 13960265864) (lf 3244331) (lf 1032316)) (node (lf 29139809902597) (lf 14430134419) (lf 3359079) (lf 29139809902597)) (node (lf 11879702695) (lf 1585320401457348640) (lf 10201423896) (lf 11879702695)))) (node (node (node (lf 873787397950718084) (lf 3959873587) (lf 1892455) (lf 11274616867)) (node (lf 7674638256168252850316) (lf 581699) (lf 8255135803) (lf 786499)) (node (lf 10268876937) (lf 14027432133) (lf 3473729) (lf 10268876937)) (node (lf 56628540137479) (lf 12617996332616565440534) (lf 3375485) (lf 56628540137479))) (node (node (lf 1105927) (lf 1499191) (lf 893035) (lf 15435874339)) (node (lf 29138736029701) (lf 14295801989) (lf 3416479) (lf 15772319828)) (node (lf 999903581619568790) (lf 14966989007) (lf 3178833) (lf 999903581619568790)) (node (lf 10920940892388331929608) (lf 14698569883) (lf 10939924496) (lf 10920940892388331929608))) (node (node (lf 13745036271623) (lf 516155) (lf 1957999) (lf 126455112319016)) (node (lf 117108525670533) (lf 15503777927) (lf 3473689) (lf 15301697636)) (node (lf 1335331) (lf 1712273) (lf 3318163) (lf 1335331)) (node (lf 3020201997) (lf 53332690034775) (lf 10200834072) (lf 3020201997))) (node (node (lf 9887797121271134789636) (lf 1564735) (lf 1007699) (lf 12080627764)) (node (lf 12282159251) (lf 12175328519692063703106) (lf 3227955) (lf 12282159251)) (node (lf 125905692598437) (lf 1531274456545771588) (lf 3342697) (lf 125905692598437)) (node (lf 12819226767) (lf 6913040483) (lf 10469269532) (lf 12819226767)))) (node (node (node (lf 4630585349) (lf 12550840499) (lf 13208364209916567371814) (lf 12214255651)) (node (lf 1812111379) (lf 1630403) (lf 1720444884832075870) (lf 15435874371)) (node (lf 14698127515) (lf 15906480325) (lf 3178821) (lf 14698127515)) (node (lf 127005875364007) (lf 118211594469526) (lf 3473789) (lf 127005875364007))) (node (node (lf 2617434119) (lf 1396149973036613654) (lf 1941739) (lf 1925283)) (node (lf 83417800140907063963435012) (lf 125908377182341) (lf 3547567) (lf 125358687682646)) (node (lf 2214830105) (lf 16040714383) (lf 3391829) (lf 2214830105)) (node (lf 11342749833) (lf 68725718605909) (lf 9664225296) (lf 11342749833))) (node (node (lf 9740061023700435124228) (lf 16845889723) (lf 13503516619794991923246) (lf 11275321384)) (node (lf 1237015) (lf 8486466157489704943750) (lf 3178789) (lf 15435915366)) (node (lf 811043) (lf 5704933395) (lf 3490145) (lf 811043)) (node (lf 15906218149) (lf 69825498701903) (lf 100065759117336) (lf 15906218149))) (node (node (lf 112710479093893) (lf 8523341879) (lf 679987) (lf 117659958689846)) (node (lf 14429905047) (lf 1925325) (lf 3506485) (lf 14429905047)) (node (lf 125906229436549) (lf 121510330785989) (lf 3211631) (lf 125906229436549)) (node (lf 3288719401) (lf 1876069) (lf 100066027552796) (lf 3288719401))))) (node (node (node (node (lf 1335429) (lf 11215841098488869093392) (lf 13134550210374361710628) (lf 10469769244)) (node (lf 13892722831) (lf 12819292335) (lf 1728691) (lf 15772074038)) (node (lf 13745439023113) (lf 1679437) (lf 3473719) (lf 13745439023113)) (node (lf 30239724216359) (lf 120960574849172) (lf 3391859) (lf 30239724216359))) (node (node (lf 11074084997) (lf 6863008549520194945170) (lf 130857387704518) (lf 14228414548)) (node (lf 14161240211) (lf 55531042021381) (lf 3187075) (lf 1597564)) (node (lf 990879889489084564) (lf 5436465223) (lf 3227975) (lf 990879889489084564)) (node (lf 22542605918217) (lf 104576584825608357357961242) (lf 3408255) (lf 22542605918217))) (node (node (lf 11208302727) (lf 1499317) (lf 68726792429645) (lf 98967321215016)) (node (lf 117110136283283) (lf 12027664488512300269574) (lf 3457297) (lf 14362329174)) (node (lf 6509830169) (lf 1513254010252525584) (lf 3408215) (lf 6509830169)) (node (lf 1417379) (lf 68725987057693) (lf 125353990062096) (lf 1417379))) (node (node (lf 84122371432581) (lf 1024059) (lf 1076488969238724782) (lf 117659824472116)) (node (lf 47832447000599) (lf 114362498449544) (lf 3522857) (lf 1925244)) (node (lf 1351717) (lf 14698586323) (lf 3391845) (lf 1351717)) (node (lf 4228243495) (lf 122610177982670) (lf 10201333784) (lf 4228243495)))) (node (node (node (lf 1597575) (lf 3691421747) (lf 129757741858980) (lf 15771861020)) (node (lf 82208726765350394861289480) (lf 175926021586976) (lf 8389615675) (lf 14228676692)) (node (lf 1261025489527668744) (lf 5436448781) (lf 3375425) (lf 1261025489527668744)) (node (lf 56628540153895) (lf 1540282755446358038) (lf 3449251) (lf 56628540153895))) (node (node (lf 11074183301) (lf 12148170901) (lf 57731273498665) (lf 1335392)) (node (lf 46730922074131) (lf 15369609413) (lf 3293443) (lf 14227865684)) (node (lf 14966841487) (lf 7449731143) (lf 3244363) (lf 14966841487)) (node (lf 10920688686960707141640) (lf 14832853147) (lf 3539327) (lf 10920688686960707141640))) (node (node (lf 13355901063) (lf 1482905) (lf 15906676909) (lf 116559507521576)) (node (lf 117108257235077) (lf 13893165191) (lf 3375385) (lf 1925216)) (node (lf 10805780625) (lf 1712333) (lf 3539287) (lf 10805780625)) (node (lf 1053944579064430754) (lf 121510666338508) (lf 9664692240) (lf 1053944579064430754))) (node (node (lf 10268844169) (lf 368669) (lf 1712305) (lf 12080472116)) (node (lf 118207768879251) (lf 13960249480) (lf 3309867) (lf 118207768879251)) (node (lf 55528894308389) (lf 14698569875) (lf 3424615) (lf 55528894308389)) (node (lf 12819226791) (lf 1585320401457250336) (lf 15771828248) (lf 12819226791)))) (node (node (node (lf 1089541) (lf 3691405331) (lf 61029808365639) (lf 11275624488)) (node (lf 7674638256168252850312) (lf 680003) (lf 16846119099) (lf 1597536)) (node (lf 720660063086346376) (lf 14832771277) (lf 3506497) (lf 720660063086346376)) (node (lf 127005338443943) (lf 122609976533143) (lf 3391869) (lf 127005338443943))) (node (node (lf 1543577607) (lf 1396149973036711974) (lf 909419) (lf 15436374118)) (node (lf 46730922074117) (lf 15369543813) (lf 3449251) (lf 14228095060)) (node (lf 999903581619536014) (lf 16040730831) (lf 3211601) (lf 999903581619536014)) (node (lf 10920940892388331913224) (lf 1810525) (lf 92368640737296) (lf 10920940892388331913224))) (node (node (lf 22541666164743) (lf 1007675) (lf 69826438291535) (lf 11275165736)) (node (lf 117110136348821) (lf 127008023109831) (lf 3490073) (lf 15772450916)) (node (lf 303139) (lf 1728595) (lf 3375457) (lf 303139)) (node (lf 892973) (lf 69825498701915) (lf 10939990040) (lf 892973))) (node (node (lf 86321394720901) (lf 4228341815) (lf 1007667) (lf 12214362166)) (node (lf 14429642899) (lf 1695949) (lf 3375413) (lf 14429642899)) (node (lf 125906229469349) (lf 1531274456545771540) (lf 3178861) (lf 125906229469349)) (node (lf 16040583343) (lf 106993846205060452603936802) (lf 10940022812) (lf 16040583343)))) (node (node (node (lf 4630683653) (lf 12148170899) (lf 13208337187768711561254) (lf 12215148598)) (node (lf 10134659219) (lf 1728707) (lf 1720444884832075838) (lf 15436636262)) (node (lf 120407060603027) (lf 13758931085) (lf 3227973) (lf 120407060603027)) (node (lf 127005875298439) (lf 122060220711062) (lf 3506557) (lf 127005875298439))) (node (node (lf 4764917767) (lf 12282388647) (lf 1958123) (lf 1015843)) (node (lf 86321931657363) (lf 8412670172895966150788) (lf 3358983) (lf 126458199326806)) (node (lf 53328528777241) (lf 8781650092566125265038) (lf 3424597) (lf 53328528777241)) (node (lf 792726454291169416) (lf 53332555767885) (lf 13087408144) (lf 792726454291169416))) (node (node (lf 84122371432583) (lf 12550824091) (lf 13503584176538449985582) (lf 100067638165556)) (node (lf 30238247673875) (lf 14027382981) (lf 3375401) (lf 15772467302)) (node (lf 1351843) (lf 6107619411) (lf 3514795) (lf 1351843)) (node (lf 1433647) (lf 69825364451415) (lf 10201096216) (lf 1433647))) (node (node (lf 112711552966797) (lf 8523341871) (lf 1666398938913718322) (lf 12214599734)) (node (lf 118209782145159) (lf 1695939) (lf 3522869) (lf 118209782145159)) (node (lf 6641602578041397330052) (lf 121510330671253) (lf 3285391) (lf 6641602578041397330052)) (node (lf 3288719377) (lf 59930430971973) (lf 10469531676) (lf 3288719377))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bbe16183d90719 0x1bc602f80670029 0x1bce269858f0ab5 0xe3a37ac48b0941) (w 0x11d41ba46f786b2 0x11d425046f98936 0x159e2cc85668df7 0x133c26085450725)) (q (w 0x1bfe2d285448dfb 0x133c380c5a50a01 0x83c08482390e07 0x165a383c0b90e0b) (w 0x126c2ac87098b32 0x111c1e2870b87da 0x15c02c80008e1b 0xa0c0c382368e1f))) (q (q (w 0x137427681730386 0x129425484a70956 0x7e404541738002 0x1376242842883f3) (w 0x133a388c0e70211 0x1c561c787138dfe 0x1c5e25084770471 0x12dc25d85a90a12)) (q (w 0xe3a38cc5490a9a 0x31400a471b88fa 0x1c761c083830062 0xe6a38fc35906ed) (w 0x16942d1472181e2 0x48a392c5950e47 0xe12393c11b0186 0x1cae06c8729856a)))) (q (q (q (w 0x168c396c5a50aad 0x11fa398c3ef0e5f 0x152a2c2c4c10b0a 0x14f22a5c5710b06) (w 0x1cd62ac87338b32 0xe34396c72d0a89 0x15762af855c8e6f 0x14fa39cc2d10739)) (q (w 0x11d424e473b8b1e 0x93c12886468e7b 0x1d06169839e8e7f 0x143a3a1c27d0941) (w 0x1c0428747458b4a 0x1d2614782370e8f 0x1d2e2fd80d10c05 0x8da3a6c2ad070d))) (q (q (w 0x83c115474f8a02 0x13bc2aa85308ea3 0x523a9c1c305ea 0xb4c00a4755818e) (w 0x70c25984f08eaf 0x1d6637d838c89e3 0x19923adc14b022d 0x1d2e3a580cb019a)) (q (w 0x1d761e583cd0609 0x1d7e175831505d9 0x13f23b0c59909f1 0xde411585410abe) (w 0x1d96169839c8ec7 0x15022d1c7450b45 0xa743ab45418abe 0x1d5e2d2856c8e8b))))) (q (q (q (q (w 0xde23b3c4910941 0x13bc0e1476988fa 0x1dae37d838e89df 0x1db626085010475) (w 0x1d5238ec75d0e39 0x9c119475581b2 0xab41c3831705de 0xd9c1b48305002a)) (q (w 0xeb4244475d890e 0x54182821f0edf 0xe141c182b5055a 0xe1a3aac7550eba) (w 0x541e682ad01aa 0x1c741b38369060a 0x1d361e6874c8e3b 0x12623aec06f022d))) (q (q (w 0x72e0e681cb0762 0x1992378c11b0de1 0x17723b8c5e3049e 0x197a3b9c5db048e) (w 0x1dce3b9824b049e 0x523bac27d046d 0x144a3bbc0c9017e 0x10423bcc4e30b1e)) (q (w 0x125c244477b8566 0x1dfe1a782ee8efb 0x5843aa4781855a 0x1d5413585da8eab) (w 0xa74166871d0ba6 0x17bc211805102c2 0x16a42a687588f07 0x141428484b70976)))) (q (q (q (w 0x1d6613e83db046e 0x16a43c2c58f0a91 0x11f43a18787871a 0x1d661ed875908ee) (w 0x14162d4858f0a09 0x12a23c4c4a1046e 0x4276878b8b1a 0x138e2c784e28f1b)) (q (w 0xbd4000878b0a5d 0x1e3e2c6852e8f17 0x1d3a3c8c3db0719 0x9f43a4474f8982) (w 0x1e4e13e828e8e93 0x8da3cac47b046d 0x5bc2034797841e 0x1e6e39784a08f33))) (q (q (w 0x4dc099825b0511 0xa2625984b084b7 0x8da258c21f0151 0x1222259c37508fa) (w 0x15741f5479d8442 0x157c2a6479f8b5a 0x6c23d1c5090f43 0xa3437a47a582de)) (q (w 0x12dc2ab85a907da 0xe342a285490982 0x17c41ed83c1051b 0xb442f283590be6) (w 0x15263c185e30582 0xa361e083590519 0x1e5a04ec09d0231 0x9f43c4478384fa)))))) (q (q (q (q (q (w 0x1ea60b3822a8f4f 0xe3239bc73707d9 0x6e40d047ab86b2 0x1e8c11d41b983da) (w 0x136625e84d88f47 0xf8c1cd47ad821e 0xdec39d859a8f5f 0x104422282a30936)) (q (w 0x12a4000473b881e 0xf6c14647b18956 0x126c23b823a851b 0x1ed602d810c8f67) (w 0x12dc280853f0965 0x12ce2ca859b0982 0x11c23dbc4f10b01 0x126c3dcc341088a))) (q (q (w 0x15642cd87bb87e2 0x14f429f84b5096e 0x16543dd453f8782 0x126a3ddc3c10aae) (w 0x7ec14747bd8626 0x139a3ddc50f0f76 0x12f428544e7897a 0x1efe0cb81ce8a17)) (q (w 0x13fa3a8c0b90ea1 0x1e340e144bd897a 0x1e36136864689ff 0xbd23e0c4ed0385) (w 0x14c087452f8a5e 0x13e42cc84d08f87 0x14f43b4822a8f8b 0x159c27044f989f2)))) (q (q (q (w 0x1f1e05c822a8ed3 0x12823e4c513051d 0x1f363ba87cb88ee 0x1f3e11e87030219) (w 0xde43e8c73309a1 0x129c25280008fa7 0x133c0a3810c894b 0x39c1c885450982)) (q (w 0x5341aa8096894f 0x4242e780b30c22 0x51c02d81f103da 0x133c126865b0342) (w 0x39c1c885450982 0x1440b082c10d12 0x1a24253805306b2 0xd642a482c1048e))) (q (q (w 0x13da253c2d10d8a 0x39c3a883910dfe 0x160c27247d586b2 0x1bb23ebc4d509cb) (w 0xbba3ecc2c10f22 0x14c02d85cf06aa 0x133c27c810f0546 0x15142a384c1096a)) (q (w 0x66432d81470fb2 0xd6416087d50d12 0x1c4c1c844f98172 0x1f561ac80e70e22) (w 0x53424483b10269 0x54308836f023e 0xb3415b826b060a 0x1344087805b0b9e))))) (q (q (q (q (w 0xc741bc853d096a 0x1b64208840f0546 0x90411f865b02de 0x1f5434481990486) (w 0x584160829d028e 0xd64373842300a2 0x19cc27c81670172 0x152416886c5094e)) (q (w 0x6661e183ec823f 0xe4a1d8c7a30721 0x1d6433a44a781ba 0x10d40eb875289f3) (w 0x11dc10a827b0936 0xf641ea830902b6 0xfc411d823d0526 0x1654284837507da))) (q (q (w 0x130425d853b0aae 0x39c1c885450a9a 0x12ee0a383590782 0x1a2a29ec2730c25) (w 0xb0425d8675048e 0x1f4408444bb830a 0xa3425d454586ee 0x1eea25dc26d0582)) (q (w 0x1b1c13e87750e02 0x934333454d828e 0xb4408f84bb04da 0x14fc1bb47bb8a92) (w 0x51c1e0847708fa 0x153424586c68a7f 0x1eec0d081ed0a7e 0x1440c281610cfa)))) (q (q (q (w 0xb4408f84bb084a 0x9cc302453f8a92 0x199c123853e8a9b 0xb4408f84bb04da) (w 0x9340d0453f8a92 0x1ee43d947bb82c2 0x12dc280855b07e2 0x43426784d30982)) (q (w 0x12a4387800101c6 0x99c0e184ed0956 0x1a441e0859704e2 0x12de0a386c10c52) (w 0x4260c0e30219 0x13b425584a90e1e 0x134413882670386 0x19440a384b7096a))) (q (q (w 0x1eec0ef81ed032e 0x2bc05b82470cfa 0x1b0413686670a7e 0x61425d86910c52) (w 0xb442a4842500a2 0x163c269411f823e 0x6e20efc513032f 0xd643c841b982c2)) (q (w 0x117413c87b683db 0x109624e84a103d6 0x12a608787c50455 0x1d52255c2d10d59) (w 0x108c028829d059a 0x12d612381a08847 0x104225bc55707d9 0x11f41c844bb857a))))))) (q (q (q (q (q (q (w 0x12d40e6842289a7 0x7360288161049a 0x1ae43ac82470cf5 0x7340c282c10956) (w 0x2d408741cd823e 0x73413686648847 0x1a2208fc11f0d6e 0xa7438e44ab84da)) (q (w 0xb3425ac05102c2 0x9b4373826b0c22 0x82c04a44ed823e 0x152615e83868a7f) (w 0x156e32883db0cb9 0x165e1b482230911 0x314387c11b0151 0x2ac3d685608e3b))) (q (q (w 0x9cc2fd475587da 0x73433884b50f5b 0x47e136811f059a 0x73408f84ed0ce5) (w 0x47c1278672823f 0x12d6125811e839b 0x49a276c5a509bd 0x1bc408b4127823a)) (q (w 0x4c62e780f10262 0x81409846f18292 0x5843bb86f1051e 0x1b1413e8051053a) (w 0x169428782c10eb2 0x4c60c287830a02 0x54414782050b9d 0x9ac30881310276)))) (q (q (q (w 0x68432d81f103de 0x14042d2850f04a2 0x5840c2827d0f06 0x47c376868900a2) (w 0xe6a098c4b5039a 0x9b4098413b86ca 0x98412f84888263 0x93c27c8666839b)) (q (w 0x40c16081850ee6 0x47e1688131023e 0xf6c098c48b0e85 0xa3c3a3823c83df) (w 0x98608f86d284bf 0x101225ac02705dd 0x25a27cc22b08f6 0x163c2d44501810a))) (q (q (w 0x1d1e1fc842a8de3 0x1d6607c836d0739 0x1dde22b84590ea5 0xe523d9c3f90851) (w 0x163c2b4439588fa 0x1bc6378856e8ad3 0x15b22b8c5830ae1 0x12421544ed89da)) (q (w 0x34606883848adb 0x25a144c2890001 0x168c25147b78106 0x1eee1fa841c8f73) (w 0x14623e2c2d505d9 0x21c19f45198a36 0x15be2c7856e8fab 0x163e22682af0819))))) (q (q (q (q (w 0xe123ecc3f9084d 0x122c24f47db8052 0x17f613985fc8fbb 0x1e3c28f47df8d12) (w 0x6023c7c2ab05ea 0x7e23f0c02b03b6 0x57c3f041f9867a 0x89e0b182268fc3)) (q (w 0x119a24cc4430931 0xa7416e4467887e 0xfee15083fa85bb 0xafa1b8c29f06e1) (w 0x5840d042bf8536 0x68e0b081a28343 0x602229c43d08a5 0x57c0bf418182be))) (q (q (w 0x60e0af818282ff 0x1122225c4350895 0x56c10c4449886a 0xaae14982aa8433) (w 0xb22163c295058d 0x10dc22f42c9852a 0xaa614982a888bf 0xfda22ec43708b9)) (q (w 0x10dc3bb43f78872 0x5ce0ab81728873 0x2257c4af0001 0x12e40114001895a) (w 0x10e25f80428047 0x70a256c4e90385 0x13d410c41c389d6 0x12e629582f48433)))) (q (q (q (w 0xbd225fc52d05e9 0x14cc17a44e98a62 0x13ae2a883a685eb 0xfda1d3c553074d) (w 0x161c23f43f78ac6 0x14ae2c5847e89eb 0x10a23fc58908fd 0x169427540438b4a)) (q (w 0xe9e2cc83a689d7 0x131a27ac59909e9 0x160c01144c78b06 0x135e2af84d68047) (w 0x12b2264c51b0991 0x164425c44ad8b22 0x70e2c981c28973 0x147a25fc593097d))) (q (q (w 0x1634293451b8b1a 0x8662c682188a3f 0x136a000c57f0001 0x155429044db8aaa) (w 0x12be2aa84ae8a43 0x1312274c55509d1 0xbfc00a44c58a1a 0xa7e14f801485ff)) (q (w 0x5214dc29b0029 0x1a8c00a450d8c42 0xa4614880148a4f 0x5214ec29d0029) (w 0xbe400a42a18542 0xc0e181801485f3 0x52296c64d0029 0x1a3c00a45318d36)))))) (q (q (q (q (q (w 0x154635380148a67 0x522a9c6ab0029 0x19e400a45558d26 0x158e34f80148abf) (w 0x522bfc5e10029 0x198c00a45838d2e 0x16262df80148b0f 0xc1200ac6010029)) (q (w 0x189418240138026 0x2600483048b17 0x162a007c00f0609 0x5941fd43058c7a) (w 0x5560aa850c87f7 0xa42286c63b0a4d 0x59415042918c46 0x5760ae83f68543))) (q (q (w 0x14c21fbc6170a59 0x189c29945278c66 0x14c632085508a5b 0x1552299c6450aa5) (w 0x187c2af45518c56 0x155631b85628aa7 0x160a2afc5d70afd 0x186c2c345638c5e)) (q (w 0x160e2da85888aff 0x13e200ac5f70029 0x9b430844f982de 0xacc177458784d6) (w 0x16bc28582388b13 0x74c18987528b17 0x16362028407086a 0x1bda2c8c26d0f59)))) (q (q (q (w 0x124c3a145938e32 0x169628e82a88b33 0x16d61ae835b0f15 0x43c2dfc7d106f5) (w 0x79c12a87528bc3 0x6d4147835b02d6 0x13942898377036e 0x134426a81970e66)) (q (w 0x64427f45f7821e 0x37c3d846018316 0x188e1eb87668c43 0x1eea312c0c30a59) (w 0x13340764627831e 0x55c0d840018002 0x3dc05440ed82b2 0x30c08d821f06da))) (q (q (w 0x2bc01e800082af 0x43c08681b5016e 0x627380ed09b2 0x2dc05780e30511) (w 0x422076c10f021a 0xa22266c0df015e 0x3b4319c05900ae 0x1cbc1f640ed899a)) (q (w 0xee41eb8623099b 0x85406f82388c77 0x6340c384f10512 0x6dc0da817102d6) (w 0x37c10b823882d7 0x18f4319816a8c7b 0x18ce1dc837482d7 0x19361dc83d707d9))))) (q (q (q (q (w 0x1ccc39186fb06ed 0x198e1f685590aae 0x6dc05581670465 0x19e62718197021e) (w 0x107a347c0d70705 0x3641484693831e 0x11dc11b4697818e 0x1a7e06e839a8d37)) (q (w 0x1bac004800f0a65 0x1dc03480988d47 0x1a9e03087b680ef 0x182a310c0e30c41) (w 0x3ec3a0460b85a2 0x1c5e39187168d57 0x126a3a0c3c107e1 0x3ec3b247678876))) (q (q (w 0x1dde1f2839e8ecb 0x1e2e14b829306e9 0x10d425c85770895 0x102600f84088f6f) (w 0x12e61a384b90a69 0x112a29ac2d10731 0xa24291444b83a6 0x148e149801f0552)) (q (w 0x86612c82190f81 0x9660f181e10479 0x13d23b3c4350ecd 0xfc20f47e387ea) (w 0x7940f087ba8fcb 0x16405b810e83cb 0xdec15285b48fcf 0x133a3f4c78b06ee)))) (q (q (q (w 0xcc420d40438086 0xf43f24331865a 0x1fae168842a8fcb 0xd1a204c1710811) (w 0x15ea178c2f305e2 0xbce21a844b09e2 0x1fb621d84370939 0x1fbe13c84930941)) (q (w 0x12723f8c2d1084d 0x1fce1ee83ef0656 0x13023fac0330535 0xd9439c44c180ae) (w 0x1fe626b81088fef 0x1fee08787d7036d 0x1fd23fec4730fe5 0x3f412247f582be))) (q (q (w 0x20061ee84a08fff 0x200e1c2831b07a1 0x1be2402c0130539 0x1122403c309061a) (w 0x11722bcc4e90af2 0x2429345818b02 0xfc418687529013 0xf0413887f30936)) (q (w 0x432405c64d0916 0xf4c06e83ed0de6 0x13ba406c399073a 0x10a2407c1fd0402) (w 0x1542408c463033a 0x1b0c0098009001e 0xa3c3bc81b49027 0x1d4c13f81890ef3)))))))) (q (q (q (q (q (q (q (w 0x2bc05b87b104e2 0x14bc25c805b0bee 0x19e428945f784ce 0x16420480228cf3) (w 0x1ec4184830f02e2 0x157431e84c107e2 0x167c28584d90ad2 0x126c2d0859b0b3a)) (q (w 0x8043e08753088e 0x111c17a402383fa 0x1c24271849b02d6 0x143c28885130e02) (w 0xf741eb8023051e 0x8e133827d0916 0x8c0b5c4cd0e85 0x1026285823c861f))) (q (q (w 0x15a616980ff0739 0x43a2cdc7ef0ea5 0x1ee414741df83be 0x1ee626c87e68b3b) (w 0x1c5a3f7c4af101d 0xa3c28787178e02 0x205e27681b4902b 0x63c20387690365)) (q (w 0x2dc2f0476987ea 0x189c197841e9033 0x206e0c783f5085e 0xb1a29ac3650a69) (w 0x3b440d841f0a52 0x15842ab84d90eae 0x130240ec18f07ea 0x20762b0881d09b2)))) (q (q (q (w 0x126a40fc2d105d9 0x1ccc384837507fe 0xa3c3a4851108fa 0x122c13e81ad0356) (w 0x6b626686f48357 0xf0413e81ab0046 0x6ae381863c8047 0x14bc17a87b101da)) (q (w 0xa3c31e87ee81db 0x16bc28c850b04ce 0xa3a266c27d0dea 0x1f441ba41df83be) (w 0x1d561db87548e07 0x15ca3f7c00f0fe9 0xf5c27448218a16 0xf5c297482387ba))) (q (q (w 0x6ac086482587ba 0x1e220d5c6210f62 0x20943e08493042a 0x38c15382a50356) (w 0xa9407641ab8f9e 0x111c0764493854e 0x1784259849b016e 0x38c24983c10916)) (q (w 0x3b22f0c63b0f9e 0xb3421640ed860e 0x2dc266482788c2 0x2cc33144cd8cc6) (w 0xd6c31948298786 0x1d3e3a784de8c67 0x20ae37580130d45 0x202636b800f1011))))) (q (q (q (q (w 0x1f3638087230f99 0x128a416c3650705 0xf04266482f8b5e 0x63c40b841e899b) (w 0x43240bc42f07ea 0xfb23ebc1b50fae 0xd141f848318782 0x20d61e086889067)) (q (w 0x20de06b80d90029 0x122c187483981f6 0xb2c1698804861f 0x20ee063829c900b) (w 0xbba41ec3650e55 0x21061a8883f8562 0xe62421c48d0935 0x2012422c2cb07ca))) (q (q (w 0x4ec1ce83b3055a 0x31c07b80a9070a 0x211e41e8365043e 0x1fd40e7821d0465) (w 0x1dc177820b0412 0x1a1c2a9806901a6 0xbb2424c3550c3e 0x2136169884b80c2)) (q (w 0xbaa424c3551092 0x2122427c75f057e 0x16ec3ef814d02ae 0xc1414d45bb848e) (w 0x3dc41c8385055a 0x20f41cc839d07c6 0x20da41cc365108a 0xf2c1824837818e)))) (q (q (q (w 0x211a00ac015053a 0x183e00881570c1e 0xe1441682ad0029 0x211441e8839106e) (w 0x14c200ac60f06ca 0xe7407b860f84e6 0xecc17e83d09073 0x2a4423882d0276)) (q (w 0x4410f80c701ee 0x54090883d0c1e 0x18da00ac3650eca 0xa6c21781610856) (w 0xd541e082e5061e 0x554148850d0a62 0x149c29985830542 0x173400442fd8a5a))) (q (q (w 0xece176875f06aa 0x133c2c1c27d0e2d 0x14c034810d0ba2 0xf4c1f180dd0766) (w 0xece4228399073a 0x18de1aa806905d9 0x10ac21381f30341 0xc3c21785c883e7)) (q (w 0x16f42e583c103e6 0x171c2e085d10b9e 0xecc24186370b66 0xc3a17ec1a505fa) (w 0x15541d9c3c1085e 0x554148850d0a62 0x18de29685270a66 0x1c5e0a6811d0245)))))) (q (q (q (q (q (w 0x211e35a86030012 0x212630987170d45 0x11c401181fb102d 0x18e435086df0dce) (w 0x214621f8433087a 0x6a43e4c1970f91 0x8c18787cf021a 0x150a429c3c104fa)) (q (w 0x1a743c5818f0812 0x1d9c0c784b28813 0x7ec03b44b38dba 0x56c2fa8749029a) (w 0x12cc429485582b2 0x102613e83c10812 0x37420487170c21 0x214400483e30736))) (q (q (w 0xb401882b10546 0xd5442a806905de 0x182438b88088813 0xb442388490812) (w 0x1a417782b10062 0xecc2e4440986aa 0x17442e785bd0b96 0x12ce2d985c70b82)) (q (w 0x214442344098812 0xb400488091056 0x1a417782b10062 0x10241b584b306aa) (w 0xb0416882cb0c6e 0xecc305440985fa 0x17d430186110c26 0xe74304860d0bfe)))) (q (q (q (w 0x10241b680f702ae 0x12ce03488408813 0x102600a82470811 0x1a8c2e3c0610ebd) (w 0x3a2e4c00b0ba2 0x170635a85c10b8e 0x171e030835505d9 0x16f42e5827d0999)) (q (w 0xd42e385b30b9e 0xf4c1f285c90b82 0x3ec3b2839f06d6 0xdb441c44cd85a6) (w 0xbf626682fd000a 0x4a2dec2730d6d 0xbbc1aa834f0b9a 0x43c1bd80530546))) (q (q (w 0x15842ac84d90e66 0xe6c1e983e307da 0x222e0c36d01ee 0xdac415880910a2) (w 0xfb406e83d30736 0x1ccc26c85590212 0xbbc151837b0a86 0x17261aa80690966)) (q (w 0x183c2e482730b9d 0x16f41e180b30b82 0xbf416082d10596 0x1cd41bd42fd899a) (w 0x133417e84088b7b 0xbf612385bb002a 0x213a1fdc44107f5 0xa4172440980e6))))) (q (q (q (q (w 0xafc17244cd85da 0xa3c13f880a8b77 0x19e42b085a10b5e 0x1706133842f0002) (w 0x10ac0018047109d 0x120c2e0868303e6 0x1a040d2880d090e 0xf0430e86850cee)) (q (w 0xd142fb45c18cf6 0x16bc32683f10fe6 0x1a0c21780010ac2 0xf0424585c105a2) (w 0x1a0402d86890d16 0x81430e86850cee 0x91c00a82fd0cf6 0x170613e88148003))) (q (q (w 0x1bb435c83c11019 0xe741e980dd0b82 0x10bc3bc45c18732 0x1ae4359827d031e) (w 0x1b7c1d986e68b93 0x172421986390d42 0x7cc41588090012 0x8142e0848306d6)) (q (w 0xd3c002805b034a 0x40c20484cd0692 0x1ac2046c08d034a 0x20741f643b38b92) (w 0x1bb437183c1085e 0x1b82204c6a90c86 0x1c8c3e686f5031e 0x10ce13e828f0a1e)))) (q (q (q (w 0xecc21984090db5 0x10ac204c05b040a 0xe7c241804707a6 0xc07d8765109e) (w 0x205c371408d811a 0x124c1ba44338db6 0x1a7436e86350782 0x2022249c8170dc2)) (q (w 0x1b54318869901da 0xd5c1b6836b0926 0x13043f380dd0736 0x144c3998197021a) (w 0xf741eb828f0a22 0xecc1e9843304fa 0xb2c02d82050812 0x404682c105a2))) (q (q (w 0x612382fd002a 0xdda00ac0c70709 0x3b61f6808d8e6a 0xe7a17ec3ad0931) (w 0x12721d9c2d301fe 0x1272204c3ed0e5e 0x51c00044338916 0x82404280948003)) (q (w 0x4123867c810b 0x1f842438232812b 0x124e06b812b0706 0xd9c14f82cf1025) (w 0x1afa2e0c62b06d2 0xc3c409842f059a 0x17041c183b70796 0xbbc17682ad056a))))))) (q (q (q (q (q (q (w 0x14c02d85c306aa 0x181436086910c52 0x1afa2e4c14704e6 0x11c1638827102e) (w 0x13a41768525101e 0xd41928349097e 0x99c2a888130b82 0xda41b382ad056a)) (q (w 0xf141dd8383070e 0x1b043488629076e 0xcfc1e98408858f 0xb34230808708ba) (w 0xf341e58813064a 0xd540a6857d0926 0x7f410085c30386 0x1b0431481a5040a))) (q (q (w 0x99c24582730c0a 0x117635e842f0d7e 0x10043a98187035d 0x200424d8271088e) (w 0x1c8c38484e30c46 0xa3c28785110a26 0xb1c133830f08ba 0x1a4431480d70b92)) (q (w 0x122c13986050d82 0x2540a3827d0d7a 0x206425742c78002 0x8040d4880f0356) (w 0x6a613e814703fa 0x200440581870bc1 0x145c39187090aba 0x6a4147850f0a22)))) (q (q (q (w 0x99c18780df01c6 0x51c1e088530046 0x1ab2011c27d0916 0x18a43638023058e) (w 0x1b1404a86c10d22 0xfba011c0010d7a 0xa9437c40958662 0x6a63848733088e)) (q (w 0x6ae13d8193046d 0x106a100c1950475 0x25604a832b064e 0xdea163c57d08bd) (w 0x10a2187c2a7016e 0x97424c426184c2 0xcae159818084bb 0x22a0ccc1410331))) (q (q (w 0x22e09a813303ea 0x1d6209ac4f50b4d 0x11c2b641f585a2 0x106e22684128663) (w 0xe3a223c475071d 0xa7a22ec3ed0e5a 0xf4c355445f80c6 0xcae15a832a8927)) (q (w 0xaae252851d0555 0x1266227817b081d 0x1476213811f0851 0x1032292c3f9081d) (w 0xd941ce456d87f2 0x170606183f68afb 0xfb22e1c32b070d 0xfe428e45c98f36))))) (q (q (q (q (w 0x152e2a5841e8b97 0xe022e6c2d105c9 0xacc1c045e186ca 0x1816378849e8bef) (w 0x1702304c0ff0af9 0xd7c22e45c181a6 0xdda305c3bb07aa 0xe421d2c3a3074a)) (q (w 0xfe4244460d81ce 0x188e3fc84fc8c1f 0x18c61c080310705 0x1e2a2dfc5bf0211) (w 0x51c08446358782 0xf6c13e87188c6f 0xa5c14a860c8c73 0x6661ed81988cf3))) (q (q (w 0x1a8e06a82b5070d 0x109a358c17d0465 0xacc1c246b3859a 0x1afe0ee817e8d7b) (w 0x16ea360c2d105d5 0xa4c3cc45bb899a 0x12f42b546d58532 0x53e0a7875c8dbb)) (q (w 0x1bc61c1831b0709 0x1ac238bc8030705 0x192c2ff802301a6 0x93c12682730bbe) (w 0x81414746b18d4a 0x1cbe168875e8e5b 0x4d624581350261 0xe6a39ac27d093d)))) (q (q (q (w 0x1d761b28399009e 0x9f43e685571061 0xdac007478b828e 0x1d7c1ce839f066a) (w 0x1e6e023804d05da 0x1341ce47cd8856 0x200e13e82388ff3 0x142c3ba4809841e)) (q (w 0xd24177480b8ae6 0xed41d78382901b 0x20561f286aa9027 0xe1a40bc2d505d5) (w 0xda41c148198566 0x20e61b486bc903b 0x140a420c3f90821 0x1e6c0f944f589ea))) (q (q (w 0x192c00083f90e8e 0xb4434a86a1049a 0x142c41740018d22 0xb443e681f28d43) (w 0x1cc639884a28f37 0x1a5a3e6c3f90f35 0x1a5e1b286bd0eca 0x55c10686b10521)) (q (w 0x14ec35585ff0b0a 0x1e2c31a83d304e6 0x8c0c786970d1a 0x192c34e86a50916) (w 0x177c12680010d52 0x19dc14c8297049e 0x1a92000c3890d2a 0x6000866104da)))))) (q (q (q (q (q (w 0xa6414b83db0269 0x1aa433b820f0d2a 0x177a09ac0010d22 0x16a43c28679049e) (w 0x198435483db0262 0x43488695026a 0x20b2000c6a50cee 0x1ec04c4135819a)) (q (w 0xacc172435386a6 0x18d615985e08bff 0x91233bc36b0f5d 0xdac1cd468d84ea) (w 0x104435f840c8d23 0x20e234ec4830d2f 0x92c00046b18182 0x76e0ed817e8d7f))) (q (q (w 0x8ea3d7c06905cd 0x4c296482f8e36 0x20e635a800f0012 0x1c2e1e0848b0e15) (w 0x10221a5c34b0fa9 0xa223eac3c10916 0x157a423c0b10176 0x17bc004800f0026)) (q (w 0xda406384b09093 0x28c1178226909f 0x16c10281de844f 0x8be0ce87b283bf) (w 0x43a39ec73d071d 0xd9435e47b380b6 0x214e241877a90a3 0x5523f8c3f90fe1)))) (q (q (q (w 0x5341aa815700ee 0xf4c2d985f50d56 0x1e240fd820504e6 0x190c245827d0e92) (w 0x91c30e815b02b2 0x51c31f824d0c2a 0x55612785d50c5a 0x190c24583db0f4d)) (q (w 0x91c30e815b02b2 0x18fc31681550c52 0x5661e0871e82ab 0x5560aa826d0c31) (w 0x56e160834105c9 0x1e420aac1550c7d 0x16ce3f9832708ea 0x5722eac6bf0bbd))) (q (q (w 0x19e42ea415d8532 0x6a61e481a88533 0x1da20efc14303bd 0x4fc41445df885e) (w 0x185621786268beb 0xbd230cc3c9100d 0x1e6230ec3b9077e 0x4c3f7462787ea)) (q (w 0x26c3f284fe8c53 0x6c411581e304aa 0x139c25e87970476 0x5540c7820f0a16) (w 0x78c0e881b083c7 0x6c20e8c18f09ce 0x10bc0f281eb0e9e 0x12ba0f1c615031e))))) (q (q (q (q (w 0x8ec00f87e50136 0x159c380822b080e 0x83c27084df0ec2 0x5bc1fa82350002) (w 0x26e0aa818f085e 0x12f40e880190455 0x6611a8001041e 0xaa4246835d0a55)) (q (w 0x74189844b095e 0x15ac20384050b1a 0x6cc0d880390032 0x12b429085770136) (w 0x206c11a800109de 0xfd40c7842f083e 0x10dc0b7820f03c6 0x14aa04dc1550c2a))) (q (q (w 0x14aa0e8c49506c6 0x146c24782a90b6a 0x554189852f0f6e 0x12941ad85a483c7) (w 0x78c24a81d10a56 0x101418981d30136 0x400c856b080e 0x185421b881b046a)) (q (w 0x107c0d980390362 0x5541fa818f085e 0x64402b81b28033 0x7460aa82aa8323) (w 0x78e38086ff105d 0x79611586dd080d 0x7ae08487130ded 0xe3a12ac7950839)))) (q (q (q (w 0x36441d42a981c2 0xbd41de83748557 0xd760aa828903a2 0xd8e07482170475) (w 0x1ccc1e487bd06e9 0x132c05e444b8e12 0x3a40758155094a 0x159c27c40bd81ce)) (q (w 0x114024839e892b 0x13e615a87ae8997 0x1d4a27fc5290591 0xf7e0aa83df07c2) (w 0xc2e1f7830b07d9 0x10e2212c1550849 0x554300443982aa 0x12960aa84a48a37))) (q (q (w 0xa22290c1550b69 0x5543d8428982aa 0x12be0aa84ae8a53 0x13c2277c15509dd) (w 0x5543e044f182aa 0x12b60aa84ac8a57 0x1fa20e1c1550385 0x5542cd458d82aa)) (q (w 0x16960aa87528b37 0x203a10cc1550431 0x55429145b582aa 0xbce0aa82f28a47) (w 0x211a300c1550c41 0xad4175415582aa 0x18b625784ee8c43 0x80e25c82030b49))))))))) (q (q (q (q (q (q (q (q (w 0x7660ee81d908e1 0x17602e84a50985 0x7761ea83b901d9 0x158a252c0e703d5) (w 0x1b3c0098009001e 0x18fe14482f48987 0x1d5c11d847b0839 0xe6a33cc50b0c87)) (q (w 0x4aa35fc36d01f2 0x8aa094c129025a 0x5843df412d82de 0xf641ea852e8dbb) (w 0xad406783868e27 0x14bc28f82c88e3f 0x147e0c787968593 0x147c14081d70135))) (q (q (w 0x101426f87570e02 0xfd40b784e10ace 0xe4a04dc1b1085e 0xa2427f428181ce) (w 0x91416084a6880b 0x137e28e84c2894f 0x2f2270c0e9071d 0xe4a05ec375003e)) (q (w 0xa7227fc3db0c72 0x54408b80c9017e 0x14be13484f0817f 0x5bc04d474984ca) (w 0xbb204dc42f031e 0x84c28d474f80de 0x51c14747538422 0x14602887f88ed3)))) (q (q (q (w 0x1e56220843d081d 0x13b63d284ed0f75 0x18e438d858b0945 0x1e661ed80e704fa) (w 0x93c338c26d0ce1 0x10643c447a58dce 0xf6c31c84ff0e36 0x1e9e073827d0f32)) (q (w 0x93434386590046 0x122c3d285ef048e 0x10fc28e86df0dce 0x10e23d7c6eb0882) (w 0x1ebc33847b18776 0x1e2a3d7c6e707fa 0xdb435a87f50926 0x1e9c0c786c306ca))) (q (q (w 0x8b434386590912 0x17bc2218247049a 0x1b7c373848b0f4a 0x1034375843f0a3a) (w 0x1b5c3ca843d0882 0x1b3c37386710f5e 0x10fe1ed83ea887b 0x162a220c35906e9)) (q (w 0x110e09887190e36 0xa02249c27d01ce 0x115c24e428187b6 0x3d438e458b87ba) (w 0x101a2f7c3690446 0x14a2203c171054e 0x126a32cc52b031a 0xa221d1c48d0746))))) (q (q (q (q (w 0x20c2338c0e101ca 0x9e42774687828e 0xd6422546b584fe 0x152606a85488d87) (w 0x20ca20ec4730839 0x3ac2944473878a 0x1b5e066814e8d9f 0x4ca36fc1490e59)) (q (w 0xcbc21941338096 0xdd2219c3e1071a 0x19c430e46e7854a 0xa4e14981d08dd7) (w 0xc440e8471981c2 0x74600e81d08e37 0x42c196801d0f1d 0xc4437b83a50722))) (q (q (w 0xe961ac837706f2 0x10aa12bc2570b09 0x124417a471d833e 0x124625184a1065e) (w 0x5bc107816902e5 0x1cb619383ee82e7 0xde23c5c26d0dc9 0x126a38dc3770e36)) (q (w 0xac0ed478f88ee 0x76e18984488057 0x220e7c43d039d 0x10f40074009887a) (w 0x4e21e8012801f 0x1e6a189c43d1009 0x10f43e64795887a 0x18a621e86288f37)))) (q (q (q (w 0x161221ec43d0db9 0x85412b4585842a 0x123e247858484af 0x13ba2c2c0090afd) (w 0x4c2a946dd84f6 0x4c29847a58012 0x4c00785848f5f 0x1ede227840e8b0b)) (q (w 0x4c1fb417582ea 0x3c3d747bd8012 0x9a427747af8012 0x9cc2fc47bf84ca) (w 0xa1c14281ce8f83 0x30c069855e850b 0x12341d342878ba6 0x1ef600787bc874f))) (q (q (w 0xbd23d2c00f0f49 0x19341858671064e 0xf6c08280b707de 0x2dc1444105852a) (w 0x2cc2f947cd815e 0x4141c647e58c26 0xd643d0855d0dee 0x6641e1808c820b)) (q (w 0x118c214408d86b2 0xde43e887108333 0x152c30647d186b2 0xf6c31c86f68a97) (w 0x135c3d083a48fd3 0xe9628185090e66 0x1f42020c0410809 0x42a3e8c0b3027a)))))) (q (q (q (q (q (w 0x11dc24f47ef80a6 0x9fc37a47f98472 0x201e1e08544900b 0x4ca407c0e70fd1) (w 0x1f24086404f809e 0x1f2602987ce8267 0x206e22682af0825 0x6660e7843d0331)) (q (w 0x104a21ec4550859 0x102414c179056e 0xe4437b823b065a 0x18143dd404186b2) (w 0xf241de85a48f77 0x20be13985d28793 0x18fe16282c30c7d 0xde221ec2c10879))) (q (q (w 0x1ccc115871b0042 0x1cb40f6471b8ec2 0x65416283b08e5b 0x1b7613b86dc9067) (w 0x187413b827b0a5d 0x14be1ec87070a8a 0x5ca0aec28902b9 0x1e8c1c7417382da)) (q (w 0x20ce07588328f47 0x14ec285825702e5 0x8ac0b6815d0a86 0x5761078543097a) (w 0x119419d833d04b5 0x95e0a287b482e7 0x1e8a0a2c1450f65 0x104219ec0eb031a)))) (q (q (q (w 0x10aa232c2b702fa 0x5e442047b3809a 0x101c00c4179856e 0x141c2b384e50ae2) (w 0x83c0b783f50a06 0x1ed6230882a880f 0x1aca280c2090a01 0x4f430346b388c2)) (q (w 0x10f60c2843c827b 0x128424e82790871 0x4de14281369077 0x211e02d81430ff5) (w 0x43242ac71b0a05 0xed41b8485780ae 0x8843ce8263014e 0x98e2178626814f))) (q (q (w 0xbca1b8c2970a41 0xa5420241d383a6 0x74614a81d085e7 0x18fa164c2950591) (w 0xd7c0ee43b5852a 0x101621784ec83bb 0x124200cc16f0031 0x1fb42124491852a)) (q (w 0xd761b8835c884b 0x742020c2990081 0x10bc20341d18072 0x101e3f684908533) (w 0xbb2248c35901d9 0x208420f44ed80c6 0x189e3b684ce8a43 0x18fe0a081470ba5))))) (q (q (q (q (w 0x39c2a5847b0761 0x9c01982ee88f7 0x16c0a181328a97 0x176405985f88267) (w 0x1e76282823c8edb 0x9f422c86a10355 0xf6c3f681048d43 0x91413a84a28fdb)) (q (w 0x10ac216848508aa 0x1e441c782c101ba 0x21661ed86ff0e46 0x3c00980090541) (w 0x12a60b784a890b7 0x8aa38ac7150211 0x84e10980e10c46 0x188e1b080e10e29))) (q (q (w 0x422387c3690e1d 0x1d8424a46fd8dfa 0x1bce3798108892b 0xaf425d802f070d) (w 0x1c561af87908977 0x12bc42ec2650b69 0x21861fc877a90bf 0x115421684dd094d)) (q (w 0x11d437d849d04ea 0x1c8c37f83db10b2 0xe601c82f2894f 0xa040f1843d0e79) (w 0xa06062857e83c7 0x39c37f872303c5 0x4c14d41e387b6 0xaf415c8305001e)))) (q (q (q (w 0xaf635a87688573 0x12da179c0e510ad 0xa5c3c8443d87b6 0xc1414e4295852a) (w 0xad4156836906ce 0xbbc1c182cd05aa 0x58414f429785da 0x120c1b4842b0662)) (q (w 0xe0c1c3802905c2 0x14143b54297852e 0xf6c13e88090c72 0xe441ec8038896f) (w 0xd842704039871e 0xa0c0c3879689bb 0x20e041809289c3 0x24e18a8337001d))) (q (q (w 0xe0218ac4f10b01 0x136412b433786ce 0x8ec23c852084af 0xec623d847d0762) (w 0xec223cc34905d9 0x36a1d8c18f01ce 0xc1414f447b813e 0x14860fe828e860b)) (q (w 0x17e033805f0afd 0x73a033c27f0a41 0x4fc38842098412 0x1dc35383f68a43) (w 0x1642114077829a 0x1bfc2d983ee8b03 0x1e143c845b38e46 0x1a9e3f983270b52))))))) (q (q (q (q (q (q (w 0xe341c7803f0591 0xb260668386807f 0xba21c6c0e90d9d 0x5943bd42e98566) (w 0x12417246cf82be 0xe3410046fb85de 0x9dc36e852b095e 0xd241a780088403)) (q (w 0x3941628392871b 0xaa61b082a88727 0x12da39ec1bd05dd 0x12b4279476b81ce) (w 0x39c27f4207840e 0x1e9c31c844689e7 0x1922223c3db01ce 0xe6231cc65d04fa))) (q (q (w 0x2e408447a786ca 0x91c3c5866e90af 0x1afc16e48598d0a 0x9418083a90606) (w 0xb9417783d10092 0x120c23686bd0702 0x1dec40d841302ca 0xf42431c2b310c2)) (q (w 0x120c1b3840d089a 0x219615986bd070e 0xbdc1a7846703b1 0x54c0454867838a) (w 0xea423381d906aa 0x15b443383d10602 0x2841c081c5089e 0x1a740bf800b013e)))) (q (q (q (w 0x94c431802f01b6 0x5fa045c8650566 0x286206802f089e 0xeb409d860f05b9) (w 0xe041e883010752 0xa741b4809f0146 0xb94177806d0092 0x2194159846d089a)) (q (w 0xea41cd40a38d9e 0xccc1a7801305ba 0x2c04f82eb05de 0x9441c080db037a) (w 0x1034209848302ee 0xacc05188290ada 0xea412d40a390ca 0xa8417583d10096))) (q (q (w 0x45408881c510ce 0x5fc12580c10226 0xbc1c082310116 0x15b420684130906) (w 0x12e05188650566 0x1eea045c1870cb1 0xdea051c2830326 0x136405b810f003a)) (q (w 0x4462ac87330ac2 0xa6a0bbc2b30825 0x26207cc0ff01f2 0x163204cc3550416) (w 0xc3c084810f006e 0x119e03785b88507 0xbd22c6c4870de1 0x7fc25c46598776))))) (q (q (q (q (w 0x1eee011865083ff 0x20a60b081650855 0x1902431c62b05a2 0x34127857f04da) (w 0x175e2eb8011000e 0x8ca2dec5bd07d5 0x210a432c61b106e 0x57c20748438776)) (q (w 0x9cc432486982ca 0x57c006816304da 0x219613886dc82c7 0x21ae05780b7095d) (w 0xe0c23584830a39 0x33c1c2486d852e 0x20e030808290df 0x1bb2438c2cd0b75))) (q (q (w 0x93c33a48738782 0x21de126867490eb 0x55c1f2875d0a65 0x12241d687170572) (w 0xd940be83850816 0x19743638023105a 0x224167833e8817 0x11b4234844d001e)) (q (w 0x1174206853307a6 0xd5c241836906ce 0x39c1db832b070a 0x102c0bd817d0b86) (w 0xb3c02982ec8113 0x1b8c31485df0692 0xcc299886d055a 0xe1c1b483670546)))) (q (q (q (w 0x1b6c32e81670706 0x1ed41a481d88b87 0xf2c29e46298c52 0x12241fd86290a7b) (w 0xdf40c081c905fa 0x60637680330636 0x16c17783550ba1 0x56c1f841c980a6)) (q (w 0x136437f85610722 0xd5c0e4810d099e 0x170c1db8181070a 0x1a2c073865d0112) (w 0x8b4118840b048e 0x1ae433a88750be6 0x21d42f9814710ee 0xcc0c140898da6))) (q (q (w 0x17da0adc3871032 0xbc0c182b30d3a 0x9b4376415b82b6 0x60e1c682ee8303) (w 0x2220e4c3650709 0x1ecc0f940898302 0xf341e58008845b 0x7961fa81e485fb)) (q (w 0x79200ac3690029 0xf8c15c41e582de 0x170e15a886e8817 0xe0a314c46d05dd) (w 0x31c1c147b38796 0x9843ec47b586d2 0x7f43b4426187f2 0x19c41184ee90db)))))) (q (q (q (q (q (w 0x21d6077839c90df 0x21de17b830107a1 0x5240a384670bb5 0x21ee07b873890f3) (w 0xc4e18982cb0011 0xea419a83170b09 0x1816302861490fb 0x21fe07980ef0afd)) (q (w 0x142c0c7869b0c09 0x36a302c6150ae6 0x15bc12a46158006 0x3f412942558a16) (w 0x2dc3fd469b81e2 0xb6c304417182e2 0x12461e084908c13 0x16562d086790b29))) (q (q (w 0x16a233cc3650ec9 0x95624f85af04aa 0x15b2440c34307d5 0x221615c8883889a) (w 0x14d4168887d05c9 0x21fe38f887e910f 0x15fa444c3e30b09 0x3c4348488b81ee)) (q (w 0x223e1e58590911b 0x1bde1ed86f70cca 0x4e2227c44f0ad9 0x37413a80910102) (w 0x1b7c102805b075e 0x19d42dc85850dee 0x146443e83550692 0x155c37f85610992)))) (q (q (q (w 0xc5c32f82490c8e 0x51c1a083b707e2 0x176a040c6730cd2 0x20632f80810496) (w 0xedc1ed879f03dd 0x19cc33483410cea 0x1e9c1e740818102 0x24618b83010666)) (q (w 0x4e60a3888d0bb5 0x10e413ac47d0895 0x122c13e87350472 0x9c413386750603) (w 0x18dc05581c90cca 0x155c28584d90e46 0x19841f885610ab2 0xb7c1d083b70682))) (q (q (w 0xe64168866d01ba 0x176c07e865f0756 0x161409c8691111a 0x19a404086670122) (w 0x20618b887d0ce6 0xcd41c082ad1111 0xd94040887f073e 0xf8c1f285848123)) (q (w 0xc4c23c85848757 0x1ac22f43cf8c36 0xac403e832288bf 0x132607e869088f3) (w 0xf4c1cf86ab1115 0x1e7e16d839c8def 0xba603282cf05d1 0x1bc41c083cd01b5))))) (q (q (q (q (w 0x2c1cf83ab055a 0x3ec1b282d30006 0xb9c15683aa8007 0x18c0798091073e) (w 0x1f6a001c2d30006 0xb840e44091819e 0xe74024857f0182 0x24607883650122)) (q (w 0xdcc2fd874b0eb5 0x30409085908183 0x24604880f10ce6 0xab41c083cd0f59) (w 0xa02060c67306ca 0x3041d540cf81aa 0x1bc430d83128183 0x2942bf428186ca))) (q (q (w 0xa041d68489056a 0xfec1b283850706 0x30409d875d0f4e 0x9404082ee8503) (w 0x33c23d86310062 0x3043ae813b0502 0x1a42060c09106ca 0x941e8847b0752)) (q (w 0x20402582ef0642 0x18d41598003019e 0xa72001c09110a2 0x1e9c3ae813b013e) (w 0xe00180c08097 0x3061b280fb0f3d 0x304067847b0fed 0xc04883650c62)))) (q (q (q (w 0x2441bf88868123 0x223c2c240918006 0xeac33987a705ae 0xc04886f10706) (w 0x3ec445400386ca 0x3060a685908123 0x20b2005c00b0c29 0x12e1b286310096)) (q (w 0x1fda067c27d0dbd 0x17c2140c2b501f2 0xb9e32d82d784a2 0x6f421582e11081) (w 0x16ca190c3f90376 0xd4404143ad87b6 0xddc18882928107 0xb5438e429386f2))) (q (q (w 0x16461b7876e8623 0x1df224cc3f90931 0x90c25845b386de 0x8bc0fb82448963) (w 0x163c009419d833a 0xfe421581f78672 0x1acc009422f86de 0x1856208840f063a)) (q (w 0xda424083f9014d 0x8bc21440a786da 0x29e1fc80a70482 0x125c21581f70851) (w 0xfe410d80a70912 0x12c4118861483ef 0x12240e6849703ee 0x29e10d83f9014e)))))))) (q (q (q (q (q (q (q (w 0x6740e782310f6d 0x29c008821b013e 0x5ec11941cd87f2 0x73c07a819c82f7) (w 0x4405381cd02f6 0xfe418840a78436 0x67c232829c81eb 0xfe4214842702c2)) (q (w 0x11a4206417b814e 0x29c1fc80f50536 0x29e1fc846502f6 0x29c0af8469081d) (w 0x1c72053c3f902f6 0xae420640f585b6 0xe041e5800a82f7 0xe9a0cec367070a))) (q (q (w 0xe120e6c35b077a 0x1cc012851d0906 0xb94175835508d6 0x86e159844e83ef) (w 0x8be14e829b05d5 0x90617b82fb07cd 0x22320f8c1f10341 0xdb443a42b987c6)) (q (w 0xc5621b831485b7 0x21c200cc20f0031 0x10bc0f242f785ee 0xe9e102884683cb) (w 0x84a099c2050265 0x7040ff4213815a 0x5c602c81708383 0x19ca0e0c1c10405)))) (q (q (q (w 0x4aa0ffc5f10172 0xabc441402b8056 0x1fc22883228257 0x20e03d808280ff) (w 0xa3a101c0c51039 0x1c4443585b510ca 0xa3e26c851905e6 0x42e02c80b70215)) (q (w 0x85c10a82710115 0x413e8239047a 0x6ec176408b846a 0x142c2d587f88647) (w 0xef613e85730ae2 0xc6e172831b0b75 0x10a602d81430fad 0x1d8409680b50031))) (q (q (w 0x141c2b884e50a06 0x7fa11dc23b016b 0x1f4c211444f848e 0xeb2228c059054e) (w 0x120626784d90ac2 0xf6c2a785610e59 0x91c09686728913 0xde400e829300ba)) (q (w 0x1e842d687f308ee 0xc9c1a1853b03da 0xd6435283ef075a 0x17624484bd07b6) (w 0x924339812d0cb5 0x11dc1bc81d1048e 0x1c8c0f6832f093a 0x15642ab87330dfe))))) (q (q (q (q (w 0xd6424484bd00ba 0x1e404c405d87b6 0xbcc3f387188133 0x1ccc0cb837910ae) (w 0x7461ac85110a26 0x151c3f383b503d9 0x12043f3432789a2 0x9a414982650b4a)) (q (w 0x74403383270e66 0x7ac31183bf01ca 0xd640a380ed03ba 0x19cc0ff81d187b6) (w 0x17c436886a50dca 0x196c217824b048e 0x1ee42a143278dda 0x17408743ad8ce2))) (q (q (w 0x7ac07286230902 0x153a02ec6d107b6 0xbd401f86710f72 0x7740f583bf00ba) (w 0x1a94372814701da 0x39636883db06b2 0x3940eec24b0be1 0x394125844e81cb)) (q (w 0x1a2419386ed0cb6 0xa2420381ec864f 0xa9c15286ff0e46 0xd64096876309ee) (w 0x13820f6c16f07b6 0x33c28787bf0e02 0x2ec0a784af0b9e 0x19cc10781ed0156)))) (q (q (q (w 0x37407580e9049e 0x203c13e85f10b26 0xf6c32d86a50dca 0x3ae19386d10dda) (w 0x15d43df86a10861 0x55405880bb095e 0xf6c1ac820f067a 0x19cc36886a50dca)) (q (w 0x83c42a851e829f 0x2104064802a83db 0xde41db82a30d2e 0x1b840ae83f906ee) (w 0x3a4308814b03da 0x9f425b808d0be2 0x83c19e814f101e 0xd6435286e50ce6))) (q (q (w 0x1b4437683db0cb6 0xae07586d9064e 0x203c046c24f0be1 0xc9c376802b0da2) (w 0x6cc00e82928057 0x1c04272854106c6 0x8ac27b84fb09fa 0x83c419818f0ec6)) (q (w 0xf6c37640c986b2 0x1b441ac87a301d7 0x6ac100414b831e 0x20cc38d85030a3e) (w 0x3a40b4816d06b2 0x5bc37286a50296 0x1b7428f40e9841e 0x5b425781690dca)))))) (q (q (q (q (q (w 0x11b4172414b8d4a 0x104c1f9841f0582 0x18741ba82a30822 0x1ccc2b887a10dde) (w 0x52c28185070a12 0x1b6407480b102aa 0x1a94372816702de 0x20cc32d818f0056)) (q (w 0xd643688673041e 0x6c405d885e81d3 0x141c3b084e50456 0xac35286e50a06) (w 0x83c419865b031e 0x52e07483590ce6 0x12bc37282690db9 0x620a7c6a50176))) (q (q (w 0x13940d980c9003a 0x8ac27b84fb0eae 0x52c28f814f0ec6 0x20cc32d818f0056) (w 0x3a41ac8673041e 0x2c414c80c88297 0x63c074814b06c6 0x326339802b0cb6)) (q (w 0x13dc37f80eb09b9 0x83c36880b10456 0x3a607586d08163 0xb04216846b05c9) (w 0xa8c27b86ff0f56 0x83c1ac87630456 0x1efa0a5c6e101d2 0x52c05d8155895e)))) (q (q (q (w 0x1b940c2818d030e 0x57633980b10d4a 0x141c272885d0361 0x2ec0a784af046e) (w 0x2ee10786a50dca 0x13940d9805305d5 0x52c15184fb023e 0x57405d87630456)) (q (w 0xd6419e802b0162 0x32437080e9041e 0xae368865b0ce6 0x1b642e584690a49) (w 0x1b84015816702de 0x196c36886730192 0x43405780388057 0x39c1ac810b0c6e))) (q (q (w 0x203c37640b1828e 0x8143bc40bb8da2 0xac05d808c8193 0x1a2412386728057) (w 0x17437540bb8056 0x3b40e883bf08a2 0x51c0f586ed01ca 0x1a9437285f103fe)) (q (w 0xac34486d106b2 0x92c32d80bb0452 0x1b44075802b0d12 0x129202ec2d70057) (w 0x2e41ac80e70a5e 0x92434440bb828e 0x1b4435286e50176 0x19ca02ec05d0056))))) (q (q (q (q (w 0xae015805d049a 0x88424b83670c1d 0x204435981cf0f5e 0x4ac10d83f90c82) (w 0x3cc077853080bb 0x39610287d68177 0x6bc04781d500e9 0xbca01dc03d0076)) (q (w 0x1f3433880570086 0xeb4403403d816e 0x79c0f4803d06ee 0x13a42d285b50ed2) (w 0xf641ac814705ea 0xf6c33a403d87aa 0x1ccc2ac80439062 0x122c33a4075828e))) (q (q (w 0xc243a085590d86 0xd640a3807506ea 0x1d633286670056 0x13bc047c0670ce9) (w 0x136413882f310d6 0x51c330866f0a32 0xac133835906ee 0x10a074c6670cca)) (q (w 0xac0a380e90ac2 0x422021c6650cce 0xf541c582f50f9a 0x20c4133803d07b2) (w 0x13642ac827105e6 0x10c2a187330a32 0x19bc332802b00ea 0xf633381470cc2)))) (q (q (q (w 0x12e2021c147011d 0x6d401d84011086 0x15c0c4810d035e 0xca414180b30f9a) (w 0x157418788310e82 0x6a42718197098e 0x145428b87330e12 0x7f402185110a26)) (q (w 0x198433784c509e2 0xf040a3826704e2 0x16c178403b8ce6 0x76c20183ff036e) (w 0x186417a83a30c66 0x14e441887410652 0x144438487330af6 0x145c2ae851309c6))) (q (q (w 0x15e00186648087 0x212a03ac3db1009 0xf0401e408f85aa 0x51c3a0403d86e6) (w 0xf0416486648167 0xf0402b40e9876e 0x3be1ed849281d7 0x3ce08181a504a5)) (q (w 0x1c0437f84d30471 0x53e1ca82388297 0xe6a0aec20b0411 0x21ac27741678d36) (w 0xadc03682ee82d3 0x626036883e82db 0x157412886870bb5 0xf4c250818d8b5a))))))) (q (q (q (q (q (q (w 0x9f404886650736 0x19a433a848b0006 0xb4c2bf836d0ce6 0x1d0c0c686648123) (w 0x19d424580030dee 0x24633986690122 0xe341b583ab0731 0x17220c6c4cd0ebe)) (q (w 0xf0413e848b07a6 0x19a433980030cca 0xc020d7c721032f 0x15642ab850b0e46) (w 0x64c21041b18ac2 0xd1421c85a5077a 0x47409180c10b72 0xc4c016803107ea))) (q (q (w 0x5b40c482ef0cd6 0xf740d880b30682 0x172431d85fb04e2 0x6bc2ed827304ce) (w 0x19bc30d839b01ba 0xf0413e848b0cc2 0x19a433980030cca 0x65c168866d0582)) (q (w 0xb6048806d031a 0xc6004838d0311 0xdac01683e30271 0x19a40c682cb0062) (w 0xb633a809100da 0xc633480eb0ce5 0xb601682490cbd 0xddc055805f022d)))) (q (q (q (w 0xb6c078839d06ae 0xfb406081470bb6 0x1ccc2ae80cf0b72 0x16bc2d385ad0a32) (w 0x19d400181310cca 0x191c01886730cd2 0x173202fc3d3005a 0x1f433681290102)) (q (w 0xd40e6857f1076 0x2bc43582a30232 0xd5c07683750156 0x3f41d5839d060e) (w 0x1c8c03384ef09b6 0x15642ab85190e66 0xfb40eb82670ac2 0x92c2ed81470e16))) (q (q (w 0x198433782730bf6 0xb432380310cd2 0x17c32f875907a6 0x19d400186650916) (w 0x2bc28d40358ce6 0x10bc2c5841f0506 0x1124168866d07ea 0x12b42bb83ab060e)) (q (w 0x1d5c391826700ce 0x75c28c84d90e66 0x15842ac85570222 0x176c0a388310e16) (w 0xc433486610cde 0xb041e9802d0c8e 0xc332848b006a 0x3b202fc6730cea))))) (q (q (q (q (w 0x136c1ad81cd013a 0x99c13886b50872 0x9cc2e487d50ab2 0x19bc03ec48b07da) (w 0xf4c01886690cc2 0x19cc33a80030cca 0xb4433683ab060e 0x1bc05f4003806a)) (q (w 0x16e42fd809185a6 0x186c00181490282 0x17c01a83970cd2 0x16bc28c80ce8007) (w 0x15fc1a7883e806b 0xdb422f82d30626 0x186c1cd839f0d22 0x94a02fc00301e2))) (q (q (w 0x27602f802d046a 0x15fc15884c9079d 0xc04e865f0d7e 0xf3a04ec2e105a6) (w 0x94c07c80290562 0x2741cc839f06d6 0x17c001802d0c36 0x27634d86908053)) (q (w 0x2fe1a784b51035 0xb4208848302cd 0x2741e740c18006 0x15fc05f80c1004e) (w 0xc12986bf0766 0x27602f802d0052 0x1a442b080dd04ad 0xd5418980b30b72)))) (q (q (q (w 0xbbc1758341069e 0xa400186470c36 0x19a4016867300ae 0x19d2014c05f0bb6) (w 0x145c2b0883110de 0x134426b84d90352 0x9c4330866f021a 0x19a43398057028e)) (q (w 0x10c437807c817f 0xc1c33a85b9040a 0xb4418980690cda 0xe7c348836d053e) (w 0x132c05f80dd0736 0xec138802900a6 0x15c133809d0cd6 0x19cc330866f0c36))) (q (q (w 0xb400186470062 0x19a402f85db028e 0xd4419b85848007 0xbac2dc80810666) (w 0x1994029805b05de 0x19a43398003007a 0xe040ad88528053 0x1a74013877a805b)) (q (w 0x3bc33a40318906 0x199c33982490cbe 0x1f8a01dc6690006 0x156419783150432) (w 0x1cdc133827f01c2 0x9c42e4845d07da 0xf6c24581470812 0x9c4219859a8087)))))) (q (q (q (q (w 0x146437f872300ce 0x169202bc5610aae 0x1a9c1f7405f84ce 0x168c033409d87b6) (w 0x1ad402f86f5017f 0xeec02b809d09d2 0x8d4330866f0086 0x9c41ed870d01e6)) (q (w 0x19cc33481470916 0x19c2d180748087 0x1bc41e5858480af 0x16408780ab0706) (w 0xbcc133852b0a52 0x15c02f83250902 0x10c1ab835f06c2 0x1c3413985fb04e2))) (q (q (w 0x1984337848b07b6 0xf43328667028e 0x19a4001803b0c8e 0xb2021c6750ce6) (w 0xd5c15986bd0eaa 0xf6c37f81470f22 0x10c33586750cce 0xec323803d0cca)) (q (w 0x15e33486730006 0x17fc15980810059 0x10c33580570582 0xec323803d0cca) (w 0xb600186690ce6 0xfb405583b71031 0xb42678557021e 0x19ac33a83db028e)))) (q (q (q (w 0x191c01e86650086 0x199c33486730076 0xacc014402d8006 0x1994021866b005a) (w 0x19cc01d8647007a 0x53a014c0030cd2 0xbb408b82c101ba 0x33c2dc835502a2)) (q (w 0x142c3c285fb0e96 0x16bc2d482730a32 0x19d41ed81ef04fa 0x199c334824b0cbe) (w 0xdcc01485db0006 0x7bc33a402d8ce6 0xee1ba853b0e46 0xf6160828d0ce9))) (q (w 0x1992021c3c10881 0x19cc01682eb007a 0xf600186670cd2 0x19d424583db02d5) (w 0x19a4074803d10f2 0xc33387730ce6 0xf601485db0e7e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,14429880372),(4,119860593524869),(5,810733705035423879),(7,119860593524871),(9,119860593524883),(10,117111143178387),(12,886454532439467932373360123908),(17,8412530502476195242009),(20,12080021529),(21,8322211925),(22,959365685803647017),(24,69218862436280206116585609),(26,14130777970944197861393),(28,6936836653536546730996887590084612),(29,29910165446549239724469881942495911988),(30,107764220403764),(31,6936846558568276579038940627583052),(32,56830784619348350871457587738250985476),(33,12544348973408069525572),(37,999920077985456290),(39,999908529421893767),(40,118211594215559),(46,1040457422299652220),(51,1441221702901375008),(59,62870636630565721706995752),(62,172884213733461341704997803754207933120544),(63,8117504253867792375965),(65,923325895078453383),(66,936844940499099788),(68,11073994836),(69,767561212363871965140964524036),(70,12147720216),(71,127007552839815),(72,64987105338097116107686033),(73,1076480171736342663),(74,886471457437845056170932953120),(76,779210707002597512),(77,38387195256937462955900969),(80,69219341984063331256017045),(81,314473646274736963223181254703),(83,127008962437301),(88,6937277361702058558327147574140953),(89,12987070831176964505625),(90,770029838001851637697752670233),(93,968358042658701436),(94,462799306899207946952516221462738133770261),(95,1724948479425716256),(100,31434358890913976117501960),(103,11806488217656794357777),(104,959382182505652377),(114,257503921063106825663432237064),(119,4686035998007800291353),(122,1040455773166428295),(130,8701468188776658409987367395074069),(133,10330559509787341668357),(136,13023815693936053395461),(143,127006949040225),(147,990912325283455124),(149,15504023757),(150,11363649242107862130708),(152,1720444885033271351),(153,279245718563242001),(154,990910129816969369),(155,67102135271651103980306574),(157,122060220833942),(158,85768349687833),(162,10330613552982870097937),(165,15237402456538739040278),(170,32038969428721473016610820),(171,118209647976595),(172,12544348973408069525524),(174,102266460979345),(177,14295523453),(180,2150145887743171632728846970822662),(184,257522056684467054420552785925),(185,8818584112558756855958),(186,125909249401001),(187,129757741752484),(188,127008962322565),(189,8707894651365021622478),(191,810742502202318980),(192,1032245),(193,119859921879173),(200,89464348038143194538647559),(204,8523413677835724071074),(206,8080633278769633886343),(208,819750800968704134),(209,1035923583082487942),(212,1878069770868924493),(213,1396172513025081391),(214,38388006895683750760792096),(220,100067437764742),(224,262470492148165809932799000625),(225,1769972931565568044),(228,118211795779732),(229,16846151855),(230,15385147559110341468186),(231,102266259734690),(233,4575283464424686755886),(236,130855843766437),(238,12281937944),(239,279245718563225617),(241,124830113842983000930181145),(242,31133566403653505653219348),(247,14093884498192760496183),(248,819747502366515334),(249,8523413684433464918150),(250,127008022913171),(251,571992680755533617092073930849),(252,131401304367238),(255,810731504132595733),(257,120960574529683),(259,32038674262801896899411984),(265,3209972179399069605907),(268,262462330902642123870004674578),(275,102266796662933),(278,8523413684433464918167),(279,729663413110751364),(285,2089338269688743300257584777469974),(288,14967029965),(298,314473646274736963220564008998),(300,1396146124343336982),(301,8191174119527472611470),(302,16846110911),(303,2287643989510319243286),(304,130857387729022),(305,13134545706772720951337),(314,15385147574503101538355),(320,8523364153084907806882),(322,105015642783906),(323,6678405983748827086872),(324,1842008532686258180),(326,4686035998007800537158),(327,589389830844650403275100561430997838856217),(328,80273342496835),(330,1540300898059345987),(331,1040452474497532052),(333,887298196832829572),(334,896305396087570564),(335,950348591616016516),(336,124804368744580),(340,1540282755445891091),(341,7859209291242790887558),(348,14698602649),(350,1000352270494106862064731783193),(351,1026937276964839556),(355,1765480330611507246),(366,1035945575865442438),(371,8321826840),(372,8449568166842706763911),(378,15053020595190753755202),(379,1040456872476934351),(380,923326993851793540),(382,995412629462950021),(383,932334193106534532),(385,986377388634980484),(386,65894242622850078675615876),(389,1585320401457225760),(392,127008761110663),(393,981902929958592674),(394,4095636594410358423596),(397,1026942225304125638),(400,127008962322569),(401,114362498228391),(405,959375034069352613),(408,127008760733831),(411,120960977641668),(421,1071978770998018193),(425,7563957791726800871560),(430,462804790350093481308189430282135533568004),(440,32039670540121858879045636),(454,14631444613),(457,12618036868861837647879),(466,6308091860250353609142682482032660),(467,3837107434709196111889),(472,31435871731111196889522201),(474,262474421489161483201370275844),(484,2535563671855448907461402672087084),(495,2576128491667288936085707345477676),(507,756685010740740136),(509,15436906723),(514,33249260523574189116170278),(516,38387896273767753061204000),(517,8449613206687674122437),(525,125907840303268),(526,13208422760010325221414),(529,10330415389651463372805),(530,115457101795687044351639596),(532,31433842382079911780335633),(537,115465033918169381509677135),(540,314470321470415540720478142508),(542,15200689127221835259936),(543,12987079838376689066064),(545,38388006882169101574660118),(547,4685936918815998140441),(549,15385147574503101579341),(553,130307430383788),(558,29319919527919614859411478),(559,950348592085876873),(562,125909249466501),(563,810732054760554512),(569,12987070831176427241489),(572,8707854109071897763973),(573,6641530511650326749316),(575,1927607717301207090),(583,15237573608719084118071),(584,37782510954693660795731988),(585,4686035996358532849689),(586,126034501659974902867107860),(588,127008962420909),(595,124830114095222515898785879),(596,250079908047615781915729231880),(597,12214255669),(599,1823994134176776196),(601,13758505093),(603,4685909891718528278550),(604,32039854998555396720312336),(605,1031448574247477381),(606,3547445),(607,14499618272979467206722),(608,10330424401798990340103),(609,119860593524832),(614,13960265861),(619,3514649),(620,3547417),(621,3318043),(623,8781690634859114512588),(626,3481897),(627,3547433),(628,14942340130748496445506),(629,124826092304153396034289690),(630,114362498097287),(631,1819512527466643500),(632,1842030525603495980),(633,4685909891719534927897),(634,1400686560898859058),(636,959381083127947397),(639,4685909891719534927894),(640,936844940499099784),(642,3137847),(645,3547447),(646,80273342496875),(652,3547457),(654,130857387704417),(655,11437445230550093045801),(656,84628386433217747979804692),(657,3099395315889445421062),(659,1026900988382969956),(660,1787965337157812228),(662,954843394345042004),(664,80273342496892),(665,80273342496894),(666,127008492937429),(670,995415928467341437),(671,7674624745369370738828),(674,27808430166941764950343700),(676,1031445275242373253),(677,13959995525),(678,117658214178902),(680,963850593599782998),(681,819735405523927094),(682,1035908187637710950),(685,963862685744357416),(687,684627416702812184),(689,80273342496864),(691,3416421),(692,118211594346631),(694,129757876101316),(695,3449191),(696,3481959),(700,269902968788186869195566759980),(702,118211795796118),(704,10330415394599735599109),(705,1860056471401062422),(707,1278005),(708,125908377272456),(710,117111747141780),(711,15369781453),(712,1017935026518900883),(714,115154243070420634778779670),(715,1126024165952250003),(716,1720444882952609847),(718,4685968442362444513312),(722,262470492037476332793191841836),(729,1017933924859789459),(730,1819512527466668073),(733,1026937277233332422),(734,29319919527918515213860884),(735,27808430103891370167156756),(736,6678478045741919027240),(737,117112082473093),(739,13288743047),(740,38387896215219308503482400),(741,130857387728993),(742,127008023118020),(746,548888),(747,1335320),(751,31133566403654604560826376),(752,120960709206212),(759,117110270566547),(762,38386973864499874327928857),(763,125908847075538),(766,100066028134454),(767,125908377272518),(768,14647012062339038109700),(770,38387453520386983515840553),(772,1040449725718257799),(773,4612122917624860639254),(774,12617964804669589348377),(782,123314344747336099095494722),(784,117111277027461),(785,3468379716618840866835),(786,64079746868077093224218708),(787,1265541735216627734),(788,15906406536),(790,262463237744553761983627837444),(792,120960574963845),(795,1261061223655587860),(796,100066832932904),(797,4685909893919564873760),(798,1396149973036507155),(799,85772108308513),(801,1022632168259496368033604354070),(806,12987079838376621940768),(812,1010196854899879905402200621122),(817,314466089898014508338383159316),(827,14698602646),(828,14430150791),(838,824256599484973119),(839,990909030104211613),(841,108202698242201285109932073),(843,8449626707038980866180),(846,8449559153044570308740),(847,122060220809239),(849,120960574529669),(853,14899929223),(856,125908376821907),(857,15503999183),(858,1819524075560099884),(862,125908377288852),(863,122060220588179),(864,127008023019656),(871,15369674915),(874,13134550210372281212969),(875,959353042561581201),(879,1441205211233591313),(883,12544240884268099321933),(888,117112082899092),(889,1589788262325731348),(890,1720444885033271358),(892,114860497212369227316109380),(893,13960249479),(894,28412966809682178847457300),(895,3383639),(896,3383607),(897,1265562078530912324),(898,18740379584583234373206036),(899,25691961310803128658108438),(900,3416445),(902,37783433323428041827393568),(903,7859114702455671259283),(905,119687567288493311217205314),(906,12618144956902430924870),(907,981901830849265812),(911,120960574496901),(913,3383679),(914,3137917),(915,815239504021577868),(916,117112082432133),(917,117112082702469),(919,127008023093384),(920,38387453493361538668937248),(921,3416405),(922,1720444884832075831),(923,29319919527919614859722784),(924,127008023134358),(925,567044848352607465658708041748),(926,114362364010661),(927,10268082216),(928,12987070831176964505632),(930,968383332164452484),(931,127008962560166),(932,224857241853998),(934,117111746961556),(935,114362498097297),(936,11363577185613537116185),(937,2150190453584401461496005454520324),(940,118210789040275),(942,122060220833927),(943,13758939272),(944,3416373),(946,14430126215),(947,208915598762076),(949,4685909891718528278553),(950,6198808653876867432469),(952,116553870114840),(953,3624304664),(954,1396185707164614694),(955,118211393142934),(957,125909249728676),(959,13758922888),(960,14295867528),(961,1396185707164639270),(963,1724930340168548422),(964,38387896201690914952200230),(965,876597),(966,98967321813032),(967,1711436585126035507),(969,1441221703438303264),(970,1040455773166420136),(971,1396149973036736550),(972,4685968444013389733913),(973,1040457422433861800),(974,1724912745834659862),(978,981897982156128310),(979,122060220833990),(980,1387199398496583700),(983,119860593524860),(984,21104030009139818081447655068085469228),(985,986405430476644500),(986,120960574726291),(989,68916667739741308687400985),(990,981897982156013608),(991,222108462784558),(992,92369446740008),(993,1261083214357930004),(994,127007552766087),(995,11363577184513824161817),(996,41407996965785061592080406),(997,1720444882952634419),(999,18740379517029239962648584),(1000,3210116312180875042841),(1002,38388006954232195318456352),(1004,130857387729094),(1006,1720444885033402430),(1007,12215091254),(1008,125355601207437),(1010,702645113209921557),(1011,10330559509787811454981),(1012,4685909891720541560854),(1013,127008761372838),(1014,1062268010808539364670174339093),(1015,1261083213888143380),(1016,130857387729111),(1017,115465402853049207104331808),(1018,108312969494662),(1021,257506036793989633953746812936),(1022,115465402853036562720612384),(1023,968378385771675814),(1024,14093884496543492988990),(1025,1396185707164614678),(1026,1720444885033271343),(1027,309514329408786528776199782420),(1028,1396185707164639254),(1029,1616862088905768998),(1030,13893140616),(1033,120410818699412),(1034,14430101639),(1035,127006747459719),(1037,15369609380),(1039,127008023117960),(1040,2941239),(1041,122408425186410819356295234),(1042,119688342092277903713206338),(1043,15503843494),(1044,15503769763),(1045,119860593524862),(1046,120960709206164),(1047,85772108537880),(1048,12987070831177568526368),(1050,819708464737198134),(1051,959366236432547868),(1052,981901280825409620),(1054,118211795656837),(1055,114362967720069),(1058,14430126287),(1060,981897982155882520),(1062,118211459817607),(1063,959366236768223379),(1064,125908511531156),(1068,876598),(1069,124809201172684),(1072,127008962683044),(1073,15503482966),(1075,126457595928741),(1076,15839568035),(1077,14942245541958624911366),(1078,11806353090425982885913),(1081,69275742871637),(1083,14832754844),(1085,127008023134355),(1088,12986944728738600443921),(1090,8523427206229543993549)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751260,get4 s2751260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d401ac03503dd 0x199c3b9866908ce 0xa42ed873f0006 0xd6401d40578ce6) (w 0x15c01686650782 0x19cc334803d0546 0x176c39f80030cce 0x9cc2fd80290ee6)) (q (w 0x1e429f40038ce6 0xb613884248053 0x49a01dc3c30d6d 0x534041403d8796) (w 0xfe219803e80af 0x1b1402fc02b0d6d 0x1e606a872880eb 0x1dea040c18f0475))) (q (q (w 0x20e15986bd0142 0x27610780b50a3d 0x1722050c3db0921 0x2d61ed845d08ea) (w 0xb92040c20f0101 0xb4426640c1859e 0x3860e2845281ab 0x3a61e083c70c05)) (q (w 0xa075c3c50f61 0x3ce12680ed8956 0x5ea07cc26d0005 0x19ec118838306ce) (w 0x10243ea840f076e 0x51c22a846908c2 0x19fc24583db0a3a 0x3b411487730d16)))) (q (q (q (w 0x1e6c34483f90cfa 0x19c3df40ed81e6 0x1d40fa829a81e7 0x19041fc805d0622) (w 0x11a4206840f0066 0x4a019c3f90a3a 0x9b4019405d8b66 0xce07680a70006)) (q (w 0x3e208bc2bb0011 0x1b42053c6d1014e 0x29c076411d84da 0x8c12940338066) (w 0x3b61148252814f 0xa5a091c27109e1 0xfb41f783b70682 0x4a60118002824f))) (q (q (w 0xa09cc4830e71 0x19fc08e8141848e 0x54607b8552829f 0x1e920adc0c50bf9) (w 0x5420b3c349069e 0xcc42a94151808a 0x5441ce848306da 0xf8c0b3881f01aa)) (q (w 0x207a0a8c67d05a2 0x8b43f581670376 0xe7c1cc848306d6 0x54633e82d102a2) (w 0xa343d282ad0cf5 0xbbc17682c1059a 0x1c8c219802c82d7 0xd641ba853b0dfe))))) (q (q (q (q (w 0xb61ed848b0782 0xcfc0dd804703e1 0xab43d28461104e 0xb94151802d0cf6) (w 0x1a2c0b3816b082a 0x94a0b6c14f02a2 0x45602482ab022a 0x117c1db863f0e6d)) (q (w 0xe1c3a6835706d2 0x5ee1ed861f070a 0x5ec012815b0539 0xb8414687a50cf6) (w 0x5b41608049059a 0x544345861f02d6 0xfa024c167029e 0x10fc2ab86ff0e46))) (q (q (w 0xb0415285bb0682 0xf041ac828d005a 0xf6c34086850cf6 0xbb4235842c805b) (w 0xb5412980650336 0xc0c06b80cd007f 0xf2c03c82030706 0x56e2fe83670c3e)) (q (w 0x1241d082fb005a 0x53c01984150d16 0x384238404982a2 0x6ec070c1b90342) (w 0x1184413816b008e 0x9040ad83e702ce 0xe240a780330d16 0xf9a0adc04902a2)))) (q (q (q (w 0xe240b3803305ee 0x1260ad804902a2 0xe8417d802d0d15 0x10540a8815b0092) (w 0xb6344814f0066 0x19c3f984f10c39 0x145c2b0826906ee 0x135c26c87330e46)) (q (w 0x11f410884d1099e 0x2e4254810f08ee 0xac42e64049828e 0x120c35982fc82a3) (w 0x4a20adc0790d46 0x91c016416784da 0x180c069862482d7 0x5ee136807482db))) (q (q (w 0x16c40f83550b9d 0x77432d804900a6 0xcc13686d90d4a 0xb41248859029e) (w 0xa7a019c16b0006 0x3d441c846b02a2 0xe7c24183e50a3a 0xcc07e87390cee)) (q (w 0xe2416888630eb2 0xc016814f02f6 0xa040fb403382d6 0xe24168860910c6) (w 0xb4124824b029e 0x3d613686c48093 0xcc024816b0006 0xbb405587c28093)))))) (q (q (q (q (q (w 0x133c2ab846b024e 0x67c16a84a7085a 0x51c1ed8033005a 0x5520a8c14f0092) (w 0x19c02c86a50dca 0x51c311800301f2 0x17bc1fb405987b6 0xc13580590bf2)) (q (w 0x51c084810f006e 0x43c02982ef056a 0x49c1f780ab0682 0x129c28784cf0aae) (w 0xb4019824902d6 0x53c024814707b6 0x17bc38b403782a2 0xa6c1b480a91026))) (q (q (w 0x54412481f7056a 0xb4121823f0496 0x53c01b811f02c2 0x3142c340498066) (w 0x7dc15a829b0092 0x54401b8161023e 0x924125816b0006 0xce0a7802d0066)) (q (w 0xcc01bc26d0be1 0xb40b580030496 0x1260c080028067 0xb6019802d048e) (w 0xc019c26d0055 0x2a612680598d8e 0x47e13084690ad9 0x11c093c46b05d9)))) (q (q (q (w 0x8d43a381f302a3 0x1b4a0aac3f9005a 0x151c39983750782 0xa8c0aa82c10722) (w 0xac1ac8261023e 0xb436380e70152 0xa3a08fc24f0be6 0x8d4000814704ce)) (q (w 0x1b4c2a7802b0dd2 0x1974363802d02c3 0x544213416b8152 0x183416081f30856) (w 0xd64016823502d6 0x1c0a0a8c6c70152 0xb9443980b10546 0xb420a846b0da6))) (q (q (w 0x1b1c054865d06b2 0x6d41ff878e82d7 0x1041ba84e90b6a 0x1c0424784e50072) (w 0x2bc39987090352 0x134426784d5016e 0x51c05883d50a8a 0x10b40c286d310e6)) (q (w 0x10541c7832d02d6 0xd6437482350002 0x39c054865d0056 0x584160802d0d8e) (w 0x1b1c054865d005a 0x47c0a883f30db6 0xe4201cc24f0be6 0x17cc073803902c2))))) (q (q (q (q (w 0x1b1c1ac802d049e 0xe602c80a90cba 0x122020c1590055 0x40c0534059849a) (w 0x17ca053c65d046a 0x1ce436980a701e2 0x8d402c87950906 0x29e01c8389005a)) (q (w 0x1e6c054c321024d 0xe416880a704c2 0xb9201cc02d046a 0x8ca053c2ad062e) (w 0x124058c21f018e 0x12601c86b90112 0x1c7c1c380d904a5 0x184c13986ec818f))) (q (q (w 0x8bc06382fd01b3 0x191417582d5059a 0xd2429e882a823f 0xbb415681518dda) (w 0x47c15a822f05aa 0x124016823500b2 0x58601c86b90c8a 0xe0c06680d704a5)) (q (w 0x20ac13983670c26 0xbb415686ed0692 0x47c15a822f05aa 0x124016823500b2) (w 0x58401c86b90c8a 0x120c198829e823f 0xb411a8381018e 0x58418b815082c3)))) (q (q (q (w 0xe435c864505c6 0x54602c8049023e 0x1ac243823304a5 0xb5408a8533070a) (w 0x1914016823505ca 0x16401c86b90112 0x1ae0a88049023e 0x94c044837f0465)) (q (w 0xcc42428059046a 0x1ac15a853300c6 0x47c02480390d72 0x35c06c4115805a) (w 0x18c1298115052e 0x54403582b50a66 0x8d402c8049023e 0xe601c86b9005a))) (q (q (w 0x10b4024c09305d9 0x93407c405985d6 0x3660d282e700d7 0x56208ac24d0005) (w 0x9b439987e9017a 0x8d400081ef0b4e 0x202205ec3c106b2 0xf4c06e84a30a0a)) (q (w 0x115413e8399073a 0x47e01682d1085a 0x9b40a8c24f0005 0x58636885e702b3) (w 0xb3441384ed01c1 0x1dda070c4610692 0xd9c3d9416b81e2 0x2c43f08726830b))))))) (q (q (q (q (q (q (w 0x94c0ad808f0abe 0xff406c802d046a 0x2f401c415b86aa 0x626139802d02c2) (w 0x9cc2d8815b0ba5 0x17640b08039006a 0x6242f180d9005a 0xd40a685b082b7)) (q (w 0x56c01c8189905e 0x36401685d902c2 0x2f42f1415b8bca 0xf44428848831b) (w 0x11842ec80d70312 0xb401c82730ba6 0x6340b085cb01b2 0xe4016816104e6))) (q (q (w 0x56c2f4826d0006 0xcc43e2403d8bca 0xf60ac803c82b7 0x566016827d0071) (w 0xb411a81390f29 0x133407b855e8273 0xd541688139011e 0x5640b086df0b62)) (q (w 0x36401e824f0bb2 0x8f406e81388313 0x20041388315030e 0xb420a848b093e) (w 0x1c0406c85d902b2 0x93c133850f0e46 0x62401c8161007a 0x3e62f8803d81f2)))) (q (q (q (w 0x55419c812b0f5d 0xf40b080d90b96 0x1b620acc03d0db2 0xd9c0414187807a) (w 0x5641fc824f00ea 0x61c06c80f9007a 0xb411a81870f36 0x3843d7408381b2)) (q (w 0x184406681850e9a 0xb41fe823504d6 0x20c2f8824f0006 0x4e2041c03d01b2) (w 0x3642f8807501e2 0xe201ec083007a 0x20e01e802d01de 0x4ac231805d039d))) (q (q (w 0x7cc10f83390932 0x18ac01682350aa2 0x552066c3f908ca 0x8c2e580cd05aa) (w 0x93401e80830ca2 0x1f62041c00300ea 0x36618d80cd82aa 0x22a070c0cd0b75)) (q (w 0x153c267850b0216 0x9f4073860d0296 0x30c092408b86b2 0x1f44303814d0236) (w 0x3842b182a3063e 0xb0426682e501b2 0x17141aa808f0116 0x1b34329827d0266))))) (q (q (q (q (w 0x1d412680390d5e 0xc04186bb01ce 0x352041c02d007a 0x3dc1f18563071a) (w 0x120c1cc813901f6 0xb4401682350f2a 0x155c2c1803881ab 0x196c32781471062)) (q (w 0x1e6c1c4803d0046 0xe641e9813901ba 0xb411a87950906 0x20c06a82d1049a) (w 0xbaa041c003049a 0x137a06ac2d50662 0xc1206cc34f08d6 0x7e412d40e18012))) (q (q (w 0x40c11a806902a6 0x1542078c03d005a 0x118c078853101de 0xb411a81010a3a) (w 0x3c601c803d0206 0x1b4407cc2730c0d 0x3841e680f10203 0xb341f380d905de)) (q (w 0xda41be80d503e6 0x8d4241836706ca 0x191206ac24d005a 0x3662b1855109e6) (w 0xb041c280150556 0xb0406c829c81e3 0xb427f803881b3 0xf412687bb01ba)))) (q (q (q (w 0xf2c1d7884f0202 0xab415980d90026 0xb3416882d501e2 0x1cac01e802d0582) (w 0xf2c08040f181aa 0x2c40ec832a8217 0x54126834908c2 0x54156810b0026)) (q (w 0x194407b81388237 0xacc126803d0046 0x9f405a4125802a 0x4ce3e0865a816b) (w 0xedc0a380b50071 0x2d6016803d01ce 0x4920aac1e30879 0xe205ac11b016a))) (q (q (w 0xedc01e802d02aa 0x10b402486c08237 0x14d402880450752 0x8c32883f70272) (w 0x1cac126803d019a 0x1240a3811a8093 0x2d407880d5007a 0x3a024c0030106)) (q (w 0x46e18b80cd8692 0x3a092c15302e5 0xbb41568047104e 0x158c085811b05ca) (w 0x1cac07880b50092 0x126041800301aa 0x171401c827d03bd 0x194c2e3803d005a)))))) (q (q (q (q (q (w 0xe0c14d80ab05aa 0x1ed41b383370e56 0x16205ac24d0c5e 0x492026c045009a) (w 0x24c06b800f011e 0x120c1c08383055a 0xb411a842b085a 0x2d4026803d0206)) (q (w 0xbb43af80cc809b 0x13605a804d008e 0x7cc2b184830e55 0x9340168235009a) (w 0xad4063404d8f6a 0x158c16a804c80b3 0x8d412680590f6a 0x78c01c404d805a))) (q (q (w 0x2ac31b808f899e 0x2d601e802d01ce 0x120c1b38093084d 0x8a049c383070e) (w 0x148205ac03d016a 0x23e01e802d011e 0x17e404786790ca1 0x8c406b8861016a)) (q (w 0x23e12680930156 0x1944049c7990071 0x8a05ac03d005a 0xf401680b50126) (w 0x4e42168455049a 0x17fc1768045008e 0x8e026824d011e 0x1ed401182a103e5)))) (q (q (q (w 0xb411a824d00b2 0xb4416a80d88047 0x1243da80590046 0xf401682350106) (w 0x18b2011c003049a 0x19c31e84c10fce 0x146428584d904ce 0x11e13e82350002)) (q (w 0x1c041ba847d0ee9 0x12626884cf0e66 0x1b12026c00f01c1 0x2dc1ae40598a9a) (w 0x9ec4364083815e 0x37c31b408f89de 0x1e6c05487f0816b 0x2a6016823505a2))) (q (q (w 0x94c19086290ad9 0x8c114802d046a 0x1f62063c03d0206 0x172066c2df08d6) (w 0x440cc805d844a 0x3340ad82ed01b2 0xc840bc8175018e 0x2a409586b304a6)) (q (w 0x8a4081823507f2 0x2a601e802d0046 0x40402c814702a9 0x6141c183b7018f) (w 0x33601c803d005a 0x51c07383db0df9 0x31408080d580b2 0xb0416880cd0156))))) (q (q (q (q (w 0xe41b7803d005a 0x10ac0dd8126819b 0x8d412980cd084e 0x8a401e8103005a) (w 0x3140c240cd8046 0x2a406682be81c3 0x1642002c013000a 0x8d41c08385044e)) (q (w 0x8a066c36f005a 0x6ec36040f182f6 0x8d412980f10fd6 0x8a401e8103005a) (w 0x17400280cd0046 0x11ac2dd40058026 0xb44078405d884e 0x40202ec0a900ba))) (q (q (w 0xd9c03c846b0a3a 0x1b400482b505de 0x1416882d501b2 0x8a4016823504a6) (w 0x17401e81030046 0x6ec310822e80f3 0x1e4414842b0336 0x8d4002825300ba)) (q (w 0x8a401e8103005a 0x8a002c6b30046 0xf8c261405d84da 0x3361f1883880f3) (w 0xa8c26c87ef05d5 0x3661f585bd0ac2 0x3641e083e30f5d 0xcd403c80cd0172)))) (q (q (q (w 0x16ec06e83d30682 0x3c416887390732 0x120c054803d0046 0x6ec1294079800a) (w 0xcec19a842d05da 0x8c1148103046a 0xb441cc803d005a 0xa6c028811e8153)) (q (w 0x20b42f08631013e 0x2a442d83a90072 0x8c16887390732 0xfa04fc48302ca) (w 0xf4081802d046a 0x31a01fc0230452 0xf401683b70796 0x3e407780588153))) (q (q (w 0xe04318829b01c2 0xe401e802d0152 0x120c0b2885b007e 0xfe0028079013e) (w 0xb3441383490645 0x40c016823504a6 0xfc0118229007a 0x39c25b8038807f)) (q (w 0x27c01f86d10d8a 0xf4016800500f2 0x35401c40058046 0x29c1e682c105a2) (w 0xb437883810156 0x1415686d1007a 0x1b1422a80928073 0xe424183650a3a)))))))) (q (q (q (q (q (q (q (w 0xe6368803d005a 0x1fac17c848310f5 0x1cbc0dd806d00ca 0x1904002803900ea) (w 0x40c016823504a6 0x1740118229007a 0x8e3798740800b 0xb61b680f70735)) (q (w 0xd3c157873d1035 0xf602782dc8073 0x5a201fc50b0f2d 0x5aa027c193032a) (w 0x35c00140598596 0x1d6099826d00bb 0xfda03cc26d0cb5 0xab441e8765002a))) (q (q (w 0x96412f409386ca 0x5c2d786010a16 0x10e41fb81930e6a 0x9c413386ab0b4a) (w 0xf4c41283dd02ae 0xf0403e87c10c76 0x192431c80930c9e 0xc1c32b864b048e)) (q (w 0x197424580050caa 0xc12785d9028e 0x192200bc65b00f2 0x4ca03cc0e7048e) (w 0x24e32d80750e9a 0x27e32d826d0e7d 0x4340598055068d 0x1bfc29b84d90aae)))) (q (q (q (w 0x14a41c884bf0a9e 0x2bc1da83d90e26 0x1514305845d016e 0x17640a3878d00f2) (w 0xc1c32b864b013e 0xf041ac80050caa 0x1944049864f0cb6 0x156c4184017802e)) (q (w 0x1043998559028e 0x32c00140418ca2 0x196c13985f904da 0x1d603a864e80ab) (w 0x16615c80590f79 0x1e607d85c10f81 0xe7c16c85c10265 0x1e433b87bd07ca))) (q (q (w 0x5c32d826d0006 0x2ac020807480f3 0x196c02a85d900f2 0x122c13a87748083) (w 0x91c324804f0cba 0x1564285827104ce 0x195432b864b0ac2 0x1e4a027c78d000a)) (q (w 0x55c03b851903f6 0x122c324849b0b42 0xc342db865d048e 0x13c05984730682) (w 0xf043c681030eda 0x1ef41898776809f 0x8a02ac6170cee 0x15406e85bf0612))))) (q (q (q (q (w 0x1762011c3c1009e 0x5c011804f80b2 0x51c02740238cb6 0x64c3ce8734809f) (w 0xbd413884f10872 0x122c31d807d07ba 0x1924133865d0c72 0x192c02a80dd01fa)) (q (w 0x13c00286550cae 0x196c32780230782 0x1ef2011c017009e 0x1642027c3a907ca) (w 0x1e9c1fb8313014a 0x13c30b813b0eba 0x20b442882b507f6 0x5c00280230392))) (q (q (w 0x87c00140178082 0x1924223865c8047 0xc0028655048e 0x1944136873f0bb2) (w 0xa00bc65b002e 0x8a406d40418466 0x1560698002809f 0xa02cc0c30005)) (q (w 0x87400140758462 0x1e60be800280ef 0xa049c22902fd 0x55c001409f81a2) (w 0x29e3958002814b 0x1a72054c8370005 0x20f400140b38452 0x31e14380028187)))) (q (q (q (w 0x1a5a065c4650005 0x8a423d40cd8452 0x5600a800281a3 0x672069c22903fd) (w 0x8a400540d58452 0xc611480308017 0xa046c08d0005 0x5b400140b18162)) (q (w 0xe347800281af 0x6c1bc847d0f8d 0x1dc020401b803a 0x1de1338122803b) (w 0x95423b880b0839 0x98c00f801881b3 0x54200cc20f025a 0x8c387401f81ea))) (q (q (w 0x1b3c22f85888047 0xc5c1e840db8d62 0xc64199804c81c3 0x120c159840d05d6) (w 0x1ac4367845f06ce 0x18c14e40db81b6 0x332078c2ef05ca 0xa7415082eb00e2)) (q (w 0xacc04f86b10d9e 0xf2038c0db0b86 0xea440b86bd0226 0xd2418b800f075e) (w 0x1b3c35885c301e2 0xbac16980db0bee 0xf603882b300c6 0x1cc23681bd02ed)))))) (q (q (q (q (q (w 0xf441b386bd004a 0xbac172831706aa 0x1af2031c03d0566 0xacc03680250062) (w 0xbbc23684128063 0x21441598025005e 0xbc068839a805f 0xbe1b28851007a)) (q (w 0x206c43380390125 0x38440d82ef004e 0xb4401783a907a2 0xb72013c0630566) (w 0x18c013800510ee 0x120c2c783d0804f 0x9c00580d50d7a 0x13a005c03d0566))) (q (q (w 0xe1c24183690976 0xf4159800b0702 0x194406800e8017 0xd9c059829f0b1e) (w 0xe042a482030906 0x9e00582b30d9e 0x2cc14f834905d1 0xacc3678369009a)) (q (w 0x3c1a480c0805f 0xb94236840c8073 0x31414e80638542 0xe4367802f0d7a) (w 0x2c01383cd0796 0xc40c1402f8566 0x2c01383cb005e 0x32c17f400b8566)))) (q (q (q (w 0x614241804d0072 0x1b3c02e874d0d7a 0x9e159800b002a 0xbe414f83d10701) (w 0xacc00580150d9e 0xd3c37d4027804e 0x120c053402f8072 0xbc01340318196)) (q (w 0x9e00580310566 0x1af423680750825 0x9c18186fb06ce 0x2c00a86cf0062) (w 0x111c370400b8566 0x69c3a9822a802b 0x5e00b8652804f 0xaa017c0790081))) (q (q (w 0x12bc0794031817a 0x20d433d40398b02 0x3a401d8610809b 0x1ccc38486f88077) (w 0x2408b841a80cb 0x1c623e854480db 0x136427381910071 0xf7444040398a32)) (q (w 0x1d6410869280e7 0x1d22021c0430055 0x4f42f3409f80ce 0x51c2e240a78c7e) (w 0x5242f340b38b62 0xb440f940bd8286 0x1444435808e8183 0x130413882670e76))))) (q (q (q (q (w 0x51c245804900ca 0x2c29683c10a66 0x1434222831d08a6 0x15540c7855f0522) (w 0x5c15082350182 0x71c3fa82a30a62 0x41c2ef40498536 0x5bc107808103ca)) (q (w 0x12443485270252 0x15542af8389002e 0xa8c15082350182 0x45400b40498536) (w 0x1f41ed81670103 0x14c429983c104da 0x142eb8555028e 0x158c14d82910a1a))) (q (q (w 0x58c15f83070a5a 0x1f614d86410536 0x1ae00b806b0a61 0x30603e86cf0535) (w 0x4542a980490aa1 0x169c2cf81410fda 0x1cec032849b0172 0x175c2078103088a)) (q (w 0xf04245829b0546 0x1f429885630a5a 0x191406082a10fea 0x2a406b40498536) (w 0x1f605e80b280cb 0xaa054c28d0055 0x116405140a18142 0x2ce21a85788147)))) (q (q (q (w 0x6a05ec3db0209 0x94400b401b816e 0x33612480168183 0x68a00bc1bf002d) (w 0x69404940d1834a 0x3560d280ec8127 0x18e14e804900c5 0xc206bc26d0a61)) (q (w 0x35c0a8403184e6 0x386077853281b7 0x18343a083090769 0x150c2a785610086) (w 0x201c14780af016e 0x39c305835904ce 0x3842984043828e 0x2de2b180db0abe))) (q (q (w 0x35c05b81410aa5 0x18c0af8410816f 0x158a024c2a10092 0x2dc03580490252) (w 0x12606b80db0abe 0x1a8a031c27d0139 0x614261406b85fa 0x15f204ec05d0e9a)) (q (w 0x1dfa022c2d3008a 0x4bc01440b7855e 0xcc35740db850a 0x15c400c86c9007a) (w 0x141c3b0856709ca 0x54410787750a06 0x304125867f031e 0x38636980050d96))))))) (q (q (q (q (q (q (w 0x3a613f84590fb9 0xe4a035c06b0091 0xe3441f40ed87b6 0x3c009804881e3) (w 0xadc02440098012 0x88c027858c801f 0x3ce07086ba8027 0x12207bc0870011)) (q (w 0x1e0088007001a 0x2d2006c0f30bcd 0x8d400084af10d6 0x24e23c80928023) (w 0x5341a980f7012d 0x10dc39a8858812f 0x1a343e540b58876 0xf9409b40f3841a))) (q (q (w 0x3f41a680870052 0x1872014c007029a 0x21e1ee83e9013e 0x16742d781e1007d) (w 0x9f41ee845b0946 0x27e3a4861c807f 0x15cc2d787fd0129 0x9a410340958ac2)) (q (w 0x115c398859d0686 0x27e132809f07ba 0x1ccc26b801b0845 0x140c28482890ec2) (w 0x38c01f81ab0c3a 0x9f4383809f01be 0x1ea400b401b841e 0xbb42c1846f09ee)))) (q (q (q (w 0x15f4022805101ba 0x1844062874501ae 0x1bb4344820f04d6 0x18c406683d30156) (w 0x1c1b2804b105a 0x33400d804c802f 0x51c00b86b70dda 0x1b8437286a5076e)) (q (w 0x6e13682e7000a 0x24a01fc3e30011 0xabc40d844d00fe 0x1fe1f2840a808b) (w 0x1b82049c2690871 0x128a04fc00504da 0x16bc04385990126 0x1e0c380850b0a1e))) (q (q (w 0x1692049c18f04fa 0x9c0c584bd012a 0x5bc0b887fb080a 0x128a013c439085e) (w 0xa2c41184950b4e 0x9c0fe85b503a6 0x51c13482650872 0x20b435b4027885e)) (q (w 0x3ca055c3b70156 0x3fc02885650e46 0x35c34481e504c6 0x80c03183d30546) (w 0xd9402585e10c62 0x1bb400386b70be2 0x6c13680ab076e 0x4d435b4051813e))))) (q (q (q (q (w 0x14613683b700a2 0x1b64025807f0bc1 0x9b400383b70d6e 0x22025c58700a2) (w 0x173c0298029016e 0x22028c145021e 0x16941a08325008a 0x9a4033808707de)) (q (w 0x136428b856104ca 0x3f433b805109ae 0xefc1dc83b701aa 0x1b6406986e50d4a) (w 0x11637685f1028e 0x34c2f880270dd9 0xee402286a50dca 0x24c3764027877e))) (q (q (w 0xee41b9824b009a 0x9c08185d5077e 0x12c1b9803b0dca 0x47400d826d013e) (w 0x88c06d87fe8037 0x21406880490d7e 0x2403d84b300ae 0x1c1aa8029029a)) (q (w 0x9e00280fd0cee 0xa61e683cb0011 0xfc4010830906e1 0x15843a8837706f6) (w 0x134426c87610e66 0x70415e40218172 0x193403983091046 0x9941bd83ed07e2)))) (q (q (q (w 0x1ccc28b856104d2 0x51c26884d709b2 0x2114035403b8172 0x1161b285ef0ad2) (w 0xbfa025c007039d 0x1c1894051800e 0x18e003815c80af 0x142003c0070121)) (q (w 0xa42c34051902a 0xd94422826d002e 0x15c02980f0802f 0xb41cf810f01ae) (w 0xf7433b80210d56 0x198c06e80e307a6 0x1b94069827d0e0a 0x9b40a386b70dda))) (q (q (w 0x8406684aa8043 0x91200bc11d002e 0x165c12e81cb01a2 0x1e04012804f0026) (w 0x4ec33b80090e2e 0xfec07e8845008a 0x3542b480050016 0x512009c01706ca)) (q (w 0x184401385cf0076 0x1adc37680d304d6 0x12ac42c80170d4a 0x47413680130042) (w 0x2ea009c0370036 0x1d3c1778007056e 0x173c308806f06aa 0x64067826b0db2)))))) (q (q (q (q (q (w 0x159c27285710a1e 0x140c28387010ec2 0x1b84376818f0f06 0x12ac060800504da) (w 0x1e009811d0496 0x3b4185852304c5 0xe42a785610ad6 0x2b405c816f085e)) (q (w 0x1e1c24e4013828e 0x17c401e86d8802f 0x6e00f85e48033 0x1b42010c00701e9) (w 0x8413686890ed6 0x9e06680258302 0xd5427c85c70091 0xb0438a84b8806f))) (q (q (w 0x25401b83ef0616 0xe42e7854f0ac2 0x10bc0098213074e 0x2c36c85ef02de) (w 0x9c135826d0c22 0xf6c0a3809f004a 0x10bc36a40138042 0x2c2a386990ace)) (q (w 0x1e2c0094025852a 0x27c0108027004a 0x9b435b4013823a 0x4c0108033004b) (w 0x115c16180168027 0xb0401b401787c2 0x4e00981808043 0x17c2013c26d05ce)))) (q (q (q (w 0x1437040378026 0x184436b85ce8073 0x12dc135820501ba 0xe437680190136) (w 0x9c01b80070036 0x92c34440198026 0x9413680370032 0x4c00d8033023a)) (q (w 0xf1432c4007800e 0x13ac15481188027 0x1bfc1ea835f091a 0x9620c87348033) (w 0x8a013c0070101 0x1dc0094023800e 0xde18680b28067 0xc05280510051))) (q (q (w 0x190a001c00706ca 0xc401540298e02 0xfc41eb80368063 0x12201bc7f307da) (w 0xdc24d402f805e 0x11c2b085a10b5e 0xde0a3848b04e2 0x441338271011d)) (q (w 0x44428c84d90982 0x189a008c1470ac2 0x23201cc10900e2 0x2c3b8403b800e) (w 0x1c0a8403d800e 0x1aac40a803e808b 0x1c2c780cb0092 0x1d94063802e807f))))) (q (q (q (q (w 0x29401f84850906 0x11e13980070ba6 0x11c00d80310be5 0xec01e80450bba) (w 0xf600586b68037 0x11b406e87c905dd 0xadc03684130cee 0x1d94422804900f2)) (q (w 0x11e003803f0906 0xb430883d30be9 0x63c13e8047014a 0x51c04086ed0dc2) (w 0x1401e802b0d8a 0xf600d8689000e 0x120c3b28065005d 0x180c052803f090a))) (q (q (w 0x2c07782730d5a 0xbe00586b9000e 0xdc3b387250169 0x15402040378782) (w 0x124242804f80f2 0x1c35580a5007e 0xe4241869e80a3 0x14401687e5007e)) (q (w 0x63c41886c707a6 0x1ba437180110086 0x51c1e08103000a 0xff40178027006e) (w 0x1d9402780488023 0x29401f84850906 0xf400887df000e 0x11fa016c01b0002)))) (q (q (q (w 0x9c420b827f0432 0x6b43ea80af017a 0x122c1ed80a10152 0xbe0038359028e) (w 0x134016867d0d16 0x4433d86850d06 0x6c00280010016 0xac3624011807a)) (q (w 0x18403480488037 0x10dc2ca8766805b 0xf040c780e70086 0xe60038040806f) (w 0x1dc201ec00700b9 0x1c3b94041800e 0x13e00381408087 0x4a2028c0070149))) (q (q (w 0x1c0614057800e 0x18600380b080bb 0x15202cc00700b1 0x1c00e4055800e) (w 0x1e003809c803b 0xbba032c01102c1 0xd540168765001e 0x11c01f807d0906)) (q (w 0x9c0c7810300a2 0x4413e80050d96 0x19400886d101f2 0x20a007c0110da6) (w 0x140c1d287330896 0x22c11e8017058a 0xd64073827d0916 0xff401386d3031e))))))))) (q (q (q (q (q (w 0x1436586cd0002 0x1aec00580110d5e 0x2c357800f0036 0x122005c0650022) (w 0x74025400f80aa 0x2c008867e807f 0x174001400b809e 0x3e02c800e8007)) (q (w 0x15c008c82f0075 0x9c023c00b008a 0x1d411e40038006 0xe6c1cc80dd0582) (w 0xe342a5404b831e 0x12c243836b0072 0x144355800f0092 0x4640e684e88073))) (q (q (w 0x21242d38217060e 0xf941f186f50f12 0x13bc26d803907a6 0x17b4090826704e2) (w 0x122c05183f5031e 0x17a43028457085e 0x9c02b85eb04fa 0xec021800b000a)) (q (w 0x11402b80010082 0x2c0018027009e 0x322001c027008e 0x179c2e2807d00b6) (w 0x3c3fa803e8073 0x213428082ef0132 0x5340288355005a 0x114364842f0072)))) (q (q (q (w 0x13c33f818f04fa 0x9c00280030d96 0x11541a5400f8016 0x1b2421780d90072) (w 0xfe005818f04fa 0xe001800f0201 0x7c35d80570bc9 0xe00580270006)) (q (w 0xba007c0310bc5 0x1a1433d8683009a 0xfb400c8556803f 0x661ed843901d6) (w 0x52017c0bf1009 0xec0278689000a 0x8434940158006 0xfd4217803d0046))) (q (q (w 0x17a42f580110b62 0x2c06e8005008a 0x9f42d484430ade 0xf6c02180350262) (w 0x4600a80270006 0x1022010c0330359 0x13c426d80130032 0xc9401082790d6a)) (q (w 0x61438682710012 0x1a0c090803d0e9a 0x42fe86810d0a 0x51c01780ef0916) (w 0x14027800b07b6 0x5401380110006 0x10c022800e8003 0x7a007c0030002))))) (q (q (q (q (w 0x1400180ef009e 0x4001805f001e 0x8f2007c6d10003 0x1c04391814b004a) (w 0xe24000800d01ce 0x432008c27d0006 0xbb40038053014e 0xec41aa82c1007e)) (q (w 0x9c0c7842f0072 0x9f41e98011099e 0x34364849301ce 0x3c24580e10712) (w 0x400286cb0006 0x1e000814f0016 0x1a541e486e707bd 0xc1ac802b0d9a))) (q (q (w 0x436480070d5e 0x13d4401400f8016 0x1abc015848b06b2 0xe2400680e7000e) (w 0x1e72009c0030002 0x85400780e90326 0x5c29d82710026 0xfd4008849304fa)) (q (w 0x3407380050d96 0x122c36483590712 0x400386af0056 0x40a7800b0006) (w 0xe02285f28003 0x18401640078002 0x18c1aa8185012e 0x1742006c03d003a)))) (q (q (q (w 0xbb4006805301ca 0x51c00482c10692 0x1d34217818f0762 0xf400286e3030a) (w 0x15c07380890db6 0x2c0008027000e 0x9c10284288013 0x70c1638028801b)) (q (w 0x9bc267827b04ee 0xbb4029810d0f9e 0xb0c00685d106aa 0x10bc0c783b10582) (w 0x184c09f80050dc6 0x1c02b80e70012 0x9c00086db0dd2 0x13c34540078016))) (q (q (w 0x1b4c00080070013 0x1e00086b90002 0x41c480570005 0x4369800b004e) (w 0x6c01b8002801b 0x1b8c36d842f0d52 0x400686c7000a 0x240058007004e)) (w 0x10da6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h32 h44 h58 h59 h64 h79 h100 h108 h116 h120 h122 h123 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123) 124)
  have u92 := (R u124 (R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123) 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751260 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1193 32),Z2554,Z3948⟩,⟨Z300,Z1566,(R u121 Z2940 121),Z4057⟩,⟨Z562,(R u101 Z1895 101),Z3572,Z562⟩,⟨Z932,(R (R Z2164 u108 108) u122 122),Z3825,Z932⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z1274 121),(R Z2620 u59 59),Z3990⟩,⟨(R u65 Z437 65),(R u101 (R u65 Z1704 65) 101),(R (R Z3234 u59 59) u64 64),Z4092⟩,⟨Z671,(R u101 Z1939 101),Z3639,Z671⟩,⟨Z983,Z2276,Z3879,Z983⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1372 92),(R u101 (R u85 Z2745 85) 101),(R Z4014 u126 126)⟩,⟨Z489,Z1765,Z3341,Z4127⟩,⟨(R u32 Z793 32),Z2011,Z3713,(R u32 Z793 32)⟩,⟨(R u21 Z1052 21),Z2341,Z3907,(R u21 Z1052 21)⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1493 85),(R u120 Z2838 120),Z4036⟩,⟨Z516,(R u100 Z1848 100),Z3509,(R Z4152 u126 126)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2080 57),Z3764,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1130 21),Z2399,Z3927,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1218 120),(R Z2567 u58 58),Z3953⟩,⟨(R u79 Z344 79),(R (R Z1601 u96 96) u127 127),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4063 u126 126)⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1906 37),Z3578,(R (R Z588 u28 28) u44 44)⟩,⟨Z942,Z2170,Z3840,Z942⟩⟩,⟨⟨(R u65 Z65 65),Z1288,(R (R Z2642 u116 116) u123 123),Z3997⟩,⟨Z455,(R Z1734 u36 36),Z3321,(R Z4101 u127 127)⟩,⟨(R Z722 u94 94),(R u37 Z1960 37),Z3651,(R Z722 u94 94)⟩,⟨Z996,(R u101 Z2304 101),Z3883,Z996⟩⟩,⟨⟨(R u65 Z118 65),(R u124 (R u92 Z1429 92) 124),(R Z2776 u56 56),Z4018⟩,⟨Z496,(R Z1788 u36 36),Z3399,(R Z4133 u112 112)⟩,⟨(R u32 Z797 32),(R u120 (R u100 Z2043 100) 120),Z3719,(R u32 Z797 32)⟩,⟨(R u85 Z1062 85),Z2346,Z3911,(R u85 Z1062 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u32 (R u30 Z1511 30) 32),(R u128 (R u120 Z2887 120) 128),(R Z4041 u112 112)⟩,⟨Z528,(R (R u100 Z1867 100) u116 116),Z3517,(R Z4160 u127 127)⟩,⟨Z894,(R u121 Z2100 121),Z3778,Z894⟩,⟨(R u21 Z1143 21),Z2439,Z3932,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1242 57),(R (R Z2591 u116 116) u122 122),(R Z3959 u126 126)⟩,⟨Z378,Z1659,(R u57 Z3117 57),Z4083⟩,⟨(R u92 Z594 92),(R u37 Z1910 37),Z3615,(R u92 Z594 92)⟩,⟨Z946,(R (R Z2194 u44 44) u59 59),Z3866,Z946⟩⟩,⟨⟨(R u65 Z70 65),(R u92 Z1328 92),(R (R (R Z2668 u36 36) u56 56) u60 60),Z4001⟩,⟨Z469,(R u100 Z1751 100),Z3327,Z4116⟩,⟨(R u79 Z771 79),(R u37 Z1972 37),Z3668,(R u79 Z771 79)⟩,⟨(R Z1011 u28 28),(R u101 Z2316 101),Z3895,(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z130 65),(R u124 (R u92 Z1440 92) 124),(R u120 Z2795 120),Z4024⟩,⟨Z501,(R u100 Z1799 100),Z3433,(R (R Z4139 u112 112) u126 126)⟩,⟨Z814,(R u100 Z2050 100),Z3733,Z814⟩,⟨(R u30 (R u21 Z1078 21) 30),(R (R Z2379 u112 112) u126 126),(R Z3917 u127 127),(R u30 (R u21 Z1078 21) 30)⟩⟩,⟨⟨(R u100 Z187 100),(R u32 (R u30 Z1515 30) 32),(R u120 (R Z2908 u116 116) 120),Z4045⟩,⟨(R u79 Z545 79),(R u37 Z1875 37),Z3525,(R u79 Z545 79)⟩,⟨Z899,Z2112,Z3789,Z899⟩,⟨(R u85 Z1167 85),(R (R Z2461 u44 44) u64 64),(R Z3938 u126 126),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1256,Z2613,Z3983⟩,⟨Z405,(R u37 (R u1 Z1678 1) 37),(R (R Z3155 u126 126) u127 127),Z4087⟩,⟨(R (R Z639 u5 5) u15 15),(R u101 Z1934 101),Z3619,(R (R Z639 u5 5) u15 15)⟩,⟨Z971,(R (R Z2217 u108 108) u123 123),Z3875,Z971⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1364 u28 28) u59 59),(R u37 (R u21 Z2719 21) 37),Z4006⟩,⟨Z475,Z1755,Z3334,(R Z4123 u127 127)⟩,⟨(R u79 Z776 79),(R u101 Z1996 101),Z3696,(R u79 Z776 79)⟩,⟨(R u92 Z1020 92),Z2330,Z3901,(R u92 Z1020 92)⟩⟩,⟨⟨Z155,(R u21 Z1458 21),Z2824,Z4029⟩,⟨Z505,Z1809,Z3439,(R Z4146 u126 126)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2067 57),Z3759,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1103 85),Z2387,Z3922,(R u85 Z1103 85)⟩⟩,⟨⟨Z287,(R u32 Z1557 32),(R u57 Z2926 57),Z4052⟩,⟨Z554,(R u101 Z1890 101),Z3564,Z554⟩,⟨Z925,(R (R Z2141 u44 44) u58 58),Z3816,Z925⟩,⟨(R u85 Z1171 85),(R u121 Z2516 121),Z3943,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1196 32),Z2560,Z3950⟩,⟨(R u79 Z331 79),Z1571,(R u121 Z2942 121),Z4058⟩,⟨Z565,(R u101 Z1898 101),Z3574,Z565⟩,⟨Z933,(R (R Z2166 u108 108) u122 122),Z3830,Z933⟩⟩,⟨⟨Z61,(R u121 Z1277 121),Z2636,Z3991⟩,⟨(R u65 Z440 65),Z1712,(R (R Z3236 u59 59) u64 64),Z4093⟩,⟨(R Z718 u94 94),Z1957,Z3641,(R Z718 u94 94)⟩,⟨Z985,(R u37 Z2278 37),Z3880,Z985⟩⟩,⟨⟨Z113,(R u92 Z1375 92),(R u101 (R u85 Z2746 85) 101),(R Z4015 u127 127)⟩,⟨Z491,Z1782,Z3351,Z4128⟩,⟨(R u32 Z794 32),Z2020,Z3715,(R u32 Z794 32)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2342,Z3908,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u100 Z176 100),(R Z1496 u94 94),(R u120 Z2839 120),Z4037⟩,⟨Z520,(R u100 Z1857 100),Z3510,(R Z4153 u127 127)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u57 Z2083 57),Z3774,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1131 21),(R u79 Z2421 79),Z3929,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1224 120),Z2577,Z3954⟩,⟨(R Z349 u69 69),(R u32 (R u30 Z1608 30) 32),(R u57 Z3106 57),(R Z4064 u127 127)⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1907 37),Z3579,(R (R Z589 u28 28) u44 44)⟩,⟨Z943,Z2188,Z3841,Z943⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1312 u28 28) u58 58),(R (R Z2644 u116 116) u123 123),Z3998⟩,⟨Z459,(R Z1735 u36 36),Z3322,(R Z4102 u127 127)⟩,⟨(R Z723 u94 94),(R u37 Z1961 37),Z3661,(R Z723 u94 94)⟩,⟨Z999,(R u101 Z2307 101),Z3884,Z999⟩⟩,⟨⟨(R u65 Z127 65),(R u124 (R u92 Z1430 92) 124),(R Z2777 u56 56),Z4020⟩,⟨Z497,(R u100 Z1796 100),Z3412,(R Z4134 u112 112)⟩,⟨(R u79 Z804 79),(R u100 Z2044 100),Z3721,(R u79 Z804 79)⟩,⟨(R u85 Z1066 85),Z2362,Z3912,(R u85 Z1066 85)⟩⟩,⟨⟨(R u100 Z182 100),(R u32 (R u30 Z1512 30) 32),(R u128 (R u120 Z2893 120) 128),Z4042⟩,⟨Z532,(R (R (R u100 Z1868 100) u108 108) u116 116),Z3519,(R Z4161 u127 127)⟩,⟨Z896,(R u121 Z2102 121),Z3783,Z896⟩,⟨(R u21 Z1144 21),(R (R Z2456 u44 44) u64 64),Z3933,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1245 57),(R (R Z2593 u116 116) u122 122),(R Z3960 u127 127)⟩,⟨Z401,(R u37 (R u1 Z1666 1) 37),(R u57 Z3118 57),Z4084⟩,⟨(R u92 Z603 92),(R u37 Z1911 37),Z3616,(R u92 Z603 92)⟩,⟨Z954,(R (R Z2195 u44 44) u59 59),Z3868,Z954⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1339 u94 94) u122 122),Z2700,Z4002⟩,⟨Z472,(R u100 Z1752 100),Z3328,Z4117⟩,⟨(R u79 Z772 79),(R u101 Z1985 101),Z3670,(R u79 Z772 79)⟩,⟨(R Z1013 u28 28),(R u101 Z2317 101),Z3898,(R Z1013 u28 28)⟩⟩,⟨⟨Z141,(R (R u92 Z1441 92) u96 96),(R Z2804 u126 126),(R Z4025 u112 112)⟩,⟨Z502,(R u100 Z1800 100),Z3434,(R (R Z4140 u112 112) u127 127)⟩,⟨(R (R Z829 u96 96) u112 112),(R u120 Z2053 120),Z3735,(R (R Z829 u96 96) u112 112)⟩,⟨(R u21 Z1080 21),Z2382,Z3918,(R u21 Z1080 21)⟩⟩,⟨⟨Z188,(R u32 (R u30 Z1516 30) 32),(R u57 Z2923 57),(R Z4048 u126 126)⟩,⟨Z547,(R u37 Z1879 37),Z3545,Z547⟩,⟨Z906,Z2117,Z3792,Z906⟩,⟨(R u85 Z1168 85),Z2488,(R Z3939 u127 127),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1265 121),(R Z2615 u59 59),Z3984⟩,⟨(R u1 Z408 1),(R u101 (R u65 Z1692 65) 101),(R (R Z3179 u58 58) u64 64),Z4088⟩,⟨(R u79 Z645 79),(R u101 Z1936 101),Z3620,(R u79 Z645 79)⟩,⟨Z972,(R (R Z2219 u108 108) u123 123),Z3876,Z972⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1365 u28 28) u59 59),(R u37 (R u21 Z2720 21) 37),Z4007⟩,⟨Z479,Z1757,Z3337,(R Z4124 u112 112)⟩,⟨Z777,(R u101 Z1998 101),Z3707,Z777⟩,⟨(R u92 Z1023 92),Z2332,Z3902,(R u92 Z1023 92)⟩⟩,⟨⟨Z158,(R u85 Z1487 85),Z2826,(R Z4032 u126 126)⟩,⟨Z506,Z1811,Z3447,(R Z4147 u127 127)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 Z2070 57),Z3760,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1108 85),Z2388,Z3923,(R u85 Z1108 85)⟩⟩,⟨⟨Z288,(R u32 Z1558 32),(R u57 Z2927 57),Z4054⟩,⟨(R u79 Z556 79),(R u101 Z1891 101),Z3568,(R u79 Z556 79)⟩,⟨Z927,(R (R Z2143 u44 44) u58 58),Z3817,Z927⟩,⟨Z1182,Z2537,Z3944,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1199 32),(R Z2563 u58 58),Z3951⟩,⟨(R u79 Z334 79),(R u79 Z1591 79),(R u121 Z2943 121),Z4059⟩,⟨Z566,(R u101 (R Z1904 u69 69) 101),Z3575,Z566⟩,⟨Z936,(R (R Z2167 u108 108) u122 122),Z3833,Z936⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1280 121),Z2639,Z3992⟩,⟨(R u65 Z446 65),Z1729,Z3317,(R Z4099 u126 126)⟩,⟨Z719,Z1958,Z3644,Z719⟩,⟨Z989,(R u37 Z2287 37),Z3881,Z989⟩⟩,⟨⟨(R u65 Z116 65),(R Z1393 u123 123),Z2753,(R Z4016 u127 127)⟩,⟨Z492,Z1785,Z3380,(R Z4131 u126 126)⟩,⟨Z795,Z2026,Z3716,Z795⟩,⟨(R u85 Z1060 85),Z2343,(R Z3909 u112 112),(R u85 Z1060 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u32 (R u30 Z1501 30) 32),Z2851,Z4039⟩,⟨Z521,(R (R (R u100 Z1865 100) u108 108) u116 116),Z3512,(R Z4158 u126 126)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2093 121),Z3775,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1133 21),(R u79 Z2426 79),Z3930,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1235,(R (R Z2588 u116 116) u122 122),Z3955⟩,⟨Z353,(R u32 (R u30 Z1609 30) 32),(R u57 Z3111 57),Z4081⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1908 37),Z3613,(R (R Z590 u28 28) u44 44)⟩,⟨Z944,(R (R Z2191 u44 44) u59 59),Z3854,Z944⟩⟩,⟨⟨(R u65 Z68 65),(R u92 Z1316 92),(R (R Z2645 u116 116) u123 123),(R Z3999 u112 112)⟩,⟨Z462,(R u100 Z1749 100),Z3323,Z4114⟩,⟨(R u79 Z754 79),(R u37 Z1969 37),Z3663,(R u79 Z754 79)⟩,⟨Z1008,(R u101 Z2310 101),Z3885,Z1008⟩⟩,⟨⟨(R u65 Z128 65),(R u124 (R u92 Z1435 92) 124),(R u120 Z2791 120),Z4021⟩,⟨Z498,(R u100 Z1797 100),Z3427,(R Z4135 u112 112)⟩,⟨(R u79 Z805 79),(R u120 Z2047 120),Z3722,(R u79 Z805 79)⟩,⟨(R u85 Z1068 85),Z2373,Z3913,(R u85 Z1068 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u32 (R u30 Z1513 30) 32),(R u128 (R u120 Z2899 120) 128),Z4043⟩,⟨(R Z538 u15 15),(R (R (R u100 Z1869 100) u108 108) u116 116),Z3521,(R (R Z4167 u126 126) u127 127)⟩,⟨Z897,(R u121 Z2106 121),Z3784,Z897⟩,⟨(R u85 Z1156 85),(R (R Z2458 u44 44) u64 64),Z3934,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1248 57),Z2594,Z3981⟩,⟨Z403,(R u37 (R u1 Z1672 1) 37),(R u57 Z3124 57),(R Z4085 u112 112)⟩,⟨(R u92 Z605 92),(R u101 Z1932 101),Z3617,(R u92 Z605 92)⟩,⟨Z956,(R Z2196 u59 59),Z3873,Z956⟩⟩,⟨⟨Z88,Z1341,(R u37 (R u21 Z2710 21) 37),Z4003⟩,⟨Z473,(R u100 Z1753 100),Z3331,Z4119⟩,⟨(R u79 Z773 79),(R u101 Z1986 101),Z3689,(R u79 Z773 79)⟩,⟨(R Z1014 u28 28),(R u101 Z2320 101),Z3899,(R Z1014 u28 28)⟩⟩,⟨⟨Z146,(R u30 (R u21 Z1449 21) 30),Z2806,Z4027⟩,⟨Z503,(R u100 Z1801 100),Z3436,Z4142⟩,⟨Z830,(R u120 (R u100 Z2056 100) 120),Z3756,Z830⟩,⟨(R u21 Z1082 21),Z2383,Z3920,(R u21 Z1082 21)⟩⟩,⟨⟨(R Z272 u5 5),Z1553,(R u57 Z2924 57),(R Z4049 u127 127)⟩,⟨(R u79 Z550 79),(R u37 (R Z1888 u5 5) 37),Z3557,(R u79 Z550 79)⟩,⟨Z922,(R (R Z2138 u44 44) u58 58),Z3800,Z922⟩,⟨(R u85 Z1169 85),(R u57 Z2490 57),Z3941,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1268 121),(R Z2616 u59 59),Z3985⟩,⟨(R u1 Z411 1),(R u101 (R u65 Z1698 65) 101),(R (R Z3232 u59 59) u64 64),Z4089⟩,⟨(R u79 Z648 79),(R u101 Z1937 101),Z3632,(R u79 Z648 79)⟩,⟨Z980,(R (R Z2220 u108 108) u123 123),Z3877,Z980⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1366 u28 28) u59 59),(R u101 (R u85 Z2736 85) 101),Z4008⟩,⟨Z480,Z1758,Z3339,Z4125⟩,⟨(R u32 Z789 32),(R u101 Z2000 101),Z3708,(R u32 Z789 32)⟩,⟨(R u92 Z1029 92),Z2335,Z3904,(R u92 Z1029 92)⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1488 85),(R Z2829 u56 56),(R Z4033 u127 127)⟩,⟨Z512,Z1817,Z3488,Z4148⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2074 57),Z3762,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1109 85),Z2390,Z3924,(R u85 Z1109 85)⟩⟩,⟨⟨Z291,(R u32 Z1560 32),(R u57 Z2928 57),Z4055⟩,⟨(R u79 Z557 79),(R u101 Z1892 101),Z3569,(R u79 Z557 79)⟩,⟨Z929,Z2148,Z3820,Z929⟩,⟨(R u32 Z1187 32),Z2541,Z3945,(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1205 u56 56),(R Z2565 u58 58),(R Z3952 u112 112)⟩,⟨(R u79 Z335 79),(R u79 Z1596 79),(R u121 Z2944 121),Z4060⟩,⟨Z567,Z1905,Z3577,Z567⟩,⟨Z941,(R (R Z2169 u108 108) u122 122),Z3835,Z941⟩⟩,⟨⟨(R u65 Z64 65),Z1282,(R (R Z2641 u116 116) u123 123),Z3996⟩,⟨(R u65 Z450 65),Z1732,Z3318,(R Z4100 u126 126)⟩,⟨(R Z720 u94 94),(R u37 Z1959 37),Z3645,(R Z720 u94 94)⟩,⟨Z992,Z2299,Z3882,Z992⟩⟩,⟨⟨(R u65 Z117 65),(R u124 (R u92 Z1424 92) 124),Z2770,Z4017⟩,⟨Z495,(R Z1787 u36 36),Z3395,(R Z4132 u127 127)⟩,⟨(R u32 Z796 32),(R (R Z2034 u36 36) u56 56),Z3718,(R u32 Z796 32)⟩,⟨(R u85 Z1061 85),Z2345,Z3910,(R u85 Z1061 85)⟩⟩,⟨⟨Z178,(R u32 (R u30 Z1504 30) 32),(R Z2858 u127 127),Z4040⟩,⟨Z522,(R (R u100 Z1866 100) u108 108),Z3515,(R Z4159 u126 126)⟩,⟨Z883,(R u121 Z2096 121),Z3776,Z883⟩,⟨(R u21 Z1140 21),(R (R Z2429 u112 112) u127 127),(R Z3931 u112 112),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1239 57),(R (R Z2589 u116 116) u122 122),Z3956⟩,⟨Z374,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u57 Z3112 57),Z4082⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1909 37),Z3614,(R (R Z591 u28 28) u44 44)⟩,⟨Z945,(R (R Z2193 u44 44) u59 59),Z3861,Z945⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1317 92),Z2651,(R Z4000 u112 112)⟩,⟨Z463,(R u100 Z1750 100),Z3325,(R Z4115 u112 112)⟩,⟨(R u79 Z770 79),(R u37 Z1970 37),Z3665,(R u79 Z770 79)⟩,⟨(R Z1010 u28 28),(R u101 Z2311 101),Z3886,(R Z1010 u28 28)⟩⟩,⟨⟨(R u65 Z129 65),(R u124 (R u92 Z1436 92) 124),(R u120 Z2792 120),Z4023⟩,⟨Z500,(R u100 Z1798 100),Z3432,(R Z4136 u112 112)⟩,⟨(R u79 Z808 79),(R u120 (R u100 Z2049 100) 120),Z3724,(R u79 Z808 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2376 u112 112) u126 126),(R Z3916 u126 126),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u100 Z185 100),(R u32 (R u30 Z1514 30) 32),(R u128 (R u120 Z2905 120) 128),Z4044⟩,⟨Z542,(R (R (R u100 Z1870 100) u108 108) u116 116),Z3524,Z542⟩,⟨Z898,(R u121 Z2109 121),Z3787,Z898⟩,⟨(R u85 Z1166 85),(R (R Z2460 u44 44) u64 64),Z3935,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1251 57),Z2606,Z3982⟩,⟨Z404,(R u37 (R u1 Z1677 1) 37),(R u121 Z3150 121),(R Z4086 u112 112)⟩,⟨(R Z613 u108 108),(R u101 Z1933 101),Z3618,(R Z613 u108 108)⟩,⟨Z969,Z2214,Z3874,Z969⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1363 u28 28) u59 59),(R u37 (R u21 Z2716 21) 37),Z4004⟩,⟨Z474,(R u100 Z1754 100),Z3333,(R Z4122 u126 126)⟩,⟨(R u79 Z775 79),(R u101 Z1987 101),Z3690,(R u79 Z775 79)⟩,⟨(R Z1015 u28 28),Z2329,Z3900,(R Z1015 u28 28)⟩⟩,⟨⟨Z149,(R u30 (R u21 Z1456 21) 30),Z2823,Z4028⟩,⟨Z504,Z1808,Z3437,Z4143⟩,⟨(R u21 (R u1 Z836 1) 21),Z2064,Z3758,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u30 (R u21 Z1085 21) 30),Z2385,Z3921,(R u30 (R u21 Z1085 21) 30)⟩⟩,⟨⟨Z284,(R u32 Z1554 32),(R u57 Z2925 57),Z4051⟩,⟨(R u79 Z551 79),(R u101 Z1889 101),Z3563,(R u79 Z551 79)⟩,⟨Z924,(R (R Z2140 u44 44) u58 58),Z3810,Z924⟩,⟨(R u85 Z1170 85),Z2511,Z3942,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1271 121),(R Z2618 u59 59),Z3986⟩,⟨(R u65 Z434 65),(R u101 (R u65 Z1703 65) 101),(R (R Z3233 u59 59) u64 64),Z4090⟩,⟨Z651,(R u101 Z1938 101),Z3635,Z651⟩,⟨Z982,(R (R Z2221 u108 108) u123 123),Z3878,Z982⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1369 92),(R u101 (R u85 Z2742 85) 101),(R Z4013 u126 126)⟩,⟨Z486,Z1763,Z3340,Z4126⟩,⟨Z790,Z2009,Z3710,Z790⟩,⟨(R Z1038 u116 116),Z2340,Z3905,(R Z1038 u116 116)⟩⟩,⟨⟨Z172,(R u85 Z1490 85),(R Z2830 u56 56),Z4034⟩,⟨Z515,(R u100 Z1845 100),Z3508,Z4149⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2076 57),Z3763,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1129,Z2394,Z3926,Z1129⟩⟩,⟨⟨Z293,(R u32 Z1562 32),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4056 u112 112)⟩,⟨Z558,(R u101 Z1894 101),Z3570,Z558⟩,⟨Z930,Z2161,Z3823,Z930⟩,⟨(R u32 Z1190 32),Z2553,Z3947,(R u32 Z1190 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
