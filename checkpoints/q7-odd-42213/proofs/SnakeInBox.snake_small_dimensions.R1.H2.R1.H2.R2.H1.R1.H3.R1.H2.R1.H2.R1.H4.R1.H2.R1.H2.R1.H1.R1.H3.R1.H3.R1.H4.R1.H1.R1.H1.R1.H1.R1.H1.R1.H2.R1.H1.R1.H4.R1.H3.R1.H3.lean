import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2721135 : Store4 := (node (node (node (node (node (lf 57349) (lf 12416622745) (lf 136904835899593) (lf 3482023)) (node (lf 11610988677) (lf 127008023044231) (lf 141303419363565) (lf 1335363)) (node (lf 120958896783508) (lf 123709085573265) (lf 17249018081) (lf 13423370312)) (node (lf 8560118009301034107016) (lf 16980386013) (lf 3440955) (lf 16913465468))) (node (node (lf 4630683653) (lf 16980091061) (lf 2056427) (lf 3506557)) (node (lf 1543675923) (lf 1925325) (lf 2023651) (lf 2031651)) (node (lf 1859747) (lf 1794259) (lf 3211535) (lf 125357748158536)) (node (lf 15906218125) (lf 14967070935) (lf 3162443) (lf 15906218125))) (node (node (lf 13355786375) (lf 680003) (lf 139104396091597) (lf 117657408552976)) (node (lf 12147957909) (lf 15906480325) (lf 1153058410315186360) (lf 15771959336)) (node (lf 125905424130181) (lf 9076798001593970114710) (lf 3178789) (lf 14362329174)) (node (lf 11879686289) (lf 1603340847750348836) (lf 3277149) (lf 11879686289))) (node (node (lf 110510650499207) (lf 8412634141899923931268) (lf 69826438291535) (lf 117657945423896)) (node (lf 14429642899) (lf 16040714383) (lf 141304224653533) (lf 138550545711156)) (node (lf 56628540137479) (lf 6241869907) (lf 3309867) (lf 15772467302)) (node (lf 1387141674136125476) (lf 9076843046387410583718) (lf 3506533) (lf 1387141674136125476)))) (node (node (node (lf 1335429) (lf 16711622825) (lf 132506789159081) (lf 3391859)) (node (lf 1216014783430647814) (lf 1477224663142154308) (lf 8892402629997261095088) (lf 14362001443)) (node (lf 1269903) (lf 132506252353741) (lf 3187075) (lf 15033983072)) (node (lf 1417261) (lf 16980353229) (lf 3178821) (lf 1417261))) (node (node (lf 11074117765) (lf 12685058221) (lf 62129722662957) (lf 3408255)) (node (lf 7748434236364146507923) (lf 1794243) (lf 2056403) (lf 1032227)) (node (lf 29139809902597) (lf 1728709) (lf 3211543) (lf 131954818023496)) (node (lf 7449468967) (lf 6510321745) (lf 3293515) (lf 7449468967))) (node (node (lf 1122313) (lf 1728707) (lf 130307497500845) (lf 131951059927056)) (node (lf 12147925125) (lf 8707854109071898083468) (lf 8389615675) (lf 11275321384)) (node (lf 6641602578041397330052) (lf 1761433) (lf 3227943) (lf 15772418144)) (node (lf 132503030800529) (lf 1044961022799544484) (lf 3375457) (lf 132503030800529))) (node (node (lf 110510650499205) (lf 43435608825863) (lf 132507192058063) (lf 10201423896)) (node (lf 1677910025) (lf 62127843434569) (lf 1139548160517701820) (lf 13422362678)) (node (lf 92370185240710) (lf 1810525) (lf 3391797) (lf 15436071014)) (node (lf 103916265447589) (lf 136904835916005) (lf 3424615) (lf 103916265447589)))) (node (node (node (lf 1335443) (lf 8254890043) (lf 9150666052578913616040) (lf 3449251)) (node (lf 26939175854089) (lf 1477224663142137864) (lf 1007715) (lf 15301640227)) (node (lf 19327549456) (lf 132506252353681) (lf 3293443) (lf 16107044931)) (node (lf 7315234853) (lf 53332690001999) (lf 3211591) (lf 7315234853))) (node (node (lf 7231862348606289805445) (lf 1548465) (lf 68726792429645) (lf 3539327)) (node (lf 1243006692703223812) (lf 5436448837) (lf 1728691) (lf 11274838056)) (node (lf 55528357404677) (lf 14832672917) (lf 3490073) (lf 123159664394326)) (node (lf 62125695688721) (lf 1859683) (lf 3359063) (lf 62125695688721))) (node (node (lf 40133852209157) (lf 42336097181701) (lf 9298240007368015970476) (lf 10200834072)) (node (lf 30238247673863) (lf 7449862223) (lf 16980599003) (lf 117659824472116)) (node (lf 8412526040113556504708) (lf 2040033) (lf 3424553) (lf 15033417824)) (node (lf 3959857203) (lf 1612349146651181126) (lf 3490145) (lf 3959857203))) (node (node (lf 7379454313395251101828) (lf 56630687948871) (lf 62129856946225) (lf 138548666662936)) (node (lf 1269787) (lf 62128917192781) (lf 210015244730462) (lf 15435874358)) (node (lf 1333091880732508196) (lf 1567320846287716428) (lf 3522869) (lf 2031851)) (node (lf 828761849185206420) (lf 132506789404873) (lf 3178861) (lf 828761849185206420)))) (node (node (node (lf 1409359877) (lf 68723570810925) (lf 1007723) (lf 3391869)) (node (lf 936828446616682632) (lf 12175328519692063703106) (lf 811059) (lf 1335403)) (node (lf 811043) (lf 6107619411) (lf 3449251) (lf 16913031292)) (node (lf 12684992677) (lf 69825364418639) (lf 3424585) (lf 12684992677))) (node (node (lf 2617434119) (lf 12685090993) (lf 110016824868412175078228012) (lf 9664118800)) (node (lf 12147925139) (lf 7315497029) (lf 16577781975) (lf 123156577386536)) (node (lf 95119098552453) (lf 1540282755446358086) (lf 3326235) (lf 15772336214)) (node (lf 11215841098488869093392) (lf 1876069) (lf 3490135) (lf 11215841098488869093392))) (node (node (lf 40134926016521) (lf 15369576645) (lf 62129856897103) (lf 10200989720)) (node (lf 47832446984199) (lf 16040730831) (lf 1711436586065690716) (lf 12080472116)) (node (lf 30239321546759) (lf 2039961) (lf 3162411) (lf 16644866148)) (node (lf 12148170899) (lf 127008828350631) (lf 3375461) (lf 12148170899))) (node (node (lf 1155085) (lf 127007486189767) (lf 1657386792662171696) (lf 12080021539)) (node (lf 1794203) (lf 62128917192721) (lf 141304224686305) (lf 2031670)) (node (lf 101716168335525) (lf 15101305037) (lf 3473719) (lf 1925246)) (node (lf 170427993702422) (lf 128108608430249) (lf 3375473) (lf 170427993702422))))) (node (node (node (node (lf 548869) (lf 16711622837) (lf 136904835899561) (lf 3506545)) (node (lf 13758472325) (lf 7896134315035445444742) (lf 141303419363561) (lf 1597603)) (node (lf 120958896783500) (lf 132505178595473) (lf 17248952545) (lf 14362001475)) (node (lf 10994736881380318609442) (lf 16980353229) (lf 3178813) (lf 2031742))) (node (node (lf 4630814725) (lf 1548461) (lf 1941613) (lf 3539325)) (node (lf 1812127763) (lf 1695939) (lf 2023635) (lf 2031779)) (node (lf 1351717) (lf 1728659) (lf 3490065) (lf 126457259802696)) (node (lf 8707709976289488437388) (lf 14967038159) (lf 3195211) (lf 8707709976289488437388))) (node (node (lf 11208351879) (lf 811075) (lf 139104396091565) (lf 123154966773776)) (node (lf 12147925125) (lf 13758931085) (lf 2056315) (lf 131952670539816)) (node (lf 99517413499013) (lf 1843415) (lf 3227941) (lf 125359358771296)) (node (lf 16174686381) (lf 130307766132901) (lf 3293533) (lf 16174686381))) (node (node (lf 92919001325703) (lf 1630279) (lf 69826438291503) (lf 123155503644696)) (node (lf 14429642887) (lf 8781650092566125265038) (lf 1153060609606910172) (lf 12080627764)) (node (lf 88859811084653856798556166) (lf 6376087579) (lf 3326251) (lf 131956831289446)) (node (lf 1387141674136125460) (lf 9076870068535266164902) (lf 3539301) (lf 1387141674136125460)))) (node (node (node (lf 1597573) (lf 16711622809) (lf 136904835670185) (lf 3506547)) (node (lf 9731956871) (lf 12101424440460528091144) (lf 9445818464107209818288) (lf 14362632278)) (node (lf 1826971) (lf 123709085556881) (lf 3195139) (lf 15302418532)) (node (lf 3288703013) (lf 1826911) (lf 3227973) (lf 3288703013))) (node (node (lf 13221601413) (lf 16980091061) (lf 68727060930637) (lf 3441023)) (node (lf 1220629) (lf 1925339) (lf 2056371) (lf 1335422)) (node (lf 55528894308389) (lf 1810629) (lf 3375385) (lf 16644636744)) (node (lf 1450033) (lf 1585320401457348688) (lf 3342667) (lf 1450033))) (node (node (lf 22541666164743) (lf 1859779) (lf 139104127393965) (lf 16644177936)) (node (lf 1237015) (lf 1695823) (lf 8523833435) (lf 12080037940)) (node (lf 8412526040113757855906) (lf 16711868617) (lf 3309863) (lf 131956428636256)) (node (lf 16174686353) (lf 1062975421309026468) (lf 3408225) (lf 16174686353))) (node (node (lf 92919001325701) (lf 56630687899719) (lf 131957436268750) (lf 15771828248)) (node (lf 1677893641) (lf 62128917192783) (lf 1153060608667254972) (lf 14362001462)) (node (lf 126455045701766) (lf 68725987057755) (lf 3424565) (lf 16107044971)) (node (lf 101716973625493) (lf 128108608659657) (lf 3457383) (lf 101716973625493)))) (node (node (node (lf 1597587) (lf 11585104750433446281242) (lf 893035) (lf 3187075)) (node (lf 3288473609) (lf 745549) (lf 1007699) (lf 15302156388)) (node (lf 303139) (lf 8855446076609906966728) (lf 3326211) (lf 16107724912)) (node (lf 7315365933) (lf 69825498701911) (lf 3342663) (lf 7315365933))) (node (node (lf 1105927) (lf 1515697) (lf 68726792429613) (lf 83572547584016)) (node (lf 1243022085866012676) (lf 6241787981) (lf 1126035161941164210) (lf 13087604776)) (node (lf 55528894275589) (lf 120960373522580) (lf 3522841) (lf 125358687682646)) (node (lf 26941055115281) (lf 6913040483) (lf 3408215) (lf 26941055115281))) (node (node (lf 40134925950981) (lf 55530236715013) (lf 9298226494919463764140) (lf 10939990040)) (node (lf 47830433718279) (lf 7449731087) (lf 138555311341786) (lf 123157382692916)) (node (lf 1368103) (lf 1843353) (lf 3457321) (lf 15301697636)) (node (lf 3557187603) (lf 1612349146651181094) (lf 3514795) (lf 3557187603))) (node (node (lf 7379454317793297612932) (lf 56630687883271) (lf 62129856716849) (lf 10201579544)) (node (lf 155037179535378) (lf 62128917192777) (lf 210015244632158) (lf 876598)) (node (lf 1333088032240467976) (lf 16980353243) (lf 3359031) (lf 16912449643)) (node (lf 846776247694688404) (lf 132506789404841) (lf 3342701) (lf 846776247694688404)))) (node (node (node (lf 2483101701) (lf 1423171021246464044) (lf 1941739) (lf 3416479)) (node (lf 936845489248256140) (lf 1695949) (lf 679987) (lf 1925283)) (node (lf 1351843) (lf 5839151123) (lf 3514795) (lf 1597566)) (node (lf 11611185293) (lf 12913288357382577635406) (lf 3457353) (lf 11611185293))) (node (node (lf 4764917767) (lf 140750106329264) (lf 139104396091621) (lf 9664225296)) (node (lf 10268876933) (lf 7315628109) (lf 17249018089) (lf 125355600674856)) (node (lf 125905692598437) (lf 1540282755446358038) (lf 3211553) (lf 131955757547606)) (node (lf 11216124826914795126800) (lf 1603340847750594628) (lf 3539287) (lf 11216124826914795126800))) (node (node (lf 40134926082057) (lf 15369609413) (lf 62129856897071) (lf 10201096216)) (node (lf 10256632912558071889926) (lf 14027448463) (lf 1711436586065690684) (lf 15772057652)) (node (lf 56628540153895) (lf 16711753881) (lf 3195179) (lf 138553766936676)) (node (lf 98968060313746) (lf 9076870068535266394310) (lf 3391845) (lf 98968060313746))) (node (node (lf 9731940485) (lf 127008023109831) (lf 13577312605488510795824) (lf 12080930868)) (node (lf 14832328845) (lf 132505178595529) (lf 17249050865) (lf 16912449590)) (node (lf 6789194545579406164104) (lf 16980386013) (lf 3506487) (lf 16644964464)) (node (lf 1396146124410372118) (lf 136905372803301) (lf 3408241) (lf 1396146124410372118))))) (node (node (node (node (lf 9518817198302440767492) (lf 136901614280873) (lf 136905372803273) (lf 3539313)) (node (lf 13758734477) (lf 1646665) (lf 9445818464107210014928) (lf 13422362659)) (node (lf 120958896734348) (lf 132505178579145) (lf 1157563659344281824) (lf 14362894422)) (node (lf 1925293) (lf 1810637) (lf 3277117) (lf 16912466044))) (node (node (lf 11074084997) (lf 16980091053) (lf 68727060930661) (lf 3359103)) (node (lf 82814444134824463330082835) (lf 1794255) (lf 2023603) (lf 16912449571)) (node (lf 29140078370853) (lf 14698602707) (lf 3358995) (lf 13422649416)) (node (lf 3288719399) (lf 1843297) (lf 3244363) (lf 3288719399))) (node (node (lf 13356032135) (lf 1614019) (lf 139104127590605) (lf 126453501706256)) (node (lf 1220741) (lf 15906611405) (lf 8523849851) (lf 16644374568)) (node (lf 125906229502117) (lf 1761481) (lf 3309861) (lf 126458870415456)) (node (lf 11879653521) (lf 1062977070778040516) (lf 3211615) (lf 11879653521))) (node (node (lf 84122371432581) (lf 47834058006599) (lf 110620845065368920025317422) (lf 125354526933016)) (node (lf 1253401) (lf 1712209) (lf 1153060609606910140) (lf 548918)) (node (lf 88859811120685952352403462) (lf 14967070875) (lf 3178801) (lf 16644882534)) (node (lf 1387137825643986964) (lf 9076870067985174806694) (lf 3359079) (lf 1387137825643986964)))) (node (node (node (lf 1335431) (lf 1116994424494424216) (lf 8855486620552901755048) (lf 3539315)) (node (lf 113809185431687) (lf 1477220814650114056) (lf 9445818464106941382832) (lf 15033172003)) (node (lf 122056126677134) (lf 132505178579089) (lf 3227907) (lf 15435874371)) (node (lf 4094042157) (lf 53332690034775) (lf 3293509) (lf 4094042157))) (node (node (lf 11074183301) (lf 16980091053) (lf 68727060930605) (lf 3473791)) (node (lf 29138736029715) (lf 1053962173398220994) (lf 1859795) (lf 98967321215016)) (node (lf 55528088969221) (lf 1810581) (lf 3408153) (lf 138551887888456)) (node (lf 26941189333009) (lf 17248821457) (lf 3359055) (lf 26941189333009))) (node (node (lf 40134925950983) (lf 1613893) (lf 9298240007368016167116) (lf 138548129792016)) (node (lf 30238247673875) (lf 7449731143) (lf 8523833403) (lf 12080144436)) (node (lf 8412490009117514285188) (lf 16711868569) (lf 3375401) (lf 16644833376)) (node (lf 1466419) (lf 1062977070777794724) (lf 3440993) (lf 1466419))) (node (node (lf 92919001391241) (lf 47833655336967) (lf 131407344877774) (lf 131951596797976)) (node (lf 1261021641035644936) (lf 53331750395977) (lf 1720444884832075870) (lf 15033172022)) (node (lf 1384489) (lf 68725987057741) (lf 3473717) (lf 16108052592)) (node (lf 846777897163571364) (lf 128108608659625) (lf 3506535) (lf 846777897163571364)))) (node (node (node (lf 873787397950718084) (lf 1548349) (lf 909419) (lf 3219847)) (node (lf 82209907429028706310520840) (lf 876621) (lf 1007667) (lf 15435874339)) (node (lf 319523) (lf 8855378520966094717072) (lf 3350935) (lf 2031683)) (node (lf 11879686309) (lf 69825498701903) (lf 3375433) (lf 11879686309))) (node (node (lf 1543577607) (lf 2105529) (lf 110016382146554406048989228) (lf 10939924496)) (node (lf 12147925139) (lf 7315529805) (lf 16712130791) (lf 109962437656616)) (node (lf 88255274378863047984037892) (lf 1761367) (lf 3244315) (lf 126458199326806)) (node (lf 62125695672361) (lf 106993846205060452603936802) (lf 3424599) (lf 62125695672361))) (node (node (lf 22541666230281) (lf 11953832472922519257092) (lf 1957999) (lf 92369177608216)) (node (lf 47832447000599) (lf 100949364644900102929432590) (lf 2072701) (lf 125356405981236)) (node (lf 30239724216359) (lf 2040009) (lf 3506473) (lf 15772450916)) (node (lf 3959873587) (lf 1612345298024710182) (lf 3539297) (lf 3959873587))) (node (node (lf 7379454317793767399558) (lf 98531217785703672605851654) (lf 62129722499121) (lf 11274616867)) (node (lf 155037179789339) (lf 53331750363153) (lf 141304224751857) (lf 1925174)) (node (lf 1333091880732508168) (lf 1810651) (lf 3408183) (lf 16913358972)) (node (lf 846777897163456660) (lf 136904835915977) (lf 3285391) (lf 846777897163456660)))) (node (node (node (lf 4630585349) (lf 1423205656064114732) (lf 1958123) (lf 3441021)) (node (lf 936845489248256136) (lf 1679555) (lf 1666398938913718322) (lf 16107044899)) (node (lf 1368227) (lf 6107586579) (lf 3547567) (lf 117661166649416)) (node (lf 15906218149) (lf 15101321435) (lf 3490121) (lf 15906218149))) (node (node (lf 4765048839) (lf 565315) (lf 132507057823949) (lf 13087408144)) (node (lf 1253525) (lf 14027432133) (lf 17249018041) (lf 126455112319016)) (node (lf 99517145063557) (lf 1540278906820018198) (lf 3244321) (lf 16644751446)) (node (lf 11879686313) (lf 1603340847750594596) (lf 3178845) (lf 11879686313))) (node (node (lf 84122371432583) (lf 13758931077) (lf 69826572574799) (lf 13087473688)) (node (lf 10268893331) (lf 16040714439) (lf 1711436586065559612) (lf 131953475846196)) (node (lf 56627600613383) (lf 1117015867253129368) (lf 3244331) (lf 15301853284)) (node (lf 1482805) (lf 9076870068535266394278) (lf 3424613) (lf 1482805))) (node (node (lf 11611021453) (lf 118211393151111) (lf 1657386792661942320) (lf 442403)) (node (lf 103364428988556) (lf 114912858284177) (lf 17249050849) (lf 1032246)) (node (lf 8560118009301034123428) (lf 1843421) (lf 3522871) (lf 138554572243056)) (node (lf 170427993604118) (lf 132506789388489) (lf 3441009) (lf 170427993604118))))) (node (node (node (node (lf 1106053) (lf 12416524441) (lf 136905372803241) (lf 3359091)) (node (lf 918828891648401540) (lf 40136939708425) (lf 9445818464107210014896) (lf 13423108168)) (node (lf 1269911) (lf 114912724066449) (lf 3162371) (lf 15033172035)) (node (lf 15704883362) (lf 2072797) (lf 3350935) (lf 15704883362))) (node (node (lf 13221568645) (lf 2072765) (lf 62129722662989) (lf 3383707)) (node (lf 12013756563) (lf 1925327) (lf 2056419) (lf 16912769148)) (node (lf 55528357437477) (lf 14430134419) (lf 3178773) (lf 15772221512)) (node (lf 7449485359) (lf 6510338141) (lf 3260747) (lf 7449485359))) (node (node (lf 7305658333200028598407) (lf 1630403) (lf 139104127590573) (lf 15771762704)) (node (lf 1482901) (lf 15906480269) (lf 8389615707) (lf 138549740404776)) (node (lf 125906229436549) (lf 2040023) (lf 3211559) (lf 15033262176)) (node (lf 16174686377) (lf 1062977070778040484) (lf 3318163) (lf 16174686377))) (node (node (lf 92918464454789) (lf 56630151028807) (lf 110621361574202983892762670) (lf 126454038577176)) (node (lf 1677910037) (lf 53331750412361) (lf 1153060609606779068) (lf 1597494)) (node (lf 127004935774343) (lf 9224371956933029675162) (lf 3375413) (lf 138553901154406)) (node (lf 1387141674136010772) (lf 132506789404901) (lf 3408231) (lf 1387141674136010772)))) (node (node (node (lf 1597575) (lf 4094124083) (lf 9150666052579047833768) (lf 3252619)) (node (lf 13892722831) (lf 1477224663142154248) (lf 9445818463007429755056) (lf 15033720928)) (node (lf 6509764625) (lf 132505178546321) (lf 3252619) (lf 15436636262)) (node (lf 7315267629) (lf 69825498701915) (lf 3342661) (lf 7315267629))) (node (node (lf 13221798021) (lf 1548473) (lf 62129722466349) (lf 3506559)) (node (lf 29138736029701) (lf 1679437) (lf 1859763) (lf 11274731560)) (node (lf 55528894341157) (lf 1613973) (lf 3473689) (lf 13422805064)) (node (lf 62125695688745) (lf 1153045214564942032) (lf 3457359) (lf 62125695688745))) (node (node (lf 22541666164741) (lf 55530505183301) (lf 8855504637150434525356) (lf 9664708624)) (node (lf 47830433718291) (lf 5302181903) (lf 8255135803) (lf 109963242962996)) (node (lf 8412526037914533249156) (lf 1843401) (lf 3408169) (lf 138553498501216)) (node (lf 3691421747) (lf 1892455) (lf 3473761) (lf 3691421747))) (node (node (lf 110512261177481) (lf 56629748359175) (lf 1974385) (lf 16644243480)) (node (lf 828746454143238280) (lf 62127843418185) (lf 210015244730478) (lf 15301640246)) (node (lf 26940786663461) (lf 1567305453124927564) (lf 3506485) (lf 2031723)) (node (lf 846777897163571348) (lf 136905372803303) (lf 3539303) (lf 846777897163571348)))) (node (node (node (lf 1089541) (lf 68723570860085) (lf 876643) (lf 3375485)) (node (lf 792713258540826760) (lf 876635) (lf 811091) (lf 15436374118)) (node (lf 417827) (lf 1728595) (lf 3416479) (lf 2031811)) (node (lf 15906250925) (lf 69825364451415) (lf 3408201) (lf 15906250925))) (node (node (lf 4764803079) (lf 2105521) (lf 110016824881924623630434348) (lf 98965710602256)) (node (lf 1220755) (lf 6241755205) (lf 16712130775) (lf 117659019165736)) (node (lf 99517413531813) (lf 47834326425623) (lf 3293467) (lf 14362173526)) (node (lf 62125695639569) (lf 15504023779) (lf 3473751) (lf 62125695639569))) (node (node (lf 40133852274697) (lf 11953940561512599404548) (lf 69826572574823) (lf 98966247473176)) (node (lf 47832446984211) (lf 14027448519) (lf 68726792364093) (lf 126455917625396)) (node (lf 56628003282983) (lf 1646745) (lf 3522857) (lf 131956697071716)) (node (lf 3691405331) (lf 128108608413863) (lf 3309923) (lf 3691405331))) (node (node (lf 7379454317793767399556) (lf 98531217821735768159698950) (lf 1657386792662171728) (lf 11275624488)) (node (lf 1269907) (lf 62127843385361) (lf 17249050873) (lf 16107044918)) (node (lf 1333091880732491784) (lf 16980353243) (lf 3424567) (lf 1032299)) (node (lf 170427993702438) (lf 136904835915945) (lf 3342703) (lf 170427993702438)))) (node (node (node (lf 2483200005) (lf 1548469) (lf 1925347) (lf 3473789)) (node (lf 936845489248239752) (lf 1794253) (lf 2056439) (lf 16107462768)) (node (lf 1466531) (lf 1761491) (lf 3383707) (lf 123158724870216)) (node (lf 15906349229) (lf 15101321423) (lf 3539273) (lf 15906349229))) (node (node (lf 11208302727) (lf 581699) (lf 132507057823917) (lf 109960827043856)) (node (lf 99516071190661) (lf 15906513101) (lf 16712016057) (lf 11275165736)) (node (lf 125906229469349) (lf 1540282755446259734) (lf 3326241) (lf 138552827412566)) (node (lf 97318390276241) (lf 1603336999258325028) (lf 3244381) (lf 97318390276241))) (node (node (lf 92918464454791) (lf 15369543813) (lf 69826572574767) (lf 109961363914776)) (node (lf 10268893319) (lf 13893165199) (lf 1711436585126035516) (lf 16644472884)) (node (lf 56628540203047) (lf 6376104027) (lf 3260715) (lf 15435915366)) (node (lf 33538661720085) (lf 8781695141208057757862) (lf 3457381) (lf 33538661720085))) (node (node (lf 13758505101) (lf 127007486173319) (lf 1657386792527724592) (lf 1335350)) (node (lf 120956615032972) (lf 132506252353743) (lf 17249018097) (lf 13422362691)) (node (lf 8560118009301034123400) (lf 15101305037) (lf 3391803) (lf 16107159664)) (node (lf 12416622761) (lf 132506789388457) (lf 3457393) (lf 12416622761))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xce23c3c26b0671 0x13a23c4c2710722 0x8a40fa478b870e 0x7d23c6c0c30286) (w 0x13c209ec0c3027a 0x66c07e478f898a 0x124c27847918332 0x176e30d85da8f27)) (q (w 0xb0c04347958bf6 0x1e6631385b08f2f 0x1e7619f879b8b2a 0x18623cfc6270ae5) (w 0x1e8e2e587a18c36 0x5540fb47a589b2 0x15042ae81350306 0x141c28685090a1e))) (q (q (w 0x115c2774541800a 0x13c424a81f88f4f 0x146c315857b0f53 0x14662da85b90a32) (w 0x7e228dc49b0675 0x189c31247ab839e 0x3f23d7c6170f5b 0x17ea3d8c0f7016a)) (q (w 0x11dc26c87b38f42 0x13dc280874e8f6b 0x1ee624f84e28f6f 0x1eee36f83550d9d) (w 0x1ef61ac83570e55 0x19bc3dfc3550cbd 0x13dc3c247bd8f7a 0x1f0e30a85a28f83)))) (q (q (q (w 0x404482990a42 0x81c36240018006 0x189c2e440038416 0x181c24e40898c4a) (w 0x18442b542078a3e 0x15ae3e087828a43 0x181e2f586010b6d 0x19ba2e8c5d30ba1)) (q (w 0x1f1600186550412 0xce43e3c49309d9 0x4fc3aa81868f93 0x36a3e5c11b026e) (w 0x12940f740db8a52 0x1f362b981f68a53 0x13aa3e7c6270bf1 0x12ac27247d18876))) (q (q (w 0x1f5630d85fa8fa7 0xa642b085c70b51 0x7640f747d78306 0x2e400a47d98172) (w 0xb3c16987c88fb7 0xb4e09b81f4859f 0x158a3e4c22109cd 0x61a2b1c1830a2a)) (q (w 0x186c2b447dd832a 0x1a8c38b80148fbf 0xe2422084ea8e2f 0x1f8621286648713) (w 0x13aa3f1c2050981 0x189c2f247e58846 0x13c23f3c5d90bcb 0x15840c147e98996))))) (q (q (q (q (w 0x1f3e3e786248ac3 0x1fb627987eb88fa 0x5fa3f7c7cf09dd 0x1e4c19d47f182ce) (w 0x9ec13c871c8fe7 0x147c2b981fa8feb 0x1fe6290861c8fef 0x13723fdc6110c39)) (q (w 0x1ffe0f387fd8ff2 0x19023edc0c90fb5 0xf1c3994801813a 0x20163d784da9007) (w 0x153a403c79f0c2d 0xf22404c5690c36 0x274319480b84b2 0x16d630885b4901b))) (q (q (w 0x1662407c3390c56 0x204e2e688118c22 0x15de31586110aed 0x203240ac4f103ee) (w 0x1654147804900b2 0x1f140b68168901b 0x1643194817823a 0x1654406828f0382)) (q (w 0x1574307850c9033 0xf143f0481b800a 0x6ac228824d08fe 0x17e440688190512) (w 0xbcc237866b0b2a 0x189427847e18ce2 0x98c3f0851f0c4b 0x1f8633884c50726)))) (q (q (q (w 0x189626283930c49 0x24c22f818d0371 0x109423f847709b6 0x14242b2858904ae) (w 0xdb41b582990b42 0xa3c14483ab003a 0x16542e485f90c2e 0x196c33486250a3e)) (q (w 0x24e26282f30726 0xf141e4819d08a1 0x65c0ce8180901b 0x1f84049481988a2) (w 0xb2c14d84f70ce2 0xb7c16b88170982 0xd5432f82470506 0x12d4131804507b2))) (q (q (w 0x24e1a3866107ae 0x15462fe86110aa1 0x24c3f0c4ff0cd9 0x12d402288170982) (w 0x1e941d5409387ae 0x1e8e3d184dc8f4b 0x78240bc25f1019 0x183c2d2481d839e)) (q (w 0x208624883bc903f 0xce2049c0930ce5 0xddc1b348238726 0x73c0fb437781f2) (w 0x209e1168186904b 0xeaa289c5150a25 0x20a631785158ba2 0x15ec2dcc5d30b71)))))) (q (q (q (q (q (w 0x1bbc21286f69057 0x12340cb8484905b 0x108c2128802905f 0x121441784529007) (w 0x20be1aa8282890b 0x11408e820902d1 0x20ae41581fa9063 0x20ce06a81cf067e)) (q (w 0x20ca41ac3550dd1 0x4740b448378726 0x1ad241dc0451073 0x174c2ce483d86aa) (w 0x14ca41fc5550b3b 0x88c0c345338a3a 0x1302421c23b1083 0x20c61eb84b51062))) (q (q (w 0x1436287850d0009 0x114a287c51f0f99 0x1f36243848d057e 0x1362422c05b0519) (w 0x14742ab48478572 0x15f628e857c8aaf 0x7bc09e81d90029 0x11c623884ee827b)) (q (w 0x16c424c2f3051d 0x147628e85709097 0x13622b8c81b0305 0xbcc144481b8846) (w 0x15762ae8182909b 0xeea427c49903ed 0x169414c48518922 0x214e11481868b4b)))) (q (q (q (w 0x17fa09ec205027a 0x12ac0f945ff8c02 0xd9e07c836690ab 0x215e2b4861b0a59) (w 0x1302039c02500e5 0x166a42cc4f70412 0x216e297859b8c02 0x68a053c0a703b5)) (q (w 0x1ec08241db80fa 0x217e22383c690bb 0x141e28485070009 0xcf2284c6010aa5) (w 0x3540e785539056 0x47409e816890c3 0x218e123882e827b 0x215c0f24865868e))) (q (q (w 0x21a60e781fa90cf 0x47425a885902d1 0x1baa0b4c3d7008a 0xd1c3a04859868e) (w 0x21b61aa872e90d7 0x21be12383470505 0x4f2438c3550e4d 0xd1c1aa8283054e)) (q (w 0x91c08e80450fb6 0xcf424d81fa827b 0x21ce12f83c88fb7 0x1f6a43ac49b0679) (w 0x5ca2d8c5730b62 0x20dc37d47db8256 0x11443148778e7e 0x136c091880290c7))))) (q (q (q (q (w 0x15c400480383c2 0x11fc14781ab0092 0x3dc0804801884a 0xcac197801510f3) (w 0x2004399880d102e 0x17e430b8803042a 0x15cc28f85670b2a 0xb5c3fa82f303ee)) (q (w 0x1cec431829b05be 0x73c41b873909fe 0xf5c022811d048e 0xd1c43b84c507b2) (w 0x98c0a9809302d2 0x1ba4126884c8feb 0x98c14d8279101a 0x20bc2ca846f0dea))) (q (q (w 0xf641eb8045048e 0x1894375480182d2 0x200e024809c8c4b 0x11fc14786390356) (w 0x9e437482f3021e 0x20b443182df05ae 0x147c2ca85f91002 0x5a443b846f0c4a)) (q (w 0x1fd413181530126 0x13fc37b4625868e 0x26a312c7f50c4a 0x125426e47f580fa) (w 0x145c2b4861903c6 0x15a61a388628a2f 0x792400c6250df9 0x934091828b01d6)))) (q (q (q (w 0x10943ae880d078e 0x165430b84d90846 0xe9c2d8851f0ace 0x20cc06a82f30926) (w 0x9e43a0872f10c2 0x1dfc2b4829b04f6 0x73c27f87c10ef2 0x54c13186251002)) (q (w 0x5a404983d907ae 0x206040810482d3 0x1b221ebc05b0fb5 0xcfa1ecc6b70726) (w 0x1b8c1c9851f8a32 0x5a436886cb01aa 0x9ec09e809304c6 0xd6402288651062))) (q (q (w 0x15cc313854c8127 0x5a607c8100827b 0x136a2b4c42509b1 0x17122b9c42d0432) (w 0xe6e1cd82990f86 0x16c627687cf08f1 0x1d2a2e2c45f035e 0xd443a7462586a2)) (q (w 0x20061a887508f87 0xef240bc55102e9 0x20be0f2882d8932 0x11e2418c05b02e9) (w 0x125c1e847ef8fde 0xa3a426c33d106f 0x115c276486185ee 0x1fae3f584ec90c7))))))) (q (q (q (q (q (q (w 0xf82432c6110c55 0x21de25a83e9076e 0x177243dc07d0209 0x15431f47fb8ff6) (w 0xb74235487d80b6 0x22060cd810490ff 0x17f2441c49707a9 0x17a423c85fd8c22)) (q (w 0xecc22b842507a6 0x221e24883d0910b 0x1db22eec6110bb9 0x17a2444c727080a) (w 0x13143f5486590ca 0x222e0e181868fd7 0x18042f5488d8476 0x223e21284da8bd7))) (q (q (w 0x16622efc6010bbd 0x1666148847f0bfa 0x61a2fec05905ee 0x224e11d88918382) (w 0x98c1f0489590a6 0xdec275489782a6 0x226e12683be9133 0x1ca244ec43b09c9)) (q (w 0xf8244fc73b04d6 0x1ecc23f48a18082 0x7b2452c4d91147 0x93414848a7895e) (w 0x22ae17b82909153 0x12456c4af03e1 0x131445245138a26 0x22be02c8290914b)))) (q (q (q (w 0xf4a458c08b0139 0x1f5423c48b38766 0xa408246198c32 0x9ac1d983d48fab) (w 0x18cc0db866c916b 0xfc02180968c67 0x17a630885e88087 0x1e3a308c3b707b5)) (q (w 0x13142774805900a 0xa6440f858a916f 0x22e625383ca903f 0x22ee014819b0299) (w 0x22ea3cbc02b0f2d 0x108426948bb8236 0x11b620e846c89a7 0x982141c2470505))) (q (q (w 0x4740b54261848a 0x11ae20e846a82d7 0x113a226c41b0899 0x106c228444f8836) (w 0x114e20d845288a3 0x5220a6c11b0299 0x46c0a741498236 0x54608d8150829f)) (q (w 0x1f720a5c11b0295 0x107443f47dd8236 0x10e6209843890ff 0x10d221bc413086d) (w 0x4540b244358826 0x58e08a816282cb 0x9da12bc23d04ad 0x8fc13a4277847e))))) (q (q (q (q (w 0x95611e825484eb 0x1192233c41508cd 0x105c1da4465882a 0x4d60898134876b) (w 0xb3a40cc41b1031 0x6dc2fe42cf8732 0x150608985408bfb 0x12288c5110009)) (q (w 0x149405240058a16 0x142e2ac8182814b 0x60a292c55b0305 0x15fc10941838abe) (w 0x84e2c082128ab3 0xa622adc5a10531 0x169c14c455f8b46 0x16062d482988aff))) (q (q (w 0xb5214cc5ab0531 0x16bc16a45a18b5a 0xed62eb83b485ab 0x12722d1c6090939) (w 0x182c24e45a78c1a 0x29631380a4893b 0x15622d0c6270b41 0x186c2d145598c36)) (q (w 0xb5630082d48b47 0x14c2291c5d30a45 0x184c28545318ba6 0x156e309855a8a17) (w 0x1492002c6150009 0x18542af45258c2a 0x150e30785428abf 0x162a2a4c60f0a91)))) (q (q (q (w 0x17d40c1458b8c1e 0x15fe2fa857e8307 0x163229bc5c70a6d 0x171c2e1458d8b8e) (w 0x14462e385108b53 0x14e22c0c5c70b01 0x161c29f45398b0e 0xa8e15180148a7f)) (q (w 0x52124c2490029 0x91c00a4245848a 0x92e1258014848f 0x5214ec29d0029) (w 0x1acc00a42a98552 0x16ae38580148b0f 0x522d6c7010029 0x1c6c00a45af8e32))) (q (q (w 0x171e38980148b87 0x522e9c7050029 0x1c3c00a45d78dce 0x180632e80148beb) (w 0x52304c7090029 0x4c15640158c7a 0x182e34182ac8027 0xab2005c00b0559)) (q (w 0x1a6c305400f801e 0x29e08f80a6855b 0xed2125c1210495 0x19dc2c343b58232) (w 0x16ae34985aa8b0f 0x16ba2d6c6870b59 0x1aac2e145af8d4e 0x171e34f85c68b87)))))) (q (q (q (q (q (w 0x175a2e9c68b0ba5 0x1a5c2fa45d78cfe 0x180632986008beb 0x52304c68f0c11) (w 0x4ac41740158c6a 0x183609583c08c17 0x183e0e981d10ae1 0x184e0f381e30252)) (q (w 0x2c00780130e2d 0x20b40f046158ee2 0x188c30e851d0bba 0x186e095842509b6) (w 0x18c4313c57d03f1 0xc6c136850c8c6b 0x11fa31ec33b067e 0x1a0e0bb865d8aa2))) (q (q (w 0x1ace0db805505f2 0x12442b685df0779 0x1094095861b03c2 0x1c061c384ea8dcf) (w 0x186e30d84950dcd 0x130c1f2845509dd 0xb40f646e7894e 0xef424884d88e0b)) (q (w 0xa42384c5db0f42 0x674227470b85e6 0x139427381ed058a 0x61a162c49f094a) (w 0x15c20cbc4eb032e 0x14322b8c15702ba 0x56c1e9470f819a 0x1fa2389c3b308ae)))) (q (q (q (w 0xbc414c4719871e 0x28c07942eb85d6 0x113c25584e88147 0x22ec03e807f03e6) (w 0x109c23b471b820a 0x13bc26685628fd3 0xbae38c847305d6 0xdda239c15b1165)) (q (w 0xc9626883a1064a 0x76419380e10151 0x192a054c0b501ee 0xc9e35187711122) (w 0x3340ebc1d703f1 0x1c6c0d0879686ef 0x31c27481050666 0x22ec0f9471b870e))) (q (q (w 0x20be1c380c7020a 0x1c6e41784ab0e35 0x1caa417c15b07a9 0x185245ec2f3068a) (w 0x1c6a45fc3a30742 0x5b4237873d063e 0x230622b83d08e37 0x8ac38d48c38766)) (q (w 0x23160ac81fa8e37 0x1de4005800f0b85 0x1ec034809e918f 0x232e03088b09193) (w 0x1a400582fd013d 0x1f404b406980f6 0x1a42467c08b119b 0x23460898119077a))))) (q (q (q (q (w 0x1ea2387c0d10e1d 0x17542e4857d0f5a 0x234e21283ba8f53 0x86a447c4c5111d) (w 0x1064108850b0b06 0x982108c4df09b2 0xccc10dc2c30056 0x1362161c0c7020a)) (q (w 0xd1416145838832 0x132426e48d5863e 0x2324465871691af 0x236e1ba861491b3) (w 0xddc05980d101d9 0x1c4c293859104ee 0x15f41cd855b0abe 0x185c2f286230a66))) (q (q (w 0xe3c3c140b385a2 0xa44129824f0166 0xd14395805b1096 0x1c543b783ab08ee) (w 0x1874408873d0df2 0x18842e8861f0bfe 0x6d40d786a10422 0x1c6c3c08759084a)) (q (w 0x236439540b383ba 0x2352108c2e505e6 0xda40594277843e 0x1cf4054821104ee) (w 0x2ce0db864b0356 0xbcc39583450e79 0x136426287828423 0x11fa13bc759084a)))) (q (q (q (w 0x9dc30f85ff0422 0x1d640598781084a 0x38c38b42118e36 0xbcc2cc40e181c2) (w 0xd14126872b00b6 0xda418f80c70666 0x1e0421280b30422 0x2ce38d87590e7a)) (q (w 0x1592108c1a709dd 0xf020ddc1bb0a16 0x63c21b42778042 0x954289858e85a3) (w 0x8fc11e884486ef 0x10de20b83bc8737 0x5ca2afc4130b05 0x13622c1c1150226))) (q (q (w 0x164621882b110a2 0x22ca01dc03b07a9 0xea2ccc1a7034a 0xac412a403b8072) (w 0xb4615a82d08e37 0x21163558779030d 0x5ca46ac3b30775 0x4b413b48dd80b6)) (q (w 0x7cc25584e684ef 0x106420a84ec91bf 0x238e1d9803a91c3 0xa3a472c31f0665) (w 0x104c21b48e780b6 0x10cc0c684da886f 0x214642884da91d3 0x23a2475c2e7051d)))))))) (q (q (q (q (q (q (q (w 0x5ca219c4331042 0x3c2d54821803e 0x16ba2d5c00b0026 0x31c19948ed8192) (w 0x72c31c48ef863e 0xe5427848f18dee 0x43407d809a91e7 0x22c00783a30606)) (q (w 0xc0c04d40fb81c6 0x9ec171410d811e 0xe8c047830308d2 0x11962fb846485c7) (w 0x4c005800f0ba5 0x204c14848f58e72 0x87c1c282c29027 0x23e6129828c91ef))) (q (q (w 0xeea47dc15b02e5 0x10c415884d90ff6 0x11cc16683d491fb 0xef247fc15b0766) (w 0x11542764901831e 0x13ac22181869207 0xbec1828614920b 0xb0c47b88da85f7)) (q (w 0x26a182c21f063e 0x23c18182a300f6 0xc1447b837501f6 0x1dc4351831f0586) (w 0x3ee0e580a9043e 0x72c07d830f11b1 0x1dec087864b0152 0xd1c059c0b30e7a)))) (q (q (q (w 0xc16005826081f7 0x160246dc57d0bdd 0x169247bc395071e 0x1532483c395071e) (w 0x4c463450f8a1e 0x109423f48c78ef2 0x47c08d81ec9213 0x204e40983aa823f)) (q (w 0x1e92485c21f03e9 0x225431f490d898a 0x191a487c6870e4e 0x47c11d888d0396) (w 0x244e26384d89223 0x7ba48ac83907c1 0xbac23b47058e0a 0x245e03f810485d7))) (q (q (w 0x214e063885303dd 0x7ca48cc08b012d 0x7ca48dc8bb0962 0x225432043318662) (w 0x43c10f8910923b 0x2446059820309fe 0x247248fc13d02e5 0x18b4175491d821e)) (q (w 0x17ac0d781b50bf2 0x115c38988850bca 0x11aa175c42502b6 0x12bc429488585b2) (w 0x25c020888507ca 0x174c04580430136 0x61c3c6807d0f62 0x43c320821f1122))))) (q (q (q (q (w 0x1d041758735096a 0x1c0c344868b0e72 0x2cc10187330e6e 0x3ec488873b0dd6) (w 0x1a2c39c891c8087 0x80c021873f09ee 0xeea021c0b301f6 0x982059c24f0862)) (q (w 0xa2437f40fb8582 0x1ed2175c23f047a 0x16c2218c457098a 0x1fba2d8c457098a) (w 0x138a3c6c425098a 0x228c26d47b18876 0x214e01f88a08fdf 0x13ca450c4230775))) (q (q (w 0x111c27448a388ae 0x220e44187869223 0x247621f8145078d 0x1302490c4b50981) (w 0xf72491c4b507de 0xf1a049c3db0126 0xfec2604925876e 0x2ec03280ee924f)) (q (w 0xfa41db83c480cb 0x249a495c4231253 0x2244421492d89ea 0xfa41db8092925f) (w 0xfa42604931896a 0x34c2894933896a 0x169414c863d019e 0x99416785a0926b)))) (q (q (q (w 0xb3e3d6879908ba 0xcfc2d0c60707a1 0x10ec3dc892c926f 0x234e1d988d28f73) (w 0x11da49cc60707a9 0x115c43187cf8f9e 0x24f602b88aa9277 0x21363cc85e51099)) (q (w 0x13ba49fc595051d 0xecc1de494190ca 0x45408b81f69287 0x251e06a833c928b) (w 0x101c386882f0d61 0xa24179871107de 0x166c121823d047e 0x115449849498bd6))) (q (q (w 0x25361ac865a9297 0xf6a4a7c311075d 0x6740a4427984f2 0x254e11384ea92a3) (w 0x1c0a4aac22709cd 0x80c3824957868e 0x256628e85e28e0b 0x1c524adc56703c5)) (q (w 0x177c1df495d86b2 0x16e424e495f8ada 0x25860718340893b 0x1e561dd879508ed) (w 0x258e146879b128d 0x251a0f4c1e9078d 0x25344b2c241047e 0x1c440e4848c929b)))))) (q (q (q (q (q (w 0xbd417984550c76 0x8fc14483d105ca 0x78a31dc243047a 0x9f41a04967839e) (w 0x25a610f810084fb 0x40a4b5c1a108a1 0x67c228496d80fe 0x25c61a8871492df)) (q (w 0xbac2ca87991299 0x1b941aa86ff05e6 0x25364ab89710e0e 0xbcc3c3879b05d5) (w 0x7c2175c2410dfe 0x1c323cdc3c9065e 0x18ee3f184b50c76 0x1b342dd857d0f55))) (q (q (w 0x166c2f589490c76 0x1c4427f89650b6e 0x1c1c1aa86ff129a 0x196c37280d512e2) (w 0x1fc04f463b86b2 0x1ac2388c30d0d9b 0x16dc2cd863b0736 0xd6432d86e512ca)) (q (w 0x13021cdc3550dfe 0xe6c4ab463b8406 0x25441e2439b8e2a 0x1b9625686b18792) (w 0x23023f1c4f50981 0x592460c243047e 0xcbc1e449498a92 0x254628d81fa929b)))) (q (q (q (w 0x664017c02f0291 0x129c4abc3c7078a 0x13d421d87d109c6 0x3a6074828e92cb) (w 0x25c611384fb09d5 0x2c00780130c01 0x146c0fc49738cd6 0x25d63cc879f01aa)) (q (w 0x1372307c60f03c5 0x11241e549778432 0x364462813492f3 0x15842ae85110a86) (w 0x1fce1c987f28a87 0xcfa4bdc4250779 0x25f613588b50c0e 0x1a524bfc3550d09))) (q (q (w 0x102c1fb868512fa 0xd1c3444981822a 0x26161ac86509307 0x46408a826b07a9) (w 0xfa44bd8690930f 0x13624bdc9870d2a 0x1a4421288d10ff6 0x44c08a88dc8ff7)) (q (w 0x226e44d833291bb 0x1a823e3c7c70675 0x3540fd498986a2 0x1a541c9897c9317) (w 0x263608a84b50d52 0x13044c083930d51 0x12943cd4981931a 0x100c09f84c10942))))) (q (q (q (q (w 0x19f406a89810d22 0x260c4c4868d040a 0x26123cdc98512fe 0x16e419f898181aa) (w 0xe4c13589870bda 0x1aa4344869512fe 0x262626084b7096a 0x14240b9805b12fd)) (q (w 0x45406a81fb0af2 0x25fe33a8113022e 0x26164c2867d0f36 0x160c2a6879f1289) (w 0xd34342865100b6 0x1e6c33a867d0696 0x13dc35089850d12 0x154423e434b8d42))) (q (q (w 0x15462bb84ee869b 0x15f41ad898b0ca1 0x1a4421283bd0bc6 0x45420284010d3a) (w 0x19f408c8113022e 0xd1c344834b0d4a 0x176c2f5897a86b7 0x46408985750af2)) (q (w 0x160e4c081fa880b 0x1a2433e8117022a 0x1a94202879b868e 0x1a141a386890696) (w 0x15f43cd440586b6 0x1a544c385ef0f37 0x1a24202869d07de 0xd6e1ad8685068e)))) (q (q (q (w 0x178a202c57d0b05 0x46421283bd0f36 0x160e1a586a50226 0x13b4431894b0d29) (w 0x45420286308f37 0xd1c344867d022e 0x13141c984ec880b 0x1a3420286a9128b)) (q (w 0x1a941a3868906a2 0x115c354434b8696 0x160c34844058696 0x115420286951262) (w 0xd2e1a8868d0696 0xd2c34e84ff1311 0xd6c1a8868d0406 0xa0a1a5c6a10cfa))) (q (q (w 0x10161ee835b85ba 0x1e6a2c1c3590d41 0x1a263fd83ab0112 0x17fc3fdc45508ed) (w 0x1e6c34a862d1262 0x1a2426b88d11276 0x1a7435482f30726 0x2344212869c8d13)) (q (w 0x1a7620184070d22 0xcca3cdc0e7067d 0x1a24346494b84b2 0x1a74260835109fe) (w 0x12d446e86750412 0xd5434289870d2a 0x15e42f585090d42 0x45c08a80d503f6))))))) (q (q (q (q (q (q (w 0x160c328867d03c2 0xd2c33c8113022e 0x1532344c5db0fbe 0x1314354469d8fee) (w 0x262c33e46898d12 0x1a242ba8117022a 0x1a242c186508d13 0x1a2628e81e08b07)) (q (w 0x113a3f2c2150fc9 0x19423fbc2c70342 0x82c104867d12fe 0xe4c135883292f7) (w 0x1aa434a86850ca2 0x12d41aa83590cfa 0xd2c33c81150982 0x13dc4bd83510d1a))) (q (q (w 0x24a233ec5830d4a 0x12a4199468d8656 0x9341c3878b0d53 0xefc05582150846) (w 0x176c0f281e111a2 0x22d42f785e70a3a 0xfdc34286910d2a 0x45c08a840b0806)) (q (w 0xd2c33c81190226 0x45633e85830d4a 0x78421182150e01 0x1a541f48691077a) (w 0x1f7c2ed85e5130e 0x1a1446e854f0a9a 0x45433a84f706aa 0x19e408c8113022e)))) (q (q (q (w 0x19f42c186a50696 0xdc2089c3590ca2 0x44c35041158566 0xb6423641139306) (w 0xe2208bc487091e 0x134c2594119844e 0x218a053c0a701f2 0x44c350434b90ca)) (q (w 0xe264ae865a8227 0x25aa1dac2430769 0x11d416844b3858e 0x46627d811885a3) (w 0x1ee2049c4b50125 0xacc47e44d389ea 0x17be24f86e68b07 0xb3a219c18b0865))) (q (q (w 0x1c03b42cf8732 0x12841f1407580ea 0xfec4b2407787be 0xf8e159859087bf) (w 0x192a167c2e9059d 0x6ea2c8c6c500de 0x194608982170432 0x108408d819d030d)) (q (w 0x8ac3e488df09d6 0x41232dc387018e 0x19e627586758fee 0x19f60ad857d1049) (w 0x56c2cc850f02e1 0xec05085108a1f 0x7941df81fb0042 0x15343ef85db0f3e))))) (q (q (q (q (w 0xecc1cd81cf0a9e 0xee089815b0256 0x7414382b904a9 0x19f42f183bf077a) (w 0x15842c6803b02e6 0x143c1d9815b07aa 0x11cc20a812b039e 0xc742d3403b8226)) (q (w 0x162c12a431d899e 0x143e15c84cf8b4a 0xec287831d06ed 0xef414382b9031e) (w 0xe6c33e85e3077e 0x5c4239841511fe 0x56c1ea8173006e 0x792143c1130766))) (q (q (w 0x12c0b9431d8266 0x101c3f1415d82ba 0x1e7c3cc895086ef 0xc6c067833c88e7) (w 0x257c0f2450f84d6 0x169e201817c8b33 0xf4a33ec20f03ed 0x9ac1e84685909e)) (q (w 0x3b2348c3b307a3 0x1d542d5469581aa 0x1a86067833a8b57 0xeea352c26b0679) (w 0x1b9e24b824f084e 0x1d32380c3590ee1 0x109421847b986b2 0x1c9c448863e8f93)))) (q (q (q (w 0x52419c2f305f2 0x191c007800b0026 0xc241bf83ae8c8f 0x213e2ed860a86ff) (w 0xef415c84290fad 0x13b215cc113077e 0x9d2432c4cb072e 0xe643eb42758b26)) (q (w 0xcca2c9c113072e 0x44c30948d1895a 0x15c608985708c27 0x12283c1130a0d) (w 0x44c28940058226 0x1436089850c8a27 0x1582288c1130a21 0x44c2b145618226))) (q (q (w 0x1576089855c8ac7 0x1492285c1130a15 0x44c0c145258226 0x18f6089863c8307) (w 0x6ea3ebc1130fad 0x44c38741bb8226 0x237608989348e1f 0x150a307c1130c1d)) (q (w 0xb9424741138226 0x237e1a386b68a87 0xd2633783490e79 0x23f61a383590cc1) (w 0xd6433643498692 0x14442a5816291ff 0x15fe2bf85c0926b 0x9bc1ea4115822a)))))) (q (q (q (q (q (w 0x1ccc09586b68b83 0x11b6236848892bb 0x12260ce81950911 0x11f23f6c2f30fd9) (w 0x12d43b4495f85e6 0x2c007860892cb 0xa624b5c7490026 0x1544412497b8a26)) (q (w 0x7924bfc15f08c6 0x19640e789818256 0x940be49838f8a 0x67c082417f82fe) (w 0x4740c349858342 0x156c2de836e930f 0x36e00280da9313 0x262e1c8838d0b49))) (q (q (w 0x8cc11880c703e9 0x20e443783e4931b 0x10740c2814d000e 0x21be15384b5083e) (w 0x24cc1fa83f7131a 0x12d411b82330c76 0x73c06a81f8931b 0x16c0958682931f)) (q (w 0x1db43608833084a 0x1dd42d583ef07ee 0x24844b9896b0e4e 0xd441aa84e51266) (w 0x1a6c21081ab06b2 0x106c15582a70542 0x1b6c11882370466 0x10842724683931a)))) (q (q (q (w 0x4ac0bb44218836 0x1a0e34187708d37 0x10741ee804507b5 0xa044b04045883e) (w 0x25860ad88249067 0x1e323d3c4c50f4d 0x1d840d5877908ae 0x5340f6478d8d06)) (q (w 0x25840e686db0e0a 0x5d42a6879f03ee 0x7b6360818502b6 0x1bd2382c34711e9) (w 0x1b0402a83b903da 0x1db40e581c70c8e 0x25cc11981ab0f1a 0xa8415382ab0e02))) (q (q (w 0x10843ba86830ec2 0x7b611b82310ee2 0x131422b8551131d 0x12dc36d87790e72) (w 0xf1c26086f50f96 0x106c0e384030eda 0x1c044b98233083e 0x1d8415082a70556)) (q (w 0x8c421087750d06 0x1dc40f68755046e 0x1c9c20083c68463 0x106c0b888310246) (w 0x3543824237883e 0x8dc2a6879f03fa 0xaac15382a102b6 0x1d5411886c10dea))))) (q (q (q (q (w 0x1c044b9877103da 0xa840d586830ec2 0x1f5a0f6c2ab054e 0xd443a441fd885a) (w 0x8de28a86028463 0x14562a6879f12c1 0x1c122a8c4f70841 0xa8615082a70556)) (q (w 0x1542153c3590cd5 0x14540b842ab844e 0x1546135828882e3 0x73c0bb880903c1) (w 0x35423946478256 0x1c0606a833e8d07 0xf1213ac51304e9 0x614382c3c7005e))) (q (q (w 0x168a0c2c41f0836 0x97c1e5478d8636 0x25ce06b833a8f97 0x1e643d687930f0d) (w 0x56c0958170931b 0x220e135888282e3 0x5da344c6890c61 0x1794441499180b6)) (q (w 0x11441c48838f32 0x1082022c4b507ba 0xea210c775044e 0x1f9e09589430fce) (w 0x11620f841d0089 0x186c10c82170fcd 0x1d840c28755084a 0x82436d86c1008a)))) (q (q (q (w 0x1db421086f50406 0x106c20e81ed090e 0xcfc1358870808b 0x3544a2862b0b6a) (w 0x1de439c84570726 0x24c3b084c1096e 0x7b4243876d083e 0x1084022841b083a)) (q (w 0x1bd411883590cd6 0x9ac074833e808b 0x16d4408887105e6 0x1dd422b89450c56) (w 0xa9c3bc839309ee 0x107c20e80930ec2 0x14043a484ff0eda 0x152a022c2a1008a))) (q (q (w 0x21bc0fa40e98a22 0xfdc1dc821f018e 0x8ea0c2c04507ea 0x61436d861b042a) (w 0x1db41fb86c103da 0xaac3ba804507de 0x1e3a0c2c0450976 0x107e2ca82a78f5a)) (q (w 0x9ac36082e511ce 0x1db444484070916 0x1140f6841b083a 0x5bc36041ed8726) (w 0x1c9c4a183d30816 0x18ac17985db0bd2 0x218c49d85b10c52 0xe4c0f6842508ae))))))))) (q (q (q (q (q (q (q (q (w 0xecc0228779098a 0x1dd41ac866b0542 0x12ec0c287610556 0x19aa0b7c231008a) (w 0x18ac40883591096 0x9ac3bc8457128a 0xfa43b084030d82 0xfec3b684010e4e)) (q (w 0x1dd4022816f0eaa 0x5be11882a10556 0x17a43c3849707a1 0xe4c4a2862b0b6a) (w 0x7b61c983aa830b 0x109c3eb423185e6 0x146c31a42a18852 0x203c43142ab8a32))) (q (q (w 0x125c2f483d08803 0x115c43184010c56 0x12fc0b7440184d6 0x4ac0f04045808a) (w 0x102e1c9870082df 0x78220dc0ad12f5 0x19440dd841d83a2 0xc641cb83388843)) (q (w 0x142c2f844b784d6 0x152e02d82908a37 0x18d62ae81590a19 0x136a328c31b0a19) (w 0x1f5c335c4c9042e 0x1b6e22f855c8d83 0xa2237ac4c510c5 0x14942a34701849e)))) (q (q (q (w 0x1143b8416382c6 0x13f41c08952808b 0x149601581048703 0x218c393c49107a5) (w 0x56c441473988ae 0x1d5606c850c8e93 0x2c628385270161 0xeaa0c9c19308fd)) (q (w 0x34c076452785e6 0x364289404b8096 0x5dc0d281648ec3 0x1540bb416582e6) (w 0x1dc601e81728edb 0x16123bac4770ed5 0x15720c1c21d0306 0x64410421d9292))) (q (q (w 0x6400f81768b0b 0x1f9e26582988ef3 0xb3627984f1059a 0x4ac0e781250a81) (w 0x11e04580468a83 0xed2407c4cd09e1 0x1606132826b0b02 0x20860da81af0ab9)) (q (w 0x136220ec2170839 0x8040fa486f892a 0xde01b877090e3 0xcf401c803502e5) (w 0x1341464035806e 0xf9c1e2403784da 0x75e06b81d6809b 0x1323b8c4470291))))) (q (q (q (q (w 0x1140c3404d876e 0x210e0228842830f 0x209a3e6c0450f99 0x1144064827808a) (w 0x21060228840901b 0x2232242c0450909 0x1143ee4883808a 0x222602288928fbb)) (q (w 0x65a005c0450015 0x1144484197808a 0x3e022800e911b 0x2412009c0450025) (w 0x1140344891808a 0xc16022830480d3 0x222a449c0451129 0x114497488b808a))) (q (q (w 0x1160228986912b 0x36a482c1d5040d 0x11fa06dc3890142 0x119e23b8467035e) (w 0x113a482c4c91209 0x113e27482c7130a 0x412497c0130b5d 0x6c4088444f889e)) (q (w 0x2c00985868363 0x125624a81e09293 0x24be005800f125d 0xf024c3c49509b9) (w 0x1f40c343c1884a 0x26564138993820a 0x25224cbc19909d5 0x116c23e4949801e)))) (q (q (q (w 0x6460c881e09333 0xa2223cc45f08f1 0x10141f0499b8566 0xf724cec3f7080b) (w 0x181c352499f90fe 0x17ac31787388c0f 0x2482352c5b70b72 0x37c38b492187ee)) (q (w 0xb4c0c340dd81ba 0xc2c30a42d3843e 0x24e44a349a18602 0x251e1cf86149273) (w 0x233a4d1c10f0c95 0x99449f48cf80be 0x115c44349a5859e 0x269e2238186910f))) (q (q (w 0x11424d4c8930c99 0x11e2228c3c70582 0x6fc46742118422 0x7f621581fc88f3) (w 0x1da0d4c1a909dd 0x9c449b48cf88aa 0x9b44bd49378732 0x22ce4a088b29357)) (q (w 0x4024a0c1231285 0x213449f49ad820e 0x10d24d7c45704d6 0x93449544358a36) (w 0x12442d0451b88ee 0x1686200826b0f0e 0x1302495c0f901fd 0x108c2a149b18806)))))) (q (q (q (q (q (w 0x46c08e817c8a87 0x267625a899c9367 0x26d6139827112f5 0xa32467c263119d) (w 0x23c04e49b78036 0x13f41c9874c9373 0x24c24ddc4d50ad6 0x115c2d049bd90fe)) (q (w 0x240e48180928b43 0x15024dfc5e5050d 0x20ac19d45418252 0x56413685529057) (w 0x17642ab89be9383 0xecc09583bd0bc6 0xd6c48a49bf839e 0x5dc2a4882086b7))) (q (q (w 0x3dc3c8454982ca 0x79c3f2860a9387 0x27162a081e48fcb 0x54242bc85701d9) (w 0x56441549c7844a 0x1dc41e449c981b2 0x267c1f04771878a 0x2660478098933f)) (q (w 0x4c005800f0b59 0x11a415681869397 0x110c25384d10126 0x11a446344418882) (w 0x3e404286148887 0x9e24e6c101020a 0x654247427988d2 0x12844ab889c939f)))) (q (q (q (w 0xfec27a843b093e 0x2746003814892af 0x273e38289cf078d 0x274e3828195078d) (w 0x233a4eac7ad09d9 0x11544ea48cf82a6 0x24961f3892493ab 0x240a4ebc1a101f9)) (q (w 0x262481c4a70986 0x22140c3846b00fa 0x153c2d980348133 0x115c498866693b3) (w 0x129c38249db88aa 0x15dc45144e389c6 0x269c27549dd92c2 0x265c42f49a7904e))) (q (q (w 0xd8c07a4997888e 0xd8e41f870a81eb 0x217241fc12503c1 0x3644e040bb8176) (w 0x9e61f8827890bb 0x110213ac23f04e9 0x90c2c043f187de 0xb4e0ff82d28487)) (q (w 0xa820fec41303f9 0x8fc4da42a18826 0x160617489a48883 0xb32143c12b050d) (w 0x10dc15c42cd847e 0x67408f81868573 0xe1c0f784ab09d2 0x47e11580c703ea))))) (q (q (q (q (w 0xb32115c4170485 0x16c34a424391c2 0x105e4138890859b 0x12ae2f28509050d) (w 0x9d234ac39d128d 0xf5213ac45d08ae 0x4a40f243d591b6 0x24e424c855291c3)) (q (w 0xd8c0bb493981aa 0x251e18083ae86c7 0x18524d2c695075d 0x17fc2bc43018602) (w 0x27063cb8104936b 0x1c7a4efc4a709cd 0xd4436949e186a2 0x1f7c2ed87e493c7))) (q (q (w 0x34c19d47e58256 0x213e3ef884e93cb 0xcec3e3831b04e9 0x279e1a7874c84eb) (w 0x1ae24f4c3510e85 0x1a341ef49eb86a2 0xe0c4a4468d8876 0xe1c20b494986e6)) (q (w 0x1bdc4f7c67f13db 0x94c07449f189ee 0x3b43858165019e 0x14b42a785970096) (w 0x4ac1c387e500b6 0x13dc1cd86ef0dd2 0x33e36583cf13e2 0x33a074c3930dc5)))) (q (q (q (w 0xd4437640cf86aa 0x269a067c0cf0fcb 0x33c27b867f070e 0xe1c4a940cf8d5e) (w 0x33e067865892a7 0x202c3b8802d0fa9 0xedc1c383eb04b2 0x1dc61a7872a87d7)) (q (w 0x95a067c0cf0df1 0x31408249f1856e 0x65c11d49f380f6 0x5fc0ce8150832f) (w 0x1fcc3c149f582fa 0xfc61f884e693ef 0x24824fcc02b0d51 0x1be44fdc20909ee))) (q (q (w 0x50443940cf819e 0x1b9c2d249fd876e 0x1b9e19d863d0632 0xb3e3cc8393059e) (w 0x1f1a4ffc1d103c5 0x102c23988cf919e 0x21e605b88789403 0x3543cc87ad1401)) (q (w 0xc0404f4a018726 0x61c26881a10896 0x1a8c27e889909ce 0x18c4278430186f6) (w 0x209c18048998afa 0x124351864b038a 0x2482180c0d501da 0x15c1804a038412))))))) (q (q (q (q (q (q (w 0x13f450180d501da 0x28163cf898e8603 0x1dc41808a078a56 0x1fea180c4fd1406) (w 0x11e40c347718bf2 0xe1c4f988790e2e 0x1a8c087864b044e 0x14aa180c3010e9a)) (q (w 0x27ec180497592ea 0x27ec36f4301819e 0xd5438f43018602 0x282e11381969413) (w 0x1a8c1bd8a0d89fa 0x1eb413a840a941f 0x4ac0f285670f32 0x13ec4dd87590ef6))) (q (q (w 0x89c44a83eb0f06 0x43c027872b0c96 0x281c07682cd0096 0x1b141068a0f0e9a) (w 0x73c18080d50d46 0x9d61a8804b819e 0x130c1f5c899131d 0xe4c113838709ce)) (q (w 0x283e35c86c909ee 0xc045078a070599 0x9d613a804b019e 0x61c04581a1012d) (w 0x21e44f982330b5a 0x89c1c3889512a6 0x13dc1aa868710fa 0x20f450380ed0092)))) (q (q (q (w 0x33c18080d504ea 0x94c167404b8096 0x28041f786dd0e16 0x1b8c36c80d50736) (w 0x54c13188770daa 0x1b4c0748473067e 0x176c3cc859b06a2 0x16c296852b0a5e)) (q (w 0x1ab41aa86cf059a 0x354180804b0dbe 0x1bc4dc404b819e 0x3a6025866e80df) (w 0x94c19c85130485 0x159c2cc8799049e 0x150449881e50cca 0x124426689c908aa))) (q (q (w 0x13c43c984f303ae 0xe4c0e786690736 0x139c19583c883af 0x78c0f282150246) (w 0x19941db83e91206 0x1e7c0eb42759302 0xe4c0e782750ace 0x27ec32a83510cc6)) (q (w 0xd5432f8657019e 0x75e02580e909ee 0xda4211899709c5 0x19b4179823108ee) (w 0xfa4498868d08aa 0x17444c08665076e 0x18b4317851d0bfe 0xd5432f81d70c62))))) (q (q (q (q (w 0x73c4fd84f70caa 0x3a41a886630cae 0x12c339804b019e 0xb7400782828097) (w 0x11412d83e107ba 0x127c25484d10666 0xdec1a783ed076e 0x3c0098244808b)) (q (w 0x33e12f825b055a 0xc1400982490665 0x3a6156800f0016 0xa44147824f1355) (w 0x8fc120833883af 0x5960958164847f 0x112120c33506b9 0xe042738679088e))) (q (q (w 0x9d62c48256808b 0x44e09581250225 0xe1c11384fd0089 0x15f431889f6808b) (w 0xe4c06a898f0a32 0xcd402282ad8e9a 0xe1c50682ac808b 0x2ac022820d0d46)) (q (w 0x3ea022c04b0df2 0xccc30a82790a4a 0x139c24f84a909a2 0x4644a987d113be) (w 0x11427d8227070e 0x11636f804b0156 0x59412b40fb93f6 0x141c00285890a8e)))) (q (q (q (w 0x1c2c118826d056e 0x16542a6805b1096 0xe1c0cb41198b92 0x1eb43f94165844e) (w 0x9e607387e50f32 0xf3c1cd81190d5d 0x1f9413c86e90dee 0x4661aa80ad015e)) (q (w 0x89c1c383f112e1 0x13dc08c87e504f3 0x3ee07d804b008a 0x1a3c08cc985030d) (w 0x2ac26a87b712a6 0xd440258045070e 0xfa433c42ad808a 0xb3e11384f71402))) (q (q (w 0xb3c2ca80eb0e15 0x139c2548333049a 0x13dc0558387044e 0xe1c08c8952859f) (w 0x13dc167869f0233 0x1a1c08c42cf8156 0xab416784f706aa 0x3ec02580450156)) (q (w 0x13d434789ec81f7 0x13d413c411986a2 0x11407d811904f3 0x43c4ca863681f7) (w 0xd44369867b070e 0x3ec022804b0156 0xe6c0e78112808b 0x44e022878281f7)))))) (q (q (q (q (q (w 0x1f0411389a70cf1 0x44c1c386ab09aa 0x9e4022804b0156 0x44c1a880450ea2) (w 0x44e13185ee808b 0xe5c08cc3190675 0x2c61c480b0855b 0x11fc23e842f0db5)) (q (w 0xb3e2d2882105de 0x19ba180c31b12e5 0xc6c19d4305808a 0x240a06dc0b101b6) (w 0x89c273867907d2 0xe4c3d684f7070e 0xe0605583510cc6 0x19e421189db08ed))) (q (q (w 0x8c41b4822712a6 0x13dc1c085c90bf2 0xd4433182f30ce6 0x114025866d0156) (w 0x12e02287bd060a 0x12a1c0c1551049 0xc141a8866304f2 0xd4c3a6404b808a)) (q (w 0xfc606c88c4860b 0x5ba217c56308c9 0x82c339416f839e 0xee2f2803a88cb) (w 0x226a23ec2ed0e01 0x27b2271c317092e 0xcc41e545258d46 0x192c02b872a8663)))) (q (q (q (w 0x17be10489b08a8f 0x155c28e85851301 0x4ac4df89430bc6 0x1a5c2c2c15b039e) (w 0x224421186770d26 0xe1c13c822712e2 0x18de087863884f3 0x2a13cc27913dd)) (q (w 0x524247848705b2 0x129c44e82250472 0xe0c19583c5079a 0xfec4ab892d06e6) (w 0x8e613c83df0876 0x5f40bf89c709c9 0xe1c4aa427993ea 0x134c19583c48cf7))) (q (q (w 0x125c1ea468d8876 0xb321eac55303f6 0xf522a9c39312ea 0x1a32369c9390936) (w 0x56c45a46d98942 0x4b412983be8db7 0x1b4e06a86d2825b 0x9ac369470182b6)) (q (w 0xc644bd46d382b6 0x21f625183328fe7 0x7a2433c8670599 0x134c3e883df094e) (w 0x7a61fd843b0f62 0xf7e35a85850d9d 0x71c1bb849f04f1 0x1c1213cc4070412))))) (q (q (q (q (w 0x1f4425382250442 0x2c2269c43b0f62 0x124c2d047b18602 0xd5c10d44018802) (w 0x4143c584a90666 0x89c1c380bd0cea 0x22ec42a878a8437 0x12a606381050cea)) (q (w 0x1686161891b0209 0x3ba1b8c57f06e1 0x94c385405d80ba 0xe1c227457f80a6) (w 0x8fc1808760889f 0x89c1c384a88ceb 0xf341db840e8953 0x93421181230796))) (q (q (w 0x164457847f02ee 0x5ea207c285036e 0x115c432417b838a 0x1b9e13286e68ec3) (w 0x1d7a3aac0d70ea9 0x1dd242ac4150d22 0x95a3bac413082a 0xa261478289003a)) (q (w 0x219624f84a707c9 0x1b8c169c0c705a5 0xaf41e248918d56 0x14447c489b857e) (w 0x34c139833e913b 0x1a8618d86a084e7 0xcfa3b6c1b70ed9 0x51c3e546e78dce)))) (q (q (q (w 0x1d942c286de8f97 0x1b12457c3590eb2 0x1002457c8af06b2 0x1cac3b2877b1376) (w 0x13dc27d84d50ad6 0x23e62118952918b 0x1be2457c8c5115e 0x1c82457c8af06b2)) (q (w 0x1b221efc72307be 0x1af41ec86c30802 0x1ad411c83350d72 0x1ad646286b90d8a) (w 0xe4c20082390cd9 0x1b4c33786630ce6 0xe1c11386788e43 0x154c11c80ab1207))) (q (q (w 0x1d943a287690cce 0x23e41ef47218e42 0x231445786b50e42 0x1b3c36986ac87bf) (w 0x22bc1ef86d70cae 0x1ab61c9840087bf 0x8e437b86b58dfa 0xf7c46288af0482)) (q (w 0xf7c37883df0dda 0xf7c36583df0dd2 0x90628585648473 0xd4c1efc3510cdd) (w 0xd4436246cf8472 0xdec35184168e43 0x1be220bc35109f2 0x1c841a884f98da6)))))))) (q (q (q (q (q (q (q (w 0x1d92367c2390d9e 0x1b3e11c86cf06a2 0x8e436783510e55 0x12a11cc8c50cb6) (w 0x86c02546cf8cb6 0x8e4292865b0437 0x8e4254821a8a4b 0x1b3a10dc52509f6)) (q (w 0x12a254c23906b2 0x12a410d452586b2 0x12c25e811e8953 0x86c25483590472) (w 0x1dac17987748437 0x12a623486108473 0x18d2308c503075d 0x1c3c0fd463582aa))) (q (q (w 0x73c05680af0c6a 0x57e0af88b28d9f 0xf761ee883b07b5 0x1a8a390c22509d5) (w 0x6940bb477586a2 0x696095805b0fb6 0x20ee1e3819b0e09 0x13ce1ca845d09e5)) (q (w 0x20fa098c1310779 0x1ec406d483f8432 0x51c456887281b7 0x103e17b840e8f63) (w 0x10e62b185f30871 0xf222f9c2f10fd1 0x131c0fe47e987d2 0x54c4be48af8992)))) (q (q (q (w 0x9e01388189167 0xaf614d82bd08d9 0x26ca358c3fb0d61 0x26f443b4819838e) (w 0x236c36d48c5823a 0xd6435148db92c2 0xd6432948f98ca6 0x47400684049237)) (q (w 0xadc4cd44058242 0x46c21d83ca9273 0xff440549558242 0x1c5a405c1210236) (w 0x25c600680110012 0x25c24b9c3470ba5 0x99419f4975868e 0x2400885d692f7))) (q (q (w 0x1fec1f2499b801a 0xbcc090811d096a 0x1a5c21387170ff7 0x9ac13285fb0b4a) (w 0x18f42ed831904c6 0x44373833b067e 0x1a64340800d0012 0x212416f88028d03)) (q (w 0x54131828305ae 0x11fc0d581b70ff6 0x161c10d86a7084a 0x340048011133a) (w 0xbcc1428121023a 0x17fc2cd83b9066a 0x5ea16bc6a30b6e 0x19dc00a80490412))))) (q (q (q (q (w 0x9ac36d810f051e 0x4416b85f511f2 0x47408d800d0012 0x16dc2f5859b05e6) (w 0x1a8a0bdc99b0d46 0x474006821b133a 0x1fea090c3350242 0xeec35185db0bf6)) (q (w 0x1a5c09086a7084a 0x125c131826b04a6 0x5ec19d833f0d02 0x169a090c2850772) (w 0x5433b81c50412 0x23e4135810f0e02 0x4423788c50bea 0x47408d800d0012))) (q (q (w 0x1c5c09086931336 0x46e00680090022 0x266c08d80d51235 0x3400480110e2e) (w 0x3ac45488e48237 0x9040dc411d8156 0x2408d89728243 0x46e351800d0022)) (q (w 0xd1c34583930d55 0x2400887170236 0xd1c38b411b801a 0x952120c5d302f7) (w 0xdac48942558b1e 0x176c416831c85af 0x1a1a16fc1330fbe 0x46e4b8811b06aa)))) (q (q (q (w 0x73c2b384ab0ad9 0x46c1a8868e863b 0x3400880090e2e 0xc641cb89e48237) (w 0x2bc056836f0a22 0x77c1e044ab8b52 0xf6e23583da8783 0x15f42f586310e71)) (q (w 0x1f7411d45a78af2 0x1a061aa87168b53 0x15cc10c812f0929 0xaa434089ca825f) (w 0x125608d829d0546 0x11bc25a83f707b5 0x46c15182470496 0x1a3e1a8896a8d03))) (q (q (w 0x1a3a349c4031019 0x1a042fa85c30d5a 0xa8c0bd88f5092a 0x1a0608d82a9053a) (w 0x108c21289290b55 0x1a3e0cc88808b57 0x175a34bc9850796 0xd6405586010aa6)) (q (w 0x16ac3d283690666 0xfa410d85af098a 0xe4c2fa84b507b6 0x92c23785c30d5a) (w 0xa141248247048a 0x5ec47a86810b0e 0xa8c1a8896b05e6 0x125408d82a9053a)))))) (q (q (q (q (q (w 0xa7622b83d0848f 0xcf2123c2470e2d 0x1e844c342a38926 0x262c19d42a98fbe) (w 0x2c6058850d01aa 0x1bf219ec05f0fe1 0x1d041e8c26b0e02 0x1b241aa872f068e)) (q (w 0x264429807287b7 0x12ec27f84af0126 0x80c44480c703de 0xd54355810f0c9e) (w 0x25943b483510ea2 0x12a2039c67307b6 0x1b4c397409984f6 0x87c03943db8ed2))) (q (q (w 0x1e0c37183591122 0x12560ad886880e7 0x7ea2c3c4250e11 0x73c43345ab923e) (w 0x1a661e887688d03 0x53c0a4819d1252 0x1d040ee802d065e 0x19cc1aa872f068e)) (q (w 0xb6c04b47398d92 0x43c3274097813e 0xe14005809705b7 0x940ca867306ea) (w 0x77445d814b029e 0x249a012c3510ea2 0x110c406414f89fe 0x1a6449883e9076e)))) (q (q (q (w 0xe1c1ba83850fbb 0xd443a8832b004a 0xd5439783470e82 0x1f72012c6c90ce6) (w 0x19cc36483330642 0xd1c3a083550e5e 0x1f74347802e8fbb 0x10f41e2402f8ea2)) (q (w 0x21044f9468f87f6 0x108c359864f0fbb 0x48c35586e5078a 0x1b96364877f0ea2) (w 0x1a3c37283e90d31 0xbc12d833311a2 0xd5439786730d92 0x412017c3470e82))) (q (q (w 0x22ec0a581998332 0x1ce41a881dd005e 0x12c34c4025804a 0xd1c3978741004a) (w 0x7743c1867306aa 0x9ac1ea40258d92 0xd64012402f82b6 0xd643c140258f06)) (q (w 0x193c10488948297 0x19cc40086ab021e 0x4e609c81868d33 0x11e42e180b71385) (w 0x43c3278139030e 0x19cc35585010ea2 0x1e0c012814b0d32 0x16c47d402580e6))))) (q (q (q (q (w 0xe141ba800a80e7 0x52e10b86348273 0x1fa223cc2b104ad 0xe840674699876e) (w 0x1ce618d87f28dcb 0x62e0c6818b03cd 0x1e643418897067d 0x149436b47e981aa)) (q (w 0x1a942d389508fe3 0x1ab43f845a782b6 0x1eec371892d0dba 0x1ab436b46a58dc2) (w 0x22cc13c47f38dba 0x128406a868d0daa 0xd641bb84070cae 0x149436b86ad0dba))) (q (q (w 0x13dc37183930f76 0x1fca13cc6e10d96 0x86c352852512ae 0x1eec14286e304f2) (w 0xe1c0f442798dc2 0x1b8c35686dd09ea 0x1eec14286e10436 0x9e410486e10fe2)) (q (w 0x9e41a386d084f3 0x15f42f4868484f3 0x9e613c89e286ef 0xf1c1e482c1004d) (w 0x1e8c1d540278282 0x18c41bb862a8943 0xbcc23b437789de 0xaae155878e8a4b)))) (q (q (q (w 0x2104441468581aa 0x1a960da847e8d1b 0x195c36ac3930d09 0x9e41a383590da2) (w 0x278c36586df0dc6 0x12e404c42798dbe 0x33c21e804c8133 0x2661f38098809b)) (q (w 0x195e1ca82e70755 0x96419180b70665 0x1e1c32885a48d97 0xd9a328c39308c2) (w 0xdd4495436786ea 0x1b5e045809a8da3 0x9f236ec25f11c9 0x1e84428427d81c6))) (q (q (w 0x238c32846df8bb6 0x1e1c19f82530632 0x16d42f480b3077e 0xe4c314862b0bb6) (w 0x1b860c2826b0766 0xc643288253136d 0x1a4419f80b30072 0x9ac37088b50f0e)) (q (w 0x16d431485db0726 0xecc31585e91022 0xe241e787bd10aa 0x7ca01cc62b0bd2) (w 0x91c2e346518172 0x46e08d869e8b8f 0xf12348c14512f1 0x112c390469f819e))))))) (q (q (q (q (q (q (w 0x17606f805c8897 0x46a06fc9550235 0xfb44fe46e19016 0x1c8640c811a8dc7) (w 0x12a2064c0c90f61 0xc841b344a987ce 0xd9e27d89ec8643 0x10ba21cc4130871)) (q (w 0x73c143442f882a 0x1ec62308936850f 0xaf2269c4fb09a5 0x8fc31e42bd8582) (w 0x45615981148583 0x1b9a2d0c0c70b41 0x5b4207423f847e 0x1be0e4806e881f))) (q (q (w 0x13c231ec00b0b8d 0x1b9e3f38299072e 0x13723ddc4ff0c75 0x15a23f3c4c706be) (w 0x83c0fc47f1898a 0x2fe05f8870841f 0x1a3c007827f0951 0x40a13fc4b5076e)) (q (w 0x61c42084a980fa 0x7400c85988d1f 0x145440e8173063a 0x4ac1d981cf02b6) (w 0xa3c23c828c863b 0x24f442d80ec88f3 0x2bc143459980ae 0x14242ba87df1302)))) (q (q (q (w 0x7ec143c5790bd6 0xa0e14189148fe7 0x169e06a83930b4d 0x144a3fdc1271201) (w 0x11543f648018252 0x200e1ac87808fdb 0x114a405c38711dd 0x1c6a0d0c1a1058e)) (q (w 0xf4a163c5610b1a 0x75a1e9c45b02ae 0x144c373829307c6 0xa4e13288ea83af) (w 0x1e7c3cc887503f1 0x126c303882e87c7 0x1362229c02f0932 0xad61b683ab056a))) (q (q (w 0x16360e5830f1195 0x5aa303c42d0d49 0x15f40fb416b807e 0x88413c41f782aa) (w 0x1a9615b88468443 0x23b2373c36d1149 0xd5439640b98172 0xedc1f3891c8e37)) (q (w 0x13340ea85589033 0x17e428d829083ab 0x1df450082f30b2a 0xfa40a784550ad6) (w 0xd443a789311266 0x8c20a7c781096a 0x87c2d083690f52 0x13fc2b5877d0726))))) (q (q (q (q (w 0x53c1a8874f01aa 0x1cb402d86d30ece 0x1bec36387810406 0x26a20a7c8030ce2) (w 0x200c33886a7021e 0x176c3cc823e899b 0x80c0a784cc8ab3 0xd543c083510e9e)) (q (w 0xd1c39f414f8f02 0x7d20a7c781029e 0x5a2266c8a7129a 0xd64332416986ea) (w 0x20be4438862905b 0x6ea394c3550e51 0x2dc2e3405580aa 0x13144024847818a))) (q (q (w 0x1fce0ad87f2900b 0x43c0bb883f0841 0x152210c5570a3a 0x104c0c783810cfa) (w 0x1454143831d02e6 0x73c095858502e2 0x10fc08b405582b6 0x1c7208bc233030e)) (q (w 0x1b5438e4171868e 0x1cbc1aa86e9068e 0x89c11d418f86aa 0x8ce27f8209038e) (w 0x121c24782d91395 0x222c21d83730706 0x13fc10d83fb09a6 0x1cb411981710d0e)))) (q (q (q (w 0x63e3948355031e 0x8ce41f87f912ed 0xd544f0818f0f79 0x5c61aa8170831f) (w 0x259a11dc1cf0fe5 0x63c3bd4287842e 0x134e0e9878c863b 0x2fa28ac8030ce1)) (q (w 0x8240a440bf8286 0x1a640ce81eb005a 0x1a620a1c32f1252 0x5241f483b708a2) (w 0x11ac17087f4833b 0x67c4eb41eb910a 0x18ea0cfc791078e 0x18ee025845189ee))) (q (q (w 0x12d41ac83470dd6 0x7ac0c3468787d2 0x13fc0878639038a 0x24c33f84b50bde) (w 0x19641f483b70fca 0x2bc20d472986b2 0x20ec19781988837 0x108c1e283c70e0a)) (q (w 0x66626e84db06d2 0x135c1aa85250dd1 0xf141188834878b 0x1ca427f86f70332) (w 0x174431685ff098a 0x251431487a10c5e 0xfa41db809308aa 0x1f9434386fb0dfa)))))) (q (q (q (q (q (w 0x1c144e781ea878b 0x43c211863913a6 0x13140f684d905ca 0x18a43d0862f0ba2) (w 0x149637e8455128a 0xda408789930c71 0x66432c82150a4a 0x1314394867f0416)) (q (w 0x11544a286290f42 0x1bf41f483b70126 0xf1449981430fca 0x50e42c86870df6) (w 0x1154179851b0e15 0x6661f483b70126 0x66437b891d030d 0x18ac31688110bfe))) (q (q (w 0x1bac02d86fd128a 0xd541a386590dd2 0x1a1c37d867f06b2 0xedc3f2809308aa) (w 0x50c39486af07d2 0xf161ac86708287 0x66228dc2d90625 0x18b440881998bfe)) (q (w 0x166c0cc45258c56 0x1a1e1a887308333 0x1c164f98879048d 0x71419e87299082) (w 0x1e361fb811b097a 0x2bc16f85970e15 0x1962028c05104a6 0x1e3431b42df86b2)))) (q (q (q (w 0x13141c987a506d2 0x82421284c10dfa 0xfdc37d83590cb2 0xbcc0a186ef096a) (w 0x20d442c86ed0dee 0x1f9231bc35113f6 0x10742a4803d1096 0x155c28e859d0fb6)) (q (w 0x4ac1de85e30bc2 0x16c21286f304f2 0x178637782030d5e 0x19760db865d0ed9) (w 0x1f6c2a4803d1095 0x4ac02d854f0b2e 0x15262e287d6807b 0x1bac37e85810726))) (q (q (w 0x1c2416b836d068e 0x85c10c803d0f42 0x4ac1a886ed0c36 0x1784248820304f2) (w 0x1bcc1cd83cf00b6 0x1bdc21286370d5e 0xf641a81430dde 0xd1c1aa821b0dd5)) (q (w 0x18dc0a1803d0df6 0x107c2a5403d85be 0x16cc427827885af 0xccc46e80ab018e) (w 0xdac1b6824d04a6 0x16043d282d706d2 0x1bcc1cd8393098a 0x1094357805b05e6))))) (q (q (q (q (w 0x2512129c6ef0dfa 0x1bf422a82d78f9e 0x1bbc21284bb0126 0x225431c441f8286) (w 0x94c256841f021e 0xd1c375821b0df6 0x1bb417983590cb2 0x50c37b86370236)) (q (w 0xd4401e83550dd2 0x7841538566807b 0x9ec1d1834084a7 0x12b619a8348883f) (w 0x240a2e2c04304f1 0x1786055873f09ee 0x198a31bc3590cbd 0xd1c398463986b2))) (q (q (w 0x167409681d68f23 0x176c3d084d30f5a 0x1f6c2a7854d0aaa 0x994136807702a6) (w 0x1de02d84c504c6 0x107408787fb0375 0x14742ed81a51322 0x208c2dd85b30aae)) (q (w 0x11bc04983b100ee 0x1bcc1cd803d07de 0x1bf40a186ef0256 0x23a410e40778fca) (w 0x26443ed841d006a 0x14743d085b5034a 0x18c4314862b0aae 0x1da01ac05b0256)))) (q (q (q (w 0xf3c01a894508aa 0x1f940a186ef0de6 0x216416f86fd098a 0x1de3dd8278806b) (w 0x12d401e83ef006a 0xfbc25a8076806b 0x6ec4c84077807a 0x1e3c3188557034a)) (q (w 0x94c10c8217021e 0xf423786fd0726 0xd424d86f30fca 0x1dc0a186ef0256) (w 0x280a01ac2df10b2 0x1abc01e807789fe 0x12a01ac835006a 0x50c10d8359040a))) (q (q (w 0xd5425a83ef0fc6 0x216401a86fb007a 0xa440d58542806b 0x643bc82770042) (w 0x12d41f787ba8033 0x50e0ec8650807b 0x119a08cc38d0231 0x242a0ebc5630bee)) (q (w 0x263c13c421d8406 0x152c2cf857d043a 0xbcc1ac832f0ce6 0x1cbc01283510ea2) (w 0x1dfc01a824d06aa 0x43c3c6864e84a7 0x1d441ac86730efe 0x1b24501850104ef)))))))))) (q (q (q (q (w 0x7dc210425384a6 0xbb405841f7839e 0x178c01b829109c6 0x2bc0fb859f0b76) (w 0xe6c0958681015a 0x10fc0c3403780b6 0x1d741db83c70523 0x1d4419786c9006e)) (q (w 0xd4450186730f0a 0x13fc1ac82790096 0x94c23783ef0f76 0x1ddc3558035096a) (w 0x9341aa872f004a 0x75a129c32b10d6 0x85c2a785fb034a 0x4ac30d87090432))) (q (q (w 0x1ddc101846504f2 0x225432741a5884a 0x87413c812b0cba 0x6941ac832d0ce6) (w 0x231c17984250596 0xdd41c287510f0a 0x1aac1e7837d070e 0xd543978a030d92)) (q (w 0x9412986990eba 0x1f442241a586d2 0x854055864f020a 0x4ac30d86810d66) (w 0x31c10e41d7884a 0x75c16fc279043b 0xd441ac87510ce6 0xd1c3a0821b0f0a)))) (w 0xd543978035034a 0x9412986990eba 0xd2ca030d92 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32039854985043496312889349),(1,12416393256),(2,1769950938648330244),(5,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(12,484616594847470694349983433196750457970693),(18,1351806),(19,623994323909329235072704127109),(23,31133049917338539434254358),(26,16711999542),(27,164637064713047254581320678126247314976191597756358681),(28,948300458099523999769880616984),(29,1022569606016082725675769102377),(30,136905372786869),(33,8412530502476195242009),(34,9335092931777203462169),(35,7305658333200229924999),(37,1139537711398584407),(38,8892371100950639263949),(40,279807093602304729303834894341),(42,33853723433382603550695449),(46,828746454008995975),(50,828746454143213701),(52,8043699260974079025285),(55,8892267506063440683153),(57,89464311009554755215458329),(58,900812294652559497),(59,136905372786857),(64,990895283725566085),(68,3137889),(73,9187550532977523703905),(75,932341889620869256),(76,1085494519158989007),(81,155037179535383),(82,124824616366432827151122451),(83,9298267022916855431323),(84,14429888659),(88,3813571724790965256683877418334935197027450884),(89,13134644785966536564809),(92,1135006621899997308),(93,990895282383364229),(95,846776247359053957),(100,1044961019980849285),(103,125908712800453),(109,103366625956763014963183620),(110,136349710737540),(111,139103590449315),(112,136353871487108),(116,68916889267324277317238932),(122,155037515333659),(125,421967749017621098016838501415330152333316),(134,1085481321462112396),(137,14094443002825301549127),(138,37480611536681379645997122),(139,77380144830941367941669026),(140,1540284404982276118),(141,1966243),(142,99140034744109929777537045),(143,16980050101),(144,32038674262801896899411984),(150,13134536697924534214661),(151,114859316620751259287593005),(152,13134568224772871004165),(154,10773348923201055662084),(156,14832746629),(158,2548009),(161,103366241058963),(164,810742502202318980),(165,170158797070203461017491916287379673071620),(166,1026915284316102788),(167,138550613180540),(168,1026919682631049348),(174,10920936384940078211079),(175,38387896273771052065546287),(177,262474118076930293647676858374),(178,140754468405410),(180,14698381460),(181,15436406921),(183,11363649245956488470569),(184,16710811720),(189,118207298977924),(191,8560118009301034123397),(193,4575269945379467411500),(194,38388006954235494054682697),(195,1409186),(197,1387137825576951828),(199,16711024712),(200,11363685274753373192237),(201,13577312588992682000429),(203,9445872497403912192162),(204,1052324297548271392827778867208),(206,5111783786803857670274693641601156),(207,8560320698772324827284),(208,138554371768461),(210,1153058409307684977),(212,1720444884831559719),(216,1297098818378391576),(221,33853833920188962826453008),(234,15385156547615750807578),(237,8707709976289488437393),(244,77380587629366377950445736),(245,1080995314021015697),(246,12987079838376689066064),(251,589389830966391906244875036373698373427208),(254,309519165997544756919495245870),(259,1860053722890649650),(263,1396149423549374486),(264,115465993148859566883962927),(265,15495814494059871223834),(269,1139536063473451095),(270,16711590052),(272,16980090932),(277,30226798351064124178899015),(280,106390158108042179981795401),(281,37783433282871452972195881),(283,1661881595122647120),(284,1657456611449118793),(285,31133566345106709893292054),(287,59157582676319694354885823030704128004),(288,80273342496854),(289,15054263609029946867783),(290,887298196832829572),(291,80273342496881),(292,950348591616016516),(293,124804368744580),(297,136904701419646),(298,1837510434241421316),(299,1459221259950268420),(304,1026932878649892996),(313,12618036868861837647879),(314,1747451636101980164),(315,636376444680434082018850316414),(316,1474612),(318,9076798001593970188423),(319,75264524642111616764641415),(321,4990047236500344315688311944708230),(323,11363757331797789548564),(324,99143871148963304418385990),(328,132507057823906),(329,12101501009351378804744),(332,15053020595190753755202),(334,108203546837467422681391177),(336,279807395833728110513388732462),(337,1540298698364862486),(339,227057674985566),(340,15385147558008749203492),(341,4686035996358532849686),(342,1540300897656692758),(346,114860939934234693262360653),(348,59152937974807478921969944492704645156),(350,8892375605099149959344),(352,119998505593084561550655492),(353,8412706204991721275573),(354,633901773785977887723682726069),(355,262467771732989741396790706180),(358,84628017435285879810891796),(359,539068416266718458408634578121970246172713),(360,1639378441399312433),(361,12148088994),(362,128452427041132916653998094),(363,314474553079809162983594713168),(365,79173293711385),(367,16711450676),(369,1085494518219399313),(373,60450460408816211336028227),(381,1117025213370474697),(384,1540282755446136851),(386,16644251744),(398,16107044936),(400,16779034843),(402,16980336855),(403,16644448272),(408,584376917884796147473245946020),(414,70126220762169645747806343),(420,704536),(421,13245334269153927553118),(422,1337631219118637104),(429,4990064567963310287404148496597126),(433,279803768023152502811975254024),(435,16980517026),(440,37480611536681379444654146),(443,4686022494356817502246),(447,1153054010859307213),(448,1396146124611772457),(452,548888),(461,67),(474,222108194734179),(480,881451091072472774498098520085),(482,138555176222744),(488,4649043425170081259545),(489,13208377720165357707305),(490,31133049903827740552118294),(491,89464237222577360865640473),(492,963862685744357416),(493,69520613892972046862065689),(494,9076870068535266394280),(495,15100739608),(497,1860034479557894166),(501,38387896201704658847571993),(504,11437373169107428777991),(512,4685981958111276752969),(514,9076843046386605293731),(517,103367843486942513972305945),(519,61151141169391593414703951042989858833),(523,16980517089),(525,2150158270771006118239077379776518),(526,1387177408666705956),(527,9076838533990616522902),(535,33854018585804027250196524),(536,38388006967749042118557776),(537,14021128846212858257453),(538,277331515939669825596911108140),(539,195720251220004),(540,37480722248663321169739820),(544,262474421489161483201370275844),(545,8892407130847169839230),(549,1153060607593390253),(550,1135039063399366860),(551,9335178533160573436052),(552,1139547611433074869),(553,31133049917346786107006998),(562,136901613830168),(565,16108085454),(566,72846488539945770031890608),(568,14093884496544566976561),(569,15237433991081509568534),(572,99143871148959455724503044),(574,12101519029247312207942),(578,633901471333153050184327495884),(580,8892402627796626940069),(586,11437445226701668032534),(590,1544801748974714930),(592,37783433305411993916276796),(596,990895283725615249),(597,551314261484843848226273820464185927213077),(598,1761304),(601,138554573168781),(603,12618144960200965808201),(614,8560320677882342318244),(615,262470492037476336092465086468),(625,13135072653769861390372),(633,1720444884227989583),(636,9150048979155211853849),(643,1751936540138848260),(644,3481897),(645,1751958533056086060),(646,1787965337157812228),(647,12618036865012607426579),(648,1823994134176776196),(649,1842008532686258180),(650,16912449560),(651,15385147558008749203476),(652,1544804497485127702),(653,8855513638850856059080),(654,3547445),(655,4685896380920652816406),(656,3449141),(657,3514641),(658,948337334248299449736252432392),(659,12987016787982040137801),(660,1112492474403037332),(664,3514649),(665,3547417),(667,3318043),(668,3350811),(671,3350817),(672,51509734935509093791522631834990166022),(675,1117002668414541833),(676,11602029745596728857628841806401344117648094756905),(677,12101424440460393652249),(680,12101528030949210136644),(681,314466089639674506419445637140),(683,3547433),(684,69294386195261537154377452120183062532),(685,14352044320389790793794),(686,1783483730447679532),(687,208915598762076),(688,1819512527466643500),(689,1842030525603495980),(692,14020088513050473963612),(693,17248010364),(696,2150190453584585897409895756611588),(697,14020088513050473570349),(699,3137847),(702,3547447),(703,99136086627477144262221829),(704,4685981949314176983048),(705,4612235513113841639501),(706,3984960646211910934569),(707,15385147569556373078052),(709,3252549),(710,132504641216647),(712,1117003217700716560),(713,2576128491667288936085707345477676),(716,34154847935006555813085201),(717,3481929),(718,3514697),(720,8412706199493357772968),(721,1878068121400131634),(722,14610298737421724516418),(723,314470925933356879279032705049),(724,140750106329253),(725,16624574878776999966588936),(726,900800198816596040),(727,1134987379439861884),(728,38388006967749042118574128),(730,3449175),(732,3514711),(736,13208332681418627137543),(737,80273342496894),(738,8412152194057900466201),(739,131951194325124),(744,3514721),(745,963850593599782998),(747,80273342496822),(749,3416421),(750,3449189),(751,3481957),(752,75264487735104417817083925),(754,3383655),(756,3449191),(757,3481959),(759,1153058410315161769),(761,13577312605488041173069),(762,1035908187637710950),(766,4169450589554852831249),(767,3481969),(768,684627416702812184),(771,13577366650331427348521),(772,1008886589873487968),(773,107605761626495690282967060),(774,13134568224770857803817),(775,51177427936563469212387987540404125700),(776,1085491220154384592),(777,51177427936563469212387987541813526534),(778,136354073264332),(780,1715933587817988144),(781,4612194980714644938793),(786,136905304703072),(787,238047958810646),(793,8855121781692070961176),(794,2150098843603716459575852614696964),(795,136902620020760),(796,136904230830104),(797,76473745677187069842227287),(798,8855419053362740609158),(803,30527590802285351592599560),(811,12987079838376689000521),(813,17181941941),(814,34156139261143708042731537),(821,1711436585125765173),(826,123625283051928447866822660),(828,77380587588826833874288788),(829,17181942010),(830,1396149423549374502),(832,215423631761244696245591810068),(833,15237433991081509568537),(834,4686035996358532849689),(835,136903559741526),(836,1724911646188912676),(838,140753663099042),(839,120957151953041),(840,8449626711987857039533),(841,623997044287571273169042440361),(842,136354543165644),(843,8449626720234194182292),(844,1121523316177797284),(845,10920927384338698674184),(846,1337599329254555670),(847,8707908163813708087502),(848,1540282755445891091),(850,1711436586065436741),(852,138003474841748),(854,4685981958111478079561),(856,616566985794377865346520776836),(858,4169428084752130842678),(864,517249969098023311461261407400700556984364),(869,125908846977171),(870,936861434247258248),(871,540419908405385789073630399235132445892629),(872,14698053772),(873,3800421132487614603289),(874,4686035998007800291353),(875,936845489248239751),(876,76473745681695617339662520),(877,108202661339699891323461673),(878,1031445275376517253),(879,15385147566807593812028),(880,15369576611),(881,127008962322565),(882,1031446924644434117),(883,314474553079800149735885086768),(890,14093884498193834369118),(896,3800421130838347161625),(898,990895281846403185),(901,12101573072442572177416),(903,14647012062339038109700),(904,1085480221950484616),(905,108203546837467422882455593),(907,136349240836228),(908,210015244525659),(909,138555176222792),(912,127555698237603),(915,1612356293946564646),(916,990880988195242097),(924,262469585527588075255755751428),(932,124825391327875845084078121),(938,14647106643980540108804),(944,14093884491596093415511),(950,10920981420936351916049),(952,1855614445700350032),(954,1843363),(963,12618036868861838114889),(964,12618036870511105556559),(965,139105000063164),(966,636376444680434079816404312177),(967,210015244755038),(968,136904230830166),(969,210015244501075),(970,34156213174253781957345348),(971,108313439240333),(972,3383639),(973,12617996332615759765525),(974,1481735960290443286),(975,3383607),(976,3416445),(977,1589839396126556220),(978,37783433354953239219109968),(979,1720444885033427047),(980,1589840493758832662),(981,170427993726998),(982,3383679),(983,3137917),(984,4685936919365754150934),(985,3121521),(986,37783433377478385121067088),(987,141303955292256),(988,15033639008),(989,1121531563320606901),(990,589848),(991,136899398795288),(992,141303955308668),(993,138555176222816),(994,12415467544),(995,115465033918161135642271766),(996,38388006967746293205270608),(997,1062975421308903557),(998,633901471333153050184327233708),(1000,9445872508951536042172),(1001,1153060608666992819),(1002,990895283188695173),(1003,262470492037476332793191841836),(1004,103366442524819),(1005,10920927384338228887560),(1006,120957151879301),(1007,3416373),(1008,1157562003633340440),(1010,16710893622),(1011,1711436584253612092),(1012,8377244302933689243461209767206937),(1013,38388006967750141026107440),(1014,72238003703928905930448944),(1015,37783433377477283730128944),(1016,14020097521898996146268),(1018,936845491127328910),(1019,131957302001805),(1022,1391681012522254396),(1023,37783433282875301464145940),(1024,123615100264526885496700934),(1026,572025879401316412),(1027,3121463),(1028,2531625),(1029,139102650925237),(1030,76171182117838041390874820),(1031,210015244501051),(1032,3449161),(1033,29319919527915765965029384),(1034,4686022485557503213606),(1035,1661854653530554376),(1036,1085494519158710445),(1037,1711498158918287452),(1038,1387141674270367780),(1039,11990861078954968186946),(1040,14610330271413866733609),(1042,170427993727014),(1043,16980091042),(1044,1724931989905834064),(1045,28412966863738020437475350),(1046,136904499298328),(1047,115465624213973144219402310),(1048,10920801280799883444249),(1049,9076838537839242788999),(1050,16710697014),(1051,1612349146651058246),(1052,11275657350),(1054,136900472537128),(1055,11363757328498919055401),(1056,1548450),(1057,140749837828258),(1059,16107348102),(1060,12101573072442572193800),(1061,99136086609449551411879961),(1062,15237506057473788264470),(1065,9076843046387410083975),(1067,1391626030229389320),(1070,26297162171439285639913479),(1071,9335097462319832473764),(1072,12101573059248230899720),(1074,1130534363857469606),(1078,16711139400),(1079,1711436585126035507),(1080,846776246755074196),(1081,1044961022799282309),(1083,1121523316177813670),(1084,14765490323),(1085,990895283725566097),(1086,135804451586196),(1087,16108085447),(1089,1153054008375967906),(1090,16108085457),(1092,1153024871049216145),(1093,16174686370),(1094,11879596177),(1095,14020097521898996146236),(1097,1153022671824634001),(1098,140749837713553),(1100,170982581944414),(1101,1044961022799651021),(1102,12101519016052702519301),(1103,8855401035659521876039),(1104,1603411766250586180),(1105,1720444884228038750),(1106,38388006967749041380261936),(1109,12101573059248096681992),(1110,1022418282630906004),(1111,37783470270965980770877486),(1112,936845489248206983),(1115,210015244755054),(1116,1130533264211607716),(1118,1117010912671965265),(1119,136354408882380),(1120,1612358493171146819),(1121,13208440776058035019846),(1123,119860593524862),(1124,936859235224002693),(1126,792728651904958600),(1127,63477573957288180182837350397078986774),(1128,124809335308436),(1129,13134644792563942072388),(1130,1603340847884836932),(1131,1711436584052031547),(1132,9150521919795161612433),(1133,31133566489232894025179177),(1134,465523892125557326400555437718122614956036),(1135,136900472651816),(1136,11363433067675876753413),(1138,120960709066900),(1139,12101424440460527869977),(1140,14020088513049668231213),(1143,120960709066933),(1144,97314295693328),(1145,1720444884831969359),(1146,981902380337037398),(1147,122408425186410819356295234),(1148,1335320),(1150,16710811672),(1151,136905304703000),(1154,15237573608719084118071),(1155,119688342092277903713206338),(1156,13577366650332836921392),(1158,38388006945224996063772752),(1159,9445633786831981576208),(1160,9335178527112722612397),(1163,990904630581035153),(1164,792713258406576263),(1168,1153058409308160169),(1169,1153058409979633848),(1170,1085497268072390820),(1171,9445854497302611009720),(1172,1121526065091354820),(1175,1135026966690889852),(1176,1121527164602982497),(1177,1153058409308528824),(1178,252559716987521837668862312452),(1180,1477231810236194886),(1181,38387896287284599861264464),(1182,12101573059248096747537),(1183,1855527031841275912),(1184,1603372184301789285),(1185,1603340847884836900),(1186,14093884498193632993367),(1187,9445746397716005118097),(1188,1139532215585407016),(1189,1031445275041407124),(1191,9445818456959444811921),(1193,17181941996),(1196,2924853),(1197,1855516035382657044),(1198,8412679160296561352741),(1199,13577312605487772540976),(1200,1396172513025105961),(1201,215426352508498191853126098952),(1203,1387141674270367764),(1204,120958427021460),(1205,1008926177124515936),(1206,990904630581084305),(1207,1135039063399170237),(1209,1121476580557750358),(1210,1761443),(1213,12617996332616364138518),(1214,31133566520765789206003734),(1215,4686022490505305563183),(1216,11363649242107862130708),(1217,93094114090236391240957972),(1218,130306893258900),(1220,32040076413534073967444034),(1222,15237582618667923464265),(1223,1396163716932083737),(1224,10920801280799883427865),(1226,1139531662876639377),(1227,77380587552798587014054061),(1228,13577312601638340788271),(1231,9076879075734521135270),(1232,1117016417277452433),(1233,136349106315289),(1234,9445849982156702089420),(1235,1153060608197492898),(1238,120958896758932),(1239,314470925933311839435676106760),(1242,3023159),(1248,8117454704924431646864),(1249,95118829977747),(1250,3457034751261902909926668778704163414525231110),(1254,9150575965740274655380),(1256,810742502202318983),(1258,1860118046267359326),(1260,15348082927576656674823),(1262,38387564200847577012674601),(1264,136902620217416),(1267,16644644960),(1268,136904499298400),(1269,136900472733736),(1272,1459221261091119108),(1276,1130524462682316933),(1277,139104932913321),(1279,1387141674538803220),(1280,1022608598670229528097451335705),(1281,140754200354985),(1282,1860034478551244825),(1284,136904230830152),(1285,1153060607593218210)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721135,get4 s2721135 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721135 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138c127885d0161 0x2ac0e7839b006e 0x16ec34080af015a 0x16c09581f70bc6) (w 0x121418182da806f 0xdd41c288c70886 0x1d4410d8785006e 0xd4423282790e82)) (q (w 0xfbc49187bb068e 0x280c36481a50efe 0x1cbc3bb8035096a 0x94c34c875d06aa) (w 0x1a743ed4037804a 0x86410b80ad0c6a 0x4ac028861b0d02 0x109410e8279039e))) (q (q (w 0x1ddc1cd84ff0efe 0x86c3c2805b01aa 0xd5439780350d92 0x9412986990eba) (w 0x1d4401b83470e82 0x2c61ac867306a2 0x210422681db030d 0x193c13b81c5070a)) (q (w 0x19cc27b86ab021e 0xd443a880b106b2 0x94c34c803709fe 0x1fa43b84037804a) (w 0x2c601a84b50126 0x6962fd85590bf1 0x4820ebc97b11b9 0x176c3d084330cd6)))) (q (q (q (w 0x11dc0d381d70b66 0x109402881a508fe 0xe14042810483ef 0x364136833e84a7) (w 0xdac26384a084ef 0x48c34484ec85b7 0xedc49883c708aa 0x131421184250cca)) (q (w 0x20141c98035039e 0x117423b42ed8726 0x11ea181c2f3006e 0x1f5c29f845f0362) (w 0x18b42ff83030532 0x1e941b5836d0f1e 0x13141c986690736 0x17220d8c2f3006e))) (q (q (w 0x19941d5893113aa 0x85c0d8842509ae 0x13141c982ed0432 0xb4a176c2f3006e) (w 0xbb433043038ca6 0xd5432f83f7068e 0x19c43f083510cc6 0x198418182790096)) (q (w 0x1b02176c3471242 0x1e4c10343038ae6 0xec418186170f5a 0x115422f845d0126) (w 0x1e941b5836d05ae 0xd40e7839b05e6 0x24e2128393098a 0x81e104835905d9))))) (q (q (q (q (w 0x52a176c3510c71 0x7840a5c39b0432 0x110e1c9890c8843 0x24a412d851b1161) (w 0x1fac21181ab0c66 0x11541d2839305ae 0xcd4498835b10a6 0x12d41f483b7050a)) (q (w 0xd6432a82f308de 0x113601b82ed040e 0x402232c4b50c75 0xcbc19480a71082) (w 0x19b43dd86b10656 0x1c2328671089a 0xedc1f4893106b6 0xd643298207096a))) (q (q (w 0xca61768335050a 0x20444c1801901b5 0x155c28e85db0b6a 0x6631886290c56) (w 0xbb41c9878f0ce1 0x15f41f840db86b2 0xe4c06d86310032 0x73c142821b05da)) (q (w 0xca43328279006a 0x13fc49182070caa 0xda00cc03706b2 0x6433680938126) (w 0x86c33882ed0cd2 0xca43328279050a 0x6c200cc20706b2 0x109430d82170432)))) (q (q (q (w 0x9e400c83ef0cda 0x86c338865505da 0xca43328207050a 0x87c2d0401986b2) (w 0x110c01b40db86d2 0x19b4179842501b6 0x86c3388019007a 0xd6410383290cca)) (q (w 0x1efc47e82ed050a 0x30413c401986b2 0x11a4067827e8183 0x4c007863c81b7) (w 0x9e425e865a8363 0x16aa103c279023e 0xf7443f83e102a6 0x46c16986b900b6))) (q (q (w 0xf425a871f01aa 0x48c1aa80350032 0x7bc25781cd043a 0x9e410180c7043e) (w 0x190c17b865c84ff 0x1ae43a18889084a 0x9fc1fb83e90976 0xf43a5811b0032)) (q (w 0x47c3e183550e3e 0x80c10f821d0246 0x264213fc79104f2 0xd4413f4127824e) (w 0x131429284ee84ff 0xdc1a3814f0e76 0x24cc49884f708aa 0x640b6804300b6)))))) (q (q (q (q (q (w 0x9e401e820304fe 0x46c169404391be 0x9e4021803d807a 0xf601e82788087) (w 0x53c169c3930555 0x35413c8465006e 0xf413f80e50086 0x87201ec0350032)) (q (w 0xf425d821f0b52 0x1e9201ec2790406 0x10e1c6836b098e 0xe44132879d0525) (w 0x49e4748126829f 0x243a063c0c704f1 0xfd425d84bf021e 0x6401e827f04f2))) (q (q (w 0xca636a8036843b 0x5c401a801904fe 0x874232427f807a 0x6407281710e36) (w 0x5c201ec27f007a 0x39401e81dd008a 0x54c089421d8032 0x166c3ed884b0cf6)) (q (w 0x159c2b687ad0a12 0x73c39d85e11302 0x13dc01a873309aa 0x1144fd86b700b6) (w 0x874072803d03ba 0x11434583670032 0x64072803d03ba 0x3940ee80450d0e)))) (q (q (q (w 0x44e01b803d0032 0x21dc0bc89d11071 0x111c27082dd1266 0xe0c494869911ea) (w 0x1cc4498832b06e6 0xf40ee804506a2 0x5e6089801901ca 0xedc00386e30505)) (q (w 0xedc4cb8186843b 0x774022868b07d2 0x13dc00c80e5007a 0x3b2089c1790226) (w 0x44a0bcc57b0a62 0x39c0fd4113868e 0x1f7c3cf898104ff 0x73c3ed854f0a9a))) (q (q (w 0x93c2d2428380b6 0x13cc2bf854b0a1a 0x15b43d6859b0e32 0x33407389810ace) (w 0xb7617981cf0736 0x13c1b9c8571301 0xac423f404f815e 0x10840fd42b18c1a)) (q (w 0xe0e0e7857d0a3a 0x9a1fac4ff0d19 0x5041e384bd0902 0xdce02d83728843) (w 0x5640a582dd015a 0x10bc10b84dc85bb 0x23cc2778127074e 0x1eb428486230f1e))))) (q (q (q (q (w 0x159c2b6851d02aa 0x13140e789810506 0x1eb438c80f2824f 0x10742b385210426) (w 0x3ce26281cf042e 0x23cc2778433085d 0x1eb42ef86230702 0x159c2b6851d0f3e)) (q (w 0x84e262864702de 0x15743ed813d0701 0x3cc10982190296 0xa0a079c12b0a6a) (w 0x2bc079850d02b2 0x3ce02d8127015a 0x21042e9832b10f1 0x267c14d81670d26))) (q (q (w 0x17bc27f842108d6 0xedc3458113096a 0xd44398893107d2 0x5a406d4127868e) (w 0x7743588841065e 0xd6c003868b007a 0x1cc449883e9024e 0xedc1a3835506a2)) (q (w 0x22340f540db896a 0xd6c00380db033a 0x12d40878641024e 0x44c01e81dd0032) (w 0xfa41db868b06aa 0xd1c1a887311262 0x82407986b6800f 0xf3c237803707ea)))) (q (q (q (w 0x1cfc01a803d0736 0x1cc439b868b0226 0xd5438e801906a2 0x36e1a380070e66) (w 0xda426c88071049 0xa0c35b8a030f1a 0xd401e84c5084a 0x1cec089873f006e)) (q (w 0x1c74003873301b6 0x1cc4087864106aa 0x3ce1a3801906a2 0xcb412589c302a1) (w 0x1e3419e817f02fa 0x82450181c5133e 0xf40ee84b507ee 0x190400380db0e76))) (q (q (w 0x641a88731021e 0x49e0798153068e 0x49c35b82dd0c35 0x14439b81cf01e6) (w 0x1ccc089873f084a 0x36c39d8035000e 0x641a88731007a 0xdc1aa83470e3a)) (q (w 0x11fc0d38560800f 0x17fc097866b08ee 0x15d42bc87df0f42 0xb5c01b4051884a) (w 0x267a06dc007082a 0x3ce25a83b707d2 0xb0418d80f50149 0x14dc340812901f6))))))) (q (q (q (q (q (q (w 0xe6c2ae85610d9e 0x1e7c0fd81550f32 0x1d1a052c1cf01aa 0x9944c440f586a2) (w 0x95c23c83190e16 0x141c1da8589120a 0x137421580ad0a22 0x132433589670252)) (q (w 0xfc40528217083a 0x1e843cf859b107e 0x14b4295852f0fbe 0x3ee02d81cf0736) (w 0xdac385855b04e9 0xed424e4127829e 0xc643f385110676 0x16f423c836f04da))) (q (q (w 0x5d2097c4dd0b12 0x9b40ac88e708ea 0x10ac093812f0a0e 0x15342ca866b09ba) (w 0x85c2648a050c2e 0x35402d81cf0736 0x3ec16680af015a 0x14341368478824f)) (q (w 0x16540ba88210b16 0xe6c05286350a9a 0x20244c8412f80b6 0x4f60da8125107e) (w 0xb3405780ad025d 0x73c09e80fb024e 0x2c41d387b481f7 0x3d4003801905e6)))) (q (q (q (w 0x10543a983b707d2 0xf3c07d84130832 0xf40038019006a 0x1c194803481f7) (w 0x4be4f481278032 0x29c05b819f030d 0x267c0b385c70646 0x77425a8209004e)) (q (w 0xedc08d8113007a 0x49c09789eb07d2 0x12aa013c46f01f6 0x24f40768051049e) (w 0x1e34321805705ee 0x14c42dc87f106d2 0x15e42bd87a10b36 0x267c0a981fb0aea))) (q (q (w 0x12d43a38a03006e 0x35401e81cf0736 0x64003846f006a 0x36c0494051804e) (w 0x1094003803d05e6 0x15c1a8805080af 0xf640584051804e 0x1441a886b905e6)) (q (w 0x109400383350032 0xdb40fb4051804e 0x29e2be898e8127 0x2c621283bb0bc6) (w 0x164c2ff86310421 0x263c15585790afa 0x3541cd8219042e 0x188a06dc4c50e8e))))) (q (q (q (q (w 0x93c06d888f014e 0xf401a80370162 0xec42128019000e 0x9c02b835100a2) (w 0xe4c04987a480a3 0x10941798043098a 0xd4435c810f006e 0xe6c02883f70d7e)) (q (w 0x1c01e803501aa 0x157a021c0270032 0x17ec30f823906de 0xa5c21b85db0bbe) (w 0x143431a85bf052a 0xdcc10b8159015a 0x186c141813d009e 0xe6c01380430256))) (q (q (w 0x6400380d5039e 0x9e01e846f006a 0x9c1aa812713c1 0x7ec0cc8578804f) (w 0x73c02d80f302a6 0x11bc01a80d5007a 0x1c1aa872d0032 0x10e08980270f86)) (q (w 0x19341b481670e51 0x172408781ed133e 0x10c36380371402 0xd425a83b707d2) (w 0x64003846f0236 0x9c39687c305e6 0x1e32021c11306aa 0x43c0f6864d06d2)))) (q (q (q (w 0xdc50085c91406 0x64237803507ee 0xd5439687c305e6 0x1460038113004e) (w 0x176402bc519047d 0x46440782ce8127 0x143404987990f5a 0xe4c0d2828302b2)) (q (w 0x13c3b9839b006e 0xdcc056805b029e 0x1c06a80510d8e 0x1cb43e180430eb6) (w 0x73c0898355004e 0x9e00c803d006a 0x94c03e810d125d 0x72c4208169030e))) (q (q (w 0x154c055810f0c9a 0xdc27f8a030d8e 0x1f0c353872d0efa 0x6400383550226) (w 0x136a021c027006a 0xd2027c2190322 0x10c00380190daa 0x73c41f80a480a3)) (q (w 0x1d0c14889248127 0x73c0f0816f0246 0xd54202803d006a 0x1ae40038335096a) (w 0x29601b805100ee 0x94c4b5846907b9 0xa0c3a183b7030e 0x1ae410a814b02d2)))))) (q (q (q (q (q (w 0x29405780ad0156 0x15ec3ef853101da 0xd5425a84050aea 0x1dc35c805b066a) (w 0x10c07a835101aa 0xd400c803d000e 0xf44c7803700a2 0x18940038019006a)) (q (w 0x1e01b8051004e 0x9c00383ef0c49 0x1444f0803700a2 0x9e2003c03706aa) (w 0x4cc1634019840a 0x57c49d88d50cd6 0x176c22b84251286 0x18a43d084c50ae6))) (q (q (w 0x87c13c40278dea 0xde1018278806b 0x1b1c142821b11bd 0xf6237818f0772) (w 0x123c24382d91291 0xfec0f4843b1116 0x19dc363803d0d76 0x1b5446f403d89fe)) (q (w 0x1ae43e286c90d5e 0xd4433b83f5007a 0x10e41486f4807b 0x1af441e86ad11bd) (w 0x1b0c1a886b9000e 0x10ac144403d807a 0xf43644051884a 0x1de0e586cc807b)))) (q (q (q (w 0x5a43688223010d 0x1b4407440a5853e 0x1ec47286dd04ba 0x76413c40b18272) (w 0x3a6100827881b7 0x7043fa81090d1d 0x8a413c40f3830e 0x3ee09b827881eb)) (q (w 0x9e2084c1f104f1 0x7cc13c411383de 0x4be0fa8278824f 0x9e2061c0c304f1) (w 0x7fc13c40b5816a 0x4e609f8278826f 0x9e209ec14504f1 0x774106413f828e))) (q (q (w 0x51e0ee8148828b 0x9e20a4c8ad04f1 0xb1413c40a98152 0x5464778278829f) (w 0x9e20afc2c304f1 0x243c13c417f9126 0x6664b482788323 0x9e20cec65b04f1)) (q (w 0x14a413c419f8fb2 0x47e08f8278834b 0x9e2022c1dd0089 0x1f2c13c41a78662) (w 0x3260648278836b 0x9e2025c1dd0095 0x1a4413c41c190e2 0x776405827883b3))))) (q (q (q (q (w 0x9e20f4c4cd04f1 0x2fc13c41438286 0x2e605c8278817f 0x9e20f5c81904f1) (w 0x46c44641ef88a2 0x9a428841f18396 0x22bc23a8561051e 0x7ce26e84df0992)) (q (w 0x7d61ba83850361 0x234409184bf0791 0x73c4b381e10156 0x16144d3873283ef) (w 0x1a2c1c384eb0846 0x82435b86eb006e 0x89c27b80070e6a 0x159c3cf882483ff))) (q (q (w 0x1bac0ad80370403 0x1c39a82090d6e 0x81614883cc8407 0x73c10180e703c9) (w 0x1532106c0370dd6 0x25741eb841d0076 0x73c41f815b0e66 0x1a2c08b403b8d6e)) (q (w 0xec39d83fb09fe 0x1bac0ff873f0406 0x63c01b80070e6a 0xda40fb403b8412) (w 0x77c0d7824d03e6 0x166c03981750e16 0x15d42bc87a10a12 0x20fc0ad87030e6e)))) (q (q (q (w 0x16c0038735039e 0x56c13f80ad015e 0x73c0ff873f0406 0x1cd401d86eb006e) (w 0x1ce10486b7000e 0x1574418845b0699 0x5e40fd41df9042 0x4a40ef870f02f3)) (q (w 0x1cc4b381e5042e 0xd4402d873105e6 0x56c381873702e2 0x80c41f80070e6a) (w 0x7fc39f86eb039e 0xec01b82090d6e 0x1ce05788e08077 0x83411d803b0e65))) (q (q (w 0x1bac01b80070e6a 0x25720efc2090d6e 0xdc10481df0076 0x77e0a483c88077) (w 0x1e6423988cf067d 0xc9c46641f38f5a 0x82c33041f78c96 0x1c39e403b8076)) (q (w 0x209c44141fb8e6a 0x17ac39341ff89f6 0x23f2101c57906ee 0xd22105c73d01ca) (w 0x23f439e420d81ca 0x56c10189608427 0x12641e9860e8407 0x79c0f181250252)))))))) (q (q (q (q (q (q (q (w 0x8a60d78998843f 0x61c21f813d0799 0x92e370825907fa 0xff412c86e10409) (w 0x72c0348146840b 0xbec087864b00de 0x26c32540698c2a 0x12240cd82e1021e)) (q (w 0xbec30a8069032a 0x92c1028375070a 0xa143de834f0e9a 0x2362034c3fd06aa) (w 0xc8c46c406f816e 0xc3c0e5806f1296 0xa143de810f0c96 0x1a41a783550e9a))) (q (q (w 0x1e643d687c680d3 0x26e0fb818680df 0x192c370808b00c2 0xd5c33789e7021e) (w 0xbf444688d8816f 0x1b8405b8728832b 0x43c32580690ef6 0x2de1ab866f13ce)) (q (w 0x1b8405b819503e9 0x279c087864b00d2 0x61a05bc3570cde 0xbf404781f10fea) (w 0x192c05b86cb03ea 0x1a437089e7021e 0xce205bc3570cde 0x9c43cc85e5106e)))) (q (q (q (w 0x49a0cac39108b2 0xe1448b4205827a 0xf601e86c48497 0x130c24888a109d1) (w 0x9661cf894684a7 0xb944d08547135d 0x1d941b389a50ef6 0x1cf43c180d5008a)) (q (w 0xa6c1a7872b0d46 0x13f41bd8353054a 0xd4c1ef83510686 0x105c08d818684bb) (w 0x9a627e837b0896 0x6c4268882709cd 0x13f41bd825d04d2 0x67208dc4170236))) (q (q (w 0x95208dc11b09fa 0xef400e84270a26 0xd2c461401d877e 0x1eb40d4882484ab) (w 0x31405841a98f3e 0x87c2b885c08163 0x12640e881d30252 0x5920e8c1e303ce)) (q (w 0x59601d84f70d16 0x4ba0c0c1810079 0x12bc089412f806a 0x4e609c803c843f) (w 0x2fa12ec0db0211 0x3a408f40bf81ea 0xf9424183e084d3 0xe4020803f0eca))))) (q (q (q (q (w 0x1c5c3ac84f101de 0x61c05f813d01ba 0x1a8c0cf85a90a0a 0x87c0d281c101ca) (w 0x8341c983a501d2 0x1e0c1348781098a 0xd41a983590e9a 0x18e031803c8073)) (q (w 0x1d4201cc0c10071 0x56c40a40bf8a02 0xe4c060c4c5039e 0x67e22b820281d3) (w 0x1e9a0d2c1c30345 0x11dc2fc81c18f5a 0x70e22b82f3084a 0x80e215836d0861))) (q (q (w 0x13a2106c8990f55 0x1dd4122421f9172 0x9d61a8871684d3 0x91213cc18f0e2d) (w 0x1c5a13fc5d312ea 0x23e4122428986b2 0x9141aa86a28523 0x17d4369867e852b)) (q (w 0xa4413f8245000e 0x9fe14a85ad0e2e 0xaf40e4810f0029 0x171c203829104c2) (w 0x1a8c003827f007a 0xd541348609048a 0x1c8200ac2450d46 0xfec12282618412)))) (q (q (q (w 0x25ca134c5c7002a 0x9a401e85d70da6 0x16b400388f90bea 0x1c5c00a82450dc2) (w 0x1c5c2038260802b 0x86c12042458b8e 0x9e400a80df050a 0x562d78245048e)) (q (w 0x16bc00a83670b8d 0x37e204803c802b 0x11210dc0070ed1 0xa6c026404581ca) (w 0x1de1868076809b 0x133a120c4130869 0x109c158423d847a 0x986203803c848b))) (q (q (w 0xf20dec1bd0079 0x3ec01e41bf837e 0x7160e2803c81f7 0xf20e3c1c70079) (w 0xffc01e42698806 0x9fe1f6803c84f3 0xf2148c3f30079 0x82401e429587f2)) (q (w 0x4de09b803c8413 0xf20e4c1c90079 0x1ac01e406d80da 0x19e033803c80d7) (w 0xf202fc05f0079 0x4ec01e416782ce 0x5060a0803c8277 0xf200cc0190079)))))) (q (q (q (q (q (w 0x5b40a6403d82fa 0x51e0b68146829b 0x104203ac16d00e9 0x5b4206417d82da) (w 0x1c60b68070852f 0x103a0a2c16d0289 0x4e41e4416d88de 0x180420585d68563)) (q (w 0x1c2fa826b0512 0x1e3a123c247031e 0xe4c12385b90c5e 0x560bd85d3002a) (w 0x13fc13082090981 0x1c5c00a85c282f7 0x79200ac2750c12 0x6e05780ed0036))) (q (q (w 0x91e00383590ccd 0x1e0213ac4fb0fa1 0xa261b483870b0e 0x56405080010a19) (w 0x19f41078719120e 0x10a422e8183101e 0x11fc4af82450702 0x24243c086790ad6)) (q (w 0xa240828079012a 0x148c30289810156 0x1f7c2ed879f0f5a 0x15342aa8557042a) (w 0x6dc34d86470a9e 0x73c38a876f08de 0x4ac1dc82f500b2 0x18bc2f6882e8003)))) (q (q (q (w 0x3c005801480f3 0x71404f400b8026 0x14c407680490a8e 0x73c06a81e50ade) (w 0x140c13c848e801f 0xa743c14013838e 0x2860e786f8812b 0x21820acc6a3030d)) (q (w 0x60e395864b0a8e 0x2161a8808502b1 0x252107c44902b1 0x112409d83cb0762) (w 0x60c2ca85e502b2 0x256395876504d6 0x4e184843d0025 0x96c1bc80850591))) (q (q (w 0x2144d08094810b 0x1cf41a9866f053e 0x1dec1a7825b0686 0xd4410783510026) (w 0x21644686d68027 0xd4c33784f90025 0x1cf43b2834f0e56 0x258a009c3510686)) (q (w 0xf842c7826304ae 0x92401981670a26 0xccc25183170646 0x2ac07580af015a) (w 0x1c5439e86a3001e 0x48c0a086f90e56 0xac41e484450966 0xa6c13f869f1136))))) (q (q (q (q (w 0x13412d83b9055e 0xc2007c3b7053e 0x24a018c075018a 0x153c2a687df083a) (w 0xf2c0db812302ee 0xa7c4d082bf0c96 0x51a019c05b0ede 0xf2c164819b0052)) (q (w 0x874016887c80eb 0xc204ac3c3028e 0xd3c1a983790fba 0xc625983510d46) (w 0x6dc17b84c50fdd 0x854042864b0f06 0xccc08283230492 0x108c3c0877b0d46))) (q (q (w 0xa1c04941478966 0xb34296852b0fbe 0x25401881470156 0x1be401980750892) (w 0x1dbc14d80450f02 0x1343bd83b70e7a 0xd0c009800f053e 0xd3c395837904b6)) (q (w 0x3e1a883530cde 0xd4400781d902b1 0x3e12d8013076e 0x792009c0c7025d) (w 0x21ca018c0ad03a6 0xce13f83b70282 0x27fa022c06d01dd 0x200414c4075842e)))) (q (q (q (w 0x2560fe842b083a 0x9ca097c05f1231 0x88427241418726 0x1d9c36986fa828f) (w 0xc6403988dc82b3 0xf1a0c1c7870936 0x74e223813b8276 0x18e031806b0029)) (q (w 0x64a022c0ab0089 0x2340d8406b831a 0x23636b809d00fe 0x520c6c08f0015) (w 0x260088009001a 0x25c0d182bf0625 0x198a006c07d013e 0x6fc04f40118f72))) (q (q (w 0x38c023409780fa 0x11e140816700be 0x30e06187d5024d 0x76a071c0f50409) (w 0x3d6110813d088e 0x6920b3c0390cb1 0x73c41f419380fa 0x69601c86648347)) (q (w 0x171a0d8c21711ad 0x1b720ecc05f00ce 0x33c47241db818a 0x1c440c6809c840b) (w 0x636036809d8392 0x726004800303fd 0x83e22f81af12bd 0xb9417a818d0c95))))))) (q (q (q (q (q (q (w 0x164404e864a831b 0x13430a409d85f6 0xe8c37240998132 0x54016800c843b) (w 0x40c09780f703b2 0x1f40df822d132a 0xba40fe400d8012 0xb622b85b10fd6)) (q (w 0x212a081c15b0401 0x9a0dfc0790b3a 0x24414740278386 0xba413382d50372) (w 0xb428587d70aca 0x18ac408862d08ae 0x62c30c402d8dea 0xb2048c42d0ae6))) (q (q (w 0x18c428e809100ea 0xb626284570dea 0x62e133826f0835 0x282a0dcc00906cd) (w 0xd1c0a2800906d2 0x80613e801483b3 0x1d94020803f10c9 0x277444281f71222)) (q (w 0x1c1404580f3030e 0xda41d3810f0c96 0x2437c82270ef6 0x22fc085896c845b) (w 0x192c25c87051066 0x1424389876d0eca 0xc7c2b3856d0bca 0x1d64095877b044e)))) (q (q (q (w 0x94c238860c8493 0x165c2ca85db0f5a 0x1cac02d870b06c6 0x2ac4728345049a) (w 0x1d6409582491302 0x89c37c81cf045a 0x1dec337874d06d2 0x7661a381d909f6)) (q (w 0x4ba116c009134d 0x211c087864b064e 0x89c3fb8369020a 0xda411681b912a6) (w 0x211c36e8014845b 0x2400681868493 0x1d341b4800d9346 0x1d3411684fb068a))) (q (q (w 0x1e0c1a3866f03b2 0x25c0c341d9868e 0xbe4395864b0b22 0x25e00482e505e6) (w 0x924116c84110f1 0x2418f84b91066 0x94e15385c88493 0x95e262897f0059)) (q (w 0xe8c1d088470409 0x472102c249008e 0x1bd412b862b1022 0x1cac17982050eca) (w 0x43c3258369016e 0x1dbc38a836d06d6 0x22f43bd411d8ef6 0x240238728840b))))) (q (q (q (q (w 0x92401387648493 0x43c325811d0eb2 0x1be43bd876f06d2 0x8b2013c781074e) (w 0x2254325411d8012 0x19bc116c145021e 0x17a40e842498012 0x62c26b842d0a3a)) (q (w 0x6fc49d86310c56 0x13141b5836d0dea 0x92401341bf85e6 0x1d3433781d90a0a) (w 0x2040c34027868e 0x1f72040c0091082 0x17c04d42498012 0x92408e80150116))) (q (q (w 0x17e004810f0c96 0x1d32045c2230951 0x20ca02fc36900be 0x2641d0809b8972) (w 0x1fc0424257863e 0x268c03fc009061a 0x1d9406086f8810b 0x47400a40c184ae)) (q (w 0x3060ed80c104c7 0x2408787dd0c95 0x1d9402a86f883b7 0xc7c0ed80150136) (w 0xe9c060875908de 0x2104082405586d2 0x20e00480c50106 0x22fc04180850029)))) (q (q (q (w 0x1e04013805f00aa 0xda43a6866f03b2 0x9e1b4811d068e 0x12602480770a8d) (w 0x9e1a380270f05 0x9a02ac11b0df1 0x39425640278686 0x32013c02700bf)) (q (w 0x19bc3a68387068a 0x1e9c3d781b0801b 0x10b41c783950fae 0x81410184310086) (w 0x25fc38a876f004e 0x1de3b284c50ef6 0x7da041c24904c5 0xd040c380e100ce))) (q (q (w 0x7d445f827b011e 0x192c0238083070a 0x43c004831f0972 0x343c080770cde) (w 0x3637c87830e9a 0x2a023c7fd12cd 0x20a033c38506ea 0x20a03bc38500fe)) (q (w 0x434097800b06ea 0x192c03b818700fa 0x3400481c7021e 0x1572006c66f0e9a) (w 0x1d9203bc2170432 0x22c085809b033e 0x1c1437c8009030e 0x89c1c3810f0c96)))))) (q (q (q (q (q (w 0x3418f874d0cde 0x1fc282822c80ff 0x1d343bd800d0f06 0x1be203fc0090cde) (w 0x3344e240838f56 0x1be404181cf01a2 0x20e33787150ede 0x131401380470df1)) (q (w 0x48c0c940858f06 0x1be40e781e5030e 0x1e8426c84230012 0x1e0c26280270fbe) (w 0x13ba060c085042a 0x20c1c08103085e 0x172c31486570df2 0x85c10c80c10aea))) (q (q (w 0x1314087864b010a 0x6e43c0846f0f06 0x1d34006807f0e56 0x20e1a280270cde) (w 0x95c058837504c5 0x5d2042c2e30132 0x1e8428481b10376 0x12544bf85750af2)) (q (w 0x13140e7823302b6 0x18d431181b08133 0x1d6409582830706 0x8cc04c8765010a) (w 0x1c543b78027039e 0x1314395805b08de 0x192c3c183670f02 0x43c07386f90012)))) (q (q (q (w 0x1d341a280ad015e 0x1fc006866f0106 0x240c3400d8686 0x1fe0048842804f) (w 0x2222041c0091081 0x244ca40858012 0x2b600481968133 0x1a32058c009022d)) (q (w 0x2407940c18012 0x33600483f4818b 0x7fa068c00902fd 0x17c00640098012) (w 0x56c40b895e801b 0x26d4107405f88ae 0x6dc02f40f38702 0x19438b410380b2))) (q (q (w 0x85c0fe405d80ba 0x1fc0de802680cb 0x6bc0ab881680ff 0xf4c3eb410b8452) (w 0x361a3800c822f 0x494460851d03a1 0x13743ff85e70c46 0x60208dc4c50a2e)) (q (w 0xd7208ec03d02d6 0x55e006812f874a 0xe642ca89391311 0x9ac200884d06be) (w 0x1dbc38a876508ae 0x3439e80d50e56 0x9c4c2813a82d7 0x9fc007880d065e))))) (q (q (q (q (w 0x9a09dc055076e 0x185418a80f90116 0xf0436f408b934a 0x22ac2cc85970bb6) (w 0x354395864b0a8e 0x3e6212800d0e7a 0x5d64c483970555 0x1cf406a80f9056e)) (q (w 0x160438a876f001a 0x34395873d0a8e 0xebc185808a81f3 0x1cf412c86850716) (w 0x22e00680550f02 0x3e404583ad0189 0xda40b5813b0eb2 0x55c3a680550f02))) (q (q (w 0x1be4337877b0f06 0x1d94356874c8117 0x3439e804b00aa 0x1e843358092818b) (w 0x167c2cb85950a3a 0xaec15b82b30a96 0x16c2c080d502ea 0x1cf43bd87830df2)) (q (w 0x55c38a876f001a 0x1dec3c180c50f02 0x22e337872b0116 0xe4c1b5836d0a91) (w 0xadc3ca40f9898a 0x4561b881150576 0x1d8431480a10b45 0x1cf43c184cb06c2)))) (q (q (q (w 0x452050c3b3001a 0xecc22b876f0e2a 0x124c2dc8788822b 0xe4c138825500f2) (w 0x1e4050811480f3 0x1e0c3c080550e9a 0x2dc3ac800d0e7a 0x1cf43c0804b0eca)) (q (w 0x1a1437c40a1801a 0x1e0c006873d0726 0x1d404887d6822b 0x24618186230a3a) (w 0x5ae4c78577116d 0x22c050811513cd 0x228a045c66f0ef6 0x1543a680a18726))) (q (q (w 0x25c0f641158f02 0x1d3408a862f0ba2 0x5da04bc78100aa 0x250c0f6801d05a2) (w 0x176c2e8815d0062 0x18a431785570a3a 0x25c09580a10c62 0x1dbc38a855b0be2)) (q (w 0x2dc3ac80790766 0x1e0402a874d0e56 0x17ca00ec00d0e7a 0x236203cc2f1046e) (w 0xe1c172887903e2 0x174432581ed044e 0x1dec3b0862f021e 0x1e400e80550e9a))))))))) (q (q (q (q (q (q (q (q (w 0x1cac1c980b70eb2 0x19bc02a80c50e9a 0x12c3b284570116 0x1dec006873d0f02) (w 0x263c37c401d8f06 0x188c2be800d0e7a 0x19bc3c184c509ba 0x1be203cc08b003a)) (q (w 0x117c006873d02d6 0x1c542c9877b0f06 0x343c1873d0ede 0x1cf41f586f8812f) (w 0x25c0068783098a 0x164c22f816a812f 0x25a050c219042e 0x743378219042e))) (q (q (w 0xdf409d409780f2 0x24c37c40c58eca 0x185c10b876f018a 0x8c43a686230a3a) (w 0x10ac26c86210ba2 0x1cac3bd8783098a 0x22c337800d0e7a 0x18340904093803a)) (q (w 0x93c4528211127a 0x17742ff80930eb2 0x187430f87ad1022 0x10ac17784d90c2e) (w 0x1dec045876f012e 0x19bc3958783098a 0x7403c8219042e 0x1cf450089e680f3)))) (q (q (q (w 0x24e33786f9001a 0x2dc3ac85690c2e 0x186c14a8783098a 0x1e3a04bc0b70eb2) (w 0x1eb404b86f90142 0x2dc3ac85690c2e 0x1cf4337876f0e2a 0x22c3c184c5001a)) (q (w 0x25e3b2801d0ef6 0x24e14a80930f05 0x1dec21584d90c2e 0x740458783098a) (w 0x2dc3ac877b0c36 0x276428640c5803a 0xc441080af092e 0x4ac122860b077a))) (q (q (w 0x1d6406282170126 0x19bc3b78715016e 0x1e843b2800d0e7a 0x177430b86230a3a) (w 0x136430f85ff0c3a 0x1dec03c80970856 0x22c00e8783098a 0x13740e086168063)) (q (w 0xbbc2184079898a 0x13144bf80a103fa 0x1be410b8399072e 0x1c54395840100f2) (w 0x19bc006873d0ede 0x160c011823c80f3 0xecc3e488d31286 0x1dbc05b8759084a))))) (q (q (q (q (w 0x1bd41cc8285098a 0x185c30e87ad0bba 0x1d62049c00d0e7a 0x24c04bc7f1016e) (w 0x22c00e803100f2 0x25a049c77b0f06 0x24c3b086290f42 0x3439e803100f2)) (q (w 0x1dec3c1801d0116 0x16e400d81d6803b 0x15d42bd87df0a62 0x3540e7836d131e) (w 0x1e605385d48063 0x34045c05506b9 0x3b41f1852a8127 0xa6c17f89a4812f))) (q (q (w 0x18441c5820c814f 0xc82062c4c5003a 0x185405286d113f2 0x2ac06283090d2a) (w 0x19bc1358547012e 0x29c006873d0e56 0x45600e850306fa 0xdf408a83110189)) (q (w 0x743c187810eca 0x24c0ab874d0df2 0x12434a894e8127 0x13c0b140498a8e) (w 0x1f7c3d081a900ea 0x3b4136852d0a56 0xdf4024809702f2 0x140c395873d0ede)))) (q (q (q (w 0x19bc37c81cf001a 0x1e041e7801d098a 0x126006873d0096 0x13e00e81450181) (w 0xdfc4a780a50c29 0x1d6281837d014e 0x20c24781a10209 0x1a541ce804d0612)) (q (w 0x2ac1be808100ea 0x140c006873d0096 0x13600e8291038e 0x13c02680490f05) (w 0x55c3a6801d0a06 0x35437c40498126 0x3439e866f0092 0xa94087809c8093))) (q (q (w 0x11b2026c66f003a 0x1644187809f0342 0x19bc026810f0c96 0x6e403481c701be) (w 0x1d62026c049003a 0x74034804d0476 0x19bc37c80d50092 0x279c3b2800d0e7a)) (q (w 0x1b543c1401d8092 0x19bc02586f90f02 0x744f3800d0e7a 0x72c46c401d8092) (w 0x126087864b061e 0x9fc1db885f004d 0x1d64099823e8097 0x1cf43b781230096)))))) (q (q (q (q (q (w 0x1e0a025c77b001a 0x7cc4ad404d8726 0xae2027c1cf04fe 0x203c22f84970096) (w 0x1bc2ef82ad0676 0x159c2b687990f5a 0x1c54027875903c6 0x1dec3c186ad0eca)) (q (w 0x3439e8265039e 0x89c4e0404b8e56 0x1b41b483230666 0x1724077823100c6) (w 0xedc0f980dd03a6 0x1e0400e827f0066 0x3439e86ad0eca 0x256440e404f8156))) (q (q (w 0x24d40b181330262 0x203c22f82a1092e 0x11cc156833b0602 0x1be3cc87ad00de) (w 0x17640f0801f00ad 0x13c3ac806f0ace 0x1c54132826d0096 0x1ab43c0804d0ede)) (q (w 0x1dec006873d0f06 0x13428f81cf0e56 0x1be4006873d0f06 0x18d200fc01d0006) (w 0x1eb42398301101e 0x494094895b0f32 0x7e2025c393039e 0x79c2b3804f8f3e)))) (q (q (q (w 0x262025c1cf0096 0x5b4118864b06d2 0x15342ca85c90bf2 0x12c0e7804f0156) (w 0x3439e87810df2 0x12e39587150ede 0x5f40b781f30acd 0x1dec1c9804b0eb2)) (q (w 0x1be40e7802f0eca 0x1e0c395800d0e7a 0xd5c00e401f803e 0x7200fc01f005f) (w 0x6e400f404b8392 0x141403f401f8f02 0x3fc1118796809f 0x3dc19188790666))) (q (q (w 0x15cc3d9860680af 0x1d6117887a80df 0x1cf43c182d30df1 0x1e0a00fc01f001a) (w 0x3ba026c04d0556 0x2f443c808180c6 0x32c00e8227070e 0x74001801f0f02)) (q (w 0x13e1d2804e8127 0x3bc031806d00ad 0x15e00e8369017a 0xbd40f180450c95) (w 0x188428e85d10756 0xe4c26284dd0c46 0x1cf439581cf0f06 0xc0498057001a))))) (q (q (q (q (w 0x1be400f80cb003a 0x27c42fe4045805e 0x141c10f85890846 0x5e00b802904be) (w 0xa62228447010d 0x165c15d81d50871 0x1e5c38585fd0312 0xa43c586a9049a)) (q (w 0x1640008759002e 0x36406b87150c96 0x414395804501e6 0x7c05e810101e2) (w 0xe1c113801d0e7a 0x5da031c781001a 0x15f42ab81d50a82 0x6dc11885d50b96))) (q (q (w 0x1c54325806300b2 0x1cac06c80d70ede 0x2f408080f1008a 0x7439e801f0df2) (w 0x1e040068387044e 0x741c380bd0132 0x18e3c1877b0f02 0xd5c03181b90f01)) (q (w 0x7543144063803a 0x1f5c29c878f0146 0x10ac373406d8532 0x1640db858100da) (w 0x24e179839305b6 0x1b400280530b01 0x7b4088836d0a76 0xe4c17980d901ae)))) (q (q (q (w 0xb6c037809304a6 0xbcc1c984c501e6 0x1dbc38a877b0f06 0x7c37c804501ca) (w 0x1cf43958063003a 0x1d2449f4005801a 0x24e17a805904d6 0x8ac2d1862909e1)) (q (w 0x203c1204097866e 0x1eb40d481a309b6 0x165c2ca851d0f42 0x73c04b828f0b3e) (w 0xa4c0364097898a 0x15b40d981ad0b36 0x16404b816f0c8e 0xdb41c982f505b6))) (q (q (w 0x1e0c237876f0e2a 0x3439e86f90e56 0x1643d181ec80b3 0x3439e872b05ea) (w 0x9a02cc783098a 0xda405e807580ea 0x16600e80590c96 0x1eb440e880f0a81)) (q (w 0x188c30b857d0a3a 0x131402c809789ba 0x1dbc38a87830726 0x1cf437c80d901ae) (w 0x7c0228005001a 0x165a02cc02f00c6 0xb2c03640638552 0x20540c489cd02aa))))))) (q (q (q (q (q (q (w 0xdb405e80270106 0x1dbc38a836906d6 0x1e042628393039e 0x1cf43c1801d0012) (w 0xe4c2628097001a 0x35c3b787150f06 0x1cf4004878101b2 0x7c00286f9001a)) (q (w 0x160178059008a 0xaec2fe80990c95 0x9941998371049a 0x46419d833f062e) (w 0x1c541b480bd0a32 0x1dec00183930ede 0x1cac00e86f90f02 0x7e3c1800d0e7a))) (q (q (w 0x8c2022c3930f51 0x3439e8045003e 0x1cac37c87830ef6 0x16626b80f8803f) (w 0x1be41c982ab003d 0x7e006873d0f06 0x1c5405d80170c95 0x192a00bc75906d2)) (q (w 0x1cac05d80170002 0x85400e80bd020a 0x13aa00bc369000a 0x43ac8029046a) (w 0x5c05e81050c96 0x7c06b80d90f02 0x85400183690ef6 0x1cac00e86f9000a)))) (q (q (q (w 0x2f403a800d0e7a 0x90a036c01d06d2 0x14c409884904a2 0x1ac2b185610a22) (w 0x1eb440885ff101e 0x8c42e485cd0b9e 0x35c07982f30726 0x117416b406b81b2)) (q (w 0x85c10c84d700b2 0xbcc00f806b00da 0x143b787150ef6 0x3439e87830e56) (w 0x7e00e86f90006 0x8414540598372 0x4a40f2826505ce 0x147440887d700a6))) (q (q (w 0x18c431581550296 0xaac3c7881501ae 0x1dbc38a836b06da 0x85c26281cf0726) (w 0x1cf43c1872b0432 0x2242784021801a 0x1b61c982f503da 0x2f403680750c95)) (q (w 0x1d63c1873d0e56 0x43403ec07d004d 0x1b432580898396 0x8403a809780ce) (w 0x7c02c8781098a 0x1400e80030df2 0x3439e87830e56 0xac354844e8007))))) (q (q (q (q (w 0x20200fc1050066 0x7405e887901ba 0x741c380bd003e 0x1d940018005042a) (w 0x3439e877b0d5a 0xc027872b0f06 0xda44d68056803f 0x2f40b4818d03da)) (q (w 0x743c7862f0ba2 0xe4c0018005042a 0x1cac00f804b0f02 0x7e006873d0f06) (w 0x93415d85fd0c95 0x374199837100ba 0xcfc00b831704ca 0xc0413b81190676))) (q (q (w 0x1e0400183930a32 0x1c543b78879017a 0x8541b4801f003a 0x3439e872b000a) (w 0x1fb41f2402b8f06 0xedc014878b093e 0xfc0db80010eb2 0x5c32580710082)) (q (w 0x35c06c805d01de 0x21e4082802b0196 0x1410a8369017a 0x7c00e80030726) (w 0x3439e86ad0eca 0x63c0872b0f06 0x4118806b0089 0x1cf4002876f0e2a)))) (q (q (q (w 0x1cac00f8783001a 0x8c403587a88003 0x1c543bd80010042 0xe4c39580050ede) (w 0x3439e8783003e 0x174036864a8003 0x243c084c510f2 0x32c04b872b017a)) (q (w 0x1e042628021009a 0x85400e80010012 0x1cf43c1872b000a 0x1be400f8003001a) (w 0xc1400e4001805e 0x1ab43c240018002 0x1cfc3be871b0ece 0x3543784003800e))) (q (q (w 0x18fa002c007048e 0x191432786430d5a 0x19ca004c6410c92 0xd64334401786b2) (w 0x7e0b2873e803b 0x13dc010c20900fd 0xae00387670053 0x1edc11383870159)) (q (w 0xbe00f86ad0f86 0x89c1c384f70159 0x1fa017c02f0e5a 0xac104802f0f82) (w 0x41aa800d0002 0x1bc4002820c8057 0x19ec26187690726 0x1c3a2876709ee)))))) (q (q (q (q (q (w 0x16000800d003e 0xbe36986b50dd9 0x1c7c39785a70dd1 0xac006801f005e) (w 0x5a015c0050002 0x4432f802f8d5a 0x7c1ac80050056 0x41aa800d0002)) (q (w 0xa436986f6800b 0x1d8c18e88ff0efa 0x400f8007000a 0xd543914005801a) (w 0xae17e800a8053 0x1600083510009 0xe9c0488065008d 0x80c22b838f072a))) (q (q (w 0xce262897f05e6 0xcc021836b0059 0x13144bf82f30406 0x14410b8062805b) (w 0x162c21681fd026a 0x241c0c584310a8a 0xe3c1ca83a711ee 0x25fc17982030386)) (q (w 0xa3a019c0af098a 0xdac07588110316 0xcc37a80430c56 0x1d041798203005a) (w 0x1cd400287370e06 0x3438e8001000e 0x1cc41aa800d0dd6 0x1bc2016c001001a)))) (q (q (q (w 0x1c3a280338daa 0x106002802d0002 0x102c00d81190881 0xe4c35081cf01aa) (w 0x16d42e882b50dd2 0x18bc299851d0f42 0x1c9431886290c56 0x13141c986ad128a)) (q (w 0x1a9440f401b88ae 0x13142a8847700a2 0xe641cb826b08ae 0x17e42ca86170802) (w 0x2844c484dc808b 0x70430b804505de 0x10041cc8397098a 0x1c1c3a3871f0dda))) (q (q (w 0x1401680410036 0xf200dc00106aa 0x9400481c50976 0x43c03f8209000e) (w 0x35413583d502a6 0x340e7872f0412 0xb4000801b0436 0xb400d86fc805b)) (q (w 0x82016c00106aa 0x400d802d017e 0x1bdc36a877e8037 0x1d2c006873b000a) (w 0x2044425401b8036 0x6c408d861d0316 0xe3c1ca87d7042e 0x80c02d810b074e))))) (q (q (q (q (w 0x8617984c500de 0x1d0401081bf0085 0x1cd439b8703000a 0x1c741798001000e) (w 0x860008355001a 0xb600383930ed1 0x1e4293836b0061 0x1d7c386802d0de2)) (q (w 0x400380050e46 0x1cc069850c805b 0x7f426c886f0546 0xe341d381b10aba) (w 0xdb40c140318736 0x181c01882eb0a4e 0x180c2e7850f0472 0x14743d08799032a))) (q (q (w 0x165c2ca859d0b36 0x16c425810b0b3e 0x1cba018c26b05e6 0x1e6a020c0310726) (w 0x8a404a861304e2 0x1a84139836b0752 0x17fc2b984db09ba 0x18b428e87a10b6a)) (q (w 0x1bd431886290c56 0x1bfc392872f098a 0x45a021c0410062 0x125c18c85eb056a) (w 0x15e430b85c90926 0x56c24a86831056 0x9c437481cf01aa 0x10401886ff0e4a)))) (q (q (q (w 0x1060218219042e 0xc402087010dd1 0x6c0108005005a 0x1bb2002c00106aa) (w 0x1d1438f80218da6 0x143988355000e 0x1600d8001001a 0x1c3b187010ded)) (q (w 0x40038763113e 0x141aa800d0e76 0x19ca002c0010036 0x1ef400386670d5a) (w 0xd6400680110426 0x1447f80050002 0x1600083510002 0x14006803b0199))) (q (q (w 0x824066401b8002 0xc60008005005b 0x140dc803302b1 0xc400080070036) (w 0xea440d848a8067 0x1e842cd88e705ca 0x137201dc5b30b6e 0x166c31188e70752)) (q (w 0x1060f1856d0a3a 0x14344c6856700e5 0x126c073804100ee 0x5043c3850f067e) (w 0x115423184ff0076 0x9ac0c286f311e2 0x56426280330da6 0x4003810f0372)))))))) (q (q (q (q (q (w 0xe6c018800508de 0x40c7801b0726 0x1f92019c00508de 0xd443a2403b8da6) (w 0x400380330083 0x6c01d80308087 0x63c01980430002 0xce002846f0002)) (q (w 0xf44019821b0001 0x63c01980310036 0x6e000800508de 0x91a019c6d9124d) (w 0x6c109800111b6 0xee00d8659001a 0x13fc00380b10065 0x3a41e2403387f6))) (q (q (w 0xec41686590066 0x400b8247000a 0xd64006801b0426 0x6c3de80310002) (w 0x6000801b05da 0x214002c225004d 0x6e04d8014801b 0x802015c3070055)) (q (w 0xc7c06786dd043a 0x163446480148063 0x184046403b8396 0xac0f888c9002a) (w 0xee187803a8057 0x10e0b4824b0015 0x52022c0010071 0x60401f80b904ba)))) (q (q (q (w 0x9e40e380c9007a 0x11e00081370272 0xc7c12f821d0035 0x12e1a387808037) (w 0x40258137023d 0x69c09e8026809b 0x9d40a387d3094e 0x4110843b09f6)) (q (w 0x192c07a8026809f 0x1d9402f81030356 0x1d3405b872b00b6 0x13c37c877b00aa) (w 0x12c02680450cde 0x12e420f404d8002 0x2a41928030809f 0x12e41c380c703ba))) (q (q (w 0x1e0c000804b009a 0x2dc0454031868e 0x12e01880450f02 0x1f0c01880470005) (w 0x1c6c02540478096 0x11bc0ac818e809b 0x1ab40264051800e 0x11c3c280510efa)) (q (w 0x11433887c30ece 0xc4025801f000e 0x13635687bc808f 0x13433340518cda) (w 0x199c0198050809b 0x44022801f000e 0xc4023804b06a2 0x47a019c0450ce6))))) (q (q (q (q (w 0x11c02580518032 0x13d40ce40558002 0x169c18e40578002 0x1c014883500b3) (w 0x32014c3511412 0x43c004803709ee 0x260008007050a 0xa400480210e89)) (q (w 0xcc003805500ae 0x12c1a88031003e 0x1b4c0284009808e 0x2443686fd0002) (w 0xc400f80470066 0x1c00487690096 0xe433740098096 0x401a80428043))) (q (q (w 0x8600080208053 0xc6000813f10e5 0xce06d80b50211 0x4e00081370025) (w 0x4a019c0010065 0x41201cc0010272 0x31c01a837d00fa 0x22401440438002)) (q (w 0x1d34063810f0c96 0xa601080010686 0x56c262845706ed 0xe40048783008f) (w 0x3f2025c0290ef6 0x3840da84b3020e 0x6c0a88067009e 0x31c18f84d50152)))) (q (q (w 0xedc01a80290012 0x1cf4000804b0eca 0xcd4072812e8037 0xa605b80210036) (w 0x12341b284690015 0x21c0e58311129e 0x140c01a8199020a 0xedc0f583e70062)) (w 0x8400d86d30eca 0xdf405b872b0072 0x31c014874d001e 0xb8002))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53),(1,9298280541412586913889),(2,2072765),(3,2040039),(4,1876092),(5,136355616956471),(6,140754468405393),(7,15369773261),(8,15033171992),(9,1343528),(10,9798992004),(11,16711139352),(12,136901613223976),(13,136354810478647),(14,16710983704),(15,136903559970902),(16,2031640),(18,1351806),(19,172),(20,136354810568759),(21,1080983770826424465),(22,16712081448),(23,75259801699095418256302104),(25,12349374611),(26,1548340),(27,16711622708),(28,1876008),(29,132504641224849),(30,8560118009300832780328),(32,136904633532512),(33,1843345),(34,153),(35,4686036006804967055401),(36,9150670538580851171353),(38,69518843010058866842591256),(44,4868092772779798303616919279050777),(51,1810638),(52,16175112393),(65,189),(73,255044968012293730547548889105),(89,13134644785966536564809),(91,16644874441),(97,990895284060987444),(99,1220660),(100,1044961019980455988),(102,16712081592),(104,140749837574196),(113,1031422182813761588),(125,95118829191208),(134,1085481321462112396),(137,846777896961998900),(142,8560325179282409422888),(143,16980049972),(147,846774597487591476),(150,13134536697924534214661),(155,12415565864),(156,125905154768936),(161,103365100068916),(164,1022418281489924148),(166,1026915284114505769),(167,633901773785977887723682725940),(172,76170812696489731849265177),(175,8412706204991721275444),(179,3624304664),(180,14698381460),(184,16710811720),(189,136905708412968),(192,8560118009300698333224),(194,38388006954235494054682697),(199,16711024712),(200,9445633786824666546192),(210,125351036878872),(218,1062975421308510260),(220,2072817),(224,1860056473481912423),(227,16174686248),(239,70126147029240944149037108),(244,8560320677882342178868),(247,1139547611433074740),(253,14362132566),(259,16980582452),(260,16711622696),(261,14362550358),(291,16710942744),(304,136905372803112),(308,136904835899432),(316,132506789388328),(331,8855486620552901754921),(332,15053020595190753755202),(367,16711450676),(374,16710893592),(381,1117025213370474697),(452,548888),(461,67),(493,69520613892972046862065689),(517,103367843486942513972305945),(553,31133049917346786107006998),(574,12101519029247312207942),(601,138554573168781),(603,12618144960200965808201),(650,16912449560),(677,12101424440460393652249),(717,3481929),(721,1878068121400131634),(732,3514711),(738,8412152194057900466201),(749,3416421),(787,238047958810646),(795,136902620020760),(826,123625283051928447866822660),(843,8449626720234194182292),(854,4685981958111478079561),(858,4169428084752130842678),(873,3800421132487614603289),(874,4686035998007800291353),(877,108202661339699891323461673),(924,262469585527588075255755751428),(932,124825391327875845084078121),(938,14647106643980540108804),(984,4685936919365754150934),(990,589848),(998,633901471333153050184327233708),(1010,16710893622),(1018,936845491127328910),(1050,16710697014),(1084,14765490323),(1102,12101519016052702519301),(1103,8855401035659521876039),(1151,136905304703000),(1184,1603372184301789285),(1207,1135039063399170237),(1214,31133566520765789206003734),(1264,136902620217416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721135 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x9342a586270b3d 0xbdc0718697039a 0x354021864b010e 0x41425981b50ef6) (w 0x31c007837d006a 0x135400580290e9a 0x1b4c3b283b70012 0x1cac01c80210036)) (q (w 0x52005c001016e 0x60401e80c9007e 0x4e40198279038e 0x2c37c400f8002) (w 0xf1a00ac3470017 0x77c0a4825b12de 0x6e000800909aa 0x400580370199))) (q (q (w 0x1cec02387408053 0xe400a86eb0e6a 0x2c00380090052 0xc61358452802b) (w 0x40058019001d 0x5cc011828c801f 0x8e2ca854d00a6 0x8c3aa853d0221)) (q (w 0x9ac1c980930e92 0x3c018801702b6 0x541cd80690c6e 0x1ef200bc00b048e) (w 0x91c00b88ff005e 0x191200bc00b002a 0xdc27f810f01a2 0x11bc007818f0da6)))) (q (q (q (w 0x5400b800b000e 0x31c00d400f8002 0x4e400c826903d2 0x66000800f0016) (w 0xf6c00dc3550015 0x2c00386d300b2 0x640078015002e 0x3c36a8768801f)) (q (w 0x2c0038009002e 0xbb40054009802a 0x1b4c00d89e0801f 0xe400a800f0016) (w 0x1c00480410012 0x1ad437440098016 0x5401486f70036 0x2c00480070de2))) (q (q (w 0x2600580090fca 0xda005c0010225 0x4093400f8002 0x5e00080c6802b) (w 0x57a00cc001029d 0x42e2401b8002 0xa600081908047 0xb7a017c001040d)) (q (w 0x40a140318002 0xd6000811e8067 0x4da01bc00103dd 0x407d40398002) (w 0xfe00081a4807b 0x30a020c00102cd 0x20c00540018002 0x9e01e80268017))))) (q (q (q (q (w 0x4a01ec03d0239 0x5c0054013804e 0x1d3401180128017 0x9e00480450cde) (w 0x12940054043868e 0x82439d804782f6 0xc2025c043004e 0x17ec2ed804f9282)) (q (w 0x10940b882f308ee 0x1ccc398804b08ae 0x9c021801f03f6 0x8c330401f8012) (w 0x10c398801f0416 0x19d414c401f8012 0x16e423e812d096e 0x17b42ca85d912fa))) (q (q (w 0xe4c36d874902b6 0x122011c26b0766 0x532013c08310f2 0x43401987f500f6) (w 0x192c0e5803b011e 0xbec0138067021e 0x2400b808302d2 0xcd4010877b06ba)) (q (w 0x4e009801f008a 0x71c130803d0f99 0x61422a84610046 0x3c00381b90a2a) (w 0xfc123801d0712 0x23fc020800909fe 0xbc3be401d831e 0x343224023805a)))) (q (q (q (w 0x564369810f09ee 0x63c00780070046 0x36009801f003a 0x168c059889d0e71) (w 0x16dc0e685db0b36 0x1ec40b0800b0b66 0x227c1d9897d0816 0xcd43b587570ec6)) (q (w 0xe6c06a82850726 0x1c0668009098a 0x3400e818f001e 0x332006c01f0026) (w 0x4c00686f7001e 0x1c1ac804c801b 0x761aa82968027 0x8e3c080390069))) (q (q (w 0xe23783350005 0xc27b83550051 0x4c01c86ad021e 0x9c0178766804f) (w 0x3400f8023000e 0x21e40b4802a8047 0x142378017070e 0x1e041ae810f0c96)) (q (w 0x1143378335001a 0x7401b4027803e 0xc00284f70032 0x8c0138007001e) (w 0x24006846f003e 0xc36a80208007 0x4a002c6f9003e 0x1ab441a40138daa)))))) (q (q (q (w 0x1400980070de2 0xe006801f0006 0xc3a6802f0e9d 0x36001874c800b) (w 0x3c00886d3008d 0x1c3a2801f0e96 0x1bb4006818f0006 0x704002400d8006)) (q (w 0x343a680070e8a 0x1764027400f8006 0x1d140028425001e 0xc3a1874d000e) (w 0x6a001c009001a 0x66c0a640058962 0x5c0828001002a 0xdf400d84b10012))) (q (w 0x60048083069e 0x20c1be80050015 0xe4001834f0012 0x1e0c000c0030002) (w 0xc01280308007 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h16 h28 h44 h52 h58 h59 h64 h78 h79 h95 h96 h106 h108 h122 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721135 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1432 96),Z2687,Z3830⟩,⟨(R u78 Z290 78),Z1811,Z2887,Z3991⟩,⟨(R (R u78 Z720 78) u80 80),Z2046,(R u96 Z3309 96),Z4080⟩,⟨Z1041,(R u78 Z2371 78),Z3593,(R Z4165 u60 60)⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1539 96),(R u101 (R u85 Z2746 85) 101),Z3878⟩,⟨(R u1 Z408 1),(R u101 Z1892 101),(R u121 Z2936 121),(R Z4011 u60 60)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 (R u106 Z2096 106) 121),Z3384,Z4106⟩,⟨(R u85 Z1112 85),(R u79 Z2421 79),Z3661,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u37 (R u1 Z1677 1) 37),Z2793,Z3908⟩,⟨(R u106 Z501 106),(R u101 Z1937 101),(R Z3100 u122 122),Z4029⟩,⟨Z925,Z2222,Z3488,(R Z4132 u127 127)⟩,⟨(R u96 Z1222 96),(R (R Z2567 u52 52) u58 58),Z3746,(R u96 Z1222 96)⟩⟩,⟨⟨Z174,Z1761,Z2823,Z3930⟩,⟨(R u79 Z551 79),(R u101 Z2000 101),Z3198,Z4048⟩,⟨Z956,(R u37 Z2281 37),Z3524,Z4149⟩,⟨(R (R Z1310 u28 28) u58 58),Z2644,Z3782,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 Z1438 96),Z2692,Z3835⟩,⟨(R (R Z326 u5 5) u15 15),(R (R Z1839 u44 44) u52 52),Z2908,Z3997⟩,⟨(R u95 (R u79 Z764 79) 95),Z2051,Z3318,Z4086⟩,⟨Z1076,(R u78 Z2375 78),Z3632,Z1076⟩⟩,⟨⟨(R u65 Z67 65),(R u78 Z1543 78),Z2766,Z3882⟩,⟨Z455,(R u101 Z1898 101),(R u121 Z2940 121),(R Z4015 u127 127)⟩,⟨Z897,(R u108 (R u106 Z2145 106) 108),Z3424,Z4110⟩,⟨(R u21 Z1142 21),(R u16 Z2450 16),Z3668,(R u21 Z1142 21)⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1703 65) 101),Z2798,Z3914⟩,⟨(R u106 Z505 106),Z1957,(R u57 Z3112 57),(R Z4033 u127 127)⟩,⟨Z930,(R u108 (R u106 Z2253 106) 108),Z3501,Z4136⟩,⟨Z1227,(R Z2591 u122 122),Z3758,Z1227⟩⟩,⟨⟨Z180,Z1772,Z2838,Z3934⟩,⟨(R u16 Z570 16),Z2017,(R Z3209 u122 122),(R Z4053 u91 91)⟩,⟨(R (R Z983 u87 87) u91 91),Z2329,Z3564,(R Z4153 u127 127)⟩,⟨Z1325,Z2675,Z3787,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1456 21),Z2699,Z3861⟩,⟨Z359,(R (R Z1844 u44 44) u52 52),(R u57 Z2923 57),Z4001⟩,⟨(R (R u16 (R (R Z798 u14 14) u15 15) 16) u32 32),Z2057,Z3325,Z4095⟩,⟨(R u21 Z1083 21),Z2387,Z3644,(R u21 Z1083 21)⟩⟩,⟨⟨Z87,(R u96 (R u95 Z1634 95) 96),Z2770,Z3886⟩,⟨(R (R Z481 u14 14) u42 42),(R u37 Z1906 37),(R u121 Z2944 121),Z4020⟩,⟨Z902,(R u106 Z2161 106),Z3437,Z4124⟩,⟨Z1192,Z2488,Z3716,Z1192⟩⟩,⟨⟨Z156,Z1725,Z2803,Z3920⟩,⟨Z520,(R u37 Z1972 37),(R u121 Z3137 121),Z4040⟩,⟨Z934,(R u108 (R u106 Z2261 106) 108),Z3510,(R Z4140 u127 127)⟩,⟨(R u57 Z1242 57),(R (R Z2615 u52 52) u59 59),Z3762,(R u57 Z1242 57)⟩⟩,⟨⟨Z190,Z1782,Z2863,Z3938⟩,⟨Z618,Z2025,(R (R (R Z3234 u31 31) u59 59) u64 64),(R Z4058 u91 91)⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z2354 u14 14) u42 42),Z3570,(R Z4157 u60 60)⟩,⟨(R Z1338 u122 122),Z2679,Z3810,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1518,(R u37 (R u21 Z2720 21) 37),Z3874⟩,⟨(R Z401 u80 80),(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),Z4007⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2076 57),Z3333,Z4100⟩,⟨(R u85 Z1107 85),Z2399,Z3654,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1643 96),Z2778,(R Z3902 u91 91)⟩,⟨(R u106 Z495 106),(R u37 Z1911 37),(R u121 Z3039 121),Z4025⟩,⟨Z921,(R (R Z2191 u44 44) u59 59),Z3449,Z4128⟩,⟨(R Z1203 u32 32),Z2541,Z3722,(R Z1203 u32 32)⟩⟩,⟨⟨Z160,(R u106 Z1752 106),Z2812,(R Z3924 u91 91)⟩,⟨Z532,(R u101 Z1987 101),(R (R Z3179 u58 58) u64 64),Z4044⟩,⟨Z944,(R u108 (R u106 Z2265 106) 108),Z3517,(R Z4145 u60 60)⟩,⟨(R u121 Z1271 121),Z2636,Z3775,(R u121 Z1271 121)⟩⟩,⟨⟨Z247,Z1797,(R (R Z2881 u52 52) u64 64),Z3983⟩,⟨(R u79 (R u78 Z648 78) 79),Z2031,Z3304,(R (R Z4062 u60 60) u91 91)⟩,⟨Z1017,(R u106 Z2366 106),Z3577,(R Z4161 u127 127)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),Z2683,Z3826,(R (R (R Z1364 u28 28) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u96 Z1433 96),Z2688,Z3831⟩,⟨(R u78 Z291 78),Z1813,Z2890,Z3992⟩,⟨(R (R u78 Z721 78) u80 80),Z2047,(R u96 Z3310 96),Z4083⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u106 Z2372 106),Z3598,(R (R Z4166 u60 60) u127 127)⟩⟩,⟨⟨(R u1 Z45 1),(R u96 (R u78 Z1540 78) 96),Z2753,Z3879⟩,⟨(R u1 Z417 1),(R u101 Z1894 101),(R u121 Z2937 121),(R Z4012 u60 60)⟩,⟨Z883,(R u121 (R u106 Z2100 106) 121),Z3397,Z4107⟩,⟨Z1128,(R u79 Z2426 79),Z3663,Z1128⟩⟩,⟨⟨(R u65 Z126 65),(R u37 (R u1 Z1678 1) 37),Z2794,Z3909⟩,⟨(R u78 Z502 78),(R u101 Z1938 101),Z3105,Z4030⟩,⟨Z926,(R u108 (R u106 Z2250 106) 108),Z3491,Z4133⟩,⟨(R u96 Z1223 96),Z2580,Z3747,(R u96 Z1223 96)⟩⟩,⟨⟨Z175,Z1765,Z2824,Z3931⟩,⟨(R u79 Z556 79),Z2009,(R Z3205 u122 122),(R Z4049 u127 127)⟩,⟨Z959,(R u37 Z2291 37),Z3525,Z4150⟩,⟨(R (R Z1311 u28 28) u58 58),Z2645,Z3783,(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u96 Z1439 96),Z2693,Z3840⟩,⟨(R u79 Z331 79),(R Z1840 u44 44),Z2909,Z3998⟩,⟨(R u95 (R u79 Z766 79) 95),Z2052,Z3319,Z4088⟩,⟨(R u21 Z1077 21),Z2382,Z3635,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z68 65),(R u78 Z1545 78),Z2767,Z3883⟩,⟨Z459,(R u101 Z1901 101),(R u121 Z2941 121),(R Z4016 u127 127)⟩,⟨Z898,(R u108 (R u106 Z2154 106) 108),Z3432,(R Z4111 u60 60)⟩,⟨Z1182,(R (R Z2456 u44 44) u64 64),Z3670,Z1182⟩⟩,⟨⟨Z149,(R u101 (R u65 Z1704 65) 101),Z2799,(R Z3915 u60 60)⟩,⟨Z512,Z1958,(R u57 Z3117 57),(R Z4034 u91 91)⟩,⟨Z931,(R u108 Z2257 108),Z3505,Z4137⟩,⟨(R u96 Z1228 96),(R Z2592 u122 122),Z3759,(R u96 Z1228 96)⟩⟩,⟨⟨Z181,Z1773,(R (R Z2856 u87 87) u127 127),Z3935⟩,⟨(R u16 Z576 16),Z2019,(R Z3210 u122 122),(R Z4055 u91 91)⟩,⟨(R (R Z988 u87 87) u91 91),Z2332,Z3566,Z4154⟩,⟨Z1328,Z2676,Z3789,Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1470 u31 31),(R u37 (R u21 Z2710 21) 37),Z3866⟩,⟨(R u16 Z370 16),(R u37 Z1875 37),(R u57 Z2924 57),Z4002⟩,⟨(R u21 (R u1 Z836 1) 21),Z2058,Z3327,Z4096⟩,⟨(R u21 Z1085 21),Z2388,Z3651,(R u21 Z1085 21)⟩⟩,⟨⟨Z88,(R u96 (R u95 Z1637 95) 96),Z2771,Z3895⟩,⟨(R (R Z484 u14 14) u42 42),(R u37 Z1907 37),(R (R u121 Z2945 121) u122 122),Z4021⟩,⟨Z903,(R (R u106 Z2168 106) u122 122),Z3439,Z4125⟩,⟨Z1194,(R u57 Z2490 57),Z3718,Z1194⟩⟩,⟨⟨Z157,Z1728,Z2804,Z3921⟩,⟨Z521,(R u37 Z1974 37),(R (R Z3155 u93 93) u127 127),Z4041⟩,⟨Z936,(R u108 (R u106 Z2262 106) 108),Z3512,Z4142⟩,⟨(R u57 Z1245 57),(R (R Z2616 u52 52) u59 59),Z3763,(R u57 Z1245 57)⟩⟩,⟨⟨Z191,Z1785,Z2869,(R Z3939 u127 127)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z2028,(R (R (R Z3236 u31 31) u59 59) u64 64),(R Z4059 u91 91)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u106 Z2361 106),Z3572,Z4158⟩,⟨(R Z1339 u122 122),Z2680,Z3817,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1521 u14 14) u32 32),(R u101 (R u85 Z2736 85) 101),Z3875⟩,⟨(R Z403 u80 80),(R u101 Z1889 101),(R u57 Z2928 57),Z4008⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2080 57),Z3337,(R Z4102 u127 127)⟩,⟨(R u85 Z1108 85),(R Z2408 u15 15),Z3656,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 (R Z1658 u80 80) 96),Z2790,Z3904⟩,⟨(R u78 Z496 78),(R u37 Z1913 37),(R u108 Z3095 108),Z4026⟩,⟨Z922,(R (R Z2193 u44 44) u59 59),Z3470,Z4129⟩,⟨(R Z1206 u32 32),(R (R Z2562 u52 52) u58 58),Z3724,(R Z1206 u32 32)⟩⟩,⟨⟨Z161,(R u106 Z1755 106),Z2813,Z3926⟩,⟨(R Z533 u15 15),(R u101 Z1988 101),(R (R Z3180 u58 58) u64 64),Z4045⟩,⟨Z945,(R u108 Z2269 108),Z3519,Z4146⟩,⟨(R (R Z1282 u91 91) u93 93),Z2641,Z3776,(R (R Z1282 u91 91) u93 93)⟩⟩,⟨⟨(R u78 Z284 78),Z1808,(R Z2883 u64 64),Z3984⟩,⟨(R u78 Z706 78),Z2043,(R u96 Z3305 96),(R Z4063 u91 91)⟩,⟨Z1036,(R u106 Z2367 106),Z3578,(R Z4162 u60 60)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2684,Z3827,(R (R Z1365 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1435,Z2690,Z3832⟩,⟨(R u78 Z293 78),Z1818,Z2906,Z3993⟩,⟨(R (R u78 Z723 78) u80 80),Z2049,(R Z3311 u127 127),Z4084⟩,⟨(R u85 Z1064 85),(R u106 (R u78 Z2373 78) 106),Z3602,(R Z4167 u127 127)⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1541 96),Z2764,Z3880⟩,⟨Z429,(R u101 Z1895 101),(R u121 Z2938 121),Z4013⟩,⟨Z894,(R u121 Z2102 121),Z3401,Z4108⟩,⟨(R u21 Z1130 21),Z2435,Z3665,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R u65 Z1692 65) 101),Z2796,Z3911⟩,⟨(R u106 (R u78 Z503 78) 106),(R u101 Z1939 101),(R u57 Z3106 57),(R Z4031 u60 60)⟩,⟨Z927,(R u108 (R u106 Z2251 106) 108),Z3495,Z4134⟩,⟨(R u96 Z1225 96),(R Z2588 u122 122),Z3752,(R u96 Z1225 96)⟩⟩,⟨⟨Z178,Z1770,Z2829,Z3932⟩,⟨Z565,Z2011,(R Z3206 u122 122),(R Z4051 u91 91)⟩,⟨Z962,(R u101 Z2317 101),Z3545,(R Z4151 u60 60)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2646,Z3784,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1444 u91 91),Z2696,Z3841⟩,⟨Z333,(R (R Z1842 u44 44) u52 52),Z2910,Z3999⟩,⟨(R (R u79 Z772 79) u80 80),Z2053,Z3321,Z4089⟩,⟨(R u21 Z1078 21),Z2383,Z3639,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u78 Z1546 78),Z2768,Z3884⟩,⟨Z462,(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121),Z4017⟩,⟨Z899,(R u108 (R u106 Z2156 106) 108),Z3433,Z4112⟩,⟨Z1188,(R u108 Z2478 108),Z3680,Z1188⟩⟩,⟨⟨Z151,Z1712,Z2800,Z3916⟩,⟨Z515,(R u37 Z1970 37),(R u57 Z3118 57),Z4036⟩,⟨Z932,(R u108 Z2259 108),Z3508,(R Z4138 u60 60)⟩,⟨Z1235,(R Z2593 u122 122),Z3760,Z1235⟩⟩,⟨⟨Z184,Z1774,(R (R Z2858 u87 87) u127 127),Z3936⟩,⟨(R (R Z589 u28 28) u44 44),Z2022,(R (R Z3232 u59 59) u64 64),(R Z4056 u91 91)⟩,⟨Z989,Z2343,Z3568,Z4155⟩,⟨(R Z1336 u122 122),Z2677,Z3791,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1500,(R u37 (R u21 Z2716 21) 37),Z3868⟩,⟨Z376,(R u37 Z1876 37),(R u57 Z2925 57),Z4003⟩,⟨(R u21 (R u1 Z842 1) 21),Z2060,Z3328,(R Z4097 u60 60)⟩,⟨(R u85 Z1103 85),Z2390,Z3652,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u96 (R u95 Z1639 95) 96),Z2776,Z3899⟩,⟨(R u78 Z491 78),(R u37 Z1908 37),(R u121 Z3027 121),Z4022⟩,⟨Z906,Z2170,Z3445,Z4126⟩,⟨Z1195,Z2511,Z3719,Z1195⟩⟩,⟨⟨Z158,(R Z1734 u42 42),Z2806,Z3922⟩,⟨Z522,Z1983,Z3158,Z4042⟩,⟨Z941,(R u108 (R u106 Z2263 106) 108),Z3514,Z4143⟩,⟨(R u57 Z1248 57),(R (R Z2618 u52 52) u59 59),Z3764,(R u57 Z1248 57)⟩⟩,⟨⟨Z192,Z1788,Z2875,Z3981⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z2029,Z3301,(R Z4060 u91 91)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u106 (R u78 Z2362 78) 106),Z3574,Z4159⟩,⟨(R Z1340 u122 122),Z2681,Z3823,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1524 u14 14) u32 32),(R u101 (R u85 Z2742 85) 101),Z3876⟩,⟨(R Z404 u80 80),(R u101 Z1890 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4009⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2083 57),Z3339,Z4104⟩,⟨(R u85 Z1109 85),(R u79 Z2412 79),Z3658,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u37 (R u1 Z1666 1) 37),Z2791,Z3905⟩,⟨(R u106 (R u78 Z498 78) 106),(R u101 Z1932 101),(R u108 Z3097 108),Z4027⟩,⟨Z923,(R (R Z2194 u44 44) u59 59),Z3471,(R Z4130 u60 60)⟩,⟨(R u96 Z1219 96),(R (R Z2563 u52 52) u58 58),Z3742,(R u96 Z1219 96)⟩⟩,⟨⟨Z172,(R u106 Z1756 106),Z2814,Z3927⟩,⟨(R u79 Z539 79),(R u101 Z1996 101),(R (R Z3181 u58 58) u64 64),Z4046⟩,⟨Z946,(R u108 Z2274 108),Z3521,(R Z4147 u127 127)⟩,⟨Z1288,Z2642,Z3778,Z1288⟩⟩,⟨⟨(R u78 Z287 78),Z1809,(R (R Z2884 u52 52) u64 64),(R Z3985 u91 91)⟩,⟨(R (R u78 Z718 78) u80 80),Z2044,(R u96 Z3306 96),(R (R Z4064 u91 91) u127 127)⟩,⟨Z1037,(R u106 (R u78 Z2368 78) 106),Z3579,Z4163⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),Z2685,Z3828,(R (R (R Z1366 u28 28) u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1437 96),Z2691,Z3833⟩,⟨(R Z296 u69 69),Z1822,Z2907,Z3994⟩,⟨(R u95 (R u79 Z762 79) 95),Z2050,Z3317,Z4085⟩,⟨(R (R (R u85 (R Z1075 u69 69) 85) u87 87) u93 93),(R u106 (R u78 Z2374 78) 106),Z3613,(R (R (R u85 (R Z1075 u69 69) 85) u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z65 65),(R u96 (R u78 Z1542 78) 96),Z2765,Z3881⟩,⟨(R u65 Z449 65),(R u101 Z1896 101),(R u121 Z2939 121),Z4014⟩,⟨Z896,(R u121 Z2106 121),Z3412,Z4109⟩,⟨(R u21 Z1133 21),(R u16 Z2439 16),Z3666,(R u21 Z1133 21)⟩⟩,⟨⟨Z139,(R u101 (R u65 Z1698 65) 101),Z2797,Z3913⟩,⟨(R u106 (R u78 Z504 78) 106),(R u101 Z1941 101),(R u57 Z3111 57),Z4032⟩,⟨Z929,(R u108 (R u106 Z2252 106) 108),Z3500,Z4135⟩,⟨(R u96 Z1226 96),(R Z2589 u122 122),Z3756,(R u96 Z1226 96)⟩⟩,⟨⟨Z179,Z1771,Z2832,Z3933⟩,⟨(R u16 Z566 16),Z2016,(R Z3207 u122 122),(R Z4052 u91 91)⟩,⟨Z972,Z2325,Z3563,Z4152⟩,⟨(R (R Z1314 u28 28) u58 58),Z2674,Z3786,(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1452 21),Z2698,Z3854⟩,⟨(R u79 Z335 79),(R (R Z1843 u44 44) u52 52),Z2911,Z4000⟩,⟨(R u16 Z795 16),Z2056,Z3322,Z4090⟩,⟨(R u21 Z1080 21),Z2385,Z3641,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 (R u95 Z1633 95) 96),Z2769,Z3885⟩,⟨Z473,Z1905,(R u121 Z2943 121),(R Z4018 u91 91)⟩,⟨Z901,(R u108 (R u106 Z2158 106) 108),Z3436,(R Z4113 u127 127)⟩,⟨Z1189,(R Z2485 u80 80),Z3684,Z1189⟩⟩,⟨⟨Z155,Z1724,Z2802,(R Z3917 u127 127)⟩,⟨Z516,(R u37 Z1971 37),(R u57 Z3124 57),Z4038⟩,⟨Z933,(R u108 (R u106 Z2260 106) 108),Z3509,Z4139⟩,⟨(R u57 Z1239 57),Z2594,Z3761,(R u57 Z1239 57)⟩⟩,⟨⟨Z186,Z1775,Z2859,(R Z3937 u60 60)⟩,⟨(R Z612 u80 80),Z2023,(R (R (R Z3233 u31 31) u59 59) u64 64),(R Z4057 u91 91)⟩,⟨Z990,(R (R Z2351 u14 14) u42 42),Z3569,(R Z4156 u60 60)⟩,⟨(R Z1337 u122 122),Z2678,Z3792,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z1507,(R u37 (R u21 Z2719 21) 37),Z3873⟩,⟨(R Z400 u80 80),(R u37 Z1885 37),(R u57 Z2926 57),Z4004⟩,⟨(R u21 (R u1 Z847 1) 21),Z2064,Z3331,(R Z4098 u60 60)⟩,⟨(R u85 Z1106 85),Z2394,Z3653,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 (R u95 Z1641 95) 96),Z2777,Z3901⟩,⟨(R u106 (R u78 Z492 78) 106),(R u37 Z1910 37),(R u121 Z3028 121),Z4024⟩,⟨Z920,Z2185,Z3447,Z4127⟩,⟨Z1201,(R u121 Z2516 121),Z3721,Z1201⟩⟩,⟨⟨Z159,(R Z1737 u42 42),Z2811,Z3923⟩,⟨Z528,(R u101 Z1985 101),Z3178,Z4043⟩,⟨Z943,(R u108 (R u106 Z2264 106) 108),Z3515,Z4144⟩,⟨(R u57 Z1251 57),Z2630,Z3773,(R u57 Z1251 57)⟩⟩,⟨⟨Z193,Z1791,(R (R Z2880 u52 52) u64 64),Z3982⟩,⟨(R u79 (R u78 Z645 78) 79),Z2030,(R u96 Z3303 96),(R Z4061 u91 91)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u78 Z2365 78),Z3575,(R Z4160 u127 127)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),Z2682,Z3825,(R (R (R Z1363 u28 28) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 (R u78 Z1538 78) 96),(R u101 (R u85 Z2745 85) 101),Z3877⟩,⟨(R Z405 u80 80),(R u101 Z1891 101),(R u121 Z2935 121),Z4010⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 (R u106 Z2093 106) 121),Z3341,Z4105⟩,⟨(R u85 Z1111 85),(R u79 Z2417 79),Z3660,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u37 (R u1 Z1672 1) 37),Z2792,Z3906⟩,⟨Z499,(R u101 Z1934 101),(R u108 Z3098 108),Z4028⟩,⟨Z924,(R (R Z2195 u44 44) u59 59),Z3475,Z4131⟩,⟨Z1220,(R (R Z2565 u52 52) u58 58),Z3745,Z1220⟩⟩,⟨⟨Z173,(R u106 Z1758 106),Z2815,Z3928⟩,⟨(R u79 Z543 79),(R u101 Z1997 101),(R (R Z3184 u58 58) u64 64),(R Z4047 u60 60)⟩,⟨Z954,(R u37 Z2278 37),Z3522,Z4148⟩,⟨Z1305,Z2643,Z3780,Z1305⟩⟩,⟨⟨(R u78 Z288 78),Z1810,(R (R Z2885 u52 52) u64 64),(R Z3986 u91 91)⟩,⟨(R (R u78 Z719 78) u80 80),Z2045,(R u96 Z3308 96),Z4079⟩,⟨Z1040,(R u78 Z2370 78),Z3591,(R Z4164 u127 127)⟩,⟨(R u96 Z1431 96),Z2686,Z3829,(R u96 Z1431 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
