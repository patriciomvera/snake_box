import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2690981 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087473688) (lf 57349) (lf 57349)) (lf 123708011454609) (lf 5704818693) (lf 141302345441441)) (node (node (lf 756688309946753158) (lf 16912769148) (lf 756688309946753158) (lf 756688309946753158)) (lf 1433763) (lf 5302181903) (lf 139104127393965)) (node (node (lf 99516339658901) (lf 15772418144) (lf 99516339658901) (lf 99516339658901)) (lf 8855234388183685070992) (lf 9003002017000365523092) (lf 2056315)) (node (lf 103914386186389) (lf 103916399665309) (lf 139103322218701) (lf 3309863))) (node (node (node (lf 1409359877) (lf 13087506460) (lf 1409359877) (lf 1409359877)) (lf 99517413531813) (lf 712775) (lf 59380406452260)) (node (node (lf 113809185431687) (lf 116560312827956) (lf 113809185431687) (lf 113809185431687)) (lf 12684992677) (lf 7583965263) (lf 1974385)) (node (lf 47830433718291) (lf 134702322458773) (lf 119311441764505) (lf 68726725247036)) (node (lf 88521357615247) (lf 1564735) (lf 6510338135) (lf 3309887))) (node (node (node (lf 1105927) (lf 116558836432926) (lf 1105927) (lf 1105927)) (lf 10846892702916925472774) (lf 1695949) (lf 132506789388457)) (node (node (lf 6493974569610265067656) (lf 131954281152576) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 132505178579089) (lf 9445818464106941382832)) (node (lf 119307817394313) (lf 434201) (lf 14967070875) (lf 7382745150)) (node (lf 53328528793617) (lf 4362592305) (lf 123710025162911) (lf 3178861))) (node (node (node (lf 1677795335) (lf 1335363) (lf 1677795335) (lf 1677795335)) (lf 128104447402121) (lf 7315628109) (lf 62129722662957)) (node (node (lf 46731190509587) (lf 16913031292) (lf 46731190509587) (lf 46731190509587)) (lf 97318524493969) (lf 14698602707) (lf 2023603)) (node (lf 102815008776339) (lf 9224227824150620029082) (lf 68725718556749) (lf 3326211)) (node (lf 123705863954589) (lf 9445602264933595480224) (lf 53332622934048) (lf 13087408144)))) (node (node (node (node (lf 9518817198302440767492) (lf 125354526933016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 303139) (lf 97926681115943859833552900) (lf 9445746397716005126304)) (node (node (lf 86321394720901) (lf 13087604776) (lf 86321394720901) (lf 86321394720901)) (lf 1925307) (lf 14027448519) (lf 1957999)) (node (node (lf 117110136316053) (lf 15772450916) (lf 117110136316053) (lf 117110136316053)) (lf 1482931) (lf 51682885648454) (lf 1007707)) (node (lf 121508719763613) (lf 106115557138589) (lf 121510330736797) (lf 3244331))) (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (lf 125906229469349) (lf 5839052807) (lf 9003074085041039229124)) (node (node (lf 96217938911367) (lf 12080472116) (lf 96217938911367) (lf 96217938911367)) (lf 15906349229) (lf 62128917192781) (lf 62129789599792)) (node (lf 47830836371475) (lf 1098977826827436180) (lf 119311374647448) (lf 141304224522429)) (node (lf 122608365609119) (lf 4228341791) (lf 6510338079) (lf 3293509))) (node (node (node (lf 2617434119) (lf 10604077086) (lf 2617434119) (lf 2617434119)) (lf 11745419399) (lf 1695939) (lf 1925227)) (node (node (lf 7674638256168252850312) (lf 14362001475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 1080978823360118928) (lf 1007667)) (node (lf 118757524668552) (lf 1405158271601672216) (lf 53332555817045) (lf 141303419248833)) (node (lf 53328528777241) (lf 106115691421857) (lf 1008928926708973774) (lf 3252619))) (node (node (node (lf 2751602697) (lf 14362001443) (lf 2751602697) (lf 2751602697)) (lf 128104984289417) (lf 14832738501) (lf 68726792429645)) (node (node (lf 46732801155093) (lf 14227955796) (lf 46732801155093) (lf 46732801155093)) (lf 132503030849681) (lf 1744981) (lf 1859795)) (node (lf 981871590655615122) (lf 68723570860061) (lf 105180088500219139439820828) (lf 3178773)) (node (lf 106113677910161) (lf 565315) (lf 123710025212065) (lf 125353990062096)))) (node (node (node (node (lf 1597573) (lf 138548666662936) (lf 1597573) (lf 1597573)) (lf 1351843) (lf 125908377182341) (lf 827491)) (node (node (lf 112711552868493) (lf 125355600674856) (lf 112711552868493) (lf 112711552868493)) (lf 7315267629) (lf 14966972615) (lf 7584211023)) (node (node (lf 117110136283269) (lf 16108052592) (lf 117110136283269) (lf 117110136283269)) (lf 1466515) (lf 122610110881991) (lf 1135045110511911098)) (node (lf 8117288054694580748428) (lf 139101174472861) (lf 8265136760400524181660) (lf 3326257))) (node (node (node (lf 13221568645) (lf 138548935098396) (lf 13221568645) (lf 13221568645)) (lf 125905692565637) (lf 117661100425350) (lf 9003074083391570215076)) (node (node (lf 927837191354318991) (lf 12885450816) (lf 927837191354318991) (lf 927837191354318991)) (lf 3288719399) (lf 7583965201) (lf 132507057856689)) (node (lf 18143619768341) (lf 12752142502) (lf 6376104027) (lf 9445872513900345000124)) (node (lf 999903581619609754) (lf 106115691405471) (lf 6376054863) (lf 3260747))) (node (node (node (lf 11208302727) (lf 11274616867) (lf 11208302727) (lf 11208302727)) (lf 2751782921) (lf 1925339) (lf 1007723)) (node (node (lf 3422724115) (lf 15301640259) (lf 3422724115) (lf 3422724115)) (lf 62126769446959) (lf 5839167571) (lf 2023669)) (node (lf 32437673631771) (lf 8254906427) (lf 51133398294557) (lf 141303352131776)) (node (lf 35736342700049) (lf 141300197744801) (lf 1004422578034032798) (lf 85771570872336))) (node (node (node (lf 92918464454791) (lf 15301640227) (lf 92918464454791) (lf 92918464454791)) (lf 1044931881915957384) (lf 14832738445) (lf 110016824868412175078228012)) (node (node (lf 83417800140907063963435012) (lf 123159664394326) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751766673) (lf 46734747664404) (lf 16980549861)) (node (lf 1286173) (lf 68723839311901) (lf 139103322218715) (lf 3277079)) (node (lf 106113677893785) (lf 1614019) (lf 141302345490593) (lf 85772107743256)))) (node (node (node (node (lf 1335443) (lf 92369446043676) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 1026937276495052932) (lf 59930162274341)) (node (node (lf 918828892453732493) (lf 138549740404776) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879686309) (lf 14966972559) (lf 7449731119)) (node (lf 7822230218758660702340) (lf 3557072917) (lf 1108004270019068102) (lf 68727664902236)) (node (lf 34636831121435) (lf 139100905906333) (lf 1826911) (lf 3178813))) (node (node (node (lf 11074183301) (lf 98966650126366) (lf 11074183301) (lf 11074183301)) (lf 8412490009117514285188) (lf 4698177544) (lf 7382777926)) (node (node (lf 97316511015049) (lf 123158187999296) (lf 97316511015049) (lf 97316511015049)) (lf 7449468967) (lf 123709085573265) (lf 9445818464107210014928)) (node (lf 144128933447761928) (lf 16510337190) (lf 14832853203) (lf 7449862207)) (node (lf 1318945) (lf 12819325087) (lf 105784551419033653416149022) (lf 3178845))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 92919941079177) (lf 6241787981) (lf 2056427)) (node (node (lf 14161191059) (lf 1925315) (lf 14161191059) (lf 14161191059)) (lf 62125695639569) (lf 5839151123) (lf 2007219)) (node (lf 120407194837147) (lf 16845873339) (lf 53332555767837) (lf 3227907)) (node (lf 87045020344130017658339344) (lf 141300197630113) (lf 53332689952801) (lf 92368640737296))) (node (node (node (lf 92919001325701) (lf 1925283) (lf 92919001325701) (lf 92919001325701)) (lf 1433773) (lf 6376005711) (lf 139104396091597)) (node (node (lf 99516339626131) (lf 131955757547606) (lf 99516339626131) (lf 99516339626131)) (lf 132503030800529) (lf 9003002018649834406084) (lf 16443547829)) (node (lf 88521223397525) (lf 95507501207548606221221916) (lf 139103053766813) (lf 3326245)) (node (lf 123708011454621) (lf 1613893) (lf 141302345474257) (lf 92369177608216))))) (node (node (node (node (node (lf 548869) (lf 116558433779736) (lf 548869) (lf 548869)) (lf 7084274890716363292816) (lf 6778560517) (lf 9445746397716005191888)) (node (node (lf 756688309946753156) (lf 98967321215016) (lf 756688309946753156) (lf 756688309946753156)) (lf 1532079) (lf 7449862223) (lf 8855504637150434525356)) (node (node (lf 117108525703317) (lf 131956428636256) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827497320592) (lf 9003002018649834291348) (lf 1024123)) (node (lf 121506572230797) (lf 139100906021045) (lf 123709890863261) (lf 3326247))) (node (node (node (lf 4630585349) (lf 116558702215196) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 5839052807) (lf 130307497681061)) (node (node (lf 96217938927759) (lf 117659824472116) (lf 96217938927759) (lf 96217938927759)) (lf 11611185293) (lf 62128917192783) (lf 62129856946257)) (node (lf 17044108140551) (lf 846776247694688404) (lf 123709622509721) (lf 141304224768189)) (node (lf 105014166282395) (lf 4362592315) (lf 53332690001951) (lf 3350935))) (node (node (node (lf 1543577607) (lf 117658348077086) (lf 1543577607) (lf 1543577607)) (lf 11745435815) (lf 1679555) (lf 16108036324)) (node (node (lf 7674566190327676371080) (lf 138551351017536) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745419407) (lf 132506252353681) (lf 9445818463007429755056)) (node (lf 87971199090824) (lf 532521) (lf 16846119067) (lf 141304224686305)) (node (lf 53330676293663) (lf 35738356162593) (lf 123710025097375) (lf 3309933))) (node (node (node (lf 1140924421) (lf 1597603) (lf 1140924421) (lf 1140924421)) (lf 97318121808009) (lf 14027432133) (lf 68727060930637)) (node (node (lf 46732801122323) (lf 117661971955796) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 14430134419) (lf 2056419)) (node (lf 120407194820755) (lf 1548349) (lf 51132995575837) (lf 3350935)) (node (lf 88521357598865) (lf 1153027620231053472) (lf 53332622835744) (lf 116557896908816)))) (node (node (node (node (lf 1106053) (lf 10201423896) (lf 1106053) (lf 1106053)) (lf 319523) (lf 125908377247941) (lf 9445746397715736690848)) (node (node (lf 95117487743109) (lf 116559507521576) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064430754) (lf 14966989007) (lf 925807)) (node (node (lf 99516339626117) (lf 131956697071716) (lf 99516339626117) (lf 99516339626117)) (lf 12550840499) (lf 51682885648406) (lf 1007675)) (node (lf 103914386137229) (lf 139101174472885) (lf 139103053717661) (lf 3309867))) (node (node (node (lf 9463472261) (lf 10469859356) (lf 9463472261) (lf 9463472261)) (lf 125905424130181) (lf 118211393151111) (lf 9003074085041039229092)) (node (node (lf 113810124955783) (lf 15772057652) (lf 113810124955783) (lf 113810124955783)) (lf 15906218125) (lf 53331750395921) (lf 62129655382064)) (node (lf 47830836371463) (lf 9002857884217955877012) (lf 123159866687640) (lf 139104127525053)) (node (lf 122608365592719) (lf 4228243487) (lf 6376087639) (lf 3162443))) (node (node (node (lf 4764917767) (lf 15771877406) (lf 4764917767) (lf 4764917767)) (lf 783718705347707014) (lf 1794255) (lf 893035)) (node (node (lf 7674638256168252833928) (lf 14362894422) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452239) (lf 1080987069898670224) (lf 811091)) (node (lf 118757994471560) (lf 1531963) (lf 68725987057755) (lf 141304157569248)) (node (lf 35736342732817) (lf 141300197744829) (lf 1008928926708973726) (lf 3187075))) (node (node (node (lf 2751668233) (lf 14362632278) (lf 2751668233) (lf 2751668233)) (lf 792726454291169416) (lf 15906480325) (lf 68726792429613)) (node (node (lf 46731190509573) (lf 15772319828) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766697) (lf 51132995510293) (lf 1859763)) (node (lf 981886983952629915) (lf 68723839311925) (lf 105181121531399715726917660) (lf 3293461)) (node (lf 123705863954577) (lf 581699) (lf 141302345490649) (lf 15771762704)))) (node (node (node (node (lf 1204359) (lf 86871887822876) (lf 1204359) (lf 1204359)) (lf 1368227) (lf 1026937276964839618) (lf 1053967672365564066)) (node (node (lf 95118293049477) (lf 11275165736) (lf 95118293049477) (lf 95118293049477)) (lf 4094009381) (lf 16040714439) (lf 7584210991)) (node (node (lf 6641530511650192507012) (lf 16912449643) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550824083) (lf 9076798002144061571270) (lf 2072701)) (node (lf 8117414157133615939732) (lf 103915996946589) (lf 9298167940976811344028) (lf 3309875))) (node (node (node (lf 10000375941) (lf 10603487262) (lf 10000375941) (lf 10000375941)) (lf 125906229436549) (lf 5436399685) (lf 9003074085041038983332)) (node (node (lf 927837191354310790) (lf 13087801408) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228259887) (lf 62128917192721) (lf 132507057660081)) (node (lf 13745439023113) (lf 135252682358950) (lf 6376087635) (lf 9445872513899808129212)) (node (lf 8191210140627843104910) (lf 12953575599) (lf 52232641437727) (lf 3293515))) (node (node (node (lf 13355786375) (lf 11275624488) (lf 13355786375) (lf 13355786375)) (lf 3288670245) (lf 1053962173398220994) (lf 1941739)) (node (node (lf 3422740499) (lf 15302418532) (lf 3422740499) (lf 3422740499)) (lf 62125695688721) (lf 6107603027) (lf 2056437)) (node (lf 50029859676187) (lf 4501284810151336230938) (lf 68725718605853) (lf 3162371)) (node (lf 53328528744465) (lf 106115557105825) (lf 1843297) (lf 86871082516496))) (node (node (node (lf 92919001325703) (lf 15302156388) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915941000) (lf 15906480269) (lf 139104396091621)) (node (node (lf 86321931657363) (lf 125358687682646) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607917) (lf 50583239688212) (lf 16980549845)) (node (lf 33537319477275) (lf 68723570810925) (lf 123709890977949) (lf 3326231)) (node (lf 123705863938201) (lf 1630403) (lf 123709890961617) (lf 86871619387416)))) (node (node (node (node (lf 1597587) (lf 98966515908636) (lf 1597587) (lf 1597587)) (lf 55528894308389) (lf 1630279) (lf 59380406698052)) (node (node (lf 918828892453707908) (lf 105565196386356) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685025453) (lf 8781650092566125265038) (lf 132507191861423)) (node (lf 7822230220957683957892) (lf 33538661720085) (lf 1108007568621101254) (lf 68727664902204)) (node (lf 52231030448159) (lf 7084401006900703232156) (lf 6510338139) (lf 3309885))) (node (node (node (lf 13221666949) (lf 105563719991326) (lf 13221666949) (lf 13221666949)) (lf 8412526040113556504708) (lf 5369282568) (lf 7382777894)) (node (node (lf 114908697059465) (lf 125357211287616) (lf 114908697059465) (lf 114908697059465)) (lf 7449600047) (lf 132505178595473) (lf 9445818464107210014896)) (node (lf 88520954912905) (lf 135252682358950) (lf 16846135515) (lf 8188182622)) (node (lf 53328528793629) (lf 12819226783) (lf 123710025195735) (lf 3277149))) (node (node (node (lf 891803995215036551) (lf 12886237248) (lf 891803995215036551) (lf 891803995215036551)) (lf 128104447402149) (lf 7315529805) (lf 1941613)) (node (node (lf 945853788618653843) (lf 16107044931) (lf 945853788618653843) (lf 945853788618653843)) (lf 62126769446929) (lf 14430150867) (lf 2056439)) (node (lf 102814874558611) (lf 12819325083) (lf 68725987057741) (lf 3252619)) (node (lf 88521357631641) (lf 869299194305052832) (lf 53332555735073) (lf 98965710602256))) (node (node (node (lf 92919001391241) (lf 16107044899) (lf 92919001391241) (lf 92919001391241)) (lf 1417379) (lf 7449747535) (lf 139104396091565)) (node (node (lf 117108525670547) (lf 138552827412566) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607889) (lf 8117540287063797563540) (lf 16443416757)) (node (lf 103914654638235) (lf 106115557187765) (lf 123709890928845) (lf 3162407)) (node (lf 106113677861009) (lf 5704884293) (lf 123709890896033) (lf 98966247473176))))) (node (node (node (node (node (lf 548871) (lf 117657945423896) (lf 548871) (lf 548871)) (lf 8265006124671624773776) (lf 55531042086981) (lf 8302034753247350751392)) (node (node (lf 15944059559941) (lf 105564391079976) (lf 15944059559941) (lf 15944059559941)) (lf 1925295) (lf 7449731087) (lf 9298240007368015970476)) (node (node (lf 99516071190661) (lf 138553498501216) (lf 99516071190661) (lf 99516071190661)) (lf 3959840787) (lf 1761367) (lf 8389615707)) (node (lf 121508719730843) (lf 139100906021021) (lf 139103322218653) (lf 3162411))) (node (node (node (lf 2483200005) (lf 117658213859356) (lf 2483200005) (lf 2483200005)) (lf 125905692598437) (lf 581639) (lf 128108474179749)) (node (node (lf 113810124972175) (lf 123157382692916) (lf 113810124972175) (lf 113810124972175)) (lf 15906218149) (lf 6510223437) (lf 62129789829200)) (node (lf 47830836387863) (lf 1098981675319574692) (lf 123709622493337) (lf 141304224719069)) (node (lf 122606352326811) (lf 4362592303) (lf 6510338127) (lf 3178821))) (node (node (node (lf 2617319431) (lf 123155906297886) (lf 2617319431) (lf 2617319431)) (lf 96218610196615) (lf 1794253) (lf 15638233256)) (node (node (lf 7674638247921714299016) (lf 14227767363) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 1080987069898670284) (lf 1007715)) (node (lf 972865490711117960) (lf 532505) (lf 9224371956933029675162) (lf 141304224686273)) (node (lf 18143888220177) (lf 292768064666468384) (lf 122610245099679) (lf 3342701))) (node (node (node (lf 1677795333) (lf 14227767331) (lf 1677795333) (lf 1677795333)) (lf 128104984289445) (lf 14832771277) (lf 68727060930605)) (node (node (lf 46731190542357) (lf 123159530176596) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783057) (lf 14698569875) (lf 2056403)) (node (lf 120409073901723) (lf 68723839311931) (lf 68725718556701) (lf 3211529)) (node (lf 106113677910169) (lf 1153027620096835744) (lf 53332488618016) (lf 117657408552976)))) (node (node (node (node (lf 1204357) (lf 15771828248) (lf 1204357) (lf 1204357)) (lf 417827) (lf 117111747289221) (lf 9445746396616225063072)) (node (node (lf 95118293082253) (lf 117659019165736) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 16040730831) (lf 7584211023)) (node (node (lf 117108525670533) (lf 138553766936676) (lf 117108525670533) (lf 117108525670533)) (lf 12148170899) (lf 47834259308566) (lf 16980599003)) (node (lf 121506572181645) (lf 106115557073053) (lf 139103053652125) (lf 3326251))) (node (node (node (lf 10000343173) (lf 15771861020) (lf 10000343173) (lf 10000343173)) (lf 99517413499013) (lf 117661570228418) (lf 8707908163813707907236)) (node (node (lf 113811198828687) (lf 131953475846196) (lf 113811198828687) (lf 113811198828687)) (lf 8707709976289488437388) (lf 7584096337) (lf 132507192107217)) (node (lf 10256524826167014998022) (lf 1098981675319459988) (lf 123159866671256) (lf 9445872513900345131228)) (node (lf 855771900802187406) (lf 11732417495893935505438) (lf 52232909938719) (lf 3195211))) (node (node (node (lf 4765048839) (lf 131951999451166) (lf 4765048839) (lf 4765048839)) (lf 1384489) (lf 1925327) (lf 909419)) (node (node (lf 1204243) (lf 15033172035) (lf 1204243) (lf 1204243)) (lf 8781505959783715618958) (lf 1080987069898653840) (lf 679987)) (node (lf 972865490711117960) (lf 4228358203) (lf 53332555816989) (lf 141304157569216)) (node (lf 53328528777233) (lf 106115691323553) (lf 1008928926708908190) (lf 3219847))) (node (node (node (lf 79790579942186610048679940) (lf 15033172003) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1044931881915957412) (lf 13758931085) (lf 110016382146554406048989228)) (node (node (lf 46732801187861) (lf 131955623329876) (lf 46732801187861) (lf 46732801187861)) (lf 97318390276241) (lf 50583239802948) (lf 1728691)) (node (lf 981886983818403986) (lf 35738221912093) (lf 105181121517887267174711324) (lf 3326229)) (node (lf 123708011454623) (lf 680003) (lf 123710025179297) (lf 131951059927056)))) (node (node (node (node (lf 1335431) (lf 10469269532) (lf 1335431) (lf 1335431)) (lf 1466531) (lf 954875284410613892) (lf 1876069)) (node (node (lf 112711552966797) (lf 15771959336) (lf 112711552966797) (lf 112711552966797)) (lf 7315234853) (lf 13893165199) (lf 909391)) (node (node (lf 7822122132367603810436) (lf 16913358972) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 999917878962176198) (lf 68727732019293)) (node (lf 8117414157133615890572) (lf 139100905971885) (lf 9298167940976811278492) (lf 3326259))) (node (node (node (lf 11074117765) (lf 10940039198) (lf 11074117765) (lf 11074117765)) (lf 6641602578041397330052) (lf 4765294601) (lf 7449894983)) (node (node (lf 1187857) (lf 116561118134336) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 101553901350691461298487312) (lf 141303419314385)) (node (lf 18143619768329) (lf 16510337202) (lf 4501428942933745877018) (lf 9335178535360133824700)) (node (lf 999903581619609742) (lf 12953575583) (lf 6376054815) (lf 3342667))) (node (node (node (lf 11208351879) (lf 12080021539) (lf 11208351879) (lf 11208351879)) (lf 216195324652584968) (lf 1679437) (lf 1958123)) (node (node (lf 3025491222364862709779) (lf 1925187) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416605713) (lf 5704933395) (lf 2007267)) (node (lf 87421711769747) (lf 12819341499) (lf 53332555767885) (lf 3187075)) (node (lf 53330676293657) (lf 141300197728433) (lf 53332690051153) (lf 9663963152))) (node (node (node (lf 84122371432581) (lf 1925155) (lf 84122371432581) (lf 84122371432581)) (lf 368675) (lf 1695823) (lf 132507057823949)) (node (node (lf 99516071190675) (lf 14362173526) (lf 99516071190675) (lf 99516071190675)) (lf 106114751733905) (lf 121510599237781) (lf 16980549813)) (node (lf 2213753419977885646860) (lf 68723570810909) (lf 139103053766869) (lf 3211553)) (node (lf 106113677893777) (lf 1728707) (lf 141302345474265) (lf 10200834072)))) (node (node (node (node (lf 873787397950718084) (lf 105563585773596) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894341157) (lf 5839118407) (lf 59380406698020)) (node (node (lf 87420906365063) (lf 12080144436) (lf 87420906365063) (lf 87420906365063)) (lf 11879686285) (lf 1712209) (lf 131957436268718)) (node (lf 7822230220957885309060) (lf 270245118056103956) (lf 1108007568553951430) (lf 68727664771132)) (node (lf 52228882915351) (lf 9298023808194401632412) (lf 53332690034719) (lf 3211583))) (node (node (node (lf 13221798021) (lf 10603749406) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 5369266184) (lf 6577242150)) (node (node (lf 97316510998665) (lf 12885778496) (lf 97316510998665) (lf 97316510998665)) (lf 11879702695) (lf 132506252353741) (lf 8892402629997261095088)) (node (lf 119307817394325) (lf 532533) (lf 14832853147) (lf 8188182590)) (node (lf 35736342749209) (lf 864796144299262110) (lf 123710025195679) (lf 3211615))) (node (node (node (lf 1122313) (lf 548899) (lf 1122313) (lf 1122313)) (lf 97318121824393) (lf 6241755205) (lf 68727060930661)) (node (node (lf 1220629) (lf 16107724912) (lf 1220629) (lf 1220629)) (lf 91880723694654925561987088) (lf 14698586323) (lf 2023651)) (node (lf 120407060603027) (lf 16845889723) (lf 53332555702301) (lf 3260675)) (node (lf 88521357631633) (lf 1153027620231151792) (lf 53332622934096) (lf 105562780467216))) (node (node (node (lf 756683911430455428) (lf 16107462768) (lf 756683911430455428) (lf 756683911430455428)) (lf 1532077) (lf 6375989319) (lf 139104127590605)) (node (node (lf 117110136283283) (lf 125359358771296) (lf 117110136283283) (lf 117110136283283)) (lf 7084346957107568115856) (lf 9003002018649834406036) (lf 1135041811574325428)) (node (lf 121506840682651) (lf 106115557187741) (lf 139103322218709) (lf 3211559)) (node (lf 123705863905425) (lf 6778626117) (lf 141302345474209) (lf 105563317338136))))) (node (node (node (node (node (lf 548883) (lf 123155503644696) (lf 548883) (lf 548883)) (lf 1335331) (lf 55531042021381) (lf 9445746397716005191840)) (node (node (lf 24740957921293) (lf 11274838056) (lf 24740957921293) (lf 24740957921293)) (lf 1532067) (lf 4058707078566841466894) (lf 9298226494919463764140)) (node (node (lf 117108257235077) (lf 15301697636) (lf 117108257235077) (lf 117108257235077)) (lf 11289668610479358230546) (lf 52232641372183) (lf 8389615675)) (node (lf 121506840682645) (lf 106115557138605) (lf 139103053717709) (lf 3195179))) (node (node (node (lf 4630683653) (lf 123155772080156) (lf 4630683653) (lf 4630683653)) (lf 99517145063557) (lf 5839118407) (lf 130307497435301)) (node (node (lf 113811198713999) (lf 125356405981236) (lf 113811198713999) (lf 113811198713999)) (lf 12684992653) (lf 7583965261) (lf 62129789829168)) (node (lf 47830433718279) (lf 1098981675319574676) (lf 123159866687700) (lf 141304224653533)) (node (lf 122606352326799) (lf 4362592287) (lf 53332689936415) (lf 3227973))) (node (node (node (lf 4764803079) (lf 125354929586206) (lf 4764803079) (lf 4764803079)) (lf 11342766215) (lf 1925325) (lf 16108036264)) (node (node (lf 7674638256168252850316) (lf 14228676692) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226767) (lf 1008921229322190992) (lf 1007699)) (node (lf 118757994471572) (lf 335897) (lf 1810525) (lf 141304224555201)) (node (lf 35736342732825) (lf 106115691421873) (lf 122609976598687) (lf 3285391))) (node (node (node (lf 1677860873) (lf 14228414548) (lf 1677860873) (lf 1677860873)) (lf 128104447385737) (lf 15906513101) (lf 62129722466349)) (node (node (lf 46730922074117) (lf 125358553464916) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607919) (lf 8043744303020015894674) (lf 2056371)) (node (lf 837756402579759250) (lf 68723570860085) (lf 68725718491165) (lf 3293449)) (node (lf 123705863954585) (lf 1597507) (lf 141302345490653) (lf 123154966773776)))) (node (node (node (node (lf 1335429) (lf 131951596797976) (lf 1335429) (lf 1335429)) (lf 811043) (lf 125907840311429) (lf 1859683)) (node (node (lf 112710479126669) (lf 123156577386536) (lf 112710479126669) (lf 112710479126669)) (lf 3288703013) (lf 14027448463) (lf 7584210991)) (node (node (lf 117110136348821) (lf 16107044971) (lf 117110136348821) (lf 117110136348821)) (lf 1532083) (lf 51682885550102) (lf 16980598971)) (node (lf 6936696433977169445004) (lf 139101174472877) (lf 9298167940976811344076) (lf 3178801))) (node (node (node (lf 11074084997) (lf 131951865233436) (lf 11074084997) (lf 11074084997)) (lf 125906229502117) (lf 113263053914246) (lf 9003056068993060733092)) (node (node (lf 927837190414786694) (lf 138550545711156) (lf 927837190414786694) (lf 927837190414786694)) (lf 1433647) (lf 6510223377) (lf 132507057856721)) (node (lf 1253401) (lf 16577454247) (lf 1794139) (lf 9445872513900345131196)) (node (lf 999887088878043278) (lf 12953575611) (lf 6376087583) (lf 3244363))) (node (node (node (lf 9597689991) (lf 138549069316126) (lf 9597689991) (lf 9597689991)) (lf 2751782949) (lf 1794243) (lf 876643)) (node (node (lf 1543675923) (lf 15033983072) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 1728595) (lf 67076786634802)) (node (lf 17044376608787) (lf 4228341811) (lf 68725718605909) (lf 141304157438144)) (node (lf 53330676293661) (lf 141300197744817) (lf 1008928926440472734) (lf 83572547584016))) (node (node (node (lf 84122371432583) (lf 15033720928) (lf 84122371432583) (lf 84122371432583)) (lf 1044928033423917192) (lf 15906611405) (lf 110016824881924623630434348)) (node (node (lf 46732801122309) (lf 138552693194836) (lf 46732801122309) (lf 46732801122309)) (lf 132503030833321) (lf 50583239802900) (lf 9224480056518695862450)) (node (lf 981886983952621714) (lf 68723839311917) (lf 123709890978005) (lf 3211543)) (node (lf 88521223381137) (lf 811075) (lf 123710025113761) (lf 138548129792016)))) (node (node (node (node (lf 1597575) (lf 10940022812) (lf 1597575) (lf 1597575)) (lf 1859747) (lf 1026932878448541828) (lf 59930162520133)) (node (node (lf 918828891648401540) (lf 131952670539816) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315365933) (lf 16040845519) (lf 909359)) (node (node (lf 7822230220957885309074) (lf 138554572243056) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 33538661834773) (lf 1108007568621101266) (lf 68726792364093)) (node (lf 1302559) (lf 139100905971869) (lf 9298167940976408625308) (lf 3178809))) (node (node (node (lf 13221601413) (lf 92369580261406) (lf 13221601413) (lf 13221601413)) (lf 8412526040113757855906) (lf 5369282628) (lf 6644359207)) (node (node (lf 114908697059469) (lf 117660629778496) (lf 114908697059469) (lf 114908697059469)) (lf 4228243495) (lf 132506252353743) (lf 141303419314353)) (node (lf 1677893641) (lf 16510238886) (lf 14967087323) (lf 9445872510601273245884)) (node (lf 999903581552459918) (lf 106115691307167) (lf 6375989279) (lf 3178833))) (node (node (node (lf 13355835527) (lf 12080930868) (lf 13355835527) (lf 13355835527)) (lf 97318121824421) (lf 5436448837) (lf 1925347)) (node (node (lf 10403094675) (lf 1597547) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 6107619411) (lf 2007251)) (node (lf 102815008792731) (lf 12685107355) (lf 68725987057749) (lf 3195139)) (node (lf 53330676293649) (lf 141300197728417) (lf 53332690051105) (lf 10939924496))) (node (node (node (lf 92918464454789) (lf 1335403) (lf 92918464454789) (lf 92918464454789)) (lf 10994736881380318609442) (lf 5436465223) (lf 132507057823917)) (node (node (lf 117108257235091) (lf 15772336214) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607913) (lf 121510330671253) (lf 16443547861)) (node (lf 3394471143134332092428) (lf 68723570745373) (lf 121510733455517) (lf 3309861)) (node (lf 123705863938193) (lf 1859779) (lf 123709890961569) (lf 10939990040)))) (node (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (lf 88253503491431971867082756) (lf 647239) (lf 55531914428452)) (node (node (lf 96216999387271) (lf 13087703092) (lf 96216999387271) (lf 96216999387271)) (lf 15906250925) (lf 6510223439) (lf 131407344681134)) (node (lf 17044108140563) (lf 103915996881045) (lf 123709622509781) (lf 563017030879117372)) (node (lf 52231030431767) (lf 9298010295745849426076) (lf 53332690001999) (lf 3244351))) (node (node (node (lf 7231862348606289805445) (lf 13087522846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3154436103) (lf 12175328519692063703106) (lf 7382548518)) (node (node (lf 114909770817673) (lf 15772155968) (lf 114909770817673) (lf 114909770817673)) (lf 12819243183) (lf 123709085556881) (lf 9445818464107209818288)) (node (lf 119307280490633) (lf 434217) (lf 14967070931) (lf 8188051518)) (node (lf 53328528793625) (lf 1581121) (lf 123710025162959) (lf 3318163))) (node (node (node (lf 13745036271623) (lf 1597475) (lf 13745036271623) (lf 13745036271623)) (lf 128104984289447) (lf 7315497029) (lf 62129722662989)) (node (node (lf 46730922074131) (lf 16912449603) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783081) (lf 14295916691) (lf 2023635)) (node (lf 120409073885339) (lf 12550824091) (lf 68725987057693) (lf 3293443)) (node (lf 106113677910173) (lf 1153027620231151776) (lf 436900847076114464) (lf 9664225296))) (node (node (node (lf 756688309476966532) (lf 16912449571) (lf 756688309476966532) (lf 756688309476966532)) (lf 1925293) (lf 7449731143) (lf 139104127590573)) (node (node (lf 86321931657349) (lf 15033262176) (lf 86321931657349) (lf 86321931657349)) (lf 8855301943827497320616) (lf 9002984002601856041108) (lf 2023639)) (node (lf 86322065875085) (lf 139101174472891) (lf 123709890928797) (lf 3227943)) (node (lf 123708011454617) (lf 6778691653) (lf 141302345441489) (lf 10201096216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7248cc4210a11 0xce248dc06f00ea 0xcb2198c3310dc2 0xe4c191c3230db2) (w 0xcd219cc10b045a 0x89c191491d8612 0x1c0c39f491f8216 0x248e268850a9243)) (q (w 0x249638c86c709d9 0x249e32e83ff0c41 0x1cca494c6c70e7d 0xc9a399c7370da6) (w 0x156c2f047378712 0x18b436a86329257 0x18ce345873c8c5b 0x114c04d80a10189))) (q (q (w 0x19cc01d8416925b 0x1c3439684f909fa 0x59a497c4dd0de6 0x114a0bcc17901ae) (w 0x13ea2e1c5c30b7a 0x13f227dc5030dae 0x140e379872d0dca 0x72498c4d109dd)) (q (w 0x1c72499c0f5020a 0x1b7c28d49358e06 0x1b4419345158a2a 0x22bc33988a6926f) (w 0x1b6c3964939915a 0x230c0f6884e9277 0x79c0a5493d920a 0xec41db828a927f)))) (q (q (q (w 0x250e0f2814a9283 0x13f24a2c6110c71 0x1f343d649478212 0x7fc0f288449293) (w 0x223a4a6c14b1297 0x14224a7c88b0a4a 0x253445c495189a2 0x7fc0f3883a929b)) (q (w 0x187a4a6c14b129a 0x1bfc19a49538d96 0x255e381873a92ab 0x1cea4acc5c10a2d) (w 0x2576284895b8d8e 0x251a4afc7030e79 0x242414549618df6 0x258e10882210452))) (q (q (w 0x204a4b2c70f06c1 0x1dbc096496783e2 0x25a60ed81ac8edf 0x208a4b5c2210515) (w 0xa2a4b6c81b0212 0xbdc1f2496f85d6 0x25ce0ed81ae92e3 0x220a4bac4730e69)) (q (w 0x1cca4bbc88b0212 0x1b9c39749798ce6 0x4240a4497b8db2 0x23bc08488ae92fb) (w 0x1bd437988a092ff 0x22b408488ec9303 0x1e2c3df87b29307 0xcda4c2c277087e))))) (q (q (q (q (w 0xc341934987848e 0x724c5c0fd1313 0x12144ae498d81fa 0xbdc1ee44818902) (w 0x263e1108322890b 0x1cc24c8c3a10669 0x265637a89938716 0x1e3613b87630f19)) (q (w 0x13f24cbc6d70a31 0x91c198499989b6 0xcd24cec3b51337 0x91c02d499f8622) (w 0xe5c37a87309343 0x269633d828a9347 0x5124d3c70f0515 0x40c45049a983b6))) (q (q (w 0x13f24b6c96d0202 0xc9a4d5c58b0de6 0x1d8c3b949ad8612 0x26be14c828a8ee7) (w 0x26c62c686790e65 0x1bcc4d9c397064d 0x90c19849b5821e 0x22940ff889a936f)) (q (w 0x23940ff88b49373 0x23c40ff88b69377 0x26fe17b8272937b 0x27060f981f11171) (w 0x21124e1c5f10e61 0x9ba4e2c1f303b6 0x1cca4e3c2110426 0x170428a49c98cb6)))) (q (q (q (w 0x2736384873e9397 0x273e36f86ed066d 0x15124e8c6c90e7d 0x160430149d38e1a) (w 0x1e2e3c5827693ab 0x1a7a4ebc68b0e81 0x1b6439649d98926 0x13940ae854493b7)) (q (w 0x277e17b83e293bb 0x27860f881010299 0x20fe41a883f0039 0x8544f1c6ff066d) (w 0x1bd44d949e58426 0xe441f249e78612 0x4444c649e983e2 0x27ae2af871c931b))) (q (q (w 0x1c724f6c7030e35 0xaf41ed49ef8a8e 0x3cc00e49f18582 0x3740a449f381fe) (w 0x27de0bf80c093eb 0x10da4fcc5a10a11 0x1f243ac49fb87f2 0x27fe38886ee93fb)) (q (w 0x1402500c3950515 0xe0c5004a038a8e 0x244fe87ae9403 0x25ac19449fd887e) (w 0x2816362861c92d7 0x281e0ac85790a89 0x282639a83630789 0xe161c283990515)))))) (q (q (q (q (q (w 0x36a1ccc7630ec1 0x1b2c30d4761861a 0xa2a505c4ed0ec7 0xca419383b90542) (w 0x2622506c309123a 0x3e44f3498981f2 0x284608589e6941f 0x1bba509c7030e31)) (q (w 0x3b42774a158e1a 0x12b42f14a178ab2 0x86e10d861e9433 0x22ea50dc3af07bd) (w 0x199438d4a1d87fe 0xf8c1c68940943f 0x178a510c1df07ca 0xffc2764a238966))) (q (q (w 0x289e072881a944b 0x1d663ad87590011 0x1d6e16082bd07b9 0x1aec36084670d0d) (w 0x28ae24e86c09453 0x210a516c1570361 0x229a517c5a10b52 0x117c38c4a3187fe)) (q (w 0x28d601e84189467 0x1bba51bc3090649 0xe8439e4a3986ba 0x28f617a80ca9477) (w 0x18ba51fc22f146d 0x12b421b4a4187f2 0x1e263c482769487 0x10fa522c6c50c35)))) (q (q (q (w 0xdec14547af8f5e 0x292610c8322948f 0xe041454a4b8c3e 0x22fc40e83818726) (w 0x1b9c1ac896a949b 0x1b1c38e43598cb2 0x10da527c4ed12d7 0xe41934a5187fe)) (q (w 0x1fe017807e94a7 0x9ca52ac2a1064d 0x3a45134a57805a 0x296633f862a944f) (w 0x296e0ea81c91039 0x2252ec55509d9 0xf6a3a9c7550ea6 0x15642774755876a))) (q (q (w 0x15642f04a5f9062 0x298e0e485e094c3 0xd82532c1e907b5 0x197438c4a67861e) (w 0x29ae36c833494d3 0x13ea536c2f1018d 0x16844464a6f8822 0x137c18886ee94e3)) (q (w 0x3ec0aa80da94e7 0x20e253ac4df0622 0x1c0c38f4a77836a 0x29e62ac88308e3f) (w 0x29ee0aa815b0779 0x6b253ec58b09f9 0x78c0a54a7f82aa 0x2a0e0dd85e09503))))) (q (q (q (q (w 0x145a542ca1d09d9 0x151c38c4a8789b6 0x19941b9871a9513 0x10fc4a487bc9517) (w 0x25261ba881c8f7b 0xe72523c387148d 0x136c27f4a8d8542 0x2a4627186ee951f)) (q (w 0x2a4e2da83a70e7d 0x3b454ac5651261 0x2a6616180b2952f 0xf9408582990471) (w 0x7e41c48327064a 0x10842da850e9537 0x14343658638953b 0x2a861848336953f))) (q (q (w 0xf8c1ef82e5148d 0x1b9c14c83249547 0x13ba552c29f0e5e 0xe449b4aa78aca) (w 0x2aa63688309146e 0xcc2555c0a30191 0x1a2c39d4aad876a 0xef2558c703155f)) (q (w 0xcca559c27904fa 0x7e41cf4ab58db2 0x294c51b4ab787c6 0x1bfc271851894a7) (w 0xffc4a984f09573 0x14742f685189577 0x2af636287188bdb 0x8e455fc40b09f1)))) (q (q (q (w 0xa642f585e70b86 0x7b41ef83db036a 0x12e425f84528b87 0xd840bf815f0186) (w 0x1d2414c83010516 0x4540fc83df07b6 0x9245238a37064e 0x4c005805100aa)) (q (w 0x291a0bfc3090426 0xa2a560c38b122a 0x13c21bec37d071a 0x1a2c31f4ac3943a) (w 0x18ea563c421158b 0x8e41924ac98c22 0xf92565c27d0616 0x16419b4acd83f2))) (q (q (w 0x2b461518194959f 0x2b4e34a86971309 0x18f256ac5651269 0xf411c4ad78d96) (w 0x2b6e160824a95b3 0x2b7637689cf066a 0x1aa256fc3750639 0x2b3c56d4ae18962)) (q (w 0x2b6e28c8337066a 0x1844571c68b0c75 0x534017832895cb 0x1a2c31c4ae7820a) (w 0x2bae1ff861e95d3 0xf8c1f283b306f9 0xa2c1be8a1a95db 0x2bbe57682f305ce))))))) (q (q (q (q (q (q (w 0x18e2578c68b0d4d 0x8f41984af38d8a 0x1974127861c95eb 0x2502127c61115ca) (w 0x2bde1ef83e505e6 0x1c6a56dc9e515b5 0x16d44274af98cba 0x8f419b4afb91f6)) (q (w 0x144016807c95fb 0x2bfe0a58147066e 0x2072580c6c50e7d 0xb40a34b03952e) (w 0x2c0c45a4b058296 0x216c459810713e6 0xc9c1aa8a8c93e7 0x4041914a8d8652))) (q (q (w 0x51c07a891a9607 0x10f2583c1fd0296 0x2c2e0348b098962 0x2504586c2bd07c5) (w 0x2502587c387148e 0x2c461ef83e505e2 0x250417280a30599 0x2c441c38a47161e)) (q (w 0x2c4e3738326961f 0x13c42a380dd0e62 0xbcc1454b1589da 0xf7c1f283af0766) (w 0x15941ff8a4e962f 0x28a434486389633 0x1084407874905ce 0x2014322824f0c22)))) (q (q (q (w 0x93458c88030a3e 0xe243f8838706c6 0x20443fb880d148e 0x185419f87fb0716) (w 0x18943a486ba9453 0x1a2c1948501101e 0x92415e863f131a 0x20043fb823d058a)) (q (w 0x196c40483310612 0x200c38d8a290842 0x201449a85470aca 0x247436886df0dfe) (w 0xe243f883630e06 0x1fdc4068a470766 0xcfc3fd838b1022 0x2c66210850e9453))) (q (q (w 0x24d258dc3b30661 0x263427e8b1d8a8e 0x2b544018b1b0492 0x20043fb86d10dbe) (w 0x2474408833f0ff6 0xecc1c487f106c6 0xe2c3fb880d148e 0x2636514833f0ff6)) (q (w 0x1bfc40285b50e75 0x1fcc3458703123a 0x1d240f68811101e 0x1fec3ad89f10e8e) (w 0xecc19883b3067e 0x28a61d7828a8eb7 0xc2454d83df045e 0xd8254dc1f9146e))))) (q (q (q (q (w 0x16d44904b1b82ae 0x20443a3872e963f 0x201415285b51242 0x1b4436d86ff146e) (w 0xebc3f9828b066e 0x1fdc19883a1076a 0xcfc3fd8309101a 0x2b3c1254b218eb6)) (q (w 0xc2412686d70a3a 0x20142cc87f7065e 0x2c8e1da87f30b6a 0x203a592c7f70495) (w 0x45454d824f0e92 0xc9c1268b250026 0x8bc404822d0612 0xa2c5908b23146e))) (q (q (w 0x1fdc3ad880d075e 0x2a6e274833f0ff6 0x1b94592c5f70a2d 0x1d1c399872f07ca) (w 0x2ca628f8a86964f 0x2c9c4088a9b1006 0x2c8c51b8299054a 0x1fec2cc85b5100a)) (q (w 0x1fcc590832f067e 0x20341d7828b076a 0x7254dc7f70eb6 0x145c28d80d9159e) (w 0x2c8e1fc861e8a37 0x200c28d89311009 0x151c2be85f70bd2 0x20443a3873307ca)))) (q (q (q (w 0xa9411680dd1242 0x200451b83270532 0x1fdc406828b0612 0x1bd44908810845b) (w 0xebc1978a9b045a 0x1d6c19f87fb0742 0xc8a116c98d1642 0x292254dc02d005e)) (q (w 0x1b4448e4b2781ba 0x2cae19f87fb045a 0x108456bcad70a11 0x20143f985b5165b) (w 0x1b7c37f817f0b86 0x92c02a891d0db6 0x2cac51b83270072 0x1d6c590823d045a))) (q (q (w 0xcfc3fd8309131a 0x1fdc400880d0ffa 0x18a20bfc347049a 0x8b604d846d08e6) (w 0x2c1c2ff80c30c8e 0x5c02a80510dba 0xc04184824b066a 0xa6408081050472)) (q (w 0x9341848a37064e 0x27c41ed83df0e92 0x92452345c383fe 0x2084416875b9266) (w 0x24c4465498d8712 0x291c49888f69643 0x1bfc59089330492 0x26342b280dd123a)))))) (q (q (q (q (q (w 0x231c475875a931b 0x924499475b8212 0x1d6c4c688e11582 0x27fa2e1c5c30716) (w 0x1d6e1fa83f7089e 0x7fc0a1805d04a9 0xc241948219047a 0x19cc397498d8b86)) (q (w 0x194c397891493ff 0xf9414c828b0cb2 0x52a595cac1146e 0x24cc27380510a46) (w 0x114432b88d90dde 0xa641458b2f8cb2 0x28dc1f280f50212 0x2cc618481ff135a))) (q (q (w 0x1494599cad511d5 0x52c0288932966b 0x23644168b35028e 0x2cc41b18389148e) (w 0x2cba598c1ff1656 0x23b2597c10901ea 0x1cf45538b358d16 0x2c7c4094b378e06)) (q (w 0x275a59bcb37104a 0x2cee48b8b3995f6 0x18f4571842111f1 0x148c59d8b370d96) (w 0x1d6c49980510296 0x3740808109165e 0x1d1c3a483cb135a 0xed41d7832f1662)))) (q (q (q (w 0x26341d082c10612 0x23e2197c1ff047a 0x1d1c3a488fb049e 0xa6411783e511e6) (w 0xecc1458a47146e 0xcc43adc8f7075e 0x2cbe29181ff131b 0x2484595874712fd)) (q (w 0x210452385b5064e 0xe841da83af0766 0x134447583090662 0x14940ff8315165e) (w 0x2cbe3a48b3a92ff 0x148c0ff8b2b0e8e 0xecc1d783b50742 0x2cde55388129663))) (q (q (w 0x291c19380dd0202 0x24842da88411096 0xe8418485251662 0x20a2598c3b3076a) (w 0x2cc41984b3d95aa 0x26ba4bfc32f12fe 0xcb418589af857e 0x2632196c3e5064e)) (q (w 0xcbc0ff852312fe 0xcdc37f875a92ff 0x1d6e18481ff0662 0xebc38987471655) (w 0x2cbc595498d8766 0xecc1d783b50742 0x16d459b498d931a 0x2102595c4d11242))))) (q (q (q (q (w 0x26345958b2f963e 0x3741da83a10a0a 0x7fc0a381090202 0x42427f475b8eb6) (w 0x1d6e3ad8330931b 0x248a598ca490c41 0x1bac19249238b6a 0x136c4c64b378daa)) (q (w 0x119c3064b3f8df6 0xe661cc80089683 0x114a5a1c5bb0a29 0x2d0e28a8b430b7e) (w 0x10f25a2c29f0c61 0xb9c5234b4780d2 0xecc58683329693 0x2d360ff81469697))) (q (q (w 0x2c2a197c32f0eb5 0x23cc47c87e507fe 0x239c12788ec8eb7 0x14642b28b20849f) (w 0x24cc1f988c71042 0x4040a5833700a2 0x51c585c30901ba 0x2c8636886d70df6)) (q (w 0x1d6a5a7c1ff065e 0x2cbc471475b9656 0xbc406e81010eb6 0xebc4d7828b0646) (w 0xf9458b83a1076a 0x212a597ca4707be 0xe841da89210b6a 0x2cbc47b891d16a3)))) (q (q (q (w 0x1be436883091696 0x2d4e028824a965f 0xcdc48e81430582 0x24ca5aac309049a) (w 0x32402a8a990892 0xe841da83cf0eb6 0x40409f8337123a 0x93c1848b5501ba)) (q (w 0x1be459787490bfe 0x1494291897f0da2 0xcda127c1ff169e 0x51c499814b00a2) (w 0xcbc36886f511c2 0xcbe0ff824f0612 0x2c5c1d083b51675 0x2d2c48a8ac107be))) (q (q (w 0x148c4bf86d10dea 0x7fc1278309065e 0xe841da8b388eb7 0x148c4bf86d1123a) (w 0x1d1c3a48917065e 0x291a127c24f0eb6 0xcbe1f283e30766 0x24540a381091665)) (q (w 0xd8c1c58389105a 0x1d6e0ff83e5065e 0x2c2c02883f51265 0x4240a58309066e) (w 0x170c198497f828e 0x246c16c87e48b87 0x1f8a585c8cb11f2 0x231c476891b05b2)))))))) (q (q (q (q (q (q (q (w 0xe841da8b0b1656 0x4244bf86ff0b86 0x52c06e810101ea 0x1d240ff8b21028e) (w 0x246e12782cf0eb6 0x245c16c8b070fdd 0x1d1c3a4891b11c2 0x1d6e12782cf0eb6)) (q (w 0xe244168b331229 0xf9419783630716 0xcdc1d98b529237 0x25fe18486d1123a) (w 0x92c161822d018d 0x14436e807d0c8e 0xbc11c8331123a 0xc9c19483870796))) (q (q (w 0xc240a1897f0e6e 0x23e449388f2845b 0x16d4420497f9656 0x24844bf88e31617) (w 0x24741d083b512ff 0x40406e86d10df2 0x23ac59588f69643 0xc944bf822f0516)) (q (w 0xed41d783b30796 0x40459085c30742 0x94c126822d01ba 0x246c2ff87490612) (w 0x93c16785250a46 0xa2a129c75b03fe 0x1b4419285c38546 0xcc419b8ac1075e)))) (q (q (q (w 0x32c0648055013e 0x1fbc116813f1266 0x2454470891705b2 0x1d1c3a485ff04a6) (w 0xc243ad85251236 0x93c16781ff049a 0x93e05181b4845b 0x8e2129c3550779)) (q (w 0xc8c0a486f9005e 0x159438e475b864e 0x25fe141839c9237 0x2c8637c82330651) (w 0xcda597c2c50665 0x2cce184891d0582 0x74029804f0935 0x5ac22980db0d36))) (q (q (w 0x16042b885fb0bd2 0x8e459cc6730e5a 0x79c0a48329005e 0x1cba59dc28b03e6) (w 0x2acc33d891d0db6 0x1c3c599828a969f 0x19cc3978b538db6 0xc241928b4f0472)) (q (w 0x17a424d8452969f 0x1cc42c085710bf6 0x1541de869d06ba 0x247419b8b33159e) (w 0x1a2c3544b558612 0xe725acc4b116af 0x273c1aa86db1676 0x1f40288331066e))))) (q (q (q (q (w 0xca419382a1005e 0x7cc58383090292 0x16c20d850896b7 0x22dc16385b509a2) (w 0x2ccc12486ff0662 0xe541c1828b16bb 0x2d7e41d88bf169e 0x2d8648e8b3304a5)) (q (w 0x8e25b1c36315a9 0x2d0c34f86bf0cea 0x2b3c2df85ef1566 0x1bfc28d891d1666) (w 0x2d8c1928a95116e 0x24cc45a8b5f1186 0x37408281090276 0xc2445f88b316b6))) (q (q (w 0x17be0f9881d03ce 0x2cac5678519116d 0x2cae3ad80dd1266 0x22d41d08ab316c6) (w 0x1bd437d891d1186 0x23042f786d10dae 0xc2412682cf05b2 0x79c4598b070fba)) (q (w 0x8b41a181f3103a 0x1cb432d86a68bdf 0x23040b5868b0ae2 0x1b6c36f8b3901b6) (w 0x22cc1c1828b1666 0x8e40f981e7117e 0xa841268149005e 0x2ce618483270652)))) (q (q (q (w 0x24745a1c6df01b5 0x2ce41ce835506ae 0xc9c19482a103e6 0x275c4604b398612) (w 0xe7445b8b3b0b6a 0xe841aa86db0dfe 0x1441988337139e 0xa840178b39003a)) (q (w 0x9340a48329064e 0x7cc4598309117e 0x2d7259cc1e71076 0x151c4984b3b8686) (w 0x1bfc39888b716b7 0x28045a78b550db6 0x22fc459824d1676 0x248259dc3431076))) (q (q (w 0x2d562cc8b4f8742 0x22dc37f851b123a 0x22d459d88c3152a 0x414084813b1266) (w 0xc244598b3901ba 0xd0c0f9881d03ce 0x2caa09dc5ef045a 0xe8455983bd06aa)) (q (w 0x247459988c3116a 0x1b4436b86f50df6 0xc24459824d0276 0x7cc0f3822d0686) (w 0x17be52a83288277 0x20ec4a8c5b512a1 0x108445f8a010776 0x29545ad873094ab)))))) (q (q (q (q (q (w 0x2a544614a5581ba 0x1bfc45b8a551657 0x2bfc19886d10db6 0x24cc40e88b500a2) (w 0x52c06e81010212 0xc24583813b028e 0x8b412683431166 0x29561d083308277)) (q (w 0x9543a08b39847a 0x1d0c46082d90d16 0x13f445a8ad51186 0x8641b18b610dbe) (w 0x16d41848329064e 0x2acc3ad4b3b9076 0x1b4448e875b96c2 0x17f402e881d1676))) (q (q (w 0x51c0a481e703e6 0x2c1c3ee8309049a 0xb645ac4b3b9166 0x2a5446187431182) (w 0x22d4080881d01ba 0x2c1c3ee8b3b0212 0x79c3ad4b079166 0x1d6e48e8309028e)) (q (w 0x146c02885f10295 0xcdc3ad81051266 0x93458388b70dfe 0x29222f8c8b30612) (w 0xd0c2f8475b86c6 0x24d209dc13b045a 0x24ce2b285f186e2 0xeec19882c30369)))) (q (q (q (w 0x16d441d81e71493 0xaf41984b078b32 0x108458385089677 0x1bd41938a01160f) (w 0x22dc26888bf0612 0x4ec29288b50a46 0x2b545264b5d845a 0x170c0ca4b5f86c6)) (q (w 0x207441d81f30772 0x24842a385650b6a 0x247450e83a109da 0xc9c19186d10df2) (w 0x2d744618b0716be 0x22dc26888bf0612 0x4ec29288b50a46 0x12c435545c3845a))) (q (q (w 0x32c3ee82d916bb 0x19f446082ff0136 0x1cd42ff87430cb6 0x8bc145870f0e62) (w 0x2c1c2a38a01064a 0x93437a84ef1586 0x22dc26888bf0612 0x8b429288b50a46)) (q (w 0x414080813d01ba 0x2cac09d85c3027e 0x170c06e8101103a 0x148c45b8525116a) (w 0x18f209dc13b045a 0xb66210822d8c22 0x1afa17fc22f0649 0x2d822e1c72d0be6))))) (q (q (q (q (w 0xc241938b33141a 0x4ee1a1813a960f 0x10e2595cb1f0fe5 0x4ec0bf4b5f8842) (w 0x14402a80c08277 0x7b44a083e282ff 0x2d965998a0096c7 0x219a09dc3430275)) (q (w 0xca406e8109152a 0x219a5b3c211042a 0x205c5b386fb15aa 0xd8c1c583891102) (w 0xcda5b3c9e510d6 0x8445b38a370da2 0x4ec42d8213042a 0x2d9c1a387f696cf))) (q (q (w 0x13f209dc3430276 0x2cec1f14b678afa 0xdfc1458b698766 0x26e444d8747071e) (w 0xcfc45583430ba6 0xafc59d4b6b8276 0x206c59dcaed06fa 0x226c1b188ab15aa)) (q (w 0x22bc1a185d31372 0x2db619f813b16d6 0xcc45b7c23d158d 0x1d241e588ad16e3) (w 0x4ec1a1889b16da 0x16643034b6d867e 0x24d41d085471242 0x3dc00e80510662)))) (q (q (q (w 0x227c0a3814b160a 0x725b9c8a10a4a 0xcc407b8b7580a2 0x2dde0a3814b160a) (w 0x2dda5b9c36316e5 0x22842928b730796 0x174c4dc889b16da 0x2dac457889f0686)) (q (w 0xa2a5b5c33f0276 0x725b6c38f06fe 0x1bb4188851900a6 0x12fc0634b738dfe) (w 0x22ac14582a700fa 0x114c54c83b300a2 0x16fc1d783c700a2 0xcd419b85c10b76))) (q (q (w 0x52c5828b730a36 0x228c37f8523028e 0x26e444d824d16d6 0x22ac44f83430ba6) (w 0x28c25b5c13b067e 0x13b4380872f0de2 0x22bc39985470e7e 0x22ba5bbc4d11242)) (q (w 0x1b9c36c872f1242 0x2ddc450852515fe 0xa2c2da82f1053e 0xed41d783b31072) (w 0x9341f283df0742 0xd0c2e989b91136 0x2dac09d833f1156 0x2dde2da883895ff))))))) (q (q (q (q (q (q (w 0x2de61d083b51242 0x2dd60a58b0516e9 0x10f41fc86311461 0xa7c3ed80690962) (w 0xaf414582f10532 0xcc436c86eb061e 0x26e45bc83db066a 0x22bc5b588ab0ba6)) (q (w 0x2bfc3a488ad0e8e 0x4ec19f83431136 0x2dd45bc833096f7 0x2284292814701ee) (w 0x2bfc3a388af16f6 0xd0c2e989b91136 0x2bfe09d833f113e 0xa2c457829f0e5d))) (q (q (w 0xf7c1d783b316f2 0x29da5bac8ab07ca 0x1cec02a85990b6a 0xf6c19882bd0496) (w 0x22b43818b790d16 0x2dd43a38749115e 0x93457f86db0da2 0xd0c2e989b91136)) (q (w 0x29de5b5813b067e 0x1f404884bf14d9 0x16fc14584531532 0xebc1d980510b76) (w 0xcd419b851b076a 0x51c0a58b0516e6 0x29dc45186ff0a46 0x226c4dc889f1156)))) (q (q (q (w 0x9342e9833f0686 0x108421d451b8276 0x29de0768aa694db 0xe7e13c8283073d) (w 0x2bfe08d801300f9 0x13fa5b5c4d11231 0x8f45564b738062 0x2de606e814696eb)) (q (w 0x2dee19f83470ff5 0x215a28dc13b0a36 0x4ee09d851b067e 0xca228dc7031525) (w 0x1bb433d867315b2 0x15f44a384fb0a06 0x1a0a56cc1090a4a 0x11ac19485ef0c4e))) (q (q (w 0x251c27d85030dda 0x251e08485250afa 0x15f44a386530a05 0x251e56c81090a4a) (w 0x2b661978b49162d 0x2d261c382f307c9 0x1cba5bec6e30c61 0xc9c19686e70ca6)) (q (w 0x245a196c38b07be 0x24325bfc82f154e 0xa8c11c4b8187fe 0x15454c4b83806a) (w 0x2e0e1088b829533 0x1a7a388c6590e21 0x195434e469f8caa 0x10b61f9842c8d3b))))) (q (q (q (q (w 0x184a217c3f3085d 0xfc4209461387ee 0x139e1fa84e68827 0x105a20ac3f10829) (w 0xfc420c441787e2 0x92e109824a8833 0x1a0a218c3f30861 0x194c34246838ca6)) (q (w 0x1a1e32986868d0b 0x8d211cc2110471 0x84411d42358422 0x8de10882368477) (w 0x28d24ecc65513b1 0x148459f4a3587e2 0x26be10889ae967f 0x19c239bc1010e6d))) (q (q (w 0x192c33746718c96 0x19b6325866c8cdf 0x90249bc6e1126d 0x83418342418416) (w 0x10261f48408860f 0x293210fc209043d 0x1bc452c4a4d90b6 0x263637d898c94b3)) (q (w 0x2ad254ec1251539 0xe545524ab58da2 0xd663698358954b 0x2c42565c2871595) (w 0x1b7c56e4b1183d2 0x24be227892e95bb 0x2a0a240c5b10901 0x19345694b858abe)))) (q (q (q (w 0x2c3e0f48b0e95a7 0x24b2506cb331419 0x1bd458a492d802e 0x27ce00589f2962b) (w 0x223afc75f0011 0x1d7400447578eae 0x1d763c282768013 0xc1a13bc78704ed)) (q (w 0x1e5418347858f26 0x1e1e3d5843e860f 0x10fa3c9c7ad087d 0x1ecc21f47958f62) (w 0x10fe3da843e8f57 0x1d723bdc7cb0ef5 0x1f2c3c3475d8f96 0x1d5e3e687568f0f))) (q (q (w 0x1e4a13bc7cd04ed 0x1f243bf47938f9a 0x1e9e3e487a68eff 0x1e52004c7c70011) (w 0x1efc3b347958f8e 0x1dae3df876a8ecf 0x1d7a3d4c7bf0f51 0x1efc3d5475f8f7e)) (q (w 0x1de63d187788f57 0x1db23c1c7a30f05 0x1e8c3c8476d8f46 0xc1e3d183068f23) (w 0x723d1c8d90039 0xfd400e44498892 0xfc61f8801c87eb 0x723d6c85f0039)))))) (q (q (q (q (q (w 0xf9c00e47b191ae 0xfce1f9801c87cf 0x721fbc3f70039 0x113c00e44438886) (w 0x1ece444801c889f 0x723dac8d30039 0x22cc00e47bf918e 0x1f26470801c8f8f)) (q (w 0x723e5c8dd0039 0x200400e47cd9196 0x217e467801c9003 0x72444c89f0039) (w 0x208400e47e18fc2 0x6e00d8452803b 0x114a410c86308a5 0x5c22940118022))) (q (q (w 0x114e43c8820802f 0x184a3d1c8790f45 0x81c3d64613842e 0x1ec643b87b08f5b) (w 0xfda1f3c86107cd 0x214c3d943f7842e 0x1ed643987b48f67 0x1f1a3dfc8670f7d)) (q (w 0x22043e447c790b6 0x1f2e43e87ca8f93 0x20023e6c86b0f99 0x21bc42f48018fee) (w 0x217e42b88889043 0x723ebc7d70fc1 0x1bd4552401d902e 0x218e222892e8fc3)))) (q (q (q (w 0x24b2444c6ff15b5 0x196c318489f8016 0x17bc01782389167 0xaa439848c78652) (w 0x11ac37288cb8d06 0x140c37984fd09f6 0xc3419448cf8afa 0x41c3d948d38452)) (q (w 0x108c3ac48d781ee 0x2366285850f09b2 0xca246ec68b1159 0x24b618488e1844e) (w 0xdc440d492f8dea 0x91c1fa4aa586d6 0x232c3964adb939e 0x2e1e25b86029197))) (q (q (w 0xf7c17282f11451 0xecc1f14b8987ca 0x2e245b682e51717 0x2e3e1fc8500971b) (w 0x5fe37f817f066d 0x2b2c18580390649 0x1f8415f828b1597 0x2e4619683e507be)) (q (w 0x2e4e1918b830329 0x27f255ecabd0c39 0x13ca4fec4d509a6 0x12b421e4b9581ca) (w 0x2e6610c861e972f 0x13b406e86cb1495 0xa943414a4b89e6 0x1cbc398832508de))))) (q (q (q (q (w 0x14725cdc6db0dc2 0xa7c4d34b9d8b32 0x2e424d3c7330e62 0x8e25c8c38b0dea) (w 0xc941938039054a 0x2e7e39987310dce 0xc9a5d0c3bf0ea1 0xa2a565c30b1596)) (q (w 0xf6a5d1c2f105ca 0x166c4e64ba58742 0x128c254843e974f 0x2ea607c87be8947) (w 0x281a5d5c6e50a31 0x281e38685c509c2 0xc345d6c4e301b5 0x2ec607c8155175f))) (q (q (w 0x19c63d587c30ce1 0xcd25d9c45f09e5 0x2ed637f8309076a 0x13b25dbc0dd09e1) (w 0x6e41ef4bb98a92 0x2ef62cd85e09777 0x185c3674bbf8a92 0x2f0e38787309783)) (q (w 0x8e22a6c54d1779 0x11b404d4bbd8532 0x5c00d87c6978b 0x2240654bc78022) (w 0x1c2c2aa89849793 0x1d0439f85dd0d22 0x18445744bcb974e 0x12a625485e4979b)))) (q (q (q (w 0x21c25e7c3a90e7d 0x2f46104820f0c3a 0x237c5e9c65d0c35 0x2f561f483ef11a2) (w 0x192c328871b1225 0x2f663818af897af 0x128a3ccc79906f1 0x1c1c38e4bdb8f1a)) (q (w 0x284a5efc36917bb 0xad439e4be18cba 0xfa427642b38566 0x1f043374be387da) (w 0xa445f2c64b0f0e 0x1ede3c387b697cf 0x2f725f4c64f0c39 0x12c31e4bdd86ca))) (q (q (w 0x13cc20289fc97d7 0x18e25f6cbe309de 0x20c25f7c47d0906 0x26b25f8c38b0712) (w 0x2faa5f9c6f50716 0x184430d4beb8092 0x2fde24f87ae97eb 0x2fe637a838b146d)) (q (w 0x237c46d87451161 0xcac373873097f7 0x2f9e2308be697fb 0x2ffe328864d0e75) (w 0x30061d1870b0e7d 0x2ff2601c4610c35 0x1bec4774bfd8dea 0x301e3088bea980b))))))))) (q (q (q (q (q (q (q (q (w 0x10ea604c4db0a01 0x11ec39d4c0b80d6 0x2fa2606c5a50bc6 0x291438d4be98c96) (w 0x303e01e83f0948b 0x8e2608c4af0879 0x16a42f04c138cf6 0x6c00b87b4982b)) (q (w 0x16a44904c178022 0x301637a8c049833 0x1f2260dc6ff1239 0x22045604c1d8222) (w 0xd341bc4ac18716 0x30862cc8920983f 0x308e26d810f0a01 0x303a612c3a10e7d))) (q (q (w 0x16428e4c0f8422 0x166428a4c278676 0x2f1e45f8bc69853 0x24d2615c2190c41) (w 0x116c5054c2d86c6 0x106c6144a0b88ae 0x192c327861a985f 0x30ce385873c9863)) (q (w 0x30d627f84690b29 0x28ea61bc4bb018d 0x116c4924c398d12 0x1f0c3364c3b88ae) (w 0x30fe14b8c3d8f56 0x6c00880170f99 0xecc1ee4c4191ee 0x31161da83dc9887)))) (q (q (q (w 0x13b2623c6ff0a2d 0xee41454c4989a6 0x313638787349897 0x26b2627c4030871) (w 0x314637d8389021e 0x105a629c41b0a29 0x315627e84ff08d2 0x1cba62bc00d01fa)) (q (w 0x16a44274c598e1e 0x280433d872e98b7 0x2f9c2f04c5d8516 0x317e008841697cf) (w 0x31862d2859b0f55 0x318e2d2859b0f5d 0x13125dcc4d31771 0xb245234c658912))) (q (q (w 0x7a45888b0f1546 0x2c3e2ab85e09547 0xa2a633c55f0bc1 0xc92634c2f305ce) (w 0x1f8a635c2150422 0x61c08a4c6d895e 0x31c60fa83e498df 0x31ce5258363149d)) (q (w 0x31d608781110039 0x2f2a63bc3890645 0x3f463a4bcb8d26 0x85450a845298eb) (w 0x184a50ac3f707e6 0x28c06346138cae 0xe041934c7985d2 0x2740604c7b821e))))) (q (q (q (q (w 0x13de27b832a98fb 0x1cbc5298c130649 0x3042609c6db0dc2 0x3945534c1180ce) (w 0xff4334861a98ff 0x320e5f188c49903 0x178a642c46b082d 0x1ea43e14bef97de)) (q (w 0x19a420289248f53 0x11ec23b8638990f 0x1f1a5f7cbef1913 0x324065809d0112) (w 0x323621282409917 0x323e1f583e9086d 0xcca2d3c5a70bc5 0xa5410f4c918486))) (q (q (w 0x32561b5871a9927 0x164a1aec35d0e21 0xc9a2c9c597088a 0x4044f345978212) (w 0x32663b8812c992f 0x74c64dc4af0bc5 0x1b4408089b2993b 0x8f431d49b38dc2)) (q (w 0x1b141d08c9f8662 0x3286345873b0e82 0x225c3a189ff1825 0x304e36d86d11942) (w 0x223c651c1cf14c1 0x1b4419389771826 0x26cc40c83150dc2 0x329636389189827)))) (q (q (q (w 0xba435e86890e76 0x189c31288970fb2 0x223411c84ad095e 0x25842808521007a) (w 0x17842f18547093a 0x280419486df0da2 0x214c44a8c13072a 0x25dc44586e10da2)) (q (w 0x26cc40c81cf14c2 0x2dac4454c13862a 0x214c37a8743128e 0x225a4a3c6ff111a) (w 0xc9a4a3c9471942 0xb1c0574ca78202 0x1a9a654c1b1035e 0x1bd41964cab8cba))) (q (q (w 0x2582656c747065b 0x24cc49a888b0a8e 0x270a657c3710dbe 0x1d0c39649c38bd2) (w 0x225c16d8b5c9963 0x196c15282390ce6 0x2ccc1de83349967 0x32d618486db0e1e)) (q (w 0x32ce37a8cb30e5d 0x1cd416d865b16b9 0x32cc3a185fd112e 0xc2451b8a53196a) (w 0x7f43ec81e70dea 0x251a2fec1ff110a 0x2ccc37f888d0b6a 0x79c41b85fd1402)))))) (q (q (q (q (q (w 0x1bba2fec853112a 0x2b2c2b8862309ce 0x28dc397873101ea 0xcd45b08b07077a) (w 0xc2442988951666 0x225a273ccb50dea 0x139c11e8743158e 0xc242748947066e)) (q (w 0x16d42828197077e 0x253c4bb814689cf 0x2b1e02887b28c47 0x2c1c573814b01ea) (w 0x225437f8523066e 0x1cd2573c30910a6 0x28dc1528cb396b6 0xee436d8a010516))) (q (q (w 0x225419883370776 0x32d637a830910a6 0x22440da822f1895 0x1084284822d0b32) (w 0x92402a8a01146e 0x4143d98cb5047a 0x214c44a80dd01ea 0x17f431184d10dea)) (q (w 0x2922625c5d3062a 0xc9c4a38a010b32 0x139c41b8c4b141a 0x22341848853112a) (w 0x188c37a83bf15ce 0x139e2e983150bfa 0x2da45c487e10601 0x1d1c1c58ad9065e)))) (q (q (q (w 0x22124a3c853112a 0x139e2fe894709ce 0x1cb22fec57d09f5 0x2bfc0a549478ce6) (w 0xc02573cb05028e 0x1ccc1d98aff853e 0xe442c283df162e 0x7fc3a38b8d13d2)) (q (w 0xf7a625c89510a6 0x32d61da8b6916da 0x235a573c4e915cd 0x51c0a5851900a6) (w 0x132265bc6ff09b6 0x32dc2e8844510c6 0x15f430686070916 0x1cca573cae71116))) (q (q (w 0x2db457fc3e515fe 0x22544298b8d16d2 0x2db46348b8a9973 0x32e265dcb1706fe) (w 0x22340768cbb16b6 0x32d45738523129e 0x1d1c5c68c4b1032 0x220c19e888503fe)) (q (w 0x174c429889509ce 0x2b9e1ff8c7289cf 0x20640ff89331109 0x312e273889903e6) (w 0x1bec5468caf1239 0xcf444189770612 0x7cc40c81ff110a 0x253c44584e71132))))) (q (q (q (q (w 0x25da625c5d31896 0xf411c4cb995aa 0x1bec463814c997b 0x32fe441888b12ee) (w 0x330640c8101028d 0xdc46604cc395aa 0x220c1848cbf1986 0x2a6c0aa87b2997f)) (q (w 0xcdc1c080510326 0x50c46386d11666 0x33061848853112a 0x2064660851b106d) (w 0x13c42a3856501ba 0x22341ff84d118e6 0x224465f8523129e 0x20da65fc8830ba6))) (q (q (w 0x142428d85991492 0x148c44684d10842 0xc9c1c08623028e 0x174c42988950202) (w 0x188e44186f90612 0x50c14180510495 0xc9c546839d0662 0x32e437c83090bde)) (q (w 0x32fc311881906e2 0x139c44c833d1106 0x52a311c3bf1896 0x2ce439e4cb99896) (w 0x32fe381868b0c7e 0x2c7c41b4cc18842 0x330e19883a1076a 0x32e42918cc11119)))) (q (q (q (w 0x331644b84e71132 0xdf44418a971031 0x225458b8ad916d2 0x2234663c74910a6) (w 0x331465c8523129e 0x312c27388990ba6 0x206265cc623110a 0x22541b18ad51676)) (q (w 0xed41ef4b3b90a6 0x2e403e4b3b9676 0x2e61e781b5009e 0x249e11789271121) (w 0x86405c83db1282 0x214c44a8a9b0646 0xac02787b28173 0x6540c98155036a))) (q (q (w 0x220c54b8819076a 0xb0c19840b98172 0x2b540da881906fa 0x17ac05c83630796) (w 0x331c44b8b3b0bea 0x312c4298895027e 0x226465c8623110a 0x14455640b989ce)) (q (w 0x2a5440c80f30f66 0x188c44284e71132 0x51c06e8b051972 0x27ba05ccc4b0172) (w 0x16d45b543cb86c6 0x10e205cc0b9106e 0x14c21745eb87fe 0x145c28c85bf13df))))))) (q (q (q (q (q (q (w 0x25662918958952f 0xea444b86651309 0x10ec41b82e708fe 0x206424e85c106fa) (w 0x153c2b2860d0c0e 0x24d438d85470ac2 0x22541ef83e306c6 0x214c449888710a2)) (q (w 0x1cec49082bb0742 0xc445634b3b8e06 0x2b1e58283350662 0x2cec3a4868b112d) (w 0x148c381805d0e76 0xe842918ac69677 0x331665c8c4b0dfe 0x20dc3e085af0f0d))) (q (q (w 0xfec1ff8af70cda 0x1c6421e8363052e 0x182c2a3849d126a 0x225444b87490c0e) (w 0x1c0c4298893110e 0x314c21d4af78b32 0x314e2918cb900ba 0x12743518a890c09)) (q (w 0x1cf42418af718a6 0x148c59d8599198a 0x221462580b9111a 0x1c0c65c805d0c46) (w 0x18b205cc4e71132 0x14466146758cea 0x2264446814711ae 0x188c4428c4b09ce)))) (q (q (q (w 0x2e44a7888b1972 0x222c6258cb70ba6 0x2e62e980b9129e 0x7342578a710bc5) (w 0x32dc0a5806f0fb2 0x139e081881911ae 0x223a311c5a10bc5 0x139e0a380b909ce)) (q (w 0x1a8e19b80510291 0x186a46bc5a9106d 0x16a464d494f8cb6 0x168c28b888c9513) (w 0x16a45c24af78b32 0x312e12483309677 0x7ec3ec81b91511 0xcf444281e5106e))) (q (q (w 0x139e05c888f09ce 0x79440c8b85106d 0x2b1c0a54a8983e2 0x2de42774ac78dfe) (w 0x2de6563888d09a2 0x2de45c2c1e511ad 0x12bc2f24b798aae 0x223c5bc8b0e98a7)) (q (w 0x2de6273888b0172 0x2e165c28ac714e1 0x32de0f88a611031 0x32ea65cc88f170a) (w 0x331644b8cc38e8a 0x22645c28cb91446 0x223c429889516f2 0x2de6273888b0172))))) (q (q (q (q (w 0x2e343a28a19112d 0x7ec4298895170a 0x22645388b0e970b 0x1f640fd8ac7170a) (w 0x222c05c888f16f2 0x28c0d64ac789ce 0x73441b87d90496 0x3cc06b88190376)) (q (w 0x2c1419880510f66 0x2b1c0dc814b028e 0x1eca563c0b9111e 0x2de63ec806f01e6) (w 0x7040a58147160a 0x2cec58788190372 0x222c1da88370b52 0x2b1c05c888f09ce))) (q (q (w 0x7045bc8818970b 0x28646624b798376 0x52c0a38b0516f2 0x2de62d48853112a) (w 0x65265bc1b9196d 0x32dc5bc4cb981fe 0x20dc2d48b851132 0x2e44478ac7076a)) (q (w 0x275a273c4e71116 0x273c28c4ac7874e 0x2e16248842e96f3 0x139e273833d1109) (w 0x331608081f1028d 0x279c44c85571829 0x75c0a381db106e 0x40444580b9111e)))) (q (q (q (w 0x139c4418cc5110a 0x1f640f78146998b 0x139c4418101198a 0x331e0f18146998b) (w 0x18e2540c06f1501 0x275a664c68d083e 0x33361d38ccb8b52 0x331c08280f50f65)) (q (w 0x133c57b4a819502 0x1a8c06e84ef14c2 0x2ccc2ac83370496 0x304c44c4af78612) (w 0x20dc57b8caf0b52 0x2bde4478819039e 0x138c50681050f65 0x166453885170dae))) (q (q (w 0x32be5308853112a 0x331e37f8a7114c1 0x6a42f0851514e1 0x32bc02880590296) (w 0xc246638335066e 0x139c4418af70ab2 0x2e444781cf1116 0x1f6257bccc51032)) (q (w 0x6ec0e688371502 0x51c0f288369503 0x2c12657c0f50b52 0x32bc41b87b303ca) (w 0x32be5408a610b52 0x250a540ca8114c1 0x29c428a883700a6 0x32bc54085990b52)))))) (q (q (q (q (q (w 0x206457b88851116 0x223c2738883198a 0x3744d64a818172 0x1bfc5388c1295ef) (w 0x1b84193838b110a 0x1bec08480b9111e 0x32be27388831502 0x32bc429889516c9)) (q (w 0x32f2662c4e71106 0x1cbc4c682a50c4e 0xc9c19186e70dda 0x2a0437d8109198a) (w 0x26b265ec4e71106 0x331e37d8cc58212 0x333e27388831502 0x137c19486a3181d))) (q (q (w 0x33464b084fb0dda 0x32bc65e8ccf0e52 0x220c54086fb0212 0x151c616472989ce) (w 0x1b7c3708961064e 0x220c54086fb0212 0x32be394889909ce 0x1ca465ecc2d1131)) (q (w 0x4242a38cd08e53 0x220c54086fb195e 0x1ca466744e789ce 0x17bc11c44e789ce) (w 0x92a540c3290e53 0x2340654caf8586 0x33461878334999f 0xf6c42988951746)))) (q (q (q (w 0xa7c39a4cd383e2 0x1d0266ac6e70602 0x70450c4bcb9796 0x65404687d919af) (w 0x21445e5888b0206 0x7c42568893110e 0xa2c14683a10722 0x214c1d98895075e)) (q (w 0x33661da88370b52 0xa7418080bd0285 0x335419a40bd832a 0x40c29386ff19a6) (w 0x7c41c883db017a 0x27c64f88330817b 0x2f60f88391017a 0x336405e86d114d5))) (q (q (w 0x6d205ec6a1111e 0xb3c5ab4a6b815e 0x7c444784ad07b6 0x12b45e54b578722) (w 0x20dc14585a9051a 0xe841da83b3075e 0x2f42c5888b16ae 0x224c4438851112a)) (q (w 0x2e444784e710a6 0x16a40dd85e2817b 0x2d5e25683b5106e 0x2d5c2908b711119) (w 0x2bc17883da9797 0xb0c24a8b6d0516 0x16a441b81e5036a 0x22542cc851d00b2))))) (q (q (q (q (w 0x1bb418785dd10a6 0x149c37f8331066a 0x222c2ac8b57095a 0x2f440c888f1796) (w 0x32ba05ec0b909ce 0x6d419882f180aa 0x6e40dd88371797 0x2d5c2ee85e50b32)) (q (w 0x2f444c84ad0abe 0xf7a5abc0b9111e 0x6d4161837d0e96 0x235c1988853112a) (w 0x1a842ee888f0b32 0x7c405c888f095a 0x235e05e8b571032 0x29b2657c5a30bb9))) (q (q (w 0x22340f8814300ba 0x155c44585210206 0x223c25684e711ae 0x22645ab88190172) (w 0x306441b48d7817a 0x223c46b83a1076a 0x2f605e88990172 0x6e40fd8c9b0fb1)) (q (w 0x235e42988951986 0xf6a536c6fb064d 0x8f456b4b57985a 0x108449083a10662) (w 0x2b5c46b889895af 0x223c05e8897111a 0x32dc66148d78172 0xf6a65bc853112a)))) (q (q (q (w 0x31a449a83631512 0x155c5a78335061e 0x214c44a8cb71132 0x225c290888b0dfe) (w 0x223c27380bd11ae 0x31a45ab48d78172 0xcd444c830f0aae 0x7941da888b1986)) (q (w 0x29c441b85210dfe 0x235c42988950b52 0x2e444780bd112e 0x1bd419340bd89ce) (w 0x235e19e88830612 0x13bc2f084cf1739 0x15640e786ff159e 0xc2440c85270f66))) (q (q (w 0x3d44bb8109020a 0x235c44180dd0202 0x139c05c888f067a 0x187a273c0bd110a) (w 0x2cca18cc4f10632 0x220c5008a711826 0x214c44a8505067a 0x2f444280b9111e)) (q (w 0x1bfc5b248d789ce 0x235c446833d1106 0x2214429889509ce 0x2b5440c44e7817a) (w 0x22541b1838111af 0x24cc40c4a8990a6 0x24ce18483270202 0x24cc37c8ae71121)))))))) (q (q (q (q (q (q (q (w 0x2a32499c5571512 0x222c4bb86fb18f6 0x2254599891d1266 0xc2444c888510a6) (w 0x29c456b49339106 0xcf449986ff111a 0x2f444284e71132 0x50a05cc0b9111e)) (q (w 0x2cba05ec0ff00ea 0x136c28c44e78592 0x44407e87b29267 0x2ccc125833692ef) (w 0x2e41a287f89513 0x2d5e24e86be965f 0xffc5ca4b658cb6 0xd046288882972b))) (q (q (w 0x222c40c80b90ff2 0x1782609c5570abe 0x1b6c3988cb78a8e 0x2cbc4428bbb066a) (w 0xd0444183090dea 0x1cca5ddc0b90ff2 0xa2c0df82a5196e 0xed41d983af106e)) (q (w 0x2fe45dd8853112a 0xd044418b2f110a 0x327a5ddc0b90ff2 0x327e345873b0d8a) (w 0x178c349870b17b5 0xa343a08ba70e7e 0xebc41b828b037e 0x327c1d083b50766)))) (q (q (q (w 0x22545dd8745112e 0x214c449888710a2 0x2e43fc8b2f110a 0x1f6417d874a9127) (w 0x6e40e983df07b6 0x224c44c8b4f0ba6 0x2e43fc8b2f110a 0x224c44c8c130bc2)) (q (w 0x298a449cb2f110a 0xe2444c88191826 0xd0444188930716 0x2cbc44280b90ff2) (w 0x2cbe57a82d89127 0x1cca5ddc6910e75 0xebc1e483b3134a 0x2f6e14a8be4934b))) (q (q (w 0x236409081270731 0x121a609c7af087e 0x1a4420e84818902 0x327e1a28884890f) (w 0xf6a669c0b90ff2 0x20da66ac1e91746 0x29c653885a9176a 0x6dc0da81df02d9)) (q (w 0xd04538888299b3 0x2e43fc889319a6 0x1bd45f088989127 0x2232538c6f91122) (w 0x24842da85990a3a 0xe841da8acf106e 0x42c07c83350f66 0x159440c81f91726))))) (q (q (q (q (w 0x224c4478a710a8e 0x1be436c86d70da2 0x1bec44586f51132 0x1be45ca889094e3) (w 0x2c5c0fc88190aca 0x225453888970e92 0x223c37d888b10a6 0x226405c87f91126)) (q (w 0xe2446b4a718dea 0x222c44c8a7106c6 0x32f246bc6fb0dea 0x2d6444b4a718716) (w 0x2a8c56c82cf0fb2 0x2a7441b81ed16c6 0x224c4478853112a 0x2e43fc86ff111a))) (q (q (w 0x147c4cc4aa3870e 0x25dc41b8a9d111a 0xccc5a5824903da 0x151c2b2888b1546) (w 0x235c449888f14e2 0xecc18483891032 0x225452380b90ff2 0x9261c5889910a6)) (q (w 0x2c8427e84df0f65 0x19c5844a7192ee 0x102c04d80cb0fb2 0x1ecc26f850107f2) (w 0xca459085ff00fe 0x2244625897714e2 0x151c2b2888b15f2 0x2064449888f126a)))) (q (q (q (w 0x1c0c05c87f90612 0x1d241ea83d7112e 0x235c449888f0492 0x22641c4838706c6) (w 0x225452383b30716 0xc24544407f90a6 0x1ece09289228493 0x4c12486ff111a)) (q (w 0x7e40f68115106e 0xc245298893111e 0x2e43fc888b135a 0x26ba124c07f11ae) (w 0xf7c19787d9875e 0x28dc42988950492 0xa2a124c8d700fe 0x2254197c3b3124e))) (q (q (w 0xa2a491c21910a6 0x248c1ed829913e2 0x1fc51b8853112a 0x1ecc41b492391ae) (w 0x223406b811502ae 0x247436d86ff06c2 0x225c4918927875e 0x1d1c3a486011132)) (q (w 0xc244d68a530492 0x224c44780b90ff2 0x248e445807f11ae 0x294c4d689271115) (w 0x1fc05c87f90612 0x1274354492791ae 0xf6c2cc82cf0c0a 0x20642a381f90e76)))))) (q (q (q (q (q (w 0x22343458a951262 0x225c491891d0dfe 0x1d1c44c87030e92 0x223c4d680dd1116) (w 0xcbc03f88d71126 0x225c51b8219124e 0x22543a387491132 0x235c449888f10a6)) (q (w 0x926124888b00fe 0xf7c1f287d9146d 0xcbe03f88d7112a 0x144a3ecc57d0e65) (w 0x1bfc28f84db159e 0x223c2cc85b5111a 0x222e49088199126 0xa2c15287d91132))) (q (q (w 0x26b41d983af12ee 0x22541d08309146e 0x92403f88d710a6 0x223c19781ed106e) (w 0x49458c48539126 0x1bfc40c888d1247 0xc244d6891d12ee 0x92446b80b90ff2)) (q (w 0x223c19781ed106e 0xcbe03f88531126 0x206619880550369 0x16642da883703da) (w 0x1a2c39e873b0742 0x1d2444b86ff111a 0x25dc3a388990e06 0x224c447832f135a)))) (q (q (q (w 0x214e124807f11ae 0xe841da888b106d 0x26b44bb8853123a 0xcbc3a388990612) (w 0x223c46b807f0492 0x8f4562407f9126 0x8045c642498662 0x1fc1a08882865f)) (q (w 0x28fa03fc0b90ff2 0x42c59043938726 0x1fe403f8c9e906f 0x1d8c278407f8172) (w 0x1d8e1ff84f28173 0x13ba3fcc6110c39 0x2b62299c5310a66 0x233440f874903f2))) (q (q (w 0x235443085570aca 0x237c1f483ed09da 0x28a2429c341113a 0x884445c3dd1886) (w 0x2fe41a3807f05ee 0x218442987450716 0x214e1a0889d11aa 0xf941ef835b135d)) (q (w 0x214e42988da9127 0x225e27c803b09f9 0x303a46bc55717c5 0x249e1918327061a) (w 0xb2c0da49778a02 0x27c62af89348597 0x290a4b0c52512c1 0x1822514c3e907d6))))) (q (q (q (q (w 0xc8a521c7430986 0x441f34a718452 0x1be44694a898036 0x2b161c887329547) (w 0x320a5c6c1e5028d 0x7c4466881f0ab2 0x1cc25f1c8c503fe 0x224c1914c438722)) (q (w 0x1bcc2c587349127 0x327e3798b669897 0x32f628b84910a31 0x145c28c84910b99) (w 0x336e03d814299a7 0x11a427f4cdd83c6 0x30d427e4cdf89fa 0x33860e185e0986b))) (q (q (w 0x13ea671c13b110d 0x10ac28a4ce58af6 0x105c235872c99cf 0xfb41f589f899d3) (w 0x33b6039827099d7 0x150e387854302d9 0x1484379810314f9 0x25041ed4a7d89b6)) (q (w 0x33c60dc85e099df 0x6fc2f04cf38a8e 0x33de2d088c899eb 0x145a4a3c6f1128d) (w 0x1cca67cc6db0dca 0x7fc3034b419682 0x13c44624cfb8e8e 0x33fe17b86c299fb)))) (q (q (q (w 0x2a225d7c0f5175d 0x19cc62c4a89802e 0x2a2646a8a8898b3 0x264a4e9c5bb13a5) (w 0xfac21c49938e8e 0x1bc44ff4d0187d2 0x16ec2df8a8893ff 0x3416372872c9a07)) (q (w 0x1bcc231846709f2 0x34260f385d09a0f 0x181250fc36f143d 0x2b822c1c58303c2) (w 0xaa43424d0b85b6 0x343627085168d0b 0x343e08380f707cd 0xf9a688c69b0d75))) (q (q (w 0x1782689c07300f2 0x4040c94d158b46 0x14844cc4d1783e2 0x42467e49998212) (w 0xf9c1158adc99fb 0x1ba4271842b0c5e 0x218428b85150dae 0x235c46f4add8dfe)) (q (w 0x231451488db0ce6 0x1b5c37484db0c52 0x340c24888cd0a32 0x1f7a46bc6ff15ba) (w 0x2984257881f03de 0x6e41f483eb086e 0x13e268cc14b15bb 0x233468c88c50dee))))))) (q (q (q (q (q (w 0x145c2cc8d030a6e 0x1bfc46b8a8909c2 0x237c1ba893491af 0x13e440f85470b0e) (w 0x1bdc27f8103113a 0x13c2681c4db167e 0xfa41f689f593ea 0x235e46b8d03118a)) (q (w 0x1bac4ff83c90669 0x330c33986290dc6 0x235443088db17f6 0x2fee46f86f11162) (w 0xe841da8c191079 0x18bc01783e69a33 0x1b64375831100a2 0x2fec68c83350662))) (q (q (w 0x2fee37f88b11452 0x234e37c80f511a5 0xcf4443889d1a26 0xc4419b4d198686) (w 0x2fee68c8bfa9a37 0x344c68ec4e3152d 0x2fec4668ce30dfe 0x168c41e48d791ae)) (q (w 0x235c67b4bfb919a 0x347e19f888699ef 0xfac4668cf70a11 0x33de46b88c907da) (w 0x24fc41e85b50a11 0x235c46483ed07d6 0x37467e48d799ee 0x235a67ec3e907da)))) (q (q (q (w 0x344c6714d219a32 0x37427888c501ee 0x348445881ff028e 0x235c67b83e907da) (w 0x338e0f9814691af 0xfb4680805d13e9 0x124454449f587d2 0x13e428c85170a6e)) (q (w 0x33de37f84db1a06 0x33de67b89f51189 0x340e5f183431161 0x52426f807915b5) (w 0x1f7a690c86109fe 0x23340fe8c8f0962 0x3dc689814b1452 0x191c4fa88c51a42))) (q (q (w 0x2fec28449f58d42 0x52c3ef81fd03c6 0xfac680805d00d2 0x236c320888707da) (w 0x33dc46488d713ea 0x236c51488cc93eb 0x221c458864103fe 0x347a514c33f067a)) (q (w 0xcdc514814b04c2 0x1b4436c86f9113a 0x2ba246bc8d713ea 0xcea4fac3ef07d6) (w 0x1d9c3c04a298dfe 0xcf444e476780da 0x190413788b10452 0x9440a1888717c6))))) (q (q (q (q (w 0x13c431e80dd047a 0xfb41f58d0100ba 0x236c27483ef07d2 0x27e4464425193ea) (w 0x23142928521119a 0x9461f683eb04a2 0x235a4fac33d1161 0x8f411648d784a2)) (q (w 0x319c2c4881e95d3 0x14dc0dc88df1512 0x13fc27d81470de6 0x145c28c84910b32) (w 0x232429086ff09b6 0x14dc2e64be399d6 0x52c27c81a917f7 0x16402986d90662))) (q (q (w 0x12445f18d0f159e 0x148426d85170a32 0x33ac46486ff0ba6 0x8f41f5822c97c7) (w 0xc6618c889c99ef 0xfb467b83370612 0x2f8c46283ef07d2 0x234467588c90dfe)) (q (w 0x1642174be391ae 0x146468fc4911a27 0xcc419a86ed0a2e 0x2b3c2174d218dfe) (w 0x145c28c85bf1a47 0x349e0ff89f49a4b 0xcd2694cbe3119a 0x1746804d2b8dda)))) (q (q (w 0x22c40ff8d2d8296 0x34be5f188cd067a 0x34a402e8bb70285 0xfb429288c51a02) (w 0x34bc5f188cd07d2 0x15f437984f89a53 0x13c42b280f09a5f 0x1dac4628c8311be)) (q (w 0xca43bb86fb0dea 0x187c10c8295043e 0xc1f68cfd0c36 0x4bc1f783e9000e) (w 0x227418488d711a2 0x79a52 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,107762407727144),(4,14794586003383372529668),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(63,1376296),(92,486444290798026772),(94,720662262310903941),(157,1843241),(188,837758051981418645),(191,64986330637898063820193927),(269,454917442998018089),(278,6778568742),(282,810742502202318980),(283,1026919682631073957),(284,1026915284316102788),(285,1026919682631049348),(288,1324083581899038726),(292,12751609926),(293,95668787273862),(295,8191210148874247463057),(296,125908645257283),(297,864796144500588702),(315,14499618255385133416482),(345,8187682863),(357,8818543570815791923359),(364,6778708006),(376,11275657359),(383,9003042535651170205869),(387,1842004136921817106),(396,54405388566360700421177411),(401,103366241058964),(406,77380587377131808972079252),(407,77380587561803585030471825),(408,1556646),(412,99517413433477),(428,75867068865325044331724948),(430,138555311210687),(446,8633945525139679756445),(448,8633927506343123763357),(450,9335106447525364908189),(457,1099004215307903133),(460,15089733908562725355524),(463,1135011022027219100),(485,121508719468666),(499,80273342496835),(504,887298196832829572),(505,896305396087570564),(506,950348591616016516),(507,124804368744580),(516,11953940565911115702276),(521,125358554316997),(522,116561924366468),(523,125358017388676),(524,125358554259588),(534,14362984647),(535,13826056326),(536,14362927238),(543,15053020595190753755202),(545,923326993851793540),(548,932334193106534532),(551,986377388634980484),(553,119860593524899),(576,4058707082415199346758),(578,9445818439365111021737),(579,508958440778498127),(593,123314603042287727034376258),(596,508960090381459488),(627,135255970693295),(635,604181540181999570305777287332),(637,990910679573102740),(641,77380587570808037050065044),(650,122060287959238),(653,68725315739679),(665,52232909922324),(673,1139548704904274066),(678,53332421115933),(705,68010268680583500598075549),(713,1135030266232471708),(715,9002970478057132277913),(723,436893149621911583),(737,42540427933790804815628344409556983984),(757,55531042029576),(758,9076811512392852226209),(759,1098977826827509908),(760,68725651283997),(766,9335065929974743072916),(777,1868003),(785,53332153073696),(790,1062977070777794724),(793,8188207166),(822,13429734148748914294828),(823,13429788193594314162220),(824,2515288693821595319438654726225964),(826,8892375604549394137252),(833,1080994217999302828),(834,1135039063399170237),(835,1135037413527748780),(846,16108085422),(847,16040706222),(849,9076770959651415163015),(904,138555311210682),(911,68726725247036),(916,604183654621506695800311414916),(921,1153060608667254972),(923,9002880402216092672153),(937,14351864145614343290884),(938,869298093987987615),(939,14499438098204019703812),(940,14647012050793696116740),(941,99515734925349),(942,14352044302795457003554),(943,14942159955973048942596),(944,945855437886095507),(945,55531511914516),(947,89159755044199986152652804),(950,3350805),(951,14462382474972792766470),(953,3350807),(956,3350821),(957,3186983),(959,3252519),(961,3350823),(962,1819486138784964626),(963,14352044320389790793794),(964,14610298719827390726178),(965,14905446625006743552034),(966,15089914065743839068194),(968,3350833),(969,14499618272979467206722),(970,14794766178158820032578),(972,117268165960611931365933084),(977,129202415255684),(979,3252549),(980,2990405),(981,14942340130748496445506),(982,80273342496803),(983,14610298737421724516418),(984,80273342496875),(985,47834460315673),(986,1026900988382969956),(987,12433582936723997425730),(990,12950091770787864870978),(991,954843394345042004),(995,864771401797632064),(996,1134987379439861884),(997,1080944183911415920),(998,963850593599782998),(1003,657604719426961424),(1004,9445872506202488479932),(1008,1153060604975915181),(1020,7248584740),(1024,684627416702812184),(1036,999903581619609735),(1040,1008886589873487968),(1051,1031423832416821381),(1055,711649014467035166),(1065,869256306438463513),(1071,810728206269186100),(1073,77380587593326035388268757),(1092,972895731106332840),(1093,77379886400860857239437474),(1097,633896029395852145253445492884),(1099,9003002018649834406021),(1103,38884340957047103400135936313234882695),(1113,9003042556542897651821),(1123,73752887527039391577047177),(1125,633901773896676373164203933900),(1127,633901773527669425848832401556),(1129,1031423831812808851),(1132,119989355976487256732123140),(1134,131953475838004),(1136,9002826357370692731013),(1164,6308946002),(1165,563017029335351325),(1166,16510337205),(1167,846776247090651269),(1168,8389378110),(1169,51682885230617),(1170,563009333223923780),(1171,9002898420463094104198),(1172,6308913214),(1173,563003286044123168),(1174,1098977826223325317),(1175,1139510222869659781),(1176,50583374045204),(1177,1108004270019092678),(1178,8389361724),(1179,135802303979668),(1180,8744567407048492089396),(1181,9445872512251077689564),(1182,9297884160865784561694),(1183,1013428674085724296),(1184,8633945526239057166495),(1185,972883633055670408),(1186,7382802502),(1187,9445872513900143747292),(1188,7084252354570109820981),(1189,869283249036984350),(1190,7969682565358747648030),(1191,130298906689604),(1192,47834460635167),(1193,55530907795492),(1194,14429962418),(1195,8389509214),(1196,9076811512392851906713),(1197,7382745171),(1198,60479448473670),(1199,8389509182),(1200,8302025742199402438809),(1201,6863004042621361627236),(1202,9334908288592877338778),(1203,7121168378863580069916),(1204,7010478906672380321934),(1205,68725651431484),(1206,689132662241525788),(1207,70729281728435107755532450),(1208,9445818439364976648352),(1209,8191070527389791625358),(1210,76473782561661419192287373),(1211,604181237950603213443639181446),(1212,9445872508951536042172),(1213,1153060608666992819),(1214,972894629648343176),(1215,9298023808193663434908),(1216,139104663273524),(1217,8855126288044705611828),(1218,2150158270771006118241827568320546),(1219,135251876978823),(1220,1098981675319402643),(1221,1098995419684708499),(1222,7969952822025031950489),(1223,846776247359185044),(1224,16510238783),(1225,76473782561664168978030773),(1226,9445872513898734166197),(1227,1108020213004820678),(1228,9003002018100078354585),(1229,12752068743),(1230,106114214781063),(1231,16510337171),(1232,891805644482478215),(1233,9445872513898734067869),(1234,5192923329041120729855532844990625),(1235,5192923329947815094563755007525026),(1236,7969709598505209856136),(1237,9335025395928627650708),(1238,134153036538004),(1239,1053947328648847525),(1240,9445872508949925167261),(1241,1139546507558756505),(1242,1139527815861256349),(1243,12752117929),(1244,6641553030194527731764),(1245,7822144650911939199040),(1246,7895931627206777421888),(1247,8892375584755768656008),(1248,725165861937872960),(1249,76473782561664169179316385),(1250,725165861937872926),(1251,127554691555464),(1252,1153060607593250925),(1253,1013428677844189343),(1254,6308978750),(1255,1728678),(1256,6308741171),(1257,76472860116370793573269658),(1258,77380587521269540660576461),(1259,7584071742),(1260,16040648878),(1261,9445872513899808129203),(1262,9224371956933029240979),(1263,9445818439365110866080),(1264,7969862734086948462728),(1265,14429864102),(1266,1761443),(1267,139100368904340),(1268,9445872482559699689625),(1269,563017030140657693),(1270,8389492796),(1271,13826056329),(1272,68725986787357),(1273,475415221995915066568398602293),(1274,12885450805),(1275,435803256654214220941869826184),(1276,53332153090118),(1277,13221101638),(1278,2150145892881844370974053398265860),(1279,9445872513900143747260),(1280,9335106447525834768546),(1281,9002970490152766570589),(1282,67627213692964),(1283,1139531116677685405),(1284,5132068673496698157918931013468192),(1285,454914145604214861),(1286,74357940971349493985566868),(1287,139100368904339),(1288,139100368904325),(1289,8389492828),(1290,42041825443638678169279933591151755396),(1291,436895898602479645),(1292,62128917299232),(1293,1153027620096925856),(1294,1026926273861558336),(1295,563017031214440493),(1296,77379886400854259230040221),(1297,508960090515308561),(1298,55531511914578),(1299,810733700538114069),(1300,118210252128422),(1301,9445818464106941120593),(1302,8191210155471317229725),(1303,117658348167263),(1304,1026919676791791668),(1305,563017029805252677),(1306,125358554259621),(1307,134153036538020),(1308,74357940935336641831592114),(1309,12818792558),(1310,62871263824369476659413128),(1311,1099004215777730733),(1312,9003056068993060470853),(1313,76473450434700800018350225),(1314,563009333827764284),(1315,8633945525140149616802),(1316,122057536045215),(1317,6936790978778857381956),(1318,7084401004151520624668),(1319,563000536661000252),(1320,55531042111558),(1321,1098981675319574661),(1322,1359935),(1323,8560081976655388778629),(1324,9335097462319832473764),(1325,864776896871931929),(1326,436895898602676292),(1327,76168082578372321199407124),(1328,436900846605959197),(1329,436900847075696665),(1330,7121298999746992791697),(1331,1126004373065261210),(1332,563017031214735452),(1333,549707644132965457774102315142),(1334,959370086871089300),(1335,8449599696438547349637),(1336,1031427680908943508),(1337,9224480056518695886995),(1338,117108659953811),(1339,562996688168853533),(1340,9297861642867715055701),(1341,7084410007501344563347),(1342,1139528917520195737),(1343,7010483411371720597646),(1344,73752887527039391577047172),(1345,436900847075713053),(1346,8412580039323250475072),(1347,1108007568621101269),(1348,119860593524803),(1349,563017031214342189),(1350,623995531359238162279860240532),(1351,9002984003701568995476),(1352,75566940623001156840734867),(1353,67076048298015),(1354,562997787881611284),(1355,9076811512942943682697),(1356,113260906135695),(1357,103366240837765),(1358,5838725145),(1359,60478978572310),(1360,16510263462),(1361,1031423831812767891),(1362,810733703222796349),(1363,562996688168656916),(1364,135802303979653),(1365,62870636662092569238446216),(1366,12953370783),(1367,8188207198),(1368,8389533790),(1369,105565935476894),(1370,16443228326),(1371,42540407589468783513700220804445634732),(1372,118761685827731),(1373,55531041751060),(1374,563009333827960868),(1375,73752924596188818204934349),(1376,869298644079460476),(1377,8412580035474758303764),(1378,9445872506202152771741),(1379,62128715735071),(1380,7382802470),(1381,9003038032051945513128),(1382,9445746381770938777757),(1383,135253286338695),(1384,66497856833789775383339156),(1385,33551012250549086773936162),(1386,68725181480989),(1387,8389378135),(1388,77380144839928223009882272),(1389,950352440980553860),(1390,5940540695810086182979),(1391,4611924736697845391380),(1392,62129789337617),(1393,7584104486),(1394,7584129062),(1395,815220258809544789),(1396,11208007750),(1397,55531914567716),(1398,77379886400854259230048413),(1399,77380144839928221734797469),(1400,7584186416),(1401,8255291462),(1402,1556519),(1403,134153036537877),(1404,563017031214735420),(1405,1135024764445753439),(1406,16510238759),(1407,42540427909024748703890405990354649232),(1408,6644547646),(1409,846776246755106969),(1410,118757994471557),(1411,74357940971355542574612628),(1412,62126970511368),(1413,954849988797194324),(1414,9445602264932722991264),(1415,563003286044188704),(1416,77379886400860856299806865),(1417,1130537659506532500),(1418,77380587354613805667205188),(1419,77380144839928223479644320),(1420,6308945942),(1421,75564874335441879278280861),(1422,14832083004),(1423,68725315715103),(1424,1031423832416747653),(1425,108308674134052),(1426,74357239941053491283902625),(1427,103366240018453),(1428,1108009218291196117),(1429,5829855743160894341144),(1430,6308945958),(1431,12751511639),(1432,6936791004618454507588),(1433,16510263471),(1434,131955623321684),(1435,124807187701924),(1436,516135),(1437,68725986549789),(1438,8412417927879613653052),(1439,968391031027835033),(1440,633901772974231069891986161824),(1441,1112486974831362195),(1442,73752924623199418436657316),(1443,43985028849681),(1444,9445818439364506919072),(1445,9445840957362442461344),(1446,1013428676367425684),(1447,12818817118),(1448,1058452028122964055),(1449,9335183033458511675554),(1450,14966841469),(1451,9445818464107209556049),(1452,7583694865),(1453,121501874036756),(1454,62129655119889),(1455,5839028232),(1456,1107991074134466718),(1457,633896030576466281221019943071),(1458,9445818464103182475345),(1459,76473561115161943271424148),(1460,140750441799840),(1461,6308946005),(1462,9335106449725394895010),(1463,11208106071),(1464,12751609943),(1465,73752444949314401467441285),(1466,12953313319),(1467,810734800721338420),(1468,1108004270018969766),(1469,12080840745),(1470,9261364533069014925476),(1471,76171181775500138817142804),(1472,1135032458745126981),(1473,125355601207437),(1474,14966907014),(1475,77380144799411771899838671),(1476,77379886400860856299815057),(1477,1153027619291521184),(1478,972883633055670420),(1479,9003002017000365129797),(1480,5192923326925279062997258722361504),(1481,564567155771003225575670390932),(1482,454914145603788825),(1483,62128917086216),(1484,90716488089668),(1485,633901773785995908721946362037),(1486,1108003719927611487),(1487,633901773675243375687850434728),(1488,141303352131649),(1489,8633945523490613641361),(1490,869298093987987519),(1491,6510305342),(1492,64079746868077093224218708),(1493,1130538760897487046),(1494,968371786755506323),(1495,968373436022988947),(1496,968373436358566035),(1497,490942942623146004),(1498,118210453479583),(1499,81919321194564),(1500,53332421550148),(1501,67077793366095),(1502,1026918033095172228),(1503,53332421550112),(1504,4501496501875354673202),(1505,9445872510600199241915),(1506,887303695062114436),(1507,981897982156210240),(1508,62870636594536924620849285),(1509,999903582156488863),(1510,7584129094),(1511,67076518010911),(1512,15301705763),(1513,563012082607079492),(1514,138553766846531),(1515,16912310332),(1516,68727060865084),(1517,307042983687519092713074475045),(1518,68725651284027),(1519,68725651234845),(1520,68727060865116),(1521,107762407972931),(1522,307042983687519092713074475052),(1523,20605305834442053500828298921227198496),(1524,7181475876),(1525,6576857095),(1526,2150185509683442860682403876225028),(1527,53882579968032),(1528,869298644079050780),(1529,139101174407316),(1530,7248584772),(1531,119687567288490562035482690),(1532,139101174407332),(1533,1008928926910234782),(1534,77380587498732848476881044),(1535,876638),(1536,6308765755),(1537,454917444675936324),(1538,134702322122836),(1539,6778183687),(1540,9003002018100078477460),(1541,43985163067417),(1542,67076719501344),(1543,108312969494662),(1544,53330877554705),(1545,17614177713508382658974747613263503364),(1546,53332488224799),(1547,8634103167071704154212),(1548,68725986803743),(1549,14429962421),(1550,76170185763930494244798588),(1551,95507501216557454743404572),(1552,14966300734),(1553,73752592532275842887622813),(1554,12818792542),(1555,74357129229057802643062919),(1556,118761685827679),(1557,90716957876292),(1558,12684599388),(1559,118761684983879),(1560,7181475908),(1561,7382483003),(1562,5111771402567281864138860839272596),(1563,72845418376549428609794188),(1564,16040583290),(1565,563000536661106765),(1566,2271899778577775274351287710793772),(1567,2271899778577775274351287710793789),(1568,981902380337037398),(1569,77380587633871626241056925),(1570,1153027620096835743),(1571,122060287959250),(1572,50583642480708),(1573,9335178530960543547549),(1574,9335151509363249086651),(1575,55530034888709),(1576,117110941851805),(1577,53332488224785),(1578,73752887684684622807072900),(1579,73752887684684622807343251),(1580,77380587606848379813331131),(1581,1134993975838253151),(1582,42540427933790804815610302520303665314),(1583,8634103167071704154309),(1584,14942340134597927993410),(1585,14610298741271156064322),(1586,1080987069898653895),(1587,563003286043754525),(1588,8892384591956164354210),(1589,134153036538019),(1590,954842292349993041),(1591,66800973678358627643179140),(1592,9445602263833278390417),(1593,6678284360167790911556),(1594,959366236432547868),(1595,869294244891959444),(1596,72845455265533977341075596),(1597,604185469190841254758529122461),(1598,53198639737299335484866695),(1599,562996688168656921),(1600,68726255534157),(1602,130307430326404),(1603,563005484933226573),(1604,6577332303),(1605,34563822548854970544230584226231156800),(1606,1324097326197047335),(1607,655427),(1608,1107989973884592297),(1609,10773389459995748507652),(1610,563017030878896181),(1611,139100368904345),(1612,14757530380152145592326),(1613,53332622442513),(1614,53332622385169),(1615,9335065929974743187604),(1616,925790),(1617,436900846606229533),(1618,8255160407),(1619,9002857884217955819673),(1620,67102983767833649421090950),(1621,563012083211083824),(1622,76472859994752709356159124),(1623,436899747228942367),(1624,76473782561672966145056988),(1625,626473226745202394264628797460),(1626,77380587561785990764036255),(1627,121502545199136),(1628,66497856775238581711110277),(1629,77380587593333730224390304),(1630,1108004270019068111),(1631,8389533766),(1632,8389533783),(1633,9335137997463043195040),(1634,1098995419684708505),(1635,117110606307481),(1636,7584104527),(1637,62128917037087),(1638,62128917061663),(1639,62870636653085369849487496),(1640,16510337211),(1641,74357203029548196576247966),(1642,579414276066963901515499298961),(1643,508960090515300369),(1644,549711271021176837991572848782),(1645,761196308224704657),(1646,761195758468890769),(1647,9002984002601856114836),(1648,436900847075991583),(1649,1013428673951506580),(1650,8302007727800557535380),(1651,999917878962151559),(1652,633901773896676366566597107844),(1653,6510272579),(1654,8560081976655523029127),(1655,579414275993122874328551260319),(1656,88517196365916),(1657,121506840191070),(1658,436900847075713049),(1659,11208007747),(1660,138003609223383),(1661,76472860125378542650794137),(1663,77380144848956864553558185),(1664,548872),(1665,954851641956786217),(1666,9445872510601273245907),(1667,77380587498748243787522253),(1668,68010305583082145873928345),(1669,62129789476881),(1670,1108007568822436055),(1671,959350843269759043),(1672,77380144848956864486310063),(1673,13826056359),(1674,436899747228549151),(1675,66498041368793302781083801),(1676,1031408436501831745),(1677,16510140563),(1678,9076811512942943166601),(1679,14966907047),(1680,14497276094),(1681,135253756272818),(1682,9076811512942943682738),(1683,1013398437112602677),(1685,16510509246),(1686,118757994471491),(1687,9335065929974743187652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690981,get4 s2690981 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690981 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87e08486fb0651 0x2f8c466813b000d 0x151c49a88de800f 0x2c1c36f896116ce) (w 0xc9c1b1814703fe 0x235443081090df6 0xec0a4476b8612 0x349c0a548d78062)) (q (w 0x14c5bc4b67913a 0x17325f1c6ff00a2 0x25f444e4c83888a 0x1daa4bec33d1a32) (w 0x232467588cd0a4a 0x42437d8b070dfe 0x2184458833d113a 0x1bfc543476b91aa))) (q (q (w 0x17844648599150f 0x207c2af81b919d6 0x1dac0ff88cd03e2 0x33ac464476b9a5a) (w 0x207e2928521119a 0x12bc647476b8ed6 0x1f7e0fd88cd0fbe 0x23441848b99043d)) (q (w 0xfa419e897d113a 0x2fca40fc81f07de 0x15d4544497d8212 0x146427e8cdf0922) (w 0x1bfc29084db0a2e 0x12463b588df0de6 0x20f40ff87471969 0x14244fc85b5119a)))) (q (q (q (w 0xfb446a886107d6 0x52c5b387de90c3 0x14842488d0f17c6 0x22c44be88611192) (w 0x12463b588df103e 0x3742ea8add0285 0x17427884ed191e 0x23141f483ed1a02)) (q (w 0x1be4194476b8922 0x51a40fc3090fbf 0x374681825184a2 0x23141f483ed09e2) (w 0x3d419448618922 0x2eda544c6f90452 0x124446283e907da 0x2b74693825095bb))) (q (q (w 0xf9c1888a89113a 0x1dac4668861110e 0x9bc11e863c84a3 0xfbc1f58031007a) (w 0x1dae4308887000e 0x26bc44e83af13e9 0xcc413782710452 0x1dac128824700e6)) (q (w 0x94646a8861110e 0x1a3c12084b10ecd 0x340431c863d191e 0xfac126864111b6) (w 0x4bc1f780050006 0x2184443400384a2 0x33dc19b40038006 0xc2419486d111a2))))) (q (q (q (q (w 0xc20c803b146a 0x50a002c0070922 0x1418c400783e6 0x23141f783e907da) (w 0xe248800311a2 0x16272815d01b5 0x207a128c16106c1 0x6c3df43198452)) (q (w 0xfbe47580170022 0x124607a81050f7d 0x139607980ff0f7d 0x1a3e114830b0649) (w 0x10fa3b3c2df12dd 0x8d23b5c4610a62 0xe5c40e4235807a 0x18f415c824090c3))) (q (q (w 0x4d42f148878c72 0x1d1439941358876 0xe14626496f8722 0x3bc1cc49f58516) (w 0x155c5274a3581c6 0x5c00d880095bb 0x1d825b3c80d0022 0x274a5ccc4df01fa)) (q (w 0xa2a4e9c57109c2 0x1cb41548bb786aa 0xac1354c4d8e62 0xb4135402b806a) (w 0xdd44f54c8f8072 0xdcc38e49eb8e06 0x12bc0e085e2996b 0x33f6293814699ef)))) (q (q (q (w 0x1cba681c5230a29 0x1b5636a86e30722 0x51c58280f30f59 0x34660828b209a1f) (w 0x3242693c29b04d5 0x108431e4d298766 0x2f42696c20f0416 0xa2a698c8710cba)) (q (w 0x2ccc1d78a4705fe 0x21d41038d31123a 0x17c440a42ff8612 0x21d41038b070202) (w 0x2b5a17fc2ff10b2 0x1bfc4348ad78b42 0x2b5c28c88689a63 0x34c4105863d0836))) (q (q (w 0x83c38186cf099e 0x2b8c43d4d31841a 0xffc4c688649a67 0x83c104861f07f2) (w 0x87c312898c9a6b 0x34de2df842e931b 0x134443486ff1a49 0x34d4438898d10ca)) (q (w 0x34c443686cf099e 0x1c0c184820f041a 0x1904567824a931b 0xbfc2cc887b0a3a) (w 0x21b41d085571242 0x148c48e8b33066e 0xc2426888690dfe 0x1c0c4c686cf099e)))))) (q (q (q (q (q (w 0xbfe37c820d041e 0x26361b18b1d0a01 0x42410f83270c4a 0xc2437c82ff10ca) (w 0x83c38186cf099e 0x263419342ff841a 0x21924c6c6fb0212 0x187c1fc898d07fe)) (q (w 0x1b3c26782ff10e2 0xc241078209041a 0x190469942ff8e06 0x83c105834710a2) (w 0x349457588709a4b 0x24ca698c20f0412 0x4444704d358dfe 0xd6419348e18df6))) (q (q (w 0x1bec18480fd1666 0x261c3d643598dfe 0x1bfc37788e106b2 0x21443098d2d10d2) (w 0x34943678347099e 0x1fd469888650df6 0x81c106870305fe 0x1eb217fc309041e)) (q (w 0x2a2419b8105048e 0x2baa1acc3090632 0x2862544c20f0412 0x7244ce88330b52) (w 0x3f440a87f50f5a 0x2a2443289b512fa 0x1bd41c58a5317e6 0x21fc5fc822910e2)))) (q (q (q (w 0x222a692c30905fe 0x994692887b0e8a 0x81c1c58bf90442 0x222e17f887f10ea) (w 0x20543fa81c70a99 0x107c4da8b3f17ca 0x21941fc845f10d2 0x2f4430f8d2d0c7a)) (q (w 0x1a8432088711512 0x9d410782090416 0xbfc43f830910ba 0x1fd20e3c88b10b2) (w 0x71c6994275868a 0x21420e3c20f0416 0x24a242ec1c70686 0x306c41983a10b52))) (q (q (w 0x24c42778869176a 0x1cdc06e88150ab2 0xc2442e885917e6 0x1fd417f887f0dea) (w 0x25f41a1885890bb 0xbfc43f885d10ca 0xd1c3fa81c710a2 0x34d20e3c1c710a2)) (q (w 0x2194434841b0a3e 0x21c454482d90c7a 0x21b4107820b0c82 0x41449742ff838e) (w 0x214417f8d3290bb 0x82c0e3886d0276 0x34b443441c7841e 0x2eda445c6ff05ff))))) (q (q (q (q (w 0x1e419182730536 0x24be43a8207044e 0x20544dac56515cd 0x219437a838110fe) (w 0x81c10f83290646 0x21c41848b3310ea 0x36a1acc88b06b2 0xebc1ad8b070dae)) (q (w 0x1eb41ac82210516 0x71c43a8207125e 0xcdc123891d1666 0x1eb21acc88b0612) (w 0x91c1ac80f5020a 0xd66184888b066e 0x8a414586131471 0x21d410383210442))) (q (q (w 0x24be1a288588643 0x28e61ac87f5075e 0x21c443f85651729 0x2f4640a86f90dea) (w 0x2f441928a47125d 0x36407c88650642 0x1fd443a820701fa 0xc2448e8b3306b2)) (q (w 0xa6c5e88a528643 0x21941398a390516 0x2384113810b005a 0x247412383210f5a) (w 0x21d410383371666 0xd643fa81c70612 0xecc4db41c79116 0x9d2445ca470643)))) (q (q (q (w 0x1bfc599427586b2 0xa2c1d7891c86b3 0xc9c19186d10442 0xc2443a8207148e) (w 0x71e13a8859038e 0x71e0e3835905fd 0x151c2af896110d9 0x205456a8865126a)) (q (w 0x1b7c5f9838910fe 0xc24368832706c6 0x21942ac893084eb 0x21a406e8109102a) (w 0x1b4437f82750e6e 0x21b41a387f50612 0x21441a188590276 0x15645414275838e))) (q (q (w 0x1cdc432881505ff 0x248443f86f512fa 0xe841da88330b52 0x21b442c8275123a) (w 0xd1c09d83430fea 0x71e0e388510612 0x52a13ac95b0a15 0x1bb4194435997c6)) (q (w 0x1604341872e925f 0x5c00d87ac92b7 0x7941ef4a398022 0x82c3a28d329507) (w 0x117c21b4bd1841e 0x34c623584149a4b 0x2b8a699c1ff07c5 0x1cea105c20f0416))))))) (q (q (q (q (q (q (w 0x1c6a107c7030b42 0x148c5a64d398cda 0x33be0f28cee9a77 0x34f637c837b0d1d) (w 0x205269fc4330bb9 0x374081831d06ea 0x71c42a8209041a 0x350e03981429a83)) (q (w 0x215268ac1bf1a29 0x20526a2c1c7067a 0x7c443688331676 0xc7259dc1ff03ca) (w 0x824106837501da 0x1d9a6a3c1c710aa 0xcf442c4a1b9436 0x1a0a6a5c1ff1a93))) (q (q (w 0x12a26a6c4730556 0x149c0a544a98aaa 0x35462d085dc9a9f 0x16143984d53895a) (w 0x355e0fd83e29aab 0x2c6a6acc48b0c19 0x2e1428c4d5b861e 0x357e03c814c9abb)) (q (w 0x21ea51cc8751471 0x123434f420b8416 0x19ec6b0c6bb0d86 0x81c1d983af0516) (w 0x90c5b64d6390ea 0x358c6b2c3dd0662 0xcf4428885905ee 0x215443a8207067e)))) (q (q (q (w 0x21526b1c20b038e 0x1fd26b3c1c70682 0x16045a04d698682 0x35ae2718ada9683) (w 0x148c0ff8517160a 0x34b443486ff040e 0x164433c872e9adb 0xcd44d281f10792)) (q (w 0x82c43a82071976 0x352469688690dfe 0x1b5c37684db09c2 0x21a437f85170dca) (w 0x32ee0e388551a5a 0x21443208a8910e1 0x32ec2908865067e 0x34b443481c710aa))) (q (q (w 0x2162438c20b1ac6 0xcfc19e88511ada 0x182a544c1c710aa 0x21c265dc1fd0986) (w 0x71c42a8d691512 0x26c61c889b090e3 0x81c4d285470bbd 0x21c42cc820b10ea)) (q (w 0x1f542578d650372 0x216417b8cc303f6 0x81c19f833d10a2 0x82c0e3885510ea) (w 0x177e43f8d670fea 0x160425e8d4b0c19 0x148c2df85bb1472 0x359c3fa85df10da))))) (q (q (q (q (w 0x21a443f820b10e2 0x82e0e388551a5a 0x27ac06e8d3b10d9 0x2bb41b18815063a) (w 0x1fd417b8b3b162e 0x83419f834110a2 0x21a41048875040e 0x21640e388551a5a)) (q (w 0x82a2efc20b1a8a 0x6e42f147d59a82 0x166425687d5028e 0x21ec26d85210a2e) (w 0xd043fa86ff0bbe 0x34b443481c710aa 0x2bb41be8a1a8bbf 0x20540f887d596d2))) (q (q (w 0x1fd42ef88651a8e 0xcf41a0885110b2 0x215443a8207067e 0x1f522efc20b038e) (w 0x2b7a103c875040e 0x81c0a3881501ba 0x824106833f10a2 0x7fc10581c710aa)) (q (w 0x177c4368d4510b2 0x81e0e388551ad2 0x21b410385231ad1 0x215469688690bbe) (w 0x21645e88207838e 0x8260e38855067a 0xed449085a91065 0xd8c17b83db0742)))) (q (q (q (w 0xcfc42889350e96 0x7c4291886d0aae 0x82443f8d47102a 0x21a42908865040e) (w 0x1fd419e88591a5a 0x8260e388550682 0x205407b8d4710c9 0x52c5f18d0f0f5a)) (q (w 0x82459d8147160a 0x21fa104cd2d10d2 0x35a4103820917a2 0x21546a481c710aa) (w 0xc3ff41c7838e 0x81e08484908007 0x26c2104c6fb1331 0x1bec611420b8e8a))) (q (q (w 0x12461a08002841b 0x341a1c9c6f90725 0x1bc462c45df88ca 0x1f5637a89928f5b) (w 0x345a3fac6ff130d 0x192c3b547ff8712 0x1a3e37c868e8ed7 0x315a40ac57510c5)) (q (w 0x158464348338df6 0x215637f8b7890a3 0x2e6a429c8530005 0x192c33848598da2) (w 0x218e37d8c7a8ce3 0x25da432c6f5173d 0x1d1c19748698df6 0x21b637a8c5c865f)))))) (q (q (q (q (q (w 0x121a438c1dd1915 0x2c04144878b62 0x110426540818102 0x3408e4083899a) (w 0x112c2e74117822e 0xd0c03f411d8b96 0x133626f88328997 0x30ea2e5c4591415)) (q (w 0x128424345cf8ac2 0x14644f28ada890f 0x2fe2250cab90dfe 0x155421f48338442) (w 0x2c4c4d148758a92 0x1bcc2c5810f072e 0x21fe6a6819490f7 0x161440e49778e66))) (q (q (w 0x266623587329327 0x14324d2c6891455 0x26c621084d90242 0xfd2505c5290c0d) (w 0x1bb401788c700e6 0x108431c4a1b8422 0x2e3a51cc6111457 0x2a262848437099e)) (q (w 0x2b7e1a3897d1011 0x1cca59dc909182d 0x18fa5bcc67b072a 0x108c345850d0092) (w 0x1b2c243843f0732 0x1b2c2774b9b838e 0x2f460228240973f 0x305e039824704dd)))) (q (q (q (w 0x2e7c2cc8d3f0c79 0x308e27985270a3a 0x30ee009800b0235 0x5b262bc4210a19) (w 0x31660da81b703b6 0x31762b08a3309d9 0x71c3a9876901e1 0x1da607a81468ea7)) (q (w 0x42437d8729043d 0x31ee18488e08e53 0x321e29281ff0299 0x291c3b382c504d5) (w 0x165428042c58caa 0x110c22783f11917 0x343e20b85009a0f 0x20b268bc1bb1431))) (q (q (w 0x9145238ac118ce 0x7941e9826b145e 0x341c03981430372 0x8a419482150dda) (w 0x31ec08486fb11a6 0x34b61c4838b0a42 0x113432984c70d7d 0x9143218a47088e)) (q (w 0xf4c1eb826b04e6 0x1cc0a182c503f6 0x854376830d1a0e 0x31ec08486fb0652) (w 0xb161c4837b0716 0x24541ebc9f11059 0x34ee1c4838b06c6 0x2b6c68382450661))))) (q (q (q (q (w 0x291c1c4838b0df6 0xb141088c7b1a76 0x4240a183c91a5a 0x111429e8d0e9a7f) (w 0x343e26f8b9902d6 0x1bec0a181e51a7e 0xe241bd8c7b0212 0x1bec6874d3f9a5a)) (q (w 0x1bec50d8d069a1f 0x322a50dc2110212 0xe2c3a54c8b882e 0x1af42e482ca9a83) (w 0x11bc2328d410597 0x1d2a2e4c44107c6 0x140423584630596 0xf8c64584410b92))) (q (q (w 0x2e6468781631282 0x99c0398a1b09be 0x291c3b38d3f0282 0x34b416282111a76) (w 0xe1c1c5837b0712 0x148463d81090df6 0xb2e39a874a858b 0x42437d82c51359)) (q (w 0x916122826a858b 0x21bc480888b198d 0x281457c42c5858a 0x9c46768a1a8b93) (w 0x8a41c4838b18f6 0xf4c131814c9117 0x8a4266888a940b 0x222e08482c5140a)))) (q (q (q (w 0x1cc3b382450515 0xc3461a8d0708a2 0xdec1c482150dda 0xc8c19483870716) (w 0xb1463d81090df6 0x91412c8148848b 0x522502c2c50212 0x2814663888b04ce)) (q (w 0x91608482c5048a 0xb163e981cd1025 0xb140dd81c10fa1 0x186c14a866e858b) (w 0x1f5a445c6cb0c3e 0x1fac00b80110036 0x286e6ac8606940b 0x1aa2645c5850e69))) (q (q (w 0x2eea663c2b10572 0x147c6974bbb8d8e 0x1aa4148867099db 0xdbc38e4d078d4a) (w 0xb1c1538bb69a1f 0x6c44b981910326 0x3f455184cc8323 0x2ede02c8514854f)) (q (w 0x145a696c0530a29 0x1bfc55c842f0b7e 0x19844c24d3b8026 0x71c30f861d08be) (w 0x1c242d5873a9a7f 0x4942da82749a83 0x4942d6850a84eb 0x16ac2d889849a8b)))))))) (q (q (q (q (q (q (q (w 0x19fc3964d47838e 0x11642f04d499196 0x71c5694d4b8bc6 0x260e3800895a7) (w 0x27f23abc1c70ead 0x71c1cc49fd838e 0x1d660e387588733 0x1e2a3afc1c70ebd)) (q (w 0x71c3c6478b838e 0x1e260e387888f1b 0x9da3aec1c70eb9 0x71c46c4277838e) (w 0x2fb60e38bec91b3 0x304a4c2c1c71309 0x71c51a4c13838e 0x28d624f8984838f))) (q (q (w 0x3536039824704e1 0x1eea6acc5a919ed 0x12bc3f74d638f2a 0x12bc25687ec9acb) (w 0x35a634f86bc9acf 0x1b6c3738243066d 0xa2a6b6c73513ea 0x1b9c38783370486)) (q (w 0xa6435e4d6f8db6 0x1ec0a54d71854a 0x1e243bf82409ae7 0x35de25686a89aeb) (w 0x20826bcc61115d5 0x240400d8011002e 0x35f61cc843e9af7 0x35fe2c6857916cd)))) (q (q (q (w 0x2b32633c1cf18cd 0x7d41f04acd86fa 0x360e2718c469b03 0x16424ccc4691331) (w 0x361639787330e1a 0x1fa4edc6e713b5 0xaa40ca4b7b96f6 0x34b40a242ab8556)) (q (w 0x1bb436f83349b0f 0x1e1c3dc85689b13 0x363621785149b17 0x363e154829f07c1) (w 0x1a4439d84790d49 0x8fc34b863e9b23 0x261421f81c70846 0x16c420e8508847f))) (q (q (w 0x1dbe3ab876e9b27 0xa0e13c82830735 0x27f23a9c0cf0ea5 0x10042f284ef093e) (w 0xfec6be4d9587f6 0x16d4092850a9b2f 0x366609d89008a17 0x1cba6cdc33f1129)) (q (w 0x367632986590de2 0x151c2ab87331229 0x1bcc3974d9f8ca6 0x24226d0c6530cb2) (w 0x33144064da38c5a 0x51a6d2c6fb068e 0x3643d14da78212 0x294c19386ef1b53))))) (q (q (q (q (w 0x20326d5c6570cb2 0x2a544164dad8202 0x50a6d7c0dd0202 0x2a826d8ca9b020a) (w 0x28140348255047a 0x86444a864705f6 0x1be431882290c52 0x111c1678ae71212)) (q (w 0x195c3298451089a 0x36ce1e783c71b3e 0x194c32c86f50e5d 0xa5c1fd8ad29b6b) (w 0x2f7c27987190e7a 0x3743818935174e 0x1b8439b8327105a 0x10546cf8db30da2))) (q (q (w 0x148429188eb1af6 0x2354228844d088e 0x24541e68db10742 0x36ce1e783c71b6a) (w 0x36be0848daf11d5 0x24546d988f7135a 0x36de1e783c71b6a 0xc8c11c82630285)) (q (w 0x23dc6db86f91b5e 0xf346d8827f1b66 0xf3c1e38db5122a 0x24546d781469b67) (w 0xf1c6d983cf1b6a 0xd643d14db7879a 0x36cc6db8c410ed2 0x114422684471b62)))) (q (q (q (w 0x24526d8c3c7079a 0x1a2c6bb4da19b42 0x36de1da884a9b67 0x22ac48882f71b35) (w 0x2d645024db99b62 0x22ac6dc8d9b05ea 0x113422382cf1b62 0x1b5c28e4db188a2)) (q (w 0x36ee1a38b669b73 0x18ca6dec3471129 0xd044554dbf8e06 0xf1c1e78db51b83) (w 0x11342288db116ce 0xbdc6de43c7888e 0x2d9c1d08dbf1222 0x111c22684511b62))) (q (q (w 0x32aa1e3c3c7122a 0x15642f24cab8d16 0x35ec41681cd1b63 0x23ac2288447089a) (w 0x37160dc85e49b87 0x22aa6cfc3df1b3e 0x367c1c48dc7867e 0x35ec25788eb1b86)) (q (w 0x367e2288447089a 0x157c6e1c1cd0bc9 0x36946288ac1105a 0x12bc19f88ab050a) (w 0x111c6bd8d9f1b93 0xf1c09d8451089a 0x113417d8a05112a 0x13ca6cfc44708a2)))))) (q (q (q (q (q (w 0x3724475855715ee 0x18a431583f9046a 0x1adc1ea8d7b122a 0x9fc6cf87490e8a) (w 0x281444a86570ca6 0x111c228844d05f6 0x2bde11e83328d6f 0x225435b86f91b8d)) (q (w 0x1cdc2c882ca8d6f 0x203437c8da50612 0x4ec19f83471156 0x1144223865907aa) (w 0x242435b88950ca6 0xf7c0f4884a8597 0x24d439d83630b52 0x371a1eac68b0e06))) (q (q (w 0x367644a8d9d0716 0x1cec35485d507a9 0x22521eac7030d16 0xf546bd4d9f8276) (w 0xb3c6ce89151b3e 0xf1c228844d088e 0x2444142827f0602 0xb2e16589090d6e)) (q (w 0x92a180c6651309 0xf56142833117c6 0x1784475855f1b41 0x212c41685a914c2) (w 0x6e40f883d907a6 0xf1c1ea814b1286 0xf6660d88aa87ab 0x148447583ff0436)))) (q (q (q (w 0x225430883c707aa 0x310444a8dbb0596 0x3664223844d08a2 0x36bc48a421b912a) (w 0xf561848bf90652 0x2b0456a898d11d5 0x8e401e8aa906c6 0x1b7c39b882d07aa)) (q (w 0x9fc18483350da2 0xb2c30a83c7050a 0x11342238dbb0436 0x22aa10dc89508a2) (w 0x86e10d82cb9b36 0x2b821e3c107190d 0x113417a8a05059e 0x2444345844708a2))) (q (q (w 0x10da10dc21b05ee 0x1bfc37743d58842 0xc2432b865909b6 0xec20a46b78df6) (w 0xa145608db495c3 0x8d43144d99922a 0x3fc0a142358c56 0x267e4cf87a29b37)) (q (w 0x367607a81050f45 0x51a6cfc13b00fd 0x2b545604da181ee 0x164439a4da586c6) (w 0x24546cc87470dea 0x194c22884470cb2 0x36ee1ff89089b6b 0x368a6e4c0f70291))))) (q (q (q (q (w 0x368e32983f907fe 0x1ca253dca7b01b5 0x168447b47298612 0x1964379872c9b97) (w 0x258c3154dcd8ca6 0x194c14482851212 0x36b44164dcf8cae 0x33b626d8cec9b5b)) (q (w 0x15f437984db112d 0x374e4e785169ba3 0x28aa6eac33d1155 0x1a2c6ebc6330d8a) (w 0x1fac17c89111bb3 0x8646bc88ea9bb7 0x373c1938a370212 0xcf41a288ab101a))) (q (q (w 0x1b84368821b117e 0x98c1944ddd86c6 0x203445581010286 0x72c0e8833d105a) (w 0x376c6ee83c50372 0x1b4410d88bf059e 0x74637f88f70dc2 0x742131c3451019)) (q (w 0x32cc48a41d194aa 0x374084837111d6 0x19646538327105a 0x1402659c3630ca6) (w 0xcf445f4b239646 0x7445504ddd8436 0x373a0e8cddd1156 0x18726e7c9090df2)))) (q (q (q (w 0x22fa6eec293052e 0x22aa6efc21b068a 0x4041ce4aa19542 0xa2413f83250652) (w 0x378e1d3884a9bc3 0x86c6f2c4cb117d 0x73c6d641d183a2 0x379e07987a29b5b)) (q (w 0x37a6382854f0e31 0x203418486f91bc1 0x22fc19e83451156 0x37b629281469bd7) (w 0xc926f7c9cf0a39 0x2a826f8c6d10dc2 0x86c45f86ff067a 0xf140e5882c9543))) (q (q (w 0x378465983971bb6 0xcdc1d086d11be2 0x22ac40683090662 0x132c19e834504ca) (w 0x86c45f81d1059e 0x92a0e5caa111ee 0x34d20e8c05104ba 0x146212ec24b00b2)) (q (w 0x95c3154aa180b2 0x72c32b865304be 0x242437b84cb1967 0x22fc0e5823d05b2) (w 0x378c4904ddb8436 0x144c48a85990b82 0x91c3d1842f1ba2 0x22fc22686ff1a76))))))) (q (q (q (q (q (q (w 0x147c12e84db0436 0x376c47b82850396 0x34ee37b8cb284bb 0x151c39c86f31411) (w 0x1ae42f285e30e9e 0x1fac26384af03ae 0x2b24345891105f2 0x196412f8d3b1212)) (q (w 0x194c22684470caa 0x24040e5823d059e 0x132c10d88bf04ba 0x18b212ec21b117e) (w 0x132c39cc25f04ae 0x194c223800b082a 0x9740e5821b117e 0x32cc3788dea9413))) (q (q (w 0x2424504824b04ae 0x282610d81cb050a 0x24fc28c83bd1a55 0x86c1448ddf101a) (w 0x1bfc14281cb03a2 0x344c50482d911ee 0x28260e5823d089a 0x86c45f8dcf1ba9)) (q (w 0x23da659c1cb04be 0x98c69dc5230842 0x72c11e8cb3045a 0x132c10d88bf1412) (w 0x2826480821b117e 0x95c12e8da311d5 0x245456e81cb04be 0xc8c19483630dea)))) (q (q (q (w 0x203412383091b3a 0xcf41a282571156 0x9744758a090996 0x72e0e5821b117e) (w 0xef210dc1d51b59 0x19743fc425d8352 0x221c3af878084bf 0x32ce2a58ad29413)) (q (w 0x36fa6d1c3891059 0x10845e64dad8742 0x9fc55b83dc9bb7 0xf9213fc1cb0512) (w 0x72c0dc81c91b46 0x16a40df85e2956f 0x51a6efc4ad1b47 0x197c4c24de38206))) (q (q (w 0x2bd45964deb8cc2 0x2c145f187a295eb 0x133c2774df38296 0x37de02b842e9beb) (w 0x20b40fa838907c9 0x131c55b85e50abe 0x72c22684471202 0x212a223cd99093a)) (q (w 0x111c6e04ab78b52 0x72c32986550d7e 0x367a223c911117e 0xffc4848df98c82) (w 0x108447b86b711d6 0x127435d843b087a 0x1afc26187eb00ce 0x24440e586530caa))))) (q (q (q (q (w 0x111e40684471b82 0x23ac6fdc55715cd 0x23dc6e08dcf0d6e 0x1d1448a8dbd15ae) (w 0x244445f87491202 0x2b5c35b88f69b9f 0x187c649861a9bfb 0xd8c1c483d69bff)) (q (w 0x37ec6fe88ea87af 0x190448483411156 0x1d244808745122a 0x244445f8dcf1b7a) (w 0x3122223c80d088e 0x1f026e7c3ff0a9e 0x1edc25a4dfd8eba 0x20341a28446896b))) (q (q (w 0x1ede1d18c32888f 0x197e32f85cb0d55 0x196437a83971915 0x1a443544c8b8ca6) (w 0xda46c54e0188f2 0xe4439a4e03930a 0xe446254e05905a 0x7540e488bf105a)) (q (w 0x2032625c6530cb2 0x14c438c4dbd9b7a 0x4c44984e078e0a 0x49c1cc4e099632) (w 0xd9c38d4e0b8242 0x15f46e64e0d8e0e 0x1d1c6cc8dc09b9b 0x24044068263117e)))) (q (q (q (w 0x2abc2234263922a 0x2f4a131c2630e06 0x23aa5e9c61107fe 0xa443524c4b9896) (w 0x33cc1ed4dc18d52 0x22ac37a8ac10e6a 0x19641a28341117e 0x98c0e58653050a)) (q (w 0x383e1d08915101a 0x24a42f084ef1895 0x2b0439a80dd0a8e 0x22fc45586f517e6) (w 0x245470783450682 0x98c32982850cb2 0x38245874c4b901a 0x157c5314e0f8aae))) (q (q (w 0x383c4758c51105a 0x23ac0df8b0e9c1f 0x23dc5da86b71096 0xd0445f88ab1c1e) (w 0x20341318c4b068a 0xc243fa8daa84c7 0x1792625c6ff0dea 0xb444c24e0f8aaa)) (q (w 0x312c6e5890085a3 0x22ac6cc8ac10e8e 0xa141a28341117e 0x24541318dbd101a) (w 0x1aae22c86aa9897 0x198c38c84590d49 0xe246d2882c9b97 0x36b41ed4da5850a)))))) (q (q (q (q (q (w 0x1c642b2882d03f2 0x36ac37c89090cba 0x1bfc3fa88eb1b4a 0x111c0e583090d6e) (w 0x36ae6de8c4b0e06 0x38461d283a30f15 0x1e8a709c3b507c5 0x2424470831901fa)) (q (w 0xd8c6d28af911d6 0x212c4ce81ed07b6 0x111c6de81cb0b6a 0x1c0c1a088ab0612) (w 0x98c4068345117e 0x36ac4554da59896 0x20341a288bf0682 0x16d46db8da49b57))) (q (q (w 0xd1445f8dab11ee 0x212a6d2c263101a 0x1d2c2d483d7188a 0x22fc4558da51202) (w 0x312c38983450682 0x203422386a104c6 0x2bcc31942638396 0x24543a38d9887af)) (q (w 0x367418c8908888f 0x98c11e8247045a 0x31162688c5c901b 0xf8c5b887491221) (w 0x2d4413181ff0396 0x148c3b48df296e3 0x98c0ff8b7111ee 0x312e6d7826296e3)))) (q (q (q (w 0x1b1411e8a550c65 0x1a2c69d8a2b0c7e 0x36a454b463384c6 0x52c582814717c6) (w 0x295613186ff0a46 0x36663a385851589 0x170a537c10d14dd 0x194c32a86590e86)) (q (w 0x1e0c12045c38396 0x10fc16c8c070572 0x1c0c62289630e7a 0x1b442e189151bc2) (w 0xcc419b85ab0742 0x315c40685091222 0x13446c984210c66 0xa24142852511d6))) (q (q (w 0xc2413188d50c92 0x52c0398d9c8b87 0x1e8a319c263028e 0x1b7c1238d9d0ec2) (w 0xef40b5891d0662 0x322c42e863303ce 0x98c2288289050a 0x1e8c5a1899e901b)) (q (w 0x1cc03c83bd02d6 0x18cc0a481e703e6 0x98c2288289050a 0x312c48a42898612) (w 0x170e2e1880d0512 0x148c3fa8d9d0511 0x98c18485c311ee 0x111a144cd9f0276))))) (q (q (q (q (w 0x98a144c28916e2 0x254442544479a76 0x7fc0e587471c26 0x111c131852511d6) (w 0x18ce11e863e8b87 0x924488480d8662 0x24545a8827f0e92 0x33ea13fc4470b86)) (q (w 0x23ac2e880ed16b6 0x36646e68e13105a 0x194c228844d0e8e 0x141413181ff0396) (w 0x22ac19e88bf04fe 0xdd456a44478512 0x3dc41688eb0b87 0x52c03987a301e6))) (q (q (w 0x111c48a8147160a 0x22fc0ff8d9f04fe 0x98c14488ab067a 0x9fc52a88f684ff) (w 0x22ac19e88bf03fe 0x9fe48082630512 0xe2c4be87371b69 0xc2413187130dea)) (q (w 0x111e46381428513 0x2abc480c6c50c75 0x295611e89518d16 0xe845a1c9291231) (w 0x9fc5a8c5a115ea 0x2bd62d08af496b7 0x18ea5b8c0791b35 0x1e8a625c2b70576)))) (q (q (q (w 0x1fac02880751762 0x86c0a1884b105a 0x6e40e181cf03ae 0x245210dc27f04c6) (w 0x29842ab882d13ce 0x132c3fa8d9d0bc2 0xc2447583370436 0x1bfc131827f0d6e)) (q (w 0x52210dcb5b11ee 0x86c6ea46b7820e 0xc420a421b917e 0x212c53f882c9917) (w 0x225419f83d894ff 0xf661d08b5b11ee 0x2d6c47b83a11835 0x3b467b8a7e9a77))) (q (q (w 0x23ac3f580af0f46 0x148403c807b00e6 0xa140dc81470286 0x37413f8263089a) (w 0x1fac0fd8cda815f 0x2bc2f184af050b 0x2be06e826304fe 0x155c2ac8e051229)) (q (w 0x14844758c230a8e 0x19640578d130a32 0x9fc2e98653089a 0xcd436c823d1b12) (w 0x2d6c47b83310dfe 0x22ac10d82630742 0x24521ecc3d91a76 0xf6410d82891242))))))))) (q (q (q (q (q (q (q (q (w 0x7c4530882c8513 0x29fe13f82630372 0x12bc4698dbb0879 0x1ec03987eb0f46) (w 0x9fc131805d00f2 0xb2e14482ca9847 0xa1266dc6f11211 0xa161da884b19ee)) (q (w 0x98c13f80dd015e 0x24242ac8762815f 0x41c318882d11d6 0x1b644cf803b01fe) (w 0x194c1988335048e 0x1bfc131827f0cae 0x34ee53f88ea8caf 0x30428e80331ad5))) (q (q (w 0x1ec1358a991a26 0x212c67b87eb03f6 0x21e432b83b50b9a 0x174c0e58451089a) (w 0x195e37f826304fe 0x14640a185211a75 0x91c4cf8d1300f2 0x1bfc22683311b12)) (q (w 0x86432b828504c6 0x98c13f80af063a 0xf645ad88f713a2 0x86c16582891156) (w 0xcc41da85cc850b 0x174c228844d150e 0xc76131852104fe 0x151c1ff8cdb0e69)))) (q (q (q (w 0x24a448a84ef09e2 0x29fc1ed83a11242 0x72c3298659015e 0xa141b18b5b11ee) (w 0x86c16582891156 0x1464123842e815f 0x136c22686ff063a 0x378a142c2630a42)) (q (w 0xa14475428983e2 0xb2c5ad88f7015e 0xffc4a940af8436 0x98c07f8de68437) (w 0xb2e029851c850b 0x23dc13f8bb5156d 0x379418ec0af16b6 0x2ada1ecc8951b8e))) (q (q (w 0x404611814303b6 0x9fc1ec80af04c6 0x3652228c8bf1baa 0x3746ce84f30082) (w 0x9fc13188d50c92 0x31cc3e0888a8caf 0x16741ff8a250f0e 0x3374320884b1212)) (q (w 0x12bc48887eb0d7a 0x11e432b84a5095a 0x192432a85e5093a 0x98c0e588d50ca6) (w 0x22fc0e783d9015e 0x9fc228882d0ab2 0xc740e5c8bf1baa 0x9fc4ce8ab6863b))))) (q (q (q (q (w 0xa16057828508a3 0x1bfc324c42f0a39 0x1cc3d184e30ca7 0x7c4142814300f2) (w 0x16645ad88f7089a 0xf6413181cb015e 0x285c2678648850b 0x2d6c47b844d0dfe)) (q (w 0x20b413f80af0b32 0x114418e88ab050a 0x72e1ec80af0396 0x23ac13fc521150d) (w 0x2d6c47b82630396 0x1d62057c0af0b32 0x12c3a941cb81de 0xe64214850c84c7))) (q (q (w 0xe5c6aa42859c16 0x300c276431d8e86 0x11fc4ab43d9880a 0x11362d885090853) (w 0x11463ca87bb0ad5 0x2bc42138d410cba 0x1c6a32acbcd0d16 0xe2c43046578cd6)) (q (w 0x1d4e1a787848cb3 0x2fcc5fc80390229 0xe2c3a388648f0b 0x1d1c2c28a0a8f47) (w 0xd1c03f47bb83f2 0x15ae3dc856a8fd7 0x26143e087071a71 0x1c6a3e0c54f0f0e)))) (q (q (q (w 0x1d1c42247078e0e 0x20b61c5875507ca 0x15aa425caad109d 0x243a2b5c7870f82) (w 0x7e442247c18d4a 0xb3c1f0486183be 0x6b60ab81ac90f3 0xfac2a78429087d)) (q (w 0xaec1d6488b9152 0x24d44ab8921069a 0x10fa445c88b112b 0x16ac2d88703188a) (w 0x195e1b786569157 0x22fe08083891725 0x153c4c283650ad5 0x100420e8d7c8ad7))) (q (q (w 0xe2c3a383e4883b 0x230c64b881c91ab 0x22fa47bc89b11d7 0xc2439b48bf83e2) (w 0x23ae47587fc9213 0x20a2488c0af16a5 0x309419a4915917e 0xa2a4a9c6db0e02)) (q (w 0xcdc1d783b30426 0x30aa4cfc0af066a 0x29fe3998bfd0cb6 0x3ac2a885631af9) (w 0x2d4e37c89ac956f 0x23525adc3fb087d 0x284c4894bfd83fe 0x1c2c5e74c038c96)))))) (q (q (q (q (q (w 0x11fc384843e979f 0x242a611c7410e7e 0x309605788731986 0x298407581bb0edd) (w 0x226a639c0cf0006 0x2fcc3fd48eb91d6 0x1d4c23f87aa99b7 0x2ffc36489d10e76)) (q (w 0x1c2c1a6873e8d93 0x15842a787ae8ea7 0x264e4c988b893a3 0x34e642785851025) (w 0x22ea5adcb5b09d9 0x9c1314c25984a 0x134458c84ed0a12 0x12c63940278006))) (q (q (w 0x9c2688b190a12 0xfec211841c804f 0x10760f3881284c7 0x31ce3a187451171) (w 0x14c422884610d55 0x84c19946ab9c02 0x4b42864d3b842a 0x10fc3b8847d0b66)) (q (w 0xc26881c70012 0x2292004c0e301de 0x1dc648288b917f2 0x20626aac5a116d5) (w 0x16d4422894b076a 0x22945f980f51042 0x355440389051172 0xcfc5b585990fd6)))) (q (q (q (w 0x229468c84cb0276 0xcfc3f5880711fa 0x4a406a48198276 0x1d0c45640d5829e) (w 0xc24452414f914a 0x168419f813b1032 0x1b8c314481996d6 0x2ade0708ab69ad7)) (q (w 0x227a145c0af0515 0x2bc4a0489f815e 0x28360578a0c9283 0xe12510c0af1441) (w 0x2bc1c04385815e 0x291e0578a468703 0x2bb21bec0af06f9 0x2bc56c4aed815e))) (q (q (w 0x26be05789ae95b3 0x2c4258bc0af162d 0x2bc5b14b11815e 0x2db60578b6c96c7) (w 0x2c1a500c0af1401 0x2bc0084b07815e 0x2e460578b908023 0x269a5c4c0af1711)) (q (w 0x2bc5d149a7815e 0x5e05780169747 0x21b200dc0af0035 0x2bc62f486d815e) (w 0x218e057886298bf 0x330a634c0af18d1 0x2bc5774cc3815e 0x33560578cd495df))))) (q (q (q (q (w 0xcba449c0af1125 0x2bc626432f815e 0x1d9e0578766989b 0x6424fac0af13e9) (w 0x2bc6774191815e 0x2b360578acc99df 0x35ba6b6c0af1ad9 0x33c3b740af815e)) (q (w 0x291c191476f8006 0x35f656a88269adf 0x26b439b8d9586c6 0x229445c86f90612) (w 0x1fac09d880711fa 0x355406e824d067e 0x201c0f687f29b3b 0x7fc4134da59296))) (q (q (w 0x1745af4da983e2 0x22e441d81e70286 0x1d2456c4b5f8ffa 0x20626d7c82f1b57) (w 0x22e26cec24d1b3a 0x2dac2d08db59b3e 0x17421d4db7849a 0x155c4984dbb8286)) (q (w 0x371e16783da9b7b 0x6d26e6c01110bd 0xed45e542f185e2 0x1be448488131797) (w 0x201a484c547122a 0x369412689091b3e 0xf6c14e8cb89213 0x1541be828b10be)))) (q (q (q (w 0x84c161815702aa 0xed419881b1036a 0x24243fd881b1072 0x1cda14ec5471b4a) (w 0x2a5414e42c38df2 0x166419f87eb1262 0x16d42d08db71b3a 0x93440c824d16d6)) (q (w 0x343c6228984853b 0x2d4c47e473797ba 0x934265829c9033 0x2af43ad8720853b) (w 0x284c1838bc08e43 0x13b45ef87031156 0xc19f8b6b09a2 0x38414e824d0fd6))) (q (q (w 0xde66ee8378860f 0x185c07880d10d9d 0x1c0c4558a130eda 0x2dac26884ed080e) (w 0x9343f58003067e 0x3464988307053a 0x229445c88bf104d 0x1c545e04307900e)) (q (w 0x1c563ae87988c2f 0x155c2b28d9f060d 0x1fac19f80d10a8e 0x34614e8615049a) (w 0x3442d08d9f11fd 0x934265824d16d6 0x24145f988a481a3 0x1d6c06e89308eb7))))))) (q (q (q (q (q (q (w 0xcfc09d8d551172 0x31ac5c8479981a2 0x2ef2484c38b0dea 0x1e8c3b8882d0072) (w 0xbc442547a397e6 0x36943d1884f076a 0xcc41098b6c85e3 0x1d1c1da8b6907be)) (q (w 0xbc445288af1072 0x16842da8db51b4a 0x2dac2cc833f0fd6 0x34414e8615049a) (w 0x1f22068c7990a8e 0x132c068429d8036 0x7e44b840d1849a 0x197439042f18712))) (q (q (w 0xbdc5a48b628e43 0x7b440947998e92 0x37323d1c861104e 0x18aa48ac01b002e) (w 0x2af632082250cee 0x85410887df10e5 0x89433b862c8fbf 0x10c21d4b498c82)) (q (w 0x105403c827296a7 0x25043b383da9723 0x2f761bf87669783 0x256a4b3c1e512cd) (w 0x1d9c4d38d3d0e1e 0x23544b882df0fc2 0x1d9a3f0c6f50716 0x23561f283df075e)))) (q (q (q (w 0xdfc5b687671715 0x3a441c495b91aa 0x2fac44349a78fe6 0x4400b829c9717) (w 0x201c07488a4853b 0x1904339862c9973 0x85410883289aab 0x36d6308861e9b3b)) (q (w 0x289c3f880ed0ff5 0x2340478682944f 0x18a26dbc1950e6a 0x10744134dcd8c82) (w 0x78c3e8441d938a 0x7bc3e949c583b6 0x18824e2c9c51026 0x84c19b4dd58cba))) (q (q (w 0x3cc07f88209bc3 0xb8c177828a9bc7 0x259c0ed883a9bcb 0x2340ab828a92cf) (w 0x379e1c281950326 0x213c461899d0f91 0xb6c3554df39132 0x7840fc883a9c03)) (q (w 0x7fc0f9881c9c0b 0x1be41148a369c2b 0xeec1dc828a9c2f 0x221e30888869c33) (w 0x386e0fc839111a9 0x28025eecbdd1c25 0x8a46db4e138776 0xe5c19383230dce))))) (q (q (q (q (w 0x38240134db78dea 0x1dba013cdbd161e 0x1b6458d476f81de 0x6c00b801c961f) (w 0xc6447e4b1b8022 0xc645424e09914a 0x2a16268893101ba 0x1cc270ec1550321)) (q (w 0x200270fc6f51402 0x38863f880f90216 0x217a382c7050a69 0x64403c807302aa) (w 0xa2a0c8c8570286 0x39454a4e23875e 0x389e5b48b6c9c4b 0x9e2d08557004d))) (q (q (w 0x2042714c0d100fd 0x10fa66dc7fd19b6 0x2efc6a58e0b08ee 0x168409880e70bc6) (w 0x9c66d413187d6 0x168458c80dd0262 0x2072013c4d113f2 0x1872098c8c313ce)) (q (w 0x184410c89e78cb6 0x1bd45fc88331ada 0x1fdc40887f11012 0x304c3fe8bf11c2e) (w 0xfac2d08d930802 0x13c422e8dbd13f2 0x13bc2ac85490a8e 0x304e71484d1004e)))) (q (q (q (w 0x304c3fd812104c5 0x27e41f585a11632 0x9c277854909e2 0x1b9c4ba402789a2) (w 0xc9c6db8221012e 0x247c37a8323032a 0xd8c2758b308243 0x203c32e8af914d2)) (q (w 0x369418c87991012 0x37440387f70fe6 0xfac14288aa8f33 0x1e6407380df09a2) (w 0x16d40138e290e06 0x29a670588aa92eb 0x29a4429831917a9 0x1e6407389750a1a))) (q (q (w 0x16d40138e2909a2 0x25d606e87030e26 0x22ac06f80e70509 0x13444ba88b10ffa) (w 0x1e66381879892eb 0xe240ab87670ea9 0x36ac12f884c9663 0x8645988845108e)) (q (w 0x29c419181930422 0xde212fc5b50712 0x2be43088dbf069a 0xc645bf882906f3) (w 0x1c4c41388171b56 0x38a412f87a30e06 0x1eac3cd84ef0a8e 0x16c426884f107d2)))))) (q (q (q (q (q (w 0x1e8c2d58703188a 0x1f2a12fca950b6a 0x1ed416782f70caa 0x29c670b899d0eaa) (w 0x211c6d583791099 0x385c5388845106a 0x38a41c480f90216 0x16c41f487ab0f36)) (q (w 0x1e8c2d58703188a 0xb3c32a43798b6a 0x195670b87551052 0x291c538c2431559) (w 0x204c6d58b7f0caa 0x97c1bc8827102e 0x1c0c62287131c52 0x134427883e909de))) (q (q (w 0x2a542da80270f46 0x55c5e0425f92ea 0xde44a081b086f3 0x55c599828a8cab) (w 0xc8c49b81930442 0xc141424b3190b6 0xabc30b866b1a8e 0x2cc41b18a4d0e36)) (q (w 0x134418c88bb080e 0x20ec2a383e90e06 0x37c2182c81d0b6a 0x293414586178442) (w 0xcdc19883bb0772 0x3e408587c7048e 0x20747028309060a 0x22e442d87fd1076)))) (q (q (q (w 0x2a541f488ab04be 0x13444ba84f109de 0x31142da80271c52 0xde40c9425f8e06) (w 0x215c538837c860b 0xbac1bc81b092eb 0xed44ba8a7187b6 0x20e40f68e251036)) (q (w 0x215c452889b0ff6 0x16640138e2904be 0xbd404b425f8b6a 0xc140c783db08e2) (w 0x2bea182c3791282 0x166418288450f76 0x209c656883086f3 0x844110822706f2))) (q (q (w 0xde65f887a30646 0x1fdc4088da51959 0x13a41bc80e5100e 0xc74090437981ba) (w 0x20741938e050dce 0x39437a86591326 0xde445c87fd1186 0x1d1c3f0412181ba)) (q (w 0x201c3fb8811063b 0x884184899e86f3 0x212a3d1c323126e 0xe2c3ddcac10486) (w 0x90c14547e18f46 0x212e4a08aad06c2 0x2bc4258d79108d 0x1e1470b821901ae))))) (q (q (q (q (w 0x13a41848bf91066 0xe2c37a8c6b10c2 0x35c4b24785927a 0xe2c11388210ece) (w 0x26741da8309105a 0x21bc42289050ee2 0x2b245548af6905b 0xe64066868b022a)) (q (w 0x714705813900be 0x1aac203843f02e2 0xbd43f784f10cbe 0xed43aa8931059e) (w 0x237c427890d122e 0x1344274831d1b56 0xde42d885ab0b6a 0x220202fce170612))) (q (q (w 0x17a0e2c21117f2 0x20b40e2831d0f76 0x141409087e10f0a 0x38a401385b504be) (w 0x4861dd833080bf 0x197e50083798486 0x1aae37a885b135a 0x10142038285087d)) (q (w 0x45406686110c3e 0x28dc52988bb0432 0x16ac26884e91c2e 0x22c43fe83090b62) (w 0x1bd442d81e10cbe 0x10162da883b0d56 0x1f1c3ddc0d70361 0x294c1108e191336)))) (q (q (q (w 0x212e184885b146e 0x21865008e19136d 0x1aac202865f1095 0x216c461883b0dea) (w 0x9c714805f1172 0x17e12f85b50b32 0x1d1c0f68bdd11a9 0x226c4578839080b)) (q (w 0x38a402f8857114a 0x17e12f85b5004e 0x1d643cf89d11129 0xfac067879901ce) (w 0x1cec23f8b190096 0x12e26885090e06 0x24741218a47126d 0x12c09287f70662))) (q (q (w 0x2c6449083a101ba 0x336c49187e08097 0x17c013804b01ba 0x18d4367404b9c52) (w 0x1c0c39d834f04bf 0x4a4364825e869f 0x1eac3d082bb075a 0x142439d847f07d2)) (q (w 0x13c4284834f09a2 0x24c458c85610a9e 0x4a626887031242 0x245c4278a551559) (w 0x20b40e28dab063a 0x38a401387e10f0a 0x97e02f804b0252 0x1bd41c58b131329)))))))) (q (q (q (q (q (q (w 0x1cbc30889e6869f 0x385c10c8809015e 0xe2c3a38bf91066 0x201c3fb88110dea) (w 0x9c714825f1246 0x12e02f804b0252 0x24741218a4d126d 0x4c449083a10662)) (q (w 0xa2a098c0dd01ca 0x1f1c12180d706c2 0x3864057899b0662 0x216c51b8a530442) (w 0x197c35586f50612 0x248c41d40af90b6 0x4c409488c3015e 0x17c714804b0ffa))) (q (q (w 0x14243cf888a8097 0x4947058c450eb2 0x13443818b19024e 0x1d1c70d40af913a) (w 0x39c05788af024f 0x226c42b8a2701be 0x1ecc41c40af8ff6 0x2bc09488af080a)) (q (w 0x215c452889b0ff6 0x38a4013805f0096 0x197440b8dae804f 0x2b5438d88271052) (w 0xc643d183630712 0x1c0c2d085b51296 0x17e3a482f08097 0x2be55b839916b5)))) (q (q (q (w 0x16d406e804b0fc1 0x744ce88128253 0x12c08080f5020a 0x12e09485b5152a) (w 0x4a602585b50fc1 0x20b40e2831d1be5 0x12c09480f5020a 0x3440138e291296)) (q (w 0x2d7a025c5b50b42 0x20740808319143a 0x16d40978a850aca 0x38405741298b42) (w 0x1aac41d40af81d6 0x38609488c30b6a 0x216c4258e131335 0x3d408287c70dea))) (q (q (w 0x4c6171826a81d7 0x4a446180eb01c1 0x12c45c883b03ce 0x16842cc80271c52) (w 0x90c0e8404b8b6a 0xcc4070c3db0286 0x151c0c84129876a 0xd8c56a89351036)) (q (w 0x20e444d85990252 0x9c4dc8e290b6a 0x2502094c04b0b42 0x74654183e505d6) (w 0xe3c1bf876716c5 0x217a12fc74703a2 0x206c07f80f3133a 0x22bc09480dd152a))))) (q (q (q (q (w 0x26e444d883904be 0x16d40258857114a 0x9e0138e290b42 0x2daa025c3b31c45) (w 0x31ac18e4027804e 0x190411d41298dea 0x387212fc26b04e2 0x365a178c1e70b0a)) (q (w 0x17bc43043618802 0x201a31ac6f5135a 0x168401386c9868a 0x37c07383988f0b) (w 0x186c0128c928f33 0x9640486110c3e 0x20423cfc4d118ad 0x1fcc18487f70c6a))) (q (q (w 0x1de40124635868a 0xc40488ab07fe 0x3404534402581a2 0xc64012813301ce) (w 0x221a012ce290f3e 0x258a099c809180e 0xe040c9832302ae 0x20a442381e11492)) (q (w 0x101c3bcc3190fbe 0x22ac3c1813314d2 0x13c454a854707d2 0x34426880251262) (w 0x141c3c285b50b32 0x18d4714879f0632 0x962da8e29004e 0x15ae6df86970ad5)))) (q (q (q (w 0x386419b83810c2d 0x266c12381e11492 0x1fcc71087f10612 0x2a541a287f7100e) (w 0x3742da85a10b32 0x4cc32f8e168c2f 0x1fcc408879f0a0e 0x1e042da80d10fee)) (q (w 0xfa42d885ab0f56 0x24c422e8617068a 0x9426880dd09e2 0x1cf2012ce29004e) (w 0x384433681338d26 0x343c39b8a1307fe 0x31143d587c309d6 0x407846178e06))) (q (q (w 0x159462b80cf025a 0x16d4268861709da 0x1dcc3b685b10b56 0x9409780031156) (w 0x1de47044001804e 0x6470e40f187fe 0x2a542a380f08c6b 0x1344000893109e2)) (q (w 0x38a42da85a10b32 0x10f402e81428003 0xc20e845108b2 0x10c21c40f1825e) (w 0x2adc211c4230a1a 0x168426884eb01e2 0xc2d885ab0b6a 0x3c60008025025e)))))) (q (q (q (q (q (w 0x79c5248a011359 0x38245c088470dea 0x197e1ff87df0632 0x38a42da85a10b32) (w 0x3c42768001004a 0x386419840f189a2 0x3c432f84f08e6f 0x16842cc84d10002)) (q (w 0x671480250b6a 0x1cf414683ff0ad5 0x744cd83a11c32 0x1c0c54a8813102e) (w 0x13c422e812f0006 0x3862078c93109a2 0x266c123826b0536 0x1f241148e1700e6))) (q (q (w 0x38622b5c881121a 0x28044cd8a370442 0x41407a88730f6a 0xe846eb465f8dea) (w 0x84c43e83310d16 0x8a470b8d551402 0x3d4082856b0cbe 0xafc135456b86f2)) (q (w 0x1cc4cd82471402 0x211c41f82291c2e 0x3d42b5884f106a 0x13c41fc83ff020a) (w 0x41407884d101ba 0x406e810101ea 0x16c42da85a1004e 0x65b580251c52)))) (q (q (q (w 0xf52012c1911105 0x942948605093a 0x108c057881b03c2 0x34444e850509d2) (w 0x22942d885ab0b32 0x42da88390b42 0x13b42a384f101ba 0xd143fd402589a2)) (q (w 0x24e43078dcc815f 0x10ec2588beb115a 0x3341b082630a1a 0x17403c86f110be) (w 0x50c6a188af0fb6 0x134406e861719ba 0x16c42d5889d004e 0x79c1ff8a3107f2))) (q (q (w 0x16d441c85a1114a 0x9400080d11106 0x1cf45a488dc81e3 0x217c4cd83a11c32) (w 0x206c0c880ff01e6 0x151c42b87030aca 0x12c40a786088323 0x334131843b093a)) (q (w 0x1f6c02e807910be 0x227466e81431a86 0x2faa1eac8a503ce 0x18240a7856b9736) (w 0xd84021843b093a 0x100400088a5113a 0x10e268850d07f6 0x1a9c39b865b0e71))))) (q (q (q (q (w 0x1f6c06582cf05da 0x1a2c6838d0b093a 0xcc01c8d55115a 0x10c066885f00f2) (w 0x5c41ea8c3b0842 0x151c0c888af08a2 0xfec1ff80f11262 0x9c27481e71462)) (q (w 0x215c0688883113a 0x22942d885ab0b32 0x42da88390b42 0x9c057802507f2) (w 0x315a000cb6b0002 0x134421184f10ede 0x9609785b50002 0x203a013cc251219))) (q (q (w 0x1d1c3a187fd1c02 0x181c408843d00da 0x7842b084590eca 0x32e44d380090eae) (w 0x38c07680ef144e 0x124421184f101d2 0x418a80d109a2 0x16ac2da85a10b32)) (q (w 0x13a428285290a8e 0x2626884ed004a 0x374076841d0285 0x10e19e8000804b) (w 0x1b640884050ff9 0x2bba066c341100d 0x28b414540f18e92 0x2b0c5a481919c32)))) (q (q (q (w 0x277a1eac85b103a 0xf54211c3b50e92 0xdf453843d59492 0x230441783b50923) (w 0x2ab2307ca4910fa 0xe844cd461796de 0x27cc07987c71b7e 0x1084304849d1b76)) (q (w 0x183c30b881d0e9a 0x1c4c2b2833d07aa 0x151c1fc800109a2 0x230a1eac1e709d6) (w 0x29aa307c7490e86 0x50c4e38c3b1c32 0x12dc261843b00ba 0x2d243078609093a))) (w 0x185e0f38a490c82 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,58279955439668),(1,548888),(2,986386185466314899),(3,1013396238090010760),(4,477433793142759492),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(18,46246430547039911959314453),(19,8412435941729172750400),(21,792726454290980997),(33,58279955439681),(37,106115691282594),(47,8892344059559182409885),(54,557124100771761077581089603608),(63,1376296),(64,92369178460297),(65,131956429430928),(87,98966247579700),(92,486444290798026772),(94,720662262310903941),(102,123155503644725),(104,5839167529),(106,26297162067843298661400595),(112,477902286077325452868637106324),(117,42041338537053660366060762378221559872),(120,8892344059557907267741),(139,954862087519273109),(142,123160269340830),(144,11745411231),(147,9335065917327406284957),(148,76472859994756558921998496),(152,8892118866382667677832),(153,67077793103919),(154,3579091732649788776471),(157,1843241),(167,9482765963555997745204),(188,837758051981418645),(191,64986330637898063820193927),(200,67101803230257777208451229),(214,7010605009111549714574),(226,106115020120188),(227,15089819494550180372486),(229,119989023840511190087385094),(232,633883637721648075729028767897),(259,815235655193903188),(260,990910129817165977),(261,1139543210634780829),(262,8117535783463230546077),(263,68726859505751),(269,55531042136100),(271,959366238378950809),(278,6778568742),(282,604186074354943536044875022504),(283,1026919682631073957),(284,1026915284316102788),(285,1026919682631049348),(287,144294679154210597713272527764579147939861),(288,1324083581899038726),(290,8265100717857529208985),(292,12751609926),(293,95668787273862),(295,8191210148874247463057),(296,75564874335441879278280851),(297,864796144500588702),(302,8228112653018759282849),(303,596741507091464576815783280772),(305,262470492369558261266127536146),(314,60478978252825),(315,1769972931565568044),(319,122060220833945),(321,864795044384989340),(322,123615875158396113581654020),(324,972894630453682329),(325,102266259734690),(334,1135026966690889852),(339,972894629648474259),(341,8744747577974843482260),(345,8187682863),(353,8449478080004806123673),(354,711654512695975969),(357,9076798001593969614983),(360,18777495598732707710884520403124232236),(364,6778708006),(376,5132006769842911488232822955737235),(383,436900846605951005),(384,20771479616327491572077834781940203566),(386,32071438917219038555359323304420868228),(387,4624944053267299324217251208593432),(396,125906229469332),(398,76472859994752709825937568),(400,12953444521),(401,103366241058964),(406,77380587377131808972079252),(407,1139534413736198289),(408,1556646),(412,99517413433477),(423,9445872497404247711892),(428,972895727750684807),(430,138555311210687),(432,262470492295739758674184388614),(444,11745435807),(446,869298643609600157),(448,851279847053607069),(450,1139514621251829917),(457,125906229502109),(460,1842008532686258180),(463,1135011022027219100),(483,8301994206003068993669),(485,121508719468666),(490,306291019733848582728160043619704510259269),(491,62129789517886),(492,454917444139106381),(499,80273342496835),(503,981901280825409620),(504,887298196832829572),(505,896305396087570564),(506,950348591616016516),(507,124804368744580),(514,9335065917327406284959),(516,11953940565911115702276),(521,125358554316997),(522,116561924366468),(523,125358017388676),(524,125358554259588),(526,725163659088871452),(529,8892344059558377029791),(532,68725785616455),(534,14362984647),(535,13826056326),(536,14362927238),(543,15053020595190753755202),(545,923326993851793540),(547,604183654621506695799975911572),(548,932334193106534532),(550,68725315878991),(551,986377388634980484),(552,2515281263158786803703400460992540),(553,119860593524899),(576,4058707082415199346758),(578,9445818439365111021737),(579,7584014415),(584,4503172834296231650732345776136349),(592,972895730300952708),(593,123314603042287727034376258),(596,508960089911697440),(602,2271892347914856037619194541916176),(613,1376321),(614,1026939476591943827),(626,7822126636516986896468),(627,135255970693295),(635,604181540181999570305777287332),(637,990910679573102740),(641,77380587570808037050065044),(645,47834258989081),(650,122060287959238),(653,68725315739679),(665,52232909922324),(673,1139548704904274066),(678,53332421115933),(693,18777495598735427793978630226338439172),(705,68010268680583500598075549),(713,1135030266232471708),(715,9002970478057132277913),(723,436893149621911583),(737,68725181423645),(740,4612194984565687156772),(741,55531042119757),(743,68725181653069),(751,9445872495206566863053),(757,55531042029576),(758,9076811512392852226209),(759,1098977826827509908),(760,68725651283997),(766,9335065929974743072916),(775,1157557610485874752),(777,1868003),(779,1477497080093533090329370674332332727815338463465998696512),(785,53332153073696),(790,1062977070777794724),(793,11208081478),(794,549711874266461908909560070291),(804,9076798001593970180230),(809,999917328870785158),(810,4503172833691694953948736350576797),(811,563017030409134125),(812,1139514621720789020),(822,13429734148748914294828),(823,13429788193594314162220),(824,307042076661112988414421516332),(826,8892375604549394137252),(833,1080994217999302828),(834,1135039063399170237),(835,1135037413527748780),(839,1031427681311695017),(846,16108085422),(847,16040706222),(849,9076770959651415163015),(853,76471642455594051726114880),(859,972894627769155717),(868,123155503644737),(874,9445872506202622533789),(898,4612109407376003186714),(899,68726724984891),(904,138555311210682),(906,262462633392378466706752110620),(911,68726725247036),(912,6678387956154769383516),(916,8412674663849263308932),(921,1153060608667254972),(923,94569141387423),(937,6308732987),(938,869298093987987615),(940,1787965337157812228),(941,8265010621122144370740),(942,1751958533056086060),(943,1823994134176776196),(944,945855437886095507),(945,55531511914516),(947,869296994543542434),(948,972877036053012627),(949,15053034108739421585474),(952,8264880003536931782708),(953,3350807),(957,3186983),(959,3252519),(961,3350823),(963,14352044320389790793794),(964,1783483730447679532),(965,1819512527466643500),(966,1842030525603495980),(968,3350833),(969,14499618272979467206722),(970,14794766178158820032578),(972,15089819494548301324294),(979,3252549),(980,2990405),(981,14942340130748496445506),(982,9445872508951535780027),(983,14610298737421724516418),(984,80273342496875),(986,1026900988382969956),(987,7382507579),(989,8191210140627843063955),(990,12950091770787864870978),(991,954843394345042004),(992,1080924390957080656),(995,864771401797632064),(996,1134987379439861884),(997,1080944183911415920),(998,963850593599782998),(1002,9335178524913699397813),(1003,657604719426961424),(1004,9445872506202488479932),(1013,1376281),(1018,118209446748295),(1020,7248584740),(1023,8117436686676624883865),(1024,684627416702812184),(1030,12751585350),(1034,9445872508950864920789),(1036,8264988121267560022112),(1039,125906229428372),(1040,1008886589873487968),(1049,1139516820744937641),(1051,1031423832416821381),(1055,711649014467035166),(1064,68726255427661),(1065,106110388969539),(1066,118761685827750),(1068,77380587620358628872519861),(1070,1139510222869700741),(1071,810728206269186100),(1073,7859128224801036189853),(1074,77380587534779238151790760),(1076,66498779337639292866560134),(1078,633901773896662832675353378978),(1080,4219216619733235869011128433573952),(1082,123314344747336099095494722),(1084,9445602264933595349041),(1085,1153060607123431581),(1087,594282856124500891624589729940),(1091,1324113820482076678),(1092,972895731106332840),(1097,77378373745324965554774164),(1099,9003002018649834406021),(1103,4422080338314117699579800034803847),(1113,9003042556542897651821),(1119,68916889154720540321357977),(1123,73752887527039391577047177),(1125,633901773896676373164203933900),(1127,633901773527669425848832401556),(1129,1031423831812808851),(1130,9445602263832808669344),(1131,118760477499525),(1132,14647138180723541983236),(1134,131953475838004),(1136,959366238378991749),(1141,7084108205846123741208),(1147,7084238843221471821852),(1152,8255291430),(1156,77380587534764394274947232),(1160,1139548706582134946),(1162,981897982156111924),(1164,6308946002),(1165,563017029335351325),(1166,16510337205),(1167,846776247090651269),(1168,8389378110),(1170,563009333223923780),(1171,9002898420463094104198),(1172,6308913214),(1173,563003286044123168),(1174,1098977826223325317),(1175,1098994319703179412),(1176,50583374045204),(1177,1108004270019092678),(1178,8389361724),(1179,135802303979668),(1180,8744567407048492089396),(1181,9445872512251077689564),(1183,1013428674085724296),(1184,869299742987010207),(1185,972883633055670408),(1186,7382802502),(1187,9445872513900143747292),(1188,7084252354570109820981),(1189,869283249036984350),(1190,7969682565358747648030),(1191,130298906689604),(1192,7584071718),(1193,16845783134),(1194,14429962418),(1195,8389509214),(1196,9076811512392851906713),(1197,9445872482559229968544),(1198,60479448473670),(1199,8389509182),(1200,8302025742199402438809),(1203,5940558740992907526172),(1204,7010478906672380321934),(1205,68725651431484),(1206,689132662241525788),(1207,9335137998564367016093),(1208,9445818439364976648352),(1209,8191070527389791625358),(1211,5192923328738667914020240177209492),(1212,9445872508951536042172),(1213,1153060608666992819),(1214,1139527816666587289),(1215,9298023808193663434908),(1216,139104663273524),(1217,8855126288044705611828),(1218,262470492037476332793191841836),(1219,135251876978823),(1220,1098981675319402643),(1221,1098995419684708499),(1222,64383048409795006278344829),(1223,846776247359185044),(1224,16510238783),(1226,9445872513898734166197),(1227,1108020213004820678),(1228,1153060606586691772),(1229,12752068743),(1230,106114214781063),(1231,135252883685548),(1232,891805644482478215),(1233,9445872513898734067869),(1234,9445818460804647608401),(1236,7969709598505209856136),(1237,9335025395928627650708),(1238,134153036538004),(1239,105015844151461),(1240,5838675987),(1241,1139546507558756505),(1242,815220258809487389),(1243,12752117929),(1244,6641553030194527731764),(1245,7822144650911939199040),(1246,7895931627206777421888),(1247,8892375584755768656008),(1248,725165861937872960),(1249,76473782561664169179316385),(1250,725163654659670032),(1251,127554691555464),(1252,1153060607593250925),(1253,1013428677844189343),(1254,6308978750),(1255,1728678),(1256,119688268305299409180672066),(1257,1139534415481462938),(1258,77380587521269540660576461),(1259,7584071742),(1260,16040648878),(1261,1153060608667254963),(1262,9224371956933029240979),(1264,7969862734086948462728),(1265,14429864102),(1266,1761443),(1268,9445872482559699689625),(1269,68725986730013),(1270,8389492796),(1271,13826056329),(1272,68725986787357),(1274,626471413061253001856599474333),(1275,435803256654214220941869826184),(1276,53332153090118),(1277,13221101638),(1278,262468981064678267941168398340),(1279,9445872513900143747260),(1280,1139514621721690274),(1281,9002970490152766570589),(1282,981897982155816976),(1283,1139531116677685405),(1284,29621265421988300964544516),(1285,633893310382813301946463813784),(1286,9076897062090853048468),(1287,139100368904339),(1288,139100368904325),(1289,8389492828),(1290,42041825443638678169279933591151755396),(1291,436895898602479645),(1292,62128917299232),(1293,9445746396616225054880),(1294,1026926273861558336),(1295,563017031214440493),(1296,9445602257235269116061),(1297,508960090515308561),(1298,55531511914578),(1299,810733705034899477),(1300,118210252128422),(1301,7382777943),(1303,117658348167263),(1304,1026919676791791668),(1305,563017029805252677),(1306,2150175605558518084890695901233196),(1307,134153036538020),(1308,7382802519),(1309,12818792558),(1310,62871263824369476659413128),(1311,1099004215777730733),(1312,9003056068993060470853),(1313,76473450434700800018350225),(1314,563009333827764284),(1315,869298644079460514),(1316,122057536045215),(1317,6936790978778857381956),(1319,563000536661000252),(1320,55531042111558),(1321,1098981675319574661),(1323,8560081976655388778629),(1324,9335097462319832473764),(1325,864776896871931929),(1326,436895898602676292),(1327,76168082578372321199407124),(1328,436900846605959197),(1329,436900847075696665),(1330,7121298999746992791697),(1331,1126004373065261210),(1332,2535563672459985635770207274459140),(1334,959370086871089300),(1335,8449599696438547423365),(1337,9224480056518695886995),(1338,117108659953811),(1339,562996688168853533),(1340,9297861642867715055701),(1341,519992851986659190216787656851),(1342,1139528917520195737),(1343,633901772789619494721535385668),(1344,73752887527039391577047172),(1347,122060287959253),(1348,604181237950323938583386914886),(1349,563017031214342189),(1350,623995531359238162279860240532),(1351,9002984003701568995476),(1352,75566940623001156840734867),(1353,67076048298015),(1355,9076811512942943682697),(1356,113260906135695),(1357,103366240837765),(1358,5838725145),(1359,60478978572310),(1360,9076770979996205637767),(1361,1031423831812767891),(1362,810733703222796349),(1363,562996688168656916),(1365,62870636662092569238446216),(1366,12953370783),(1367,8188207198),(1368,8389533790),(1369,105565935476894),(1370,16443228326),(1372,118761685827731),(1373,55531041751060),(1374,9003096601389706879145),(1375,73752924596188818204934349),(1377,8412580035474758303764),(1378,9445872506202152771741),(1379,62128715735071),(1380,7382802470),(1381,9003038032051945513128),(1382,77379554359460933263442077),(1383,135253286338695),(1384,66497856833789775383339156),(1385,4095582550115855319084),(1386,68725181480989),(1387,8389402711),(1388,9445818439364506828960),(1389,950352440980553860),(1390,563003285440069692),(1391,76472970765295742505222185),(1392,116561924366485),(1393,7584104486),(1394,7584129062),(1395,815220258809544789),(1396,11208007750),(1397,55531914567716),(1398,9445602257235269124253),(1399,9445818439363231744157),(1400,7584186416),(1401,8255291462),(1402,12751478871),(1404,563017031214735420),(1406,16510238759),(1407,42540427909024748703890405990354649232),(1408,6644547646),(1409,846776246755106969),(1410,118757994471557),(1411,9076897068139442094228),(1412,62126970511368),(1413,954849988797194324),(1414,9445602264932722991264),(1415,75566903486297736943493277),(1416,9445602263832338882705),(1418,77380587354613805667205188),(1419,9445818439364976591008),(1420,6308945942),(1421,981897982155915292),(1422,14832083004),(1423,68725315715103),(1424,1031423832416747653),(1425,604181237950603191448037507108),(1426,74357239941053491283902625),(1427,103366240018453),(1428,1108009218291196117),(1429,5829855743160894341144),(1430,6308945958),(1431,12751511639),(1433,16510263471),(1434,131955623321684),(1435,124807187701924),(1436,516135),(1437,1026940575633997924),(1438,8412417927879613653052),(1439,968391031027835033),(1440,77380587521266241387331744),(1441,6308945982),(1442,73752924623199418436657316),(1443,43985028849681),(1444,1085493417432424617),(1445,9445840957362442461344),(1446,1013428676367425684),(1447,12818817118),(1448,794711),(1449,43985162919943),(1450,14966841469),(1451,9445818464107209556049),(1452,7583694865),(1454,62129655119889),(1456,1107991074134466718),(1458,9445818464103182475345),(1459,981897982155882520),(1460,140750441799840),(1461,6308946005),(1462,1139516821281816738),(1464,761196308493181061),(1465,73752444949314401467441285),(1466,12953313319),(1467,810734800721338420),(1468,9445872508950931742893),(1469,12080971928),(1470,9261364533069014925476),(1472,1135032458745126981),(1473,125355601207437),(1474,14966907014),(1475,77380144799411771899838671),(1476,9445602263832338890897),(1477,1324112171214635031),(1478,972883633055670420),(1479,9003002017000365129797),(1480,574468258824014910867908100249),(1481,564567155771003225575670390932),(1482,454914145603788825),(1483,62128917086216),(1484,117110136324243),(1485,2292174758425202099774611255345156),(1486,1108003719927611487),(1487,54432000286740),(1488,141303352131649),(1489,869296994543485073),(1490,869298093987987519),(1491,6510305342),(1492,64079746868077093224218708),(1493,1130538760897487046),(1494,968371786755506323),(1495,968373436022988947),(1496,968373436358566035),(1497,490942942623146004),(1498,118210453479583),(1499,999917878961823879),(1500,53332421550148),(1501,62128715882575),(1502,1026918033095172228),(1503,53332421550112),(1505,9445872510600199241915),(1506,887303695062114436),(1507,981897982156210240),(1508,62870636594536924620849285),(1509,999905231423930527),(1510,7584129094),(1511,6308716575),(1512,1324083581899038729),(1513,68727060865109),(1515,16912310332),(1516,68727060865084),(1517,307042983687519092713074475045),(1518,633901771793499811744717209759),(1519,68725651234845),(1520,68727060865116),(1521,118761685328007),(1522,307042983687519092713074475052),(1523,20605305834442053500828298921227198496),(1524,7181475876),(1526,262473817100029646078455365636),(1527,53882579968032),(1528,869298644079050780),(1529,139101174407316),(1530,7248584772),(1531,119687567288490562035482690),(1532,139101174407332),(1533,1008928926910234782),(1534,9335065917328211706009),(1535,876638),(1536,6308765755),(1537,16912310364),(1538,134702322122836),(1540,9003002018100078477460),(1541,43985163067417),(1542,67076719501344),(1543,108312969494662),(1544,53330877554705),(1546,53332488224799),(1547,1044928033289609351),(1548,68725986803743),(1549,14429962421),(1550,76170185763930494244798588),(1551,95507501216557454743404572),(1552,14966300734),(1553,123314344733815953424924734),(1555,74357129229057802643062919),(1556,118761685827679),(1557,90716957876292),(1558,12684599388),(1559,118761684983879),(1560,7181475908),(1561,7382483003),(1562,5111771402567281864138860839272596),(1563,72845418376549428609794188),(1564,16040583290),(1565,954862087519248519),(1566,2271899778577775274351287710793772),(1567,2271899778577775274351287710793789),(1568,981902380337037398),(1569,77380587633871626241056925),(1570,563017029469773901),(1571,122060287959250),(1572,50583642480708),(1573,6577184815),(1574,633901773896676362166604251298),(1575,55530034888709),(1576,117110941851805),(1577,53332488224785),(1578,73752887684684622807072900),(1579,5839142934),(1580,549711270910478344306996428942),(1581,1134993975838253151),(1582,563017029335531597),(1583,1026940575633998021),(1584,14942340134597927993410),(1585,14610298741271156064322),(1586,1080987069898653895),(1587,563003286044024861),(1588,1085473625552068770),(1589,134153036538019),(1590,954842292349993041),(1591,66800973678358627643179140),(1592,9445602263833278390417),(1593,1157564208629153856),(1594,959366236432547868),(1595,869294244891959444),(1596,72845455265533977341075596),(1597,117110136447109),(1598,53198639737299335484866695),(1599,562996688168656921),(1600,68726255534157),(1601,1008928925903593630),(1602,130307430326404),(1603,8301994206003069091976),(1604,6577332303),(1605,116561924366473),(1606,1324097326197047335),(1607,792726454291046533),(1608,1107989973884592297),(1610,563017030878896181),(1611,139100368904345),(1612,14757530380152145592326),(1613,53332622442513),(1614,53332622385169),(1615,9335065929974743187604),(1616,925790),(1617,436900846606229533),(1618,8255160407),(1619,9002857884217955819673),(1620,67102983767833649421090950),(1621,68727060865072),(1623,436899747228942367),(1624,76473782561672966145056988),(1625,309518561091926601535249137708),(1626,563017029805056045),(1627,121502545199136),(1629,77380144799411771630887057),(1630,1108004270019068111),(1631,8389533766),(1632,8389533783),(1633,1139543209829220512),(1634,1098995419684708505),(1635,62127776063527),(1636,7584104527),(1637,62128917037087),(1638,62128917061663),(1639,62870636653085369849487496),(1640,16510337211),(1641,74357203029548196576247966),(1642,58337681405932862709162129),(1643,508960090515300369),(1644,549711271021176837991572848782),(1646,761195758468890769),(1647,9002984002601856114836),(1648,436900847075991583),(1649,1013428673951506580),(1650,8302007727800557535380),(1651,999917878962151559),(1652,633901773896676366566597107844),(1653,6510272579),(1654,1139534415213011140),(1655,58337607564905675761115289),(1656,88517196365916),(1657,121506840191070),(1658,436900847075713049),(1659,53332622434321),(1660,138003609223383),(1661,76472860125378542650794137),(1662,8265105231901107626132),(1663,77380144848956864553558185),(1665,1013431976379072665),(1666,9445872510601273245907),(1667,2515298598550835422096582739853378),(1668,68010305583082145873928345),(1669,62129789476881),(1670,1108007568822436055),(1671,563017029805154349),(1672,77380144848956864486310063),(1673,13826056359),(1674,436899747228540953),(1675,508960090515300381),(1676,1031423832416788613),(1677,16510140563),(1678,9076811512942943166601),(1679,14966907047),(1680,14497276094),(1681,135253756272818),(1682,59928753053766),(1683,6973648475517619568776),(1684,1107991623152033961),(1685,16510509246),(1686,999917878961578119),(1687,9335065929974743187652),(1688,130306356584580),(1689,9445746381771072995481),(1690,118761685950662),(1691,1013432526134894726),(1692,8302030215556687446044),(1693,16510337187),(1694,1031430430090764457),(1695,18777495625973433720823837405930176548),(1696,7382720599),(1697,761196308224704647),(1698,409875400349704217),(1699,262472003526792244406432153644),(1700,633901773896676373163666931885),(1701,53332622811168),(1702,1044931881915850887),(1703,8265105231901107626120),(1704,53332488675408),(1705,62128917282903),(1706,9335137994714465509540),(1707,9445602264932789985425),(1708,6509813777),(1709,9224227824150619873437),(1710,9076802505743688941702),(1711,7969754636150751002757),(1712,9445818463007429492910),(1713,12876304794493026664514),(1714,1134986279256858705),(1715,131951059804241),(1716,72846488539933675269521582),(1717,9261364533069216522436),(1719,7121258459652959781012),(1720,8892402627796626940069),(1721,972870438983245969),(1722,32038674249289998237229062),(1723,62129789739056),(1725,1008926177124515936),(1726,8264843975289668804668),(1727,9335047910074916995096),(1728,77378373754336014173970577),(1729,122060287959187),(1730,5192923329947888899567644306800796),(1731,67103352950413652806238343),(1732,1728702),(1733,2150173130585465956269840052797468),(1734,999917878962143366),(1735,9445800424966601416864),(1736,67077793480783),(1738,8264992611121748508757),(1740,1139540463197888669),(1741,720662262310830213),(1742,134152566628500),(1743,1843368),(1744,972894628239057043),(1745,53331682910233),(1746,869283245211238424),(1747,972894629648400537),(1748,869283249036984348),(1749,8892344059559182352544),(1750,12818817137),(1752,436895898468089885),(1753,7584096304),(1754,6778552356),(1756,1108020213407473862),(1759,8389533758),(1760,62129789599789),(1761,436899746758762513),(1762,88517196349520),(1763,869299194304921649),(1764,972894627769245832),(1765,563017031214809165),(1767,68726255476821),(1768,9335065929974877429893),(1769,1108007568621101222),(1770,563012082606833700),(1772,7584014398),(1773,7584129111),(1774,55531914371117),(1775,62128916783129),(1776,16510238883),(1777,8264848494286016135264),(1778,1085469776657326242),(1779,5131994375935408803559223275454609),(1780,68726725238869),(1781,2292182188181463838263381710028846),(1782,1013427024885391508),(1783,1108007568553853094),(1784,135802303979684),(1786,116004651442196),(1787,13826056335),(1788,132506789388513),(1789,815220258809585749),(1790,1643872141999194156),(1791,88255311515560969450618884),(1793,1393940870584360860621218334683927534438301740),(1795,68726725271643),(1796,8264902534729476866100),(1798,68726724976693),(1799,436895898468458528),(1800,1819512527936544812),(1802,1013398437112578076),(1803,125906699329705),(1804,105014904504479),(1806,4503239674595355770091976715829395),(1807,77380587633858429484122274),(1808,6678405983748827086872),(1811,9445872482560572145824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690981 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245c43e84051181 0x79c21080270c2e 0x90415b873c8c2f 0x28ac31f86c50092) (w 0x197e210850d0d16 0x10c32f85990c2d 0xffc1ea845102e2 0xc5406884d109d2)) (q (w 0x151c1fc85a10002 0x16ac22e87930efa 0x166400483e90b62 0x3c465f884c87ab) (w 0xcf441d8c570a0e 0x16d441a800109a2 0x16842b2841d1026 0x1d1c4ad45078b6a))) (q (q (w 0x20d4021883b1296 0x16d4283884f0b42 0x311411f43d587aa 0x24d4498837306ce) (w 0x8fe1f480010e06 0x387430487430f91 0x38640d8436783ce 0x2e043e48b4902aa)) (q (w 0x350c1fc83670b0a 0x3554439436783ce 0xfe41b382111102 0x21f417887ca86cf) (w 0x79c6a18367122e 0x355412c873685e3 0x20c4414882f1692 0x1e41fc82f1102e)))) (q (q (q (w 0x143421d849d0ad6 0x940e3826300ba 0x24c406e80e301da 0x10041f4800109a2) (w 0xfec21f83ff07f6 0xfa42da85a10b32 0x16c400483d5047e 0x2e6c42641c78b56)) (q (w 0x1b3c41d8c4501e2 0x107440980e301de 0xdd4498831706d6 0x42688703126a) (w 0x1d0c42640ef906a 0x1f4c24e84b10c12 0x34e402e807b0876 0x38c076802504c6))) (q (q (w 0x213c1f480011262 0x3bc49880ed083a 0x166400083d5038e 0xfa42d585b50b42) (w 0xcf445c40258012 0x33f46f1899d01df 0x13a453b841d104e 0x211400084d10a0a)) (q (w 0x71e2d085b5004a 0xed403c87bb0235 0x22e44a68b8d1296 0x141427480430a4e) (w 0x21142cc8001062a 0x11440b885a10b6a 0xfa42d885ab08ba 0x107467e423f8b42))))) (q (q (q (q (w 0x8fc49880dd01da 0x14142748025038e 0x242da85a10002 0xed45248490804b) (w 0x1fdc3f887fd03c2 0x108419e850d14d2 0x134453b85990802 0xd0400041c787d2)) (q (w 0x98e1a08800847f 0x1a9a0e3c1c70001 0x940e342f18d26 0xd043f940098012) (w 0x401285b50012 0x401285a1019a 0x263fb806c8003 0x10c11f88070fe6))) (q (q (w 0x401285b50b42 0x65b580d100fe 0x35aa012c33d1381 0x251c32086730de2) (w 0x1b61a087fc8087 0x20443fb81270fe1 0x3465698740819b 0xbdc093c74507b9)) (q (w 0x8fe5b68afe838f 0xf8218bc459086d 0x1934515436798d2 0x202a000c0010c9e) (w 0xb7c1be43d58682 0x51a20ec8d515da 0x290421c445983ce 0x17bc4cf8b068923)))) (q (q (q (w 0xa5c38a44d18612 0x34a452345078576 0x114622e84508a1b 0x15ae1108d271be1) (w 0x1aea286c3090a19 0x267a2c2c3dd1872 0x89452c46179066 0x247c4c783048cbf)) (q (w 0x75c62943058712 0x1b3e34d86be8d4f 0x2bca38ac743128d 0x190431547398d16) (w 0xe5c58147578ce6 0x1db633f828a8ecb 0xc723b7ca590515 0x2cdc3b7431d83fe))) (q (q (w 0x9cc15e8a010d1e 0x7d41ed42bd84de 0x1dbe039893e8d1f 0x1de603c80730f91) (w 0x1e1608083810645 0x119c3068d090c05 0x232c3968441088a 0x8a44e382bc88cf)) (q (w 0xbc615982f0857b 0x18bc315803b1a61 0xc2c110828a8f3f 0xc023d0c3270646) (w 0x1b1469f43018cc6 0x206c1c8889a8f47 0x10760fc841c8f67 0xfda3ddc1c510b5)))))) (q (q (q (q (q (w 0xaf43ab807900e6 0xaf611488d30c82 0x24523efc5370b21 0x1ed23f0c5710b02) (w 0x168c670481780e6 0x212e10c87f8905b 0x2dc2430cacf07e5 0x1a444c2488b83b6)) (q (w 0x22ae6d68330912b 0x179246ac3631749 0x24c60e989238966 0x261249ec4bd0c19) (w 0xdf41f2493f843a 0x84c136496383e2 0xb8414549658422 0x1144277497585da))) (q (q (w 0x2f740e8445189e2 0x12c1ee498f83ca 0x269e17b867b1327 0x271e108875710f9) (w 0x254a4efc4af168d 0x4ec45249538dce 0xf8c1bf8ba293cf 0x27ce1da81e91712)) (q (w 0x25021b0c3e906c1 0xfa639783dd0cf6 0x1cfc34986910f45 0xf723d1cbcf0e82) (w 0xcfc03f4a2d85be 0x29360f28b689483 0x12a52ac70f14cd 0x25041b34a599066)))) (q (q (q (w 0x259617b896494cf 0x29a647e8405108d 0x31a2535c34110ad 0x19ec1454a718f5a) (w 0x2a161748aaa9507 0x1cd254acd5b0515 0x2292554c70d0af2 0x1a4c44a4aab9b3e)) (q (w 0x1db6387876c912b 0x1cd433f8e191529 0x19f42c6872c952b 0x1cc43b68732956f) (w 0xd541cd476d870a 0xa2c34087328737 0xdc5e24681870a 0x139608184e49583))) (q (q (w 0x3742576c3091a31 0x5c44b34af38a3e 0x2bde2908dc892cf 0x271a3abc6f10ead) (w 0x1bc455b49c7842e 0x27f61f689fc956f 0x374a57dc4d71a89 0x136406a4aff8dfe)) (q (w 0x2c0e10a8de081ab 0x335a078c1f901e1 0x31ac3d04b138b52 0x1db6378876c8f43) (w 0x1aaa506cd9d1419 0x7940e846ab97e6 0xc06325830083a3 0x269a598c64b1bd5))))) (q (q (q (q (w 0x21cc53449a78e8a 0x2256326889490e7 0x308a534cd9d160d 0x5432a43eb87d6) (w 0x2a563788a948cab 0x3212075c0eb0d55 0x140431388690016 0xc9c37387350dda)) (q (w 0x43c19186f50b16 0x1bc44e34627872e 0x4a61c581288d57 0x2f2a15ec6f10579) (w 0x3cc31a486983ca 0xc160ef83048c6b 0x19521f5cbff07d5 0xe1454a465583be))) (q (q (w 0x2a561ff84f0938f 0x2a0a583c2a50e5d 0x2a0e39887330e1e 0x2d1e386857108cd) (w 0x27fc192822f1221 0x6425adc3090dea 0x6c2127ce19049e 0x6044b44b5f82b2)) (q (w 0x1bd41c18aca8303 0x2d8e17480c892d3 0x1e82223c309088d 0x1bac19a4b6b9402) (w 0x1bd45b54b6f8dba 0x28045e1828a96d7 0xcf40574b7f8dea 0x2e6e03983f0815f)))) (q (q (q (w 0x26ae07d84df1355 0x1f3c1c881cd0fe1 0x1fdc1da89f307be 0xe445c44bc18372) (w 0x6ec0e087f10f9e 0x1fdc0dc8bc10fe6 0x2b162c58ac49713 0x13f25e0c3a50265)) (q (w 0x137453988970226 0xa2a539c6f30e1a 0xcf445a4bc3857e 0x135c3848534978b) (w 0x118c20b4bcb8b56 0x3ee07d885e97ab 0xfc2521c1f71485 0x102c22980170036))) (q (q (w 0xfd42804bdd8822 0x5c0088c5f0036 0x2bc44d4beb88a6 0x15d42c38914980f) (w 0x1d6409588d89827 0x308e0ee8de68257 0x352c2f1854d17ed 0x30962ae898497ef)) (q (w 0x166467d85b51075 0x3dc08388209873 0x30e04e80c2988b 0x114c1fa83f11a5d) (w 0x12f400b80110036 0x15f43068a1b102a 0x299a62bc7430a4a 0x1cc4399870f0cf6))))))) (q (q (q (q (q (q (w 0x317e20b8d2e94cf 0x1b3a649c33d1141 0x1cae5b6872b07a6 0x2e6a656c24b0661) (w 0x225c27e825f01ee 0x26dc5b64b9b89f2 0x32fe18a8b7a9973 0x299a66dc1e51985)) (q (w 0x299e379858b03be 0x338636f86ed0665 0x2c8e26786cb1645 0x18c2680c2210649) (w 0x1b9c68044f789ee 0xbdc24283e91282 0x14c44f43e98716 0xfd40898500913f))) (q (q (w 0x114c00d8011002e 0x3426379867d17ba 0x310a68ccc8509f1 0x2f72621c6f30b16) (w 0x10e4a380430e1a 0x315a693cb791c31 0x26946054d2983fe 0x220c32284211472)) (q (w 0x290445249a5914e 0x2db463486ce9817 0xd1c40346cf86fe 0x27fc37385971a63) (w 0x29fa2cbc6f30716 0x1b941c586f3171e 0x12c19d4a7f932a 0x2a0e5b68a829a73)))) (q (q (q (w 0x1bcc4378d3f8642 0xb34247872a9a8b 0x256c121804b090a 0x35ec34d827905ee) (w 0x1cae43785870aea 0x1b6c3738afd05b1 0x1bcc43789a70e5e 0x23f4437872b16da)) (q (w 0x3794688828a8e57 0x19cc371870f0cbe 0x12f435f465f8c82 0x8541c5832495fb) (w 0x19e45f54d118422 0x140e40a86f30a06 0x17462e884bd0c05 0x2fae1a083451135))) (q (q (w 0x15f429281090a05 0x20542e88bc68a07 0x15f42928c5703ce 0x1b644d850500da) (w 0x1f1a2e8cbeb0ff9 0x31ec6aace191336 0x20ec2de854502c6 0x216c38684dd153a)) (q (w 0x139a2dec57d16f2 0x32c44ed86bf0db6 0x16f45e38679097a 0xb8c37985030ffa) (w 0x1b45bc885b16fe 0x238420b44e78afa 0x258408485fd0dda 0x10c22dec57d0a4a))))) (q (q (q (q (w 0x2e6a218c49b113e 0xa0c12187310dca 0x17f6379827905c6 0x15f4379889718bd) (w 0x1bb46268334913f 0x17f444f86df0dca 0x1bcc2928c5703e6 0x11042e8885b0afa)) (q (w 0x110405384308bfb 0x197c02144318896 0x5c1f884f88cbf 0x41c07b85df08a6) (w 0x233c3068b470dca 0x1bcc29281ff08ce 0x7fc50d44678afa 0x1b9c19245df8a4a))) (q (q (w 0x233e1c589950452 0x119e2be85df08cd 0xe2c68086830fb1 0x1bcc2be88cb0dce) (w 0x232e19784c88bbf 0x2f746848d051a5d 0xfd2470c57d0de6 0x1b9455b801708a6)) (q (w 0x238469789ab14de 0x330a470c57d17ba 0x2de45bf49ab83fe 0x2ade1738b6c94df) (w 0x330a533c39114cd 0x33cc4844b4783f6 0x2e6e0848a7f1213 0x1ccc37281111a31)))) (q (q (q (w 0xe2c379899514fe 0x2d1c4d287fa94ff 0x20e467b87db05f6 0x352626c8571136) (w 0x4ac46c80cf01a6 0x6ec3948bf7003e 0x4bc5cd88eb1076 0x7e67585a10e26)) (q (w 0x178468a81bb0fe1 0x1ff43f98a7f0a8e 0x21ec00f83470a56 0x1fc5ff8505189a) (w 0x1f6a00fca410b42 0x1fec4d28c9d05f6 0x33e42b889b19b6 0x78c2f184af0fb9))) (q (q (w 0x4245cd84470372 0x242453f40d38de6 0x4ae1a387fc81ab 0x33c069852b01aa) (w 0x29042d0807f0a0a 0x25f4698401f803e 0x223c067c8a51172 0x179200fca41003e)) (q (w 0x7a069c4a50aba 0x2b7c448401f8996 0x132c45d40d5914e 0x7e520801f01aa) (w 0x245206ac4cb1171 0x111e1c588570d9e 0x2442367c38f133d 0x1b3c42d889b16f2)))))) (q (q (q (q (q (w 0x251c4bc89db0db6 0x371466146cf8ce6 0x111c1c5849d10ae 0x330a223ca410ce6) (w 0x264a43dc85719e2 0x13dc635822f18d2 0x1b8c37385a110f6 0x1bcc22389ff0f5a)) (q (w 0x161c2ba85470ce6 0x30da223ca410d9e 0x1f7441d80a505d2 0x17840dc81cd0376) (w 0x2d6c2f78a010136 0xc2457681090b42 0x226c3fe88eb178e 0x15d42c3844710b6))) (q (q (w 0xd1c36785470b16 0x1bcc3898a4100fe 0x302a04dc4cb003e 0x26c447801f0b2e) (w 0x1a0a00fc09b01aa 0x19643d9409b9b1e 0xb961728d5681ab 0x2db41728a230fb5)) (q (w 0x2dec45688570096 0xe2c1c785a11482 0x2db417287da85d3 0x35442b804b039a) (w 0xe2c1748a4116f6 0x2aba172c01f071e 0xb9446082e9994a 0x203a172c5a1003e)))) (q (q (q (w 0xd1c17488ad12fa 0x168400f8a4100fe 0x111e6358856803f 0xd1c44d8cc50ff9) (w 0xb9400f88851482 0x140200fc4cb0de6 0x42440c42e58212 0x29041a180ce89ef)) (q (w 0x15b200fc01f111e 0x2e2c28740cf9ac6 0x140648c84210d96 0xba22bac6df14d1) (w 0x41c42f45978b42 0x1b3e1d587408cb3 0x33fa3d6c2c716d9 0x1e0c28047b38e8a))) (q (q (w 0x28644604819887e 0x22b44c1831890f7 0x192c32687c0910b 0x10dc01184088f83) (w 0x1d141f440238876 0x2dac07e880087d3 0x1fdc19889b7048e 0x106c31f489198f6)) (q (w 0xe2c52c81c691b3 0x242670c899a838f 0x131a4c9c22917f1 0x1aec24680430b0e) (w 0xbdc3a287b3168e 0x123635086ab0ce6 0x31ca06bc0d70225 0x367c5a8801f0996))))) (q (q (q (q (w 0x2a4c2da8ca48f67 0x288e5a88c0a934b 0x34c253fcddb11f9 0xe2c53f861509ee) (w 0x2d4444788b91446 0x2d4400f89031742 0x133c697401f8f66 0x166421b891907f2)) (q (w 0x14943068607093a 0x13de210857d03fe 0x119a00fcd9f003d 0x1cac6a244678e8e) (w 0x1cae5a888b918e6 0x1ece5a88a7f1205 0x1b7c5b683c91921 0x1cac3d9488f8dda))) (q (q (w 0x17f4036472b803e 0x140a036cb5118e6 0x31cc03685bd0882 0x34fa281cd2916a2) (w 0x31cc2be86f30fee 0x7c28187fd16a2 0x376c45d45038e56 0x141423385bd9182)) (q (w 0x203a233c72b0a06 0x119c2fec8091bb6 0x21bc0e344678a06 0x140c1a088a48a07) (w 0x2d44233801f1172 0x1cae68888568a07 0x7c23383411a7e 0x31cc281857d0de6)))) (q (q (q (w 0xeec1664a2396a2 0x2a74273883b015a 0x8f40368a6f05c6 0x7c51c82d90d12) (w 0x140c2be8b5118e6 0x288c45d846710b6 0x2b66ed887c80db 0x1f52273cddb1159)) (q (w 0xd0427388331222 0x2b63d9857d015a 0x242c17485b510e5 0x119c00f8b51015a) (w 0x1b603685bd00da 0x26dc4d283bb1089 0xcf4452810916d6 0x1b44038b5110de))) (q (q (w 0x2132056cb51003e 0x44440044679bb6 0xe9c597884689cf 0x2b6c44f45038742) (w 0x12dc25e801b0022 0x20545a185990c06 0x20d429287430afa 0x7c4d28c5703ce)) (q (w 0x79c036850300da 0x349c448450398ae 0xcf43fd45bd8fee 0x15f44d287f30b7a) (w 0x1b400f85030e86 0x376c3e54503815a 0x2c140a580f700e6 0x149423381e708b2)))))))) (q (q (q (q (q (q (q (w 0x3dc40b4467934a 0x79c22c8b050296 0x242c17485b5108e 0x140c2fe852508ce) (w 0x2b6056806d003e 0x2822233c065189d 0x2b2281c4211362 0x1c52036c06d068a)) (q (w 0x1a84355857d0cbe 0x1236320848c815b 0x16d411e8aad1089 0x240c34582e90c7e) (w 0x201c5a88421091a 0x1b400f8b511172 0x16f663980ac891b 0x230227bc74709ed))) (q (q (w 0x16f421084f70492 0x9265a8801f00da 0x1fcc2fec5b51941 0x1fdc3fe880f080a) (w 0x12342de83a10492 0x9265a8801f00da 0x16f46ec84f71181 0x13de5a8801f00da)) (q (w 0x92427b8dd9101d 0x7c5a8848d0b7a 0x1d0c056424980da 0x1e4c3338af0815b) (w 0x9046ba877d05ae 0x121c54f863f0092 0xe8c3458d410842 0xcf4124448d874a)))) (q (q (q (w 0x22940848e088493 0x1b41248615100e 0x230227bcb51003e 0xc7643e88ad063a) (w 0x33ec0f380eb1135 0xc7417485991872 0x1494056857d0492 0x3ae00f806d09ee)) (q (w 0x1a2c515864f0919 0x407588851bb2 0x2b41248003049a 0x3ae00f806d09ee) (w 0x1fca18ec747119d 0x200417485b51212 0x31ec70b80fd072a 0x1fdc40787fb0632))) (q (q (w 0x92427b80ad01d6 0x1dc2075c06d003e 0x1c4c1a088a50452 0x2dda124c34516a2) (w 0xc7445682e9080a 0x355441d431d8e56 0x385c2da80fd072a 0x226c174831918f6)) (q (w 0x1bcc18e885b1182 0xd0412480ad0afa 0xd1400f806d01d6 0xbd4532401f81d6) (w 0x2b63ae878e80db 0x163a075c9cd0f45 0x11942f982498a7a 0xc760658195031e))))) (q (q (q (q (w 0x101648784ad0f81 0x2c82246cd130661 0x147c28944f78222 0x34ac28b45bd89b6) (w 0x112c24a8c588c9f 0x23fc2d488491a26 0x166428b851d0a46 0xc3c18886ed0662)) (q (w 0x28ec5ff86ff066a 0x1d02328c64d0ca2 0xcc457f83a10b32 0x199e1ff8c308cbf) (w 0x31ec41589b511d1 0x1fd448387b1123e 0x22f4184850d1c2e 0xd041a28d9f1152))) (q (q (w 0x244c37f88771b06 0x385c33389068d57 0x367c45488bd0a1a 0x147c4748341068a) (w 0x202c37f88770d56 0xf72333c8f50ca2 0x1d1c199825784ae 0xc2452c8bf90716)) (q (w 0xd041a288a9117a 0x1aae37f88771b3e 0x23d4328880b0cce 0x1aac4ab89128ccf) (w 0x199c2cc880b0c9a 0x2ffa333c8f50ca2 0x22f45da88490b52 0x1472355c8f5068a)))) (q (q (q (w 0x1aac405472b899e 0xf5445446ab91fe 0x23d432886670d56 0x117e22f866c87ab) (w 0x322423c86cb0a11 0xc242b583368ccf 0x266c1238c3b1c32 0x14642e3842e8d57)) (q (w 0x1b4c587475d8a2e 0x1e3e1608b0c8ee3 0x111422588150991 0x200c1a288b48f47) (w 0x20123d9c001003e 0x205e45b87c1868a 0x10bc16680150515 0x205c22585151a26))) (q (q (w 0x68426486b30d5a 0x111422581650346 0x7ac0f681e70f66 0x1cc415486030c0e) (w 0x68638685710e5a 0x1ecc0d089d3102d 0x15c430381ed03ce 0x1b5c28b88168343)) (q (w 0x79c3d981a10da2 0x6862b8860703da 0x228a0d1c28702cd 0x4c21741eb8682) (w 0x1ab61ab81670a2a 0x20ae39886d10a2d 0x13844e986ad8d5a 0x181c0f981a110e7)))))) (q (q (q (q (q (w 0x21de2b8870d0896 0x132c1218c2b04d9 0x1cb432d86b30d5e 0x228c5bc86f516fe) (w 0x22dc47983ff067a 0x132438a887710d6 0x11142258cfb03fa 0x15c430386030e1a)) (q (w 0x5ec41546af8002 0x1c3430384e113a6 0x440b46b38ae2 0x181c10186b3102f) (w 0x180c26186af0342 0x21cc40242038ae2 0x1c3400081a10896 0x15c4303820303f2))) (q (q (w 0x112c439482b8d5e 0x181c0fc81a10e1a 0x265441581eb0ae2 0x42b8870d0406) (w 0x7dc43988168407 0x1abc10184c90402 0x180c38684450896 0x80e0d085710c0e)) (q (w 0x15c4386844b0d59 0x1acc4e984e10342 0x22d44d288e28d5b 0x33ec0fe87a31082) (w 0x6842b886030c0e 0x2282357c6ad0406 0xd0406e88b5069e 0x4940338139068a)))) (q (q (q (w 0x210440187e311c6 0x22da092c5710f46 0x5e2359c8b5003e 0x327c45185450706) (w 0x15c4386801f09ba 0x5e41a2880282f3 0x1acc38689810e62 0x68435781250402)) (q (w 0x15c430386030372 0x200a0bcc2030d5a 0x35c2a243838682 0x1bcc26e8c9f112e) (w 0x7dc0bc83150706 0x180c38686af024a 0x6842b886070372 0x228206bc6ad0406))) (q (q (w 0x5e640181258682 0xe620d0c9950249 0x47e21f811f0246 0x2012091c0b30181) (w 0x7c0bc41f783d6 0x1f543d9417983ee 0x1f04386857102f2 0x1c340bc87d50d66)) (q (w 0x68445a41798ae2 0x5e428f8803068a 0x5e606b85710e1a 0x111422589ab1195) (w 0x26ec45a86090343 0x14942b888670ba6 0x2802101c0d702f2 0x1c4c60287311492))))) (q (q (q (q (w 0x269442081e71926 0x148c43388e30406 0x15c438681790a4a 0x387c451417981ae) (w 0x68445b8a49067a 0x148c0f3886b0c12 0x406b85710e1a 0x43e081a182f2)) (q (w 0x7b4505420382f2 0x13a42b88203116e 0x80e0d081790002 0x17440f683b50135) (w 0xe3c2e846ad8cf6 0x111405786ad0e66 0x35222e8c1a10ae2 0xa2c2e889470de2))) (q (q (w 0x15c438684451c3e 0x59610189d302ca 0x1fdc50a86f514d5 0x14740b2800f002a) (w 0x13844e986ff02c6 0x684222844b0406 0x1474689833a82cb 0x1b6436b86d10776)) (q (w 0x17461dd83348407 0x112c37a820303ed 0x5940d081790002 0x1f541a288b68407) (w 0x1abe59981648d5b 0x56414181ed16d1 0x1abc2e886ed0a8a 0x15c40b282030e62)))) (q (q (q (w 0x1ab40fb41658e1a 0x6840b286ff100a 0x5e400085710e1a 0x85410b86ee82cb) (w 0x6861e48cb882f3 0x1cc436c87f50c91 0x68a101c6ff0342 0x309c22741a38032)) (q (w 0x1bc42098237007e 0xd5c1af80990e62 0x11140b3827d06b6 0x68c27086ff0e1a) (w 0x19ec1c78732807f 0xfc00986488133 0x138437f844b0102 0xcbc3868995022e))) (q (q (w 0x35c28f852313a6 0x1d1c4ad85bb0ae2 0x6d46fb851c807f 0x138437f844b076a) (w 0x19ec02583e08103 0x2c091416798d2 0x2e8c08c802d0766 0x21fc04d8683011a)) (q (w 0x1cc437881670992 0x27741c88d9902be 0x11142258081007e 0x148c4e9870d132a) (w 0x1d1c30480d70a3e 0x25a016c5bb0ae2 0xe444bb81951486 0x4640b286f10346))))))) (q (q (q (q (q (q (w 0x9ec00c800f02f2 0x15c44ca8445005a 0x138437f89d30e1a 0x16ec06b851f0a46) (w 0x80c6cf402d8e8e 0xb40f681f90346 0x1d1c4e984e10b76 0xb62b8870d0896)) (q (w 0x68439886f30a51 0x1d1c2a081a301ae 0x7b401685710e1a 0x1cc201fcd9f03fe) (w 0x228a040c6d7111e 0x466450809b8002 0xe0a091c3411009 0x1bcc08c81230002))) (q (q (w 0x7fc01689951386 0x1d1c6cf80810a8a 0x68401f85710e1a 0x29ac3fb403f9b3e) (w 0x1c342b88995007e 0x46201fc1ff0e8e 0x206000801f0706 0x1efa0afc0670fc5)) (q (w 0x367a0b2c01f0002 0x1d1c435816792b6 0x59a0d1c03f005a 0x68c000801f10ce) (w 0x219a01fc747007e 0x12c0d1c86b0002 0xe444f483df053e 0x46400081228407)))) (q (q (q (w 0x310c2b88203132a 0xfc6cc81f90e1a 0x80c1c18747005a 0x36640fc8c430232) (w 0x15c44ca802d007e 0x2282016c7470e1a 0x7c433403f803e 0x20cc42c899e8407)) (q (w 0x85e184838b038e 0x80e10187471b3e 0x80c01fc341007d 0xfa101c01f1006) (w 0x80c00f88031326 0x44c64f403f9b3e 0x80e26d851f15e6 0x7e44cc8a1b08a5))) (q (q (w 0x33b4101857d0722 0x6443588670a3e 0x16fc47042378e8e 0x9ee26d851f188e) (w 0x9ec402899303d5 0xfc01687471326 0xfc09141eb9b3e 0x2dfa13dc03f1146)) (q (w 0xe2c4198a59145a 0xfc3a3886b04f6 0x177a13dc57d1b3e 0x7141c581c71332) (w 0x6a0e2c7470e26 0xcd42df83c91332 0x256c10183111b06 0x33b40e28237083a))))) (q (q (q (q (w 0x7ac13d86ff0a3e 0x367c01f802d0e8e 0x7ae1848616838b 0x238c40186ff024a) (w 0xfe01f8d9f038a 0x5aa092c6ff03d5 0x138c19a80db075e 0x229a0e2c6ff0622)) (q (w 0x19fc1a08a3117ea 0x17dc39981eb8cb6 0x17b468985bf0a2e 0x80e3a3895b0dfe) (w 0x1b9436b81eb0e5d 0x267c19b83c90406 0x1d1c4ad86ff066a 0x270c592873083d7))) (q (q (w 0x1b9c36c86ed0342 0x1d1c4ad86ff03d6 0x80e1ff8b0883d7 0x7aa11bc3ff17e9) (w 0x29aa0f5c03f024a 0xefc38981eb0f76 0x1d9c1e98a5483d7 0x80c404427b879a)) (q (w 0x9ac156805d0cfe 0x1cf2101c2230056 0x80c11e868b1202 0x1fdc1ee83a10096) (w 0x17dc57f4203901e 0x1b9c36c89c30e62 0x256c3fa82470342 0x124c35f429f8e8e)))) (q (q (q (w 0x17dc2fd8b670a2a 0x269c39985810bd2 0x45c0e2816904f6 0x2401f84e9024a) (w 0x1c4c0668171077e 0x1fdc3a3895b005a 0xcbc3e7820303d6 0x1d1c4ad816904f6)) (q (w 0x7143fb829f1002 0xfc2748125022e 0x3340b883bf0012 0x684016871303d6) (w 0x7ac3fb874712b6 0x7dc4c982168013 0xfc000874710d6 0xeac09940098012))) (q (q (w 0xfe0048d9e805b 0x1462066c9e510d5 0x389c5a041258dfe 0x1d1c50d860d0992) (w 0xfc19789ab03fe 0x310400083ee8267 0x23e45ae87e482d3 0x17f447641c58002)) (q (w 0x2d2a0f5c8e31082 0x196c4ed872d0db6 0x2ad416781eb038a 0x29341d9878f07c6) (w 0xcbc0998523047e 0x7fc3a389ab12b6 0x27940d141c5807e 0x3320e2c1c50347)))))) (q (q (q (q (q (w 0x7142928133003e 0x68c0b34133807e 0x7fc3a381330afa 0x5c217403f807e) (w 0x1b4449d41338912 0x35e2dd80d682cf 0x1cb20d1c6db1755 0x7160d18167132e)) (q (w 0x145428c853f0b99 0x1694348874083d7 0xdbc1b28d4683ef 0x228c000896c8407) (w 0x8fe12e8afe842f 0x52a12ec87b1171 0xafc3b38269047e 0xcdc18789e50662))) (q (q (w 0x1264058423f8dfe 0x144411f40b18356 0x26bc0398c1700b6 0xc3c4f289750162) (w 0xcc415f86ff066e 0xed44aa405b970a 0x1c3c1bf82508163 0x2f742bd84f8847f)) (q (w 0x1b643768cde84d3 0x138c18880da84f7 0xfcc1fa8512853f 0x1efc106801c865f) (w 0x8362a385570abe 0x1acc1afc001116d 0xdc44b6832686cb 0x24621b7c31506c6)))) (q (q (q (w 0x108a1bfc4d70b56 0x12c43f3438f83da 0x11042318d6887a7 0x400f88e487df) (w 0x1434680804a8827 0x1e82211cc1b0612 0x34f43214453948e 0x9ac13782f70ece)) (q (w 0x228c00f81188933 0xc5e22e83168a23 0x85419e821f10ad 0x14a600087bf0422) (w 0x87a29fc7bd0b71 0x1f1a2a2c211042a 0x5400780190a52 0x357413f45298fee))) (q (q (w 0x16e629084db0dfe 0x1746644841f086d 0x2612066c5290199 0x38c0e5452988fa) (w 0x5b60b681ae8397 0x10ba2efc42f0b79 0x2c7c41f45ed8912 0x3c00c83a1076a)) (q (w 0x5944408331002a 0x3c00c89e510d6 0x17de0668213002a 0x111a306c96b09dd) (w 0x111e42b838b0dea 0x5410a8c750651 0x1bfc69d46178422 0x2b605682dc8c93))))) (q (q (q (q (w 0x1a0e42b8c750655 0x2492356c68b1a0d 0x144a357c3fb0cc6 0x111c42d470f8dfe) (w 0x1cc61a283410e5b 0x111a3c7c3450f8d 0x1c440bc47a1862a 0xdac1b8868282f3)) (q (w 0x84400a821506c6 0xefc39880cc8d07 0x177a388c3150e5a 0x22aa2efc44b0b76) (w 0x1c4638888810426 0x31da396c7311101 0x8443fb80cd0202 0x185e37d86168f47))) (q (q (w 0x1c4442f83410bed 0x1c4600a8019001e 0x1b2c2a389c90c35 0x1eee29189ca8f67) (w 0x148c3dec3451001 0x1c441fa83f30e1e 0x2d9c29181248f83 0x1f042e0883f037a)) (q (w 0x110c22483f3089e 0x217a0dec71107ea 0x1c042a389a3067a 0x24843e4873f0bba) (w 0x14742cc8751095a 0xefc6bd83f507e6 0x1c4422784430892 0x73c58d86ff0d42)))) (q (q (q (w 0x112422781bd1af6 0x35ea0dec7110886 0x20fc28e85c11b66 0x11241f9844f074e) (w 0xf0c38883f50886 0x35ea0dec1bd0dfe 0x2d9c0de85231432 0x113c2248443068a)) (q (w 0xfcc28c41bd8e22 0x16640de871107ea 0xfcc28e41bd8dfe 0x6f437f83c387ea) (w 0x33244c241bd8e22 0xadc36283510522 0x25443548aaf0d4a 0x17742aa85490d16))) (q (q (w 0x14846bd87bf095a 0x11241f387b10a46 0x16643888443089e 0xfd41f98124856f) (w 0xade15b8711024b 0xadc1a8c6ff0a39 0xade38883f507e6 0xf9e06f80e70ebd)) (q (w 0x147c2de85e709f1 0x18c434283da8b7b 0x2cec69e82290ece 0x1664197860117a6) (w 0x1a842de87bf12ae 0xfd41f983f107ee 0x1f2434586ff0742 0x6f45e38d9f0e8e))))))))) (q (q (q (q (q (q (q (q (w 0x1c44221844f0892 0x179e5e987b48b7b 0x16f437d86f90f7e 0x6f45e387470f92) (w 0x1c44221844f0892 0x1efc2f387c88b7b 0x179e37d86f50df2 0x14341998257146d)) (q (w 0x367c2de85e70612 0x113c22481bd178e 0x1bfc1d087110886 0x2ed46ef883e84af) (w 0xadc40081bd178e 0x110c22482571af6 0x98a0dec711089e 0x6f60de885f056e))) (q (q (w 0xf9212bc0a306f9 0x275a15bc3df135e 0x6f437f851d0b32 0x6f638883f507e6) (w 0x2b42286c5570bb9 0xa8615586310542 0x36fa155c2991689 0x1f222dec63f1672)) (q (w 0x6f462081651982 0x1c4422784430892 0xddc178898482cb 0x6f62b3855306d2) (w 0x179e26b8e070a11 0x261a172c6fb05c9 0x9aa300c6d90da2 0xddc38d4685848e)))) (q (q (q (w 0x2be23a8c78d0602 0x1c0c5098d91037a 0x298441241bd8cba 0x5223e0cca70ebf) (w 0x1a1418f87d58a4e 0x70c3e083551bca 0x15ac70c8a2f1086 0x91c039899b066e)) (q (w 0x23c4184886b0c02 0x5ec3af431f91c6 0x33f453486df0ec2 0x26b419482270f9a) (w 0x1b7e47188f10612 0x1b7c37a892111f5 0x28bc42183a70386 0x201419e88a3077e))) (q (q (w 0x1b7e47884cb068a 0x23ec41285570be1 0xde467e8b6b03b6 0x2014265886b0dbe) (w 0x23c419e88a3068a 0x4143e645f191c6 0x20142f886df81ea 0x17c619e88a3068a)) (q (w 0x15ac70c8a2f13ad 0xc7c19b83a111f2 0x17c412380731336 0xcf4451830910d6) (w 0x23c42658345100a 0x12242188204863f 0x23ec4d08c97085a 0x26bc49082c70592))))) (q (q (q (q (w 0xd5408e8a2f0516 0x266c6a187370742 0x23c4435824700e6 0x87c11086fb064e) (w 0x2f9a08ec1090612 0x18745f78ccd174e 0x70c3088921078a 0xde41d08a2f1086)) (q (w 0x2e641ab828b136e 0x23cc1b1811d0f9a 0xc6419382190442 0x42410f86fb18f6) (w 0x232443588f1063e 0xcf44518309077e 0x4762658345100a 0x1b7a18fc10914d9))) (q (q (w 0xc2419283230c02 0x90c09888f8885b 0x1594412838115f2 0x23cc47d870315ce) (w 0x21ac576807910ba 0xd8c184821f11c6 0x4040034131885a 0xafc4ba8302800f)) (q (w 0x1aac55983551bca 0x3d43e6899b0d0a 0x10b4184821f10d6 0x1b440f38b608607) (w 0x1c18183290286 0x2092003c42d0612 0x23ec52783810aca 0x1b4437a83ff1666)))) (q (q (q (w 0x3d4469832911e6 0x4c400380730f9a 0x87c21688e306c6 0x13fa003c30910d6) (w 0xffc36888e30a4a 0x1f3419b89cf01ea 0x23cc184807304b2 0x4c61fc82270452)) (q (w 0xc0e29283ff11c5 0x5240848aeb11c5 0x184430f81310606 0x1c10c822911e6) (w 0x201419e88a3077e 0x1e08e84cb068a 0x47603a806f0f99 0x4c603980790f99))) (q (q (w 0x1bd43738723064d 0x86e10d84ec8607 0x18603280610a05 0x10b6252855b0bc9) (w 0x9e414c82a51ac1 0x32c24780c0854b 0x267c187828a8863 0x124c24b85148a07)) (q (w 0x3140d380ca8927 0x108e37f8422834f 0x15ae13c89d91ae1 0x5ba2f8c57b1279) (w 0x199438f46018a7a 0x157c629468586ee 0x18d60ed86348d57 0x1022355c1cd0d55)))))) (q (q (q (q (q (w 0x16ec686440988ae 0x1c8e17b826c88af 0x13f239bc09f16c5 0x1d7e37d84df01fa) (w 0x1f060a580731b3d 0x245240bcc610f15 0x20ae29b848b08ca 0x151c2af896d09f9)) (q (w 0x102c672483389d2 0x12fc25c891490b3 0x12fe21785188973 0x197a42ec2c90515) (w 0x2bfa32fc951047a 0x145420d863f047a 0x20e232fc65f0b32 0x12f448a48738b52))) (q (q (w 0xb6c5ac4877896e 0x149403387fa85b7 0x24842cc86070876 0x21dc21087db0ade) (w 0x1444457849d0986 0xaa442e487b8a0a 0xaa61aa86c30d82 0xaa4000887b1141)) (q (w 0xbdc1f183e50742 0x22ba360cd9f10ae 0x1b0e28285111b7e 0x16642da81b11071) (w 0xf7c3b3835712ae 0x1b0c1d0885707c6 0x22bc36088ad11ba 0x1b066cf85050a22)))) (q (q (q (w 0x7b43fd8a9d1071 0x8ea0f6c6c103fe 0x10842de46c185d6 0x144445788dd115a) (w 0x7b60f687490a0a 0x10e2361c6ff1651 0x1e662758799084a 0x1984578828f0ff1)) (q (w 0x198620d872a851f 0x16a441c83b50c9d 0x2db4538472b8b32 0xc4c06d47f985ce) (w 0x1bdc134891490bb 0x21ee1a3888284d3 0x2aaa43fc52116f5 0x1bdc26d8a131066))) (q (q (w 0x185449c865b0a42 0x131c2b548338d42 0x1bac0fd862b046a 0x222444d8d3506b2) (w 0x13f407b885f0686 0x20cc13f85bb0a6e 0x104437b84db0a42 0x15ae5ee88830816)) (q (w 0x2dea442cc2d115d 0x4cc28a456b8ad6 0x18ac11a8d710916 0x20cc65e84930dba) (w 0x112c43f887b0ff6 0x102c37b84db0ad6 0x2a8402d8d4c846b 0x1bfc13f84a10b72))))) (q (q (q (q (w 0x104411a852109b6 0x8d635587da80b7 0x102e41c83a71241 0x4622b5c5990b8a) (w 0x145236ec5230a4a 0x1652419c0130bda 0x217c0d7816302aa 0x2ec03a80bf00de)) (q (w 0xa7a05dc4651056 0x14842c9858f02ba 0x32bc4518833027e 0x1bc05d885f1072) (w 0x20ac2a3849d00ea 0x22b205dc8a508ca 0x28c431486b50d5a 0x13b451283f907f6))) (q (q (w 0x133c37484db1142 0x151c24e889d0a3a 0x166c24484751056 0x20e406a8b10817f) (w 0x6fc0e4889b0fb6 0x215c3fd81d503a6 0x2374352415d914a 0x226a0b1c65b115a)) (q (w 0x19ec3ed894103ae 0x1b5c39781630976 0x6d428e81850dca 0x20ac24e8857035e) (w 0x58e24784890372 0x58c41c85a90bb9 0x11942a3849d0b22 0x144a0b1c44b114a)))) (q (q (q (w 0x5740b184db0a42 0x14420aec4891056 0x1c9c05f41638dfe 0x17740b1815d0e4a) (w 0x1c4c2a3849d0bca 0x145205fc5110ba6 0x20ac05f88a50be6 0xd4205fc5110912)) (q (w 0x73c2f2415d89b6 0x131c2628b471136 0x206c2a3849d10ae 0x229423289150af2) (w 0x17920b1c0bf0fc2 0x1fec0e48547093a 0x206c3f088a502c6 0x119405f89150af2))) (q (q (w 0x58e0ef81b0817f 0xed41ed82570365 0x14f442b8b7b05ea 0x17b404e81ae8367) (w 0x12ec0d9891484af 0x6fc40d87db1072 0x4bc5f581c903a6 0x17940dc84651056)) (q (w 0x13ca0d9c547093a 0xc743c980dd07f6 0xb1c05b85a506fa 0x1dd44b981b10a2a) (w 0x227441c81d904ae 0x20ac2a388571152 0x2fc05d80b50372 0x14f429787fb0ba6))))))) (q (q (q (q (q (q (w 0x15dc4508171077e 0x119425d89150b52 0x95c28a40b585f6 0x164c0dd85211072) (w 0x174c05f882b1036 0x95c1a840b78372 0x2d444d81c31072 0x245429e8539016e)) (q (w 0x1774232882b0976 0x151c24e85e50372 0x145205ac1b30ff6 0x112c244858f0a42) (w 0x6cc3fd80b5098e 0x2fc232882b0ba6 0x2de61d8d86816b 0x17cc43b8539188d))) (q (q (w 0x2d605a88a51056 0x2a941d083e11135 0xb3c49a8dbf06c6 0x2f7c34288950d52) (w 0x15cc450881b0d5e 0x127444e852f0ade 0x22bc05a88ad0a8e 0x2ee2fd85f9017e)) (q (w 0x1aa41d088791135 0x23746df83631a16 0x2ec25c87db126a 0x151c24e85f90bf6) (w 0x2fc45780b5115a 0x163c26d870e8177 0x2ec2628c650896 0x2fc05a84651056)))) (q (q (q (w 0x112c0ae858e8177 0x2ec2f984c518ca 0x2fc232882b016a 0x2ee2b78876816b) (w 0x198c35482d31a8d 0x23745ef87db155e 0x2ec40d84b9115a 0x3544452857f0ade)) (q (w 0x1c0c49a8a13052e 0x2d445180011142 0x22a444e80bf115e 0x1f6a05ac547093a) (w 0x7f46b940bb85b6 0x2fe6cf80af0a4a 0x576222844b0989 0x1a8422580bf0991))) (q (q (w 0x112c26288a1088a 0xf5a05fc6a1088a 0x16ec62341b18d16 0x57428f851109ba) (w 0x17920aec5110d42 0x73c2af81b3895a 0x19bc34c8dfc83a7 0x1a4c59841d997ca)) (q (w 0x187c14a81d903ee 0x37e435c41d98c36 0x1c043448715016a 0x226c1d3873f0e82) (w 0x95e4578673007e 0x24520acc1591035 0x1fe2163c5c50b8e 0x133c1a842d38e8a))))) (q (q (q (q (w 0xc76376851c85b7 0x320a1ebc5bf1a05 0x132c44d43e18882 0xbec6c044658e8a) (w 0x34660080d08913 0x1e32247c3fb14b9 0x25bc385889b074a 0x11fc40d87410e76)) (q (w 0x177421b85470ab2 0x19bc2d2849f0f8a 0x1a84454889d17ca 0xd421d2c65b0e26) (w 0x10dc2cc847f8836 0x15542e584cf0bba 0x186c14a83a507b2 0x18445dc851115d6))) (q (q (w 0x30a1d2c8a71462 0x20e43ed84bb80de 0x15340dc81bb039a 0x174430f829517ca) (w 0x118c236861117ea 0xfe420b885f08aa 0x13e444b80f712da 0x136c2908c1309fa)) (q (w 0x22741d288a11302 0x1c4c3508511114e 0xcdc68981c4898f 0x245433c816713b6) (w 0x53c36e87e101ae 0x1a8428884c7114a 0x169424f85dc81af 0x1c642838956838b)))) (q (q (q (w 0x1c0c4908935069a 0x132603b8bc8898f 0xe84283cccb1159 0xf7c17b88390a27) (w 0x215c1be896303a2 0x20e460c88ae8a73 0xf8c51089e90742 0x7c442b853905be)) (q (w 0x174c389874a8a73 0x35428983da8ae7 0x7c41df8573115e 0x60467745139036) (w 0x20e46a183b70152 0x9e416f825f0a26 0x91c039800b10ae 0x60640d853903e2))) (q (q (w 0x1d2c33e858d13e9 0x19543b88217058e 0x1d9c17582f71a86 0x206c1be81f107b6) (w 0x2c4c41c421790ae 0xbd445687db042e 0x174c0f883db05ee 0x215c0c0837d0a72)) (q (w 0x141c41c41819036 0x9ac32082251282 0x6041d083cf04e2 0x215c29c824700e6) (w 0x1b0413741819036 0x25b46a1421784e2 0xbdc135821915d6 0x229c30882170c86)))))) (q (q (q (q (q (w 0x91c039800b0302 0x52a0c0c81b03e2 0x604283c8a50dba 0x606039881b03e2) (w 0x144e28886ab115d 0xa8c1f286b50195 0x190c4f8823b06c6 0x22b229cc511115e)) (q (w 0x9ac29c86411aa6 0x144c3ed82f504e2 0x157c12380730016 0x228c28888af0302) (w 0x52c290811a8a73 0x15ce00580130286 0x2d630580b50c0d 0x1cc2b985390a0d))) (q (q (w 0x26e20c0c18102e2 0x7ec3ed83bf1ab2 0x6060c081e51072 0x141e07389fd09d9) (w 0x14e62e981810a55 0x7d40898ac11811 0x9e404f8737018a 0x178424e85471506)) (q (w 0x1d1400580130bc6 0xa8c135409f8de6 0x2740da80c11282 0x1c42cc885703d2) (w 0xcc2062c87305ee 0x15de0628573969e 0x12bc033847f0875 0x3274296859909b6)))) (q (q (q (w 0x6043fd85770fb6 0x33a223fc5390ba6 0x302434d85430086 0xedc08982cd036e) (w 0x16a441c8a670152 0x17942cc85471506 0x4c42b84af193a 0xbdc0c087fb0016)) (q (w 0x27a021c6f30e8a 0x10c3ed8071018a 0x14b429c82f710ae 0x174c0c0847f115e) (w 0x26746d188388087 0x16a44ce88388153 0x6064568a19018b 0xb1c0e48159035d))) (q (q (w 0x127426085e3122a 0x32743ed81e90192 0x228404f88ae82b3 0x7d440d85590abe) (w 0x17842f1849d0192 0x5643ed8839037e 0x215c17b80c5193a 0x14c02b842b025e)) (q (w 0x22b425680a8813f 0x4bc5bd889b013e 0x10a054c345013f 0x226c5bd84a1048e) (w 0x4bc00580a9068a 0x368c25688ad037e 0x2a637f8d1a8087 0x2ad42ac8c091141))))) (q (q (q (q (w 0x303c0fa804b1036 0xac13580cb0446 0x2a442f8077191e 0x2a0a015c54710ae) (w 0x157c45787451302 0x3162a388570ab2 0x330c1ed8b4f115d 0x31440d81f506fa)) (q (w 0x215c5bd802b0486 0x301a015c2fb025e 0x1442062c1f503de 0x16a449088af0086) (w 0x77c41c83310742 0x2dca0acc1f9114a 0x14c69a41b7820e 0x10e2111c5b90a42))) (q (q (w 0x1b441fc85190836 0xb3626d84fd09f6 0x226c0fd82351371 0x11fe2ce8984846b) (w 0x12860fd82fb0195 0x14e657b86590291 0x35a2a1c9431135 0x15de3798587157e)) (q (w 0x16c40a864108c9 0x15dc06b84f9122a 0x148426d86f31826 0x52c11a896c80b7) (w 0x148411184e90292 0x65c2b585cc846b 0x319c4b6827a88cb 0x16449083a10676)))) (q (q (q (w 0xb1c2cc851909d2 0x8d42e984651072 0x1bfc65e805b115e 0x119613f852109b6) (w 0x15ae40d896d1351 0x148411184650a71 0x22944ac840a88cb 0x16c457823508ca)) (q (w 0x1bfc13f8cbd0b32 0x9fa02dc52109b6 0x2d2232c3a71842 0x74c45285c103ce) (w 0x1d3423288390ad6 0x88c29084e9077e 0x8d4389805b115a 0x8d62d48d1683a7))) (q (q (w 0x229411a85431071 0x88c290889b007e 0x29f440d805b115a 0x13e2111c1d3115e) (w 0x30a42a3841b13f6 0x73c2568a190bca 0x16c456852109b6 0x22bc53e881b0de6)) (q (w 0x4ca232c22303a6 0x79c302846302ba 0x15f429087bb0b82 0x30bc563413399da) (w 0x4cc41c83a70362 0x22bc1118465114a 0x148402d88ad03a6 0x3ee08680fa80b7)))))))) (q (q (q (q (q (q (w 0x151c2c48a631035 0xb1c67a88388267 0x166402d87fb0266 0x15ec48a41338a8e) (w 0x14dc09988a50b7e 0x14646898a288267 0x16642df89210742 0x1bcc45786d90da2)) (q (w 0x57626d813309fa 0x22b20b0c1611759 0x69c44184ad05f2 0x106c02e806b086e) (w 0x30443ed8519059a 0x1b441f0846308da 0x1fec45284fb07f2 0x69e26d84fd00b6))) (q (q (w 0x19ac38d82930c41 0x24ac606854b130a 0x20e40df83a90bc2 0x255c15d81a7058e) (w 0x1c0c0ae88a51242 0x1bdc1fc88af114e 0x4cc27e84fb0de6 0x136c454889d0b32)) (q (w 0x4ce543805b0ff6 0x33d20aec1c9098d 0x166462341a78b52 0x206c0e485e103a7) (w 0x151c2bd8589114a 0x88e02d87fb09b6 0x5762f081d502b9 0x206c07d80af013d)))) (q (q (q (w 0x14642cc815d0abe 0x136c45486ff0a2e 0x229402d87fb0266 0x77402980c2813f) (w 0x3ec02188391a6a 0x30e099805b0ff6 0x2864456802b17d5 0x4c6c685990bc2)) (q (w 0x30c40d81130392 0x118c2368c110fb6 0x1bcc27c889707f2 0x136c452809f115e) (w 0x1104099805b0ff6 0x106c55c409f8446 0x80451e40c38872 0x220c5f580670fb6))) (q (q (w 0x44c061805d00d6 0xfe401d846308da 0x2482061c7fb02e2 0x1b6428b85991322) (w 0x33b427c88af0da2 0x88c099805b0186 0x17c2061c4db013e 0x2a5c10b41d58e92)) (q (w 0x75437f82470c86 0x4345bd8beb03f2 0x9a4061881b01f6 0x16c3fd84db013e) (w 0x27e22284410266 0x348a061c55f02b9 0x24546098a730dd6 0x30c4578cbd0a32))))) (q (q (q (q (w 0x27c26d88a902e2 0x1fec37f8beb0e56 0x6fc0c0410d80b6 0x56441c88af1986) (w 0x3ec123899d0ae6 0x1bfc395810d1036 0x4cc42b8b7b17d6 0x245207dc05b0ff6)) (q (w 0x1b0c086c5bb0b7e 0x27e04f80fb114a 0x14c457802b02b9 0x215c45480c91986) (w 0x276435f40fb97d6 0x6841ee89a70766 0x206c06188af0e8a 0x12b445680fb018a))) (q (q (w 0xbd442b88a9093a 0x22942d48da317d6 0x1fec04f8b7b0a3e 0xac45640fb80b6) (w 0x368c0d3849d095a 0x2ca015c5a917d6 0x3ec02b84950642 0x2fac5bd84db0a3a)) (q (w 0x20e402d87fb0dfe 0x15c64d87da80af 0x229441c85a9037e 0x16c3fd809f0a3e) (w 0x112c24a8cd880af 0x2c41878311085e 0xd4407dc3b5133a 0x136c5bd8beb00ae)))) (q (q (q (w 0xf6a02bc05b0ff6 0x3144db813386fa 0x30c490881b0742 0x2fac17a88571152) (w 0x1b4015883882b3 0x26dc1988b6d048e 0xaa036cbeb10ae 0x1b41da88390086)) (q (w 0x2dec5f58159115e 0x16643fd8c9d0fb6 0x27c28f88a500ae 0x127c2d3402b80b6) (w 0x15e0f28cfc8087 0xde01b846d0829 0x1b61ff865d0171 0xf1204fc4770ccd))) (q (q (w 0x2e6068836d05aa 0x3461aa829b1785 0x56665e89ef0a31 0x7745d183b10359) (w 0x27b42f38e028303 0x1ea420441a19426 0xa414a861908be 0x106c319833a8053)) (q (w 0x6b628b85150dda 0x143c28486cb1715 0x22d41b8882283ab 0x5960b287ca842f) (w 0x28fa111c71110f9 0x9a637c804b148e 0x2012149c4cb0ff9 0x1c1214ac8030002)))))) (q (q (q (q (q (w 0x26ba14dc4d30a9e 0x3f427342cd861e 0xdac37d885685ab 0x152c51a433b8d06) (w 0xdb66a585e10bc6 0xf163fa86ff097d 0x4e418087990e31 0x66c1d583a9087e)) (q (w 0x36fc6e585b70b5e 0x279a0cdc7031562 0x141c2794409895a 0x19f4086860888c7) (w 0x22bc45387471b32 0x1d643bb89d11bfe 0x289c06f80e707ce 0x151c3fd889d1152))) (q (q (w 0x22bc5ce8572821b 0x13c426786ff0012 0x13a408c8201021a 0x1fec2318883114a) (w 0x18dc2048beb1152 0x109420d87fb047a 0x10cc253849d083e 0x43625887db095a)) (q (w 0x43427886cb15c5 0x39c3ac410d8866 0x118c08689d101be 0x227445484a70866) (w 0x39e20f84250ff6 0x13c4279856113f9 0x19621e8065026e 0x2ac429f819f0335)))) (q (q (q (w 0x13bc2a7868b1b7e 0x307a086c89d1152 0x37a46df89350cca 0x13ac1f383610f36) (w 0x27f408680e501be 0x19421a83fb0802 0x22a4212841f01ce 0x22bc1df8001113a)) (q (w 0x22946cf87fb0012 0x19b420184368013 0x19343d5848708f6 0x284c22d8d2480cb) (w 0x2d4c3ac40df862e 0x13644c2806508f6 0x255c287850909ae 0x1e343c48d470f8a))) (q (q (w 0xaec4ab40658f16 0x259411140e79242 0x4de37d898a821b 0xb520b0c31302c1) (w 0xe1c680419b8212 0xb560f28d42833f 0x8fa0e3c7a1038d 0xecc134423f8762)) (q (w 0xc5e2c6868084d3 0xaa21d8c7451505 0xed40b142a981a2 0xf9e6ce84d082c7) (w 0x202127c1dd049d 0x11ac1f740818a0a 0x86e1ff821a87df 0x1821e1c5990785))))) (q (q (q (q (w 0x2fa4075406180d6 0x8945c88b4880d7 0xaa425e804b01d7 0x1d2417b83e307ca) (w 0x1618880048553 0x284a201c01102c9 0x1c0c18087510ad2 0x10263c387b9087e)) (q (w 0xc02219c27912fd 0x16c42d589ed1782 0x447343018e06 0x118e2528e0e886b) (w 0x255a1afc35f1169 0x1d0c3ec446595a6 0x126c164869c88d7 0x10a2236c42b036a))) (q (q (w 0x11e44ab442988fa 0x2af4145447788f6 0x2d7a23cc6eb061e 0x447d447b83b6) (w 0x1494291847d91de 0x12565c0843c890f 0x1f2224dc5590435 0x297a253c10501ea)) (q (w 0xa2a25ec0dd0202 0x4dc2f783570866 0x10ce26f830d0ec2 0x24b4546899b0f91) (w 0x301444084330612 0x2d3225fc00111de 0x12fc1228487890e 0x178a25fc00111de)))) (w 0x7946b2884f0b46 0x121c48281b903f6 0x9a3 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,712789),(1,548888),(2,120407060545683),(3,14362001473),(4,477899262434358602371783254068),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,16980287575),(17,11953940565911384195142),(18,725165861937872949),(19,8412435941729172750400),(20,4132561611055247695909),(21,118211795648564),(22,67077792981023),(27,14228693133),(31,16980385985),(33,53331615809567),(37,106115691282594),(43,67707742059752016017825940),(45,968391029953863732),(47,8892344059559182409885),(48,441400596667506697),(50,20771398479255693815495819495978942508),(53,34155881069790816532463647),(54,563012082606972948),(63,1376296),(64,139100301754455),(65,131956429430928),(76,9445872508950931841197),(77,117659824463924),(79,5839134799),(84,14429765779),(86,262462633281657466569179332624),(87,12080840769),(88,118210453455007),(90,77379554490087313092378676),(91,4503229787095227152904521524650119),(92,1906769354922354223964270230741009),(93,810727105347723316),(94,720662262310903941),(95,66196400173633818879074356),(97,37782843009601632525852697),(98,810736454150004788),(102,12886237208),(103,2515281262251981731506388558430236),(104,105016045478050),(105,53331481591837),(106,1139514613868953628),(107,76473450448202800123027508),(111,8389238854),(112,477902286077325452868637106324),(115,8389378095),(117,4888635187877106499874706473427097),(119,123158187999285),(120,1085491218207752349),(125,8191322752061285933215),(134,127556302217379),(139,954862087519273109),(140,117661972725812),(142,7895895594564756512854),(143,2150158270771006118226982751887364),(144,11745411231),(145,117657945423925),(146,7969961802832651796612),(147,9335137974922853712048),(148,9335065917328211648672),(149,105563317338153),(152,7895967656007152246870),(153,58337681351883070110957725),(154,3579091732649788776471),(155,117110606307475),(157,1843241),(167,9482765963555997745204),(172,1108004270019068041),(174,37782843009601635210395673),(175,954842291477094409),(176,968376734893375635),(177,999905230819926170),(178,131951194325124),(179,1153060609405583580),(180,981902380739707084),(182,549711270762787298127209709710),(188,76171403532804073046098083),(191,64986330637898063820193927),(192,58337201673478512206553230),(200,67101803230257777208451229),(205,959366236432547864),(207,9002880402216092803241),(208,1393943594504892062661241602109538205652336684),(209,138003206561990),(211,53332488216601),(214,9076798002144061407342),(216,7583875134),(217,62128917282848),(219,73752444949314401802985605),(222,4612194983466175578141),(226,6510313551),(227,1139543209829376169),(229,14647097636781151133702),(232,77378373745318368619258009),(233,118761685925983),(234,1324109973332475944),(236,1382797305294131241638663877734593204490584122),(245,74357203020540446961615006),(246,8560302666232342700084),(251,62128917176382),(257,2535563672459985595237813312790574),(259,815235655193903188),(260,990910129817165977),(261,1139543210634780829),(262,4361203391989789400602839052197981),(263,68726859505751),(267,7822284264151601283133),(269,55531511914532),(271,959366238378950809),(273,1966243),(278,6778568742),(282,62128916783133),(283,7248584789),(284,1026915284316102788),(285,1026919682631049348),(287,9334921798841399500947),(288,1324083581899038726),(290,8265100717857529208985),(292,9298167940976408625307),(293,95668787273862),(295,8191129076934062088337),(296,75564874335441879278280851),(297,864796144500588702),(299,5192893614853068200309796213522463),(302,8855446067256540790816),(303,596741507091464576815783280772),(305,684627416702812213),(308,1031430430359199906),(314,60478978252825),(315,1769972931565568044),(317,972894631259168916),(319,122060220833945),(321,864795044384989340),(322,123615875158396113581654020),(324,972894630453682329),(325,102266259734690),(327,7584129069),(329,105564391800856),(330,117661972496408),(333,563001636575420442),(334,1135026966690889852),(335,118207835963539),(336,4949474988141426546028659145416852),(338,1153054011328667813),(339,972894629648474259),(340,40047699459093185751111807148657737881),(341,9003042556542897758381),(345,8187682863),(347,9445602263833949544608),(350,9335137994713458876569),(353,8449478080004806123673),(354,711654512695975969),(355,8228216242956611608628),(357,9076798001593969614983),(358,105015374389413),(360,18777495598732707710884520403124232236),(361,9335137994714264248482),(362,7121204408210355814535),(364,6778708006),(365,122060220710995),(370,8117526774614708363417),(372,7584071767),(376,67077793480751),(383,436900846605951005),(384,309519165481022405459608830010),(385,1157564209300938900),(386,58337349278957948676317332),(387,4624944053267299324217251208593432),(395,77380587431177754084917405),(396,125906229469332),(398,1108007568553853107),(399,959370086871089305),(400,12953444521),(401,103366241058964),(406,77380587377131808972079252),(407,609133602681357510002217107588),(408,1556646),(412,99517413433477),(413,959356339216719933),(423,9445872497404247711892),(424,122060220809414),(428,972895727750684807),(430,138555311210687),(431,117661972824128),(432,32039855016569794759639046),(434,139102583783488),(435,633898145016045481903791554720),(438,2535563673064706714421764238442528),(439,604169449632333145829630550077),(444,11745435807),(446,869298643609600157),(447,745559),(448,851279847053607069),(449,116558433779765),(450,1139514621251829917),(455,1085491218207809695),(457,125906229502109),(460,1842008532686258180),(461,7084410015749225414812),(463,1135011022027219100),(466,76473450448188500901273652),(472,76473561187221734990135458),(481,74356870735914802328141919),(482,7969961829224957755561),(483,8301994206003068993669),(485,121508719468666),(489,1008885488952279121),(490,876630),(491,1013428127551504537),(492,454917444139106381),(496,123160269267102),(499,135256306262164),(500,626471413245598849251845357727),(501,1837520330114523198),(503,8892375591354717569198),(504,887298196832829572),(505,896305396087570564),(506,950348591616016516),(507,124804368744580),(513,8855419053362740609158),(514,16107004001),(516,170159960956082823346942273597896275738670),(517,6641539504002348621876),(521,139103254085719),(522,116561924366468),(523,125358017388676),(524,125358554259588),(526,9445746381769663594653),(529,9002979488005166014626),(532,8389255239),(534,68725986926624),(535,13826056326),(536,7637744768020833730696),(537,5111771399241776471852769583726739),(538,125358553464919),(543,15053020595190753755202),(545,923326993851793540),(547,139101174259764),(548,932334193106534532),(550,68725315878991),(551,986377388634980484),(552,20605184107795874617124120365495451668),(553,73751596254952032952402068),(555,1108009218089877719),(556,1013428674085724308),(559,13429734148748914237484),(561,53332018831392),(562,37782400256208771440132140),(563,55530035027973),(565,9335137998564702724284),(566,4868328015241281192743471301116039),(571,8389271631),(572,73753367358558640297812130),(573,8191340761509711290521),(574,138552828133500),(575,17614238573113873849913672600012554271),(576,4058707082415199346758),(578,9445818439365111021737),(579,9298172429178913325180),(580,77380144655278989489971345),(582,13826056382),(583,53332018872397),(584,73753035317191151377235976),(585,131406136795343),(586,9298185902040080318472),(588,58337349278960148035158152),(589,454916894382915613),(592,72845455346594921403482248),(593,123314603042287727034376258),(595,9297974248804807917692),(596,508960089911697440),(602,2271892347914856037619194541916176),(604,8302016732799110881332),(605,62870046294220767264604295),(606,623976489338544011595146240082),(607,623976489928871363097584959575),(611,37782842996089734937608220),(612,62870636635070971340005509),(613,1376321),(614,1026939476591943827),(616,76169447804097752472715351),(626,707149264137011284),(635,1031441424804364421),(637,990910679573102740),(640,161634518229032),(641,1107991622883573922),(645,47834258989081),(646,563003286044188752),(648,139102583685172),(649,7896017164810418626577),(650,122060287959238),(653,68725315739679),(660,2150170653798176453410861072367660),(665,52232909922324),(671,2150173131189928875084353894891550),(674,117110136397977),(678,53332421115933),(697,11141095518),(698,1098994320441516180),(705,68010268680583500598075549),(706,633898146602654626176075956346),(713,1135030266232471708),(715,7584096343),(732,118211795427462),(734,68727060938822),(737,68725181423645),(740,4612194984565687156772),(741,55531042119757),(743,68725181653069),(744,6577315908),(751,9076811514592211148934),(757,55531042029576),(759,1098977826827509908),(760,77380144799408472895103136),(763,1335320),(766,7584014367),(768,995397782834733202),(774,563000536660934676),(775,1157557610485874752),(777,1868003),(779,117110136397852),(785,53332153073696),(787,139102516584605),(790,1062977070777794724),(794,8191345248066774179987),(804,14429962403),(807,1108007568621101246),(808,14429659243),(809,999917328870785158),(811,563017030409134125),(815,118761685131374),(816,1108007568552910919),(822,13429734148748914294828),(824,307042076661112988414421516332),(826,8892375604549394137252),(835,1135037413527748780),(839,7121298999746992775313),(847,16040706222),(849,9076770959651415163015),(851,53332488495121),(853,68725986533393),(857,1139528366354497600),(859,972894627769155717),(868,123155503644737),(871,60479448145951),(874,9445872506202622533789),(878,1013429225250824244),(879,7896021699202881994838),(898,4612109407376003186714),(899,68726724984891),(911,68726725247036),(912,6678387956154769383516),(913,8892375584755768672420),(916,8412674663849263308932),(918,10939760665),(920,16979877913),(921,1153060608667254972),(924,8255316038),(937,6308732987),(938,869298093987987615),(939,9335137994716478775460),(941,8265010621122144370740),(942,9076770979996205572230),(943,990910679572979859),(944,945855437886095507),(945,55531511914516),(946,1139510222534189209),(947,869296994543542434),(948,972877036053012627),(949,15053034108739421585474),(950,77380587539282836839481501),(951,8302007703608214364295),(953,3350807),(956,9297920205609078169724),(957,3186983),(959,3252519),(961,3350823),(962,6678505071188846551193),(963,14352044320389790793794),(965,1819512527466643500),(966,1842030525603495980),(967,864771401797632025),(968,3350833),(969,14499618272979467206722),(970,14794766178158820032578),(975,73753035317191154599231637),(977,99516742344728),(979,3252549),(981,14942340130748496445506),(982,9334921801041160978575),(983,14610298737421724516418),(984,80273342496875),(985,77380587354569825738973252),(986,1026900988382969956),(987,7382507579),(989,1013428126947205273),(990,684627416702812225),(991,954843394345042004),(992,1013428674152833159),(995,864771401797632064),(996,1134987379439861884),(998,963850593599782998),(1002,8265105231900637823112),(1003,657604719426961424),(1007,8265145769249046364316),(1008,9335065932723052249140),(1013,1376281),(1018,118209446748295),(1023,8117436686676624883865),(1024,684627416702812184),(1030,12751585350),(1035,262472608284849956900372332588),(1036,262471701406067351385574752296),(1039,125906229428372),(1040,1008886589873487968),(1046,436899747228819487),(1051,1031423832416821381),(1055,711649014467035166),(1061,11073847397),(1064,68726255427661),(1065,106110388969539),(1066,118761685827750),(1068,8449622214436684669076),(1070,945858736420978835),(1071,810728206269186100),(1072,9076694398458353827972),(1073,7859128224801036189853),(1074,77380587534779238151790760),(1076,999905231423922329),(1078,633901773896662832675353378978),(1080,4219216619733235869011128433573952),(1082,123314344747336099095494722),(1083,8892344073304956895284),(1090,1135011022026539060),(1091,1324113820482076678),(1093,761195758737367173),(1097,77378373745324965554774164),(1099,9003002018649834406021),(1113,9003042556542897651821),(1119,68916889154720540321357977),(1123,73752887527039391577047177),(1129,1031423831812808851),(1130,869291495843684413),(1131,118760477499525),(1132,13355565094),(1134,131953475838004),(1141,7084108205846123741208),(1147,7084238843221471821852),(1152,8255291430),(1160,1139548706582134946),(1162,981897982156111924),(1164,6308946002),(1165,563017029335351325),(1166,16510337205),(1168,8389378110),(1169,508960090381090833),(1171,9002898420463094104198),(1172,6308913214),(1175,1098994319703179412),(1176,508960090381033489),(1177,1108004270019092678),(1178,8389361724),(1179,135802303979668),(1180,8744567407048492089396),(1183,17614319690372888063741565640496234533),(1184,869299742987010207),(1185,972883633055670408),(1186,7382802502),(1188,7084252354570109820981),(1189,869283249036984350),(1190,7969682565358747648030),(1191,130298906689604),(1192,7584071718),(1193,2056286),(1195,8389509214),(1196,9076811512392851906713),(1198,60479448473670),(1199,8389509182),(1200,8302025742199402438809),(1203,725165861937610782),(1204,1139536062601142440),(1206,689132662241525788),(1207,9335137998564367016093),(1208,9445818439364976648352),(1212,9445872508951536042172),(1213,1153060608666992819),(1214,1139527816666587289),(1217,8855126288044705611828),(1218,262470492037476332793191841836),(1220,1098981675319402643),(1222,64383048409795006278344829),(1223,77380587377125211902304409),(1224,16510238783),(1226,9445872513898734166197),(1229,12752068743),(1231,135252883685548),(1234,5839003679),(1238,134153036538004),(1239,105015844151461),(1240,5838675987),(1241,1139546507558756505),(1242,815220258809487389),(1243,12752117929),(1244,6641553030194527731764),(1245,7822144650911939199040),(1246,7895931627206777421888),(1247,8892375584755768656008),(1248,725165861937872960),(1250,725163654659670032),(1251,626473226191728006767756697757),(1258,77380587521269540660576461),(1259,7584071742),(1260,16040648878),(1263,53330877685777),(1264,7969862734086948462728),(1265,14429864102),(1266,1761443),(1268,9445872482559699689625),(1269,68725986730013),(1270,8389492796),(1273,9445872482558760181905),(1275,435803256654214220941869826184),(1276,53332153090118),(1278,32039670540121858879045636),(1279,9445872513900143747260),(1280,1139514621721690274),(1281,9002970490152766570589),(1282,981897982155816976),(1283,1139531116677685405),(1286,1108019660899737748),(1287,139100368904339),(1288,139100368904325),(1289,8389492828),(1291,436895898602479645),(1292,62128917299232),(1294,1026926273861558336),(1295,563017031214440493),(1296,9445602257235269116061),(1298,55531511914578),(1299,810733705034899477),(1301,7382777943),(1303,117658348167263),(1304,1026919676791791668),(1305,563017029805252677),(1307,134153036538020),(1308,7382802519),(1312,1376309),(1314,563009333827764284),(1315,869298644079460514),(1316,122057536045215),(1317,6936790978778857381956),(1320,55531042111558),(1321,1098981675319574661),(1323,8560081976655388778629),(1325,864776896871931929),(1328,436900846605959197),(1330,7121298999746992791697),(1332,1108019661638115476),(1335,77380587593326032837787810),(1338,117108659953811),(1339,562996688168853533),(1340,9297861642867715055701),(1341,519992851986659190216787656851),(1344,73752887527039391577047172),(1346,72845455265533977341075592),(1348,604181237950323938583386914886),(1349,563017031214342189),(1351,9002984003701568995476),(1352,75566940623001156840734867),(1353,67076048298015),(1354,55531042127892),(1356,113260906135695),(1357,103366240837765),(1358,5838725145),(1360,9076770979996205637767),(1361,1031423831812767891),(1362,810733703222796349),(1363,562996688168656916),(1364,9335151509363181977757),(1366,12953370783),(1367,8188207198),(1368,8389533790),(1369,105565935476894),(1371,9335137974922786513058),(1372,118761685827731),(1373,55531041751060),(1374,9003096601389706879145),(1377,8412580035474758303764),(1378,9445872506201683009693),(1380,7382802470),(1381,9003038032051945513128),(1382,77379554359460933263442077),(1383,135253286338695),(1385,4095582550115855319084),(1386,68725181480989),(1387,8389402711),(1388,9445818439364506828960),(1389,950352440980553860),(1390,563003285440069692),(1392,116561924366485),(1394,7584129062),(1395,815220258809544789),(1396,11208007750),(1398,125906229338245),(1399,9445818439363231744157),(1402,12751478871),(1403,968391028141875336),(1405,50033617788953),(1406,77380144857966263972503728),(1407,122060287959206),(1408,6644547646),(1409,2015395),(1410,118757994471557),(1411,77380587633871624093409445),(1412,62126970511368),(1413,954849988797194324),(1417,62128916783121),(1418,77380587354613805667205188),(1419,9445818439364976591008),(1420,6308945942),(1422,14832083004),(1423,68725315715103),(1425,73752592523232903128834084),(1427,103366240018453),(1429,5829855743160894341144),(1430,6308945958),(1433,16510263471),(1434,131955623321684),(1435,124807187701924),(1438,8412417927879613653052),(1439,968391031027835033),(1443,9335137974920974377105),(1444,1085493417432424617),(1446,1013428676367425684),(1448,794711),(1450,14966841469),(1451,9445818464107209556049),(1458,9445818464103182475345),(1459,981897982155882520),(1462,1139516821281816738),(1463,1859774),(1464,761196308493181061),(1466,12953313319),(1470,9261364533069014925476),(1472,1135032458745126981),(1473,125355601207437),(1475,77380144799411771899838671),(1476,77380587377115861690359832),(1478,972883633055670420),(1479,9003002017000365129797),(1481,564567155771003225575670390932),(1482,454914145603788825),(1483,62128917086216),(1484,117110136324243),(1487,54432000286740),(1489,869296994543485073),(1490,869298093987987519),(1491,6510305342),(1492,64079746868077093224218708),(1495,968373436022988947),(1496,968373436358566035),(1497,490942942623146004),(1498,118210453479583),(1499,999917878961823879),(1500,53332421550148),(1501,62128715882575),(1502,1026918033095172228),(1503,53332421550112),(1506,116561118134325),(1509,50583642497050),(1510,7584129094),(1511,6308716575),(1512,1324083581899038729),(1513,68727060865109),(1514,125358352932996),(1515,16912310332),(1516,68727060865084),(1517,307042983687519092713074475045),(1519,68725651234845),(1520,68727060865116),(1521,118761685328007),(1525,12886376473),(1526,262473817100029646078455365636),(1528,869298644079050780),(1529,139101174407316),(1530,7248584772),(1532,139101174407332),(1533,1008928926910234782),(1534,9335065917328211706009),(1535,876638),(1537,16912310364),(1538,134702322122836),(1543,108312969494662),(1546,53332488224799),(1548,68725986803743),(1549,14429962421),(1550,76170185763930494244798588),(1553,626464157218677831915835392145),(1554,17614238568165740544017971682778382365),(1558,12684599388),(1561,7382483003),(1562,5111771402567281864138860839272596),(1565,954862087519248519),(1566,2271899778577775274351287710793772),(1567,2271899778577775274351287710793789),(1568,981902380337037398),(1570,8265100695865148883040),(1571,122060287959250),(1572,50583642480708),(1573,6577184815),(1576,117110941851805),(1578,73752887684684622807072900),(1581,1134993975838253151),(1582,563017029335531597),(1584,14942340134597927993410),(1585,14610298741271156064322),(1588,1085473625552068770),(1590,954842292349993041),(1591,66800973678358627643179140),(1592,9445602263833278390417),(1594,959366236432547868),(1596,72845455265533977341075596),(1597,117110136447109),(1598,53198639737299335484866695),(1599,562996688168656921),(1600,68726255534157),(1602,130307430326404),(1603,8301994206003069091976),(1604,6577332303),(1605,116561924366473),(1606,1324097326197047335),(1610,563017030878896181),(1611,139100368904345),(1612,14757530380152145592326),(1613,53332622442513),(1616,925790),(1617,436900846606229533),(1620,67102983767833649421090950),(1621,68727060865072),(1622,104465282957446),(1625,309518561091926601535249137708),(1626,563017029805056045),(1627,121502545199136),(1629,77380144799411771630887057),(1630,1108004270019068111),(1631,11275534389),(1632,8389533783),(1633,1139543209829220512),(1635,62127776063527),(1637,62128917037087),(1638,62128917061663),(1639,62870636653085369849487496),(1640,16510337211),(1641,74357203029548196576247966),(1642,58337681405932862709162129),(1643,508960090515300369),(1645,9335137974920974426265),(1646,761195758468890769),(1648,14161526950),(1649,1013428673951506580),(1651,999917878962151559),(1655,58337607564905675761115289),(1656,88517196365916),(1659,53332622434321),(1660,138003609223383),(1662,8265105231901107626132),(1665,1013431976379072665),(1667,2515298598550835422096582739853378),(1671,563017029805154349),(1677,16510140563),(1678,9076811512942943166601),(1679,14966907047),(1680,14497276094),(1685,16510509246),(1686,999917878961578119),(1689,9445746381771072995481),(1691,1013432526134894726),(1692,9076667376861260857506),(1694,1031430430090764457),(1703,8265105231901107626120),(1708,6509813777),(1711,7969754636150751002757),(1714,1134986279256858705),(1715,131951059804241),(1719,7121258459652959781012),(1722,32038674249289998237229062),(1723,62129789739056),(1725,1008926177124515936),(1726,8264843975289668804668),(1727,9335047910074916995096),(1729,122060287959187),(1730,5192923329947888899567644306800796),(1732,1728702),(1733,2150173130585465956269840052797468),(1736,67077793480783),(1738,8264992611121748508757),(1741,720662262310830213),(1743,1843368),(1744,972894628239057043),(1746,869283245211238424),(1747,972894629648400537),(1748,869283249036984348),(1749,8892344059559182352544),(1752,436895898468089885),(1754,6778552356),(1756,1108020213407473862),(1759,8389533758),(1760,62129789599789),(1761,436899746758762513),(1763,869299194304921649),(1765,563017031214809165),(1767,68726255476821),(1770,563012082606833700),(1772,7584014398),(1774,55531914371117),(1777,8264848494286016135264),(1778,1085469776657326242),(1780,68726725238869),(1782,1013427024885391508),(1783,1108007568553853094),(1786,116004651442196),(1788,132506789388513),(1789,815220258809585749),(1798,68726724976693),(1800,1819512527936544812),(1802,1013398437112578076),(1803,125906699329705),(1804,105014904504479),(1808,6678405983748827086872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690981 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbc6b281cd0c45 0x22041348af489cf 0x1f24602830d118e 0x50c273806f00ea) (w 0x121c482800109a2 0x132a243c831097e 0x230a268c8c3097e 0x2e3c21e44e78996)) (q (w 0x26243b08d65030a 0x139c3bc807b09be 0x61602e86fb09a2 0x1d603a806f0f91) (w 0x134626e856f12c1 0x103467184bf1501 0x216410484fb11f6 0x1bec084857b04f6))) (q (q (w 0x12fc6cf440d8a4a 0x23ec292810919c6 0x241226ec9050412 0x16fc62344f19b3e) (w 0x23ec26d84bf11f6 0x13742bf84f1097e 0x1494268840d053a 0x10ca14ec109120a)) (q (w 0x1bec3af81370312 0x1f429b8d2c8313 0x2cfc26d8031186a 0x7c424388fb0412) (w 0xa742e986fb03f6 0x103608481491b4e 0x42415387790291 0x316c6b285e2854f)))) (q (q (q (w 0x524206818900ea 0xa740848881054e 0x5220c4cda70372 0x79414e8109030a) (w 0x9fa0c2cda70312 0x136c153cc350a6e 0x76c0c288fb0412 0x1bec0848da70312)) (q (w 0x23ea0c2c29d0ba6 0x61414e852116a2 0x41407a8860830b 0x7bc0c941898612) (w 0x20c42a38d650202 0x23bc65185e10bc6 0xa2c1ad8355030a 0x1bfc19a8b331566))) (q (q (w 0x447d88810612 0x70c0cb818511de 0x24ba0c9c5a91186 0x15040b5429d8dae) (w 0x5ec3688517034a 0xc343b0832906ae 0x447d81490ef2 0xa74191818511de)) (q (w 0x5343b48778834b 0x234c24a414d834a 0x17403d87791aca 0x6960a1818511de) (w 0x79414ecc5b14c1 0x6e40c288ef17e2 0x35946d88830881b 0x10ce0dc8cdd03b6))))) (q (q (q (q (w 0x10cc427840d0325 0xc8c0d2818511de 0x5342918905081b 0x614477800111f6) (w 0xe741e48c1a829b 0x447d835702f6 0x213a0bdc18511de 0x24dc4cf81930866)) (q (w 0x1d84186822102f6 0x53411387c909c6 0x614477800111f6 0x964054417b834a) (w 0x5ec48285230292 0x23ec0a682270f92 0x5360c288ef0002 0x64c10d81f114f1))) (q (q (w 0x864114884f121a 0x24140a1840d0866 0x53403981490a46 0x614477800111f6) (w 0x78c0c9884e829b 0x6e42f28d6503f6 0x20c40c288ef0ab2 0x27f20bdc14d0202)) (q (w 0xfec20089290b6e 0x244c1d384f309de 0x614477804101ba 0x3d43e4876f109e) (w 0x230c0a6813d020a 0x64e0bd890503fe 0xe9c26781d31251 0x6c43208916834b)))) (q (q (q (w 0x14545db841b04de 0x243411480b90b32 0x237c1d381a5152a 0x1de400088fb01ba) (w 0x1f243b7884f0372 0x230c09e810501ea 0x24140fe87ef03fe 0x64c2a8856302f6)) (q (w 0x23bc0a681011062 0x13541b040b9830a 0x13cc0e2817b89a6 0x148c4828559097a) (w 0x1f2402080b90296 0x41407a88310ef2 0x244c0a680dd0202 0x614477800111f6))) (q (q (w 0x13cc0bd84ee8173 0xc8c1178940829b 0x316c4618bf1036a 0x2e040eb81cd0b32) (w 0x35944ef85e50bba 0x50c03a804f0fde 0x244c0e2814d01ba 0x4c05c88991102)) (q (w 0x13c40c288ef0082 0x156448240758172 0x52c08085231062 0x23bc00088fb0286) (w 0xc244f1417b830a 0x1d40bd80510327 0x614477800111f6 0x1b1438581d880eb)))))) (q (q (q (q (q (w 0x14742cc873f0e82 0x17ac21e841b094a 0x24144868b811772 0x148c02e86d70df2) (w 0x51c0a183e70742 0x1d425386ff123a 0x447d88df1226 0x139a03ac18511de)) (q (w 0xa7441840b98172 0x7fc0f281f1120a 0x23bc03a81b90172 0x11844fe4075830a) (w 0x2e61ff84f3152a 0x5ee2a785610969 0x131a0c2c22d114d 0x27b20d2c5e10376))) (q (q (w 0x131a0e9c66b1bba 0x2f2c2f0893502e6 0x7520b9c5a10a96 0x12943d7877f068e) (w 0x143c26b8135013e 0x227445485a11232 0x22ba09ac4210ff6 0x8f428285110ae6)) (q (w 0x1b2c21081d58c7a 0x2a4c3ca8c9883b3 0x1b1c21080df0d2a 0x24520fec4d909ae) (w 0x144214ec45719ce 0x163a1b0c8af0056 0x37a21cec4410896 0x10063e2843f0cda)))) (q (q (q (w 0x102e2cc85c10815 0x2bc37f85230c9d 0x10361df81971566 0x7cc06e8aa71035) (w 0x2b6c03c8b050292 0x133c6c188570996 0x10ce37f85230a2e 0x18c4141826505f9)) (q (w 0x24e44ff86bf0c52 0x13b451283f91462 0x7cc2a387e10926 0x53c05a8cbb0c06) (w 0x133c3748433115e 0x145c43b86e50dae 0x1a841df852308ae 0x2bc20685d30dfe))) (q (q (w 0x53c12b80d684cb 0x174c350840b115e 0x99405785bf0b32 0x53e24f85e281af) (w 0x23442f824704bd 0x13240a180cb01e6 0x132c06282f900f6 0x206c3ed849d015e)) (q (w 0x70c5308cf70bc6 0x22942d480d7114a 0x229204dc09b01ae 0x333420d85991a06) (w 0x2bc1d381b113ae 0x13a404d88ad0232 0x6c41d081ac8137 0x17043dd841b11ba))))) (q (q (q (q (w 0x31637f86a10a46 0x35e35088dd1019 0x6b637f8d2b06a1 0xb4212bc5991941) (w 0x7dc1468d77091e 0xb6c1d08e19174e 0x22744548857035a 0x13a408c80c5114a)) (q (w 0x20e435088dd0f6e 0x35a062c2570136 0x31420d81b10742 0x10dc3a78b64818b) (w 0x229c51883a5046e 0xfbc07540d7914a 0x379406b86411692 0x13a442b83b91c32))) (q (q (w 0x35e1bc89d90836 0x1b6411e84790309 0x106c06b83350662 0x13a408c86ff10ae) (w 0x28c427640d786f2 0x386440d8abd0ab2 0x138c56d83351116 0x1b5c37684cf0dd2)) (q (w 0x1bfc42b80d706a2 0x132c45284e90232 0x22b404d8839077e 0x22cc45340d7818a) (w 0x2894509802f0062 0xa7442f80ff028a 0x1ba426786d70b06 0x79c302854712b2)))) (q (q (q (w 0x2c1442f40eb8a46 0x1d0c45780eb016e 0x79c05a8d8310ee 0x20e406b852308ae) (w 0x1bfc06288ad0136 0x326a05ac4e90232 0xbe426540b783ae 0x6ac03d8cac81af)) (q (w 0x12ec06b80c70196 0x1f6c260808f18f2 0x328c40d81db016e 0x16642e082c7114a) (w 0x20e42748119016a 0x2bc06288ad0136 0x2fc25c80ba8137 0x22842bf81e10c12))) (q (q (w 0xc041d18dd8815f 0x22740578aa505d2 0xac28888af1146 0x166455740af9142) (w 0x22b44578703015e 0x228401585110e9a 0x237410740af877e 0x2bc28d8838816b)) (q (w 0x22bc45180b5114a 0x2be450802b0a22 0x1cf41d084211019 0x144445787031146) (w 0x2d604d88a10056 0x2f4205bc1d91231 0x10ec3ed82d900d2 0x181424e84c30046))))))) (q (q (q (q (q (q (w 0x2fac3fd86dd03ce 0x24d43c087a50a8e 0x16ac10187ab0f0e 0x108406f80b70b32) (w 0x20e41df889d1152 0x228c28888af0a36 0x1a5c04d88a10056 0x26c05780b50d2a)) (q (w 0x27e402481fc815f 0xd142108b19165a 0x228c2d088a9113a 0x22840158511115e) (w 0x228c2d089570136 0x22840158511115e 0x2bc452409b8136 0x1364096409b8136))) (q (q (w 0x2cb448c87730092 0x12625285d9087e 0x156c2ee845b0e31 0x144456b88ae815f) (w 0x22a40d240b58a0a 0x228c01588a10aae 0x2de2d4809b016a 0x215c5a38ca11159)) (q (w 0x22b205dc09b1136 0x1fec0df8a191986 0x2dc45785a90176 0x226c42b8d590fb6) (w 0x6e460a40b78136 0x7d440d8559016e 0x228c01588a1016e 0x1f6c04d889b016a)))) (q (q (q (w 0x156445040b79ab2 0x12bc28985e50056 0x7a40ef87db1036 0x20e404d889b0372) (w 0x1d141b340bb816e 0x23746e38d76817f 0x22bc06a80bf115a 0x58c45081570aae)) (q (w 0x20e41da88570056 0x2ec04d889b016e 0x2d445140bf9036 0x22bc10588ac816b) (w 0x166416385571432 0x2d401580bf1142 0x20e404d889b1036 0xd8445040bf816e))) (q (q (w 0x2fe05f85590abe 0x29404e842f0359 0x1f6c2d088a3036a 0x17842f28599095e) (w 0x2dc41c83b5017e 0x27605d809b1136 0x147402a80fb0495 0x1bfc6c483311492)) (q (w 0x26c44d83b5036a 0x206c10588ae817f 0x330c44283da818b 0x12b43ed88ad05f6) (w 0x2fc2cc85dd095e 0x2dc41c83b510ae 0x35605d809b1136 0x135c024812f0269))))) (q (q (q (q (w 0x177448c8b19013e 0x27405b889d1152 0x228c2d080d51146 0x175c650404981aa) (w 0x31204ec09d0092 0x228416385590aae 0x26c44d802b017e 0x12404e88ad016a)) (q (w 0x12605d80b71072 0x16d448c86cb03a9 0x27637f88a30842 0x26c44d8df903d9) (w 0x12445286ff1146 0x226c32281ec813f 0x229437f88a30136 0x20e204fc09f0092))) (q (q (w 0x226c04f838f013a 0x27602488a50136 0x1a541d480650341 0xae46408b1f03a6) (w 0x229c16c86111456 0x227445486410842 0x20e4000803f115e 0x226c02488a5071e)) (q (w 0x26c44d81ed0136 0x22946cf8049114a 0x3640ac40658092 0x51c0a58b0510be) (w 0x26c29189b906b2 0x1e34200409f914a 0xd8c32d8584816b 0x206c2b2871d0e32)))) (q (q (q (w 0x215c6cf82f7083a 0xfc45787030e92 0x26c44d8049114a 0x194451802b1142) (w 0x1fec5ca88a6816f 0x27405b809f0c82 0x3c440d85651b3e 0x229401f88af10ae)) (q (w 0x228404d889b0092 0x19603288a30056 0x108441c8b750c7d 0xac46e88a304ea) (w 0xae04d889b00ca 0x228c21088dd0b79 0x22bc01587fb00b6 0x226c02488a5007e))) (q (q (w 0xae03288ad0136 0x46437f8049013d 0x19446e405b8056 0x18c41158646813b) (w 0x16f4457409f8c52 0x226c02488a5007e 0x27403288ad0136 0x26c44d80490012)) (q (w 0xac4508065115a 0x198454a400980b6 0xa44056402b94a2 0x353a024c6a50d52) (w 0x1f9467e80f5023a 0x6e40e481cd100a 0x20942ac84e90bc2 0x2b2c634405b91e2)))))) (q (q (q (q (q (w 0x2ff4094806585a6 0x26e0ff86f50716 0xbdc1c586f500c9 0x7945178cf080cb) (w 0x19404d88f107ca 0x27643587450716 0x272056c97910c9 0xe2c3a280ad0a8e)) (q (w 0x91453088e2813b 0x6e40f28a2f013a 0x23c44f483e5104a 0xe2c3a2809b00ca) (w 0x291c004409b90d6 0x2de69e8008813b 0x28ca05dc38b0011 0x12dc62040bf88ba))) (q (q (w 0x17c4303860b0ade 0x114c09b8c1c818b 0x35644086fb148e 0xc240cf804b0661) (w 0x35e00f88810df6 0x35c121824701a9 0xd1c44c40d5803e 0xc8a06bc0751022)) (q (w 0xedc4a08a47045e 0x3ae2ac88ee81b3 0x15d207dc74313a9 0x7c21a41198dae) (w 0x4a639c8aae823b 0x592096c309043d 0xf9209aca8101ea 0x13ba0a2c38b00ca)))) (q (q (q (w 0x447641578aae 0x249c5474159803e 0x56448b41638df6 0x616237868682b3) (w 0x68641280011045 0xcc20d2cad90011 0xe3c6cf41ab80a2 0x6c61ba860c835b)) (q (w 0x2bc23281990535 0x16a449087530bc2 0x155c50982970e06 0x6d670689848333) (w 0x220eacc510011 0x37d428b41d990da 0x71c1c580ac83c3 0x16840ae40ad8e8a))) (q (q (w 0xea41d58984838f 0x11f406a80d683d3 0x1d440840d591f6 0x5cc057846481af) (w 0x1c0c49a837706d2 0x235449a40af8abe 0x157c41141739242 0x104c47841ed8aae)) (q (w 0x47608e88f283eb 0xeb20fec55b1965 0x42101c2770f3a 0x19742e4420b881e) (w 0x87e300818e841f 0x95e411810b1751 0x6d2124c249031d 0xffc52241b59516))))) (q (q (q (q (w 0x58c004425f8cba 0x6c00b840282c7 0x37541b18b2684cb 0x1b61ff825f00da) (w 0x97e2bc858d04c9 0x2213bc2f518e1 0xda456942838712 0xa7652980088537)) (q (w 0x6662ab81991269 0xae61f18ab707bd 0x22087c10f0011 0xc3400441018202) (w 0xb463698b7c858f 0xb4e34982b30d51 0x201a04cc7450131 0x367c47888e504fe))) (q (q (w 0x15940bb42db849a 0x886110800882ef 0x22174c3250011 0xce400442fd8652) (w 0xc3648e80088603 0x22192c3270011 0xe1c004432786f6 0x42608480088653)) (q (w 0x22195c32b0011 0xc5408943238646 0x42e08580088227 0x2208dc3150235) (w 0x3d400440f981f2 0x3f607e800881eb 0x22082c1050011 0x1bd400441118222)))) (q (q (q (w 0xd8618a86fc8673 0x221b3c6fb0011 0x89c00443798df2 0xc261848008844f) (w 0x22185c30b0011 0x8bc00442298452 0x8ce1198008845f 0x2211dc3150475)) (q (w 0xe54004437b872e 0xe264f08008870f 0x221c5ca370011 0x28440044395941a) (w 0xe061c08008872f 0x221d1ca9b0011 0x2c5400443a5967e 0xeb62f78008874f))) (q (q (w 0x221dbca010011 0x2ccc00443b994d2 0x100e59b80088803 0x221cfc315073d) (w 0xcb4004440b9762 0x10365258008865b 0x22207caa30011 0x30140044413918e)) (q (w 0x10d660d80088867 0x22229cbf30011 0x26b4004445b97f2 0x1196266800888bb) (w 0x22237cbb50011 0x31d4004447990c6 0x123e5c98008890f 0x221c9c3930011)))))))) (q (q (q (q (q (q (q (w 0x224c0044493924e 0x12964ca8008892b 0x22253c9610011 0x20dc00444b7975e) (w 0x12ee4be80088973 0x22103c2070011 0x1ffc00444bd931a 0x13063b08008897f)) (q (w 0x22261cb990011 0x207c00443198632 0x8261048008898f 0x22264c9370011) (w 0x1da40044245848a 0x133657380088997 0x45a268c3151875 0x31ec0044117862a))) (q (q (w 0x1366394800889ab 0x2226ecaed0011 0x244400444e79bf6 0x13c664b800889db) (w 0x2227dc8bf0011 0xf9c00445078e42 0xb0e161800887cf 0x22284c315144d)) (q (w 0x35bc004450f9c42 0x144e70b80088a23 0x2228dcdab0011 0xd3c004405f80be) (w 0xc161828008869f 0x2229cc7850011 0xaf400445418eca 0x150e3138008857b)))) (q (q (q (w 0x222a7c9b30011 0x25a40044561941e 0xc7e18f80088ad3 0x221cdc3150735) (w 0xfa4004419f833e 0x15ae537800887d3 0x22040c3150101 0x1264004431586de)) (q (w 0x108e211800886df 0x22106c20d0011 0x185c00444998a8a 0xb9617280088a8b) (w 0x222b7c7a30011 0x4dc00443038606 0x9a61348008826f 0x220cdc19b0011))) (q (q (w 0x64c00444f789ee 0x1d603a80088327 0x220c4c1890011 0x4b40044573936a) (w 0x16e02d8008825b 0x2206bc0d70011 0x26c0044145828a 0x15d636f80088137)) (q (w 0x2206ac0d50011 0x36400441198232 0x4d609a800881b3 0x2212bc2570011) (w 0x2b4004406580ca 0x260368008815b 0x24a403583d9127d 0x1a4c348873f0d8a))))) (q (q (q (q (w 0x30b4289406d8e82 0xf6426688f287b3 0x6842b28d9f0246 0x11f447181ff03f2) (w 0x2f844794577807e 0x23ca1ecc8f907b2 0x68414185130012 0x146c47c83d90aca)) (q (w 0xfc23e88e310d6 0x6d2004cd9f0aee 0x19746c88de905e2 0x3b430641b58e06) (w 0x2c5c0d083630aca 0x6d447c874901e2 0x232443588f510a2 0x15dc01f847d11c6))) (q (q (w 0xaa61548d9e87b3 0x6841be80f301c1 0x8f431d86cb14ee 0xe844cd83310f9a) (w 0x21ac190868b1b7e 0x367c2bb803f08fa 0x38647180090246 0x68406e85650361)) (q (w 0x367c03c8b710286 0x16dc2d781e88343 0x15dc0d080e08363 0x2401f847d0246) (w 0x190415440e191c6 0xf6447980e111f2 0x48c6cf857710d6 0x21440da40098012)))) (q (q (q (w 0x2484241853e81c3 0x10ea0d0c7030e7a 0x14fa0dac4770852 0x159430641e98a66) (w 0xf8c5aa80c48553 0x48c17b81ff0a4a 0x23ec3a480091b3e 0x272062c8f9007e)) (q (w 0x67c02584850642 0x7fc4028347111a 0x3141b383090a36 0x23e43a4800910d6) (w 0x48e365863a818b 0x52c07b81311b3d 0x23c40048525028e 0x2102098c3bf137a))) (q (q (w 0x5aa0cfc01f0002 0x149467143218a7a 0x10a6066812487b3 0x246a242ccd10515) (w 0x9a4186453386ea 0x88402583da8a7b 0x15e60ff851a8aef 0x6522bec1bb1829)) (q (w 0x87e13e838d043e 0xe3607f80f30885 0x23c215cc7450571 0x15fe27485570012) (w 0x160e08486f708b9 0x157c47889bd1bd9 0x20941b18109126a 0x160c05d88fb0506)))))) (q (q (q (q (q (w 0x32541844583916e 0x1c0c564823d066e 0xc922c2c65d0d16 0x160a1bdc37b0202) (w 0x1bc6a74583800e 0x160c0048cfd0aea 0x1be00388b703f6 0x1c0c5098c3f0e39)) (q (w 0x12ac47c809b11f6 0x16942cd85e50966 0x209402d8559039a 0xb0c47888c911ea) (w 0x2447186150612 0x1f942c18007116e 0xcf44a6406f80de 0xa4e3f582928957))) (q (q (w 0x11722c1c0fd05f9 0x9a4198458986c6 0x1a34213895c8b1f 0xed4532459d8b3e) (w 0x11e02383988b47 0x35d22d3c5a9179d 0x12b428645bb809a 0x16f625686a48a1b)) (q (w 0x1a2c1698cc71201 0xacc158890085a7 0x1bfc271851c8563 0xdc23482488567) (w 0x72c0a642498b26 0xcae06e832a8397 0x1c04362894f0e69 0xce405d83248b27)))) (q (q (q (w 0xc8a2e4c2c70b8b 0x1ecc1d345e7844e 0x129a1d3c3ff081a 0x2a42253c1090232) (w 0x184c110880109da 0xedc289838b053a 0xc243fa87f70672 0xaa2276c6ff0802)) (q (w 0x143c40185eb86e2 0x1fd41dc80dd0336 0x13b440886ff0612 0x17b63fe8293067a) (w 0xcf406e85eb0a1d 0xe042b987f08bdf 0xa2c11083230be3 0x20242f784c106b6))) (q (q (w 0x17b41b383791006 0xcd43fa87f709c6 0x204437f84010612 0x1ff4149833d09da) (w 0x17b63fb85f08983 0xc8c2f7c5730a1d 0x17b611388090bda 0xc6432080d114ad)) (q (w 0x89c40185ed0a26 0x2044260880109aa 0x1fd419a840109da 0xc2414987f70dfe) (w 0x200a260c7fd067a 0x17c626a85ed8002 0x91c13680d10661 0x190400088030336))))) (q (q (q (q (w 0x1fdc28983190452 0x1e0444345f3867a 0x37c2a985b10f56 0xe8421089351242) (w 0x10412387f10662 0x202c001819b021e 0x7c40888090686 0xa4c2f980011006)) (q (w 0x1ff42608805067a 0x3864595410f86c6 0x20443fb85f38742 0xd9c18483ad003e) (w 0x1ff419e80011006 0x20041ab84c28bf3 0xcc44db82470516 0x1fdc08783ad0bf2))) (q (q (w 0x440183670be2 0x130440283090526 0xcc2087c7fd067a 0x8840cd82470be6) (w 0x2044087838b064a 0x4401801f06ce 0xa4c3fb84c1100a 0x43e3fe833d0612)) (q (w 0x1c05487f51001 0x1fdc1db801f0486 0xd5e19e84d50612 0x1c27685eb1021) (w 0xcf4149850f0002 0x130606e88030ffa 0x202427685851021 0x1bfc3fa84c10632)))) (q (q (q (w 0xa4c4018001000e 0xcf4087880f0612 0x83c40844c18ffa 0x20241b183570432) (w 0xc2418c832505fa 0x13041b3810f101e 0xd5e14987fd067a 0x1eac50f8e111b7d)) (q (w 0x32846e585ab0b62 0x2044261c68b0e06 0x66c3fa8805003e 0x43c40784c106ae) (w 0xc149833d0612 0x8a149c7fd1016 0x16c424043578f4e 0x10fa240c4770d2a))) (q (q (w 0x15340698c61029e 0x203a069c78b0f1a 0x1fdc1d8814f846a 0x16a40dd8cb70de2) (w 0x652260c03f100e 0xf4437182a1006e 0x19fc37887330e6a 0xab4112824a8543)) (q (w 0x5bc0c180130152 0x1f3c0e089228027 0x203c009818f011a 0x201c1e783d10e8a) (w 0x1bc455487f3007e 0xa5415085470cfe 0xebc02583b316da 0xb42009c7f7076a))))))) (q (q (q (q (q (q (w 0x24e1518093082a 0x125c4eb86bf101d 0x8c4430851d0916 0x24c10f83cd055a) (w 0x201c2d483a1053e 0x35fc2c687f3007e 0xed414a86ff0542 0x4c39786e70dca)) (q (w 0x2db4378804b0cfe 0xaaa049c3b30fee 0x5f400683e5082a 0x4c36a809302de) (w 0xebc55482a10b1a 0x1bc41da83b316da 0x363fb804b0cfe 0x200c00682ff0fe1))) (q (q (w 0x1fcc01f88070b52 0x7043e7400d876a 0x203c0ca808d1432 0x162c56283b107a2) (w 0x2db400684c10fe2 0xfc40385a90766 0x19fc37883b50fe6 0x1cfa006c7f70096)) (q (w 0x89465f40138e02 0x4c39a818d055a 0xecc5b683a1079e 0x1fcc01f88070b52) (w 0x19fc3788269076a 0x4e00687f70096 0x61c1f28ae10555 0x2b1436a876d062e)))) (q (q (q (w 0xecc5b683af0026 0x1fdc025867f0de2 0x32f44024013801a 0x161c27a8b670102) (w 0x1ccc36d86e50e1a 0x45c33f86f10e5e 0x2043a2814e8103 0x9a400680130fe2)) (q (w 0x2db41da87f30096 0xfc40383b30fee 0x162c11a87f0801b 0xff42c94013901e) (w 0x7dc39f85dd019e 0x4c2568235174e 0x202c00184e90de6 0x4e40785a90e26))) (q (q (w 0x1ac036821908b5 0x200c035c5a7174e 0xc3a2880f0026 0x1fdc5b683a11016) (w 0xfc40385a90766 0x3440483b50fe6 0xc035880e80db 0x201c40485a91016)) (q (w 0x2e242f0406b807e 0x16a403580990a8e 0x1ae401803f100e 0x16a40098cb70131) (w 0x2e24404803f100e 0x1b4035803f100e 0xecc1d08b6d001a 0xed43f987f70096))))) (q (q (q (q (w 0x9ec44b8112801b 0xf1436c83090622 0x2d9c2bd8d9f083a 0x1bfc3fb8457197a) (w 0x2012009c51f09b6 0x1fcc1d08013163e 0x4e0068811076a 0x1fcc0098c19100d)) (q (w 0x3440883a1076a 0x1ae6df880e8027 0xe8460c88070e92 0x1fcc00688110026) (w 0xe8460c4013876a 0x20441da87f300db 0x19045204081801a 0x19dc4af86890d76))) (q (q (w 0x9a4408874918d2 0xebc3fb804b001a 0x1ac04088070742 0x1ae1d0800d1022) (w 0x3c43f885330ae5 0x382040c8030fee 0x1442049c80b0006 0x1fdc11087f50bde)) (q (w 0x203c0498d9f0612 0x1c0c00088050102 0x201a040c8091006 0x200c03580810332) (w 0x1fcc00688110026 0xc1d983b50096 0x4e149800d8fee 0x11fa035c51300fd)))) (q (q (q (w 0x11a021c36d0086 0x8621e84370042 0x11e0f680eb1061 0x370a040c2490329) (w 0x82c33a40938966 0x7fc6af40e18022 0x43f240eb8a46 0x112c2c841138fc6)) (q (w 0x139c47941178882 0x162449a414f80de 0x53c471810906ce 0x157c27d882482df) (w 0x238c122806f0a8e 0x53e0b785d3029e 0x5be47c82351085 0x26e0a788fb0136))) (q (q (w 0x26c0bec4f11049 0x86a04dc14f11f6 0x238c27d82190a8e 0x150c08083050a82) (w 0x23ec03788f310d6 0x238a04dc09b029e 0x174c04d805b0976 0x23ea04dc14f11f6)) (q (w 0x238a0c1c14f0976 0x1bc47981830936 0x101c20641838432 0x238c020855917da) (w 0xc8c06e81090aea 0x1bc47988f50306 0x16940a788fb0176 0x53c47d817d0136)))))) (q (q (q (q (q (w 0x14dc16d409b8262 0x321c1c480bb0b2a 0x315400581b70926 0x4241b384e9025e) (w 0xe9423484db0a42 0x12da0a7c09b0412 0xfc414183270642 0x8241b384990926)) (q (w 0x4242908b8d074a 0x132405d859482fb 0x14c69689330a6e 0x51c0a4828903fe) (w 0xe9423485210212 0x91403f41838412 0x6dc2088c87029e 0x148426d818302fa))) (q (q (w 0x26c1b38109074a 0x5f6139807e829f 0xc1a0c3c10508a5 0x23f426685730a8e) (w 0x4bc19185e70466 0x35f20c6c105077e 0x6340dbc3630506 0x53c472818700ea)) (q (w 0x61c0758d9e830f 0x72075c09b020a 0x17c1b1818795aa 0x17e0b2874912e2) (w 0x61e1b18283030d 0xfc03a805f1b3d 0x148c0ff84cb0f7e 0x6363a2832c80bf)))) (q (q (q (w 0xde41618d950649 0x82e141832283ef 0x15cc6da88270432 0x1d40fb88fd07fe) (w 0x3d4163886f031a 0x3d416385c50e96 0x3d425b88e5092a 0x53c075805f1042)) (q (w 0x171403a81b70136 0x239441080f5058e 0x53c04d80eb00be 0x7de1e48434836f) (w 0xde410fc57311f9 0x6dc6d481f7064a 0xb1c2e2807511ca 0x3ac02f882101ea))) (q (q (w 0x261202fc09b029e 0xda41bb85b70b5e 0x24d44ab8dcb05a6 0x1a2c38185650962) (w 0x6de134843481d7 0x23fc097800301d5 0x36a40fd87e71296 0xaec62e80b481d7)) (q (w 0x255c490836906ee 0x1c0c2b284cd126a 0x14640f584cf08ea 0x239447f812f0006) (w 0x3ac37f85150b32 0x2d647281e51b52 0x2d605a80590325 0x25e44ff8bfb19f1))))) (q (q (q (q (w 0x3ac1d388fc81d7 0x1f7c25240eb8856 0x68e28a81a307c2 0x2ec472874501d6) (w 0x1fc114836e81d7 0x294421d88fd00d2 0x5420d805300b2 0xf4421a40598962)) (q (w 0x3ac48180590346 0x270405a807511ca 0x7ec3f381e5077e 0x1660a7809b00be) (w 0x543ad8269043d 0x36a402f814f11ca 0x26c21a8059027a 0xde410f807480b3))) (q (q (w 0x8a403f40b58672 0x2d605a838a81d7 0x209c05a82191575 0x23f40a180dd0202) (w 0x540c9826900a2 0x17c02c843511ca 0x1d202cc09b029e 0xd8c05d82831afa)) (q (w 0x1660a788e500b2 0x2d63a482e707c9 0x1640ff85230f81 0x82a02cc09b00be) (w 0xb1c17e405f8202 0xecc125414f81ea 0x64a0f5c193086a 0x7ae04d81eb00a2)))) (q (q (q (w 0x13cc286876308bd 0x32243d582970f86 0x1b1c36584d30e32 0xc30684ef0b9e) (w 0x300c2cc85dd01ba 0xbec0b941f78e26 0x73425687e311da 0x17740dc81f712da)) (q (w 0x4240f6812f0bc2 0x7de2cc80590202 0x62428e84cf02ad 0x55e00a80dd0dfe) (w 0x11bc105c199107d 0x3d4082812f0006 0x55e02c809b02ae 0x25b4237857d1081))) (q (q (w 0x4240f681f702ae 0x55e02c809b0202 0x11bc21a806d1081 0x136c1c482a683ef) (w 0x7dc1b382090a42 0x1792104c7130ba6 0x87e0dc81fb18da 0x8c66b381fb0285)) (q (w 0x211a124c1e50285 0x10d4134819909ce 0x55c104824913ca 0x26c097800303d6) (w 0xf440d1415780b2 0x11740c48435027a 0x1bfc22383390176 0x156455d882883d7))))))))) (q (q (q (q (q (q (q (q (w 0x7ac6618d670bca 0x11741c580dd0432 0x2ec19c85d30136 0x13a40ab8075088e) (w 0x15f2104c059058a 0x20a4423824b8ab2 0x26c237820884e7 0xe8c165807c8413)) (q (w 0x63c30082490b8e 0x6343768b8304be 0xdec2a0854f09f6 0x82408081f10ac2) (w 0x2ec19c809b0ad2 0x8260ab8075088e 0x1cd40ca867d012d 0x14742cc85dd0a8e))) (q (q (w 0x359c0b2814300a6 0xc0c3768233045e 0x15042a7832d031a 0x4040f8856106f6) (w 0x14e22380bb0672 0x636117804b0869 0x63420186470f3d 0x13a422380bb0672)) (q (w 0x26c0ab80750412 0x6360ab807508a6 0x1d140a281e503d5 0x26c1048053031a) (w 0x1d422380590ba6 0x512029c4e902ae 0x3d42e441458e8a 0x111c0db809a831b)))) (q (q (q (w 0x4d2104c15700ea 0xe2c14e8b8302fe 0x8242b48ba30612 0x51405d83390136) (w 0x1d4223805303f6 0xe84665405382ae 0x23b423784351082 0x26c02c80530306)) (q (w 0x208c11a8840826b 0xe8c1d2824911da 0x4d410381650926 0xce402c809b09e2) (w 0x55c03a818d0176 0x174c0f5405380a6 0x60c0b1413583ca 0x4d20b1c1090a42))) (q (q (w 0x1d14032814513d2 0x58c223805900a6 0x26c0ab80750176 0x2f7c1bb8ad280a7) (w 0x20a426983fb0c76 0x133427784f3173e 0x1a5c40b817280cb 0x2f7c1bb8ac90cd2)) (q (w 0x208c473821f1426 0x300c097800300ca 0xc8c06e871303da 0x190411e893506c6) (w 0x7b417b89bf04d6 0x1642e98053048a 0x7dc266827280cb 0x7b449a836319de))))) (q (q (q (q (w 0x8441108229026b 0x174c12282f700ca 0x19602c80530136 0x50a0abc4cd0f7d) (w 0x196032810103e2 0x1794257821b0fc5 0x211c2d48a6082c7 0x27a40b188e71052)) (q (w 0xce41f4874505ee 0x6e42e98245057a 0x1d4223814503f6 0x1c3466941638432) (w 0x129409e86db0dca 0xc2c0ec417f869e 0x9ac17482c10dce 0xf740bf854702c6))) (q (q (w 0x111c3a283e9028a 0x19403a83390176 0xbdc02c85d30136 0xfcc0d1406580a6) (w 0x58e223818d0e8a 0x305440986ab0fa5 0x5040b180750307 0x9140dc81f103ca)) (q (w 0x1ec03c80730ba6 0xc8c110813482c7 0x642e9824505ee 0x4d20c6c0f5081e) (w 0xbdc09ac18d0652 0x103c00c85d3048a 0x82c3df418d81ea 0x1a1c23981948347)))) (q (q (q (w 0x179424e86bd030a 0x884133828b0592 0xa0c02f815b07b6 0x3d425b840f031a) (w 0x4bc00181a30032 0x1e4039824505ee 0x26c029806502c6 0x61603a80590ba6)) (q (w 0x4bc2b781010609 0x7435587d6831b 0x26c2378184832b 0x3d42078134830b) (w 0xbdc0c681950032 0x1e403985d3048a 0x15dc02f413580f6 0x68c16280190506))) (q (q (w 0xc03a8185026a 0x174c12282f7025e 0x58c03d807900e6 0x26c02c805300ca) (w 0x4d42238144826b 0x14c02c809b02c6 0x5fc0a2406580ca 0xce4223874507d2)) (q (w 0x210403683da826b 0x155c14181f1031a 0x151c09a8075008e 0x91404d82f700ca) (w 0x19602c85d300a6 0xa0c0f88495097d 0x174c3a580470202 0x88c211406d8a8e)))))) (q (q (q (q (q (w 0x91403681358672 0x2cd46bb406d8ba6 0x664423416391da 0x2dc0e88163099a) (w 0xc1678767064e 0x1d2c0368223025e 0x174c122813500ea 0x7c40fd8182816f)) (q (w 0xd8c0e883e50372 0x1b405b8223126a 0x4d403a85d30e96 0x16404d805300ca) (w 0xf7c18589ae80a7 0x7c402f82c307ca 0x17e229807480b3 0xc8c5de81e50ea9))) (q (q (w 0x1414122805680cb 0x7c67e405780a6 0xf7c1858c690e96 0x8bc06c832519de) (w 0x14140f2806506f2 0x15c191821100a6 0x15c1d1814280af 0x1b9c192405783ca)) (q (w 0x11c28340658da6 0x447288e711da 0xc2422e831f06f2 0x17e02f871300a6) (w 0x2e0c2388277012d 0x9f425f818f006a 0xc8c02c82b7092a 0x17c3a5803583e2)))) (q (q (q (w 0xc244cf405988a6 0xc8c264805f8442 0x123c18482c280db 0x51c01a81ff0bea) (w 0xd602c81ff00da 0x2ca036cb4d00b1 0x17fc063816b0896 0x59415b807d01b6)) (q (w 0xbc13e829900a2 0x50c4cf8401066e 0x117436b83791706 0xc8c264806d0612) (w 0x17c01a805903fe 0x94201ac3230992 0x33bc0b28767058e 0x8842f382d51282))) (q (q (w 0xd4191821100ca 0xd46cf805680a3 0xd9c1f3403580a2 0x1324282852700a3) (w 0x1f5202bc14700a6 0x14c2828309063e 0x267c110807c80b3 0xbc26483090d46)) (q (w 0x7ec02c81410646 0x84401a857900ae 0x1264433402f8646 0x167c2d98844806b) (w 0x16c423b8a8880af 0x17e00088e480b3 0x30b403a406580a6 0x1d40f6802f0176))))) (q (q (q (q (w 0x19401782830176 0x10841ab87ae80cb 0x20bc107859d095a 0x24d42af855b0a96) (w 0xd8c097800317ae 0x4b410c84e90506 0x19405d807500a6 0x21a402b406d805e)) (q (w 0x2a243d285990f0e 0x13a409780030046 0x194122805306ce 0x240c66080528047) (w 0xbc05d807500da 0x1d467084bc80af 0x1264194804b0176 0x1b6184802f00ca))) (q (q (w 0x136447e803d15d2 0x1942108245025a 0x8f4036403d80a6 0x10e414883f904aa) (w 0x12d44f68069187a 0x151c2a980590046 0xf430a893501be 0xc47f88270842)) (q (w 0xd9c1418363025e 0x1d4096821900fe 0xbc03282450176 0x2d4402980570d42) (w 0x1b44209402380a6 0xc244cf89b70286 0xd4025809d03fe 0xca402980230002)))) (q (q (q (w 0xc646cf402f805e 0x23b2011c023005e 0xfc28d80751982 0x7fc09785f70212) (w 0xbe01180530002 0x7ec4208cf70fc5 0x2bc03a814503ca 0xefc2cb85a11306)) (q (w 0x25b409785f70006 0x8c08488e511d2 0x14c0008053005e 0xbe039807e8047) (w 0x9aa01ac10307b1 0x12c1e68a41044a 0x4bc2fb80230662 0x2fec27c84170296))) (q (q (w 0x145c5508cbd07c2 0x17dc092814b03fe 0x1bfc4a18af7025e 0x14e4f28124807b) (w 0x1b4436c88611265 0x2bdc0298015007a 0x15e137807e807b 0xab202cc34d1865)) (q (w 0x394154406585e6 0x73c0e1881280d3 0x1ce1a2829280db 0xd1442d407d877e) (w 0xd1408687c6812f 0xfc42fb83f10fd6 0x192204dc1651bf2 0x180c2cc89210742))))))) (q (q (q (q (q (q (w 0x15ec28f81650e92 0x2bc04b80cc815f 0x2f5420c841707e2 0xef419940af8136) (w 0x59c01f80fb0b82 0x15ec05788810e86 0x105c5ea8c850a3e 0x8540b2809b0832)) (q (w 0xfc414382810426 0x20d41c780968137 0x1f346cf85f7153a 0x25e0b283f10136) (w 0x26e03f83470bed 0x5e2057c72d07e1 0xa1c1a083670dfe 0x105c22280b389b6))) (q (q (w 0x2bc389841907e2 0x148402940af8f9a 0xfc43e680af0fee 0x17dc1f840538832) (w 0x15142af81c6815f 0x20841f887b10682 0x7c3e480af012e 0xcaa029c41900a6)) (q (w 0x155c56e84f306c6 0x13cc07485f6815f 0x2be10a8557015e 0x26e44087570135) (w 0x14c60783f702ca 0xdc04040b787e2 0x1f1c00e87f703e2 0xdac1ba80dd01d2)))) (q (q (q (w 0xde456e84f306c6 0x2dc3898557015e 0x208460783f90f7e 0xde1f88053012e) (w 0x1c7a040c55f0a89 0x18ac42d865b0676 0x1bdc10986410e46 0x5941a080810fd6)) (q (w 0xfc401b8c0f07ee 0x17dc04b882100a6 0xfdc0b2809b07e2 0xde02983f1181e) (w 0x17da029c0b9046d 0x1cc44004081825e 0x1faa04bc7c90102 0x13d4197409b87d2))) (q (q (w 0x173437f8453015a 0x11240b283410136 0xfc3798097089e 0x26e3e4801f0f9a) (w 0x1f34057c5210249 0x112404d8b67003e 0x1f2404b8443089e 0x2be04b80ae8137)) (q (w 0x1f24057801f0f99 0x26e04d87c70f7a 0x20fc4f4824b0039 0x1f1c3a2898f05ee) (w 0x26c3df8165067a 0x113c1a08b670f92 0x290404b84490886 0x2de19e87c6815f))))) (q (q (q (q (w 0x1f240578821007e 0x25e00c8096815f 0x95a05cc313047d 0x8c47b40d9890e) (w 0x3a6370831c81b7 0x46205ec1ef0179 0xc2469c40fb8046 0x4665818502821b)) (q (w 0x83209ac36b0629 0x192c61e4145806e 0x5ae15a82b082cf 0x30a0bcc023094d) (w 0x155c0bd40c38682 0x5fe1888a7a82f7 0x11b20c1c4270901 0xbac03f41858156))) (q (q (w 0x63e176807e831b 0x1fa0cac2ef00fd 0xb7c03f41a38442 0x74617a807e838f) (w 0x1fa0ecc2f700fd 0xbe403f41eb8c82 0x826171807e83ef 0x1fa105c2e100fd)) (q (w 0x1e403f407b80f6 0x1de03b807e80f3 0x1fa038c07100fd 0x98403f420d844e) (w 0x846121807e841f 0x1fa109c22500fd 0x96403f42158456 0x88612d807e843f)))) (q (q (q (w 0x1fa111c24700fd 0x9ac03f422584da 0x1fe138807e844f 0x10a2114c24d0471) (w 0x113c115c1690a46 0x26c04b84430892 0x8ce0578023025e 0x13c41e18ca30039)) (q (w 0x112422781690dfe 0x8c3e380970886 0x1f2404d87bf015e 0x112422782331af6) (w 0x1ef4119c0970886 0x69463780ac8473 0x8e43e3874508a6 0x26c3e481650466))) (q (q (w 0x1f1a04bc097015e 0x7ac19f8343036e 0x3ac317409b82ca 0xd1c1a080ad86f2) (w 0x200404d803707ee 0x17840dc8172815f 0x1efc6bd85990aae 0x148429181d90a3a)) (q (w 0xcf409287c70dfe 0x59401b83f7015a 0x110c1fa83f3012e 0x2bc04d8449089e) (w 0xd0c01187c68137 0x2bc04d833f034b 0x2be29181248137 0x1f1a119c1431001)))))) (q (q (q (q (q (w 0x12c09942398446 0x2b5c2dc87cc8267 0x4943e6423f812e 0x5940ec80b6824b) (w 0xe8458f8096816f 0x90c1da883e8487 0x7fc3a483e3024a 0x149405b833d0f8e)) (q (w 0x594040823f1042 0x4960d280b7867e 0x28144e2807b0465 0x5c409286a7105a) (w 0x14942a385951042 0x113c22484ff05ca 0x3343e683f50886 0x8c08483a50f8e))) (q (q (w 0x1c4c01b80b706ce 0x2b205bc12f012e 0x2dc0ab40ad83d6 0xfdc05687b5012e) (w 0x2082092c165006e 0x1efc09285570456 0x113c2218097016e 0x4bc01180cd0892)) (q (w 0x33601187c70686 0x86c56e831b0ec5 0x1ed4092c3ff0aae 0x1f3204dc0970136) (w 0x2dc3df809b0002 0x5a2066c081019a 0x11240668821015e 0x2dc0408443089e)))) (q (q (q (w 0xdf2057c2630103 0x279419883db0422 0x7641f140b7876a 0xcbc2f4851a819b) (w 0x1bbc27c853b0166 0x5941b384db0a3e 0x25c38983f7006e 0xc2437f83450f8e)) (q (w 0x2ce05780811002 0x74072856509e5 0xd143e3809703f2 0x1ed405987bf07fe) (w 0x2044008347015a 0x59401b83f7015e 0x740c383e4803b 0x1d240ec80b30f7e))) (q (q (w 0x25c1a383450f8e 0x2bc040880102ca 0x1e3c057846e803b 0x20fa01bc0811002) (w 0x2bc0a28037034e 0x200400e8821012e 0x6b441f40378102 0x25c56b8a9d1042)) (q (w 0x20041a287c702ca 0x25e01b87cd0102 0xd041a280d51185 0x1e40548036815b) (w 0x2ce19e88c2806f 0x32a029c41f00a5 0x1de045818f00ee 0x22e0ca82090515))))) (q (q (q (q (w 0x51610882bf0661 0xbc1078d1b012d 0x88c198415780f2 0x32c02780c682cb) (w 0x31e03c83c6809f 0x32c108808d0265 0x200a099c1d1044e 0x25a0b4c811003e)) (q (w 0x6960a58187805e 0x2c140a481071375 0xbc01e420980f2 0x24cc65e848c8437) (w 0x1efa115c6ff09b6 0xd640a586ff1a3a 0x200c47289bb0412 0x56e0ad885c8467))) (q (q (w 0xf211fc0790d6d 0x136c27488b90412 0x13f41e58324807b 0x1a2c32f420986ce) (w 0x2c26d821a8487 0x1fc187808a8437 0x834191424593c6 0xb3403f4247820a)) (q (w 0x4b2125c331066e 0x23f419e812d81d6 0x10ec0458b56849b 0x1a2456980450696) (w 0xb6451c8657110e 0x934128c4210e06 0x21bc1b889ed0cb6 0x1e0c1df874f11ca)))) (q (q (q (w 0x37c0c1837f087e 0x130c48183430842 0x241400088ff119a 0x59a126c50503ea) (w 0x284c687865b04a2 0x10fc3c1824d1b16 0x21bc210837f01be 0x1d3c0c180010e06)) (q (w 0x23342618903077e 0x14140fa890511fe 0x87c248424d8686 0x50c37b805d041e) (w 0x88c1168c4511fa 0xed45b78331047a 0x14042da88451296 0xdfc06f843f0f06))) (q (q (w 0x239447f88cd0842 0x7d448281830002 0xcfc12688b90a0a 0x83e12688b90046) (w 0x1b2210fc0eb098d 0x1c463e424d841e 0x92e125805684a3 0x95619980d10449)) (q (w 0x25144ab8c4b0a51 0x1c0c3088ad30e7a 0x19ac10e861c84af 0x88611082a4843b) (w 0x36143ef842f1b71 0xcdc11185b9022e 0x19ec032897b08e2 0x7641ee804b0132)))))))) (q (q (q (q (q (q (w 0x7644f440658dfe 0x274108810c8133 0x17445ed410d8652 0x45e30882371b6a) (w 0x8de55c8d1f1b05 0x1e40a08037012e 0x8840324141805e 0x2641088b6d0232)) (q (w 0xf2458340658dfe 0x89c37386d90096 0x50403283370662 0x1960ec8cc30dfe) (w 0x4400b801b0039 0x312200ec5810ae2 0x2e1a110c1170aa2 0xfc45a42598b7e))) (q (q (w 0x5c008809684b7 0x31c0d240118036 0x5e29281ff1b42 0x6e0178079015d) (w 0xa8c2188a990181 0x1ec0c7817d00fe 0x1fe0d1838a80f3 0x89a057c0f50771)) (q (w 0xa4a038c22300e2 0x88c0c940c18682 0xce41c3807e818f 0x69603d8cce80ff) (w 0x8212fc20f11e1 0x992010c0e309d6 0x13c064808f0142 0x28606c8322809f)))) (q (q (q (w 0x2c2206cc03f1021 0x744347406380c6 0x1fc42e1881081c7 0x98e12f880684c3) (w 0x32a132c52315fd 0x7760ee808d031e 0x234128c25109c9 0x10a133cc23031e)) (q (w 0x8c4044043885a 0x1484115426b9176 0x3c00a80968457 0x41c040400f8032) (w 0x661b58948802b 0x1b440e81bb1075 0x16a4503883a80db 0xcf42e9825d1186))) (q (q (w 0x23042ab81b28103 0x206040833d116a 0x1bfc010802b1a0d 0x210443a84a90d16) (w 0x14bc50385a90b4a 0x41e2cc84ad0bca 0x41c62d83b508f5 0x12a083ca190b32)) (q (w 0x4cc07180cb0546 0x33dc3f6807b03a2 0xe44503884d0b52 0x2040f88107122e) (w 0x2102083c00f080a 0x58c2d482cf1442 0x12b450c85e50aae 0x3c2e987130e96))))) (q (q (q (q (w 0x284c65a81668267 0x155c38181c50367 0x10b409988ed024a 0x206040852f020e) (w 0x41e2ac833d1039 0x5ac16b87b71849 0x58c45a8b351046 0x286420285a5020e)) (q (w 0x14a083c4ad0bca 0xffc5e68063084a 0x35dc6e08d0705ba 0x1e44010868b05a6) (w 0x14e256846310ea 0x1e0c5e68c8d1591 0x37042ae876b0ce2 0x2cd4411816b0b7a))) (q (q (w 0xefc2d2805302c6 0x12b450c85e5020e 0x1043294053880a 0x29840e2814d0b32) (w 0x23b4417855901da 0x18e20284e10896 0x12b402981ed0bc9 0x18e040852f00c6)) (q (w 0x1fcc4088a070fe1 0x17942d485570ab2 0x200c40784ad1432 0x174c22584c500c6) (w 0x88c6f740638006 0xaca040c6ff0856 0x17400d843b0836 0x341c37f802a820f)))) (q (q (q (w 0x155c29885990d16 0x21d40108a190aaa 0x6ba0b1c4ad0bca 0x2ac041818113ee) (w 0x92407f809b030a 0x101423a81628107 0x4ce09988b48157 0x16f4230833d019e)) (q (w 0x14c420280ab166a 0x11d40018a190bca 0x2302055c4ad02e2 0x18d400d833d0106) (w 0x16642e985e50a8e 0x3c2d4884d03b6 0x1ec0ee824e8107 0x2134041849d1ace))) (q (q (w 0x20e00785990b52 0x26c27180f302b5 0x29c046828b0112 0x74402780c90196) (w 0x1ec0f7833d1182 0x20c2f1849d1ace 0x2ac476880f001e 0x14c40f68052809f)) (q (w 0xc2568a190bca 0x23040e880c880a7 0xcf403d81e3014a 0x15f424e8d67109a) (w 0x203c41785590bca 0x44027805311da 0x20404d404f80c6 0xd04027406381fe)))))) (q (q (q (q (w 0x28642d28162809f 0x20e1da81648103 0x20620280030101 0x1ee404081330ad9) (w 0x166c202833d0f0e 0x12b450c85e50b4a 0xc0b8804f08aa 0x924041838c8103)) (q (w 0x2134407833d1182 0x151c31a801b001e 0x21342cc880f0bca 0xcf446040a78b52) (w 0x23c055c0cb03a2 0x29c24e8d6700f6 0x203c2d4884d03b6 0x23c0f780aa814f))) (q (q (w 0x178c24e8d6700f6 0x13c040880f014e 0x2db467740818682 0x32c06480910146) (w 0x1ec0f188c103a2 0x12746b3884d067a 0x170c2f2857d122e 0x23b4407882f0ab2)) (q (w 0x3c040804f00a6 0x18c0a1404f8682 0x281c31a8011001e 0x151c2cc883b1186) (w 0x14e2d489670aae 0x9a031c7450131 0xab410c82131576 0xe140c88195012a)))) (q (q (q (w 0x230c02986791492 0x259c2cc86a11076 0x9e00785a90aae 0x76403180b718b5) (w 0x14c083802680a7 0x10fc010833d12ce 0x16642318bbf0006 0x17942ab85a90b4a)) (q (w 0x3cc0b040278ca2 0x7744388a850516 0x20ec3ee807b03ee 0x2060078171138a) (w 0x13bc36381b300a5 0x169400186a10ec6 0x5c44e2814280a7 0x5541ce8ca8811f))) (q (w 0x1ec00d87d30c6a 0x18c02980dd011e 0x72c020833d0102 0x2efc00185d318c6) (w 0x12742d2859908c6 0x9c25789c50baa 0x9e32885a902e2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,712789),(1,548888),(2,120407060545683),(3,14362001473),(4,1013427578131193942),(6,106115691118616),(7,163),(8,14631420108),(9,12819038232),(10,959350843269857414),(11,1013427027099983912),(12,864776898751209525),(13,689131016530862120),(14,1139534415615680718),(15,16980287575),(16,123616096532843496311529493),(17,12953264180),(18,725165861937872949),(19,2687532474486218701080648475940193687516217368),(20,4132561611055247695909),(21,74357129228997872212115476),(22,67077792981023),(23,84121834545192),(26,123709353599129),(27,7932847633355085234216),(30,4543794606302567265630175340527656),(31,16980385985),(33,2535563673063673660718242280505375),(35,1135023664799686749),(36,2292184664060767528668248936874000),(37,106115691282594),(39,72543482231645896463155232),(40,135254225616948),(43,1044926384022028328),(44,7382474811),(45,67707741807496006159999028),(47,123159530176599),(48,441400596667506697),(49,9335137974920638832680),(50,5192923329040751772456058570874920),(52,562996686692261913),(53,125906698272808),(54,864778000343506977),(55,1031441972680376372),(56,792723704102576168),(57,12886147137),(58,138548733771828),(59,7674624745369370665000),(60,70124080831760807704535080),(61,84122371432488),(62,1245249),(63,139099831173160),(64,40047354606126466355394757983237029904),(65,106113543495720),(69,1085469776657268776),(73,508960090381066257),(75,9798992004),(77,532363183775460735135733424181),(78,869298643609600052),(79,73753330496623181550878853),(80,6936714435726596800540),(84,14429765779),(86,138552827412505),(87,9076897068137562923060),(88,118210453455007),(89,138551351017525),(90,8892344059559652221088),(91,64986884040220276046405672),(92,1139516821147476115),(93,139101174472756),(94,86321931624581),(95,68727664648261),(96,12886147125),(97,4612163453320511594521),(98,1013427576855461974),(99,118206560108584),(102,9445818439365110792232),(104,105016045478050),(105,262472607214857724835869753373),(106,1135024766794563636),(107,138546787024920),(108,1013416029232005144),(109,689118917004001308),(111,8389238854),(112,72846340952475784269037701),(113,7121298999745717608488),(115,8389378095),(116,122060220711091),(117,125905154768936),(119,123158187999285),(120,1085491218207752349),(122,84122639949876),(124,86321663205428),(125,116008745599028),(126,117107988783156),(128,86321931657268),(130,84122639835188),(131,67103315777689679206719528),(132,117108257234996),(133,86321663090740),(134,9076667382907902787624),(135,132504037294104),(136,117107988668468),(137,117661972430864),(139,307042983392371191382012362818),(140,135252883652780),(141,7822122130718134927413),(142,139103523487844),(143,2150158270771006118226982751887364),(144,11745411231),(145,7382655014),(146,563005485268770869),(147,9335137974922853712048),(148,7584071750),(149,105563317338153),(150,1031441422924283944),(152,963876433397809238),(154,73751042726502088359551037),(155,117110606028852),(157,1843241),(160,968362440839471144),(162,11879702568),(166,3911124121526621863942),(167,1098968479300739124),(171,1108013611706556456),(172,131949717749847),(173,945858736622305427),(174,37782843009601635210395673),(175,954842291477094409),(178,12751790120),(179,277331515718263861816842534956),(180,684615318920396824),(182,549711270762787298127209709710),(183,8855401012568770920477),(185,7121235933955623731292),(187,37782068079683264107937804),(188,1013430876732858420),(189,2535578531065224425210870703341584),(190,1044931881580167208),(191,63475689939775533016580243),(193,8389320783),(195,689131016531509288),(196,9076694389661656850484),(198,106114751766568),(199,97318390079528),(201,14429765684),(202,132503030833192),(204,563003285440053279),(205,959348643239198744),(207,139098824826910),(208,2535563672762327775647406762737694),(209,95118829191208),(210,515036255462075349807538511912),(211,53332488216601),(213,12751806599),(214,132506252222623),(216,32040039443471537736613919),(217,20771662165439751357935530603383898165),(218,8389255176),(219,1031442525121167412),(222,4612194983466175578141),(226,6510313551),(227,106114751782952),(229,982956431121395484359301439494),(232,106114751537192),(233,68726255534125),(234,117110941655092),(236,132504104607784),(240,74357129233564144472072212),(244,17614218290706688381977924330357768212),(245,132506789388328),(246,954848891298914397),(250,139103255052384),(251,132503030603816),(254,37783027477041820805316652),(257,32038895686787773401235486),(259,689132665597231156),(260,534854480019612990823908458548),(261,97318524297256),(262,90718635196456),(263,123155570753623),(264,11745419304),(265,125905692565544),(266,125905155432488),(267,7822284264151601283133),(269,65289927318514504312086568),(270,563005485335617581),(271,125904013918248),(272,307042983392348668435536298013),(273,11208286248),(274,1044931881714614312),(275,792724804889280552),(276,1026915284114505769),(277,118211795730585),(278,6778568742),(279,125905692565556),(280,72542670309222318345035857),(281,534855084555940444075423236120),(282,62128916783133),(283,118761685573779),(284,7084301905715446415400),(285,1026915284114505781),(287,972894627769131048),(288,1324083581899038726),(289,14497276017),(290,72846340889396799230509096),(291,846760851511083048),(293,1108013062823149608),(294,123151745474625),(296,29246261486517121947697191122992005160),(297,864796144500588702),(298,609136623999615735608856821800),(299,309517050082212525039575056428),(300,77380144799410672119767247),(301,1139534415010627648),(303,123159664861280),(304,9297861658260072210456),(305,123159664394264),(306,1013431976378810521),(307,2821343745011232419576403733805263059912654888),(308,1031430430359044148),(309,1026875694917255192),(314,60478978252825),(319,122060220833945),(321,106115556941876),(322,123615875158396113581654020),(325,102266259734690),(327,7584129069),(329,12886147096),(333,309518560833595617811756318749),(334,1098981675117879348),(340,562996686692261908),(348,9335137974922853499040),(354,711654512695975969),(355,12013690932),(361,7583957039),(376,67077793480751),(382,1098976176620339252),(384,95118292983860),(388,1466420),(390,16510337076),(401,103365100077108),(402,1098981675118002228),(408,1556646),(412,16980549684),(424,122060220809414),(430,138555311210687),(431,117661972824128),(432,1135041811574325301),(434,139102583783488),(435,16443416628),(444,16443547700),(446,869298643609600157),(447,745559),(448,851275997957562420),(449,116558433779765),(453,134153036398644),(457,125905692500020),(458,1108019659423252532),(459,139098758094900),(460,1842008532686258180),(461,7084410015748688412725),(463,1135011021691519029),(470,1098976177224319028),(475,1139514621251829812),(476,1108019661637845044),(489,1008885488952279121),(490,876630),(491,1013428127551504537),(496,123160269267102),(499,135256305991732),(501,1837520330114523198),(503,8892375591354717569198),(512,16510214196),(516,170159960956082823346942273597896275738670),(517,968361341596360756),(523,125358017388676),(535,13826056326),(537,134698496589876),(543,15053020595190753755202),(550,68725315878991),(552,20605184107795874617124120365495451668),(553,139101174136884),(555,1108009218089877719),(556,1013428674085724308),(557,139101174267956),(561,53332018831392),(562,1026939476591665204),(563,55530035027973),(565,9335137998564702724284),(567,118210453299252),(572,7859114711802325475380),(574,138552828133500),(578,1107989973616132258),(580,77380144655278989489971345),(592,72845455346594921403482248),(593,123314603042287727034376258),(597,7969682565358747557918),(603,968358592548855860),(604,1031422181739896884),(609,4612194983465236054081),(613,972865490711109684),(614,563005484933226548),(616,954848892909838389),(622,125904350126132),(627,563005485268770868),(635,1031441424602669108),(640,161634518229032),(644,702645110458195989),(645,47834258989081),(650,122060287959238),(653,8892344059557907267636),(668,6420205617060791918644),(670,1108011415367860276),(671,2150173131189928875084353894891550),(688,139098758209588),(693,77380587593326032367927348),(697,563005484463194141),(703,7896075727001489162325),(705,9002970472558433034292),(711,1031430428681322548),(715,7584096343),(721,869298093987979409),(723,6510043167),(732,118211795427462),(733,32039153918680209994088487),(737,68725181423645),(741,55531042119757),(751,9076811514592211148934),(758,116558433804312),(766,7584014367),(775,1157557610485874752),(777,1868003),(790,1062977070777794724),(809,999917328870785158),(847,16040706222),(853,68725986533393),(857,1139528366354497600),(871,60479448145951),(898,4612109407376003186714),(899,68726724984891),(942,9076770979996205572230),(957,3186983),(959,3252519),(961,3350823),(969,14499618272979467206722),(981,14942340130748496445506),(982,9334921801041160978575),(983,14610298737421724516418),(1036,262471701406067351385574752296),(1061,11073847397),(1064,68726255427661),(1065,106110388969539),(1066,118761685827750),(1091,1324113820482076678),(1131,118760477499525),(1132,13355565094),(1141,7084108205846123741208),(1152,8255291430),(1168,8389378110),(1172,6308913214),(1176,508960090381033489),(1177,1108004270019092678),(1178,8389361724),(1192,7584071718),(1193,2056286),(1195,8389509214),(1199,8389509182),(1207,9335137998564367016093),(1212,9445872508951536042172),(1224,16510238783),(1231,135252883685548),(1234,5839003679),(1240,5838675987),(1251,626473226191728006767756697757),(1265,14429864102),(1269,68725986730013),(1270,8389492796),(1273,9445872482558760181905),(1281,9002970490152766570589),(1289,8389492828),(1291,436895898602479645),(1294,1026926273861558336),(1298,55531511914578),(1303,117658348167263),(1325,864776896871931929),(1328,436900846605959197),(1338,117108659953811),(1349,563017031214342189),(1353,67076048298015),(1354,55531042127892),(1358,5838725145),(1366,12953370783),(1367,8188207198),(1368,8389533790),(1369,105565935476894),(1373,55531041751060),(1377,8412580035474758303764),(1382,77379554359460933263442077),(1383,135253286338695),(1385,4095582550115855319084),(1386,68725181480989),(1387,8389402711),(1394,7584129062),(1399,9445818439363231744157),(1405,50033617788953),(1406,77380144857966263972503728),(1408,6644547646),(1410,118757994471557),(1413,954849988797194324),(1417,62128916783121),(1422,14832083004),(1423,68725315715103),(1425,73752592523232903128834084),(1434,131955623321684),(1438,8412417927879613653052),(1443,9335137974920974377105),(1448,794711),(1462,1139516821281816738),(1476,77380587377115861690359832),(1482,454914145603788825),(1483,62128917086216),(1487,54432000286740),(1490,869298093987987519),(1497,490942942623146004),(1501,62128715882575),(1506,116561118134325),(1513,68727060865109),(1516,68727060865084),(1519,68725651234845),(1521,118761685328007),(1530,7248584772),(1533,1008928926910234782),(1535,876638),(1548,68725986803743),(1578,73752887684684622807072900),(1585,14610298741271156064322),(1599,562996688168656921),(1605,116561924366473),(1616,925790),(1621,68727060865072),(1630,1108004270019068111),(1632,8389533783),(1633,1139543209829220512),(1642,58337681405932862709162129),(1643,508960090515300369),(1645,9335137974920974426265),(1651,999917878962151559),(1659,53332622434321),(1667,2515298598550835422096582739853378),(1678,9076811512942943166601),(1680,14497276094),(1689,9445746381771072995481),(1691,1013432526134894726),(1714,1134986279256858705),(1715,131951059804241),(1729,122060287959187),(1741,720662262310830213),(1746,869283245211238424),(1748,869283249036984348),(1759,8389533758),(1765,563017031214809165),(1767,68726255476821),(1777,8264848494286016135264),(1802,1013398437112578076),(1804,105014904504479)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2690981 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x764029c1df016d 0x9c3f9833d0ffa 0x8ea013c04f0b52 0x1c4122808f83d6) (w 0x50c079809b0472 0x3c0fb81ef00f6 0x32c044808d0123 0x1f7403d81ef03ee)) (q (w 0x62c02580e28113 0x1ec250808d0286 0x3c0f880630fde 0x178c24e8089012b) (w 0xffc580861a8113 0x122432d88090742 0x1d141c8896f12f2 0x2243fe87cf1022))) (q (q (w 0x127c2a3817b067a 0x2ffc2f185e1095e 0xc02786a1004e 0x2260ec80b6804f) (w 0x21040ed833d116a 0x50a04cc8030b52 0x24841d080e30316 0xcf445a806311de)) (q (w 0x1ec0f781f70196 0x178c24e84af0fc6 0x13c01388030132 0x336c40940278682) (w 0x11c2ac881d0fe2 0x3c2d485e5067a 0x133c05286528133 0x1ec0fb81e30192)))) (q (q (q (w 0x20743ee883b142e 0x3c5a387d28147 0x28e00780a319b6 0x29e42789eb1025) (w 0x2c4052842f01d1 0x7943f7807b0192 0x1c0c09281b2814b 0x292055c59b0b4a)) (q (w 0x28c05388c303b2 0x27ca051c5a90b32 0x1fcc3fe87cf0e8a 0xcf405580a31022) (w 0x12bc2ea81cb0082 0x1a846318099093a 0x16a42d284630006 0xf54007804f004e))) (q (q (w 0x1eb41f240998a0a 0x7ec3a280c90572 0x20c403d81f70147 0x5ec3f887d1103a) (w 0xcf424e84af093e 0x2ffc2f18a610bc2 0x13c35080030132 0x2661a0800f004e)) (q (w 0x2f14052c00f19b5 0x27ac47785a91082 0x28c45a40a79046 0x1f8c03d81f7067a) (w 0x29c2f1849d095e 0x3c41189eb11de 0x9c02780990706 0x6c6cd8096804f))))) (q (q (q (q (w 0x1bfc0b283350622 0x534020809a809f 0x3c06e80f301fe 0x26e65088c08133) (w 0x26c025828d15a5 0x1c2c3a085550a92 0x6e402783a10e7e 0xc013800f0bae)) (q (w 0x2f4048409b867a 0x70402787dd1566 0x1e2048c1b91076 0x2543f7804b0d6a) (w 0x213c0e0804f15de 0x155c0dc809100c6 0x24a45614063801e 0x254c1d083bb138e))) (q (q (w 0x1e600788c3009e 0x13ac1d083eb086d 0x22403c804f0042 0xcf400181b900c6) (w 0x9c2eb85db0a8e 0x8604d85550aae 0x1764031c1070285 0x8c203cc1b90b32)) (q (w 0x2266b388c100f6 0x20604881970101 0x2040ec81730129 0x127425784ad0112) (w 0xf5404c80790bba 0x840e281b90a0a 0x462010c33d004e 0x341ed818d038e)))) (q (q (q (w 0x1e63fe81b90dfe 0x1ff42ab88110722 0xe4449a88108103 0x20403cc07906c6) (w 0x9c19e80210ffa 0x99c70c40218682 0x75c42087e30776 0x20600781b90386)) (q (w 0x20445a8cc31669 0x175c490874111de 0x3c1d081b90a8e 0x63c12881428103) (w 0x1f8c70c807b011a 0x6e40e181d71082 0x12740d24089801e 0x16a40e085dd0fc6))) (q (q (w 0xed40258841031a 0x13c0408089116a 0x9c401800f0372 0x2db2010c3410042) (w 0xcc41ed80818422 0x10ec022863c8113 0x53426783510836 0x18c06e8b9f09de)) (q (w 0x14b428481e0808b 0x16640dc85d3008a 0x175c2ec86ff0b4a 0x8428283d5004e) (w 0x330c650882e808b 0x3c0238559103a 0x24a4188899080c7 0x37401984ef0236)))))) (q (q (q (q (q (w 0x1bfc03d81430196 0x236661880e8067 0x1b40e8803304c2 0x177424e81b9058a) (w 0x7dc0194091801e 0x3592019c7dd1182 0x1dc0b983db16da 0x84404b828b031a)) (q (w 0x20c1988311061e 0x127401983b50162 0x17742568091095e 0xcf402281b900c6) (w 0xce00780270042 0xcc130808d0ff9 0xcf403185dd095a 0x11401380210372))) (q (q (w 0x1bb43ae4033801e 0x204c05880830dfe 0x6fc0e48a5b0a5a 0x9c2e98033025e) (w 0xed404440338042 0x7444f588ef001e 0x73442088b50fc6 0xcc41181bb039e)) (q (w 0x8601381b90042 0x9e007874500c9 0x1212019c1f107b5 0xe6a022c00f1c32) (w 0x155c46140639566 0x3c203bc8b51172 0x2041ee4083801e 0x3c1da80818662)))) (q (q (q (w 0x20600780808113 0x1c6426983fb02cd 0xa2a046c4ef09e6 0x3c1c04091801e) (w 0x266007809c812b 0x2db204dc00f06f9 0x3c1db409d801e 0x29e00784788147)) (q (w 0x2b32055c00f19a9 0x3c02540b7801e 0x2f60078e188097 0x14e2064c00f0a35) (w 0x3c5a340cb801e 0x3c6007856a819f 0x34207fc00f04d1 0x3c0c440d1801e))) (q (q (w 0x4ce007858e824b 0x6da0a6c00f0a79 0x3c0454155801e 0x19600780648117) (w 0x952086c00f0219 0x3dc00d400f801e 0x235c10a862e82c3 0x360c04b86d70dd2)) (q (w 0x1bfc2df8ce7197a 0x6c0a141638a46 0x51c079801a82cf 0x5ae0f880f38296) (w 0x5f431683ef1915 0x9e40ca86770426 0x2484073820282e7 0x52073c5ab15f6))))) (q (q (q (q (w 0x29d40b3401581ee 0x1c1207bc10303b6 0x52a0b3c5ad02a6 0x79c22c816182c2) (w 0x93445c417b8a4a 0x8f446c80e88303 0x2c465083310b32 0x122058c68b076a)) (q (w 0x2c43f98b130b4e 0xcf4345880b0ffa 0x12b42cb82d3100a 0xcfc1a0880f100e) (w 0x61601f88b681d3 0x18ea0c4c25b11dd 0x23ea0c5c6390b76 0x1b1c2284185830a))) (q (q (w 0x1fcc54581b0831f 0x2ac43818dbf1b96 0x1a2c06080d90162 0x203c00180e9100a) (w 0x5a2060c3411016 0xd0440780011982 0x8447140c18182 0x12c04040e991ca)) (q (w 0x1fc415780d28103 0x1fcc1c8809d0b4e 0x340448b8907ba 0x204406c8745100e) (w 0x1ff40ec880b0006 0x1e2044c0c10682 0xeac4ab804303fa 0x1fcc2d38c190b52)))) (q (q (q (w 0xc4f587f100a6 0x3043fe81d91016 0x1a7c57e40438682 0x151c32d82590022) (w 0x24d44f6851f0bbe 0xf741ba8803073e 0x20c3a487f104c2 0x3040ec8043100e)) (q (w 0x340b286ff0e26 0x201404483410ffa 0x202008c33d0682 0x4414688110e8a) (w 0x3041a087fd03b2 0x1bfc188899e8087 0x1e6308821c80a7 0xc4316865b13d9))) (q (q (w 0x20240f5821502fa 0x594029809700f2 0x7640218373001a 0xd0440280c10ffa) (w 0x4619e8011051a 0x201c6d287490199 0x14040068b510b6a 0x37c1bf87930efa)) (q (w 0x202c00180c10306 0x4400081690842 0xcfc19e83410ffa 0x23f401f890c8023) (w 0x10e2d486ce8063 0x23c203cc11f0a7d 0x6244724081830a 0x400f81888113))))))) (q (q (q (q (q (q (w 0x22da060c1f50102 0x2fd2062c8f1018a 0x22da05fc0bf0cd2 0x2eec22640098012) (w 0x40b440cd8b62 0x366079801081a7 0x52c5828d1d0235 0x36437f8017028e)) (q (w 0x5ec41d40f383fe 0x51a08fc011002e 0x24a0a3c01102c2 0x137c3f283f91406) (w 0x17400d807b172e 0x5ac008405d8022 0x40c0f781428127 0x154c0c1881882c3))) (q (q (w 0x10842da80df126a 0xc45e811f1c2a 0x51c0f98019025e 0x97c19e80110a4a) (w 0x26a00cc01115ae 0xce01983310422 0x6400b8ad704bd 0x6600f80b30022)) (q (w 0x6400b8b5104bd 0x74401940178022 0x33dc60c87e50742 0x209407b8843145e) (w 0xcf445b813113d6 0x50a00cc0170022 0x88c47c801500ba 0x2ab405281e5104a)))) (q (q (q (w 0x4447d86f301ee 0x6419e8081116e 0x8d44124015802e 0x33c03d816111f2) (w 0x210c5178cf70fca 0xcf445b8081002a 0x4400c801711f6 0x5419e835e802b)) (q (w 0x14041da8b0a802f 0x1d240ec87811a66 0x33041bf88ed0f56 0xc21080df0306) (w 0x44748017025e 0x540088ad704be 0x45a880888033 0x5400b83bf0032))) (q (q (w 0x24c2e18824802f 0x2445b88e30a4e 0x6600a8017067a 0x74435484b30225) (w 0x27434583db059e 0xed40f2821111f2 0xd7c0408aad014a 0xcf400c801108fa)) (q (w 0x44a019c015002e 0x4447c80cf19ee 0x1e0c251405d86be 0x124384804d0482) (w 0x2abc09489510086 0x169c02e868b19ae 0xc0198843145e 0x11f447a8011025e))))) (q (q (q (q (w 0x5400b833d0102 0x7641f240158032 0x241448b81ff0c1e 0x18940384017877e) (w 0xef420b82050416 0xc3c1f084f90206 0x2fec0a4824b0db2 0x5041118acf0352)) (q (w 0x9fc499823f197a 0x136c0a385b90456 0x1bfc2e980210a42 0x23a00cc0150022) (w 0xce113824b1566 0x64008802501b1 0x88c0198164804b 0x2e00a86ff0016))) (q (q (w 0x56c19a82110779 0x1bfc18884e30152 0x10e29180ee8067 0x5401280190022) (w 0x18c358846a804b 0x59400584d10496 0x12600a86ff0446 0x1361328d3710a9)) (q (w 0x1760f5816301c1 0x13cc031c5630441 0xe402e8a1d1176 0x22d402682370236) (w 0xc46180490b72 0x207437f8457025e 0x540a480dd0d42 0xc3c04540398022)))) (q (q (q (w 0x54111800b13c6 0x22d42e180388017 0x54008800b0b72 0x347400d400b903a) (w 0xe600a80110dfe 0xe40cb833d0015 0x2e00c802501de 0x2c19e82431181)) (q (w 0x440778523002a 0x3ba005c019002a 0xe425540258032 0x2c00c8011004a) (w 0x5400880190086 0x8410d85b88017 0x6600580150022 0x8cc03285c3002d))) (q (q (w 0x52c01e83d10792 0x24c41383bf025e 0x5400889031a42 0x8dc01b40178016) (w 0x90c00b8be30036 0x5e00a80110032 0x2c00a80f30021 0x2aec47e4017802e)) (q (w 0x92c11381eb0432 0x50c06e8de30446 0x660ec86ff03e2 0x2c00a80270021) (w 0x184c1b086ee804b 0x138c002817306ba 0x6c09f81570622 0x209c02780190096)))))) (q (q (q (q (q (w 0x9448285c31b52 0x3a4010800b0dfe 0x141400885210a46 0x1cf2002c015002e) (w 0xe8406e895f031e 0x5c40f8804f0286 0x3a41ea812f0006 0x32842d785b70d16)) (q (w 0x1448180b1108a 0x1484010800b0a0a 0x4400a80170a46 0x19fc01d809e8033) (w 0x1bac0258643012e 0xcc412580a90db2 0x1400586ff13c6 0x3a441385c3120a))) (q (q (w 0x134401085230a0a 0x4400a80170a42 0x6345d2401b8032 0x240408c809d0e7a) (w 0x50c00d823d0422 0x240c345800b0dfe 0x209c2e18905000a 0x148c28280e90032)) (q (w 0x5400b85210042 0x158c5d9401b8022 0x12c401586a51a0e 0x170c00d81fb0fce) (w 0xc00c882701da 0x1a2c07486ff025e 0x32842d785b70b32 0x1448180b1108a)))) (q (q (q (w 0x1484010800b0a0a 0x4400a80170a46 0x1ec1e981068017 0x240c65085990016) (w 0x148c2908021000a 0xcfc00a8011002e 0x42437f8050800b 0x7c037400b800a)) (q (w 0x46002800b00ea 0x1f200ac0050259 0x1bfc08640178022 0xd1c05680eb0716) (w 0xde440880171186 0x25a00bc0050022 0x31c10f84f701fa 0xa4a00cc0050612))) (q (q (w 0x6e002801102aa 0x6e00d83470031 0xd1c35980eb08b5 0x7c00d8805000e) (w 0x1400884e9002e 0x5e00281548023 0x6e002806f1009 0x8626b855302cd)) (q (w 0x9600282c70b05 0x198c013c5671425 0xcc4111819a8057 0x54002821f0026) (w 0x2c0a687fc8027 0x4c00d83430dfe 0x2b5c0084015800a 0x54282813b04c6))))) (q (q (q (q (w 0x3440d540138026 0x56111822500ae 0x8401683a90811 0x860158703163e) (w 0x2640d581c7044d 0x88c03580eb01fe 0x3304460402b800a 0x540f5802b116e)) (q (w 0x6403584f7012e 0x941a280110612 0xde4009834701d6 0x8c45b4011800a) (w 0x282009c005100a 0x140f6855f0506 0x9600282fc8033 0xc32015c0050601))) (q (q (w 0x14192402d800a 0xe60028322806f 0x3f201dc00501e9 0x14082403d800a) (w 0x12600281108087 0xce2026c0050691 0x141b3404f800a 0x15e002837880a3)) (q (w 0x8ba02ec0050611 0x1405d4065800a 0x1c6002838a80df 0xe5a03ac0050729) (w 0x1404a407b800a 0x22e00280988113 0x28a047c0050759 0x142004093800a)))) (q (q (q (w 0x266002840a812b 0x114a04dc0050865 0x1422d409d800a 0x2860028464813f) (w 0xa72051c005014d 0x141c940a5800a 0x2a600284b6814f 0x132a056c0050971)) (q (w 0x1426640b1800a 0x2ee00284dc8167 0x23aa067c00509cd 0x1406d40d1800a) (w 0x36e00283e681b3 0x32a064c0050191 0x142b040cb800a 0x38600280f081bf))) (q (q (w 0xee2074c005026d 0x140ae40ed800a 0x3c6002819281df 0x15ca079c0050249) (w 0x1402d40f5800a 0x35e00280d680b7 0x3ea06ac00501a9 0x140ea40f7800a)) (q (w 0x3e600280f881f7 0x11ba07ec005040d 0x1408040ff800a 0x40e00281088203) (w 0x42a082c0050505 0x140994107800a 0x3ae00280ea8213 0x832011c0050045)))))))) (q (q (q (q (q (q (q (w 0x140bc410b800a 0x44e00281a28223 0x1aa08cc005029d 0x1410f406b800a) (w 0x47e00282468237 0x1fa057c005015d 0x14104407f800a 0x31e00280c6824b)) (q (w 0x9aa086c0050219 0x41c04b4005800a 0x48e0918c7e8253 0x154426981530a69) (w 0x6c2096c7090b5e 0x2ac46e5806906ee 0x4be34587031b7e 0x200c07e81eb0029))) (q (q (w 0x1ac075801111da 0x84400740158236 0x25a007c1eb0126 0x3ac02b80bb0232) (w 0x4661df82928177 0x6a098c0c70176 0x5409881338002 0x3e404b4015868a)) (q (w 0x2b608d805d015a 0x76404582110449 0x23b445a81eb0237 0x5403580eb0022) (w 0x230400788c28263 0x1ac075805d021a 0x27c45b400f802a 0x400786ff08fa)))) (q (q (q (w 0x4c400a80eb0022 0x1ff4034881c801f 0x31c08680bb015a 0x5403583630dfe) (w 0xd7a007c00f0262 0x3ac00881eb0236 0x56007801500d6 0x3c00a800111f1)) (q (w 0x2ec03e400f8262 0x5141134015818e 0x84407580bb005e 0xefc035809300e6) (w 0x231447484c2805f 0xbc477801511c6 0x4ca007c011001e 0x3e0078015068a))) (q (q (w 0x230a00ac6ff0129 0x207400a809315aa 0x31c08680ad116a 0x1ac1b180110dfe) (w 0x27c1af4015801e 0x5400780eb0022 0x22c1088108805f 0x3c0358011116a)) (q (w 0x22dc2bf893480fb 0x3c03583630002 0x4400a802f08fa 0x561a1800f80fa) (w 0x4445a80231005 0x1b45304011802a 0x16a40cc810101b2 0x8c41d88b901da))))) (q (q (q (q (w 0x44001801500ae 0xbc00b87fc805f 0x6c09d86ff002a 0x40084017801e) (w 0x24c15488c2805f 0x374038881d06c6 0x11403a8065014e 0x1bfc00b80ff012a)) (q (w 0x15c008802f0036 0xd1c0074011802a 0x29404b400f8022 0x1ca008c05101d2) (w 0x47c04b40158016 0x2a41a180c7002f 0x2acc048835506b6 0x1cc37f802d012a))) (q (q (w 0xf402480968037 0x11c10b8934805f 0x44c03f80cb11de 0x2f41a186ff012a) (w 0x5403986ff005a 0x42c012401b8036 0x3b2012c0510092 0x31c0128097007a)) (q (w 0x6e00d8006807b 0x1bfc028805d0079 0x239400a88f0807b 0x4ac01e40158036) (w 0x5445a88b70016 0x6e00388b6802b 0x1166e788510341 0x3dc0bf8089002d)))) (q (q (q (w 0x1cc01680950202 0x24200bc0c70dfe 0x2a401c835b0226 0xee08f80970076) (w 0x24c06b80471269 0xb404a803b06c6 0x13a4063801700e6 0x13840b640178dfe)) (q (w 0x15413e8ab3027a 0x25c11485150a3a 0x24c02180f300e2 0x25407880af01da) (w 0x3c02786ff005a 0x5e1a180168087 0xcd404b802b0179 0x31c37f805d0132))) (q (q (w 0x541a280168057 0x209c07a80d6802f 0x31c01d80890126 0x201c04a802d11fa) (w 0x1561a1800f0dfe 0x15e06f807b012d 0x5400b834500a9 0x15606780d6802f)) (q (w 0x22ec063803b0126 0x1bfc3fe8095005a 0x33c0684065801e 0x1ae00788bb02e2) (w 0x156445d89291449 0x10c02a406d801e 0x1ac40e806d0b32 0x1ff401683a100ca)))))) (q (q (q (q (q (w 0x10e00788bb0dfe 0x15c41d8077034d 0x31c45c84e90056 0x1a414d812280ab) (w 0x1fc2f288c30b96 0xcd411e80bd051a 0x16a42cd883b01e2 0x296c40e855914c2)) (q (w 0x22e4021834700aa 0x5400b88bb1162 0x5600786ff00ba 0x1fc02b80bd02c9) (w 0x5600a801a802f 0x6e03781d9024d 0x42021c10b0071 0x17437f80c7021a))) (q (q (w 0x15601188030023 0x10e04b80490085 0x267a024c0110029 0x15e02e86ff00fe) (w 0x12600a804911de 0x44c0858053012d 0x640774053818e 0x23a42d480c700a6)) (q (w 0x6407f88408033 0x5402a80490022 0x10e07480428033 0x5400c801111c9) (w 0x1bfc00683348033 0x126011834700ba 0x5da00cc019002a 0x35a02ac377010e)))) (q (q (q (w 0x14c3f9809f0332 0x196011800301fe 0xe4034c0f90251 0x1ae08280c700a6) (w 0x3c42380cf109d 0x13a40358047034e 0x6407f805700ca 0x3d44134047802a)) (q (w 0x27c01c890500d2 0x1bfc063810d00a6 0x6400a804711fa 0x6600a8049001e) (w 0x1f9451783630b45 0x76435580c3126a 0x4c1a388f511f2 0x23240de855f077e))) (q (q (w 0x11e00788f511e6 0x88c00d8aad02dd 0x1bc03f80430096 0x3ec412804711f6) (w 0x11e1df8013068e 0x238c47980cf08f9 0x6400a88f1008e 0x2c4c3f24049801e)) (q (w 0x1bc00b80e31086 0x1fc025801b11f2 0x24c405587e4802f 0x4542ac8a2f0172) (w 0x23e400b882500b6 0x1fc052804b0036 0x124027806f013a 0xd1c02e804711c6))))) (q (q (q (q (w 0xefc00c801311e2 0x2d44009c0150046 0x5e1088120802b 0x17b200cc01f1185) (w 0x474486401b8046 0x540c04047801e 0x2a7442240498026 0x9404b8223155a)) (q (w 0x54009850504c6 0x14ac050834700ba 0x4c107850504c6 0x17c0078049002a) (w 0x72009c0150026 0x36c07080f307ae 0x4c3a1804f012a 0x1cc45d40158dfe))) (q (q (w 0x5400985d30062 0x3c485890d11e6 0x542828046802b 0xd8c0448b3c802b) (w 0x4c09d80c70076 0x239c37f8095005a 0x54404800f0016 0xd14005c00f11e6)) (q (w 0x39402a808c803b 0x4ec00888e70aca 0x20a43f48067036a 0x32404181b90402) (w 0x242c468801d1176 0x23cc00580150e06 0x2c72005c00f0026 0xd4414811106e2)))) (q (q (q (w 0x239c00a80051012 0x3c00580130002 0x17400b80a2802b 0x6b454e8846803b) (w 0x4c00a83451176 0x2e007800b1216 0x2c40a58b05030d 0x22d200ac52303ce)) (q (w 0x2d405b4035807a 0x7643a481f9020a 0x11e034882e807b 0x31c0348033012d) (w 0xe404a80888067 0x1bfc019810b020e 0xce009813b007a 0xb404a82530075))) (q (q (w 0xee01180c70dfe 0x1d240ec810d07b9 0x1bfc01d810f001a 0x2e52006c0130276) (w 0xd44588a1d00c6 0x3d4024c00f0016 0x4c09d881d006a 0x45a027c3450016)) (q (w 0xffc0968b950ac6 0x237c42788ef1062 0x2140ba40558016 0x4e41b4815100f2) (w 0x57c2d780bf04ae 0x208c42088c50fc6 0x15e38180130ba6 0x1c5c1a9819d0271))))))) (q (q (q (q (q (q (w 0x2fd4366825700ce 0x11442880b30fa2 0x3d41ff8dcf152a 0x257c241805710a6) (w 0xa3402a87031242 0xf7406e83a10096 0x4340dc82010072 0x3240ec801100a6)) (q (w 0x1bfc0278749007e 0x4ec00585d307aa 0x36019800d0026 0x48c241885103d1) (w 0x8f41d080491242 0xcdc016881d01ca 0x17437f802b006a 0x1cc14988bd1162))) (q (q (w 0x540cb800b0ba6 0x3400981ad0276 0x3400380c4801b 0xea006c0130ba6) (w 0x4c09d8015802a 0xe2015c00d11f2 0x23b408680f5008e 0x14c37f80c7122e)) (q (w 0xd14460803f0022 0x4ec005802b101e 0x3600688f90026 0x2f401b816501f9) (w 0x11f404d807f0126 0x492015c01700ba 0x40c381805d01ee 0xd941af80d70a4a)))) (q (q (q (w 0xb628280130046 0x62406080d50031 0x6600085050ba6 0xce1f6850b1079) (w 0xde32682751091 0xee3f980231075 0x95a013c669004d 0x315201fc61103a6)) (q (w 0x43c081852501ee 0x1740128051077e 0x4c1a2800f0276 0xac4d28840804b) (w 0x4ec00685050002 0x10407e40458026 0x2f43688887011e 0x1ebc19883370efe))) (q (q (w 0x60c05f837f047a 0x17409d8421045a 0x2c00980010e06 0x23a45498841001a) (w 0x114381800d0002 0x941df8003021e 0x16d42804003868a 0xb408781ad0076)) (q (w 0x4ec02687970ef6 0x96009800d0006 0x74c07380bf15a5 0x18444ab89210752) (w 0x22f4458800b0e06 0x2c8a016c00d0b6a 0xa42a38041005e 0x1c1c5ef82850732))))) (q (q (q (q (w 0x10ec01f843f06d2 0xdfc4d884670872 0x184421080610306 0x34013805109d2) (w 0x7440e800b8016 0x22c445e802d1076 0x7600180130276 0x204a013ca9d0019)) (q (w 0xcc01b80270016 0x3400e803d035a 0x6401280130276 0x760018013001a) (w 0x6e282801b06bd 0x3400080271081 0x741af81ad0036 0xc009800d0a0a))) (q (q (w 0x44409a8b1c8007 0x1440ac805d0037 0x34009800111da 0x761df80730006) (w 0x203c07d800b105d 0x23b400e88c10046 0x236c00681590002 0x462001c003121e)) (q (w 0x1c009813b002a 0x2e6df8002800f 0x32aa003c345000d 0x2e001800b0782) (w 0x3c2e980311175 0x565728002801b 0x3400a823d01e1 0x22ea006c0070026)))) (q (q (q (w 0xd4006800317a6 0x3c00380130276 0x239c0978828803b 0xc4688005108e) (w 0x3c411e8015001e 0x4341ea803900d2 0x3fc00880c700a6 0x4ec003801d0dfe)) (q (w 0x2092002c00d0026 0x2445b80fb037a 0x23cc00188f51192 0x1c2e980050102) (w 0x67a002c00f0026 0x7c09d802b0bfa 0x4c00080d701a6 0xd1400285050006))) (q (q (w 0x1e00280130032 0x59402180170115 0x3340108847076a 0x239c028801a8013) (w 0x4c00380050002 0x3c02e83bf00e6 0x20a2005c0070016 0x241c45d80fb0012)) (q (w 0x400185d311a2 0x4ec0058007000a 0x1c2004c00f0026 0x19745ec83631096) (w 0x1c00180510012 0xa3c02c818a8013 0x23a409d868b0c22 0x197438182f117b2)))))) (q (w 0xc004800711ce 0x3c00280130002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h36 h44 h51 h58 h60 h63 h64 h75 h91 h100 h115 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u60 (R u51 (R u36 Z2655 36) 51) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u127 := (R u63 Z3211 63)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690981 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3927,(R u1 Z3 1),(R u1 Z3 1)⟩,Z823,(R u36 Z1727 36),Z2480⟩,⟨⟨(R Z192 u100 100),Z4014,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1065 85),(R u37 Z1971 37),Z2799⟩,⟨⟨Z497,Z4136,Z497,Z497⟩,Z1231,Z2168,Z3105⟩,⟨Z703,Z1532,Z2369,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3948,(R u1 Z37 1),(R u1 Z37 1)⟩,Z920,(R u51 (R u36 Z1773 36) 51),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z333,Z4039,Z333,Z333⟩,(R u85 Z1107 85),(R u36 Z2017 36),Z2859⟩,⟨Z516,Z1334,Z2253,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z752,Z1553,(R u63 Z2388 63),Z3611⟩⟩,⟨⟨⟨Z88,Z3970,Z88,Z88⟩,(R Z957 u27 27),(R u101 Z1889 101),Z2686⟩,⟨⟨Z400,Z4075,Z400,Z400⟩,(R u85 Z1166 85),Z2053,Z2910⟩,⟨Z609,(R u60 (R u28 Z1410 28) 60),(R u101 Z2317 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z786,(R u28 Z1611 28),Z2415,Z3810⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3991,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1025,(R u37 Z1913 37),Z2766⟩,⟨⟨Z466,Z4100,Z466,Z466⟩,Z1214,(R u121 Z2102 121),(R u121 Z2938 121)⟩,⟨Z656,Z1496,Z2346,Z3327⟩,⟨Z807,Z1656,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3932,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z836 1) 21),Z1737,Z2485⟩,⟨⟨Z284,Z4021,Z284,Z284⟩,(R u85 Z1073 85),(R u101 Z1985 101),Z2806⟩,⟨⟨Z501,Z4143,Z501,Z501⟩,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z713,Z1538,Z2373,Z3521⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,Z924,(R u51 Z1785 51),Z2588⟩,⟨⟨Z343,Z4044,Z343,Z343⟩,(R u85 Z1111 85),Z2025,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z525,(R Z1338 u92 92),(R (R Z2273 u100 100) u124 124),Z3200⟩,⟨Z760,(R u63 Z1569 63),(R u63 Z2392 63),Z3639⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3975,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u91 Z979 91),(R u101 Z1894 101),Z2700⟩,⟨⟨Z404,Z4083,Z404,Z404⟩,(R u85 Z1170 85),(R Z2060 u100 100),(R u57 Z2925 57)⟩,⟨(R (R Z615 u75 75) u92 92),(R u28 (R Z1415 u27 27) 28),Z2330,Z3310⟩,⟨Z790,Z1635,(R Z2429 u127 127),Z3854⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3997,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1034,(R u101 Z1936 101),Z2770⟩,⟨⟨Z475,Z4118,Z475,Z475⟩,Z1218,Z2117,(R u121 Z2942 121)⟩,⟨(R Z666 u69 69),Z1510,Z2351,Z3412⟩,⟨Z811,(R u37 (R u1 Z1666 1) 37),Z2465,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3938,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z862 65) 85),Z1758,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z289,Z4026,Z289,Z289⟩,(R u21 Z1080 21),(R u101 Z1995 101),(R u63 Z2814 63)⟩,⟨⟨Z505,Z4155,Z505,Z505⟩,(R u121 (R u91 Z1277 91) 121),Z2201,(R Z3155 u127 127)⟩,⟨Z719,Z1542,Z2377,Z3551⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3959,(R u65 Z65 65),(R u65 Z65 65)⟩,Z928,(R (R Z1815 u100 100) u115 115),Z2592⟩,⟨⟨(R Z350 u69 69),Z4065,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1130 21),(R u36 Z2030 36),Z2898⟩,⟨Z566,(R (R u91 (R Z1388 u75 75) 91) u92 92),(R u37 Z2278 37),Z3207⟩,⟨(R Z773 u75 75),Z1582,(R u63 Z2399 63),Z3666⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3981,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u28 Z997 28),(R u101 Z1901 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u1 Z414 1),Z4087,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1191,(R u57 Z2067 57),(R u121 Z2930 121)⟩,⟨Z621,(R u21 Z1462 21),Z2336,(R (R Z3315 u124 124) u127 127)⟩,⟨Z794,Z1642,(R Z2434 u127 127),Z3896⟩⟩,⟨⟨⟨Z173,Z4001,Z173,Z173⟩,(R Z1040 u92 92),(R u101 Z1940 101),Z2778⟩,⟨⟨Z480,Z4124,Z480,Z480⟩,Z1222,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2977 121)⟩,⟨Z671,Z1516,Z2358,Z3427⟩,⟨Z815,(R u101 (R u65 Z1692 65) 101),Z2471,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3943,(R u65 Z31 65),(R u65 Z31 65)⟩,Z883,(R Z1762 u100 100),Z2560⟩,⟨⟨(R Z297 u69 69),Z4032,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1103 85),(R u101 Z1999 101),(R u63 Z2826 63)⟩,⟨Z509,(R u28 Z1302 28),(R Z2220 u75 75),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z727,Z1546,Z2382,Z3598⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3964,(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z385,Z4070,Z385,Z385⟩,(R u21 Z1142 21),Z2046,Z2906⟩,⟨(R (R Z587 u44 44) u140 140),(R (R u91 (R Z1392 u75 75) 91) u92 92),(R u101 Z2307 101),(R u63 Z3231 63)⟩,⟨Z777,(R u91 Z1591 91),Z2404,Z3742⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1018,(R u37 Z1907 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z441 65),Z4094,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1201,(R u57 Z2080 57),(R u121 Z2934 121)⟩,⟨Z648,(R u85 Z1482 85),Z2342,Z3321⟩,⟨Z798,Z1652,Z2444,Z3900⟩⟩,⟨⟨⟨Z181,Z4008,Z181,Z181⟩,(R u85 Z1060 85),(R u37 Z1960 37),Z2793⟩,⟨⟨Z491,Z4129,Z491,Z491⟩,Z1227,Z2164,(R u121 Z2981 121)⟩,⟨Z698,Z1521,Z2365,Z3496⟩,⟨Z819,Z1712,Z2475,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3929,(R u1 Z7 1),(R u1 Z7 1)⟩,Z824,(R u36 Z1728 36),Z2482⟩,⟨⟨(R Z193 u100 100),Z4017,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1066 85),(R u37 Z1972 37),Z2802⟩,⟨⟨Z498,Z4137,Z498,Z498⟩,Z1232,Z2169,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z706,Z1533,Z2370,Z3506⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3950,(R u1 Z39 1),(R u1 Z39 1)⟩,Z921,(R u36 Z1774 36),Z2574⟩,⟨⟨Z334,Z4040,Z334,Z334⟩,(R u85 Z1108 85),Z2019,Z2862⟩,⟨Z517,(R Z1335 u92 92),Z2256,Z3188⟩,⟨Z753,(R u63 Z1557 63),Z2389,Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3971,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u91 Z967 91),(R u101 Z1890 101),(R (R (R Z2694 u100 100) u115 115) u124 124)⟩,⟨⟨Z401,Z4077,Z401,Z401⟩,(R u85 Z1167 85),Z2057,Z2911⟩,⟨(R (R Z612 u75 75) u92 92),(R u60 (R u28 Z1412 28) 60),(R u101 Z2322 101),Z3304⟩,⟨Z787,Z1614,Z2417,Z3816⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3992,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1027,(R u101 Z1932 101),Z2767⟩,⟨⟨Z469,Z4114,Z469,Z469⟩,Z1215,(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨Z657,Z1500,Z2347,Z3328⟩,⟨Z808,(R Z1657 u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3934,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z842 1) 21),Z1755,Z2486⟩,⟨⟨Z285,Z4023,Z285,Z285⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨Z502,Z4144,Z502,Z502⟩,(R u121 Z1268 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z714,Z1539,Z2374,Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3955,(R u65 Z62 65),(R u65 Z62 65)⟩,Z925,Z1809,Z2589⟩,⟨⟨Z344,Z4045,Z344,Z344⟩,(R u85 Z1112 85),Z2026,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z530,Z1339,(R (R Z2274 u100 100) u124 124),Z3204⟩,⟨Z770,(R u63 Z1573 63),(R u63 Z2394 63),Z3661⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3976,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z985 u115 115),(R u101 Z1895 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z405,Z4084,Z405,Z405⟩,(R u85 Z1171 85),(R Z2062 u100 100),(R u57 Z2926 57)⟩,⟨(R (R Z616 u75 75) u92 92),Z1447,Z2332,(R (R Z3311 u124 124) u127 127)⟩,⟨Z791,Z1636,(R Z2431 u127 127),Z3866⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3998,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1036 u92 92),(R u101 Z1937 101),Z2771⟩,⟨⟨Z477,Z4119,Z477,Z477⟩,Z1219,Z2135,(R u121 Z2943 121)⟩,⟨(R Z668 u69 69),Z1513,Z2353,Z3418⟩,⟨Z812,(R u37 (R u1 Z1672 1) 37),Z2467,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3940,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z868 65) 85),(R Z1759 u100 100),(R Z2537 u115 115)⟩,⟨⟨Z290,Z4028,Z290,Z290⟩,(R u21 Z1081 21),(R u101 Z1996 101),(R u63 Z2815 63)⟩,⟨⟨Z506,Z4158,Z506,Z506⟩,(R u121 Z1280 121),Z2217,Z3158⟩,⟨Z720,Z1543,Z2378,Z3560⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3961,(R u65 Z66 65),(R u65 Z66 65)⟩,Z929,(R u36 Z1819 36),Z2593⟩,⟨⟨(R Z352 u69 69),Z4066,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1131 21),Z2031,Z2901⟩,⟨Z567,(R (R u91 Z1389 91) u92 92),(R u37 Z2287 37),Z3208⟩,⟨Z774,(R u91 Z1584 91),Z2400,Z3668⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3982,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u28 Z1000 28),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u1 Z420 1),Z4088,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1192,(R u57 Z2070 57),(R u121 Z2931 121)⟩,⟨Z622,(R Z1470 u157 157),Z2339,Z3317⟩,⟨Z795,Z1646,Z2435,Z3897⟩⟩,⟨⟨⟨Z175,Z4002,Z175,Z175⟩,(R Z1041 u92 92),(R u101 Z1941 101),Z2790⟩,⟨⟨Z486,Z4125,Z486,Z486⟩,Z1223,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2978 121)⟩,⟨Z674,Z1518,Z2359,Z3430⟩,⟨Z816,(R u101 (R u65 Z1698 65) 101),Z2472,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3944,(R u65 Z32 65),(R u65 Z32 65)⟩,Z898,Z1765,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z298 u69 69),Z4035,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1104 85),Z2009,Z2842⟩,⟨Z510,Z1305,(R Z2221 u75 75),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z734,Z1547,(R u63 Z2385 63),Z3603⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3966,(R u65 Z70 65),(R u65 Z70 65)⟩,Z934,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z386,Z4071,Z386,Z386⟩,(R u21 Z1144 21),Z2047,Z2907⟩,⟨Z602,(R u91 (R Z1393 u75 75) 91),(R u101 Z2310 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z781,(R u91 Z1596 91),Z2409,Z3746⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3988,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1019,(R u37 Z1908 37),Z2753⟩,⟨⟨(R Z455 u75 75),Z4095,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1202,(R u121 Z2093 121),(R u121 Z2935 121)⟩,⟨Z650,(R u85 Z1487 85),Z2343,Z3322⟩,⟨Z804,(R Z1653 u92 92),Z2450,Z3901⟩⟩,⟨⟨⟨Z184,Z4009,Z184,Z184⟩,(R u85 Z1061 85),(R u37 Z1961 37),Z2794⟩,⟨⟨Z492,Z4131,Z492,Z492⟩,Z1228,Z2165,(R u121 Z2982 121)⟩,⟨Z700,Z1527,Z2366,Z3498⟩,⟨Z820,(R u36 Z1723 36),Z2476,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3930,(R u1 Z11 1),(R u1 Z11 1)⟩,Z827,Z1729,Z2483⟩,⟨⟨Z258,Z4019,Z258,Z258⟩,(R u85 Z1068 85),(R u37 Z1974 37),Z2803⟩,⟨⟨Z499,Z4139,Z499,Z499⟩,(R u57 Z1254 57),Z2170,(R u57 Z3111 57)⟩,⟨Z707,Z1536,Z2371,Z3517⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,Z922,(R u51 (R u36 Z1775 36) 51),Z2583⟩,⟨⟨Z335,Z4041,Z335,Z335⟩,(R u85 Z1109 85),(R u36 Z2022 36),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z519,(R Z1336 u92 92),Z2262,Z3196⟩,⟨Z754,(R u63 Z1562 63),(R u63 Z2390 63),Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3972,(R u1 Z91 1),(R u1 Z91 1)⟩,Z968,(R u101 Z1891 101),(R (R (R Z2697 u100 100) u115 115) u124 124)⟩,⟨⟨Z402,Z4081,Z402,Z402⟩,(R u85 Z1168 85),(R Z2058 u100 100),(R u57 Z2923 57)⟩,⟨(R Z613 u75 75),(R u60 (R u28 Z1413 28) 60),Z2325,Z3305⟩,⟨Z788,(R (R Z1630 u64 64) u160 160),Z2421,Z3817⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3995,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1028,(R u101 Z1933 101),Z2768⟩,⟨⟨Z472,Z4115,Z472,Z472⟩,Z1216,(R u121 Z2109 121),(R u121 Z2940 121)⟩,⟨Z660,Z1504,Z2348,Z3352⟩,⟨Z809,(R Z1658 u92 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3935,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z847 1) 21),Z1756,Z2487⟩,⟨⟨Z287,Z4024,Z287,Z287⟩,Z1076,(R u101 Z1987 101),(R u51 Z2812 51)⟩,⟨⟨Z503,Z4146,Z503,Z503⟩,(R u121 Z1271 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨Z715,Z1540,Z2375,Z3525⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3956,(R u65 Z63 65),(R u65 Z63 65)⟩,Z926,(R (R Z1812 u100 100) u115 115),Z2590⟩,⟨⟨Z346,Z4046,Z346,Z346⟩,Z1128,(R u36 Z2028 36),Z2888⟩,⟨(R Z533 u27 27),(R Z1340 u92 92),(R (R Z2275 u100 100) u124 124),Z3205⟩,⟨(R Z771 u75 75),(R Z1574 u27 27),Z2395,Z3663⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3977,(R u1 Z104 1),(R u1 Z104 1)⟩,Z989,(R u101 Z1896 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z406,Z4085,Z406,Z406⟩,Z1180,(R Z2063 u100 100),(R u57 Z2928 57)⟩,⟨(R Z617 u92 92),(R u21 Z1449 21),Z2333,(R (R Z3312 u124 124) u127 127)⟩,⟨Z792,Z1640,(R Z2432 u127 127),Z3868⟩⟩,⟨⟨⟨Z162,Z3999,Z162,Z162⟩,(R Z1037 u92 92),(R u101 Z1938 101),Z2776⟩,⟨⟨Z478,Z4120,Z478,Z478⟩,Z1220,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨(R Z669 u69 69),Z1514,Z2354,Z3420⟩,⟨Z813,(R u37 (R u1 Z1677 1) 37),Z2468,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3941,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z873 65) 85),(R Z1760 u100 100),Z2541⟩,⟨⟨Z293,Z4029,Z293,Z293⟩,(R u21 Z1083 21),(R u101 Z1997 101),(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨Z507,Z4159,Z507,Z507⟩,Z1288,(R Z2218 u75 75),Z3166⟩,⟨Z723,Z1544,Z2379,Z3561⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3962,(R u65 Z67 65),(R u65 Z67 65)⟩,Z930,(R u36 Z1822 36),(R u51 Z2606 51)⟩,⟨⟨Z353,Z4068,Z353,Z353⟩,(R u21 Z1133 21),Z2035,Z2902⟩,⟨Z570,(R (R u91 (R Z1390 u75 75) 91) u92 92),(R Z2299 u173 173),Z3209⟩,⟨(R Z775 u75 75),(R u91 Z1585 91),(R u63 Z2401 63),Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3983,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1012 u52 52) u148 148),Z1905,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z429 u137 137),Z4092,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1196,(R u57 Z2074 57),(R u121 Z2932 121)⟩,⟨Z645,(R u85 Z1475 85),Z2340,Z3318⟩,⟨Z796,Z1647,Z2437,Z3898⟩⟩,⟨⟨⟨Z178,Z4006,Z178,Z178⟩,(R u21 Z1045 21),Z1958,Z2791⟩,⟨⟨Z488,Z4127,Z488,Z488⟩,Z1225,Z2156,(R u121 Z2979 121)⟩,⟨(R Z692 u142 142),Z1519,Z2361,Z3470⟩,⟨Z817,(R u101 (R u65 Z1703 65) 101),Z2473,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3946,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z901,(R u36 Z1770 36),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z331,Z4036,Z331,Z331⟩,(R u85 Z1105 85),Z2011,(R (R Z2854 u115 115) u127 127)⟩,⟨Z511,(R (R Z1313 u58 58) u154 154),(R Z2222 u75 75),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z737,Z1550,Z2386,Z3608⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3967,(R u65 Z71 65),(R u65 Z71 65)⟩,Z936,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z391,Z4073,Z391,Z391⟩,(R u85 Z1156 85),Z2051,Z2908⟩,⟨Z604,(R u60 (R u28 Z1407 28) 60),(R u101 Z2311 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z783,(R Z1603 u127 127),Z2412,Z3752⟩⟩,⟨⟨⟨Z141,Z3989,Z141,Z141⟩,Z1021,(R u37 Z1910 37),Z2764⟩,⟨⟨Z459,Z4096,Z459,Z459⟩,Z1203,(R u121 Z2096 121),(R u121 Z2936 121)⟩,⟨Z651,(R u85 Z1488 85),Z2344,Z3323⟩,⟨Z805,(R Z1654 u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3903⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4010,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1062 85),(R u37 Z1969 37),Z2796⟩,⟨⟨Z495,Z4133,Z495,Z495⟩,Z1229,Z2166,(R Z2998 u124 124)⟩,⟨Z701,Z1529,Z2367,Z3500⟩,⟨Z821,(R u36 Z1724 36),Z2477,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3931,(R u1 Z16 1),(R u1 Z16 1)⟩,Z830,Z1732,Z2484⟩,⟨⟨Z261,Z4020,Z261,Z261⟩,(R u85 Z1069 85),(R Z1983 u167 167),Z2804⟩,⟨⟨Z500,Z4142,Z500,Z500⟩,(R Z1256 u27 27),Z2188,(R u57 Z3112 57)⟩,⟨Z710,Z1537,Z2372,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,Z923,(R u51 Z1782 51),Z2586⟩,⟨⟨Z336,Z4042,Z336,Z336⟩,(R u85 Z1110 85),(R u36 Z2023 36),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z521,(R Z1337 u92 92),(R (R Z2270 u100 100) u124 124),Z3198⟩,⟨Z759,(R u63 Z1563 63),Z2391,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3973,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z970 91),(R u101 Z1892 101),(R (R (R Z2698 u100 100) u115 115) u124 124)⟩,⟨⟨Z403,Z4082,Z403,Z403⟩,(R u85 Z1169 85),(R Z2059 u100 100),(R u57 Z2924 57)⟩,⟨(R (R Z614 u75 75) u92 92),(R u60 (R u28 Z1414 28) 60),Z2329,Z3306⟩,⟨Z789,Z1634,Z2426,Z3823⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3996,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1031,(R u101 Z1934 101),Z2769⟩,⟨⟨Z474,Z4116,Z474,Z474⟩,Z1217,Z2112,(R u121 Z2941 121)⟩,⟨(R Z665 u69 69),Z1507,Z2349,Z3357⟩,⟨Z810,Z1659,Z2464,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3936,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z849 1) 21),Z1757,Z2488⟩,⟨⟨Z288,Z4025,Z288,Z288⟩,(R u21 Z1077 21),(R u101 Z1988 101),(R u51 Z2813 51)⟩,⟨⟨Z504,Z4154,Z504,Z504⟩,(R u121 (R u91 Z1274 91) 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨Z718,Z1541,Z2376,Z3545⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3957,(R u65 Z64 65),(R u65 Z64 65)⟩,Z927,(R (R Z1814 u100 100) u115 115),Z2591⟩,⟨⟨(R Z349 u69 69),Z4048,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1129,(R u36 Z2029 36),Z2897⟩,⟨Z565,(R u91 Z1385 91),Z2276,Z3206⟩,⟨(R Z772 u75 75),(R u91 Z1580 91),(R u63 Z2398 63),Z3665⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3979,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u28 Z991 28),(R u101 Z1898 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u1 Z408 1),Z4086,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,Z2064,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z619,(R u21 Z1458 21),Z2335,(R (R Z3313 u124 124) u127 127)⟩,⟨Z793,Z1641,(R Z2433 u127 127),Z3895⟩⟩,⟨⟨⟨Z172,Z4000,Z172,Z172⟩,(R Z1039 u92 92),(R u101 Z1939 101),Z2777⟩,⟨⟨Z479,Z4122,Z479,Z479⟩,Z1221,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2945 121)⟩,⟨(R Z670 u69 69),Z1515,Z2356,Z3424⟩,⟨Z814,(R u37 (R u1 Z1678 1) 37),Z2470,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3942,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z875 65) 85),(R Z1761 u100 100),Z2547⟩,⟨⟨(R Z296 u69 69),Z4030,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1085 21),(R u101 Z1998 101),(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨Z508,Z4163,Z508,Z508⟩,Z1294,(R Z2219 u75 75),Z3178⟩,⟨Z724,Z1545,Z2381,Z3581⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3963,(R u65 Z68 65),(R u65 Z68 65)⟩,Z931,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u51 Z2610 51)⟩,⟨⟨Z383,Z4069,Z383,Z383⟩,(R u21 Z1140 21),Z2045,Z2903⟩,⟨(R u28 Z579 28),(R (R u91 (R Z1391 u75 75) 91) u92 92),(R u101 Z2304 101),Z3210⟩,⟨(R Z776 u75 75),Z1587,(R u63 Z2402 63),Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3984,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1016,(R u37 Z1906 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z437 65),Z4093,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1197,(R u57 Z2076 57),(R u121 Z2933 121)⟩,⟨Z647,(R u85 Z1481 85),Z2341,Z3319⟩,⟨Z797,Z1648,Z2439,Z3899⟩⟩,⟨⟨⟨Z179,Z4007,Z179,Z179⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1959 37),Z2792⟩,⟨⟨Z489,Z4128,Z489,Z489⟩,Z1226,Z2161,(R u121 Z2980 121)⟩,⟨(R Z697 u142 142),Z1520,Z2362,Z3495⟩,⟨Z818,(R u101 (R u65 Z1704 65) 101),Z2474,Z3921⟩⟩⟩,⟨⟨⟨⟨Z35,Z3947,Z35,Z35⟩,Z904,(R u51 (R u36 Z1771 36) 51),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z332,Z4037,Z332,Z332⟩,(R u85 Z1106 85),(R u36 Z2016 36),(R (R Z2858 u115 115) u127 127)⟩,⟨Z513,Z1331,Z2250,(R (R Z3182 u64 64) u190 190)⟩,⟨Z743,Z1551,Z2387,Z3609⟩⟩,⟨⟨⟨Z87,Z3968,Z87,Z87⟩,(R u51 Z955 51),(R u37 (R Z1888 u5 5) 37),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z397,Z4074,Z397,Z397⟩,(R u85 Z1157 85),Z2052,Z2909⟩,⟨Z606,(R u60 (R u28 Z1409 28) 60),(R u101 Z2313 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z784,Z1606,Z2413,Z3756⟩⟩,⟨⟨⟨Z146,Z3990,Z146,Z146⟩,Z1022,(R u37 Z1911 37),Z2765⟩,⟨⟨Z463,Z4099,Z463,Z463⟩,Z1213,(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨Z654,(R u85 Z1490 85),Z2345,Z3325⟩,⟨Z806,(R Z1655 u92 92),(R (R Z2457 u44 44) u176 176),Z3904⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4013,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1064 85),(R u37 Z1970 37),Z2797⟩,⟨⟨Z496,Z4135,Z496,Z496⟩,Z1230,Z2167,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z702,Z1530,Z2368,Z3501⟩,⟨Z822,(R u36 Z1726 36),Z2478,Z3926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
