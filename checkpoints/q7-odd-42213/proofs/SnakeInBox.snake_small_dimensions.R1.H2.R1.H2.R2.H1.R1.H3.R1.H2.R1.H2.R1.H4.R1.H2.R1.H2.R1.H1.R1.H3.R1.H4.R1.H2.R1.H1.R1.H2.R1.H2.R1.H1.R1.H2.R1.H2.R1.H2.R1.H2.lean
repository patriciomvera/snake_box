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
private def s2647172 : Store4 := (node (node (node (node (node (lf 1106053) (lf 647239) (lf 1474627) (lf 1106053)) (node (lf 117110136283269) (lf 1108007568621101266) (lf 117110136283269) (lf 117110136283269)) (node (lf 8412526040113556504708) (lf 139104396091621) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99517749035156) (lf 3441009) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 11074183301) (lf 1925339) (lf 131954281152576) (lf 11074183301)) (node (lf 981886983818403986) (lf 139103053766869) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1044928033423917192) (lf 2023651) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12819325083) (lf 86871619387416) (lf 12819325083) (lf 12819325083))) (node (node (lf 84122371432581) (lf 14966972615) (lf 15772336214) (lf 84122371432581)) (node (lf 53330676293661) (lf 123710025162959) (lf 53330676293661) (lf 53330676293661)) (node (lf 11879702695) (lf 1153060609606779068) (lf 11879702695) (lf 11879702695)) (node (lf 4362592287) (lf 105563585773596) (lf 4362592287) (lf 4362592287))) (node (node (lf 7674638256168252850312) (lf 14430150867) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 123705863905425) (lf 9445746396616225063072) (lf 123705863905425) (lf 123705863905425)) (node (lf 97318390276241) (lf 3424585) (lf 97318390276241) (lf 97318390276241)) (node (lf 106115557105825) (lf 15033720928) (lf 106115557105825) (lf 106115557105825)))) (node (node (node (lf 1204359) (lf 180325276237892) (lf 15033860192) (lf 1204359)) (node (lf 119307817394325) (lf 123709622509781) (lf 119307817394325) (lf 119307817394325)) (node (lf 11342766215) (lf 8855504637150434525356) (lf 11342766215) (lf 11342766215)) (node (lf 12752142502) (lf 3359103) (lf 12752142502) (lf 12752142502))) (node (node (lf 11208302727) (lf 15906513101) (lf 15033983072) (lf 11208302727)) (node (lf 122608365592719) (lf 139103322218653) (lf 122608365592719) (lf 122608365592719)) (node (lf 1532077) (lf 2056403) (lf 1532077) (lf 1532077)) (node (lf 139101174472891) (lf 105563317338136) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 756683911430455428) (lf 14966972559) (lf 16913268832) (lf 756683911430455428)) (node (lf 88521357631641) (lf 1008928926708908190) (lf 88521357631641) (lf 88521357631641)) (node (lf 16040452263) (lf 25636487230) (lf 16040452263) (lf 16040452263)) (node (lf 12953575583) (lf 92369580261406) (lf 12953575583) (lf 12953575583))) (node (node (lf 945853788618653843) (lf 14430134419) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1351843) (lf 1062977070778040484) (lf 1351843) (lf 1351843)) (node (lf 106114751733905) (lf 3473751) (lf 106114751733905) (lf 106114751733905)) (node (lf 1153027620231151776) (lf 2064547) (lf 1153027620231151776) (lf 1153027620231151776)))) (node (node (node (lf 1597587) (lf 1695949) (lf 16107602032) (lf 1597587)) (node (lf 118757994471572) (lf 123159866671256) (lf 118757994471572) (lf 118757994471572)) (node (lf 2751782921) (lf 131407344681134) (lf 2751782921) (lf 2751782921)) (node (lf 16510337190) (lf 85771570872336) (lf 16510337190) (lf 16510337190))) (node (node (lf 13356032135) (lf 15906611405) (lf 14363033686) (lf 13356032135)) (node (lf 999903581552459918) (lf 8265136760400524181660) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1925307) (lf 1126035161941164210) (lf 1925307) (lf 1925307)) (node (lf 139101174472885) (lf 123155503644696) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 96217938927759) (lf 6510223377) (lf 16108052592) (lf 96217938927759)) (node (lf 123705863954585) (lf 1585320401323032608) (lf 123705863954585) (lf 123705863954585)) (node (lf 62126769446929) (lf 141304224686273) (lf 62126769446929) (lf 62126769446929)) (node (lf 864796144299262110) (lf 15302115358) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 117110136283283) (lf 990910679573217428) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517413531813) (lf 24025546790) (lf 99517413531813) (lf 99517413531813)) (node (lf 8855234388183685070992) (lf 3440993) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1630403) (lf 14228455464) (lf 1630403) (lf 1630403)))) (node (node (node (lf 11074084997) (lf 1695939) (lf 117660629778496) (lf 11074084997)) (node (lf 120407194837147) (lf 9224371956933029675162) (lf 120407194837147) (lf 120407194837147)) (node (lf 128104447385737) (lf 8892402629997261095088) (lf 128104447385737) (lf 128104447385737)) (node (lf 335897) (lf 105562780467216) (lf 335897) (lf 335897))) (node (node (lf 2751602697) (lf 7449747535) (lf 16107864176) (lf 2751602697)) (node (lf 53328528793617) (lf 53332690001951) (lf 53328528793617) (lf 53328528793617)) (node (lf 12684992677) (lf 1135045110511911098) (lf 12684992677) (lf 12684992677)) (node (lf 139100905971885) (lf 16912678936) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 6493974569610265067656) (lf 123709085556881) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 123705863938201) (lf 141302345474209) (lf 123705863938201) (lf 123705863938201)) (node (lf 106114751783057) (lf 141303352131776) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115691421857) (lf 12886237248) (lf 106115691421857) (lf 106115691421857))) (node (node (lf 117108257235077) (lf 1761367) (lf 117108257235077) (lf 117108257235077)) (node (lf 125906229502117) (lf 1941739) (lf 125906229502117) (lf 125906229502117)) (node (lf 1532083) (lf 3424615) (lf 1532083) (lf 1532083)) (node (lf 125908377247941) (lf 15771959336) (lf 125908377247941) (lf 125908377247941))))) (node (node (node (node (lf 1204357) (lf 712775) (lf 1597620) (lf 1204357)) (node (lf 6641530511650192507012) (lf 1108004270019068102) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1368103) (lf 139104396091565) (lf 1368103) (lf 1368103)) (node (lf 846776247694688404) (lf 3457393) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 13221666949) (lf 1053962173398220994) (lf 16913006656) (lf 13221666949)) (node (lf 1286173) (lf 123709890928845) (lf 1286173) (lf 1286173)) (node (lf 1044931881915957384) (lf 2023635) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1548349) (lf 10939990040) (lf 1548349) (lf 1548349))) (node (node (lf 92918464454789) (lf 16040714439) (lf 16913186902) (lf 92918464454789)) (node (lf 53328528744465) (lf 122610245099679) (lf 53328528744465) (lf 53328528744465)) (node (lf 12819243183) (lf 1139548160517701820) (lf 12819243183) (lf 12819243183)) (node (lf 12953575611) (lf 13087506460) (lf 12953575611) (lf 12953575611))) (node (node (lf 7674638256168252833928) (lf 14698586323) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 123708011454617) (lf 1053967672365564066) (lf 123708011454617) (lf 123708011454617)) (node (lf 132503030833321) (lf 3293515) (lf 132503030833321) (lf 132503030833321)) (node (lf 141300197728417) (lf 1867939) (lf 141300197728417) (lf 141300197728417)))) (node (node (node (lf 1335431) (lf 180324605132808) (lf 1867956) (lf 1335431)) (node (lf 119307280490633) (lf 119311441764505) (lf 119307280490633) (lf 119307280490633)) (node (lf 11745419399) (lf 1957999) (lf 11745419399) (lf 11745419399)) (node (lf 135252682358950) (lf 3383707) (lf 135252682358950) (lf 135252682358950))) (node (node (lf 13355786375) (lf 14832738501) (lf 1867971) (lf 13355786375)) (node (lf 999887088878043278) (lf 139103053717709) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1532079) (lf 2056371) (lf 1532079) (lf 1532079)) (node (lf 139100906021045) (lf 13087473688) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 112711552868493) (lf 8781650092566125265038) (lf 1925348) (lf 112711552868493)) (node (lf 106113677910173) (lf 1843297) (lf 106113677910173) (lf 106113677910173)) (node (lf 16040452239) (lf 25636356158) (lf 16040452239) (lf 16040452239)) (node (lf 106115691307167) (lf 12080889886) (lf 106115691307167) (lf 106115691307167))) (node (node (lf 99516071190675) (lf 8043744303020015894674) (lf 99516071190675) (lf 99516071190675)) (node (lf 1368227) (lf 1062975421309026468) (lf 1368227) (lf 1368227)) (node (lf 132504104607913) (lf 3490135) (lf 132504104607913) (lf 132504104607913)) (node (lf 1153027620231053472) (lf 12080971816) (lf 1153027620231053472) (lf 1153027620231053472)))) (node (node (node (lf 873787397950718084) (lf 1679555) (lf 2064564) (lf 873787397950718084)) (node (lf 118757524668552) (lf 1794139) (lf 118757524668552) (lf 118757524668552)) (node (lf 92919941079177) (lf 1974385) (lf 92919941079177) (lf 92919941079177)) (node (lf 135252682358950) (lf 86871082516496) (lf 135252682358950) (lf 135252682358950))) (node (node (lf 891803995215036551) (lf 14832738445) (lf 15034122336) (lf 891803995215036551)) (node (lf 1318945) (lf 9298167940976811278492) (lf 1318945) (lf 1318945)) (node (lf 1053944579064430754) (lf 2023639) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 106115557073053) (lf 15302066200) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 113810124972175) (lf 7583965201) (lf 2064619) (lf 113810124972175)) (node (lf 106113677910161) (lf 123710025212065) (lf 106113677910161) (lf 106113677910161)) (node (lf 106114751783081) (lf 141304224555201) (lf 106114751783081) (lf 106114751783081)) (node (lf 1581121) (lf 16912728094) (lf 1581121) (lf 1581121))) (node (node (lf 99516339658901) (lf 972894631594852500) (lf 99516339658901) (lf 99516339658901)) (node (lf 125905692598437) (lf 132506789388457) (lf 125905692598437) (lf 125905692598437)) (node (lf 1482931) (lf 3473761) (lf 1482931) (lf 1482931)) (node (lf 1728707) (lf 117659019165736) (lf 1728707) (lf 1728707)))) (node (node (node (lf 13221568645) (lf 1794255) (lf 123158187999296) (lf 13221568645)) (node (lf 120407194820755) (lf 1810525) (lf 120407194820755) (lf 120407194820755)) (node (lf 128104984289417) (lf 9445818464107209818288) (lf 128104984289417) (lf 128104984289417)) (node (lf 171528109228056) (lf 14228258832) (lf 171528109228056) (lf 171528109228056))) (node (node (lf 84122371432583) (lf 14027448519) (lf 2064596) (lf 84122371432583)) (node (lf 53330676293663) (lf 6510338079) (lf 53330676293663) (lf 53330676293663)) (node (lf 11611185293) (lf 141304224522429) (lf 11611185293) (lf 11611185293)) (node (lf 139100905971869) (lf 86871887822876) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 7674566190327676371080) (lf 132505178579089) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 106113677893777) (lf 141302345441489) (lf 106113677893777) (lf 106113677893777)) (node (lf 132504104607919) (lf 3309881) (lf 132504104607919) (lf 132504104607919)) (node (lf 141300197744829) (lf 1597603) (lf 141300197744829) (lf 141300197744829))) (node (node (lf 117110136316053) (lf 188022797295686) (lf 117110136316053) (lf 117110136316053)) (node (lf 125906229436549) (lf 1958123) (lf 125906229436549) (lf 125906229436549)) (node (lf 1466515) (lf 3457383) (lf 1466515) (lf 1466515)) (node (lf 125908377182341) (lf 131952670539816) (lf 125908377182341) (lf 125908377182341))))) (node (node (node (node (lf 1335429) (lf 118211393151111) (lf 1736884) (lf 1335429)) (node (lf 7822122132367603810436) (lf 1108007568621101254) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745435815) (lf 139104127590605) (lf 11745435815) (lf 11745435815)) (node (lf 103366241058964) (lf 3482023) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 13221798021) (lf 14027432133) (lf 1736899) (lf 13221798021)) (node (lf 121508719763613) (lf 139103322218709) (lf 121508719763613) (lf 121508719763613)) (node (lf 1044931881915941000) (lf 2023603) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 106115557187765) (lf 92369177608216) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 92919001325701) (lf 13893165199) (lf 15302656096) (lf 92919001325701)) (node (lf 53330676293657) (lf 122609976598687) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819226791) (lf 1153060608667254972) (lf 12819226791) (lf 12819226791)) (node (lf 106115691405471) (lf 14228357148) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 10403094675) (lf 14295916691) (lf 10403094675) (lf 10403094675)) (node (lf 123708011454609) (lf 130307497435301) (lf 123708011454609) (lf 123708011454609)) (node (lf 106114751766673) (lf 3359063) (lf 106114751766673) (lf 106114751766673)) (node (lf 869299194305052832) (lf 1925283) (lf 869299194305052832) (lf 869299194305052832)))) (node (node (node (lf 1597575) (lf 180325276237832) (lf 1474667) (lf 1597575)) (node (lf 119307817394313) (lf 123709622509721) (lf 119307817394313) (lf 119307817394313)) (node (lf 783718705347707014) (lf 925807) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 16510337202) (lf 3441023) (lf 16510337202) (lf 16510337202))) (node (node (lf 11208351879) (lf 15906480325) (lf 1925315) (lf 11208351879)) (node (lf 999903581619609754) (lf 139103053717661) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1925295) (lf 1859763) (lf 1925295) (lf 1925295)) (node (lf 106115557138605) (lf 14228324376) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 918828892453707908) (lf 1712209) (lf 16107995248) (lf 918828892453707908)) (node (lf 88521357598865) (lf 1585320401457348640) (lf 88521357598865) (lf 88521357598865)) (node (lf 1450033) (lf 210014103650366) (lf 1450033) (lf 1450033)) (node (lf 12819325087) (lf 105563719991326) (lf 12819325087) (lf 12819325087))) (node (node (lf 117108257235091) (lf 121510330671253) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466531) (lf 1062977070777794724) (lf 1466531) (lf 1466531)) (node (lf 132503030800529) (lf 3318163) (lf 132503030800529) (lf 132503030800529)) (node (lf 1153027620096835744) (lf 105564391079976) (lf 1153027620096835744) (lf 1153027620096835744)))) (node (node (node (lf 9463472261) (lf 1794253) (lf 13087801408) (lf 9463472261)) (node (lf 118757994471560) (lf 14967087323) (lf 118757994471560) (lf 118757994471560)) (node (lf 128104447402149) (lf 1657386792661942320) (lf 128104447402149) (lf 128104447402149)) (node (lf 532521) (lf 92368640737296) (lf 532521) (lf 532521))) (node (node (lf 1122313) (lf 15906480269) (lf 1867988) (lf 1122313)) (node (lf 53328528793629) (lf 1826911) (lf 53328528793629) (lf 53328528793629)) (node (lf 11879686309) (lf 16980599003) (lf 11879686309) (lf 11879686309)) (node (lf 139101174472877) (lf 15771828248) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 927837191354318991) (lf 62128917192721) (lf 16913399920) (lf 927837191354318991)) (node (lf 123708011454623) (lf 141302345490593) (lf 123708011454623) (lf 123708011454623)) (node (lf 97318524493969) (lf 141303419248833) (lf 97318524493969) (lf 97318524493969)) (node (lf 4362592305) (lf 11275624488) (lf 4362592305) (lf 4362592305))) (node (node (lf 117108525703317) (lf 990909030104334484) (lf 117108525703317) (lf 117108525703317)) (node (lf 99517145063557) (lf 16108036324) (lf 99517145063557) (lf 99517145063557)) (node (lf 12550840499) (lf 3514795) (lf 12550840499) (lf 12550840499)) (node (lf 1859779) (lf 123156577386536) (lf 1859779) (lf 1859779)))) (node (node (node (lf 11074117765) (lf 1925327) (lf 15302393920) (lf 11074117765)) (node (lf 837756402579759250) (lf 53332555702301) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 792726454291169416) (lf 9445818463007429755056) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12819341499) (lf 15302000656) (lf 12819341499) (lf 12819341499))) (node (node (lf 92918464454791) (lf 14966989007) (lf 123159664394326) (lf 92918464454791)) (node (lf 53328528777241) (lf 6376054815) (lf 53328528777241) (lf 53328528777241)) (node (lf 15906218149) (lf 1153060609606910172) (lf 15906218149) (lf 15906218149)) (node (lf 9298023808194401632412) (lf 10940022812) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 7674638247921714299016) (lf 1008921229322190992) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 123708011454621) (lf 8302034753247350751392) (lf 123708011454621) (lf 123708011454621)) (node (lf 132503030849681) (lf 3473729) (lf 132503030849681) (lf 132503030849681)) (node (lf 141300197744817) (lf 1736867) (lf 141300197744817) (lf 141300197744817))) (node (node (lf 117108525670533) (lf 122610110881991) (lf 117108525670533) (lf 117108525670533)) (node (lf 6641602578041397330052) (lf 1925347) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 103366241173668) (lf 3506535) (lf 103366241173668) (lf 103366241173668)) (node (lf 1026932878448541828) (lf 16912810024) (lf 1026932878448541828) (lf 1026932878448541828))))) (node (node (node (node (lf 1597573) (lf 113263053914246) (lf 14362771542) (lf 1597573)) (node (lf 1253401) (lf 1108007568553951430) (lf 1253401) (lf 1253401)) (node (lf 96218610196615) (lf 139104127590573) (lf 96218610196615) (lf 96218610196615)) (node (lf 16577454247) (lf 3449251) (lf 16577454247) (lf 16577454247))) (node (node (lf 9597689991) (lf 14832771277) (lf 14362894422) (lf 9597689991)) (node (lf 122608365609119) (lf 139103322218701) (lf 122608365609119) (lf 122608365609119)) (node (lf 1433773) (lf 2056419) (lf 1433773) (lf 1433773)) (node (lf 106115557187741) (lf 12080840728) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 92919001391241) (lf 16040845519) (lf 15772418144) (lf 92919001391241)) (node (lf 53330676293649) (lf 1008928926708973774) (lf 53330676293649) (lf 53330676293649)) (node (lf 11745419407) (lf 25636487262) (lf 11745419407) (lf 11745419407)) (node (lf 12953575599) (lf 16912711708) (lf 12953575599) (lf 12953575599))) (node (node (lf 14161191059) (lf 14698602707) (lf 14161191059) (lf 14161191059)) (node (lf 8264866511433774596240) (lf 1062977070778040516) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 132504104607917) (lf 3424599) (lf 132504104607917) (lf 132504104607917)) (node (lf 1153027620231151792) (lf 16107462768) (lf 1153027620231151792) (lf 1153027620231151792)))) (node (node (node (lf 1335443) (lf 12175328519692063703106) (lf 1925300) (lf 1335443)) (node (lf 87971199090824) (lf 123709622493337) (lf 87971199090824) (lf 87971199090824)) (node (lf 1384489) (lf 132507191861423) (lf 1384489) (lf 1384489)) (node (lf 16510238886) (lf 3506559) (lf 16510238886) (lf 16510238886))) (node (node (lf 13355835527) (lf 13758931085) (lf 2064579) (lf 13355835527)) (node (lf 999903581619609742) (lf 139103053652125) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1532067) (lf 1728691) (lf 1532067) (lf 1532067)) (node (lf 106115557138589) (lf 117657945423896) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 96216999387271) (lf 7584096337) (lf 2064612) (lf 96216999387271)) (node (lf 106113677910169) (lf 1585320401457250336) (lf 106113677910169) (lf 106113677910169)) (node (lf 62125695639569) (lf 141304224686305) (lf 62125695639569) (lf 62125695639569)) (node (lf 12819226783) (lf 14228373534) (lf 12819226783) (lf 12819226783))) (node (node (lf 117108525670547) (lf 990910679573217476) (lf 117108525670547) (lf 117108525670547)) (node (lf 1859747) (lf 24025874502) (lf 1859747) (lf 1859747)) (node (lf 132504104607889) (lf 3375457) (lf 132504104607889) (lf 132504104607889)) (node (lf 1614019) (lf 13087604776) (lf 1614019) (lf 1614019)))) (node (node (node (lf 10000343173) (lf 1925325) (lf 14228652096) (lf 10000343173)) (node (lf 972865490711117960) (lf 14832853147) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 97318121808009) (lf 9445818464107210014896) (lf 97318121808009) (lf 97318121808009)) (node (lf 532505) (lf 12080775184) (lf 532505) (lf 532505))) (node (node (lf 1677860873) (lf 5436465223) (lf 1925332) (lf 1677860873)) (node (lf 53328528793625) (lf 6510338135) (lf 53328528793625) (lf 53328528793625)) (node (lf 15906250925) (lf 16980598971) (lf 15906250925) (lf 15906250925)) (node (lf 139101174472861) (lf 131951596797976) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 927837191354310790) (lf 132505178595473) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 106113677893785) (lf 123709890896033) (lf 106113677893785) (lf 106113677893785)) (node (lf 132503030849705) (lf 141304157569248) (lf 132503030849705) (lf 132503030849705)) (node (lf 11806208975238779502624) (lf 1474723) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 99516071190661) (lf 990910679573102740) (lf 99516071190661) (lf 99516071190661)) (node (lf 125906229469349) (lf 16108036264) (lf 125906229469349) (lf 125906229469349)) (node (lf 12148170899) (lf 3359079) (lf 12148170899) (lf 12148170899)) (node (lf 1613893) (lf 15302197288) (lf 1613893) (lf 1613893)))) (node (node (node (lf 13221601413) (lf 1794243) (lf 15772155968) (lf 13221601413)) (node (lf 981886983952629915) (lf 139103322218715) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1044931881915957412) (lf 2056439) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12685107355) (lf 16912613392) (lf 12685107355) (lf 12685107355))) (node (node (lf 92919001325703) (lf 16040730831) (lf 15302574166) (lf 92919001325703)) (node (lf 53328528777233) (lf 123710025195735) (lf 53328528777233) (lf 53328528777233)) (node (lf 15906349229) (lf 1153060609606910140) (lf 15906349229) (lf 15906349229)) (node (lf 1564735) (lf 12080873500) (lf 1564735) (lf 1564735))) (node (node (lf 7674638256168252850316) (lf 1080978823360118928) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 106113677861009) (lf 9445746397716005191840) (lf 106113677861009) (lf 106113677861009)) (node (lf 106114751766697) (lf 3375433) (lf 106114751766697) (lf 106114751766697)) (node (lf 141300197744801) (lf 14362632278) (lf 141300197744801) (lf 141300197744801))) (node (node (lf 117110136348821) (lf 999917878962176198) (lf 117110136348821) (lf 117110136348821)) (node (lf 8412490009117514285188) (lf 2056427) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103366241173652) (lf 3375473) (lf 103366241173652) (lf 103366241173652)) (node (lf 1630279) (lf 12886376512) (lf 1630279) (lf 1630279))))))
set_option maxRecDepth 65536 in
private def p2647172 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a22bc20304f5 0x64222cc03b0082 0x6320c4c189064a 0x6bc0bf419182e6) (w 0x11761c5836488b7 0xc341a4445f86be 0xcf419482708693 0x1ac03b801288c3)) (q (w 0x11961c5838888c7 0x9fe13f83230509 0x119e20983010815 0x72c09944698822) (w 0x1ec13841c5838a 0xfc414783f48397 0x11b61c5836e88d7 0x11b41b2446f8712))) (q (q (w 0xccc0c6436584f6 0x3dc225813288db 0x11ce074847181e2 0xf161df807b0789) (w 0x7b223ac15f0265 0x1ec1f5447782d6 0xe2c1bf447987e2 0x11f6180834488f7)) (q (w 0x11fe208807b0871 0x5fa240c109031d 0xd02241c07102ee 0x98413844858362) (w 0x12260848188890f 0xcdc099448b8392 0x1cc03a8404891b 0xab413843c5878a)))) (q (q (q (w 0x12460b9817e891f 0x5fa249c1350265 0x4140c444958376 0x102407183fe892f) (w 0xb5616a83408933 0x126e07480eb0241 0x63a1bbc38b06ed 0xa621c5c323065e)) (q (w 0x11ec1c4449d866a 0xc341a6c34d062a 0x11ee12183108713 0x25a24fc31f0681) (w 0x63a250c0d700e6 0x3ac07684a38666 0x12560b98494894b 0x129e06b81b703d9))) (q (q (w 0x12a60a2814103c9 0xd9a255c2b704f5 0x9ec1c68367870e 0x12be1c38360895b) (w 0xb3c258c20d06e2 0xce619c83308967 0x12d60d581b90265 0x1a225bc46f0695)) (q (w 0x4e409944b982ee 0x6440c0817f039a 0xdd41b544bb82e6 0xdd612782ce86d7) (w 0x79a1b2c3650599 0x5f225ec1450282 0x130607c84bf82e6 0xe0a261c1a50265))))) (q (q (q (q (w 0xdce1b98383870a 0x5fa262c02102fd 0xc1c17444c78272 0x31405e83c0860f) (w 0x132e0e481e48993 0x17a266c0d303c9 0x7ec13b44cf82ca 0x134e15b83f289a3)) (q (w 0x1356132817b0661 0xa0226bc04700c1 0x6b426144d984c2 0x136e09c81bc8987) (w 0x9ca26bc16d09ad 0x9a419844dd84c2 0xaf40e0834a89bf 0x15e0a3805689c3))) (q (q (w 0xcfc195813502f9 0x14403044e3826e 0x1396186834680a3 0x742273c3870719) (w 0x12fa274c1270252 0x9a414144c5898a 0x114c26144eb8666 0x6cc09944ed8362)) (q (w 0x3fc0be41a7834e 0x63a0d9c12902ea 0x9407f44ef8062 0x117e22f820a89e3) (w 0x4321c0c3870701 0x94c18a4387828a 0x634277838689e7 0x69a1c3c283031e)))) (q (q (q (w 0x13d60f581ed038e 0xdea1bcc4e706f1 0x12941c3437b870a 0x110c15e83d2870b) (w 0xa400b8048870f 0x139e04a8091031e 0x13de04a80170121 0x6040bf819d09b5)) (q (w 0x244035845889b7 0xd8227cc0e1012a 0x59c09943618702 0x7a40f681c3038e) (w 0xe9c0d883b88703 0x12f41a983b889f7 0x21225ec1c70312 0xd4c1a082a50552))) (q (q (w 0x4ca042c0010012 0x3e41d944fd8386 0x70c27fc133097e 0xe9c1da83a30312) (w 0xa2426c4501897a 0x19c27780128a07 0x13fa033c281050a 0xe9c0e183a3076a)) (q (w 0xee2142c4fb097a 0x4340c8831f010a 0x12f4280828502fe 0xea41d3817309f6) (w 0x2160cc810f0746 0x134117823505cd 0xb6c02d82f7046b 0xb4014832109f2)))))) (q (q (q (q (q (w 0x5cc086818d001a 0x1cc03b80ff02e2 0x5cc25f817f026a 0x7940f48355021e) (w 0x130a02dc0e30952 0x109421b84630216 0xce2085c05b00f6 0xa160f981f5043e)) (q (w 0x38c048828f0875 0x16c08581b10673 0x42e180833e80b7 0xbfc17c833f08a5) (w 0x12fc0f681350266 0xa3404a44a989da 0xcc4231826b0052 0xbfc11082fd085a))) (q (q (w 0x12f607184a884d7 0x9ae03d806b04d5 0xe1c1c4c2530711 0xa341c3c455073e) (w 0xb4014809500b2 0xa1409984630276 0x77424884bf04d6 0x12f41a9835503b6)) (q (w 0x5cc0e481c3030e 0x38c02d81bf028a 0x12fc07c843e80b7 0x70c0e381330986) (w 0x4ec03141878882 0x22c22983870266 0xd4c1aa81dd05b6 0x13b425484bf02fe)))) (q (q (q (w 0x6fc0b9828d01c6 0x6240e381c30392 0x50c24941dd80b6 0x63c199818684d7) (w 0x12a20c3c1730312 0xa160e381c306a6 0x6fc2548355070d 0xa140e381c30392)) (q (w 0x10bc071827909f2 0x61e0c380e3050a 0x622142c07b04e5 0xcb40be4187830e) (w 0xa161308284870f 0x61a114c22905c1 0x130a02dc1dd00b6 0x61e0f681eb038e))) (q (q (w 0x61c0eec1b108a5 0x124e071818783da 0x11540a784f9073d 0x124c1a98355085e) (w 0x17a249c05b029a 0xbdc0868147046a 0x64401483210092 0x76c00c80ff0312)) (q (w 0x116c0bf8181035a 0x4ca0edc173011e 0x13b40e1817d0276 0x184016804f0312) (w 0x76c045846300c6 0x10bc22a814f073e 0xd4c1aa82db08a6 0x43c0b98493030e))))) (q (q (q (q (w 0x16e02d814d01c6 0x6f2031c19d03a1 0x3ec0c0408b8256 0x6440a2818e8257) (w 0x9c125414582e6 0x1a418780130056 0xb5c169809f0446 0xc0419e82a7053e)) (q (w 0x24c0c0801901fe 0x9e09980d901a2 0xc7c19b81450265 0xc541b0820c829b) (w 0x6f20c3c253061a 0xe2c0ce831f004e 0x1240148189031e 0x6040bf81390032))) (q (q (w 0x36427c81730126 0x6440a2806283b7 0x8d603d841680c7 0x108420f841503b6) (w 0x13e41cc810f029e 0x76e02d8195082a 0x27c14f81cb082d 0x4cc0a2832300d2)) (q (w 0x364068841f0356 0x5cc0bf81810272 0x64419180688497 0x92c0de819d033e) (w 0x5fc0c0813901b2 0xe24210424b82e6 0x6f420c8027057a 0x6fc0ce831f0666)))) (q (q (q (w 0xa40c4818f0716 0x4e400c824b0026 0x43c049818102fe 0x13e41cc8173083e) (w 0x3441e680d9082a 0x76c02d8195046a 0x4e62638180804f 0x65401382350121)) (q (w 0x6fc0c4402780b6 0x9c420b41038206 0x5cc0bf80630646 0x8d404880d105b2) (w 0x9e013805b032a 0x6220c3c203030d 0xa3c20b41bd8282 0x18a013c02700b6))) (q (q (w 0x5cc0bf81450976 0x2140ca802680b7 0xa40168058804f 0x18e0a284b480b3) (w 0xfa2013c195004d 0x21607484bf0362 0x65401381db87b2 0x8d61528270804f)) (q (w 0x6f60e381bd03d5 0xd4c0da81a90266 0x654165849907fe 0x9c2098027081e) (w 0x6d40d481328497 0xa0c015801285af 0xb66199832f02f6 0x139c195833f0825))))))) (q (q (q (q (q (q (w 0x59409b8405051e 0x7a40e181c70266 0x12641ff810f03da 0x9c20781950596) (w 0xaf41e542db8496 0xb6c1a9841285ef 0xb6e013819507fe 0x4cc2098137067d)) (q (w 0x7b40f481c3038e 0x61a1b0c31f081e 0xd422c8397029e 0x1044048809500da) (w 0x1014147836106aa 0xb2c24c83ff05b6 0x92c0138403032a 0x12c12c84ce830f))) (q (q (w 0x4cc11180570092 0x71c01482bf0582 0x63c03381c90386 0x25427b82d9031a) (w 0x101c199828d0122 0x1264201840f030e 0x43c165819507fe 0x6c139404b804e)) (q (w 0x19e0cc83a680af 0x9c1eb80270096 0xc042788180804f 0x9dc230832f0606) (w 0x1ec14782a50396 0x4e417283088097 0x1184197822d0302 0xa3c15281cb04ee)))) (q (q (q (w 0xbe4230418780f6 0x1ec14782a5030e 0x4ec07f404b8096 0xc4200ec0e9003a) (w 0x7c4103413b85f6 0x81e0fa82e2830f 0x4320fec1ef03f9 0xbe4184410d81d6)) (q (w 0x3fe07480fe8497 0x40207ec0e901f9 0xbec23d410181d2 0xa16145828484b3) (w 0x116a135c0e904d5 0xc940bf42d980e6 0xb8e0dc84e285b7 0x83a0d9c12f0365))) (q (q (w 0x4a107c36d06c6 0x8640094309885a 0x7ce0f980128433 0x4a0f7c1ef0025) (w 0x7d400941f183e2 0x84e109801283eb 0x4a10fc21f0025 0x10ac009431187de)) (q (w 0xd86212801286ab 0x4a1b1c4150025 0x109c009436d885e 0xeae1d580128713) (w 0x4a1f7c4290025 0xf0c00944038806 0x4600882228027 0x88a1e1c3db0445))))) (q (q (q (q (w 0x341114007800e 0x88e1f283c2801b 0x81a184c3e50611 0x3bc0fa420781de) (w 0xc461ea831083eb 0xd821aac3e306a9 0xf641b1436187ba 0xdb61f4836c86c7)) (q (w 0xeaa1c4c3df0711 0xf841f743ab8746 0xf6e1eb84028787 0xe12009c3bd0025) (w 0x6407f43858666 0xd021f2c1810272 0x60209fc24b027e 0x10421f7c0f702ee))) (q (q (w 0x3d40c04403861a 0x7ca212c173082b 0xcf2213c38b0212 0x9940f7413f827e) (w 0x13f213bc2770396 0x7b40f4815902ca 0x10ae0e381ea8853 0x10a621482d702b2)) (q (w 0x1661998059031d 0x6cc0ba802102f9 0x8c409e824a8367 0xc9419f834102fa) (w 0x4dc2464325863e 0xd62216c3450682 0x6cc0bf442f83a6 0x56409941b382ea)))) (q (q (q (w 0xca4141416582ca 0x5dc134806888ab 0x5cc0e4818c88b3 0x2cc0f4445b8666) (w 0x118e19b834088c3 0xd8a117c22f0099 0x11ee003800d0022 0x12fa246c1b10921)) (q (w 0x98413a44938362 0x12a601281ee8933 0x1c008800d06a9 0x12ee199819086ab) (w 0x13b225ec08106d9 0x12a2263c1b107d2 0x107c23d44a981d2 0x9cc11582b288f7))) (q (q (w 0x95e12b805e899f 0x44003800d0711 0xccc14043898882 0xb4625882d089c7) (w 0x9c4139822b03f9 0xe00180710963 0xf4a273c337067d 0x56c09944f18576)) (q (w 0x3a40be416782ce 0x7fc14344f781da 0x1fc040801289f3 0xbf410344fb80e2) (w 0xb342378346840f 0x60e136818288df 0xbba136c22d03f9 0x62a11bc239046e)))))) (q (q (q (q (q (w 0x1ec0bf418b820a 0x1ce03984948473 0x134c1b3c36708ad 0x94416744fd84f2) (w 0x5402644ff8186 0xd1a00ac05f00c2 0x5fa280c30d08ca 0xb4c16a450588f2)) (q (w 0xb560b9850485a7 0xd741c1830d0629 0x7040a8825303ae 0xf24059834f07f6) (w 0xfb4070839501a2 0x68e16a81a301c6 0xf540d1804b07e1 0x11ac23c80908097))) (q (q (w 0xcf2025c2cb0096 0x4dc0b841a38602 0x10aa09bc1ed068a 0xe040d482d702ce) (w 0xff402583ea82e3 0x75e10184b28097 0xa40494253856e 0xd440b8435d831e)) (q (w 0xe061c5828282e3 0xdc21c1c241030d 0x1ec248436786ce 0xb5616a83ea872b) (w 0x3fe0c0813901fd 0xe3c17881030695 0x115c1b4836b06f6 0xfd413c84d30406)))) (q (q (q (w 0xccc031404b8096 0xb5402583f307d6 0x12e1fe83d507f2 0xe92031c2610505) (w 0xdc2081c04b032e 0xfcc14d82cd09fa 0x63418f83330682 0x5cc08183ed08c2)) (q (w 0x12dc16642d587d6 0x2dc09e83450536 0x71c0e183c90266 0xf541fc81bf0392) (w 0x40c1f6849305aa 0xb5602583a507d6 0xc3427e838d068d 0x5cc0c6833307e6))) (q (q (w 0x4cc07c83f686d3 0xfec1b481c70386 0xfe424982d506a2 0xfac08183ed07aa) (w 0x6c41fe42d587fa 0xfb41f582d506d3 0x14041b741038206 0x93c1bdc2cf05ab)) (q (w 0xfce0cb83ec871b 0xf221fdc04b074a 0xf2626982bb08b6 0x2c405780cb0141) (w 0xfec1e483ea8197 0x93418a41038206 0xa941a242dd85ba 0x4cc09e83fd0793))))) (q (q (q (q (w 0xfe425f81c70386 0xfd41f8836907aa 0xa9424f43d58206 0xfd41ea83fd0322) (w 0xda61f883690206 0xfd41b4835307f9 0x39421441038206 0xfcc08183ea81cb)) (q (w 0x9c2025c04b074a 0x12a2011c26f0046 0x40e0c2817f02ee 0x52c057436984ea) (w 0x72e14781ca8297 0xd121d2c0f70309 0x33c04843d5836e 0xfce0db834087e3))) (q (q (w 0x90614082410505 0x3341fdc047011d 0x9c411582728853 0x1186267827084e7) (w 0x123a235c03f0245 0x11e6130828b00ea 0xd1224fc0b70599 0x38c16f42298452)) (q (w 0x5ac18e44cf86a6 0x11660358458863b 0x1272269c30109cd 0xca419e449d857e) (w 0x5460a884f289cf 0x121a279c30f062d 0xfba243c07b0516 0x5ec0c744fd80d6)))) (q (q (q (w 0x36606c80908a03 0x9ba282c4ef030d 0x1ec0c04507854a 0xa401583808a13) (w 0x85416440298666 0xe0619984d88593 0x13660b980f70a11 0x602285c07b0919)) (q (w 0x143e07b850d82e6 0x1446035807706c1 0x144e07b817502f9 0x3f223ac15308e9) (w 0x6ec1e04025804a 0x3400883aa81fb 0x12e228ac3b5000e 0x127228bc26500e2))) (q (q (w 0x47224ec29f04ce 0xb3a00bc021002e 0x4aa010c2510172 0x71c0c5451980ee) (w 0x147619980628a37 0x109220ac0810829 0x71c24b451f80ee 0xa601480948a43)) (q (w 0x148e153824b067d 0x144a292c0cf03d1 0x37c0f54527834a 0x1460aa80508a53) (w 0xa0a295c23d05c1 0x11404b452d8706 0x8a615382288a5f 0x1202153c07b0a21)))))))) (q (q (q (q (q (q (q (w 0x1ec13b44818666 0x3961a980e484ef 0xa288c1950095 0x1294213400384ca) (w 0x13ae27583330506 0xd12298c0f10925 0xfc0f94533845a 0x3a4197801907ca)) (q (w 0xbbe10182ee8033 0x14d60cc850b0765 0xd121aac44b06a9 0x48229bc3030372) (w 0x28229cc03f0212 0x28605780b10192 0x1052058c06b0121 0x38c04b40c982e6))) (q (q (w 0x52408e4415851e 0x52617d84c308ea 0x7bc17dc2b304e9 0x9d229dc213043e) (w 0x41c263453d83fa 0xfc04781e1023a 0x604076832f0a76 0x32403d84fd01ee)) (q (w 0xc6a29fc1af0362 0x85c10e82f904ba 0x49408382f50986 0x37c0f081e3023a) (w 0x14ec01f808f0292 0x604076832f02ee 0x6940d880c900f6 0x41c0c44149835e)))) (q (q (q (w 0x6bc0d884270a76 0x3a406481dd0986 0x23c0ec853f0292 0xa5c29e41e380f6) (w 0x99428b809f042a 0x23c06781e3042b 0x6bc0d280c900f6 0x6429d41e38a7e)) (q (w 0xbea00cc0e900f6 0x6c41ab41fd83fa 0xc64163814a85f7 0x8c411382fb0297) (w 0xd5a118c21103d6 0x9d411682250296 0x7ac0fe82110462 0x145c10a809b038a))) (q (q (w 0x46401f801904ca 0x130c23a81e3011a 0x14fc0a480e903ba 0x6b40d881a5035e) (w 0x124414580c900f6 0x41c08e408d80f6 0x48c23580188137 0x3dc0d781b10192)) (q (w 0x78408b80968033 0x3dc0018018812f 0x6603d808d012e 0xfc23a809b0265) (w 0x5dc230853b0442 0x6940d780ed065e 0x6140c081ad0362 0x25e04680c900f6))))) (q (q (q (q (w 0x1ec04b81130125 0x464049409b811a 0x25c04d83950032 0xb7a00cc07b011a) (w 0xaa41a1408d8a56 0x26e1448506812f 0xe03883ef0005 0x48a083c02b04fd)) (q (w 0xe7a089c03f0212 0x4d418c411784a2 0x9a42714119827a 0x4f61158532826b) (w 0x12a0a4c32b0679 0xbfc19f406780ce 0x1ec048414b85f2 0x7860cc83f883bb))) (q (q (w 0xbfc13083330661 0x52a0f1c17305fa 0x7f6229812d098e 0x96174802505cd) (w 0x85603580770611 0xb6004802d0141 0xd0a013c0270095 0x114c0fe83530562)) (q (w 0xbe4110821705fe 0x112c23982e88143 0xbf417c8131025a 0x26e130809a844b) (w 0x8b615282610045 0x103a118c38b0501 0xdac2554225844a 0x78c21b426986fa)))) (q (q (q (w 0xc414141e3881e 0xa0622e84568063 0xe32053c0a703a1 0x2dc1bd42a9856e) (w 0x1d404842df8576 0x80c25684e480eb 0xbf6017818685f7 0xbe417f81bb012d)) (q (w 0x7860f083b4812f 0x107c20784730925 0x784098812d032e 0x7aa0f0c453076a) (w 0xd4c0fe41eb8392 0x1f426841fd88a6 0x78414784368663 0x25401f8214867f))) (q (q (w 0xc221bdc1e10122 0xc8c08482150972 0x74404f81910312 0x25c28f837b01a2) (w 0x7841108131025a 0x7f4013833f08a6 0x28204bc447081e 0x7840d8850b05b2)) (q (w 0xadc14040a182e6 0xac4239850883fb 0x14440a5833d0376 0x5cc050841f06b2) (w 0x85c098812d05fe 0xb2c0f082f90442 0x103c04b84530626 0x43408a82248297)))))) (q (q (q (q (q (w 0x4b40b982150302 0xb1c0f08189005a 0x9e410e80970596 0xb620781310442) (w 0x144411282f30895 0x114401681c9083e 0x284229402d8296 0x125404f8068812f)) (q (w 0x42428f82150612 0x6440c4832308a6 0x25c20f81d10a22 0x884098812d02e6) (w 0xb6207802d03c2 0xb601681e30881 0xa1a034c0d700e9 0xa2c1c04075830e))) (q (q (w 0x2860d880fc812f 0x7b207ec1990095 0xf02086c1b106a6 0x1ce1d4842300e6) (w 0x4ca08ac02d0299 0x63c0e181c701d6 0xe4a075c02d031a 0xffa070c0d101c2)) (q (w 0xd4420d407380e6 0x124c204412d869e 0xb9a098c4490836 0xb4099414b864e) (w 0x53601681c48267 0x13d20d3c02d034d 0xb413541c5805a 0x78601682d683a3)))) (q (q (q (w 0x16a0f1c02d0969 0xb4003405b805a 0x856016842c800f 0x320b2c02d02c9) (w 0xb4008400d805a 0x59e01681668023 0x3920b8c02d02e1 0xb423a40e5805a)) (q (w 0x3400383da805b 0xbcc08f42178022 0x8760d4802c823f 0x85429383370a45) (w 0x11dc0a982e3005a 0xb2086c1b1021a 0x8560f681e90386 0x6a40f0802d0855))) (q (q (w 0xc041764221842a 0x3a40c0422585e6 0x58c099426b81da 0x3dc25f415782ae) (w 0x73c0e6813282c7 0x7ae10e81ea839b 0x111210ec1cf03c5 0x4ca163c4090a1e)) (q (w 0x6f40f042d78386 0x4361a9810c837b 0x78c08281cf0311 0x2b20e7c3d90922) (w 0x734244836300ca 0xf6425f84c501e2 0x7ac10a406582e6 0x1222056c35301aa))))) (q (q (q (q (w 0xd8c1ec8065043a 0x532032c06b00ee 0x53629281ed02be 0x4020afc1c705ad) (w 0x40608e812305e6 0x102c23482f3062d 0x7340c441ed8822 0x80c22f827a843b)) (q (w 0xbcc180814a84f7 0xd440f3414b8346 0x78409b42d782d6 0x7140a981a6826f) (w 0xdcc18a41a7842a 0x4e4075805a838b 0x146c276421582e6 0x14c407542e382e6))) (q (q (w 0xbb6079830685cf 0x68a17cc30f0635 0xbcc17442ff869e 0xc1c09943098602) (w 0x436071810c860f 0x78c2898387060d 0x48609081250282 0x496022803f06d9)) (q (w 0x48607b849b0241 0x5fc0c2817508e1 0xefc0db83fe8283 0x69e06e81a682eb) (w 0xc24022803f03e9 0x3dc27e82f30242 0x7d614a82b0808b 0x9ea158c4ef03e1)))) (q (q (q (w 0x58408e427b806a 0x876023821d01e6 0x5560b081550265 0x5320b0c1690995) (w 0x79a0a6c0cf03d6 0x5ac18181eb82be 0x3a418483e6860f 0x54e0a981e68613)) (q (w 0xc3e24d802d0245 0xf4218ac53102bd 0x59a19fc445015a 0xc0c099437389a6) (w 0xc14157833c8607 0x7e00f822e855f 0x8b2117c1730a31 0x3bc184422d8512))) (q (q (w 0x8c6199823081df 0x73a0a0c4f70281 0xd4418341cf891a 0xc261f1833e860f) (w 0x73a02dc26b00b5 0x4136406580ca 0xcbc13a82e506d2 0xab40bf832b0686)) (q (w 0x1fe0dd807f030a 0xd041a283370605 0x5f407c81148377 0x1820e7c1730216) (w 0x118c099426d82ba 0x71416742e583c6 0x1bc132848e838b 0xcf615683d48607))))))) (q (q (q (q (q (q (w 0x1354011808304e1 0x64a011c33504c6 0x1bc1ed426382f2 0x3400881ee80df) (w 0xcfe0fd81f90446 0xd0e15082ab042d 0xad426782bd0799 0xda624b81e0868b)) (q (w 0xbaa1bdc0f102f9 0x20c13a41838306 0x44003800d03e6 0x1e182833f0446) (w 0xcfa175c2ad07e5 0x52e0d1814b066a 0x6a40f0816705f1 0xbe60cc83b08353))) (q (q (w 0x6c4085832b0472 0x64e0af81928473 0x14840ddc1e10375 0x55c2798132860b) (w 0xc04193833705da 0x6c40be42ed85e6 0xffa19bc0e901da 0x12241b1437d832e)) (q (w 0xbb40a54363839a 0x3dc195817c85db 0xf220bec1b1090a 0xcac0d8837b0496) (w 0x141a09fc2a5027e 0xa9419f800709ce 0x3411181f2800f 0xc0c1988329055e)))) (q (q (q (w 0xa9419f80070a0e 0x92e0718170800f 0x52157c0df02e1 0xea200ac12702ba) (w 0x142c17c43038332 0xca6204841b05f3 0xcc6205853507ed 0xcc619885110839)) (q (w 0x85a1c3c5110835 0x6a60d883d70352 0x4521c5c1b501d5 0xe2c1ec83ff0a6e) (w 0x68c23e8149063e 0xe416841498602 0xabc05983970406 0x93403383d702e2))) (q (q (w 0x12c18081a90362 0xb340df84b68353 0x5c40b380b303ce 0x59c0f542af87ae) (w 0xabc0c184f701f2 0x134c193832b056e 0xa6c18081a90216 0x3e60a482ab0542)) (q (w 0xf34029815d04ad 0x2cc05f80b50732 0x78c026820306ca 0x1ec15b81cf0272) (w 0x1cc23d8173045e 0x3e41ec83ff0752 0xa6c15682a10556 0xcc402581990292))))) (q (q (q (q (w 0x8e4204404d8a22 0xe1c02683f50662 0x2840ba404d809a 0x3e60ac852880e7) (w 0x9540a784030389 0x57c0f080f9072e 0xadc033841107ae 0x42e0d881b50096)) (q (w 0x2fc0f080f9072d 0x19c03983d702be 0x1340da81b10216 0x42c17d84208217) (w 0xeda085c2b7009a 0x66417d84110a16 0x13615b804d0096 0x6641ff83950751))) (q (q (w 0x1444085804d07da 0x42e03d8274809b 0x1341fa81950651 0x44413482f0809b) (w 0x7f40fb835f0416 0x51419182750406 0x1ec0bf81e30676 0x12c0b981990752)) (q (w 0x1341a883ff07b2 0xbea0a4c5110596 0x524208815d856e 0x5d4285835882eb) (w 0x5d6165804d0292 0x5240ba82fb076d 0x5260258199056e 0x5d61c884290775)))) (q (q (q (w 0x4ea0c1c3510639 0x11c26b805100a6 0xffa023c319019a 0x424009405189b2) (w 0x5d410e807900da 0x4e1de83bb0722 0xf5c20883510299 0x1072029c0190796)) (q (w 0xb2c0a4840b0032 0xdac1c784e0819b 0x536066813b88ae 0x1ec1ce842907a1) (w 0xb3c128814d0816 0xe5a0a6c3670292 0x6a603f83cb0852 0x30406383c502ea))) (q (q (w 0x5240a680cd0176 0x11402983fe819b 0xd0c0a5414d8626 0x5ac0c18317047e) (w 0x52e18082f306a2 0x3340a4804507fe 0x641c6841082eb 0x5d402881490596)) (q (w 0x143a028c0cd0292 0x1420bac41108fe 0x5b402340518276 0xb3c1268251072e) (w 0x1141e5828106de 0x5d2022c2f30602 0x5240288045071a 0xfec1cb4045819a)))))) (q (q (q (q (q (w 0x2e41e28073074a 0x1082023c0b3016a 0x11c0a682fb00a6 0x2ec02340518596) (w 0x11e0a480cd008a 0x33402280510291 0xf140d4801280a3 0x11c02880c1018e)) (q (w 0xadc0a480cd008a 0x4840fb827a8027 0xecc07b82f3044a 0x4c1db8149074e) (w 0x102a009c2b705f6 0x1042022c1490296 0x65c1ff80450552 0xc5416b40458026))) (q (q (w 0x3dc08f40478362 0x78c0ab8105083a 0x1460ed80470356 0x11c02881630839) (w 0x1460a4804503b6 0x10840d881630899 0x116022814900a2 0x65c02282d506ea)) (q (w 0x73424440458026 0x11615b804480a3 0xe5a029c0f70925 0xdf403983cb02c2) (w 0x2f406280b30292 0x4c02280c3016e 0xeec24584fa80e7 0x28403f84910992)))) (q (q (q (w 0x31405e80b700e6 0x4e0a48013008a 0x4c02685110259 0x4c2044045804e) (w 0x4c1fa841b05f2 0x9c022804d085e 0x1360098444808b 0xc8c0f081d90315)) (q (w 0xf840234073865e 0x4c022841b0812 0x28619b83d680ff 0x1fc1528045060a) (w 0x1fe20e8013025a 0x113417d82bd0611 0x107403f80450026 0xc8c1ae827680ff))) (q (q (w 0x1ec0e581730192 0xa94022840b07c6 0x65c02683b3051e 0xbb417f404d80fe) (w 0xd3c18980ef054a 0x102403d82c680ff 0x2e600980450762 0xf9c208810d0841)) (q (w 0x3061bc82ee8177 0x133c068806507fd 0x2ec17d82b5068a 0x2e4147807f054a) (w 0xbba032c045009a 0xb7205dc30d06ee 0xdfc0a880e103aa 0xaf415a830d0176))))) (q (q (q (q (w 0x3041a440bb85f6 0x1940ba830d0176 0x2e403f82a5051e 0x5f2032c045009a) (w 0x1441d040bb86a6 0x6e41d582fb057a 0x143c064816300e2 0x1941d183b7074e)) (q (w 0x13402280b900fe 0x102407b813080a3 0xbda009c1970026 0x2ec20882fb015a) (w 0xd8c1e640658142 0x58c15e80710372 0xffc17d850f0192 0xa9403283d90842))) (q (q (w 0x134028801300fe 0x4e0288197008a 0x4aa022c1690999 0x65c20b404d8102) (w 0x196097809c80a3 0x1fe20b80130831 0xd04056c1d906d1 0x19600780648173)) (q (w 0xcd404e819f0681 0x2740048074813b 0x127413383330436 0x1d61a982bf053e) (w 0x72405782fd050d 0x27613383330436 0xcd404e83f300e9 0x1d615f829f06a6)))) (q (q (q (w 0x37403280b9004d 0xd4c24e807501aa 0x2e203ac29f066a 0xa7c19a835300ca) (w 0xd02032c02701aa 0xb4c14c407380e6 0xcd41a9802700e6 0x9c0568065053e)) (q (w 0xcd414f848507ae 0x4c1b0406586a6 0x276110802680e7 0x19403a835307be) (w 0x2761ee809c80eb 0xd4c03280750026 0x1d6175840480cb 0xcd414f848500ca))) (q (q (w 0x4c202406586a6 0x2e600983dc815f 0x11c298832501d5 0xd4c01381730362) (w 0x2ba05cc0af0172 0x2e601380b900a6 0xa2411680830469 0x23411140bb84c2)) (q (w 0xa940db80dd027a 0xf74144809b0176 0x3061a9800f07be 0xa2427182c1000d) (w 0x14c203400784c2 0x1941a98053000e 0x101a003c0270172 0x54c17240538172))))))))) (q (q (q (q (q (q (q (w 0x14c0d88531062a 0x9c05c835307be 0x4f409f4053854a 0xd4c04281b1008e) (w 0x76409e8010808f 0x5ec09a818d0582 0x3040d382210176 0xccc144809b008e)) (q (w 0x1941a9800700a6 0xb9a003c0270172 0x10c4199840502e6 0x1e05c8027000e) (w 0x8a2008c4a507bd 0x234170825f037a 0x39412580e306a6 0x6c42024047800e))) (q (q (w 0x39409b81c703d2 0x38c1a9824b0442 0x42029c3dd000e 0x14c14780470026) (w 0xa9404e4011800e 0x1c07183530022 0x8ec0068186800f 0x4618f8454801b)) (q (w 0x46c04a80a70461 0x12940c48143005a 0x11e199818f02f2 0x14e054824900a9) (w 0x14e4019827d008d 0x55402981d1007e 0xccc0c78179094a 0xce1c181890286)))) (q (q (q (w 0x57a023c1c908d9 0x12ec0b982e306f6 0x156276814080a7 0xf5a032c0af080d) (w 0x21607480ed0a12 0x2c002800f06c2 0x14b404b40058746 0x2e14582610666)) (q (w 0x3e11b82010411 0x140cb80a107b1 0xa2c1b0408d87d2 0x86410981970a2a) (w 0xa0a04dc08d043e 0x26c04681f303e2 0xccc143409b8666 0x11ec0d8836c813b))) (q (q (w 0x84c10f82190136 0x58c188409b811a 0xd8414283ab0332 0x864109809b06aa) (w 0xf6c046821f03de 0xe24039836c8137 0x87c10982190136 0x143c21f4073811a)) (q (w 0xebc203843100f6 0x9fa04dc511032e 0x14a053c243048e 0x96408c40538666) (w 0x13c13640a9824e 0x9940388270815f 0x25401f80268173 0x8f411382168177))))) (q (q (q (q (w 0x19420940c1852a 0xccc28140c384f2 0xccc0e18262818b 0x56c0f08372818f) (w 0x33614580668193 0xba4012825d0151 0x1474014832d01be 0xf6c0ca838507fe)) (q (w 0xafc14a827100da 0x9841458467012e 0xcfc1f581f903f6 0x3413f402980ce) (w 0xba40128119047a 0x119c12080a70642 0x984014821b019a 0xcc089400d83f2))) (q (q (w 0x25c275800b0062 0x3414582610666 0xccc120400d83f6 0x1014130809c804b) (w 0xa603280c10476 0x104c01483430809 0xc604c83be8053 0xce16182c5042d)) (q (w 0x11ba036c3510191 0xb3a04cc2bb016a 0xb22053c2bb016e 0x31c18740a98422) (w 0xf5c063802c8183 0x57c07982f4805b 0x304016811d0912 0x30c20383d70626)))) (q (q (q (w 0x102a016c03f0212 0x5ac080811d01e6 0xfc000802d0822 0x7c24c402d8212) (w 0x2bc02e80db0106 0xa6c0dd8127009e 0x2416782cd049a 0x39a004c3510002)) (q (w 0x48c2458171007a 0x102c23482f3067a 0xd440b5831307ae 0xb2c01684130522) (w 0x122c16f83ca803f 0xf2a016c02d074e 0x93c016403d8916 0xaec01e402d8822))) (q (q (w 0x2f401880aa809f 0x96c16782170066 0xe5c0698061049a 0x24209403189fe) (w 0xe5c1e580b7080a 0x5ac02784ff0062 0xbc102808707ae 0x29c01e40098056)) (q (w 0xffc0048411049e 0x260cb808700ce 0x19c2758109003d 0x4004819707fe) (w 0x29c1278411010e 0x7e19985008013 0x47425484990809 0x7c1ed8043002e)))))) (q (q (q (q (q (w 0xd440dd40178536 0x7e14d83d70826 0x7a017c1710825 0x21c0338017020a) (w 0xcac03a401782de 0x77c20980650902 0x1e402b401f8312 0xa2c015851c8063)) (q (w 0x7041ff400b8016 0x11940d1834b06a2 0xb3404c836f0806 0xd6c0cd403d816a) (w 0x82c088820f0382 0x12bc178800f0696 0xdbc1b8837708ca 0x341798510801f))) (q (q (w 0x93c06f841107fe 0x3c01082cf072e 0x21c2068401012a 0x2d414981f70016) (w 0xcc1e5803d053a 0x102419a82b503f2 0xd0c137833f057e 0xefc205828b04c2)) (q (w 0x1472005c41308f2 0x25c145800b03fe 0x2e1458261004a 0xc62006c07d00dd) (w 0x102c0b5846905e6 0x100c186806706fa 0xf2c12380b708de 0x9841398033042e)))) (q (q (q (w 0xa6c15a800b074e 0x85a007c2950052 0x3c20482c10546 0xe041308271052a) (w 0x9615d849e801f 0x102a014c2ab0825 0xa4130826f03f2 0x8c19685048053)) (q (w 0x90414182170686 0xa413080a30826 0xb2011c00b0666 0x42400f841302e2) (w 0xdf401183bf001a 0xe9c00783d700ce 0xb0410b400d8016 0x3420480c5057e))) (q (q (w 0xf5c017400d8052 0x96418d400f86fa 0x2b40f38307038e 0x1044007841306a2) (w 0x5a41eb824d049e 0x2b40f3400f86fa 0x6fc201835102e2 0x11941a583470826)) (q (w 0xf5c00780a706de 0x5a414484090576 0xe9c006837d00ce 0x5c208400f8016) (w 0xdf40538025049e 0x9840078286802f 0x12ca007c3cb0666 0xe5c01b825109f2))))) (q (q (q (q (w 0xf2c15d80b7001e 0xccc144840904c2 0x3e00583a7001a 0x61c10d82450195) (w 0x122c023817902f6 0xdf4007809d0392 0x2c1d3826100ce 0xc4c1a881ec801f)) (q (w 0x104c185840300da 0x102c033837d068e 0xe9c1eb836f08ca 0x7e00782b50016) (w 0x42402280170795 0xf5c24b818903c2 0x2400b402386fa 0x104c01181c90796))) (q (q (w 0x13fc1cb806706fa 0x3c15a801f074e 0x2c00682890812 0x57c27684c08013) (w 0x3628883a88017 0x3e2007c1ad06f5 0x71c0054017838e 0x7e13582148017)) (q (w 0x104a011c1270115 0x4ca012c44f01ee 0x120c09c819f0046 0x8e13281770972) (w 0x109426d848906d9 0x10ec1f4802302e6 0xa419c80188053 0xae40eb40298876)))) (q (q (q (w 0xe7c08b83d30072 0xff405980df019e 0xb601483390892 0xe7c08b80bf04a5) (w 0x8cc02f402f806a 0x7dc126810b002a 0xa041af820b041a 0xd5c0c48203028e)) (q (w 0xfa400b800b056e 0x5dc1f28265006a 0xdb424184c702b2 0x23c017803b0082) (w 0xce4224843b005a 0x108a00ac3c70052 0x13f422740178a22 0xdb200bc017024a))) (q (q (w 0x9a016c0410076 0xa3c03d80d90052 0x29401140298892 0x41a011c0b90906) (w 0x6c2308049052a 0x110c243828504c2 0xb2c06f80d7002a 0x1ec04981dd0052)) (q (w 0xc09280928037 0x75c221400380f6 0xb419984f1022e 0x6c01a802300b6) (w 0x1ec1f480030126 0xe0ee80b30052 0x33c03d80170125 0x1442001c1dd0006))))))) (q (q (q (q (q (q (w 0x108c0b98509004a 0x6e0b982d9002f 0x110c00d8015002d 0xe03d80030516) (w 0x5cc03b806b0561 0x5e0b984a2802b 0x192001c0030875 0x2620284130012)) (q (w 0x6c403681b302cd 0x13b4004401b82d6 0x960d880088047 0x13b402a84830979) (w 0x57c0c4402987d2 0x4c1f48173001e 0x4140848028801f 0xff2007c013001e))) (q (q (w 0xa600183b90332 0x1ca016c0130869 0x1372017c0ff00d6 0x3c01440338206) (w 0xee2007c4430876 0xcc00440298006 0xd60d780088067 0x2201bc4c50011)) (q (w 0x25c1d8403982ee 0x43c013843d0866 0xf607880088077 0x22020c1810011) (w 0x5fc00440438322 0x11e0d28008808b 0x22024c1ad0011 0x614004404f80f6)))) (q (q (q (w 0x15e035800880ab 0x2202ec0710011 0x204004405f80ee 0x19607a800880c3) (w 0x22033c1730011 0x3ec004406b81ee 0x1be0dc800880db 0x22038c4a10011)) (q (w 0xa140044075897e 0x1e60f1800880ef 0x2202dc05b0011 0x12ec004407b828a) (w 0x206246800880fb 0x22041c4930011 0x116c004408b8922 0x2560818008811f))) (q (q (w 0x2204bc4850011 0xa9c004409988b2 0x28e2868008813b 0x22052c4870011) (w 0x6400440a785b6 0x2ae05880088033 0x22056c22f0011 0x7c00440af822a)) (q (w 0x2c60b18008803f 0x22029c0530011 0x2c00440b38906 0x13602680088017) (w 0x2200bc0170011 0x5400440038006 0xa60148008802b 0x22007c00f0011))))) (q (q (q (q (w 0x6c004402f805e 0x6e14b809e8013 0x110a04fc04f0115 0x27e20c809f004a) (w 0xc3412a814f0699 0x10c404d809e816b 0x3607e800c813f 0x11205bc00b0311)) (q (w 0x2e601c8045804a 0xf41d580af09bd 0x2c403a8037040e 0x19c24083a300f2) (w 0x341dc833300f6 0xeb400983b8801b 0x2a006c00d075e 0x12a057c3b30746))) (q (q (w 0x38c29740b18162 0xa5401d40bd851a 0x105403880250566 0x12c40008031012a) (w 0x984145804f010e 0x27c05280770456 0x11c00d80988003 0x21404a81ef006a)) (q (w 0xa2c1f88077014a 0x94159401b809e 0x41c0318295014e 0x24c03480e30056) (w 0x8ac145804f0122 0x12a015c0a500ee 0x7ec20a80010032 0x984015801b0062)))) (q (q (q (w 0x27c02780770516 0x9a00cc4330003 0x27c02f8019017a 0x38c05583608037) (w 0x1140014027851a 0x9c1e180570072 0x604f80010036 0x25a00dc00b00f9)) (q (w 0x9fc00880a903ea 0x9e035804a8023 0x64071828d0175 0x102000c09f0002) (w 0x4200cc0570072 0x5403e808903be 0xccc05080250116 0x560af807c8023))) (q (q (w 0xba018c0570171 0x1d401b801d00b2 0xaec05a401d80ce 0x23c03e83cf037e) (w 0x72017c4390736 0x2e0b281e50016 0x5605081290029 0xbc00a80df0015)) (q (w 0x284012804b0056 0x2e04f80010006 0x15403680770869 0x2c04e8073012a) (w 0xc0188025013e 0x33c16580108017 0xa2c01580328023 0x129c0084015809e)))))) (q (q (q (q (q (w 0x2c1a8800902e2 0x9400a80a10002 0x14a000c09f0006 0x604f8001011a) (w 0xa004c0810005 0xd9c0104007800e 0x33c06f83cf0736 0xadc23f800302e2)) (q (w 0x10cc043800502ba 0x40038009009e 0x1601f804a8003 0x74c003c1970019) (w 0x2e03381928013 0x12a008c03d0095 0x414025401580ca 0x86084804a803b))) (q (q (w 0x108a012c11d0095 0x622015c197001e 0x152017c01d0286 0x28a018c05f002a) (w 0x740054033804e 0x1d2005c0490046 0x8400b40118022 0x460378010802f)) (q (w 0x8a010c08d0265 0x23403c4023811a 0xe604681cc806b 0x6a01dc08d016d) (w 0x234005401b811a 0x13c199801e8017 0xc009809e803f 0x260048003803e)))) (q (q (q (w 0x9c03a83330015 0x2421181990056 0x1ca004c0030772 0x5c019804d00ba) (w 0x6c006403380ce 0x664019400d8006 0x9c041400d801a 0xebc04d819900fe)) (q (w 0xc0048013001a 0x2b400c80728007 0xbc0124009804e 0x740138009000a) (w 0x74c0588035000e 0xea002c0030876 0xc20b8023003a 0x654002c0050162))) (q (q (w 0x105c00083ac8013 0x12001c0090006 0x1ca001c0030332 0x1a002c0b3006e) (w 0xc40394009803e 0x68404c8195002e 0x1ec2748021033a 0x1e00383330086)) (q (w 0xe40ca80110875 0x1c00483330086 0x18400a8040800f 0x1cc02e805a8013) (w 0x26a004c0170012 0x19c0044007800e 0x106400f83030666 0x12003c007082e))))) (q (q (w 0x19c19980170016 0x440754005800e 0x1421d80670666 0x2bc0c64005800e) (w 0x40cc80670666 0xc21f8005000e 0xa4001802c8003 0x4c01540058002)) (w 0x4002805104f2 0x9e4009800e800b 0xc21a8001000a 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2647172 : (runProg 5 (evenMask 217) (s2647172,get4 s2647172 0) p2647172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h36 h44 h51 h58 h60 h63 h64 h75 h91 h100 h115 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u60 (R u51 (R u36 Z2655 36) 51) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2647172 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u51 (R u36 Z1771 36) 51),(R Z4036 u26 26),(R u65 Z19 65)⟩,⟨Z505,(R Z2219 u75 75),Z505,Z505⟩,⟨Z934,Z2790,Z934,Z934⟩,⟨(R (R Z1338 u92 92) u122 122),Z3828,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z69 65),(R u101 Z1901 101),Z4075,(R u65 Z69 65)⟩,⟨(R Z669 u69 69),Z2361,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R Z1039 u92 92),(R u121 Z2936 121),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u85 Z1487 85),Z3919,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z178,(R u101 Z1995 101),Z4128,Z178⟩,⟨Z793,Z2413,Z793,Z793⟩,⟨(R u85 Z1156 85),(R Z3207 u122 122),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u63 Z1563 63),Z3946,(R u63 Z1563 63),(R u63 Z1563 63)⟩⟩,⟨⟨Z404,(R u121 Z2093 121),Z404,Z404⟩,⟨Z821,Z2487,Z821,Z821⟩,⟨Z1220,Z3654,Z1220,Z1220⟩,⟨Z1646,Z4000,Z1646,Z1646⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z4041 u26 26),(R u65 Z25 65)⟩,⟨Z604,Z2250,Z604,Z604⟩,⟨(R u91 Z970 91),Z2802,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u92 92),Z3880,(R (R u91 (R Z1388 u75 75) 91) u92 92),(R (R u91 (R Z1388 u75 75) 91) u92 92)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1934 101),Z4086,(R u65 Z117 65)⟩,⟨Z770,Z2371,Z770,Z770⟩,⟨(R u85 Z1062 85),(R u121 Z2940 121),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1530,Z3925,Z1530,Z1530⟩⟩,⟨⟨(R Z190 u100 100),(R u101 Z1999 101),(R Z4139 u62 62),(R Z190 u100 100)⟩,⟨Z804,(R Z2432 u127 127),Z804,Z804⟩,⟨(R u85 Z1168 85),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u91 Z1585 91),Z3963,(R u91 Z1585 91),(R u91 Z1585 91)⟩⟩,⟨⟨(R Z455 u75 75),(R u121 Z2106 121),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2589 u122 122),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1225,Z3721,Z1225,Z1225⟩,⟨(R Z1655 u92 92),(R Z4014 u62 62),(R Z1655 u92 92),(R Z1655 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z1889 101),(R Z4046 u26 26),(R u65 Z32 65)⟩,⟨(R (R Z614 u75 75) u92 92),(R (R Z2275 u100 100) u124 124),(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,⟨(R u28 Z997 28),(R (R Z2858 u115 115) u127 127),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u92 92),Z3896,(R (R u91 (R Z1392 u75 75) 91) u92 92),(R (R u91 (R Z1392 u75 75) 91) u92 92)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1939 101),(R Z4114 u42 42),(R u65 Z130 65)⟩,⟨(R Z776 u75 75),Z2377,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u85 Z1073 85),(R (R u121 Z2945 121) u122 122),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1539,Z3931,Z1539,Z1539⟩⟩,⟨⟨Z334,(R u36 Z2029 36),Z4155,Z334⟩,⟨Z810,(R (R Z2461 u44 44) u64 64),Z810,Z810⟩,⟨Z1202,Z3305,Z1202,Z1202⟩,⟨(R Z1603 u127 127),(R Z3973 u50 50),(R Z1603 u127 127),(R Z1603 u127 127)⟩⟩,⟨⟨Z495,(R Z2166 u122 122),Z495,Z495⟩,⟨Z920,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z920,Z920⟩,⟨Z1231,Z3760,Z1231,Z1231⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4023 u42 42),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 Z1894 101),Z4069,(R u65 Z64 65)⟩,⟨Z648,Z2325,Z648,Z648⟩,⟨Z1031,Z2908,Z1031,Z1031⟩,⟨(R u60 (R u28 Z1414 28) 60),Z3903,(R u60 (R u28 Z1414 28) 60),(R u60 (R u28 Z1414 28) 60)⟩⟩,⟨⟨(R u36 Z160 36),(R u37 Z1961 37),(R Z4120 u42 42),(R u36 Z160 36)⟩,⟨Z786,Z2389,Z786,Z786⟩,⟨(R u85 Z1107 85),(R Z3155 u127 127),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1544,(R Z3938 u62 62),Z1544,Z1544⟩⟩,⟨⟨Z400,Z2052,Z400,Z400⟩,⟨Z816,Z2477,Z816,Z816⟩,⟨Z1216,(R (R Z3315 u124 124) u127 127),Z1216,Z1216⟩,⟨Z1635,Z3988,Z1635,Z1635⟩⟩,⟨⟨Z500,Z2170,Z500,Z500⟩,⟨Z927,(R u101 (R u85 Z2736 85) 101),Z927,Z927⟩,⟨(R u121 (R u91 Z1274 91) 121),Z3787,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z1755,Z4029,Z1755,Z1755⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u51 (R u36 Z1773 36) 51),(R Z4037 u26 26),(R u65 Z21 65)⟩,⟨Z506,(R Z2220 u75 75),Z506,Z506⟩,⟨Z936,Z2794,Z936,Z936⟩,⟨(R Z1339 u122 122),Z3829,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R u65 Z70 65),(R u101 (R Z1904 u69 69) 101),(R Z4077 u62 62),(R u65 Z70 65)⟩,⟨Z671,Z2366,Z671,Z671⟩,⟨(R Z1040 u92 92),(R u121 Z2937 121),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1500,Z3921,Z1500,Z1500⟩⟩,⟨⟨Z179,(R u101 Z1996 101),(R Z4131 u62 62),Z179⟩,⟨Z795,Z2421,Z795,Z795⟩,⟨(R u85 Z1157 85),(R Z3209 u122 122),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u91 Z1580 91),Z3948,(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩,⟨⟨Z405,(R u121 Z2096 121),Z405,Z405⟩,⟨Z822,(R Z2537 u115 115),Z822,Z822⟩,⟨Z1221,Z3668,Z1221,Z1221⟩,⟨Z1648,(R Z4002 u50 50),Z1648,Z1648⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z4042 u26 26) u50 50),(R u65 Z26 65)⟩,⟨Z606,Z2253,Z606,Z606⟩,⟨(R u91 Z979 91),Z2806,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u91 Z1389 91) u92 92),Z3881,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1936 101),(R Z4088 u50 50),(R u65 Z118 65)⟩,⟨(R Z772 u75 75),Z2372,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u85 Z1066 85),(R u121 Z2941 121),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1533,Z3927,Z1533,Z1533⟩⟩,⟨⟨Z289,Z2009,(R Z4143 u50 50),Z289⟩,⟨Z806,Z2435,Z806,Z806⟩,⟨(R u85 Z1171 85),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1587,(R Z3964 u26 26),Z1587,Z1587⟩⟩,⟨⟨Z488,Z2112,Z488,Z488⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2592 u122 122),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1226,Z3722,Z1226,Z1226⟩,⟨(R Z1657 u92 92),(R Z4017 u26 26),(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 Z1890 101),(R (R Z4048 u26 26) u62 62),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z615 u75 75) u92 92),Z2276,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,⟨Z1018,Z2859,Z1018,Z1018⟩,⟨(R u91 (R Z1393 u75 75) 91),Z3897,(R u91 (R Z1393 u75 75) 91),(R u91 (R Z1393 u75 75) 91)⟩⟩,⟨⟨(R Z139 u75 75),(R u101 Z1940 101),(R Z4115 u42 42),(R Z139 u75 75)⟩,⟨Z777,Z2379,Z777,Z777⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 (R u91 Z3041 91) 121),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1540,(R Z3932 u50 50),Z1540,Z1540⟩⟩,⟨⟨Z335,(R u36 Z2030 36),(R Z4159 u62 62),Z335⟩,⟨Z811,Z2465,Z811,Z811⟩,⟨Z1213,Z3306,Z1213,Z1213⟩,⟨Z1606,(R Z3979 u62 62),Z1606,Z1606⟩⟩,⟨⟨Z497,(R Z2167 u122 122),Z497,Z497⟩,⟨Z922,Z2686,Z922,Z922⟩,⟨(R u121 (R u91 Z1265 91) 121),Z3761,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4024,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1895 101),Z4070,(R u65 Z65 65)⟩,⟨Z657,Z2329,Z657,Z657⟩,⟨Z1034,Z2909,Z1034,Z1034⟩,⟨(R u28 (R (R Z1415 u26 26) u27 27) 28),(R Z3907 u42 42),(R u28 (R (R Z1415 u26 26) u27 27) 28),(R u28 (R (R Z1415 u26 26) u27 27) 28)⟩⟩,⟨⟨Z172,(R u101 Z1985 101),(R (R Z4122 u42 42) u62 62),Z172⟩,⟨Z787,(R u63 Z2392 63),Z787,Z787⟩,⟨(R u85 Z1108 85),Z3200,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1545,Z3940,Z1545,Z1545⟩⟩,⟨⟨Z401,Z2053,Z401,Z401⟩,⟨Z817,Z2478,Z817,Z817⟩,⟨Z1217,Z3586,Z1217,Z1217⟩,⟨Z1636,Z3992,Z1636,Z1636⟩⟩,⟨⟨Z501,(R (R (R Z2191 u41 41) u44 44) u59 59),Z501,Z501⟩,⟨Z929,(R u101 (R u85 Z2742 85) 101),Z929,Z929⟩,⟨(R u121 (R u91 Z1277 91) 121),Z3789,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1758,Z4030,Z1758,Z1758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1809,(R (R Z4039 u26 26) u42 42),(R u65 Z22 65)⟩,⟨Z507,(R Z2221 u75 75),Z507,Z507⟩,⟨(R u91 Z967 91),Z2796,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1340 u92 92) u122 122),Z3830,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 Z1932 101),(R Z4082 u42 42),(R u65 Z71 65)⟩,⟨Z713,Z2367,Z713,Z713⟩,⟨(R Z1041 u92 92),(R u121 Z2938 121),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1527,Z3922,Z1527,Z1527⟩⟩,⟨⟨Z181,(R u101 Z1997 101),(R Z4133 u50 50),Z181⟩,⟨Z796,Z2426,Z796,Z796⟩,⟨(R u85 Z1166 85),(R Z3210 u122 122),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1582,(R Z3950 u42 42),Z1582,Z1582⟩⟩,⟨⟨(R u65 Z437 65),(R u121 Z2100 121),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z823,Z2586,Z823,Z823⟩,⟨Z1222,Z3716,Z1222,Z1222⟩,⟨(R Z1653 u92 92),Z4008,(R Z1653 u92 92),(R Z1653 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z4044 u26 26),(R u65 Z27 65)⟩,⟨Z609,Z2256,Z609,Z609⟩,⟨(R Z985 u115 115),(R u63 (R u51 Z2811 51) 63),(R Z985 u115 115),(R Z985 u115 115)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u92 92),Z3883,(R (R u91 (R Z1390 u75 75) 91) u92 92),(R (R u91 (R Z1390 u75 75) 91) u92 92)⟩⟩,⟨⟨(R u65 Z126 65),(R u101 Z1937 101),Z4094,(R u65 Z126 65)⟩,⟨(R Z773 u75 75),Z2374,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u85 Z1068 85),(R u121 Z2943 121),(R u85 Z1068 85),(R u85 Z1068 85)⟩,⟨Z1537,(R Z3929 u42 42),Z1537,Z1537⟩⟩,⟨⟨(R Z298 u69 69),Z2011,(R Z4144 u50 50),(R Z298 u69 69)⟩,⟨Z808,(R (R Z2458 u44 44) u64 64),Z808,Z808⟩,⟨Z1182,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z1182,Z1182⟩,⟨(R u91 Z1591 91),Z3966,(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩,⟨⟨Z489,Z2161,Z489,Z489⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2593 u122 122),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1227,Z3756,Z1227,Z1227⟩,⟨(R Z1658 u92 92),Z4019,(R Z1658 u92 92),(R Z1658 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u101 Z1891 101),Z4066,(R u65 Z62 65)⟩,⟨(R (R Z616 u75 75) u92 92),(R u101 Z2304 101),(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,⟨Z1019,(R (R Z2884 u52 52) u64 64),Z1019,Z1019⟩,⟨(R u60 (R u28 Z1412 28) 60),Z3900,(R u60 (R u28 Z1412 28) 60),(R u60 (R u28 Z1412 28) 60)⟩⟩,⟨⟨Z141,(R u101 Z1941 101),(R (R Z4116 u42 42) u50 50),Z141⟩,⟨Z781,Z2382,Z781,Z781⟩,⟨(R u85 Z1103 85),(R u121 Z3137 121),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1541,Z3935,Z1541,Z1541⟩⟩,⟨⟨(R Z350 u69 69),Z2031,(R Z4163 u62 62),(R Z350 u69 69)⟩,⟨Z813,Z2471,Z813,Z813⟩,⟨Z1214,Z3310,Z1214,Z1214⟩,⟨(R u28 Z1611 28),Z3982,(R u28 Z1611 28),(R u28 Z1611 28)⟩⟩,⟨⟨Z498,(R Z2168 u122 122),Z498,Z498⟩,⟨Z923,(R (R (R Z2694 u100 100) u115 115) u124 124),Z923,Z923⟩,⟨(R u121 Z1268 121),Z3763,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4025,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u101 Z1896 101),(R Z4071 u50 50),(R u65 Z67 65)⟩,⟨(R Z665 u69 69),Z2344,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1036 u92 92),Z2911,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u85 Z1475 85),(R Z3910 u50 50),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z173,(R u101 Z1986 101),Z4124,Z173⟩,⟨Z790,(R u63 Z2401 63),Z790,Z790⟩,⟨(R u85 Z1109 85),(R Z3205 u122 122),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1550,Z3942,Z1550,Z1550⟩⟩,⟨⟨Z402,(R Z2059 u100 100),Z402,Z402⟩,⟨Z819,Z2483,Z819,Z819⟩,⟨Z1218,Z3617,Z1218,Z1218⟩,⟨Z1641,(R Z3996 u42 42),Z1641,Z1641⟩⟩,⟨⟨Z503,Z2201,Z503,Z503⟩,⟨Z930,(R u101 (R u85 Z2745 85) 101),Z930,Z930⟩,⟨(R (R Z1336 u92 92) u122 122),Z3791,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R Z1761 u100 100),(R Z4032 u62 62),(R Z1761 u100 100),(R Z1761 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z1814 u100 100) u115 115),(R Z4040 u26 26),(R u65 Z23 65)⟩,⟨Z565,(R Z2222 u75 75),Z565,Z565⟩,⟨Z968,Z2797,Z968,Z968⟩,⟨(R u91 Z1385 91),Z3861,(R u91 Z1385 91),(R u91 Z1385 91)⟩⟩,⟨⟨(R u65 Z115 65),(R u101 Z1933 101),Z4084,(R u65 Z115 65)⟩,⟨Z760,Z2369,Z760,Z760⟩,⟨(R u85 Z1060 85),(R u121 Z2939 121),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1529,(R Z3923 u26 26),Z1529,Z1529⟩⟩,⟨⟨Z184,(R u101 Z1998 101),Z4136,Z184⟩,⟨Z797,(R Z2429 u127 127),Z797,Z797⟩,⟨(R u85 Z1167 85),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u91 Z1584 91),(R Z3959 u62 62),(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩,⟨⟨(R u65 Z441 65),(R u121 Z2102 121),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z825,(R Z2588 u122 122),Z825,Z825⟩,⟨Z1223,Z3719,Z1223,Z1223⟩,⟨(R Z1654 u92 92),Z4010,(R Z1654 u92 92),(R Z1654 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 (R Z1888 u5 5) 37),(R Z4045 u26 26),(R u65 Z31 65)⟩,⟨(R (R Z612 u75 75) u92 92),Z2262,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,⟨Z989,Z2842,Z989,Z989⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u92 92),Z3885,(R (R u91 (R Z1391 u75 75) 91) u92 92),(R (R u91 (R Z1391 u75 75) 91) u92 92)⟩⟩,⟨⟨(R u65 Z127 65),(R u101 Z1938 101),(R Z4100 u62 62),(R u65 Z127 65)⟩,⟨(R Z775 u75 75),Z2375,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u85 Z1069 85),(R u121 Z2944 121),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1538,Z3930,Z1538,Z1538⟩⟩,⟨⟨Z332,(R u36 Z2028 36),(R (R Z4146 u50 50) u62 62),Z332⟩,⟨Z809,(R (R Z2460 u44 44) u64 64),Z809,Z809⟩,⟨Z1201,Z3304,Z1201,Z1201⟩,⟨(R u91 Z1596 91),(R Z3970 u42 42),(R u91 Z1596 91),(R u91 Z1596 91)⟩⟩,⟨⟨Z492,(R Z2164 u122 122),Z492,Z492⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1228,Z3758,Z1228,Z1228⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4021,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1892 101),(R Z4068 u42 42),(R u65 Z63 65)⟩,⟨(R Z617 u92 92),(R u101 Z2311 101),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1027,Z2907,Z1027,Z1027⟩,⟨(R u60 (R u28 Z1413 28) 60),(R Z3901 u26 26),(R u60 (R u28 Z1413 28) 60),(R u60 (R u28 Z1413 28) 60)⟩⟩,⟨⟨(R u36 Z159 36),(R u37 Z1959 37),(R Z4119 u42 42),(R u36 Z159 36)⟩,⟨Z784,(R u63 Z2388 63),Z784,Z784⟩,⟨(R u85 Z1106 85),(R u121 Z3138 121),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1542,Z3936,Z1542,Z1542⟩⟩,⟨⟨(R Z352 u69 69),Z2047,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z815,Z2476,Z815,Z815⟩,⟨Z1215,(R (R Z3311 u124 124) u127 127),Z1215,Z1215⟩,⟨(R Z1630 u64 64),(R Z3984 u26 26),(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩,⟨⟨Z499,(R Z2169 u122 122),Z499,Z499⟩,⟨Z924,(R (R (R Z2698 u100 100) u115 115) u124 124),Z924,Z924⟩,⟨(R u121 Z1271 121),Z3784,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1712,(R Z4026 u50 50),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1898 101),Z4074,(R u65 Z68 65)⟩,⟨(R Z668 u69 69),Z2358,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1037 u92 92),(R u121 Z2935 121),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u85 Z1481 85),(R Z3916 u62 62),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z175,(R u101 Z1987 101),(R Z4125 u50 50),Z175⟩,⟨Z792,Z2409,Z792,Z792⟩,⟨(R u85 Z1111 85),(R Z3206 u122 122),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1553,(R Z3944 u26 26),Z1553,Z1553⟩⟩,⟨⟨Z403,(R Z2060 u100 100),Z403,Z403⟩,⟨Z820,Z2484,Z820,Z820⟩,⟨Z1219,Z3652,Z1219,Z1219⟩,⟨Z1642,Z3998,Z1642,Z1642⟩⟩,⟨⟨Z504,(R Z2218 u75 75),Z504,Z504⟩,⟨Z932,(R u101 (R u85 Z2746 85) 101),Z932,Z932⟩,⟨(R (R Z1337 u92 92) u122 122),Z3826,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨Z1765,(R Z4035 u26 26),Z1765,Z1765⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2647172 ok2647172)
