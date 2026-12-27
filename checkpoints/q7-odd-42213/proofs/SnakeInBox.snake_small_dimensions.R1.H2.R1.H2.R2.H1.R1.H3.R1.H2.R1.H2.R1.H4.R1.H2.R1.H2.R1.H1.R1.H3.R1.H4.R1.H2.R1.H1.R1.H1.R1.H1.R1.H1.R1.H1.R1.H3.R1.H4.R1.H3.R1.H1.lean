import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (lf 8560118009301034123428) (lf 14564335813) (lf 9076843046387410583718)) (node (node (lf 11342520453) (lf 126453501706256) (lf 11342520453) (lf 11342520453)) (lf 91880723694654925561987088) (lf 16174948559) (lf 1974385)) (node (node (lf 117108257235077) (lf 131955757547606) (lf 117108257235077) (lf 117108257235077)) (lf 12953526425) (lf 123709622509781) (lf 16980598971)) (node (lf 12953329809) (lf 4362592303) (lf 1826911) (lf 3260685))) (node (node (node (lf 4630683653) (lf 3342667) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 1794253) (lf 16712016101)) (node (node (lf 113809185431687) (lf 1376296) (lf 113809185431687) (lf 113809185431687)) (lf 132503030800529) (lf 5839167571) (lf 132507191877809)) (node (node (lf 14429642899) (lf 138555109113976) (lf 14429642899) (lf 14429642899)) (lf 4228358203) (lf 16711950553) (lf 139105067180221)) (node (lf 10773132750418941878276) (lf 106115691421857) (lf 53332689952801) (lf 3326231))) (node (node (node (lf 4764803079) (lf 3211615) (lf 4764803079) (lf 4764803079)) (lf 3288719375) (lf 15906480325) (lf 68726792429613)) (node (node (lf 3422724115) (lf 125355600674856) (lf 3422724115) (lf 3422724115)) (lf 1482805) (lf 50583239802948) (lf 67076786634802)) (node (lf 7969822190145161576596) (lf 9224227824150620029082) (lf 14967070875) (lf 141304224751857)) (node (lf 1368103) (lf 1459221259950268420) (lf 194620404039779) (lf 3227943))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 16040730831) (lf 1957999)) (node (node (lf 46730922074117) (lf 123158187999296) (lf 46730922074117) (lf 46730922074117)) (lf 846777897163456660) (lf 47834326425623) (lf 2023655)) (node (lf 846764701211852940) (lf 139101174472891) (lf 139103322218715) (lf 3187075)) (node (lf 26940786663461) (lf 1468229558850871302) (lf 1062977070778040484) (lf 3195187)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (lf 8560118009301034107016) (lf 14564335753) (lf 136904835916005)) (node (node (lf 6198790635083801870468) (lf 1245208) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132503030849705) (lf 132505178595473) (lf 62129722499121)) (node (node (lf 14295670933) (lf 126458870415456) (lf 14295670933) (lf 14295670933)) (lf 16711622809) (lf 15101272279) (lf 68727732019293)) (node (lf 123708011454617) (lf 105565935583406) (lf 6510338135) (lf 3293455))) (node (node (node (lf 11074084997) (lf 3260753) (lf 11074084997) (lf 11074084997)) (lf 3984766962290204639244) (lf 5436448837) (lf 136905372803241)) (node (node (lf 44532435656713) (lf 1753174) (lf 44532435656713) (lf 44532435656713)) (lf 8855301943827497320592) (lf 5839151123) (lf 9445818464107210014928)) (node (lf 18143619768341) (lf 4228341811) (lf 9150593986187843240088) (lf 1153060609606910140)) (node (lf 95119098552453) (lf 141300197695665) (lf 53332622835744) (lf 3326235))) (node (node (node (lf 4765048839) (lf 3342687) (lf 4765048839) (lf 4765048839)) (lf 4228243471) (lf 1695823) (lf 13429788191944442740780)) (node (node (lf 3025491222364862709779) (lf 138549740404776) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 33538661720085) (lf 121510599237843) (lf 2023603)) (node (lf 155035032051730) (lf 68723570860085) (lf 53332555817045) (lf 141304224686273)) (node (lf 1324083581899038726) (lf 15369674949) (lf 59930162520133) (lf 3162411))) (node (node (node (lf 22541666164741) (lf 3252619) (lf 22541666164741) (lf 22541666164741)) (lf 62125695688745) (lf 14966972559) (lf 7584211023)) (node (node (lf 10182981044251920580612) (lf 136352327729216) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12013854871) (lf 47834259308566) (lf 1153058410315186392)) (node (lf 990895282450497676) (lf 106115557138605) (lf 16980353243) (lf 3260675)) (node (lf 26391030841380) (lf 15503909063) (lf 1892455) (lf 3178813)))) (node (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (lf 163831125229612) (lf 1044953874094915720) (lf 16175145191)) (node (node (lf 9731940485) (lf 116558433779736) (lf 9731940485) (lf 9731940485)) (lf 106114751766697) (lf 132506252353741) (lf 508967238280806448)) (node (node (lf 47830433718279) (lf 126459138850916) (lf 47830433718279) (lf 47830433718279)) (lf 101716973658265) (lf 14564384921) (lf 68727664902236)) (node (lf 29140078370853) (lf 35738356162593) (lf 12913153249393756520526) (lf 3277077))) (node (node (node (lf 11074183301) (lf 3227987) (lf 11074183301) (lf 11074183301)) (lf 12684992677) (lf 7315497029) (lf 1941613)) (node (node (lf 6493974569610265067656) (lf 1966192) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959840787) (lf 14295916691) (lf 9445818464106941382832)) (node (lf 17593863946260) (lf 4501284810151336230938) (lf 8255152219) (lf 8255299679)) (node (lf 125905424130181) (lf 9445602264933595545760) (lf 9445746397716005191888) (lf 3178789))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 6375989319) (lf 139104396091597)) (node (node (lf 14161207443) (lf 123157382692916) (lf 14161207443) (lf 14161207443)) (lf 32988905898004) (lf 990910679573217476) (lf 1859795)) (node (lf 14698111123) (lf 68723570810925) (lf 68725987057749) (lf 141303956119745)) (node (lf 127005338443943) (lf 125907840311429) (lf 59380406698052) (lf 3309867))) (node (node (node (lf 9731907719) (lf 1179664) (lf 9731907719) (lf 9731907719)) (lf 26941055115281) (lf 53331750412305) (lf 13503521126143398363182)) (node (node (lf 117108257235091) (lf 125358553464916) (lf 117108257235091) (lf 117108257235091)) (lf 1107986675349635222) (lf 122609976631447) (lf 1153058409375531192)) (node (lf 53328528744465) (lf 139101174472877) (lf 139103322218701) (lf 3350935)) (node (lf 101716168335525) (lf 127007486173319) (lf 61029808136231) (lf 3326269)))) (node (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (lf 12483674284) (lf 745549) (lf 15638257833)) (node (node (lf 918828891648401540) (lf 126454038577176) (lf 918828891648401540) (lf 918828891648401540)) (lf 132504104607917) (lf 16174948497) (lf 132507192107217)) (node (node (lf 118207768879251) (lf 131956831289446) (lf 118207768879251) (lf 118207768879251)) (lf 136902151184537) (lf 123709622493337) (lf 563017030879117372)) (node (lf 55528088969221) (lf 35738289143840) (lf 122610177982670) (lf 3211543))) (node (node (node (lf 1105927) (lf 3244381) (lf 1105927) (lf 1105927)) (lf 15906218125) (lf 14027432133) (lf 68727060930637)) (node (node (lf 7674638256168252850312) (lf 105564391079976) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12148170899) (lf 981902380739747986) (lf 1007667)) (node (lf 119307280507017) (lf 12819325083) (lf 14967087323) (lf 8188182622)) (node (lf 125906229436549) (lf 1613893) (lf 9445746397715736690848) (lf 3309861))) (node (node (node (lf 11208417415) (lf 3309933) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 7449731087) (lf 139104127590573)) (node (node (lf 29138736029715) (lf 136351522422836) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163571364) (lf 990910679573102740) (lf 16712130791)) (node (lf 10403094669) (lf 11658900734477227950124) (lf 12839492374438441861204) (lf 1157563659344150720)) (node (lf 15503581351) (lf 56630687948871) (lf 130307497681061) (lf 3260721))) (node (node (node (lf 84122371432581) (lf 116557896908816) (lf 84122371432581) (lf 84122371432581)) (lf 35737416572945) (lf 62128917192721) (lf 131407143362735)) (node (node (lf 10268876933) (lf 138552693194836) (lf 10268876933) (lf 10268876933)) (lf 12416622761) (lf 9076798002144061571222) (lf 8389615675)) (node (lf 1297089473536073744) (lf 16980091061) (lf 14832804045) (lf 3293449)) (node (lf 101716168319113) (lf 14564253893) (lf 60480052314150) (lf 3277119))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 14027366537) (lf 9076870068535266164902)) (node (node (lf 10268844169) (lf 131951059927056) (lf 10268844169) (lf 10268844169)) (lf 91882494649641645491191824) (lf 14027448465) (lf 62129856946257)) (node (node (lf 117110136316053) (lf 136353804124246) (lf 117110136316053) (lf 117110136316053)) (lf 16711688377) (lf 14564384981) (lf 16846119099)) (node (lf 15100813457) (lf 1432179870104240174) (lf 53332690034775) (lf 3326221))) (node (node (node (lf 4630814725) (lf 3178833) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 1794255) (lf 136904835899561)) (node (node (lf 113259362508934) (lf 1474612) (lf 113259362508934) (lf 113259362508934)) (lf 132504104607889) (lf 6107603027) (lf 141303419347177)) (node (lf 14429642887) (lf 4094124083) (lf 15101272217) (lf 141304224653533)) (node (lf 10773348923201055662084) (lf 106115691323553) (lf 53332555735073) (lf 3162395))) (node (node (node (lf 1543626759) (lf 3244383) (lf 1543626759) (lf 1543626759)) (lf 7449485359) (lf 13758931085) (lf 13429788193594314358860)) (node (node (lf 5570207763) (lf 126455112319016) (lf 5570207763) (lf 5570207763)) (lf 33538661834789) (lf 50583239802900) (lf 2056439)) (node (lf 7969822186296669536392) (lf 1548349) (lf 14698569883) (lf 141304224751841)) (node (lf 25841275035655) (lf 14295867589) (lf 15504023779) (lf 3260711))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 13745036271623) (lf 13745036271623)) (lf 1450033) (lf 14966972615) (lf 7584211047)) (node (node (lf 46732801155093) (lf 125357211287616) (lf 46732801155093) (lf 46732801155093)) (lf 12416606359) (lf 52232641372183) (lf 2023639)) (node (lf 990879889287708812) (lf 12685107381) (lf 15101305051) (lf 3195139)) (node (lf 22542605918217) (lf 14430101703) (lf 1044961022799544484) (lf 3227955)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (lf 385069) (lf 1044953874766020804) (lf 15638257893)) (node (node (lf 1206988890464952324) (lf 92369177608216) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 106114751783057) (lf 15101206733) (lf 62129789829200)) (node (node (lf 117110136283269) (lf 131956428636256) (lf 117110136283269) (lf 117110136283269)) (lf 106115288703145) (lf 136904298930391) (lf 68727732019261)) (node (lf 123708011454609) (lf 1581121) (lf 6510338127) (lf 3178773))) (node (node (node (lf 13221568645) (lf 3293521) (lf 13221568645) (lf 13221568645)) (lf 11879686309) (lf 6241787981) (lf 16175145129)) (node (node (lf 1771031555610981269512) (lf 1835104) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 1466419) (lf 12470404365078758055954) (lf 9445818464107210014896)) (node (lf 13745439023113) (lf 4228341787) (lf 1794139) (lf 1153060609606779068)) (node (lf 125905692598437) (lf 141300197695649) (lf 53332488618016) (lf 3178785))) (node (node (node (lf 2582715319200744800263) (lf 3162467) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 7449600047) (lf 5436465223) (lf 139104396091621)) (node (node (lf 10134659219) (lf 105565196386356) (lf 10134659219) (lf 10134659219)) (lf 32988906012708) (lf 119311307530389) (lf 2056419)) (node (lf 155037179535378) (lf 35738221977645) (lf 68725987057755) (lf 141304224555201)) (node (lf 1324114368627277863) (lf 14295801989) (lf 59930162520101) (lf 3195179))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446959) (lf 16040714383) (lf 7584210991)) (node (node (lf 10182981059645083369476) (lf 138551351017536) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 855785096216887446) (lf 51682885550102) (lf 1153058410315186360)) (node (lf 990895282853150860) (lf 12953559221) (lf 123709890928845) (lf 3293443)) (node (lf 22542538801160) (lf 14430036103) (lf 61029808365639) (lf 3244349)))) (node (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (lf 1433773) (lf 1044953874766020744) (lf 132506789404841)) (node (node (lf 11611021453) (lf 117657945423896) (lf 11611021453) (lf 11611021453)) (lf 97318390276241) (lf 123709085556881) (lf 62129789599792)) (node (node (lf 1252013892092182534) (lf 131956697071716) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 136901614280873) (lf 136903762043033) (lf 68727664902204)) (node (lf 55528357437477) (lf 35738221944865) (lf 123710025195735) (lf 3293461))) (node (node (node (lf 13221666949) (lf 3277139) (lf 13221666949) (lf 13221666949)) (lf 11611185293) (lf 7315628109) (lf 68727060930661)) (node (node (lf 7674566190327676371080) (lf 2031736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1378133375302656018) (lf 14698602707) (lf 9445818463007429755056)) (node (lf 13745371906056) (lf 12819341499) (lf 6376087635) (lf 8255299647)) (node (lf 99517413499013) (lf 9445602264933595480224) (lf 8302034753247350751392) (lf 3195173))) (node (node (node (lf 10134610055) (lf 3178861) (lf 10134610055) (lf 10134610055)) (lf 16040468655) (lf 7449731143) (lf 139104396091565)) (node (node (lf 14161240211) (lf 125356405981236) (lf 14161240211) (lf 14161240211)) (lf 103916265447589) (lf 990910679573217428) (lf 1859763)) (node (lf 119859250946194) (lf 11658630518499585720364) (lf 68725987057741) (lf 141303419248833)) (node (lf 11342766215) (lf 125908377182341) (lf 59380406698020) (lf 3326251))) (node (node (node (lf 92919001325703) (lf 92368640737296) (lf 92919001325703) (lf 92919001325703)) (lf 62125695672361) (lf 62127843434513) (lf 132507192058063)) (node (node (lf 12147925139) (lf 126458065109076) (lf 12147925139) (lf 12147925139)) (lf 1107989974287171734) (lf 118211661586583) (lf 2056315)) (node (lf 53330676293657) (lf 16980123837) (lf 15101305037) (lf 3178761)) (node (lf 92919941079177) (lf 127008023044231) (lf 60480052543558) (lf 3162431)))) (node (node (node (node (lf 2483134469) (lf 3244363) (lf 2483134469) (lf 2483134469)) (lf 1417261) (lf 745551) (lf 136905372803301)) (node (node (lf 1216014783430656015) (lf 131951596797976) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 132503030833297) (lf 132506252353681) (lf 132507192107185)) (node (node (lf 10268893319) (lf 138553901154406) (lf 10268893319) (lf 10268893319)) (lf 136901614182553) (lf 16711885013) (lf 68726725247036)) (node (lf 29140078338053) (lf 292768064666468384) (lf 1843297) (lf 3227927))) (node (node (node (lf 1006706695) (lf 3277149) (lf 1006706695) (lf 1006706695)) (lf 1433647) (lf 14832771277) (lf 68727060930605)) (node (node (lf 7674638256168252833928) (lf 116559507521576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1532083) (lf 1744981) (lf 811091)) (node (lf 119309428007061) (lf 16845889723) (lf 16846135515) (lf 8188182590)) (node (lf 810742502202318980) (lf 55531042086981) (lf 9445746396616225063072) (lf 3326245))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (lf 12819226767) (lf 4058707078566841466894) (lf 1080994217999302828)) (node (node (lf 46730922074131) (lf 138550545711156) (lf 46730922074131) (lf 46730922074131)) (lf 846777897163571348) (lf 1761367) (lf 16712130775)) (node (lf 10805747853) (lf 11658900736126696718380) (lf 12839492374438441861196) (lf 1157563658807279808)) (node (lf 15503515783) (lf 56630687883271) (lf 130307766132933) (lf 3309873))) (node (node (node (lf 9731907717) (lf 117657408552976) (lf 9731907717) (lf 9731907717)) (lf 62126769446953) (lf 12396644407632502292496) (lf 131957436235982)) (node (node (lf 12147957909) (lf 123159664394326) (lf 12147957909) (lf 12147957909)) (lf 12416622745) (lf 9076770979996205891734) (lf 1007707)) (node (lf 10805780625) (lf 16980091053) (lf 16980353237) (lf 3326217)) (node (lf 128105521160357) (lf 15637995717) (lf 131407143297191) (lf 3309887))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 155655) (lf 155655)) (lf 8560118005452542083208) (lf 15638143173) (lf 9076870067985174806694)) (node (node (lf 11342585993) (lf 136349106503696) (lf 11342585993) (lf 11342585993)) (lf 106114751783081) (lf 132506252353743) (lf 62129856946225)) (node (node (lf 12147925125) (lf 138552827412566) (lf 12147925125) (lf 12147925125)) (lf 12416524441) (lf 136903762043093) (lf 138555311210682)) (node (lf 15101075617) (lf 12953575611) (lf 6510338139) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3211601) (lf 9463472261) (lf 9463472261)) (lf 7315234853) (lf 14631420108) (lf 15638241449)) (node (node (lf 1187857) (lf 1572928) (lf 1187857) (lf 1187857)) (lf 8855301943827497320616) (lf 5704933395) (lf 141303419347153)) (node (lf 963853893275631750) (lf 4094124059) (lf 136904298930329) (lf 139104127525053)) (node (lf 10773348927599370608644) (lf 141300197744817) (lf 53332622934096) (lf 3195163))) (node (node (node (lf 2617434119) (lf 3293535) (lf 2617434119) (lf 2617434119)) (lf 4228243495) (lf 15906480269) (lf 13429734148748914294828)) (node (node (lf 3422740499) (lf 131952670539816) (lf 3422740499) (lf 3422740499)) (lf 33538661834773) (lf 46734747664404) (lf 2023651)) (node (lf 7969822190145161576584) (lf 35738222026805) (lf 9224371956933029675162) (lf 141304224751809)) (node (lf 56628003282983) (lf 15369609413) (lf 15436906723) (lf 3309863))) (node (node (node (lf 22541666164743) (lf 3309935) (lf 22541666164743) (lf 22541666164743)) (lf 35737416622121) (lf 16040714439) (lf 62129856897103)) (node (node (lf 46732801122309) (lf 126456722931776) (lf 46732801122309) (lf 46732801122309)) (lf 12819308711) (lf 51682885648454) (lf 2039929)) (node (lf 990895282853200020) (lf 139100906021045) (lf 139103053766869) (lf 3227907)) (node (lf 26940786663433) (lf 15503843527) (lf 1062975421309026468) (lf 3309875)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (lf 483373) (lf 972891882010476680) (lf 128108608659625)) (node (node (lf 1207006482650996740) (lf 98966247473176) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 132504104607919) (lf 16174948557) (lf 62129789829168)) (node (node (lf 1237015) (lf 136354475212896) (lf 1237015) (lf 1237015)) (lf 106115288703129) (lf 123709622509721) (lf 68727731888189)) (node (lf 1008911880453030032) (lf 35738356260913) (lf 6376087639) (lf 3195157))) (node (node (node (lf 11074117765) (lf 3342673) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 7315529805) (lf 16712016041)) (node (node (lf 2951623176328392572936) (lf 1867876) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 3959857203) (lf 14430150867) (lf 8892402629997261095088)) (node (lf 18143619768329) (lf 8254906427) (lf 6376104027) (lf 1139548160517701820)) (node (lf 99517145063557) (lf 7121298999747529801888) (lf 141302345441489) (lf 3244321))) (node (node (node (lf 10134560903) (lf 3228003) (lf 10134560903) (lf 10134560903)) (lf 4058562945784431820814) (lf 6376005711) (lf 132507057823949)) (node (node (lf 14161191059) (lf 116560312827956) (lf 14161191059) (lf 14161191059)) (lf 32988906012692) (lf 117112149942421) (lf 2056403)) (node (lf 155037179789339) (lf 68723839311925) (lf 68725718605909) (lf 141303956250849)) (node (lf 1324114368627269638) (lf 15369543813) (lf 55531981545509) (lf 3244331))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 62125695688721) (lf 1712209) (lf 7449927759)) (node (node (lf 10268876947) (lf 117661971955796) (lf 10268876947) (lf 10268876947)) (lf 1107989974287270054) (lf 119311441649815) (lf 1153058410315055288)) (node (lf 1318945) (lf 139101174472885) (lf 139103322218709) (lf 3318163)) (node (lf 26391030841352) (lf 15503777927) (lf 61029808365607) (lf 3277117)))) (node (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (lf 1532077) (lf 1044953874766004360) (lf 16712016103)) (node (node (lf 13758505101) (lf 123155503644696) (lf 13758505101) (lf 13758505101)) (lf 132503030833321) (lf 16175079633) (lf 62129655382064)) (node (node (lf 1252047976952643590) (lf 136354743648356) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 106115288604825) (lf 15101272277) (lf 68727664771132)) (node (lf 29139809902597) (lf 292768064666468384) (lf 123710025162959) (lf 3326229))) (node (node (node (lf 13221798021) (lf 3178845) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 6241755149) (lf 62129722662989)) (node (node (lf 7674638247921714299016) (lf 2064508) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482931) (lf 14430134419) (lf 1007715)) (node (lf 17593863946248) (lf 12685107355) (lf 8255168603) (lf 8255168575)) (node (lf 125906229502117) (lf 9445602264933327044768) (lf 9445746397716005191840) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3195245) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 5302181903) (lf 132507057627309)) (node (node (lf 7748434236364146507923) (lf 126455917625396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101716973625493) (lf 972894631594852500) (lf 1728691)) (node (lf 12684894363) (lf 11658900736126696767540) (lf 68725718556749) (lf 1157563659344281824)) (node (lf 15503532199) (lf 1026937276964839556) (lf 55531914428452) (lf 3178801))) (node (node (node (lf 10268778631) (lf 98965710602256) (lf 10268778631) (lf 10268778631)) (lf 35737416605713) (lf 62128917192781) (lf 132507192058031)) (node (node (lf 14295408787) (lf 131955623329876) (lf 14295408787) (lf 14295408787)) (lf 1107989973884518550) (lf 9076798002144061571270) (lf 1024123)) (node (lf 53330676293649) (lf 12685058221) (lf 16980386013) (lf 3211529)) (node (lf 101716705222821) (lf 1035945575865442438) (lf 60480052543526) (lf 3211583)))) (node (node (node (node (lf 4630618117) (lf 3260747) (lf 4630618117) (lf 4630618117)) (lf 3288703013) (lf 181425459019852) (lf 16175145189)) (node (node (lf 1216014783430647814) (lf 136349643374616) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 106114751733905) (lf 8855446076609906966672) (lf 141303419363537)) (node (node (lf 118207768879239) (lf 136355548954736) (lf 118207768879239) (lf 118207768879239)) (lf 9150449853405299277976) (lf 14564368537) (lf 141304224768189)) (node (lf 55528894341157) (lf 35738289045536) (lf 53332690051153) (lf 3277079))) (node (node (node (lf 1543577607) (lf 3293533) (lf 1543577607) (lf 1543577607)) (lf 3288719399) (lf 15906513101) (lf 62129722466349)) (node (node (lf 1543675923) (lf 117659019165736) (lf 1543675923) (lf 1543675923)) (lf 1466515) (lf 51132995624981) (lf 811059)) (node (lf 6789122479188201341064) (lf 12550824091) (lf 14967070931) (lf 8188051518)) (node (lf 1026915284316102788) (lf 55531042021381) (lf 1859683) (lf 3162407))) (node (node (node (lf 13356032135) (lf 3162479) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 14027448519) (lf 1135039063399170220)) (node (node (lf 46732801122323) (lf 116561118134336) (lf 46732801122323) (lf 46732801122323)) (lf 828761849185206420) (lf 52232641470535) (lf 2040055)) (node (lf 12684894357) (lf 106115557187765) (lf 12839492372788973043788) (lf 1157561459784024256)) (node (lf 1035923583082487942) (lf 1468229559387799623) (lf 130307497435301) (lf 3326257))) (node (node (node (lf 92919001325701) (lf 123154966773776) (lf 92919001325701) (lf 92919001325701)) (lf 62125695639569) (lf 12396716465226540220432) (lf 131957436039342)) (node (node (lf 14295441557) (lf 125358687682646) (lf 14295441557) (lf 14295441557)) (lf 16711622837) (lf 9076798002144061472918) (lf 1007675)) (node (lf 12953329817) (lf 1564735) (lf 16980353229) (lf 3178765)) (node (lf 128104447385737) (lf 14564335815) (lf 9076870068535266394310) (lf 3326271))))) (node (node (node (node (node (lf 141838207991812) (lf 3260741) (lf 141838207991812) (lf 141838207991812)) (lf 8560118009301034123400) (lf 14564237449) (lf 132506789404901)) (node (node (lf 11342651529) (lf 138548129792016) (lf 11342651529) (lf 11342651529)) (lf 97318524493969) (lf 123709085573265) (lf 62129856716849)) (node (node (lf 14295408773) (lf 125359358771296) (lf 14295408773) (lf 14295408773)) (lf 16711622825) (lf 119311441764505) (lf 2072701)) (node (lf 106113677861009) (lf 12953575599) (lf 53332690001999) (lf 3211535))) (node (node (node (lf 10000343173) (lf 3244369) (lf 10000343173) (lf 10000343173)) (lf 7315365933) (lf 1679437) (lf 16712081641)) (node (node (lf 26940249612297) (lf 1736788) (lf 26940249612297) (lf 26940249612297)) (lf 8855234388183685070992) (lf 6107619411) (lf 132507057660081)) (node (lf 1253401) (lf 8254890043) (lf 16711884953) (lf 1153060609606910172)) (node (lf 99517413531813) (lf 141300197744801) (lf 53332622934048) (lf 3277083))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 8707854109071898083468) (lf 13429788193594314162220)) (node (node (lf 5570224147) (lf 136350717116456) (lf 5570224147) (lf 5570224147)) (lf 29140480991253) (lf 50583239688212) (lf 2023635)) (node (lf 7969822190145161560200) (lf 68723839311931) (lf 1810525) (lf 141304224686305)) (node (lf 56627600613383) (lf 13758931077) (lf 1876069) (lf 3326247))) (node (node (node (lf 13745036271621) (lf 3342703) (lf 13745036271621) (lf 13745036271621)) (lf 26941189333009) (lf 16040845519) (lf 62129856897071)) (node (node (lf 10182836929063844724740) (lf 131954281152576) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12416508055) (lf 51682885648406) (lf 141303956054201)) (node (lf 990895282853200012) (lf 16980091067) (lf 14832853205) (lf 3252619)) (node (lf 26940786647049) (lf 13893165191) (lf 1062977070777794724) (lf 3326259)))) (node (node (node (node (lf 9798992004) (lf 3211591) (lf 9798992004) (lf 9798992004)) (lf 483375) (lf 1044949476048404616) (lf 136905372803303)) (node (node (lf 1207006484530044932) (lf 105563317338136) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 132503030849681) (lf 14027432081) (lf 508967238280806448)) (node (node (lf 47830433718291) (lf 138553498501216) (lf 47830433718291) (lf 47830433718291)) (lf 136902151184565) (lf 16711885015) (lf 68726792364093)) (node (lf 1351717) (lf 35738356260897) (lf 6376054863) (lf 3227925))) (node (node (node (lf 13221601413) (lf 3162451) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 6241755205) (lf 9150666052579048063144)) (node (node (lf 2951695233922430500872) (lf 1884262) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 3557187603) (lf 14698586323) (lf 9445818464107209818288)) (node (lf 18143619751945) (lf 3959840795) (lf 6241869907) (lf 1153060608667254972)) (node (lf 125906229469349) (lf 9445602264933595545776) (lf 141302345441441) (lf 3326241))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 7449747535) (lf 132507057823917)) (node (node (lf 10403111059) (lf 117659824472116) (lf 10403111059) (lf 10403111059)) (lf 29140413874196) (lf 121510599237829) (lf 2056371)) (node (lf 12550627475) (lf 68723839311917) (lf 53332555767885) (lf 141303956250817)) (node (lf 11745435815) (lf 125908377247941) (lf 59930162274341) (lf 3260715))) (node (node (node (lf 9740061023700435124228) (lf 83572547584016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416605737) (lf 62128917192783) (lf 7449927727)) (node (node (lf 99516071190675) (lf 123159530176596) (lf 99516071190675) (lf 99516071190675)) (lf 1107989974287270038) (lf 122609976631495) (lf 1121531562716496056)) (node (lf 35736342700049) (lf 12953559213) (lf 15101305045) (lf 3326211)) (node (lf 26391030824968) (lf 127008023109831) (lf 56631493189671) (lf 3309885)))) (node (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 647245) (lf 136904835915945)) (node (node (lf 13758472325) (lf 125354526933016) (lf 13758472325) (lf 13758472325)) (lf 106114751766673) (lf 15101206673) (lf 141303419363565)) (node (node (lf 10268893331) (lf 138553766936676) (lf 10268893331) (lf 10268893331)) (lf 136902151184553) (lf 136904298930389) (lf 563017030879117372)) (node (lf 55528894308389) (lf 35738289143856) (lf 123160269373646) (lf 3162391))) (node (node (node (lf 7231862348606289805445) (lf 3195229) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906349229) (lf 3984911095072614285324) (lf 62129722662957)) (node (node (lf 7674638256168252850316) (lf 98967321215016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 14698569875) (lf 1007699)) (node (lf 17593863929864) (lf 16845873339) (lf 4501428942933745877018) (lf 7449862207)) (node (lf 125905692565637) (lf 9445602263833815416992) (lf 9445746397716005126304) (lf 3260709))) (node (node (node (lf 13355835527) (lf 3260781) (lf 13355835527) (lf 13355835527)) (lf 11745419407) (lf 7449862223) (lf 139104127590605)) (node (node (lf 1220629) (lf 131953475846196) (lf 1220629) (lf 1220629)) (lf 103915996881045) (lf 990909030104334484) (lf 1126035161941164210)) (node (lf 14832378011) (lf 11658900736126696767532) (lf 12839366271999406669900) (lf 1157563659344281792)) (node (lf 127004935774343) (lf 1630279) (lf 59380406452260) (lf 3211569))) (node (node (node (lf 11342520455) (lf 105562780467216) (lf 11342520455) (lf 11342520455)) (lf 62126769446957) (lf 53331750395921) (lf 132507191861423)) (node (node (lf 117110136283283) (lf 136353669906516) (lf 117110136283283) (lf 117110136283283)) (lf 12953526453) (lf 8191327264458147414166) (lf 8389615707)) (node (lf 1297089471455625232) (lf 139100905971885) (lf 139103053717709) (lf 3227913)) (node (lf 97318121808009) (lf 14027382981) (lf 56631426072614) (lf 3244351)))) (node (node (node (node (lf 2483200005) (lf 3293515) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 1695949) (lf 132506789388457)) (node (node (lf 96216999387271) (lf 138548666662936) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607913) (lf 1728595) (lf 141303419363505)) (node (node (lf 14429659287) (lf 138554572243056) (lf 14429659287) (lf 14429659287)) (lf 1531963) (lf 136903762026649) (lf 139105067180253)) (node (lf 55528894275589) (lf 35738154827808) (lf 53332690051105) (lf 3293463))) (node (node (node (lf 2617319431) (lf 3342685) (lf 2617319431) (lf 2617319431)) (lf 4228259887) (lf 14832738501) (lf 68726792429645)) (node (node (lf 1812111379) (lf 123156577386536) (lf 1812111379) (lf 1812111379)) (lf 12550824083) (lf 51132995510293) (lf 679987)) (node (lf 7969714099905612644488) (lf 16845856923) (lf 16846151899) (lf 7382745150)) (node (lf 1026919682631049348) (lf 1459212463857246212) (lf 6913040483) (lf 3211559))) (node (node (node (lf 7305658333200028598407) (lf 3211631) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452239) (lf 14966989007) (lf 1135037413527748780)) (node (node (lf 29138736029701) (lf 117660629778496) (lf 29138736029701) (lf 29138736029701)) (lf 846776247694688404) (lf 52232641470487) (lf 16577781975)) (node (lf 14832378005) (lf 12953559227) (lf 123709890978005) (lf 3162371)) (node (lf 1384489) (lf 1468220762757849094) (lf 1062977070778040516) (lf 3162419))) (node (node (node (lf 10268778629) (lf 125353990062096) (lf 10268778629) (lf 10268778629)) (lf 62126769446929) (lf 15101206735) (lf 131407076245678)) (node (node (lf 99516071190661) (lf 126458199326806) (lf 99516071190661) (lf 99516071190661)) (lf 12953526441) (lf 9076798001593970114710) (lf 16980599003)) (node (lf 15100813465) (lf 4362592315) (lf 9298167940976811344076) (lf 3195149)) (node (lf 6789194545579406164104) (lf 14564253833) (lf 9076870068535266394278) (lf 3350935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x248e1ec858709c9 0xbca492c57b0e59 0xb82175c2eb0d92 0x6ce08281b306ea) (w 0xb82179c2b505dd 0x1cf2493c105035a 0x128427349298dea 0x1c4435b84c09257)) (q (w 0x24be35b873c925b 0x3a498c619081d 0x262499c07500fe 0x38c16644438886) (w 0xdac18682da926b 0x24e62a985a6926f 0x24ee36486d30bfd 0x54a49ec6630e75))) (q (q (w 0x58e0b1816b066a 0x3a19ac6bf09cd 0x134c019893f81ea 0x1b34269494189a2) (w 0x130a4a2c7271287 0x1b1c27e49478942 0x16541f184f789ee 0x25261e584d489fb)) (q (w 0x218c3e1494b8216 0x23a418d88b88f87 0x1d143a188e0929b 0x243c3a888ea929f) (w 0xc3445c494f929e 0x16fc2f949518622 0x236428d88cc92a7 0x23a428d88dc92ab)))) (q (q (q (w 0x149c28e88f692af 0x227428d889092b3 0x148c486495992b2 0x148444a495b8a4e) (w 0x23324adc95b113a 0xc644a6495d8a3a 0x2586436881892bf 0x25344af8315118d)) (q (w 0x215e4318856929b 0x23ba4afc1891155 0x17a4b1c5230a3a 0x18b4378496587d6) (w 0x22e431288e292cf 0x25ae28e88dc92d3 0x22e24b6c6250bbd 0x223a4b7c301060a))) (q (q (w 0x25c64b7888b05fe 0x13ea4b9c3e90c01 0xc5c44e497587d2 0x25364a6888b111e) (w 0x1ce24bbc6f50e71 0x25ee27289798d6e 0x23824bec3c309a1 0x148c455497f8a46)) (q (w 0x260e37a873a9303 0x1bc23d2c86d0f49 0x3ec45149858c4e 0x262636482da930f) (w 0x13624c5c2910431 0xa7c1db498d8786 0x264624a85ba931f 0x1cba4c9c6b90e71))))) (q (q (q (q (w 0x1db43cf49958c96 0x232c18a88b68edb 0x198c349479f92a2 0x1f44423881e92a3) (w 0x1bb24cbc211083a 0x74c17849998db6 0x267636e86ec9337 0x3dc4cfc2b905b5)) (q (w 0x115422c897a9343 0x268e31686ee88ab 0x3a4d2c29f075d 0x16242d449a787d6) (w 0xdb439549a99126 0x8443b887d29357 0x26b625684d28fa7 0x17524d7c1d305d5))) (q (q (w 0xde439549b18d7a 0x26d61eb84e49367 0x1e6a4dbc7010431 0x198c39f479b90d2) (w 0x26ee2bd84d29373 0x159c4dec5790849 0xbec18288b6937f 0x1e863b887a09383)) (q (w 0x8ac10c49c38226 0x15f4328872e938b 0x272615e800e938f 0x7544e5c6e10c05) (w 0x273e1bc82da939b 0x273a4e8c1cf05d5 0x274e08489cf856a 0x275646881891195)))) (q (q (q (w 0x1cba4ebc17f1155 0x1d241db49d98c62 0x1bec39e49db853e 0x1b1c36a82f093bb) (w 0x278635c873c93bf 0x3a2a2c6ff0a89 0x15a421249e381da 0x279e35f84c493cb)) (q (w 0x81a3e8c7d10421 0x26ca0ebc61903ae 0x119433f49e98aea 0x27b622086a893d7) (w 0x27be14881a70411 0x27c632982950d65 0x3a4f9c92f09cd 0x27d6454811d0232))) (q (q (w 0x1aaa4fbc6e305e1 0x27e63158209046a 0x27ee315829f040d 0x27f60be8373076d) (w 0xb424a0c9bf1281 0x41c26c49ff832e 0x109400785790786 0x25064a084af0962)) (q (w 0x278a500c5791319 0x20c09f4a0381f2 0x281e37a8714940b 0x1c12504c6f50e25) (w 0x283610b8a0b8a7e 0x283e18482fd1119 0x51a508c1970595 0xf242f14a1381f2)))))) (q (q (q (q (q (w 0x285e38186d6942b 0xb3250cc58909c9 0x146c4a04a1b8d7e 0x217a4a0c05d07ca) (w 0x19c450ec41d12c2 0x1d92510c381143f 0x1c3e68a2390d2 0x178c11a865c944b)) (q (w 0xddc10c4a278bbe 0x28ae0cb81e89453 0xb6c514c3651451 0x1c511881a945b) (w 0x21a440d4a23883a 0x28c635a85d2945f 0x177a519c2b505b9 0x1c0436b4a358cae))) (q (q (w 0xdec10c4a37857e 0x15f44f2436786ce 0x28ee0cb85d49473 0x3523b7c7710edd) (w 0x21ac40b47718572 0x1df6047841d0efa 0x28f626086bb0ba1 0x1b5a51fc0f3001d)) (q (w 0x128450c4a418576 0x291603d84149487 0x273a4cfc0f3133d 0x1bcc39e4a4781e6) (w 0xaec10c4a4986fa 0x293608289ce9497 0x2fe26180bf0291 0x1b5a0a4c6f50e21)))) (q (q (q (w 0xf5c50c4a4f8dfe 0x175a529c4a114a3 0xe141d84a55832e 0x296635f84c094af) (w 0x197c358822f0d51 0xd341cf4a5b8d52 0x297e31d871294bb 0x16a2530c27b14b9)) (q (w 0x1adc2614a6388f2 0x1d9c3b2800694cb 0x1d9e18186f08ecb 0x130a533c6bf0985) (w 0x93c1d74a698aa2 0x299c1674a6b84aa 0x1ac421e865e94cf 0x1ac09a4a6d8d56))) (q (q (w 0x29c62c488a894df 0x1c52539c4b3142d 0x1f4c4334a75869a 0x29e6086813094ef) (w 0xbba53dc4310e21 0xb62525c1d91496 0xcec36b4a7d856a 0x76410c8a4b0576)) (q (w 0x2a061be873a94ff 0x28ca512ca250421 0x38c5334a8385fa 0x2a1e35c82cc950b) (w 0x2a2653a834d01c6 0x1c423e6c7cd0421 0x1742545c4c30d6e 0x206c20e4a8d8d6a))))) (q (q (q (q (w 0x2a3e1ae82189037 0xdd61ba83630431 0x26cc548c6cf05bd 0x2a5613d8a2a9527) (w 0xb6a54bc03105b5 0x38c1674a998462 0x2a7615582de9537 0xbca54fc2fd14f9)) (q (w 0x19642f04aa185fa 0x1d843af80069547 0x1d8618188ea8ebf 0x2a962a880e3128d) (w 0x1c42553c10d09d5 0x2aae37a8aa98c66 0x21b4556c7f50705 0x16a2557c41d1032))) (q (q (w 0xaec1a04ab188de 0x294e52988a89567 0x294a55aca4d001d 0x16242d34a5387d2) (w 0x237a55cc547156f 0xdfc53b4abb8606 0x1ce439e824b0ce2 0x2af628d86e894ef)) (q (w 0x229a55fc46d0b51 0xad45164a5394a6 0x2b0628d86ee945b 0x4da561c3d30bc5) (w 0x25045294ac581be 0x294e35c87149283 0x21ac3d14ac7859a 0x2b261e984d88f47)))) (q (q (q (w 0x1c5a565c5891179 0x2b3631887178dea 0x1bba567c5270ddd 0x149c3744ad18a3e) (w 0x2b5625684f895a7 0x1bba568c30915a1 0xcf436b4ad78612 0xd44389433d867e)) (q (w 0x2584420433f8c76 0x21c0a34841883a 0x2b66293831b12c3 0xe7a56dc10d09d1) (w 0xda45474add84f2 0xd7c1b78218951f 0xdbe335873886bf 0x136256fc2fd0dd5))) (q (q (w 0x18c43464ae18772 0x2b9635e85d295c7 0x14143774ae7859e 0x2bae35d85f295d3) (w 0x142c4cc4aed89d2 0x1b3c11582d89333 0x1ce2577c22f0e52 0x145c3764af18cc6)) (q (w 0xa9257ac75115e7 0x2bde1288389042a 0x2be610982150711 0x1b6430485c30c01) (w 0xe141c3821895f7 0x2c004812495fb 0xad454b8a9e95ff 0x12cc2c984f4952f))))))) (q (q (q (q (q (q (w 0x2c0e25a84fa9603 0x3a582c6e30242 0x1ad43884b078242 0x17e2585c5d11613) (w 0x16fc2fa4b0d8cc6 0x200e4368802961f 0x18843774b11904a 0xb6258ac5211627)) (q (w 0x2c5e10a82b7037a 0x2c6602d805d05e1 0x265a58dc4650cf9 0x17fa58ec66d0cde) (w 0x18543774b1f8b86 0x772591c5211643 0xbc41778b1904aa 0x2c3a592c11f09f6))) (q (q (w 0xa416e4b278cc6 0x17ca594c0ff028e 0xe1c1af4b2b8cc6 0x295a596c3b5076e) (w 0xa64146821906be 0x198c3464a57965a 0x2cc635a85f2965f 0x2cce2b8848b0b75)) (q (w 0x2cd624285950b71 0x16d259bc5730b75 0x284a59cc5930ac6 0x18cc3894a1380fe) (w 0x2cf61eb86049677 0xdf44944b3f8cc2 0x2d0e08682f09683 0x9c0a04b458382)))) (q (q (q (w 0x18243774b47828a 0xa6410c4b498db2 0xec41db8385070e 0x2d360ec82ec9697) (w 0x1d2c5a7c5750e55 0x2d4e1c2821896a3 0xb825aac3b90ba9 0x1ca25abc0270052)) (q (w 0x198c4794b598c96 0x9444e24b5b91ea 0x2d760288600938b 0xb6c17082b71389) (w 0x1dbc0034b5f876e 0x2d862c984f68edf 0xbc25b1c28d151d 0xe1c5474b6583b6))) (q (q (w 0x2e25b3c3b7076a 0xccc1c44b69892e 0x2db60dc82dc96d7 0xbc25b7c25905d9) (w 0x2dc615a82f304aa 0x2dce36187010432 0xbca5a6c6e11699 0x2dc45b54b758dc2)) (q (w 0xfb42094b6b85e6 0x2a6654c82dc96ef 0x2de60e0837d05d5 0x9e44414b7b8e7e) (w 0x93c1754b7d84f6 0x2e06016816a96ff 0x1cb25c1c5bf0bed 0xa925c2c6310de6))))) (q (q (q (q (w 0x2dac16d4b878456 0x8d43974b89856a 0x13c02a80b09717 0x2e3e02c82ec971b) (w 0x177a5c8c56d09a5 0x8625c9c64d078a 0x17f25cac37106c2 0x2dfc1da4b978b86)) (q (w 0x9f44734b7f870e 0x176c3934b9990ee 0x2e7629089849737 0xf0420e8a2f1009) (w 0x2d9c5b18b4a945f 0x1c9c36585e496c7 0xdb45af83b096cf 0xb411981bc96bf))) (q (q (w 0xbe0178442973f 0x2a82221c50909f9 0x1b7456f44fd8dba 0x2b7e36d8ae89543) (w 0x24da574c74d1739 0x1dc0eb493781f6 0x27be18589ee83af 0x2c8a54bc2fd152d)) (q (w 0xddc5774b238db2 0x27e614a89f895df 0x1152525c6e11495 0x1b8453f44558b1e) (w 0x1dae3b5800694ff 0x1a3b1c763000d 0x1f2410840078ed2 0x1f263e582108ed3)))) (q (q (q (w 0xaca108c7cf0421 0x1f8415947cb8fc6 0x1f863f282b28f9f 0xaca3efc7df0565) (w 0x205c20e42b38fce 0x1f9640c841c8fc7 0x10723f3c81d0839 0x208420e4817903e)) (q (w 0x206641884aa883b 0x12aa40ec8330955 0x21342e044ab905e 0x208642885c0903f) (w 0x1702417c84f0b81 0x21ac3f945c19096 0x1e1643587848fe7 0x1ef23cbc86b0f2d))) (q (q (w 0x21ac40647bd90d6 0x20c6435885c901b 0x1f7a3b4c86b0ed1 0x21ac3f147df90d6) (w 0x12ae43584aa8fc7 0x1dfa2e0c86b0b81 0x21b43c6477f90da 0x1ece43687b28f1b)) (q (w 0x2152419c86d106d 0x21b43b1483790da 0x1f2643687c88ec7 0x1f923e7c86d0f9d) (w 0x21a43bb47e590da 0x1e3e434878e8eef 0x1f023dac8690f69 0x21a440247c190d2)))))) (q (q (q (q (q (w 0x20464348810900b 0x20623e5c8690f95 0x21a440f481990d2 0x1ede43187b6903f) (w 0x1e02403c863100d 0x218c3ec478190c6 0x20a643188288fb3 0x842003c863000d)) (q (w 0x218c3f3421190c6 0x1de642387788fcf 0x1e4a3c4c8470f11 0x211c4044793908e) (w 0x204e42388129013 0x20f2415c8471055 0x211c422483d908e 0x1dae423876a908b))) (q (q (w 0x1ff240bc847102d 0x1ffc3dd47fd8ffe 0x1ea63ff87a88f77 0x1dea3e3c7ff0f8d) (w 0x1ffc3ca477b8ffe 0x1fc63ff87f08f2b 0x1eba3c1c7ff0f05 0x1ffc3ee47af8ffe)) (q (w 0xace3ff82b28fbb 0x2c923ffca4b05d5 0x65c57348478dc6 0x46c08b800e9097) (w 0x65c4d882ca909b 0x21461e5800e909f 0x134c26c88558962 0xab4512485d8ada)))) (q (q (q (w 0xb340ca8863855e 0xf2420a486985a2 0x6f2435c4950c3a 0x21b616e8a990052) (w 0x187424a83cd0829 0x292e57282ca9363 0x754573c6e10c01 0x198c5bd8b0e964b)) (q (w 0x196c11b872a96f7 0x136422086cd173b 0x15b45d0c94509a6 0x2e9612882a89747) (w 0x8845d3c431132d 0x23525d4c5d30baa 0xe725d5c8d70cc6 0x6b416e4bad84fe))) (q (q (w 0x2ec60e9800e975f 0x3a5cecb9d0e4d 0x1ac0f74bb38962 0xa5c5a94bb584fa) (w 0x2d4e1db83b10516 0xa2c5dbc3870769 0x169a5dccb53172a 0xee426b4bbb8a8e)) (q (w 0x2cec35c8a10977b 0x48c5c682f0977f 0x198439d4bc18dc6 0x2f1601882d89787) (w 0x86458bcb17056e 0xedc1d88aef04a2 0x20041df4bc796be 0x17443f181991793))))) (q (q (q (q (w 0x9ec1cf4bcb8ba6 0x2f3e5cf816a979b 0x2c242e94bd185c2 0x12942518a229613) (w 0x2f5623a85aa97a7 0x1aec170818f0ba9 0x2f5e26384c101ae 0x130a5ecc2350cb5)) (q (w 0x279c1664bdb97a6 0x1cac11789b697bb 0x71c51249b78e5e 0xdb45e34bdf838a) (w 0xc411a81bc978f 0x1cac36782d905b6 0x7040f44be18e5e 0xad453e82ed031e))) (q (q (w 0xadc58b82da97c7 0xa5c1458218962f 0x7bc03080ba852f 0x2f960ef818f173e) (w 0x27725f3c37d0759 0x11d420e49dd8b0a 0x18d420e4be988de 0x2fb637d873897d7)) (q (w 0x1b3c3964bef97d2 0x24c04a82df0cb6 0x1a2a5f8c16b173e 0x1b3427d4bf38c6a) (w 0x2fb62c28bec97eb 0x2fde34987370b51 0x2fe63b487e906b1 0x168c237847517b5)))) (q (q (q (w 0x1bec05f853697f7 0x1f4c3d38be90946 0x4bc5fd40bf8422 0x2f8a5fdc06900ca) (w 0x2c5c14b4bfd8dc6 0x1c3ce42978752 0x36c0228bff822a 0x4dc09a81ed01c2)) (q (w 0x300e17b83ac9803 0xea45fe4c0586fa 0x30141d58bfc980f 0x2f8a5fec37d180e) (w 0x19225f1c6e305ee 0x2f6a602c81710b2 0x2f6e0348065025e 0x16a42a7858b0839))) (q (q (w 0xf02603cbe90b56 0x201405f80e10326 0x1bf426184c10cd6 0x24bc39f881b03de) (w 0x11bc23a8bfb0e7a 0x2fe4ee85a30b42 0x52c2cf8a590661 0xd6c37e80050e7a)) (q (w 0x1f1c3f887d3039a 0x18d42e7841d0f52 0x7bc0f6822513ba 0x1bf439e859f17b6) (w 0x18d431b841d0fa6 0x198c334866b115a 0x277405f86950d26 0x2fe1c587070582)))))))) (q (q (q (q (q (q (q (w 0x1f4c1aa81930451 0x1cfc37e866b0d06 0x13142ce83c10e7a 0x20140468bd30986) (w 0x11e423784751036 0x36c3c187f113ba 0x1724360408d8ede 0x1a54349873106ab)) (q (w 0x31c26288ad0b52 0x36c09880c5011a 0x300403480650ede 0x1c1c16089dd180e) (w 0x2ff4046c0bf0716 0x5b453c40bf914e 0x2fe05f88a886b7 0xec23c1c5490981))) (q (q (w 0x169a52cc16d05ee 0x7a25edc5490b0a 0x2ff62e68bfb839a 0x1a341b786c10cc6) (w 0x1cbc39586310de6 0x3142a3859d0782 0x36c09884c3098a 0x1a40328bd30eca)) (q (w 0x206c3e38c01100a 0x2f6c23a846f180e 0xdf452c8bf71803 0x23645380bf011a) (w 0x2fe0f48b450261 0x1a5452cc54713b1 0xbdc53e4b458b56 0x301e0c782de97ef)))) (q (q (q (w 0x2292604c2b501ae 0x30045a24c0b82e6 0x1a042cd875d1816 0x1caa046c08d114e) (w 0x153c5ea4b458e02 0x3006003879097ab 0x424606c50309a5 0x3046256857b181f)) (q (w 0x17442e98199077d 0x63c06b80be9827 0x2fe17b8a7d05b6 0x30563f188350ab9) (w 0xad405f4c178a5a 0x304404640bf8dc6 0x30661138bf8811b 0x1032046c08d1151))) (q (q (w 0x4242694c1b87ce 0x25f260fc57b183b 0x16fc595497d8aee 0x2361bc808c9843) (w 0x1a2c5c2cb850e71 0x30962a384c29847 0xe0a613c6310d15 0x30ae3fe8c298dfa)) (q (w 0x1ec21284830175 0xbdc1774c2d8122 0x2e7c5e0800e985f 0xbdc53e8a4d148e) (w 0x77c4528871056a 0x9ec13e82631783 0x30ce0c088709863 0x9ec4524c3584fa))))) (q (q (q (q (w 0x22a40468c31186a 0x140c27c408d86f2 0x15440a44c31895a 0xbdc61983b6986b) (w 0x1a043aa827d04c6 0x15442d54c378b36 0x30ee37a8b3a9873 0x30d261bc36b186d)) (q (w 0x23ac47188dd0c66 0xd4a61ac27b186e 0x30f63b48c378fd2 0x1f4c5f44c3f864e) (w 0x1c442d586f7064e 0x15445844c418e36 0x23461a4c438c66 0xc9c3f18c36986b))) (q (q (w 0x1c4423784750dee 0x18cc0c986950e36 0x22b4193c5511886 0x1a4c22b85a8988b) (w 0x22d2623cbe9083a 0x30d404682c1188a 0x1bdc5e54c458716 0xc844944bcb8d6a)) (q (w 0x7a40c983531893 0x1b7c1f486050382 0x304c2de85bf11e6 0x2fa43f187f11002) (w 0x2cec388854b0b3a 0x11bc23a86611796 0x23c431986950d1a 0xb041c58c4511f2)))) (q (q (q (w 0x238a622cc35011a 0x3102625c173064e 0x64c346839d0496 0x15446218633064e) (w 0x22d462588ad189b 0x152c6234c4b8582 0x11d412587d31882 0x1a543468347069e)) (q (w 0x18cc0b9839f073a 0x312c47c88f111ba 0x30d60468c35188a 0x30fe38d8c3f0e21) (w 0x151c607c4ad181d 0x9a41398633187e 0x310645a82c104f6 0x205c3e883210e75))) (q (q (w 0x23462088ac988b 0x1a41df4c41986a 0x1f4a625c1ef0bae 0xe741a94c499892) (w 0x64c624820f0496 0x1f8c3f888011896 0x152c2d1859d188e 0x11d45e58b3b0e22)) (q (w 0x18cc34a868d08de 0x311e37c87149797 0x310445a8bcb1159 0xb040468c350976) (w 0x101c04f80b8986b 0x135c10c800f0802 0x1b5415b82b909a6 0x2e7c048809305be)))))) (q (q (q (q (q (w 0x4241b5818102d6 0x30fc2a3855111da 0x9a4139887b11be 0xb04131827d04f6) (w 0x24e47e863303be 0x2f2c6268173064d 0x30d447e89050126 0x2c1a046c08d0582)) (q (w 0x90c39d40938246 0xbdc5eb409f847e 0x1f5c3f283bb064f 0x5cc110809f0506) (w 0x1d244584b0782e2 0xde437987291797 0x162c2c28b0697af 0xde431885a517ae))) (q (q (w 0x8fc121873e960f 0x216c3ee828317af 0x2c1c21685a10c8e 0x22940b881730442) (w 0x1143af4b0782e6 0x36c2e7813503d6 0x130c260806b01c2 0x1f8c41584a308fa)) (q (w 0x1134323885310b2 0x30d62d585a7085a 0x88461a8b071169 0xde40b68bc0960f) (w 0x273a5e0c17102e6 0x35c09b4c3585ee 0x31063f28824987f 0x7ac603c2b5180d)))) (q (q (q (w 0x36c20e876f008a 0x1ac09b813501ae 0xb7a624cc4108fa 0x1140f54c4d856a) (w 0x4d2627c065026a 0x20b423e806b022a 0x313c003876f0f3a 0x35c06d8c4d031e)) (q (w 0xde462484a30986 0x2c1c51e83bd0776 0x2f042d585a7089a 0x2c1e45a808d04c6) (w 0xa0c32388370fad 0x3146110842d1893 0x314e3f188530c8d 0x304645a8c11114d))) (q (q (w 0x1ce262ac22118a5 0x1ad42df8c578ce2 0xa0c106821d1752 0x31663f287d710be) (w 0xa0c62dc7690fa9 0x2c1e5838c1098bb 0x13d262fcc4108f9 0x191a630c6df07d2)) (q (w 0x1dbc4054c638442 0xb6a632c021077e 0x4da633c2b505ee 0x63c54e4c698042) (w 0x4543d0841c953b 0x1f2c3e64c6b989e 0x9645144c6d8652 0x31c6338873a98df))))) (q (q (q (q (w 0x140c618894b0125 0x1f7420e4c31895a 0x27c10f863f0506 0x281c2c2858b0e22) (w 0xc8c3604c738dea 0x5cc0b88c7298eb 0x16ac2268c5e98e7 0x1bd4388863f0b0a)) (q (w 0x172c2fb867098ef 0x313c0228047188a 0x4dc09a80db022a 0x87c04f8c7700d6) (w 0x21943f3879d140e 0x1c4431f8585102e 0x31162d5844d0dea 0x1e7408a800101d5))) (q (q (w 0x2f43f187e70f16 0x31dc0358137026a 0x16142d5844d0582 0x311437a87110c7e) (w 0x87c38d4c45811a 0x28f263cc64118ef 0x11f263dc63f0776 0xd1c6234c7d9056)) (q (w 0x18fc2148b0a98ff 0x2c46588847c9617 0x3112600cc0101d5 0x3116583808d18e6) (w 0x24a45eb832118b9 0x169c0b98171140e 0x2345838c79188a 0x311602385f6960f)))) (q (q (q (w 0x31ce121823d161d 0x31e603480e1026d 0x2f4a640c5bf0ba5 0x2f4e26184c70776) (w 0x320e17b8a8f05c1 0x1144642c4570be5 0x31a60348c68990f 0xefa622c0451889)) (q (w 0x10b46314c898852 0x32362df85d09917 0x320c4758a2905bd 0xdb453e4a29856a) (w 0x35c5144c8385ee 0x106423e4a29826e 0x153c0754c8f8836 0xa0c3eb878d0fca))) (q (q (w 0x4d409b823b017a 0x8740f381991452 0x314a3c6c2c1031e 0x2ea42e9820d0866) (w 0x10bc21985d698a7 0x20ec06d855c9923 0x324e40d87e70eca 0x19c410683830e75)) (q (w 0x1f74432809f0506 0x107440b86b50ff2 0x315464085d30fce 0x14b42cf878d1922) (w 0x10d43be478d8b16 0x6645ff8043015a 0x3244635477d817a 0x4d409b80bd0efa))))))) (q (q (q (q (q (q (w 0x162c3c6806b04e2 0x1df62cf859d0a5a 0x12f429780c30955 0x12c06d875e897b) (w 0x106c22c84530aba 0x1b042df8671082e 0x11664188133097a 0xbcc3c6c2f71149)) (q (w 0xdf41948459021a 0x1bf4419873d0e72 0xa0c62e87d70faa 0x8740f381e10332) (w 0x312222ccbd70dc6 0x1e3417647dd8442 0x1d8a3c6c2b50dc6 0x31743eb832b0192))) (q (q (w 0x15240a64c498506 0x200c3b183bf0192 0x8341c187f50f4a 0x194097812d1892) (w 0x1e340e081eb00d2 0x1ad435d873d06fa 0x1f742e985d70d7a 0x2340b884591922)) (q (w 0x16fc338445997ae 0x1ce4636844f0d82 0x2f441884bd0e7a 0x4d409b87d50dfa) (w 0x8740f3828318ba 0x32223c6cbd70582 0x316442f85491006 0x31a439c844f0ce2)))) (q (q (q (w 0x32042e985d70d6a 0x10ac5eb8c510f1a 0x12b4606478d8b52 0x1f761bc8c4c8f4b) (w 0x28a45b882f711d6 0x35c09a810d0dc6 0x314a401c06b026e 0xdf44ee873d0d6a)) (q (w 0x63c0f581c105ea 0x11c409a810d1006 0x11642d4878d00d6 0x1b8c15a877d17ae) (w 0x174222cc08d160e 0x31523becc13097e 0x1e44075478d8866 0xdfc4cb82110a9e))) (q (q (w 0x2f462683430732 0x66409a813701ae 0x5cc160818f03ce 0x162c296826f04ca) (w 0xdfc42f8c709007 0x320435a89970fca 0x200c514cc910ba6 0x234296858b0f1a)) (q (w 0x11641378265160e 0x318c3e9885a9007 0x304e2a480ea981b 0x113c3be86b50e71) (w 0x1e444058c13132e 0xdfc60682110fa6 0x2f462683430732 0x66409a813701ae))))) (q (q (q (q (w 0x994160818f03ce 0x5cc2d4842b04de 0x1e341bf89dc8efb 0x1ad453b4c13981a) (w 0x304e60985d31902 0xdfc35a8c0d0ba5 0x304c227873f0e72 0x200c2d4877d0856)) (q (w 0x9940b98b07011a 0x1cf222cc45904de 0x31923bec37f0dfa 0x303c46e4803897e) (w 0xbdc1b582e09827 0x314621985d09893 0x3112629c3e90bf9 0x18c43934c598b7e))) (q (q (w 0x12f4063813298d7 0x1c4c2e586c10956 0x1f5462e83290642 0x5c42cf82831252) (w 0x1bd404f854b0aa2 0x11c462b44bd843a 0x23c14180ad0b3a 0x1e4441887810fb2)) (q (w 0x3ac0218c590f16 0x4d409b80bd1802 0x8740f38199097a 0x1bd404f85530aa2) (w 0x304c1b58c02811f 0x5b42cf892906fa 0x12f62a8854704c6 0x7343e2876d0229)))) (q (q (q (w 0x300463485d50b7e 0x7ac09a8137017a 0x1e0662786f5013e 0x162c2d4844f0e71) (w 0x190410f87129063 0xa0c03587809807 0x12f441887e30faa 0x154c2a882c1011e)) (q (w 0x1bd4601809f0a96 0x3ac3f1878a811f 0x66409a8137017a 0xdfc1cc40eb83ce) (w 0x28a44cb870f0507 0x23c0b9883101d6 0x152c2a985510582 0x23e37a8c03013e))) (q (q (w 0x1c24075c5cb0d81 0x1e065468712897b 0x3002514c2b5185d 0xd40074a8d817a) (w 0x30be60788a69827 0x300a62bc5bf0d81 0x1162518c6411462 0x22b40468b07011e)) (q (w 0x116600f81ea811f 0x265a583c22118ed 0xe741908c039062 0xd3c1ce8381073e) (w 0x154c2a5870d073e 0xc845fc470d873e 0x202a634c39d073e 0x320462581cd0f8e)))))) (q (q (q (q (q (w 0x89c0f48c91189e 0x312e1cf8c690326 0x31a60cc806903dd 0x30c63718c3111f1) (w 0x31c6256850312e9 0x312c63bc3810739 0x1f92386c2c10e1a 0x313c0e687bf1062)) (q (w 0x7a464085d30d6a 0xc845fc8193044e 0xb042a4854f0aa2 0x1264308840e9897) (w 0xe741c08c4a989f 0x1c36047870d073e 0x4d409b80451519 0x151c6174a8d83da))) (q (q (w 0x28a63718a289897 0x7ba64ac0d70261 0x16044944c97831e 0x4dc60481ee9933) (w 0x326e1b580be9813 0x4dc06b8c971891 0x23c64d88a4993b 0xa3410c470d8e1a)) (q (w 0x327e08484d69937 0x1cf25e7cbcf1899 0xdac1d98ca186fa 0x194c37987011936) (w 0xdac3a4872f1366 0x302c45a816d1162 0x1c342cf8c4b0aa2 0x1f22386c08d0a8e)))) (q (q (q (w 0x16143f24c4b8702 0x36c3b288269947 0x1940358bd308fa 0x30241a18a06904f) (w 0x31e463d8827194b 0x10b451e4ca7889a 0xde44754a3d8852 0x209c6048343073e)) (q (w 0x11346538a3d18f2 0x23c04685ab0b4e 0x32a66178ca78e1a 0x312204ec09d0155) (w 0x3272055c18f01ae 0x169c51e844d104e 0x23c0468c790b56 0x32a461788278e1a))) (q (q (w 0x32762c5873c9893 0x89c3f583530642 0x129438887150eca 0x4bc5e984c30d6e) (w 0x31a40b982c100ca 0xc9e2e783269953 0x7bc1b586f50e22 0x2c5c4e24cab9952)) (q (w 0x77c17b8bf717c6 0x32ac1b588b51782 0x23c6248c2f1816 0xd3c6254be38e1a) (w 0x22941cf839d18fe 0x2c2c23e8825011e 0x1c342d585a7089a 0x23c652806b011a))))) (q (q (q (q (w 0x10a45884c2f8e1a 0x91460c4b119912 0x306619081e90bae 0x30640c9838117f1) (w 0x30240358b110642 0xb041cf839d0686 0x16ac2d3844d18d2 0x1c34047808d114a)) (q (w 0x328c4124b11985e 0x169c226806b08fa 0x2a32604c5ab1616 0x2a366348c090582) (w 0x160405f836d1861 0x302637e873a817f 0x2c442d38a8d017d 0x2fe386808f011a))) (q (q (w 0x2fa546c57b114d 0x209c05f4b11994e 0x209e60580bf9622 0x1c421280a10171) (w 0x2f9416f82b9001e 0x21c414b8499185a 0x4242b3857903be 0x198454040a18eaa)) (q (w 0xa8c35783b3052f 0x28445888710932 0x1c1c37a87110c62 0x5c40b6859b1822) (w 0xc9c0f740a18976 0x1bd438888a71952 0xa8c5e0432786d6 0x5c445a88b110e2)))) (q (q (q (w 0x209c1b580a1064e 0x2343868be3017e 0x70417a408d811e 0x234456408f821a) (w 0x10a4216892c811b 0x205c42c86448143 0x19c2193c42d017f 0xd3c512470d90ce)) (q (w 0xa0e1a38282904f 0x24b6132826f0fa1 0x2a0633a81d90bfd 0x319a588c57b1209) (w 0x22a25e0c36b0212 0x48c27d408d811a 0x265a5f1c6e307d6 0x128c2604be58efa))) (q (q (w 0x3066380872c9823 0x3182616c8650ce1 0x1ce2617c503095a 0xf5c27b4c318cc2) (w 0x17f412c82189893 0x194c36587010c02 0x1092625c72f0e56 0xfa42094c618ce6)) (q (w 0x120424684249947 0x329e04880b6994b 0x169a654c7010e51 0x2a5c0de4cab889a) (w 0x180a656c2fd14fa 0x2be46564caf8cea 0x17f25b5c4fd16d6 0x161440b4cb18d96))))))))) (q (q (q (q (q (q (q (q (w 0x161440d4cb38b16 0x128c3c14cb58b16 0x32de1bc8a928f07 0x32e6256850509a5) (w 0x16aa65dc5510b4d 0xa6464d447788ee 0x32f61f184249937 0x174205bc28f016d)) (q (w 0x3dc0074cbf8852 0x252e256894a9983 0x102a661c6f70e21 0x102a662c4130056) (w 0xbf40464cc787aa 0x332e07b84d49993 0x1b5c38e8a97001d 0x1d6c5828ab48e3b))) (q (q (w 0x143c37786270b36 0x77c36d8b6b0246 0x484279871c956b 0x77c5b58123156a) (w 0x1d6c15a86150b8a 0x1b6c37786270b36 0x13ce0468cc90a1e 0x3a38ecbc505b5)) (q (w 0x12b41f583fb1996 0x1bd449e43fb9296 0x13cc17e86ec956b 0x13ce046850f0db6) (w 0x3a29dc53b0e09 0x2f8c1fd8bc5960a 0x1a321fdc94b095a 0x252e2e98b0f03c2)))) (q (q (q (w 0x33261f5812309ed 0x2a5a666c4b5001d 0x484667c00f06d6 0x143c66486db09f2) (w 0x334425a8cce99a3 0x1c12667c50f1992 0x283429f8a8f162e 0x13c1ea840c941b)) (q (w 0x117c5478a97001e 0x165c5b882f1083e 0x12d425984f109de 0xad46678a0d0dae) (w 0x1bb43a281df0b36 0xc3c37786150b8a 0x1bbc1fd850f0db6 0x143c36d84f3061e))) (q (q (w 0xdd416d408d811a 0x18cc59743fb8212 0x23604688a889df 0x252a278c2b905bd) (w 0x19f2279c5bf0cc6 0x63c101494b88c2 0x321e64385a8941b 0x2162667c04907bd)) (q (w 0x1914668c3c11012 0x32ae65585aa99a7 0x17ca66ac0610405 0x321c66bc44f0896) (w 0x336613a839e990f 0x68266dc1cf05d9 0x3842634cdd844a 0xd343894cdf877a))))) (q (q (q (q (w 0x338e06884b899c3 0x33963b488530c89 0x44a673c3c90379 0x1bc2674c0070f3a) (w 0x146c4c24ceb8e9e 0x33b607d82da930b 0x25da677c47f0b71 0x1d0c3764cf18cc6)) (q (w 0x33d6319868c99e7 0x3bc67bc075001d 0x33da67cc141028a 0x21340a0814501da) (w 0xfa45824cfb9426 0x1fc07f814699fb 0x2d7e3a58b5e99ff 0x1362680c7470e4d))) (q (q (w 0x192c3934d038ada 0x2e5464d8bb69a0b 0x2d92683cb4b06c2 0x47c0a04b658dc2) (w 0x2d760278b5c9a13 0x342e178804f0285 0x772686c11f09f1 0x17ee02e82590bf6)) (q (w 0x51a683c7491a0d 0x1d14376407980f2 0x47c4ef84fa9a1f 0x33ec0bd88729a23) (w 0x345623c85aa9a27 0x51a68bc2b9001d 0x339a68cc141009a 0x20041e04ce78796)))) (q (q (q (w 0x2a640de4d1b8ebe 0x265a68fc2dd1a3b 0x1cf4229866b0dfa 0x135a690c4e50e7e) (w 0x1b643754d23895e 0x1b6430786ea9a4b 0x17f44a085fe9a4f 0x34ae2e185e09a53)) (q (w 0x177a696c61b0dd5 0x1d6a697c6090b86 0x9745b74d318c4e 0x34ce25684fa96df) (w 0x146c673cce709b1 0x34de0ed8afa9a6b 0xad436e8b8f09f9 0x34e63a08d2c971f))) (q (q (w 0x34a269dc05903b9 0x34f636c86090b86 0x1baa69fc0e30985 0x1ce26a0c6d90c12) (w 0x115422d4d438cd2 0x143c1f4840a88ab 0x351625684d088b7 0x18846a3c50f0ddd)) (q (w 0x2c862878b209a93 0x14546a5c3c909a1 0x339e28a8ce69a9b 0xb724d6c5011359) (w 0x93c0ee4d4f99ce 0x354e2b6872e9aa3 0x2ee26aac4950d65 0x4145b64bb98316)))))) (q (q (q (q (q (w 0x28fe0828a3e9aaf 0x35662a585830b4d 0x2c1e1a78b07073d 0x130a2dcc4950b71) (w 0x13126adc52d0a66 0xc2c4c74d5d81c6 0x357e2e186d6931f 0x1b026b0c34d177d)) (q (w 0xcc2694d638dea 0xdcc395403389a2 0x125428485b09acb 0x41c1e584d89acf) (w 0x1d1c24d85b69ad3 0x35b61f285fc9ad7 0x35be2ca847f0b65 0x170c6b8c6df18a5))) (q (q (w 0x35d603f813e9ae7 0x13526bbc6df09f5 0x8d40dd4d798792 0x35f61b9872e9af7) (w 0x51a6bfc29f13f9 0x21c0a14d8182fa 0x25d636f89749b07 0x36160d7830b05c1)) (q (w 0x10426c3c5dd09ad 0x33146634d8987d2 0x362e3da81a2998f 0x4fa4d1c31b1345) (w 0x9607c816b004a 0x13ea6c6c74313d1 0x13e2231c4f908c6 0xb6a6c7c6db0a0a)))) (q (q (q (w 0x1b64374430f861e 0x2e426c9c6151b23 0x10fc26a4d958a2e 0x9e41ce4d9789a6) (w 0x1b6430786e89b33 0x36763048d909b37 0x367e27a805b09f1 0x367a6d0c0750289)) (q (w 0x368e36d84ad0a0a 0x1b6c285874d0dd1 0x11b42c085b09b4b 0x1b1c2ed86e89b4f) (w 0x1ac24a2c9451a06 0x149c4d14da98542 0x12b4281897c9347 0x36b60b88a629b57))) (q (q (w 0x10526d7c0fd1375 0x1d409f4db18902 0x1d2c0c485b49b67 0x36de24585b29b6b) (w 0x13626dcc29f0d65 0x36f60818dbb8792 0x134a6dfc17f0b75 0x192c6544dc18962)) (q (w 0x370e11c865c9953 0x178a6e2c4b11af1 0x164c2a24dc78b86 0x37263a589aa8a8b) (w 0x1c9a6e5cd9f001d 0x10e421e84d10d9a 0x1b7c1f486028873 0x297e1a78a5e8c07))))) (q (q (q (q (w 0xb2a6e6c27b0d25 0x12d44ba4dcf869a 0x374e043886c9ba3 0x26526eac0fd1971) (w 0x11843554dd786f2 0x2440b04dd98d66 0x37760c785e69bb7 0x10326efc6770d55)) (q (w 0x47427b807508be 0x36f628e8dbc9bc3 0x35126f1c5510981 0x12cc27c4d458792) (w 0x379e129867e9bcb 0x1b442f18d7b0bbd 0x37a624a84149af7 0x37126f5c1d50409))) (q (q (w 0x46c6d04dc581e2 0x342e08d8d0a9bdb 0xe7a6f7c17f0281 0x1d1c4ca4df182ea) (w 0x37d637182f49be7 0x1baa6fbc3011a0d 0x14e42cb4df98e82 0x37f61a68c3a9bf7)) (q (w 0xbc26ffc56d09a1 0x40c16e4e0183aa 0x13c0288d109c07 0x10842cb4e058dc6) (w 0x2b4636e8ad09c0f 0x2b52704c6d305e1 0x40c61a4ad58dc6 0x38363078df89c17)))) (q (q (q (w 0x149c36e862115ad 0x38462a3872c9c1f 0x148c709c0870289 0x374e6e981429c2b) (w 0x73270bc17f0279 0x8cc0dd4e198f82 0x12dc0a880d49c37 0x387e17c82da9c3b)) (q (w 0x388617c81af1465 0xf52711c34d0731 0x38962058cc50882 0x13dc27c83f31999) (w 0x94c33e4ccd8dbe 0x6bc15b82d89c4f 0x262e142898a85b3 0x2b3a714c6e105d9))) (q (q (w 0x12842744acf8db2 0x119402883f49c57 0x1072716c40b082a 0x31c2717c4330a5a) (w 0x1b845204c718dbe 0x38c628b86e89483 0x8c4719c0350375 0x38de2f08e358bbe)) (q (w 0x192c4ca87270d96 0x91c0e44e398e82 0x2c9271dc5f30bee 0x4b42d44e3d8b86) (w 0x39060ba88709c7f 0x1cba721c1731111 0x3062722c3730e92 0x1dba60cc21906ce))))))) (q (q (q (q (q (q (w 0x1512723c0dd01ca 0x10922a2c5610966 0xb32724c47f0916 0xd4438a486390c6) (w 0x3936041813c9c97 0xb44157802319d1 0x13da727c4bf059a 0x38f2728c11f0a1a)) (q (w 0x8946724e3d8c1a 0x1c543898433097a 0xb2c112871a9ca7 0x112c1f04e5586a2) (w 0x39662c4892a9caf 0x2d272dc51b09a5 0x174a0adc0b902b6 0xad449b4e5d8c66))) (q (q (w 0x39862a38a069cbf 0x40c16d834309ae 0x2ebe0858bae9cc7 0x274a4cdc1231335) (w 0x5c42d44e6585f2 0x39a65aa84d69ccf 0x174a58fc1d9163d 0x25e42734e6b8c62)) (q (w 0x39be0c083ac9cdb 0x19c423e882b10c9 0x169c21587391062 0x39c62c481730b52) (w 0x512739c06b026d 0x1b5416e4e059c0a 0x15c432d87289ceb 0x18b429386f09cef)))) (q (q (q (w 0x39ee0da8aa29cf3 0x39f625685031af1 0x314a73fc77b00d9 0x151c2d24c538b86) (w 0x3a0e3f3881c9d03 0x2bc2742c2531635 0x1ce2743c6f50b12 0x1c4a744c6f50b12)) (q (w 0x15444a34e8b8c8a 0x7460e88cae9d1b 0xb66185835d05b1 0x135a1aec12909d5) (w 0x10f420a4caf8792 0x3a463fe841c9d1f 0x1bba749c2bb05d9 0x1ba274ac6dd060e))) (q (q (w 0x148c4c84e978a42 0x276274cc17f1323 0x8e432d49d98686 0x148c4b04e9b888a) (w 0x4f274ec30512c3 0x201c3f64e9f810e 0x16923f6c3570782 0x18b437548078b12)) (q (w 0x268a750c6dd060e 0x1b3426b49a38dba 0x2b8606b8ae09d47 0x36ba56bc6dd15ad) (w 0x16ea752c6cd0a3a 0x1bec3604ea788be 0x3aae215855c9d53 0x1624756c1730b4d))))) (q (q (q (q (w 0x125428a85ba9d5f 0x112c35b8a189d63 0x1b8458f4eb39062 0x10cc2158694963f) (w 0x13ac59f8e6c9d6b 0xbac176810d0da6 0x1ba259fc5890dc2 0x35c4dd4eb78c4e)) (q (w 0x343e1818d0e9d73 0x374275dc34d1411 0x98c4fe41198232 0x3af628889749ba3) (w 0x2e4275fc57b0f49 0x360a760c4ad0a02 0x11146e14d83860a 0x1a263448c8a9b87))) (q (q (w 0x363a5c7c2fd171d 0x140c6a24c8b895a 0x363e28e8dc49a8b 0x21aa08cc5110231) (w 0x1b64694486b8a2a 0x2c8636c8b209a53 0x35ba21cc43b0871 0x1b646af4d6f8a12)) (q (w 0x266e371899a9abf 0x742567c615159d 0x145442e41d18c26 0x31ee2aa8c7a90bb) (w 0x2d8a688c6e31a21 0x1d2c5dc4b6385ee 0x28c610e8a309773 0x353a5b5c2fd16d5)))) (q (q (q (w 0x10ac51e4d4f9532 0x371630d8e38947b 0x282585c42b1615 0x1b745b540a18aaa) (w 0x38e603b800e96d7 0x320a581c0cb1605 0x153c20e4ec3834e 0x16fc51d4ec58a92)) (q (w 0x375e2ba8dd69477 0x1cbc54986cd1b0d 0x4241bc857b0e56 0x1ac433b84249b0f) (w 0x196c0fd81f50802 0x86401a8441037a 0x8d426984d705b6 0x1b3436787010dfe))) (q (q (w 0xde44d98a930e5e 0x5aa0fac57b0212 0x2a4e39781fb9d36 0x7aa74dc19f059d) (w 0x1baa763c1c700ca 0x1aca764c6dd060e 0x34a2765c6530536 0x15a44d94ecd8ce6)) (q (w 0x189c5504ecf8dfe 0x3b4e2e286d69da3 0x1cba76ac82b10b1 0xbf44ce4ed78882) (w 0x3b6e24b85ba9db3 0x3b76254810f09d1 0x1f4276fc6291d91 0xab439c876b0cd6)))))) (q (q (q (q (q (w 0x173c16786b9055e 0x94c4a54ee18c6e 0x194c1bb872e9dc7 0x125428a85b09dcb) (w 0x33b61888cec9dcf 0x4dc09a80bd18c9 0x3bae08784e69dd3 0x14542b781850b75)) (q (w 0x288a776c753092a 0x13940878eef87b2 0x18d42e84ef19256 0x33060858cc09de7) (w 0x135c77ac3f909a5 0x15342604cc19982 0x3bde3b78d1b083a 0x3be62aa8a7b0981))) (q (q (w 0x130438a8021104d 0x1e2c07348278986 0xc4474f4efb8ebe 0x3bfe10e81a49dfb) (w 0x380a03cc0ff00f1 0x169a68ec1031a3a 0x3a9c2da4f0194e2 0x3c0e2ba872c9d4f)) (q (w 0x3c1624885730b6d 0x3c1e29785330b49 0x3c2611e82470d25 0x212a6a1c6b71a85) (w 0x8846024f0b81c6 0x387a786c68b0d26 0xd3c38a4e1f856a 0x3c460b78cd89e1f)))) (q (q (q (w 0x16602c805d09ed 0x2c0636f83e91601 0x3c4e37d858d0e71 0x265a78ac81507c1) (w 0x24d278bc58d0b1e 0x121c2124935855a 0x1b4426b44878926 0x16a421585a69e33)) (q (w 0x3c763a086e89e37 0xd345034f1f8db6 0x3c8e3118e949e43 0x3c9603981d3040d) (w 0x3c9e47c874111e9 0x3ca6334866d1231 0x147e44d851f11e9 0x139a795c7411dbd))) (q (q (w 0x1f9c41d4f2d821a 0x182c6294f2f9d56 0x3cc63168e9498a7 0x3c6c62f8275132d) (w 0x24ec17842758b52 0x3cd61848ace9e67 0x170c0ea860d0bfd 0xfa417389ca9e6f)) (q (w 0x65c45e4f3998e2 0x3ce45904f3b91fa 0x54c0b44f398c2a 0x3cf60058031005a) (w 0x3cfe11a822b0d59 0x1bc7a0c75f0ee5 0x68c3b587b89e87 0x1f343e081c89e8b))))) (q (q (q (q (w 0x3d262c7873e9e8f 0x3d2e316850f1d29 0x169a7a6c50b19e5 0x1cfa7a7c5830a92) (w 0x6041d94f518b12 0x1b8c09084f89ea7 0x1cb444f4f55896a 0x3b5a7abc5470aa2)) (q (w 0x65c167443f887e 0x9c21d840c9daf 0x365e1e18d970066 0x3d6610380290401) (w 0x17fa7adc6cf0e4d 0x1b2636986c90c32 0x3d7611c823702d5 0x2b527afc2fb16e1))) (q (q (w 0x20d42ab4ad5823e 0x7c7a24f618fc6 0xeca7a2c2cb059a 0x179a7b1c237045e) (w 0xc3467f4f65836e 0x1ce4226868a99ff 0xbe453e4f678cd2 0x28162888a049ed3)) (q (w 0x206a7b5c0bd1df5 0x19c27b6c5870b06 0xbec5b64f6f8486 0x1b8470040ff81fe) (w 0x3dc628e84d89c03 0x2eba7b9c3cb0202 0x18543784baf85f2 0x3dde3708f369eeb)))) (q (q (q (w 0x3de61be8a711251 0xf827bdc5891251 0x299a7bec81b1022 0x18742ef4f7f832e) (w 0x3e0e07181329f03 0x3522620cc4108f5 0x31242fc4d498db6 0x3e1631d89969893)) (q (w 0x31924ccc3031331 0xf5c6104f8781b2 0xbb469d82ee9f13 0x3e2e23c86929a77) (w 0x3c523b3c6150ecd 0xf5c5534f158ede 0x1b843028aa785ea 0x178471985de9f1b))) (q (q (w 0x3e3e25486c09c67 0x34227c8c5470b55 0xd0c1cf4d098602 0xad417d8d1c9f27) (w 0x3e5667484e89a3b 0x3e5e2b684ad0065 0x35727ccc9df09f1 0x89c2e94d5d8942)) (q (w 0x92c4cb4f9b8446 0xd141a587d29f3b 0x29760b98a5c9f3f 0x32d27d0c5511511) (w 0xd3c4cb4fa38eca 0x3d040364fa5868e 0x3e9e0b9839c9e83 0x1c427d4c7b50f99)))))))) (q (q (q (q (q (q (q (w 0x33a27d5c6f70a9a 0x43c4954fad81ba 0x3ec62a88f209f5f 0xe7a333c667132d) (w 0x38c4ff4fb38592 0x3ede3198c809f6b 0x1f127dcc551140d 0x152c58e4fbb8ed6)) (q (w 0x3efe0c782d09f7b 0x32027e0c1e10be9 0x149c4ce4fc3832e 0x3f162c0873e933b) (w 0x265a7e3cf3d0379 0x130a7e4c6370c6a 0x38c7c34fcb893e 0x16fc0cb8e5c9f0f))) (q (q (w 0x3f3606386c09cbb 0xb2a7e7c0df1d35 0x19b439c4fd1855a 0x15346084fd38b16) (w 0x3f562f881ea9823 0x3f5e0c9826f03dd 0x16fc62c84e31c75 0x43c06d81329fb3)) (q (w 0x6641de85d49fb7 0x71c1ed8b829fbb 0x3f862c7841c9fbf 0x30227f1c0e317b9) (w 0x350c2724fe586fe 0x1b7c6294fe78896 0x10743d7817898a7 0x3fae19089829fd3)))) (q (q (q (w 0x2ab27f6c12f03dd 0x1ac23d4aad8f92 0x3fc633486929fdf 0x125c2d94ff3889a) (w 0x3fb62e78fec9feb 0x16aa7fbc24503d9 0x9ec1cb4ff98866 0x1bdc29687109ff7)) (q (w 0x16a42a58be89ffb 0x4443b74fff8b4e 0x1a43b25001821e 0x1be41a48712a007) (w 0x1922803c997200b 0x87c4cb5009885a 0x40365f485a8a017 0x156a711c1731c45))) (q (q (w 0x163c807c7e71076 0x404e28a85b2a023 0x16da80ac42f201d 0x10ac3455017892e) (w 0x1f4280cc6390e22 0x3be280dc38106fe 0x148c0a04ef98942 0x407e229841ca03b)) (q (w 0x40863a585751af9 0x3bf2564c1071591 0x1ad42fa502381f6 0x409e3318af1204b) (w 0x40a63b487e906ad 0x11da815c3730ea9 0x92c2fa44778aa6 0x11b4206502d848a))))) (q (q (q (q (w 0x40c62888e12a05f 0x80a6ccc1751b31 0x114c3495033837e 0x203c72b83e1206b) (w 0x139408781110ec6 0x4ca81bc4a11256 0x7b281cc0650222 0xf84020903b8092)) (q (w 0x203c80084e9207b 0x3fcc81fc7e5083a 0x5bc5d650419ab6 0x13940238f6a975b) (w 0x40da821c4a11256 0x130c262842f2082 0x19ac5fe50378942 0x31437d8f130d82))) (q (q (w 0x20543b187e50f8e 0x2ff6023903d101e 0x13945fe8fe72069 0x41067be84e8a06b) (w 0x13a2822c02303dd 0x406a823c92b08a2 0x88c3e850498ed6 0x7bc3b582450642)) (q (w 0x4441ce839f03da 0xe7a825c1290256 0x7a409781a50446 0xf6c274504d83da) (w 0x38aa827d0010ede 0x71c1ed81ed007a 0x202480d8f48a0a3 0xe5a829c3c1145e)))) (q (q (q (w 0x41563f083290646 0xeec2608e2f0ba1 0x13a422885351036 0x384250904b1256) (w 0x1d9482a86c101b6 0x384250904f0ed6 0x415e2df905101b6 0x32024f4c74713d1)) (q (w 0xd640d086c10e16 0x3e6c3dc87ef20aa 0xe741cf876b0642 0x6862df812918b2) (w 0x1302197c32f0a6d 0x1df2385c3bb18a2 0x19b43e8841d0b1a 0x318c64081e1161e))) (q (q (w 0x9bc827876b10b6 0x32da0f0cfdf04ca 0x411a628c7470aea 0xca440d83990252) (w 0x31fc1a386c10a9a 0x1dac3b287d10df2 0x318e06d80e10942 0x156c65bc5310d81)) (q (w 0x413c3b5883f20aa 0x356c228900ea08f 0x411c087892b09d2 0xef4261842f0582) (w 0x3f7c2df84a1098a 0x3bc41ec8c84a08f 0x3216250904f083a 0x78c4cb86411901)))))) (q (q (q (q (q (w 0x64c58e41e3838a 0x78c82ccb0f03d2 0x16fc37a86c10562 0x3f6c49584e908a2) (w 0x12842a68c85021e 0x411c0f1cfdf0b7e 0x13141de84c3085e 0x114c4bb50478942)) (q (w 0x41762c784e520b7 0x1ba82fc54d207e 0x3154640506182de 0x13a40f38d5b08a2) (w 0x7840878fdb1256 0x13141de84c3085e 0xac43604c558942 0x11446408ba90e12))) (q (q (w 0x3f6c49584e903ce 0x31542a68c85021e 0x130c21785bf1fbe 0x99425084c5077a) (w 0x411e82388ae98ab 0x411c13d8c55115d 0x356c41f855aa08f 0x10bc27484e52002)) (q (w 0x418e25084c3098a 0x104420784950a51 0x419e20d855aa0cb 0x9140f45069a07a) (w 0x205441f9068a0d7 0x356c228903ea0d3 0x418c83490011256 0x128426184c5085e)))) (q (q (q (w 0x41b6228905aa0d3 0x41a2837c58f09c9 0xef4261842f20be 0x417e2f484a1098a) (w 0x20fc2ad841b07c1 0x4cc0889001102a 0x136c1eb906500c2 0x12ec3729063024e)) (q (w 0xef4261842f0772 0x18442f484a1098a 0x7ac2e78712a0d3 0x1efc3e881cd0df2) (w 0x4441c987630ed6 0xef47ed8133026e 0x1b02838c26504de 0x1c4c1cc85c90652))) (q (q (w 0x1dac3e886f9068e 0xf5c274810f025a 0x41c4030806520ca 0x12ec372861120d2) (w 0xef41dc812709b6 0x9bc2f484a1098a 0x417c13d88b104ca 0x16fc7385047a08e)) (q (w 0xd641058f9b0d6a 0x5cc7d3839f0642 0x417e72b84e49ce3 0x39c462a8f6d0b52) (w 0x1ac2618551085e 0x400440a8765026e 0x444087876b0fde 0x13141de81730262))))) (q (q (q (q (w 0x248c7624e718942 0x4004738827b206e 0xef426181730262 0x1f8a738c4a1098a) (w 0x78c81f503788a2 0x10bc81b88350ab6 0x128426283bd0986 0x78e2288d5b1ce2)) (q (w 0x1a040f18c551ef9 0x128426284c3085e 0x315603284511ab6 0x39c61608e71208d) (w 0x228281fd0011fc1 0x318c0f04e719ce2 0x415c13d826f04ca 0x12842df8fdf0e16))) (q (q (w 0x39c406d80e10582 0x13a4032903a83c3 0xe52823d0010ede 0x734107824506b2) (w 0x4a40958fd703da 0x13a4228903c86b3 0x205482584a11256 0x36c07084a1208e)) (q (w 0x415e3be87cc872b 0x163c834cf6f1811 0x415c3e69071a036 0x1dbc3b2876b10ce) (w 0x9bc34080db01c2 0x41a43e6505784ca 0x1ad439d506990c2 0x219c20e8f6f0e16)))) (q (q (q (w 0x1af438587e4a0e7 0x1bf4338833110be 0x1ea43e9814b1812 0xe4c2c687a9a0e6) (w 0x13a409a84510722 0x415c08880651256 0x9bc34080db0942 0x1c4a82bc39504ca)) (q (w 0x7ac35a85cb068e 0x1efc0e68c630f9a 0x4ac08887650ec6 0x99413780db01c2) (w 0x1f342a68c7e98c7 0x1bdc38a50739036 0x24b283bc54d20eb 0x4443b5904b0efa))) (q (q (w 0x36c070892b20f3 0x24b413d9070a0f7 0x219c3f587bf06b2 0x3f5c3b287630ed6) (w 0xd6609581112002 0x247c0f58379180d 0x3c5413d80650092 0xd642748451072a)) (q (w 0x36c07080d70942 0x39c40f0905720f6 0x318c82543598582 0x1fae63d80db01c2) (w 0xe441c990770f51 0x41cc3b28065026a 0xe5413d826f04ca 0x31ec3f584e908a2))))))) (q (q (q (q (q (q (w 0x36c07084a106b2 0x78673881e120f6 0x169c22585491035 0x12842d484e51e36) (w 0x3b1451e85aa86b3 0x1d941ac85871eda 0xe560b981112002 0x22823d4c0651e29)) (q (w 0x190438941e183c2 0x3842288f148fd7 0x18bc2074a3d81b6 0x1f8419489e0980f) (w 0xb0426185310d82 0x12842df892b021e 0x175454e86c098c7 0x2a7606b84bf0a62))) (q (q (w 0xcbe35c832f0fc1 0xb041bc8a9d1d52 0xcbc3604a9d8942 0x2a7445a854d0dee) (w 0x1c2c3b58c8518c6 0xb0425085bf1fba 0xcbe4958111021e 0xe0c0968bd71fed)) (q (w 0x1ce439f85a90dfa 0x1f8254ec7070ab6 0x19d44e54c638652 0x78454e4e7183b2) (w 0x400441f84c3085e 0x112c20d87630fea 0x13141de8f1508a6 0xcbc495810f0222)))) (q (q (q (w 0x22d282bc4a109ca 0x114c82b907192ee 0x139426283bd1e2a 0x24ac088810f0942) (w 0x8f40e65057865e 0x2a72839c1eb03de 0x35c3ee4a9d88a6 0x1d8c3df9073031e)) (q (w 0x415c095810f01c2 0x41ee4958111065e 0x158c83ec5730849 0x22d482d8f14a0ff) (w 0xcbc82b80e120f6 0x24ac272810f0222 0x1d4c603432f8942 0x3fa2603c4970b6e))) (q (q (w 0x4c403584510b3e 0x32140878fdb09d2 0xcbc0f084c31ab6 0x16fc3858fdd1fbe) (w 0x16346424fdb8942 0x3f743858fdb01b6 0xcbc25085bf1fbe 0x418c81b88349fb7)) (q (w 0x13142178d5b0ab6 0x3b127f4c4a10986 0x1940995037a002 0xf8282bd0010ede) (w 0x415c40784e9000a 0x418e20e87e52002 0x13142178d5b0b1e 0x13141de84a10986))))) (q (q (q (q (w 0xdf44c1507b8942 0x420e02481eaa103 0x4216088806509d2 0x13a43df812b20e5) (w 0x12848428a3d0ec6 0x30da51ec0db01c2 0x1c6436083230fbe 0x14d426085cf0b9a)) (q (w 0x173c0a44c378a5a 0x12f43895087897e 0x19c46048c630642 0x5e404f827d0fa2) (w 0x421c26081930dea 0x411c42f81e7026a 0x1f9440b87af2002 0x30dc63d80e1083a))) (q (q (w 0x41ec06d8a3d0326 0x16242c784a10582 0x63c06b87dd11d6 0x3f6c0f0907b147a) (w 0x2ac51e41e1865e 0xcbc7ed81e120f6 0x1d2c5f040ab9142 0x20d42ad41e186da)) (q (w 0x1c1c789900e865f 0x1ce4615873e8fbb 0x17c43ee885f9d8a 0x6401181eb038a) (w 0x44408783d91a36 0x130c262842f09ca 0x346a3eec92b0942 0x30de0888a3d821e)))) (q (q (q (w 0x7043004fdb885e 0x6401181eb0c16 0x239437085c31fb6 0x238c25084e507ae) (w 0x130c26287dd20f7 0x1ce23eec92b0942 0x422639690878de6 0x17c43ee897711d5)) (q (w 0x346c00c802303d6 0x24ac088810f20f6 0x130c262842f09ca 0x1d1c6eb47dd8942) (w 0x17c41c8873e9baf 0x8c63c81eb03de 0x1f3283dcd1b0032 0x7bc11e87c104de))) (q (q (w 0x6401181eb20e6 0x422e088877d1fb6 0x214c745c6f91d15 0x42362a687e3132e) (w 0x1c4a83dc42f20f5 0x106c2ad908f8df2 0x204c32283e10f92 0x9ec1378833106e)) (q (w 0xe4c11e87bf0f8a 0x7ac83981ef02e6 0x3f6c00c802318f2 0x131421787dd20f6) (w 0x43c25084e50986 0x5223eec92b0222 0x41ee2aa84c10862 0x82c0e64ef79dee)))))) (q (q (q (q (q (w 0x41cc77f81a503da 0x41e60879078a123 0x2ac3ee80e1114a 0x1d2c45547dd9256) (w 0xdb417b83b72127 0x98c1c5885f212b 0x7bc0b681c50be2 0x640118c7903d6)) (q (w 0x44408783d91a36 0x131421784e51256 0x2a7242fc4a10986 0x1fdc1f08e570836) (w 0x1f143e088331026 0x6401190730f7e 0x24ac088885f1fb6 0x1314217838b09ca))) (q (q (w 0x41ca419c4a10986 0x17c4229841d0f8e 0x7ac45a854d20e2 0x20cc7ed80190046) (w 0x44426184c5085e 0x20ce25084e51256 0xf6461a8ef71169 0x1dac3df87b92122)) (q (w 0x35c070812b0ec6 0x43c08887dd1066 0xb04250892b09ca 0x1c1c80847dd8156) (w 0x17b436048338b3e 0x217e1918c090bdb 0x9c48468f170642 0x10743d7817904fa)))) (q (q (q (w 0x1284475858f0dea 0x20ce419823d0b3e 0xcbe3f1908d065d 0xe4c13d826f0b1e) (w 0x7ac11e859f1066 0x31e400c802303de 0x356c81c842f147a 0x128426180ab098a)) (q (w 0x163c3f248338fba 0x8c41990730f7e 0x130c2178a3d0032 0x2ac3ee8d5b2072) (w 0x260a419c4a1098a 0xcbc19083230bda 0x9f413886f5132e 0x1f1c3d7907302f2))) (q (q (w 0x8f42cf84a1083a 0x22d42c781ef03d6 0x98c2cf816d212a 0x31e4419838b03de) (w 0x2ac51e80190046 0x10bc81c87dd1ab6 0x17b625084c3098a 0x4cc2288069145d)) (q (w 0x356c21785ed09d2 0x2ac25084c3098a 0xd1c74545ed8fba 0x1bf442f83989067) (w 0x3bfc49681eb06fe 0x128409488a52096 0x1efc3b587b92122 0x38409580db0ec6))))) (q (q (q (q (w 0xb0405581110bda 0x2a760c288aa90bf 0x1302745c52d1fc1 0x4442508e8b147a) (w 0x3bde61a88b49d17 0x217c74584a120f6 0x35c3ee80ab0ede 0x17b408880db01c2)) (q (w 0x1dbc77f908490bf 0x1cea745c7bb208e 0xe440f586fd0be2 0x40463dc8eff125a) (w 0x1b041118735072d 0x7bc82a85ef034a 0x3c543dc901103da 0x41a2808c4510ed6))) (q (q (w 0x3bfc1c8827b0f6a 0x421481e821d04ca 0x114409a901107b6 0x3a2e745881509d2) (w 0x30241cc85eb18e9 0x9bc496901b0dfa 0x1cd42f786c0a023 0x40441ce904d20aa)) (q (w 0x4bc3b58f150f72 0x36c4528e8b00ca 0x114416080ab01c2 0x1f74250885f09d2) (w 0xdac63340ab8bda 0x3bfc0f647dd81ae 0x1f74055485f83d6 0x10bc68d40ab8bda)))) (q (q (q (w 0x2ae05588a08bdb 0x28ba745c0191a35 0x13a409984510032 0x411e00c8136a023) (w 0x10bc4958d5b2021 0x412e25084c3098a 0xd5a826c58d145d 0x65c16882ad1f36)) (q (w 0x17c451550559196 0x24b43f08f1320d3 0x16fc36090550efa 0x156c20d85311e2a) (w 0xb4282ac76b0fde 0x3c2c0cb90718e1e 0x421682d841ca0f7 0x44482a908d8a9a))) (q (q (w 0x20fc26184c5085e 0x43c25084e520ae 0x13144958fdb1256 0x40a282ac4a10986) (w 0x2a6c16882ad043e 0x1cfa84bc8cb212b 0xe4484590998be2 0x130c495909709ca)) (q (w 0x422e11e84a1098a 0x2a6c17586b91941 0xe4449450979196 0x7bc0e0908b212e) (w 0x640118c7903d6 0x12842629055077a 0x235a82ac92b021a 0x41e4465508b84f6)))))))))) (q (q (q (q (q (w 0xc7482a80e301c2 0x1b9409380ab1256 0x89c1568356a0ab 0x3c2c0cb8a9b05a2) (w 0x1dac3f7838b1146 0x3f6c4958111021e 0x128426184c51256 0x153421790849fb7)) (q (w 0x400426184c51fb6 0x3f6e25084e51256 0xc8483cc24b0705 0x421650389771252) (w 0x3f6c84bc0e31145 0xe2c84a88a29fb7 0x426e2f89072a12b 0x139484687c712ee))) (q (q (w 0x265a846c1eb0942 0x265a84ec97708a6 0x423484a509f87b2 0x8c0f581ef047a) (w 0x1a426184c5085e 0x44482a8fdb01c2 0x3f6e05584a11256 0x2a6c15790571fc1)) (q (w 0x28f48084fe1832e 0x31548454a3da072 0x40fc274813303c6 0x10bc6ad907b1196) (w 0x3fa425084c3098a 0x28f20f1c0ab1fb6 0x130c262842f1ab6 0x405c43a4a3d8942)))) (q (q (q (w 0x4cc098806b02da 0x234446d874b207e 0x10bc2a38d5b0b02 0x3f8425084c3098a) (w 0x130c262842f1ab6 0x301a62aca3d0942 0x1ac83188750bd2 0x4cc1eb845100c2)) (q (w 0x23440c2903f09d2 0x171c0f18c5520f6 0x151c1dc842f147a 0x128426184c51ab6) (w 0x3f6c2c086e50156 0x28f63b587e083c7 0x163c37a8ef90839 0x2ac84b4c078b1a))) (q (q (w 0x11fc21241e383c6 0x1cac2db86570dfe 0x1d2c2ba902106e6 0x2ac4514c55830a) (w 0x1efc2f990729fc3 0x8f44cb87c908ae 0x3c5a80bc1eb03de 0x2a6c16882ad043e)) (q (w 0x7ac0f7823d1fc2 0x130c262842f0046 0x3f6c0f180e100d2 0x1f1c84d41e38942) (w 0x3c360f5841d1e1a 0x3bc42258e3f20e5 0x40043b18ec50f7e 0x44408783bd032e))))) (q (q (q (w 0x152426284e51256 0x128407184c30a9e 0x87c11e90289c7f 0xb440f581ef055a) (w 0x5cc61b80231536 0x154471f8e8b026e 0x38c26184c50a9e 0x24ac08781111146)) (q (w 0x2ac0f185890942 0xd2c0ce82d08157 0x1cfc298901e83c7 0x1dac61bd01b0e7a) (w 0xef40f190011c7f 0x444087842f01c6 0x24a4125909c9fb7 0x15341a88fe192ee))) (q (q (w 0x40fe05588a0a03f 0x4cc098804120c1 0x41563bd900109d2 0xabc2df8d631fd1) (w 0x4cc020876f07c2 0x206c800881109d2 0x130c217858f083a 0x38c26283bd1ab6)) (w 0xd638942 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(18,66498889919009148279898245),(23,108313439240333),(25,990910679573217413),(44,999917878961823879),(60,65288783476248604302254213),(70,8412530502476195242009),(71,1107989973883478039),(73,14429642884),(78,5476443726140886613743508215889926),(79,8187682863),(80,68725181653069),(85,6198650992155781570585),(91,72845455265533976401526924),(95,33853944789827131569438764),(117,4501496501875354517541),(127,1031423832416788613),(140,127008022667411),(164,8389492828),(173,7674638250120938897544),(177,8117549265121833009292),(208,1148625865426468593108226421591424663969480708),(217,101167217877125),(232,9076883578782177681577),(235,1040432680804884615),(240,626466576952146184164456439976),(241,454899300049461268),(250,1153060608130326709),(253,72544293960510362747142292),(264,220455974060076),(314,18611159567480307527262083928360861728),(321,68723839295520),(331,16040583290),(345,1842004136921817106),(364,1031430430090764457),(373,104465954029718),(377,1107989974287294614),(391,9187347846801680384148),(403,33853944789827131770781740),(407,152463117677869349081837802291996481929260),(410,51682885394454),(414,1108009767241474203),(415,563017031214342189),(426,4501496501875354673202),(428,14610258207224705490976),(429,88520819679252),(430,3468379737510098706453),(431,12953559214),(435,16980091054),(439,67077793366063),(442,12685058222),(458,2048763556633712892450439201701892),(509,959367887847833774),(526,224306412503116),(540,9445872495206566863053),(543,1153060606586691772),(545,123709488226454),(554,4058707082415199346758),(556,184668476852469765),(557,9187523510828929777860),(561,9076770979996205965462),(571,563003284902903825),(579,123709689569425),(597,14351972260597132320786),(606,37782953708079925550268453),(631,563012082741321776),(632,846776246755033235),(633,508966138433806377),(635,999917878962077846),(638,136901949825174),(655,9187559531922454118424),(669,138555311235258),(674,1139534415481462938),(732,9445818456959444779168),(736,213861857525859),(758,3689767687441614946308),(765,131404995559591),(769,1071984270166909094),(819,279808000370424894123485380652),(836,1639378441399312433),(868,1071983716921057446),(901,454917444139106381),(902,15053047628335000698926),(907,68726725247036),(910,846777897163571333),(943,213856219611140),(944,1135044007711178816),(945,216055242866692),(946,218254266122244),(947,1153058409308422337),(948,213858904293420),(949,222652312633348),(950,3318039),(951,224851335888900),(952,7748447747163028619411),(955,3252489),(956,3318025),(957,3350793),(958,6308765755),(959,3219725),(960,563009333827764284),(961,53332421550148),(962,3186959),(964,3318031),(966,37480832969669508069965873),(967,3252501),(969,3318037),(970,3350805),(971,3186967),(973,3252503),(975,833250047998459944),(976,3350807),(977,3186971),(978,120960709206164),(980,252563344687322381144910012420),(983,3350817),(985,3219749),(986,3252517),(987,3285285),(989,3350821),(990,3186983),(992,3252519),(993,3285287),(995,3350823),(996,216057927548972),(997,1787960941393371154),(998,217707194990636),(999,1769946542883889170),(1000,222105241501740),(1001,224854020571180),(1004,3285297),(1006,12953493525),(1007,1751932144374407186),(1008,1819486138784964626),(1009,213861052039244),(1010,216060075294796),(1011,220458121805900),(1013,563017030409093165),(1014,2515266401832800720248480370884612),(1016,3350845),(1017,3187007),(1022,3350847),(1023,1040435979876663446),(1025,3431436709216217350150),(1026,3252549),(1027,53332488675408),(1028,3318085),(1030,3187015),(1032,3252551),(1033,3318087),(1035,222657145061452),(1036,14647120165776485146642),(1037,217709342736460),(1038,14757800630218742456338),(1039,218259904036963),(1040,224307217989731),(1043,20771662115917615945649282286008549382),(1044,3285329),(1045,3318097),(1047,222108194734179),(1048,67076719501344),(1049,901258131664140871547753029676),(1051,3219821),(1054,3318109),(1056,192970331111500),(1058,3318111),(1059,569517707998579925212902785177),(1061,486444288650321940),(1062,10268893316),(1063,454900949786730537),(1064,117111210000518),(1066,117112149942406),(1067,3285357),(1070,1139534415078260870),(1071,88255274414892394825711620),(1073,18135842856281024290144260),(1076,18135842856281025699545094),(1077,1085493419378909320),(1078,68915560935102388437680265),(1169,463924093772251215),(1170,1139548160517644476),(1171,846777897163497605),(1172,8389378110),(1173,51682885672982),(1174,1819489987478298665),(1175,6308913214),(1176,8523332619641111781512),(1177,10268852361),(1178,382838957635182617),(1179,106115020243097),(1180,563003286044123168),(1181,1071984270166614182),(1182,67077793439806),(1183,117107988676740),(1184,1121523314164293729),(1185,1130524467246309524),(1186,42540427931310390674857142852433633428),(1187,50583374045204),(1188,972894631594459269),(1189,131957436063918),(1190,833231906056503320),(1191,1157562001754161216),(1192,62129319837744),(1193,60480052568134),(1194,977380083239649332),(1195,977386680309416000),(1196,119305065365528),(1197,119305065463832),(1198,977380085454241844),(1199,106113677860960),(1200,8301863588420205617300),(1201,119307280056404),(1202,7932847631706153353351),(1203,1153058408301527209),(1204,1049444273005002792),(1205,977386682524008512),(1206,1062975421309026473),(1207,101715093749800),(1208,101709120864280),(1209,9076843046387410722982),(1210,1040450275608510614),(1211,8389509214),(1212,7382745171),(1213,60479448473670),(1214,1139529467276443853),(1215,977386682524106816),(1216,14563876960),(1217,8389509182),(1218,1153058409979486392),(1219,10268876852),(1220,1112492474403037332),(1221,106115355779241),(1222,990910679573176468),(1223,77380144655277889508679840),(1224,9445818456959310102681),(1225,7382745139),(1226,9445872508951536042172),(1227,3320765255823988736044),(1228,1153058408905760961),(1229,968375086901174407),(1230,140754199969945),(1231,103366442524819),(1232,959370087072440467),(1233,16711491737),(1234,77380144655278989490192553),(1235,118210855846020),(1236,7895891064022731325464),(1237,9445872513898734166197),(1238,1013430876867567764),(1239,855785095612776583),(1240,8892362091552226476165),(1241,1153060609606779061),(1242,109407715909714),(1243,9445872497403912134830),(1244,62129319952446),(1245,1139529467276443796),(1246,121510666346702),(1247,14832804046),(1248,101715093651496),(1249,1841985443277717510),(1250,105015844151461),(1251,1153060609002676412),(1252,12013584516),(1253,1071984270166769830),(1254,1071984270166769833),(1255,139100570427540),(1256,855785096015585430),(1257,139102516609205),(1258,6641553030194527731764),(1259,10805780576),(1260,1153060607592603709),(1261,76473450290566917828976800),(1262,6510305342),(1263,116010826121366),(1264,6308741171),(1265,84122639843460),(1266,139103053660364),(1267,46733808001044),(1268,1139548160853287093),(1269,131407076188334),(1270,77380144857964063808397509),(1271,8560158544446727987336),(1272,77380587593332631719485609),(1273,51682885484566),(1274,84122774044758),(1275,968375086901149846),(1276,77380144857937673180225672),(1277,8892199939422498898056),(1278,9445872482560236716185),(1279,454896551270359060),(1280,118761551667348),(1281,10268876934),(1282,7932820611758193541265),(1283,8389361724),(1284,8389492796),(1285,138555311251642),(1286,8560081976655522889765),(1287,136901613223960),(1288,454896551270432809),(1289,972878685320454277),(1290,1044961022799683748),(1291,9076816018191502762162),(1292,53332153090118),(1293,45633759518740),(1294,201766424133708),(1295,33854018585810625662386222),(1296,277332120254960645426268086335),(1297,3320765255821304053764),(1298,2140029502323630850052),(1299,76171182117838041390874820),(1300,968380035508904086),(1301,454892702644117542),(1302,1139511872942620820),(1303,3689754181594427990020),(1304,68726255132717),(1305,101167217803412),(1306,9335097462319832735940),(1307,9335160511064274591891),(1308,16980353230),(1309,463926291520200745),(1310,2140056527769685770244),(1311,12147925126),(1312,1126026915603955899),(1313,53332153114694),(1314,8560262142083107790981),(1315,139100570427539),(1316,16845889630),(1317,486444289120182308),(1318,139100570427525),(1319,9335160511064878760114),(1320,109407917236306),(1321,68725651243059),(1322,486444289657053225),(1323,1153054008711512224),(1324,1153060605445120093),(1325,633901471333153050184327495884),(1326,4612122903328927907865),(1327,563017031214440493),(1328,4612194960922965778464),(1329,508960090515308561),(1330,67626139820052),(1331,414377898519330836),(1332,563003285440184340),(1333,9445602263833815408807),(1334,633901471333153050184327233708),(1335,184665178586136593),(1336,14362091615),(1337,9076816018191838306482),(1338,563017029805154357),(1339,36876370028337545041420332),(1340,83015275585556),(1341,563017029805252677),(1342,103366442524836),(1343,69823804956923239918264470),(1344,9076883579334148505775),(1345,136901345706132),(1346,414377898519330841),(1347,67623992074260),(1348,4612100396326712680473),(1349,563009333223923732),(1350,16980353108),(1351,106115557138606),(1352,1130506872711053460),(1353,633901773527669423098173849748),(1354,4169419059958408093734),(1355,136901815607429),(1356,828761849185280148),(1357,382835108740366361),(1358,12953329760),(1359,136901815607460),(1360,140754200363189),(1361,9335097462319832473764),(1362,4612122915425703338009),(1363,74356280566222827522080855),(1364,563017031214735452),(1365,68727060865116),(1366,288265014660677676),(1367,27203708975713415401521198),(1368,508960090515693600),(1369,1126004373065261210),(1370,68727060881470),(1371,53332488675360),(1372,121502545141792),(1373,1121513967375269952),(1374,1153058410315186389),(1375,114905475432480),(1376,1121531562716471480),(1377,8560320698775009263749),(1378,238708374114467845),(1379,563000534983155732),(1380,1031445275444158597),(1381,963862685744357416),(1382,130300517253180),(1383,136904701313177),(1384,136904768659609),(1385,1153058410315186329),(1386,999917878962200729),(1387,136904768684185),(1388,1121489226686472340),(1389,83018967040070),(1390,292766963879641105),(1391,1121523864994226360),(1392,990910679572062229),(1393,130299712094256),(1394,59380406312996),(1395,1044962122311188646),(1396,136905372737720),(1397,60480052420678),(1398,495452589698629654),(1399,9445872477612233072813),(1400,67077793439838),(1401,9445854497301537136824),(1402,9187586557925043740856),(1403,1080969476504428712),(1404,12886466733),(1405,1121523316177813670),(1406,12953575596),(1407,117657945956485),(1408,1040455223679320279),(1409,9076770979995400183955),(1410,118761685827731),(1411,563000535318634528),(1412,563009333827960868),(1413,68726255394893),(1414,62129319755814),(1415,60480052568102),(1416,995413179688255574),(1417,1121531562515169464),(1418,1121531562515243192),(1419,8412562077158187901096),(1420,1107994922089595015),(1421,131957435981998),(1422,4095641104608263618604),(1423,1071984270167023791),(1424,136904701567160),(1425,136904701649080),(1426,1044962122311188649),(1427,62129320009766),(1428,65288783476258500376731781),(1429,62129319985222),(1430,1153027619828400288),(1431,62129655570480),(1432,67627347927110),(1433,9445872500154570481824),(1434,77380144799408473029337248),(1435,9445746394416664912032),(1436,9445746396066469306528),(1437,563017031214735420),(1438,9076870067985174544455),(1439,8523251547149223862359),(1440,12818817118),(1441,1107986675349635095),(1442,1153060607593251003),(1443,7969822190145161576581),(1444,1121523316177961144),(1445,9445818439364976771232),(1446,1040435979876712623),(1447,1153060609606820028),(1448,1139548159779283132),(1449,9445602263833815285905),(1450,108308674134052),(1451,846777897163235461),(1452,9445872513900143747260),(1453,1080990368634101844),(1454,9076843046387410083975),(1455,76472859994754359898669204),(1456,8302021240249378193558),(1457,1153054008711487648),(1458,1040432680938946695),(1459,77380587570812985120686244),(1460,8301827554674377605256),(1461,9187505474987661525142),(1462,8449437547608159715461),(1463,1108016912322150575),(1464,1107986675551035542),(1465,9335183005970720981142),(1466,1040435979876737174),(1467,8560329700476370092167),(1468,101165136601127),(1469,6789077421198540578910),(1470,1080943079768596521),(1471,9445602261634188050582),(1472,8117414159882596286597),(1473,56631627399206),(1474,9335043396576530505822),(1475,8855301943827497287845),(1476,9076662876560772219028),(1477,9445872497403912102053),(1478,6494006103054195196039),(1479,136901949825159),(1480,9335065929974743187604),(1481,1085495068914893005),(1482,139101174472878),(1483,9076870068535266418886),(1484,8855301925678172479529),(1485,77380587633865579531305157),(1486,77380587633869427754893516),(1487,125355601207437),(1488,633901773527669423100053332116),(1489,633901773527669425848832401556),(1490,8855301951524280041616),(1491,32946549349750620708782124),(1492,250093509938992619872183500836),(1493,1080990366486618164),(1494,508942496181723153),(1495,959366238378991749),(1496,92919940923524),(1497,117112149426308),(1498,508929300297359377),(1499,9445602261634255282336),(1500,1139534413736378513),(1501,121502545199136),(1502,990909030103941189),(1503,4612194980714644938793),(1504,14295769269),(1505,16040017982),(1506,972895730300665988),(1507,633901773084789919550507647136),(1508,1747442840008957956),(1509,141304224292976),(1510,508942496047636512),(1511,68916889132202542184530068),(1512,564567155771016743521914978452),(1513,30528771529027799841030148),(1514,508960089911697440),(1515,6308634671),(1516,1080994217999302821),(1517,53332421550112),(1518,382843355748802580),(1519,31131979875570177766735876),(1520,633901773084911518939671339176),(1521,118761685926023),(1522,28413077526199610064093228),(1523,7121289990348714803263),(1524,1837530776884428881),(1525,15053052130835049431118),(1526,7382769755),(1527,15053052131384536842321),(1528,42041703709569996652487871197344858257),(1529,508967237811044429),(1530,9261373529272213880982),(1531,106115490029732),(1532,4575067281746565644332),(1533,88859811093664354722414598),(1534,10322992789143160175457771769787639394716998623236),(1535,387322213545590788),(1536,3099287203109908037636),(1537,302086689357514680561196957728),(1538,37480722248671019093557292),(1539,1837537373819953237),(1540,7382483003),(1541,105559626096665),(1542,307042983687456031321362907180),(1543,120960709206197),(1544,68725584339012),(1545,108312969494662),(1546,4575211414528975290444),(1547,4575220423377497473100),(1548,1139540462862188716),(1549,7969930302377627287687),(1550,990910679573217461),(1551,1139529467276443829),(1552,62129320009798),(1553,76472675504756587238244432),(1554,121501739794452),(1555,130299712094288),(1556,1432212305764409390),(1557,1842039871855124526),(1558,14905473675745324285998),(1559,127008492937429),(1560,16040018014),(1561,12953329680),(1562,139101174407316),(1563,1010281177033058144273278967852),(1564,563003285440167968),(1565,68727060865084),(1566,2361457992901419450412),(1567,81915763957768),(1568,3542180230654153293840),(1569,4612194980717128228900),(1570,56631425687559),(1571,68725651243067),(1572,67103352950408152362049574),(1573,5192923330552536312854939442921660),(1574,103366241058964),(1575,8892371083906732138632),(1576,9335137992514435580052),(1577,130857387729111),(1578,1139536614907429057),(1579,549495786166698034),(1580,56631627014151),(1581,167679415926828),(1582,33852284393686771224117264),(1583,4132476041012858945552),(1584,1085498917339742412),(1585,1819488887564034066),(1586,3099395315889445421062),(1587,106115490029716),(1588,454889953395154949),(1589,1153060609606778989),(1590,2324523968508660645906),(1591,1139542110049312935),(1592,127008023158934),(1593,56631627227183),(1594,549493036112388155),(1595,35737349513248),(1596,382828510462550021),(1597,68726255427661),(1598,14942367147398458343440),(1599,68725651284027),(1600,59380540940324),(1601,139101174407332),(1602,17115798344727454071571910245534973956),(1603,463924644199129120),(1604,1459212464192790532),(1605,1121518367436087446),(1606,59380540940356),(1607,1513271053555212304),(1608,55531578957860),(1609,2515249074903823188992562502352900),(1610,81915763957782),(1611,90712930852872),(1612,14966300734),(1613,132504104681649),(1614,67076719501374),(1615,990909030104334517),(1616,12818792542),(1617,8560329700476840444040),(1618,16175022289),(1619,7674638256168252850309),(1620,9445872508951535780027),(1621,53332488609824),(1622,9187505472788638302376),(1623,1031445275242807444),(1624,9261373541367982907590),(1625,222657614962764),(1626,217709812637772),(1627,441403896880578610),(1628,1121517267924459668),(1629,563003286044188704),(1630,119861197504711),(1631,486444291670548557),(1632,8117526774614909689990),(1633,68726725247067),(1634,1044953874766020741),(1635,70126110225840185393381574),(1636,122060287959175),(1637,7969952822025031950483),(1638,8523395679932774531204),(1639,1468220762757849127),(1640,1643868844672458756),(1641,33853944789819434383802372),(1642,8560081976655523119113),(1643,56631426162767),(1644,292766964148076561),(1645,9076653869361316356265),(1646,10773389459995748507652),(1647,454914145603756037),(1648,563017030878896181),(1649,981902380739747991),(1650,33853944789819433645621292),(1651,68010194880076613185478804),(1652,108099036648620036),(1653,9187564043775398912184),(1654,846776247694729369),(1655,9445746397715736682656),(1656,68727060881502),(1657,9335174032859279851704),(1658,563012083211083824),(1659,84122438541444),(1660,65288783476248604302295172),(1661,118759605141657),(1662,127008090284179),(1663,7969862734087149789317),(1664,9335178533710866424028),(1665,9335065929974743072916),(1666,9445872513900143747292),(1667,1139543209829400736),(1668,7969961819876021706900),(1669,74356907728499735010640007),(1670,9076798002144061571225),(1671,1139547611432943809),(1672,7969961822626411495577),(1673,7969822194543207186448),(1674,508960090381090833),(1675,99517815898244),(1676,7969822190145161560199),(1677,3689691126247949647876),(1678,8412674663849263308932),(1679,68915560935102388437680260),(1680,279802861956062677433185714220),(1681,990912328840544404),(1682,1153058409375654072),(1683,1153058409979633848),(1684,9187550532977523703905),(1685,1062977070912282788),(1686,9445854497302611009720),(1687,1121526065091354820),(1688,9482761497897642754240),(1689,9076770979996407218326),(1690,75263749797764388233715860),(1691,1121523316177813639),(1692,9335174032860353700024),(1693,74357424264358696855126184),(1694,1121527164602982497),(1695,414377900465627161),(1696,1153058409308528824),(1697,62128715882575),(1698,125908847091925),(1699,1121531562716487864),(1700,136904567349432),(1701,1031445275444158674),(1702,1031448024491663570),(1703,557139516457641665558668968084),(1704,1035925232349929606),(1705,9445872506202488479932),(1706,9445818463007429894320),(1707,1031425481885761669),(1708,563003285842878496),(1709,52232909922324),(1710,391859901389250585),(1711,9224493560170953719986),(1712,4612194980714980483113),(1713,30528919148021337955934233),(1714,1153060609606779073),(1715,9445818456959444811991),(1716,120960776315013),(1717,76473450434700800018350225),(1718,9076870068535266394319),(1719,1013430876867518624),(1720,1071984270166999255),(1721,1071984270167023831),(1722,7969714099905612644485),(1723,8523368657784919343254),(1724,1031443076219551892),(1725,70126147096801536703266948),(1726,1153060608667254977),(1727,77380587593311189632098457),(1728,7969862735735947427976),(1729,972870438513459348),(1730,8449478083853298245780),(1731,1153060608197435573),(1732,8560329700476840345736),(1733,14647165178680061501444),(1734,1139548161390158005),(1735,125908376821907),(1736,1153058409375654104),(1737,140754200355032),(1738,9335174021313602404500),(1739,7969952822025636069509),(1740,436884902143926289),(1741,1153058409979633880),(1742,1153058409308528856),(1743,9076798002144061571207),(1744,7969822190145161576583),(1745,1121518367436087431),(1746,1121528813937500375),(1747,9445746396616224137297),(1748,77380144857964063808102545),(1749,139102651064525),(1750,508960090515251217),(1751,1139529467276443801),(1752,8892375597402702774408),(1753,7969714099905612644487),(1754,76472860125378542650794137),(1755,8302034753247350726816),(1756,77380144848956864553558185),(1757,1031445275444158612),(1758,1031445275242569881),(1759,9445746396616225063065),(1760,990910679572709523),(1761,138554573168781),(1762,76473745654667421699965096),(1763,1044962122512498852),(1764,9335178524913699397813),(1765,74357129233564152391417988),(1766,508967236401635369),(1767,562985691106394148),(1768,9445872482560236527665),(1769,564565946697609663853907591316),(1770,1121517267924459673),(1771,1139543212245655733),(1772,9445818463007429746864),(1773,6936696432327499325573),(1774,1062977070777794597),(1775,77380144848956864486310063),(1776,65289927291495658212761735),(1777,563003285440184388),(1778,9076798003793396162710),(1779,131407076245681),(1780,8892375602351109079176),(1781,8560329682881567031432),(1782,972878685320454279),(1783,8302007711854148894868),(1784,436884902009765905),(1785,9335137994716412084412),(1786,968378385436033174),(1787,1139543209829204121),(1788,9335174032860353724600),(1789,123160269398222),(1790,563012082606809141),(1791,9335065929974743187652),(1792,1040432680939102358),(1793,7859141737249454194841),(1794,65289927187891973176606855),(1795,123160269275341),(1796,1108010315252285590),(1797,1139527816666587289),(1798,9335174032860353716408),(1799,16711983257),(1800,1139548160517439581),(1801,7969822195093433688214),(1802,8301863588420205617302),(1803,8301863579623441465480),(1804,1787985130246430726),(1805,810740302977540228),(1806,986386184996552851),(1807,103366241099924),(1808,125906229469332),(1809,4612122903329531928601),(1810,71637415128356456358346950),(1811,131957436039345),(1812,1040435979876712614),(1813,47834460635158),(1814,72241878047170970334658756),(1815,1837528577726980174),(1816,9445854497302006997205),(1817,71335183677961894102401192),(1818,584377824689863841435209760933),(1819,71335183677961894706446504),(1820,92918531563652),(1821,10847149439983603220486),(1822,127008962560169),(1823,67792534561813272292497836834474213380),(1824,79171347292193),(1825,83569393803297),(1826,1139543212715376833),(1827,1842018980395655174),(1828,15101280465),(1829,563017029805056045),(1830,6789122479188201341073),(1831,230282539526668469289428901894),(1832,1013431976379072665),(1833,2535603291678992921266053890555941),(1834,563000534513369133),(1835,1468229559052197894),(1836,53332153114646),(1837,1121517267790217364),(1838,4612194981816908029993),(1839,12953493657),(1840,14832083004),(1841,527425932573054203882028343421),(1842,139102516584617),(1843,436900846270357521),(1844,66498779337617297264885796),(1845,130298906689572),(1846,60479448473622),(1847,7121298999747529801873),(1848,1085495069048881327),(1849,184665178586120209),(1850,950360688592978068),(1851,5192923331761425220963724221186220),(1852,1153058406153920665),(1853,9335097462319832539309),(1854,125908511531156),(1855,15089544747482167164932),(1856,121502545199184),(1857,27204004159657838140555282),(1858,131957435982001),(1859,563012082741289047),(1860,68726859505751),(1861,3689691126247949672454),(1862,563003285574426644),(1863,8744801644812892143752),(1864,175378145067084),(1865,1107989974488645798),(1866,136904768684201),(1867,1153058410315186401),(1868,1153054010859290777),(1869,454892702778163205),(1870,1013402835629580436),(1871,6789163015433339715732),(1872,17181909161),(1873,1130524467044843668),(1874,139105066983577),(1875,9445746396616225054880),(1876,53882177339442),(1877,12839492372788973043793),(1878,436900847075991577),(1879,436899747228819481),(1880,9445818456959310536864),(1881,436896998047211552),(1882,62128648724528),(1883,1153058410315260120),(1884,1139529467276443669),(1885,68726725025845),(1886,1040449725516685462),(1887,139102651064468),(1888,1139534415213011092),(1889,1139516820744937641),(1890,1837521980522930254),(1891,463893304023654407),(1892,140754200363177),(1893,77380587593332631719485585),(1894,75264524646616316440600673),(1895,140754468692149),(1896,140754200436917),(1897,9224480048822248685746),(1898,2990417),(1899,454892702778335252),(1900,140754200232117),(1901,9445746396616224669841),(1902,47833453633555),(1903,140754200436905),(1904,2292182186670048214738724150362116),(1905,131957436063921),(1906,9445872508950931742893),(1907,9445818456959444811989),(1908,25390246427772384673071110),(1909,423386199231766547),(1910,132506252386497),(1911,255042852133805447216663412740),(1912,17115717215089039464917264092310323204),(1913,508962289807368260),(1914,8117526774614909821076),(1915,106115019997308),(1916,563017029469773901),(1917,1918569481602930360324),(1918,6678482550991082406036),(1919,10773348927599706152964),(1920,117654254485536),(1921,1139548160517742780),(1922,9445818456959444689056),(1923,53332421533776),(1924,62127776063527),(1925,3984951630216428855321),(1926,1382800026555922461230460183230707651288563718),(1927,563017029805154349),(1928,292766964148019217),(1929,7382720599),(1930,3763487110841554223108),(1931,3505273228957730586668),(1932,1022438075987951764),(1933,53332622811168),(1934,9335174032860353724632),(1935,9335174030110970544343),(1936,68725651284021),(1937,136904567357609),(1938,8560118009301034016903),(1939,9482747966750479745108),(1940,131956831281231),(1941,139104932995241),(1942,83019436843090),(1943,37480131907821365780660300),(1944,16711876777),(1945,74357719601440899483353238),(1946,16711999641),(1947,1108016365720871081),(1948,1121527164602867925),(1949,8412679160296561352741),(1950,8117549280517546090629),(1951,8892402627796626940069),(1952,885524789128048197636),(1953,1475820599486753849348),(1954,247606143699950350403966746630),(1955,2140029502325107515398),(1956,60478978646078),(1957,16711868585),(1958,9335174032859279843512),(1959,436899197473169440),(1960,60479649800254),(1961,9445602264933595480209),(1962,122060287959187),(1963,619041353202707772761577267224),(1964,8560118009301034123397),(1965,1153060608667254963),(1966,1067474069577007252),(1967,1107985025880760470),(1968,3542193746401240399948),(1969,9445800424966601416864),(1970,8707908163811694452869),(1971,67077793480783),(1972,103366241099940),(1973,1918569482702643314692),(1974,1783478785128718412),(1975,13503521126143398363185),(1976,990909029164458132),(1977,120960574496901),(1978,1153058409308422328),(1979,130857387729065),(1980,117660562989153),(1981,68725987008574),(1982,3763541157889266212870),(1983,3726656680787848798228),(1984,1085497267938148548),(1985,382835107062530056),(1986,309519165997544756920166334510),(1987,2804215876716876439558),(1988,109408991109221),(1989,508967237542346769),(1990,589329282504707858800415850583),(1991,549493036447842323),(1992,121502545084448),(1993,103908211294240),(1994,26297162157911442179801092),(1995,9335065929974877429893),(1996,74357129233564150646751382),(1997,55531914371117),(1998,33551012259561783922475052),(1999,1842007985816510510),(2000,4612122914324849532953),(2001,3579096234046903074820),(2002,37782252628212986168188974),(2003,436884902143983641),(2004,161082346160172),(2005,68726725238869),(2006,25691629129781720024924164),(2007,423386199433093139),(2008,563003285440045109),(2009,2398315446753254703125),(2010,3726625141846561857561),(2011,563012082741321764),(2012,68725986992188),(2013,162179173105668),(2014,309518561313305554164793163820),(2015,90713736257556),(2016,4058747620857078947877),(2017,486445391383273513),(2018,14966177854),(2019,564567156877839405092045127845),(2020,34156176249234388490338350),(2021,116004651442196),(2022,549493033964593171),(2023,454892702778204165),(2024,32989308690468),(2025,67077122302031),(2026,4095641094160554164232),(2027,454899299512557576),(2028,88859848225870223514075159),(2029,137489696551489132399444381983768160968727),(2030,454917444138770437),(2031,463926292795170823),(2032,37782400256208771775676460),(2033,382843355748802585),(2034,7382507579),(2035,508958440778506319),(2037,68726859210811),(2038,269901456487025046810905485333),(2039,831924723608170158328480210953),(2040,62127776325680),(2041,62128782958640),(2042,8302034753247350358161),(2043,283753167957860360),(2044,490945691066671136),(2045,508942496182009897),(2046,68726725271643),(2047,15053106176229332729888),(2048,1842020078028251140),(2049,14646899455855209553926),(2050,68726724976693),(2051,309517654139239919536151314476),(2052,13429788191944442781740),(2053,27203708975711765798461486),(2054,15053052124237509902368),(2055,4575224926977527496780),(2056,16617276999079299553541270503644381204),(2057,8302034753247149424800),(2058,4575224926977527496773),(2059,133406474241062875926597158528618124607494),(2060,563017031214809165),(2061,222105711403052),(2062,8301863583471933505684),(2063,2535533961294506049330354818859061),(2064,139104060448961),(2065,815244452025278614),(2066,67627347927078),(2067,62129319952422),(2068,4575080794195117850668),(2069,9482743478550726713533),(2070,56631426015279),(2071,972886384317628497),(2072,7932928706946014584982),(2073,4706083583113257583045430704406660),(2074,1260130955706094159103519910849021463878623236),(2075,240188478356786131135161884676),(2076,391835709247488007),(2077,319781964573900807),(2078,12027736546106338050089),(2079,756671263690891289),(2080,252566972055261712116812529670),(2081,28412966877247168307175428),(2082,310774765319159813),(2083,310765968152494085),(2084,2398360480549229871108),(2085,3689740674640413638676),(2086,30226650763595787818016772),(2087,123616465476733266517180420),(2088,3800421139084214607879),(2089,2231312671613581839798668552929284),(2090,1012661249297576467108089462788),(2092,255046176790489844744339136550),(2093,68725785616455),(2094,68725315878991),(2095,98531217857769513719308294),(2098,5030634338930143517415445326135432),(2099,12839492374438441771084),(2100,33551491978487742350098473),(2101,283753167957860388),(2102,8389255239),(2103,47834259382342),(2104,4612176961917619044372),(2105,10847144905045612494854),(2106,68725651497020),(2107,68725584339004),(2108,1432205708694642746),(2110,123709890969806),(2111,15101305038),(2112,12818817134),(2113,319778115947659271),(2114,1432213407289540672),(2115,16845226078),(2116,9335115471767988977758),(2119,68726724984891),(2120,5963751411287831749918539980521476),(2121,141304224292960),(2123,98961750958101),(2124,463922443430903847),(2127,255042852133805447219348095020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aba7f4c7fd0705 0x3a557c4530496 0x5ac03a8b9f09e2 0x3ec1bc8025027e) (w 0x2384475897f02fe 0x24b481a8670804b 0x16fc1f0881310ca 0xe0467480c50d82)) (q (w 0x11c3be873d1e26 0x232a278c41b09ca 0x153444484f1004a 0x43481f84a10a62) (w 0x171c21785471256 0x1bcc4f44025877a 0xf6481a87391136 0x20f43f1892d08a6))) (q (q (w 0x1394217855b106a 0x24ac261889f112a 0x1df425084c5077a 0x1fae1a787ea89e3) (w 0x1df427886f51fc2 0x10bc272888d111e 0x13c625084c3098a 0xad417786e1115d)) (q (w 0x64c0f4497f85f6 0x30dc4969057839a 0x264261bc77d0f8a 0x9ec81a50618e8e) (w 0x3d241be897ea06b 0x434807845307b2 0x24ac25084e5085e 0x31462b83e092ff)))) (q (q (q (w 0x107440d876f1022 0x11c4bb86f508a6 0x315c4bf88a298af 0x10bc81f802509e2) (w 0xef449584e50986 0x3a012c4a1098a 0x782278c1db01de 0x223444a889f05ee)) (q (w 0x33fc67c41e18b8e 0x25fe18681890a46 0x1b84178871d09e1 0x242418682b518ce) (w 0x1d244858b7b09e3 0x25fc487836d17c2 0x171c495810d061a 0x114c3318bfc92ff))) (q (q (w 0x1284272892b0d26 0x125c43a827d077a 0x1d2c46b85bb08da 0x236c4ea852320c2) (w 0x40fc0f0897f11a2 0xdac5e841e18716 0x315a4bfc30d01f6 0x940f08bd18a9a)) (q (w 0x10bc2a384e51256 0x128426283bd0986 0xf842f586c0804b 0x78620d85311e26) (w 0x203441c8bfd8ab6 0xf040628801100a 0x1394023842f1a36 0x3df262bc92b0942))))) (q (q (q (q (w 0x28bc00c80231faa 0x33e62a6897708a6 0x33fe07d82fb139d 0xdf4370909911c9) (w 0xbec15a82eb05e2 0x139408688cb0382 0x78484f50638942 0x1efc3e687cb039a)) (q (w 0x9bc49688130f92 0x7ac11e90630efa 0xc00c802303de 0x1394023842f18ae) (w 0x10bc67c892b0942 0x24ac25084e5008e 0x265c1a3832e98af 0xd1c847432f8a9a))) (q (q (w 0x20dc41987c899f3 0xf6483987bf1067 0x8f4137827b065e 0x6401181ef03d6) (w 0x315c262507b885e 0x9444484a10986 0x17bc42f4c57a07e 0x14c440586c10f76)) (q (w 0x346c51783c1018a 0x2a3a845c047085e 0x247a5bfc3b716fe 0x6245bf874b0ea6) (w 0x1d244ca4b7f861a 0x241c487890b06da 0x9f423d4b7f96fe 0x235a786c1ef1e1a)))) (q (q (q (w 0x234446d89d520c2 0x208c78689d596fe 0x98c2f88f130fc6 0x422c01181ef03d6) (w 0x11c2178547021a 0x13941ec838b1256 0x17ac78948238942 0x28bc06285310d82)) (q (w 0xf6441180191d16 0x12842728047085e 0x1eec84848239256 0xf04400880b0f7a) (w 0x9cc324868a96ff 0xf8472b845313aa 0x1efc3e288371026 0x8c0f7907304c6))) (q (q (w 0x151c086838b16fe 0x13c241bc047085e 0x228c45a8dc906da 0x20042e086c10de6) (w 0x6474583c1018a 0x151c0868823106e 0x12842728047085e 0x1d2c1db44f19256)) (q (w 0x3f541f0482386da 0x206c51788110046 0x1394023897708a6 0x1534217892b0942) (w 0x416c517483789e2 0x13c42a688370032 0x10bc81f888918ae 0x128427284c3098a)))))) (q (q (q (q (q (w 0x1dbc71f4025804a 0x1a94351840a89e3 0x151c7ab89b30eba 0x154444f83790b36) (w 0x24b42f890588d47 0x1ce422988171efa 0x1b943be86a30de6 0x14a4447854907ae)) (q (w 0x136c25d86e5111a 0x12842728047207e 0x23aa41bc59b1256 0xe447a449b399fe) (w 0x265c22584530b52 0x265a4eac77d04ca 0x1f3262bc3d9038a 0x3d241c08dc99c32))) (q (q (w 0x7b462b8f7d08a6 0x26cc3be8fd713aa 0x24ac25084e5008e 0x275270cc5510a92) (w 0x37c403649d584de 0x3b1462b877b1f36 0x15242df83d920b2 0x1dec3bc8c369be3)) (q (w 0x3d240ba838100da 0x3df422584530b52 0x26cc3be89d51be2 0x24ac25084e5008e) (w 0x30de70c85510a92 0x18041be86d305e9 0x114c37086111e92 0x40d47be88d511ae)))) (q (q (q (w 0x3f5c0f681c118ae 0x11c1eb842f021a 0x21d270cc77d09ca 0x37340ba88d7189e) (w 0x235422584530b52 0x38640308df11efa 0x30dc465877d13aa 0x11c1eb842f0772)) (q (w 0x152449584a109ca 0xee481f8837077a 0xc0894837885e 0x30de7628a2f0f42) (w 0x1a8c379873908a6 0x11c1eb842f0772 0x136c2948c4f8a92 0x22342cd84bb0dca))) (q (q (w 0x37c649584a109ca 0x30de2a4842f186d 0xf045bf8e7f1015 0x2dfc00c904496ff) (w 0x248c22585a902ea 0x152402389d5186e 0x24ac25084e5085e 0x27544d988ca93ab)) (q (w 0x40fc41b8df10aa2 0x2dec2298f7c906f 0x1d2411a889b2112 0x320c5268be1037a) (w 0x227c1b585c705ee 0x11c2a3810d111a 0x2ea24d9c5510a92 0x19bc58e90590326))))) (q (q (q (q (w 0xe0a4eac5bf0be2 0x2754587873f038a 0x16fc06286c10dfa 0x3b147be87fd0ede) (w 0x27562a480470942 0x112c2d4816d12fd 0x151c25084e513aa 0x42224bfc5c70716)) (q (w 0xdf41d687ff045e 0x248c22988d51e92 0x139408689d50602 0x5f41c585470942) (w 0x25fc2a888db06e6 0x1284272903f1366 0x20dc21783bd1256 0x8bc11d82a691b7))) (q (q (w 0xec41d683830e92 0x5b41be832d2112 0x16a47a48739014a 0x114c3f98b7f116a) (w 0x28bc40089230896 0x13941c580470782 0x8be0be83ac814b 0x1cfc22985f11ef9)) (q (w 0x7ac131822f06fa 0x29400c802303de 0x11c444836b061a 0x20dc46d88a309ca) (w 0x151c250892b207e 0x942a88549085e 0x9625084c3098a 0x2968138b791371)))) (q (q (q (w 0xec2117c1db0c01 0xbba3f9c72b1492 0x20de36186f31942 0x7aa46dcafd05dd) (w 0x24ac00a801f20c6 0x128427280471ed6 0x40fc012888f1256 0x116600a845892ff)) (q (w 0x26ce00a801f03dd 0x26cc496876d0225 0x1df47b58047017a 0x11c012903f12fe) (w 0x25fe49584a109ca 0x25fc16087dd0049 0x114c34547dd8582 0x99c3e649d58896))) (q (q (w 0x6441a582d084cf 0x7bc1c689e096f3 0x6401182cf05a2 0x37c60728fac96ff) (w 0x2de42178b7f09e1 0x87c16844f1898a 0x1bec20e4b7f8322 0x1cfc39e84531c33)) (q (w 0x39fe11081ee9c7f 0x1284272804719d1 0x182c2f14f0d9256 0x28ba7abc3b90b86) (w 0x3f561ec86631e26 0x239c7ea8f5711c9 0x403a7abc8e31be6 0x1cf439f86fb08a6))))))) (q (q (q (q (q (q (w 0x406c40483c0a06b 0xd0c7ab9045a06a 0xb340c781970322 0x139478682af059e) (w 0x131421785470e0e 0x41127abc4a10986 0x13c415782cf032e 0x11c7ab88e116f2)) (q (w 0x10bc383892b09ca 0x3d5e25084c3098a 0x239c3e08af120e5 0x87c11e8df30f9a) (w 0x238c35c82ad0686 0xb440f781eb11c2 0xef400c84f1059e 0x151c7ab8003032a))) (q (q (w 0x139402384c3098a 0x3eb26f9c92b0942 0x24ac25084e5008e 0x37c46f94f5781ca) (w 0x1394023903f12fe 0x26ca6f9c92b0942 0x223418090431ba2 0x37cc01288d10e96)) (q (w 0x191a6e8d03f0fba 0x65c42582d1044e 0x416681f88889f5b 0x2d2e48983011695) (w 0x1b0c367830111b5 0x6245a586590e56 0x1f325a5c74b0e5e 0xdbc39e881f0642)))) (q (q (q (w 0x3f5439586f30d82 0x65c0c883431696 0x3c3415782cf059a 0x1d2c272892b021a) (w 0x130c262842f0a8e 0x2bc40e6436f8942 0x8f43e48b4b0f7e 0x1ae41568343043e)) (q (w 0xb3c16881ef03d6 0xdbc0ca83bd0032 0x24ac2728047021a 0x12842618547098a) (w 0x2d2e335873e86df 0x40fc82c8f5706dd 0x3c321b7cdd11be6 0x65c1de82cf055e))) (q (q (w 0x22aa6e8c4a1098a 0xc0480e436f86de 0x23444bf818901ae 0x1f7481f8025111a) (w 0x23aa3eec92b021a 0x131421784e5208a 0x3f824bfc4a10986 0x25fc6f9c54d0692)) (q (w 0x64478682af059a 0x10bc2728195032e 0x25fe25084c3098a 0xab4278901f11d5) (w 0x25fc16782d1055e 0x10bc49584e5008e 0x25fe25084c3098a 0xabc1668df31169))))) (q (q (q (q (w 0x130c262842f09ca 0x25dc1ab4df38942 0x1f043f490730be2 0x8f45bf87cd0ed2) (w 0xb440f581ef055a 0x11c0ca8019059e 0x1284262892b09ca 0xb3c0c88df296ff)) (q (w 0xe2c5bf8f0d055e 0x13940238df112fe 0xdbc3ee892b0942 0x30d4446436fa07e) (w 0x318c22988168fbb 0x25fe35c89e10e72 0x1f943e1892320e5 0x41ca631c7990f3a))) (q (q (w 0x7ac3e68c570f82 0x153c63181129be7 0x8400f84c10f06 0x13940239043002a) (w 0x9449580bd0942 0x28ba012c36f207e 0xc8439e4c639246 0x15247be4f578dfa)) (q (w 0x414c3f64fe18a9e 0x318c7ab8fe108a6 0x64478682af059a 0x24ac2728047032a) (w 0x37442a78549098a 0x1fb625084c30aa2 0xabc2788b7f1e19 0x11c26187ed059e)))) (q (q (q (w 0x37c449584a109ca 0x24ac25084e5008e 0x961b7903f004a 0x1a3a1b7c44b0b51) (w 0x13c613481ed048e 0x502347c817105d 0x9a43e647ed8602 0x10cc3244b7f84e6)) (q (w 0x15542a6881a98c7 0x99e13882669ba3 0x179a138c575120d 0x7aa786c64b0c3a) (w 0x1f34133823d1e82 0xd247e842678eca 0x3f4620b90669e83 0x99e5ef826703d1))) (q (q (w 0x17b626185ed0989 0xb827f0c5751169 0x3efc5b3430d861a 0x407632589950686) (w 0x3a622dcc5230b71 0x1048414e998aea 0x11401e81eaa03f 0x131280fd01f09d2)) (q (w 0x41162619043a02a 0xe5c1cc827902ed 0x5de0c882c92036 0x22ac0bf87470b71) (w 0x1bfc21245b99112 0x16242c085b8a0a7 0x22d4458903f004a 0x1d1c3a488e08b73)))))) (q (q (q (q (q (w 0x315662a8896a0b7 0x301434a859d201d 0x13146ad8b79085e 0x418e13d8ff30986) (w 0x403a833c4310d29 0xb470d4eb59d6a 0x3fcc2968eb49c37 0x2fa4833841c9d6b)) (q (w 0x1a542188c04a0cf 0x644164839f0b42 0x3fcc8338e47203e 0x160c250906304f6) (w 0xe7c164901ea0cf 0x1304762859f1c8e 0x418c13d8ff320ce 0xd2c1cb50678942))) (q (q (w 0x1a5439b8431180a 0x420e13d8ff31b9a 0x1ebc7238177203d 0x420c214841d102e) (w 0x419c75a84c10b1a 0x128413d8ff320c6 0x5de2dc8025207e 0x16342c784a12089)) (q (w 0x41323d7c0250b12 0x27f2826c0e50b1e 0x22524fed0930602 0x98c4fe4c5598aa) (w 0x10a4218869513fb 0x3ad2826c589209a 0x315482684c113fa 0x40fc25087af114a)))) (q (q (q (w 0x942c481770b02 0x1dba0bbc8b50b72 0xb3c1de8e2f055e 0x65c26184c51096) (w 0x27f62288f948f5f 0xb3c3d783bd055e 0x1ebe0cb84a1098a 0x18dc62ac2ad04cd)) (q (w 0x16fc64085350d82 0x13a42288f15083a 0x37407283bb19d2 0x65c80f87af1c8e) (w 0x3db42ad4f958942 0x3e542608c910a5a 0x3747238765107e 0x65c80f87af01ca))) (q (q (w 0x40fc25085b902ee 0x7142fc4177804a 0x3db62c78a2e8b73 0x13146ad84c30aaa) (w 0x37cc80b4f958942 0x1af41568351047a 0xb3c16881eb03de 0x3e5400081950032)) (q (w 0x130c2628d5b0aaa 0x10c468d4df38942 0xb1435c84bf0e32 0x39425082c7203e) (w 0x27f46e8471981ba 0x394250901f0eca 0x1c6426089fd81ba 0x1c666f984a1058e))))) (q (q (q (q (w 0x346e6f98e47180d 0x346c80f82c9140d 0x5dc6f984a1097e 0x44c2744d1b804a) (w 0x10743ce8f9588a2 0x3942508e47000e 0xf6c586400781ba 0x1c4c40f8645038e)) (q (w 0x205c42c86f50d82 0x155429684a11ba2 0x64416480070b1e 0x1304296855513fa) (w 0x40fc6f987191a36 0x1c662508177004a 0x3204360864118a9 0x14d42748f150b7e))) (q (q (w 0x3740038ce90836 0x31ec80f87af01ca 0x40fc2508719032e 0x3022003c177004a) (w 0x20243dc4177a036 0x11442f83c10e33 0x422884e9007a 0x28ba3d7c001145e)) (q (w 0x1b2c2ef481f8042 0x2c363a388b093fb 0x22d44518cff1111 0x177a62ac007207e) (w 0x19640dd4d1b8c0e 0x346e2e18d1a9be7 0x33a25fdc22317f5 0xf442f4e47817a)))) (q (q (q (w 0x1edc22884e9008a 0x39c3c587910fc6 0x3df280bc0050002 0x413672384e908a2) (w 0x1f143f2876d1f29 0x5400f90730f7e 0x3e5680b904d0006 0x407c82887b71dfd)) (q (w 0x12840738efb0f22 0x1e460ef80ab000e 0xeb23dbc75316c5 0x397c4444b6384c6) (w 0x229400380ab1146 0x71481e4e5f83be 0x1dcc3e4880d1dff 0x391c03684e90eea))) (q (q (w 0x1dce80f81e903de 0x1b42748eff03d9 0x1e4c0738005017a 0x1ee440687690ef2) (w 0xe4c3b981a50f62 0x16ac38d8175069e 0x2ac40f84290862 0x942c18587000e)) (q (w 0x397c0ef855118fe 0x1dce2508de30042 0x1e623bac27b0d29 0x7a2419c1131066) (w 0x9e41a78a5f1ca6 0x1b41c0837f2036 0x17bc2f5885f1306 0x3dac06084e90d82)))))))) (q (q (q (q (q (q (q (w 0x163c40b90170f22 0x163437a8ef91f2a 0x1dec3dd84a1000e 0x397c01280ab180e) (w 0x9ec19745ef83be 0x17bc4d9826504de 0x1dcc250881f0982 0x3be4012858f0b1a)) (q (w 0xcbe0ef8e5f0dea 0x994137827b1065 0x6483d81ef09d2 0x1ebc74680030046) (w 0x356c2618555098a 0x940038e5f065e 0x3db425081df0156 0x15540128d5b098a))) (q (q (w 0x77c250832f0986 0x13a2197c1df18aa 0xd522f7c1ed007a 0xd4a3b9c1490566) (w 0x31cc0f447919f36 0x3df44cb87af98ae 0x407c7b584e908a2 0x1c6c37c85cf0c82)) (q (w 0x1c01290770e2a 0xef463d81df0156 0x1be619784a10982 0x407c36080c11df5) (w 0x14d47fe85cf0b92 0x39c06086c08a6b 0x301c0a487950b92 0x128426083bd0dea)))) (q (q (q (w 0x77c0558007004a 0x260a40fc947065e 0x7a4419c247048a 0x3df242fc6f5013e) (w 0x30427486c10b7e 0x315637a8005017a 0x7c7ee85bf20e5 0x560738001002a)) (q (w 0x301c3e3879518aa 0x9429684a10b1e 0x2ac003832f0aaa 0x1f423cac81f03be) (w 0x190436082b10f5e 0x1ebe2df85d30e12 0x1eba384c70906a9 0x1e4427487130b9e))) (q (q (w 0x16fc36082b1018a 0x3dbc7f587d098ab 0x1b40f4827d1462 0x173442f9073039a) (w 0x31438486c10e26 0x1462a8f7d09d2 0x1b640b88650dea 0x1b0438983230565)) (q (w 0x1dbc80f85cd0b9e 0x1f1c3bd87f100da 0xef42c786f5180e 0x14b42aa8795098a) (w 0x1c01284a1103e 0x1b619781df0156 0x24b422881c30bdd 0x1e2c3c987e30ed2))))) (q (q (q (q (w 0x522073c0e71df6 0x39c06086f506aa 0x1be41de834f0a6a 0x12844a384c118fe) (w 0x31ec00380250156 0x1742073c1df065e 0x70e2df87af097a 0x563c787c10029)) (q (w 0x1440b87af1ef9 0x1c247d287128567 0x217c15984e9018a 0x2c7482042b38dea) (w 0x1b0439d82b1018a 0xacc0c985cd2036 0x163c40b86f50942 0x94296832f18f6))) (q (q (w 0x3df2158c00503be 0x2f406084e90386 0x128400282b1098a 0xcbc63d858f102e) (w 0x1b401280e70a5a 0xd1c3e541c383be 0x17342e786c10e26 0x13141de8765203e)) (q (w 0x1bd440d81c3002a 0x1284073852d0b1e 0x31ec0558007004a 0x560ef806d065e) (w 0x2222012c3731525 0x22d2036c1df0156 0x1b400a80ab99fe 0x1e0ef80071146)))) (q (q (q (w 0x36c1dd904f0839 0x128466f84c30982 0xdac0c2898e802b 0xb643808e7680db) (w 0xa14577898b136e 0x39e1b68823131e 0xedc1d883851315 0x2e544c58bb68387)) (q (w 0x2222158c1c306c2 0x173c0d142b3a12e 0x1dbc02084e885b3 0x5cc06d9001026a) (w 0x1ae4165432f8942 0xbec17c905886ab 0x227c53a888c86c3 0x14d63068dc6897b))) (q (q (w 0x17be1a2834b0fa1 0x1be644a80e311a1 0x1c523bdc2450bf1 0x38c46b435586aa) (w 0x38c44b478f9136 0xf94498479391a6 0x5ec43847958906 0x207e1a589968f5f)) (q (w 0x81a197c0e1065d 0x175a150c2a10c56 0x21c70b48238c66 0x24c6031813490bf) (w 0x8624c7c11b135d 0x22924d7c289052a 0x6144524a7582fa 0x8943d881a295df)))))) (q (q (q (q (q (w 0x8c389875f0b9e 0x3f8c16682d10d72 0x1c0718111021e 0x31560d78f68976f) (w 0xac26e3c5bf1c75 0x232a6f1c2ff030a 0x1312729c36105fe 0x12841979001208e)) (q (w 0x16a4030902e865f 0x3bc44724e5f826e 0x12844b48619077a 0x39de53a902292d3) (w 0x139477dc0471be1 0x234471089069dff 0x125431586b09ed3 0x3db601185ec9ed7))) (q (q (w 0x17b27caca031d3d 0xabc01187130b9e 0xb3416884c50d72 0x6741654feb8942) (w 0x1340ff50178696 0x3940938e46a047 0x3fae023834d1fd6 0x5cc2d3832f1d89)) (q (w 0x40be15a8e00865f 0x40f670086d31649 0x1c450504d8c32 0x4004225841ca09f) (w 0x3842d48bdb1e36 0x2224828c5890252 0x128450c85891256 0x3bdc4e788eaa0c7)))) (q (q (q (w 0x38940fe840c9def 0x1cb43a4865b087a 0x22d46418ec31356 0xdac15a8c55106e) (w 0xee4495810d0976 0x3cc71c841083fb 0x223c4758969149a 0x3bdc1dc800703fa)) (q (w 0x1b9426d859b0a52 0x286402383d70976 0x10bc74685891256 0x130c2a48547098a) (w 0x413c72984a120c6 0x31d41a941fd9146 0x281c1e086410b92 0xd4e37a84c10292))) (q (q (w 0x69c46d80cf001d 0x249c0b282e11312 0x38a24d5c2b506d6 0x151c4d54c7583aa) (w 0x20043b2803906a6 0x205c3f1881b0fde 0x3be42c7858d0942 0x2a7407080db01ae)) (q (w 0x7f482786f51112 0x26ae8008c0686a7 0x3df21a9c3531149 0x1edc01c88b11f6e) (w 0x33c45588ad001e 0x63c0d382b511b6 0xb844c4892702ca 0x163c2c6836b1b0a))))) (q (q (q (q (w 0x1e426c2c6f51df2 0x1e462df8ab50642 0x69c08682b511b5 0x3614170898909d2) (w 0x130c2a3904f06d6 0x41024c4ca9d0942 0x22c459d87911356 0x3c3db83bd0072)) (q (w 0x41462a88ab115a 0x413c250836b01e6 0x3be42c788170fde 0x262454e858d0dea) (w 0x7f425084c51112 0x394c45188a506a6 0x1d2c0734353a09e 0x1e4661a890e81cf))) (q (q (w 0x22d23dbcb5f1169 0x39e54e88ab01ce 0xd4e82781fd06a6 0x22924c4c3791c3d) (w 0x413c72988a306a6 0x1fdc6e8908486a7 0x2f444480e10eca 0x1ce4229892b008e)) (q (w 0x1fde25084e50dea 0x1e441858a9d0f6d 0xd4c0fe87f701ae 0x17ac4174791a09e) (w 0x423c19487090d82 0x1c2637a87391eae 0x12842728aaf0e71 0x1ce422988170e12)))) (q (q (q (w 0x15542a684c509ca 0x128437a8929128e 0xc2c0fe80e68f6f 0xd4c3c887b7209e) (w 0x7f63a58de281cf 0x22921a9c9af040d 0x1b2073c8a301ce 0x2584455406d8ea6)) (q (w 0x3ec2c4895f0f23 0x1c073879f209e 0x39da3cfc8a3114a 0x39c827892b021a) (w 0x37b2073c8a30f3e 0x148c6d9479f8a46 0x12fc1de90548f6f 0x1dba3fbc0070942))) (q (q (w 0x40424b0c0db01c2 0x301c2c689470fee 0x1fde37a8ef90942 0x12fc5178c7f0ee5) (w 0x16343fb80db01c2 0x3be42508c070b1e 0x1f823b9c6f501ce 0x5242e486c10182)) (q (w 0x8425f8a2f18fe 0x3372060c8170dea 0x16fc2ea85d1003e 0x272a2e4c8971132) (w 0x75430c82ed052e 0x25841ed88af0dc2 0x1bd41eb8773098a 0xd8425084e9180e))))))) (q (q (q (q (q (q (w 0xa5e8278889056a 0x246a3b9c989113d 0x262681787e1939e 0x22d2557c9cf122d) (w 0xa5c1b08b5f939e 0x3043dd85c8852f 0x163400384a1180e 0x1bd40738ef90b1e)) (q (w 0x30407089aa8183 0xa5c086902f1c42 0x371a060d04f06c2 0x172644b889918b2) (w 0x26ac1de8e211159 0x131460387c70b92 0x138c00384a10182 0xa5c086902f1c42))) (q (q (w 0x1f3a060d04f06c2 0x1cc436083990646 0x254c2df87bf0e6e 0x4a455787e11fb2) (w 0xd8427180070942 0x410c4a34323821e 0x40bc06087730646 0xa5c08683611c42)) (q (w 0x162482780e70942 0x1312060c58f0b1a 0x16da14bc4a10fee 0x125c0e982a10eae) (w 0x241c43f8a3f010a 0x18942f342a1877a 0x31541a187130c62 0x5b40b782a1035e)))) (q (q (q (w 0x40041b08019026e 0x1c1c37a8889052e 0x16242c0838b0dca 0x10bc20e83b90a8e) (w 0x13142c7858d128e 0x162480784a101ae 0x163c2c68947085e 0x30425080d7098a)) (q (w 0x1cea060d04f01ce 0xc443c842978cd6 0x304827858913ae 0xc8e1bc8c548543) (w 0xa822e4c9111236 0x3bf2060c0c101f6 0x209a150c10d13ae 0x44c1c0879b1ba2))) (q (q (w 0x11c3be86f51252 0x1cc649584a109ca 0x3da2150c2a11255 0x413a3c8c31110be) (w 0x44a150c0c10542 0x3a7c0b683590f36 0x11c08680bd0542 0x30449584a109ca)) (q (w 0xa868278311024e 0x1e441de8bd10155 0x10bc25084e5021a 0x9d47cd839a8157) (w 0x16fc39f866f163a 0x1ccc0e48b0e84eb 0x26e413a439b8702 0x3142df86c10736))))) (q (q (q (q (w 0x15242178113186e 0x112c3cd87c11efa 0x3a7c0b685a906b2 0x131421780ab0a92) (w 0x1df400382a1128e 0x12842728047021a 0x49c07380c11256 0x2ae07d904f0622)) (q (w 0x153420e80e12001 0x130437a8ef90e62 0x24ac25084c5017a 0x22641b0902e84eb) (w 0x25dc22982748543 0x174213ac4a109ca 0x2dec2df81e10f1a 0x2abc40a83d90342))) (q (q (w 0x3844b087e1147a 0x1c7108773205e 0x1394023810d0efa 0x131405e80d70982) (w 0x1c2a0d0c92b0942 0xd840d041e18b7e 0x30413a80ab209e 0x12fc41341a181ce)) (q (w 0x3144bf4275817a 0x15347be85eb0d82 0xe042298275128e 0x1bd449489771df2) (w 0x128427280470efa 0x5213ac0e71256 0x2abc1ec85bf1d52 0x391c2508e211312)))) (q (q (q (w 0xd8406b8047021a 0x12842728021097e 0x2f40108a3d1256 0x1394023877d209e) (w 0x9d4073892b0942 0x172200ac0c10342 0xc8c44b4311a05e 0x8a2191c3bd113e)) (q (w 0x1f7c63688530c86 0x3c4c57885eb0d82 0xe041c783910df6 0xc8c09b9035201e) (w 0x8c00e831107b2 0x1df42508019077a 0x20fc5fe4229885e 0x1df43b78a3d102a))) (q (q (w 0xc4625084e5008e 0x12842728229209d 0x10bc18880ab021a 0x24ac13a8015128e) (w 0x8a60d080e70182 0xf6457886fb201d 0x8a61b082288623 0x20dc5bd89e91135)) (q (w 0x6bc7864323856a 0xc8c7ea88971136 0x225444f82a106c2 0x413c1148003021e) (w 0x24ac25084e5021a 0x30413a83b90156 0x68400a8947085e 0x17b41ca8ce88453)))))) (q (q (q (q (q (w 0x5cc09b42758942 0x641de8c4f0543 0x20da191c38b0dca 0xe2c15a86a306c2) (w 0x13941eb892b021a 0x136c2cd85290942 0x9d21acc4bb0dca 0x14a41ac810f0646)) (q (w 0x544a382290b36 0x12ec05581a10772 0x139402386e509b6 0x39c060892b0942) (w 0x2c6c79b40159146 0xdba055c6e11c7a 0x1284272832f02e6 0x242c4af8d068183))) (q (q (w 0x275c74e40e7921e 0x162425084c501ae 0xd4a0d0c5891156 0x413470083ff0576) (w 0xb2a114c62b03aa 0x1a141cb4275844a 0x1c4c19f901b0e76 0xe5a191c6f5069a)) (q (w 0x1312197c73b1ede 0x5416084a10566 0x12142db41a18342 0x68445042b38e8e) (w 0x1d4c52b41a1800e 0xd661be898e86a7 0xd863a9874711d5 0x22bc36082ab1c01)))) (q (q (q (w 0x32c007436f905e 0x38543cf8a13072b 0x16244eb89811d3a 0x27c1cb439b860a) (w 0x163c2c690148b93 0xe6c45546438b12 0x8c16c439b8b12 0xd3438982d1044a)) (q (w 0x1a8e335868c85b3 0x2ad4331877b1e2d 0x2edc19f836f0692 0x412c458810d09c6) (w 0x22946b18aef06a6 0x12841cd85891112 0x16342c78ef9102e 0x301c3dd84bf05b2))) (q (q (w 0x1c00a81a10dea 0x22221a9c5891156 0xe6c1a9836f9a7e 0x22921a9c4a1002a) (w 0x1eec00a800705b2 0xbfc0d086f5180e 0x12f4447470b86a6 0xbfc38580e3097e)) (q (w 0xb0438386f506a6 0xd4e1cd81a1002a 0x6861a986430341 0xe6c0d084a106dd) (w 0x68600388a1002a 0x37407287651ba1 0xe0a1a9c4c50982 0x1ed43fa870905b2))))) (q (q (q (q (w 0x15346e887e5102e 0x92c37a8ef9097e 0x11c4bb845306a6 0x289216cc4a109ca) (w 0x392c7ab80dd01ca 0x92c16c8a070986 0x24ac2728977008e 0x1c25086f51252)) (q (w 0x246a16cc1a1002a 0xd4e0ea88e503fa 0x3bea1b7c6132079 0x24ac26284e501c6) (w 0xe6e0d080150942 0xc142cd89d71c29 0x12f60d0892b021a 0x341430f864b13f9))) (q (q (w 0x8c1c782d08c87 0x43c74585ed026e 0x10bc25f84a11fb6 0x40d44448709808e) (w 0xf82385c59b085e 0x1c2c00a47319fa2 0x68449584a109ca 0x2bbc1b08a568e17)) (q (w 0x229417f81fd123e 0x3b844ea8f1486c3 0x239471e88e3077a 0xf5c00a888f021e) (w 0x24ac25084e5008e 0x1bf410d87d28ee7 0x1cf471f82190cd6 0xdf41c283870e7e)))) (q (q (q (w 0xd4c3b982ff05d6 0x10bc25f83610622 0x1394495810d0b36 0x91461543538942) (w 0xf648138af1083a 0x10bc25f87731372 0x68425084e50736 0x684385835286c3)) (q (w 0xd4e25e839b05b2 0x12f67ac81bf0401 0x2422385c1a3059d 0xdbc0b687738b52) (w 0x2c7439f436f9a0e 0xd2c727477ba036 0x1dee21788170ef6 0xdf44eb898f1f29))) (q (q (w 0x1e361828549206a 0x1dee02383d90ef5 0xbac1c781d50ee5 0x1cfc35c837d059a) (w 0x3df422584530e72 0x12fc3be878d0ef6 0x4341828127085e 0x5f46834773808e)) (q (w 0x4134472891b1232 0x1d246bf478d860a 0x3a7c01889e28f23 0x103c23685a902da) (w 0xa7c31582091e4a 0x403c4588087060a 0x1f3c2a480e68f9f 0xee43c683d9114a))))))))) (q (q (q (q (q (q (q (q (w 0x4341eb8305085e 0x1cfc1ac800e81cf 0x3a7c22980f901da 0x24242a4817d1efa) (w 0xf5c182904d11ca 0x11c3b980e7014a 0x1284495810d09ca 0x10bc16c81a1002a)) (q (w 0x39e18283530736 0x10bc44a87092069 0x1cfc1c78e4e86b3 0x3df422584530b52) (w 0x152406087098ef6 0x11c217877d06b2 0x30649584a109ca 0x246c48c844b06dd))) (q (q (w 0xd661eb8f7d11ca 0x41940b8808510ed 0x223c47389691cbe 0xee437284db0976) (w 0x1284272804707ae 0x5b455f436f9256 0x18ac683864b1c4a 0x1dce44f889b1c8a)) (q (w 0xab44f0902d0705 0x3bc40118a9b0d7a 0xf6476287fd0ee6 0x4342a3904d06b2) (w 0x22ac2a4836f008e 0x24ac25084e507ae 0x136c29482d90182 0x39c1a984bb0dca)))) (q (q (q (w 0x6841cd84bf085e 0xdbc17f8007002a 0x14a421784bf000e 0x152425d86e509b6) (w 0x541cd80c11156 0x68416c835301ce 0xeb45ca875486b3 0xdf413189d1076a)) (q (w 0x16a439f869302da 0x2947be844b08a6 0xd64340836105fe 0x1b9406088ab0a92) (w 0x11c086842f05b2 0x5449584a109ca 0x6841cd835301ce 0x10bc3be87088183))) (q (q (w 0x24aa073c0470a92 0x130c69f81a11dfe 0x30600a80c10942 0x1cc216ccdf10989) (w 0x406c1888813107a 0x393c830834b118a 0xb64217903502fe 0x40fc00a8feb1192)) (q (w 0x1284272804720b2 0x151c2cd81a11256 0x278a16cc0c1000e 0x1e7c0a08311968e) (w 0xb6445c896f0312 0x24ac08690590a46 0xb660d080070182 0xb641a9cdf10985))))) (q (q (q (q (w 0x1394023903f002a 0x684060892b0942 0xb3411181a285b3 0x1a4c1be8b6286b3) (w 0x3df422584530e7e 0xdcc68388c5014a 0x39c45c896f02fa 0x153c2a4839b1192)) (q (w 0x43482c903f0aa2 0x68449584e5008e 0x5425082d9117e 0x541a980070182) (w 0x12842728047207e 0x1e0d080c11256 0x70c596828506bd 0x30636e8b14802b))) (q (q (w 0x39e31685210ddd 0x39a0d0cb1b0bfd 0x228a0e1c8b30dba 0x14844b342d996be) (w 0x5fc292814086a7 0xdbe00388b286c3 0x1b24175825d1635 0xe6e0ea904d1c02)) (q (w 0x1284495905109c9 0xb6c1b588a4876b 0x236c5c44529856a 0x2b62364c2b51532) (w 0x89c61e470982fa 0x2ada3aac24b0e63 0x1dee0b987738aa2 0xdd40d6884d16e1)))) (q (q (q (w 0xad407d8ced1506 0x1dec455478d8dba 0x1e3416c81c31112 0x408c09241c3800e) (w 0xdd40e782ed04a2 0xb6616b86dd056a 0x22aa3e7c0f309b6 0x1b74444877b01ce)) (q (w 0x39c7a888aa8ef7 0x22bc79588b10cc6 0x1e523efc6dd116a 0x2e94713841f07aa) (w 0x3cac30b82071396 0x1341be88b50fbe 0x4945c781d31632 0x2a7c62a81a70ef6))) (q (q (w 0x70c07981050f9e 0xe2c15a84db0976 0x70e1b7878d0dba 0xbc40e98a3f0d91) (w 0xdbc36e82b50386 0xb6607982d88387 0x4923bdc74d1dbd 0x136c4528afd171e)) (q (w 0x136c16c8a9f034e 0xbc216cc0f301f6 0x3cc08282d91762 0xad41b786dd0a52) (w 0x2c6a0e1c8a30386 0x2c94377825d0452 0x1b4c17586171276 0x384a114c6dd05e2)))))) (q (q (q (q (q (w 0x185c69242d98a4e 0x6ae0d58aa28a53 0x70c18382f911b1 0x19d42ff41c3800e) (w 0x1f3e2b184248f1b 0x34123efc3bb201d 0x198c59847e18e8e 0x209e32c82188fef)) (q (w 0x108421e85990b61 0x217e5ce8727083e 0x1a8a4afc6610bfd 0x8ec10c4969813e) (w 0xadc0d3821892df 0x3e1215bc2db05c2 0xdcc465497f8c72 0x1a54227868c9303))) (q (q (w 0x263e1ec906e9313 0x26ae32683c50bcd 0x27562b085710849 0x17224f4c2c70ba9) (w 0x21340a245c98702 0x2a8e13586a29507 0x70c1a68b3b1161 0x8a2557c74d0dea)) (q (w 0x2abc45a422983aa 0x2f72557c8ad06de 0x148474a4ad98046 0xc1c0734aef8c46) (w 0x2bbc55740e78dba 0x5d423e4aaf86de 0xd347dc88aa95df 0x3a557caaf0386)))) (q (q (q (w 0x2abc45a4b319632 0x2d7e1a18712955f 0x2d8e2aa854d132d 0x2abc1b787511149) (w 0x2e9631186ee96f7 0x13125bdcb7b1155 0xd0c5f34bb18b9a 0x2f460868e58976f)) (q (w 0x35c2614be796f6 0x15440be84a11d3e 0x77c4a6889d1242 0x1c55788e916f6) (w 0x154469f4be797ce 0x70c5f384a11242 0xb625f3cb7b000e 0x223c72c810d14ea))) (q (q (w 0x34fc0ef8007129a 0x15445f381c30942 0xb665bd8aaf11d6 0x1c224a6c74f1161) (w 0xb6425084c301ae 0x1c265bd855117ce 0x8a437a8af11131 0x25345e885890e12)) (q (w 0x2dec5f382d9062e 0x5c468a42d9916a 0xb6455288b48e13 0x3a4a16cc1c316f6) (w 0x16921d2c98b074a 0x9fc1cf494da0be 0x2dee3188ce0955f 0xd4a5e8c48d0d65))))) (q (q (q (q (w 0xd4e1b782d9060e 0x256a5f3c6231d91 0x70c00389671f62 0x2ff61b7830705b2) (w 0xc1c5fe8e79111d 0x22aa5fec2d906de 0x2382603c1c31f42 0x38c60384a114d2)) (q (w 0xd4e1a981c317fa 0x22d25fec31b1cf1 0x256c4b3435386a6 0xd4c18b82d9000e) (w 0x19847444c0786de 0x226261bcd291857 0x14a618b8bfd0a52 0x1ac4536840913f1))) (q (q (w 0x18b42e3829f1856 0xd4c18b8c0712ce 0x226a4b3c36f05b2 0x14a45fe89671d0e) (w 0xdbc1a982d9180e 0x2c941ff82068a53 0x2a7400a496783aa 0xdbc1a982d9062e)) (q (w 0x14a40718a69002b 0x521a9c1c30942 0x2ff444b4015954a 0xd4c1b782d917ce) (w 0x5645a81c3002a 0x1ec216cc3db1ddd 0x68a0a6c14d0f46 0xd4e16682cf0696)))) (q (q (q (w 0x14a626287df0985 0xe3c3e98f4f2019 0x3ea40d147a38696 0x130c1de90368fbf) (w 0x1cf24fcc4a1098a 0xef43b581e32036 0x43c07184a1098a 0x2d2a5fec6fb0222)) (q (w 0x27e2603c7d12036 0x27e60b98ab101c6 0x2b12558c1730261 0x27e40984c2b80ce) (w 0x27e607181730b12 0x30f65ee8f6d05a1 0x195c1e289fd0e4d 0x313e111902893fb))) (q (q (w 0x1d0c4554cdd8642 0x34561b7801519db 0x5d45314d3f8b12 0x268e4d1836e9ac7) (w 0x2222114c3070451 0x1d0445849a39346 0x17b26bfc01506de 0x12844fc84c5208e)) (q (w 0x4c408781111afe 0x34544d180e302e6 0x29447249a38386 0xc1c495810d0452) (w 0x1d1469f874111ce 0x561b789a3002a 0x7460e883671895 0x5600a8ea106dd))))))) (q (q (q (q (q (q (w 0x268e08883db15d9 0x34a268ac2771e8d 0x9444db4d3f9862 0x18c452a4d7f8762) (w 0x18545694d858e5e 0xf6c6f84ad38db2 0x2bc26d9c92b1432 0x35fc5964dd18d72)) (q (w 0x139c08680a49aff 0x2672709c89b1bc7 0x5c4537499d8612 0x3856843872a94df) (w 0x1d1430a83030dd5 0x38860b88e729c3f 0x16242508de3115d 0xc0c37586271162))) (q (q (w 0x2dfa70fce1f0e8a 0x389683981ef0f82 0xb4271cc6151d2d 0x14844554e3f8686) (w 0x1d1418186ed1c8b 0x387e45286dd1c3e 0x212a725d0531739 0x222a4ecc2d113b2)) (q (w 0x8c40dd4e4f8a4e 0x397e33986b09ca7 0x1aa273bce991219 0x39e62128ca50ce6) (w 0x2d3a745c3ed001d 0x387c1b74e9386e6 0x177c6f985e29c3f 0xf340dc85e29be7)))) (q (q (q (w 0xf146ec84249d2f 0x1b2c2ef86ff1936 0x37663258b591952 0x14d61e681b10a69) (w 0x212a74ec6cb1be5 0x2c7a52cc4c314b2 0x6843004e9f84a6 0x3b0c57e8e288343)) (q (w 0x3a8618582b503aa 0x2bf26ecc61d1bb1 0x1ad45784ea99d86 0x3b7e15785ec9d87) (w 0x12f617f81cf0979 0x28d2654cca91935 0x120472f4a35878a 0x364473b889c9cbf))) (q (q (w 0x28e45a24e7792b6 0x3b8633a86730432 0x34a4777c5bd0ba5 0x3b8631886531dc2) (w 0x1ca451c86cb1d99 0x22340cb8ee10e5e 0xf946254ecd95a6 0x1c7e37f871f084a)) (q (w 0x19cc1f28eef0bf9 0x1c7c3958569084a 0x39e2770c9c70c62 0x271c770872f0ad2) (w 0x3b3446c81970dc2 0x1b0c38f4e779cee 0x34a433a82188e3f 0x3b3632986cb0e02))))) (q (q (q (q (w 0x5cc7668bbb0e55 0x2eec3974ecd9c3e 0x387c2c481731d9a 0x1bfc1f284249d9b) (w 0x1944612872b1896 0x1bfc4e38e78984b 0x3b3437c8c250e52 0x49c25086d91c72)) (q (w 0x1cbc38f872a984b 0x5cc2d38547138e 0x2d3a625ce1f0b12 0x318238fc6510e3e) (w 0x1cbc35485710ac2 0x312c48684950e3e 0x8622b8ce77184a 0x2a04397871f8ca6))) (q (q (w 0x2d3e39586cb0e02 0x38e444b8ecd120d 0x15c448a86d915a6 0x7641b345718c22) (w 0xd0c7da88a2984b 0x31860cb8e3e9897 0x19d40ec8a511395 0x3644625895b06ce)) (q (w 0x22b445986110942 0x1d0445945718ae2 0x312e3708f3294a3 0x35b22b8ca510ae1) (w 0xa6c4374d6d8ce6 0x19dc2d3821902ea 0x1ca435486b30e02 0x65c24085d30c62)))) (q (q (q (w 0x226444b8a390b7e 0x16243a085471d5a 0x38c52c429b9c3e 0x320444c4d918942) (w 0x18c445681971b22 0x1bac184829b0e5e 0x241a14dc7410dba 0x38c3a084a114b2)) (q (w 0x1ba414d895b0a42 0x15c431386dd0e82 0xc24444429b9146 0x1b743a086eb1b23) (w 0x39de31383431f6a 0x3964088810f1879 0x1bac18488970f26 0x1d042508e770c4e))) (q (q (w 0x318272cc6dd0686 0x14844834c6181c6 0x396475b895b18c2 0xa6e14d87410dba) (w 0x43c2a78fdd1909 0x4c47a785a70222 0x5cc2c483b50b7e 0x1ba4507852111a2)) (q (w 0x1d0470f86dd0dd6 0xa6c46988d50c4e 0xabc167429b8ae2 0xd2c1a28267076b) (w 0x16fc0cb85d5077a 0x15c62508a5884cf 0x28aa52ccc451c8d 0x43c5ef876b125a)))))) (q (q (q (q (q (w 0x4c41a583450222 0x17541de81731f6a 0x99a630c5bf032e 0x387c2508a19008e) (w 0x387c630819705a2 0x24aa133c5891256 0xa6c4594a5994b2 0x100411586b28537)) (q (w 0x2d62200ce330bc2 0x192c36186c51c6e 0x177a630c61b0e82 0xd9a200c61b0802) (w 0x1b2c3548b590cee 0x192c51c84010902 0x1d0463086e91b8a 0x1cb214dc29b0c36))) (q (q (w 0x22ca5acc6ff0ad2 0x1b74374429b8536 0xa6e14d88a098c3 0x1cf439c837f1639) (w 0x1c045408218990b 0x2de44344dc58d96 0x34ae3038d2a9c6f 0x28aa72ccad30f25)) (q (w 0x9ec50c8f150092 0x39e6569889a9cef 0x39dc75bcad30df1 0x10942248e591cf2) (w 0x128407180e501ba 0x128426185e91c3e 0x1b7418486ec9d9b 0x3bbe4ce88989dc3)))) (q (q (q (w 0x2962778c99d1135 0x3942c48eef0b7e 0x256c7704a5981c6 0x29660718a590df2) (w 0x1e4e52c899d0f25 0x15a42be8ecd128e 0x15c22b4c29b0a8e 0x34fa2b8c1971c7e)) (q (w 0x1caa4cec6cb0de6 0x225c0b9899d1f26 0x1854569827b0b12 0xa6c2b88913120e) (w 0x1c9a4cec5691c3e 0x387c331827b15c6 0x162433190871226 0x15c448989071222))) (q (q (w 0x15a62b4829b133a 0x9ec73b846f1fe1 0x396473c8eb7133b 0x38c70f84a10bd2) (w 0x213a52cc0dd01ca 0x29643c94ad38686 0x38e22b4c29b0ad2 0x3a9c82947938db2)) (q (w 0x22640bf885f1666 0x15c62b888ac94b3 0x2f7a52cc57514b1 0x1dac640863702ee) (w 0x9ec3318a2b038e 0x296445681971de2 0x387c14d84db0f26 0x38c4ad80dd01ca))))) (q (q (q (q (w 0x22842b4859b0ae2 0x15a623885a882ef 0x387c45889f91159 0x244c13389188ae3) (w 0x2222133c89b1e6a 0xb3a52cc5711e6a 0x22bc0cb85891ba2 0x22b42b8826714b2)) (q (w 0x15c6367883684cf 0x20de035816f026d 0x20fc7e88bfd0a51 0x1c1c4959001128e) (w 0x387c485827b18d2 0x3ad44a345298942 0x387c13d85290e0e 0x3f9478b45299216))) (q (q (w 0xeec0e286371bc6 0x198c2ea8a2b1902 0x3cd418489090b7e 0x9ec0cb8529112a) (w 0x1284133890b120e 0x5dc14d87431c3e 0x12846f884e684cf 0x2672294c58901c6)) (q (w 0x39425085891b66 0x22c445580e301ba 0x99c45687431c3e 0x2312133c1770536) (w 0x387c45f88c113f2 0xc246b18d12928f 0x23144a3888b1c9e 0x387c45f84db1596)))) (q (q (q (w 0xa6c0bb874304ce 0x112411d899682ef 0x1c0441342678432 0x195c2be8726904f) (w 0x19641338424928f 0x1cac39786ff0e02 0x151c2a7854913fa 0xd0c1a583450986)) (q (w 0x2262133ce1f0942 0x267633086631a7a 0x30f44fcc0471431 0x1b2c71949fd8942) (w 0x27f42734a598e4e 0x99c2c485c70942 0x2ff615782cc93fb 0x99e310826713fa))) (q (q (w 0x41224fece0f1115 0x344e13d839d18f2 0xee40088e9d0e55 0x130c26285ed0a8e) (w 0x17b61a185c70942 0x17b2495c1111255 0x17b67d7892b0c42 0x2ff42e384a11879)) (q (w 0x41122f6c92b0bda 0x12842f6858f0b1a 0x31822f6c2670e0e 0x17b45fec95b0c42) (w 0x139a133c17704ce 0x128429485ed93f2 0x38c5fe85298b12 0x344a133c17704ce)))))))) (q (q (q (q (q (q (w 0x4c41cf810f0696 0x9ec2c481731256 0x16241c087a29257 0x3d423d1ce1f068a) (w 0xe0471b499d933a 0x1e8c2f6892b133a 0x16242508e0f133a 0x17b670f88b11256)) (q (w 0x34844f0834b0599 0x24ac3d18c3c9257 0x4c42a78111021e 0x12840b98ead1e9e) (w 0x23144fe85891c3e 0x30122f6c5c70bda 0x17b445547a3885a 0x14a629485ed8e86))) (q (q (w 0x17b42948e0f0df1 0xa6c0bb82670e86 0x99e032813482ef 0x1a320bbc1771145) (w 0xab44cb429b844e 0x17b621e8b9c8a53 0x1cba37cc5251b7d 0x209e1b3872b104e)) (q (w 0x1a4a2f6c5ed0e4d 0x9ac2f7492b8e6e 0x199e3328666933b 0x15f42478095088d) (w 0xb2a247c657078a 0x150c25c49fd8322 0x29041a0854381a6 0x14245804bfd8576)))) (q (q (q (w 0x2ebe15a8bae9603 0x2b5261ec6db1e99 0xad407f45078a0e 0x2b562808f9681ff) (w 0x26aa630c2f9205d 0x10bc40149ab8c3a 0x344e3a38e989007 0x2a023cac0850f29)) (q (w 0x18446b64a818dc2 0x30361108c0c9a43 0xac269fc6e31f31 0xea41d242b185fe) (w 0x259e30c8966874b 0x7426b6c44d1fcd 0x261432d41d18c26 0x1bc42ed872b046e))) (q (q (w 0x145c36384d10882 0x2bcc361856d0e4e 0x361c0fa4af38e86 0x361e36c8e0c83eb) (w 0x1e4a6d9cb191a6d 0x189c6fc4dbf8e86 0x33ce2908cf29ba3 0x32b451f8af9171d)) (q (w 0xbf41c58379139e 0x2904066800e9be3 0x31bc10c8a970e02 0x2c6c69b8afb145a) (w 0x170c69e8e7b16de 0x1b7470f8df10c12 0x28b617e8d87056a 0x33b4520c6151541))))) (q (q (q (q (w 0x1b5a516c177145a 0x8d45ac84b90ae2 0x162426d85c5195a 0x12ec006837914fa) (w 0x2dc415a82f103ba 0x22c2637c6dd05fa 0x31bc69c88af1372 0x4c408684fd06fa)) (q (w 0x162436e82fd02e6 0x33fc44c44fd9c3e 0x12846e88e1298df 0x33fc2c486dd05fa) (w 0x22aa27ec4fd18de 0x31be36e82fd19e6 0x34e61bc857517c1 0x5dc51684fd18dd))) (q (q (w 0x1e8e3d1869289fb 0x1cac39787010e3d 0x13f2516c3670e3f 0x38b435444fd802a) (w 0x1bfc2b0885e98df 0x1b0c36782f490bf 0x13f627e836e9a7b 0x361e33486631e29)) (q (w 0x273a6f8c195059d 0x5dc27e80d705fa 0x13f6027840e82ef 0x22ca5f8c37917e1) (w 0x409449e417782ee 0x384e3a08d9a9c1b 0xada0bbc01502ed 0xe3c54342b786f2)))) (q (q (q (w 0x387e4da8600950f 0xbba0bbc00702ed 0x34aa716c6c50da6 0x1cfa695c5c31c6a) (w 0x198471ac2f506fa 0x43430089cb0da6 0x1b8450c84e707ae 0x2d1410c4e378b12)) (q (w 0x1b2c3954b4586f2 0x393e2c78f149c73 0x3d1272cc25d0155 0x226a73bc20d068a) (w 0x2a345a74e79810e 0x29465288e7b8dc2 0xf5c5288e7106cd 0x2af2528c1771432))) (q (q (w 0x39c648688ef0e82 0x23644638ed71229 0x23c476b88ba9d33 0x3a7637489550a36) (w 0x1b842c48bbb169d 0xd9c0ec8e369777 0x3c725ddc1731776 0x1b845dd889d12b2)) (q (w 0x3a625ddc1770c22 0x1b845dd86bf1d3a 0x2d3a5ddc1770c22 0x24542b681971c7e) (w 0x36fc47b88d9118e 0x18443708bbb1ce2 0x29447384bbb82ee 0x5dc30886e10e8e)))))) (q (q (q (q (q (w 0x1afc74c4a519776 0x29465dd874114a2 0x24bc39c88311441 0x2eee1568c0c9443) (w 0x229a4ecc19713b1 0x406c7d34e7182ee 0x3a661a2834b125a 0x3a6403280690ed5)) (q (w 0x65c1da89ff026e 0x2de480d4e9982e6 0x1941da8fa70ed6 0x43c0984e9d80d2) (w 0x301c1a283969d5b 0x3a740c8876b2036 0x3ab413d806500d2 0x301a74ec1730b12))) (q (q (w 0x4da603c3450696 0x3a644898e9d9d3a 0x67c4314e9982e6 0x139275ac1e305a2) (w 0x204c40b8e570a5e 0x3ade08884e69caf 0x3b3640b8e570a5e 0x406a74cce991141)) (q (w 0x1f147d3838120ae 0x17a403280690ed6 0x3b32778c8d704f6 0x3bc409b4ef788de) (w 0x22dc46981731d5a 0x242a469ca511d32 0xe7274cc91d1b7e 0x3be63b58ef1a036)))) (q (q (q (w 0x27fc1a58efb84f6 0xed409b806500d2 0x36fc4834efd832e 0x19ac6e44eff922a) (w 0xd2c1c78a950e7e 0x12a46c34f1d868a 0x19478e82d09e4b 0x65c13d81ef032e)) (q (w 0x1cb4379873a9e3b 0x212a799c84b0c62 0xe3c799866b1f92 0x163c1688343068a) (w 0x23bc2bd8f1d0b1a 0x65c2f481771b7e 0x16cc2c08f1c9e67 0x22142b68515092e))) (q (q (w 0x5b479988f7121a 0x20dc0bb85e91dfa 0x3c766df88ee9dfb 0x3bf477f4f3391ee) (w 0x1d0c7184e999d32 0x231c45d88bf1c63 0x233471888d09dfb 0x234c77e8e9911b2)) (q (w 0x234e3708a5102ee 0x234e46986151165 0x7bc74cc03f0399 0x1f243df8a951dfb) (w 0xd141a5839d0702 0x3bfe13d819713fe 0x91c3e487bf1d31 0xd2c1c78a950e7e))))) (w 0x27fc0f785e9068a 0x65c2f485891dfe 0xa9584f6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(10,11342110805),(18,633901773527669423098509394068),(23,108313439240333),(25,990910679573217413),(44,999917878961823879),(54,1085491218207908009),(60,65288783476248604302254213),(70,8412530502476195242009),(71,1107989973883478039),(73,14429642884),(78,5476443726140886613743508215889926),(79,8187682863),(80,68725181653069),(82,828744802392399966),(85,1080990919531282601),(91,72845455265533976401526924),(95,33853944789827131569438764),(96,136904567431352),(115,16711950505),(117,4501496501875354517541),(127,125906229338245),(140,127008022667411),(164,8389492828),(166,161084493742107),(173,7674638250120938897544),(177,8117549265121833009292),(187,16979255381),(208,74357793388417197140197542),(213,9335097462319832473769),(217,101167217877125),(225,92914571714612),(232,633901773749088904827306033321),(235,1040432680804884615),(240,463926292661289037),(241,454899300049461268),(250,140754468642997),(253,72544293960510362747142292),(254,139103321989289),(264,220455974060076),(276,136904701190294),(279,9076843046387410583687),(307,184665178586136583),(312,1139536064882180192),(314,490925348289396781),(321,68723839295520),(331,67077793103919),(333,508967235126427693),(336,436884899660726280),(344,1153060605781156000),(345,76473450434700800018735264),(347,9334881263145949929620),(364,31133160660864922755940356),(373,104465954029718),(377,1107989974287294614),(390,7121289988698641997972),(391,9187347846801680384148),(392,65288783381669163635482758),(401,1819522976518250549),(403,33853944789827131770781740),(407,906208985126926689974234890300),(410,51682885394454),(414,1108009767241474203),(415,563017031214342189),(425,722987208486467894123423760388),(426,563000534983155748),(428,722987208043732520057752944644),(429,88520819679252),(430,3468379737510098706453),(431,12953559214),(432,9187491959788853706900),(435,16980091054),(439,16643711061),(442,12685058222),(458,83023128215684),(461,1080990916511342742),(466,9482734445509794406566),(474,29139474219027),(509,959367887847833774),(512,5192913425520880274340168823373992),(526,224306412503116),(540,9445872495206566863053),(543,1153060606586691772),(545,123709488226454),(554,4058707082415199346758),(556,22542538678277),(557,9187523510828929777860),(561,9076770979996205965462),(571,563003284902903825),(579,123709689569425),(583,139103590523025),(597,14351972260597132320786),(606,574473094121388438569734209705),(631,563012082741321776),(632,4169450593401734242312),(633,508966138433806377),(635,999917878962077846),(638,8560226107788530868359),(643,122060220833945),(655,9187559531922454118424),(660,27203708975707367282163756),(666,127008962322565),(669,138555311235258),(673,117661972979867),(674,1139534415481462938),(692,436900846203306001),(696,138001058545758),(732,495452588557590569),(736,213861857525859),(740,67074571862063),(758,77380587633869427754893521),(759,1819489987679658030),(765,131404995559591),(769,1071984270166909094),(801,77380587593330983257538729),(819,34156250045217882449068076),(836,1639378441399312433),(839,3763586205431351590988),(849,62129655119919),(868,1107986675550830740),(892,9445854485756329459865),(900,508960090381033489),(901,722987208043732522256977526788),(902,15053047628335000698926),(907,68726725247036),(908,2662693),(910,846777897163571333),(911,9445872508950931800238),(920,4021678471983831351342),(938,33551713172779043142451252),(943,213856219611140),(944,1135044007711178816),(945,216055242866692),(946,218254266122244),(947,1153058409308422337),(948,213858904293420),(949,222652312633348),(950,3318039),(951,224851335888900),(952,7748447747163028619411),(953,563003285574426656),(954,508966136890007593),(955,3252489),(956,3318025),(957,136905372737705),(958,6308765755),(959,3219725),(960,563009333827764284),(961,53332421550148),(962,3186959),(964,3318031),(966,74357830281905344559308966),(967,8855247886883912065045),(968,9335137974922450903193),(969,140754200355041),(970,1040445326530781329),(971,3186967),(973,3252503),(975,1013411081966788743),(976,3350807),(977,2515298598551167508531403343396908),(978,120960709206164),(980,252563344687322381144910012420),(983,10805780496),(985,3219749),(986,3252517),(987,8301755493232384573575),(989,3350821),(990,3186983),(992,3252519),(993,3285287),(995,3350823),(996,216057927548972),(997,1787960941393371154),(998,217707194990636),(999,123709890871500),(1000,222105241501740),(1001,224854020571180),(1004,3285297),(1006,9334921779597931872280),(1007,30225285519868054475153412),(1008,9335178533710396661980),(1009,213861052039244),(1010,216060075294796),(1011,220458121805900),(1013,563017030409134125),(1014,7969862722541807911060),(1016,3350845),(1017,633901772789642016570379337822),(1019,67627549253702),(1022,3350847),(1023,1040435979876663446),(1025,418872699906048006),(1026,3252549),(1027,53332488675408),(1028,3318085),(1030,3187015),(1032,3252551),(1033,3318087),(1035,222657145061452),(1036,14647120165776485146642),(1037,217709342736460),(1038,14757800630218742456338),(1039,222852783929048801469377454126),(1040,224307217989731),(1041,563012082606833700),(1043,1153060608197492910),(1044,3285329),(1045,3318097),(1047,222108194734179),(1048,67076719501344),(1049,8388993063),(1051,292756517445337105),(1054,3318109),(1056,192970331111500),(1058,3318111),(1059,569517707998579925212902785177),(1061,486444288650321940),(1062,10268893316),(1063,454900949786730537),(1064,117111210000518),(1066,117112149942406),(1067,3285357),(1070,1139534415078260870),(1071,633901773527669425849033752790),(1073,18135842856281024290144260),(1076,18135842856281025699545094),(1077,1085493419378909320),(1078,68915560935102388437680265),(1129,344404141407203113297981568201373446774804),(1133,9076667380160198443158),(1169,463924093772251215),(1170,1139548160517644476),(1171,846777897163497605),(1172,8389378110),(1173,508958990064410672),(1174,1819489987478298665),(1175,6308913214),(1176,144128933447737351),(1177,10268852361),(1178,382838957635182617),(1179,106115020243097),(1180,563003286044123168),(1181,1071984270166614182),(1182,67077793439806),(1183,117107988676740),(1184,1121523314164293729),(1185,1130524467246309524),(1186,42540427931310390674857142852433633428),(1187,1153060609606852813),(1188,972894631594459269),(1189,131957436063918),(1190,807167736801559851526183862278),(1191,1157562001754161216),(1192,62129319837744),(1193,60480052568134),(1194,977380083239649332),(1195,977386680309416000),(1196,119305065365528),(1197,119305065463832),(1198,977380085454241844),(1199,9076843046387410321519),(1200,1842018978516606982),(1201,119307280056404),(1202,7932847631706153353351),(1203,8523413694878959665321),(1204,67077793480751),(1205,977386682524008512),(1206,1062975421309026473),(1207,12483657775),(1208,101709120864280),(1209,9076843046387410722982),(1210,1040450275608510614),(1211,8389509214),(1212,7382745171),(1213,60479448473670),(1214,1139529467276443853),(1215,37783101318059662709833774),(1216,1139514621653680180),(1217,8389509182),(1218,1153058409979486392),(1219,10268876852),(1220,62129655373872),(1221,106115355779241),(1222,990910679573176468),(1223,56630687973455),(1224,9445818456959310102681),(1225,7382745139),(1226,9445872508951536042172),(1227,3320765255823988736044),(1228,1153058408905760961),(1229,968375086901174407),(1230,14905478154053432549425),(1231,103366442524819),(1232,959370087072440467),(1233,495452589698260999),(1234,77380144655278989490192553),(1235,118210855846020),(1236,7895891064022731325464),(1237,132506520756388),(1238,1013430876867567764),(1239,132503634845865),(1240,8892362091552226476165),(1241,26391030702085),(1242,109407715909714),(1243,9445872497403912134830),(1244,62129319952446),(1245,1139529467276443796),(1246,121510666346702),(1247,14832804046),(1248,101715093651496),(1249,1841985443277717510),(1250,105015844151461),(1251,1153060609002676412),(1252,12013584516),(1253,1071984270166769830),(1254,1071984270166769833),(1255,139100570427540),(1256,855785096015585430),(1257,139102516609205),(1258,139103322218702),(1259,10805780576),(1260,77380587498685011130130452),(1261,76473450290566917828976800),(1262,6510305342),(1263,116010826121366),(1264,6308741171),(1265,84122639843460),(1266,139103053660364),(1267,46733808001044),(1268,3726683693039764267029),(1269,131407076188334),(1270,77380144857964063808397509),(1271,8560158544446727987336),(1272,77380587593332631719485609),(1273,51682885484566),(1274,84122774044758),(1275,968375086901149846),(1276,436896998113861639),(1277,8892199939422498898056),(1278,270245118056177705),(1279,454896551270359060),(1280,118761551667348),(1281,10268876934),(1282,7932820611758193541265),(1283,8389361724),(1284,8389492796),(1285,138555311251642),(1286,8560081976655522889765),(1287,136901613223960),(1288,454896551270432809),(1289,972878685320454277),(1290,1044961022799683748),(1291,9076816018191502762162),(1292,53332153090118),(1293,45633759518740),(1294,201766424133708),(1295,33854018585810625662386222),(1296,20272998818164663982607026057019662368),(1297,3320765255821304053764),(1298,2140029502323630850052),(1299,76171182117838041390874820),(1300,968380035508904086),(1301,454892702644117542),(1302,1153060609002799278),(1303,3689754181594427990020),(1304,68726255132717),(1305,101167217803412),(1306,1139538264443338957),(1307,9335160511064274591891),(1308,16980353230),(1309,463926291520200745),(1310,2140056527769685770244),(1311,12147925126),(1312,140754200354997),(1313,53332153114694),(1314,8560262142083107790981),(1315,139100570427539),(1316,16845889630),(1317,486444289120182308),(1318,139100570427525),(1319,9335160511064878760114),(1320,344405803003163919124917004526008591196180),(1321,68725651243059),(1322,486444289657053225),(1323,1153054008711512224),(1324,5192923327529889708908190853595304),(1325,633901471333153050184327495884),(1326,4612122903328927907865),(1327,563017031214440493),(1328,4612194960922965778464),(1329,508960090515308561),(1330,67626139820052),(1331,414377898519330836),(1332,563003285440184340),(1333,9445602263833815408807),(1334,633901471333153050184327233708),(1335,436871705521209361),(1336,14362091615),(1337,9076816018191838306482),(1338,10805780544),(1339,36876370028337545041420332),(1340,83015275585556),(1341,563017029805252677),(1342,103366442524836),(1343,69823804956923239918264470),(1344,1085495069049110703),(1345,7969822190145161461892),(1346,414377898519330841),(1347,4538191810746502094868),(1348,4612100396326712680473),(1349,563009333223923732),(1350,16980353108),(1351,106115557138606),(1352,1130506872711053460),(1353,633901773527669423098173849748),(1354,4685516423421370369342533829730324),(1355,136901815607429),(1356,828761849185280148),(1357,382835108740366361),(1358,12953329760),(1359,136901815607460),(1360,140754200363189),(1361,62129655259183),(1362,4612122915425703338009),(1363,74356280566222827522080855),(1364,563017031214735452),(1365,68727060865116),(1366,288265014660677676),(1367,508942496047562769),(1368,436884899660742676),(1369,1126004373065261210),(1370,68727060881470),(1371,53332488675360),(1372,121502545141792),(1373,1121513967375269952),(1374,1153058410315186389),(1375,114905475432480),(1376,1121531562716471480),(1377,8560320698775009263749),(1378,238708374114467845),(1379,563000534983155732),(1380,1031445275444158597),(1381,963862685744357416),(1382,130300517253180),(1383,136904701313177),(1384,136904768659609),(1385,851235859474063401),(1386,1139534415213011077),(1387,136904768684185),(1388,3136216737647807332357),(1389,83018967040070),(1390,292766963879641105),(1391,1121523864994226360),(1392,990910679572062229),(1393,130299712094256),(1394,59380406312996),(1395,1044962122311188646),(1396,136905372737720),(1397,60480052420678),(1398,495452589698629654),(1399,831929559901757939104627564577),(1400,67077793439838),(1401,1139547610023633080),(1402,9187586557925043740856),(1403,1080969476504428712),(1404,12886466733),(1405,1121523316177813670),(1406,12953575596),(1407,117657945956485),(1408,127008694296791),(1409,9076770979995400183955),(1410,118761685827731),(1411,563000535318634528),(1412,563009333827960868),(1413,68726255394893),(1414,141304224555120),(1415,60480052568102),(1416,995413179688255574),(1417,1121531562515169464),(1418,1121531562515243192),(1419,8412562077158187901096),(1420,1107994922089595015),(1421,131957435981998),(1422,4095641104608263618604),(1423,1071984270167023791),(1424,136904701567160),(1425,136904701649080),(1426,1044962122311188649),(1427,62129320009766),(1428,65288783476258500376731781),(1429,62129319985222),(1430,1153027619828400288),(1431,62129655570480),(1432,9076694401757962453124),(1433,9445872500154570481824),(1434,77380144799408473029337248),(1435,9445746394416664912032),(1436,9445746396066469306528),(1437,563017031214735420),(1438,9076870067985174544455),(1439,8523251547149223862359),(1440,12818817118),(1441,1107986675349635095),(1442,9445872497403442348204),(1443,7969822190145161576581),(1444,1121523316177961144),(1445,62128715710511),(1446,1040435979876712623),(1447,633901773749088905377800224956),(1448,1139548159779283132),(1449,9445602263833815285905),(1450,108308674134052),(1451,846777897163235461),(1452,139104060399804),(1453,1080990368634101844),(1454,9076843046387410083975),(1455,103912238432364),(1456,8302021240249378193558),(1457,37782363340203724858834988),(1458,1040432680938946695),(1459,77380587570812985120686244),(1460,8301827554674377605256),(1461,9187505474987661525142),(1462,8449437547608159715461),(1463,1108016912322150575),(1464,1107986675551035542),(1465,9335183005970720981142),(1466,1040435979876737174),(1467,8560329700476370092167),(1468,292763115857453076),(1469,1067421839351357493),(1470,1080943079768596521),(1471,1783487578738401321),(1472,8117414159882596286597),(1473,56631627399206),(1474,9335043396576530505822),(1475,8855301943827497287845),(1476,9076662876560772219028),(1477,9445872497403912102053),(1478,6494006103054195196039),(1479,136901949825159),(1480,9335065929974743187604),(1481,1085495068914893005),(1482,139101174472878),(1483,9076870068535266418886),(1484,8855301925678172479529),(1485,77380587633865579531305157),(1486,77380587633869427754893516),(1487,125355601207437),(1488,633901773527669423100053332116),(1489,633901773527669425848832401556),(1490,9187586560124268249257),(1491,32946549349750620708782124),(1492,250093509938992619872183500836),(1493,1080990366486618164),(1494,508942496181723153),(1495,117110136447109),(1496,3726688205987186515988),(1497,117112149426308),(1498,508929300297359377),(1499,7121271971551084273725),(1500,1139534413736378513),(1501,307042983687456028572718080046),(1502,990909030103941189),(1503,4612194980714644938793),(1504,14295769269),(1505,16040017982),(1506,972895730300665988),(1507,633901773084789919550507647136),(1508,1747442840008957956),(1509,141304224292976),(1510,508942496047636512),(1511,68916889132202542184530068),(1512,9445818463007429730480),(1513,30528771529027799841030148),(1514,508960089911697440),(1515,6308634671),(1516,1080994217999302821),(1517,53332421550112),(1518,382843355748802580),(1519,31131979875570177766735876),(1520,633901773084911518939671339176),(1521,118761685926023),(1522,28413077526199610064093228),(1523,140754200338601),(1524,1837530776884428881),(1525,15053052130835049431118),(1526,7382769755),(1527,15053052131384536842321),(1528,5132043909859618700460803585376401),(1529,508967237811044429),(1530,9261373529272213880982),(1531,106115490029732),(1532,4575067281746565644332),(1533,727939572958922749751106805766),(1534,619039843447665090482360778939),(1535,387322213545590788),(1536,3099287203109908037636),(1537,302086689357514680561196957728),(1538,37480722248671019093557292),(1539,14905478169996619653173),(1540,7382483003),(1541,105559626096665),(1542,37480832969660160073408558),(1543,120960709206197),(1544,68725584339012),(1545,108312969494662),(1546,4575211414528975290444),(1547,4575220423377497473100),(1548,1139540462862188716),(1549,7969930302377627287687),(1550,990910679573217461),(1551,1139529467276443829),(1552,62129320009798),(1553,76472675504756587238244432),(1554,139103724609703),(1555,130299712094288),(1556,1432212305764409390),(1557,238708374114541573),(1558,14905473675745324285998),(1559,127008492937429),(1560,16040018014),(1561,12953329680),(1562,139101174407316),(1563,75264192600716634483335255),(1564,563003285440167968),(1565,68727060865084),(1566,1139547610023649464),(1567,81915763957768),(1568,3542180230654153293840),(1569,4612194980717128228900),(1570,56631425687559),(1571,68725651243067),(1572,67103352950408152362049574),(1573,8781695141205238923414),(1574,103366241058964),(1575,4575080794195117850661),(1576,9335137992514435580052),(1577,130857387729111),(1578,125906699329705),(1579,2089311044680134223620899460161575),(1580,56631627014151),(1581,167679415926828),(1582,33852284393686771224117264),(1583,4132476041012858945552),(1584,127005741097110),(1585,13429788191944442880044),(1586,3099395315889445421062),(1587,106115490029716),(1588,454889953395154949),(1589,1153060609606778989),(1590,2324523968508660645906),(1591,5192893616968946864282996160725188),(1592,127008023158934),(1593,56631627227183),(1594,1040435979876712617),(1595,35737349513248),(1596,382828510462550021),(1597,68726255427661),(1598,14942367147398458343440),(1599,68725651284027),(1600,59380540940324),(1601,139101174407332),(1602,36876037950913222093053996),(1603,463924644199129120),(1604,1459212464192790532),(1605,1121518367436087446),(1606,59380540940356),(1607,1513271053555212304),(1608,55531578957860),(1609,2515249074903823188992562502352900),(1610,81915763957782),(1611,90712930852872),(1612,14966300734),(1613,132504104681649),(1614,67076719501374),(1615,990909030104334517),(1616,12818792542),(1617,8560329700476840444040),(1618,16175022289),(1619,7674638256168252850309),(1620,77380587593330981445533873),(1621,53332488609824),(1622,9187505472788638302376),(1623,1031445275242807444),(1624,9261373541367982907590),(1625,222657614962764),(1626,217709812637772),(1627,441403896880578610),(1628,1121517267924459668),(1629,563003286044188704),(1630,119861197504711),(1631,486444291670548557),(1632,8117526774614909689990),(1633,68726725247067),(1634,1044953874766020741),(1635,70126110225840185393381574),(1636,122060287959175),(1637,7969952822025031950483),(1638,8523395679932774531204),(1639,1468220762757849127),(1640,1643868844672458756),(1641,33853944789819434383802372),(1642,8560081976655523119113),(1643,56631426162767),(1644,292766964148076561),(1645,9076653869361316356265),(1646,4575080795294830805029),(1647,454914145603756037),(1648,563017030878896181),(1649,981902380739747991),(1650,33853944789819433645621292),(1651,68010194880076613185478804),(1652,108099036648620036),(1653,9187564043775398912184),(1654,141304224751712),(1655,9445746397715736682656),(1656,68727060881502),(1657,1139547611433017528),(1658,563012083211083824),(1659,84122438541444),(1660,68726725025851),(1661,118759605141657),(1662,127008090284179),(1663,16980025497),(1664,9335178533710866424028),(1665,9335065929974743072916),(1666,9445872513900143747292),(1667,1139543209829400736),(1668,7969961819876021706900),(1669,74356907728499735010640007),(1670,9076798002144061571225),(1671,1139547611432943809),(1672,7969961822626411495577),(1673,139104395993241),(1674,279794096063107694074792304646),(1675,99517815898244),(1676,7969822190145161560199),(1677,1085497268072390852),(1678,8412674663849263308932),(1679,68915560935102388437680260),(1680,1108018014988288207),(1681,990912328840544404),(1682,1153058409375654072),(1683,1153058409979633848),(1684,9187550532977523703905),(1685,596758434119240263244606505128),(1686,9445854497302611009720),(1687,1121526065091354820),(1688,9482761497897642754240),(1689,9076770979996407218326),(1690,75263749797764388233715860),(1691,1121523316177813639),(1692,77380587534781986662424744),(1693,74357424264358696855126184),(1694,138001461330070),(1695,8191327264456402321558),(1696,1153058409308528824),(1697,62128715882575),(1698,125908847091925),(1699,1121531562716487864),(1700,136904567349432),(1701,1031445275444158674),(1702,1031448024491663570),(1703,557139516457641665558668968084),(1704,1035925232349929606),(1705,9445872506202488479932),(1706,9445818463007429894320),(1707,1031425481885761669),(1708,563003285842878496),(1709,52232909922324),(1710,391859901389250585),(1711,9224493560170953719986),(1712,4612194980714980483113),(1713,508960090515578897),(1714,1153060609606779073),(1715,9445818456959444811991),(1716,120960776315013),(1717,76473450434700800018350225),(1718,62128246104143),(1719,1013430876867518624),(1720,1071984270166999255),(1721,1071984270167023831),(1722,7969714099905612644485),(1723,8523368657784919343254),(1724,1031443076219551892),(1725,70126147096801536703266948),(1726,1153060608667254977),(1727,77380587498735597725876384),(1728,7969862735735947427976),(1729,972870438513459348),(1730,633901772789619450735701172265),(1731,4169464099250867585028),(1732,8560329700476840345736),(1733,14647165178680061501444),(1734,1139548161390158005),(1735,125908376821907),(1736,16711622680),(1737,140754200355032),(1738,9335174021313602404500),(1739,7969952822025636069509),(1740,436884902143926289),(1741,1153058409979633880),(1742,1153058409308528856),(1743,9076798002144061571207),(1744,7969822190145161576583),(1745,1121518367436087431),(1746,1121528813937500375),(1747,9445746396616224137297),(1748,77380144857964063808102545),(1749,139102651064525),(1750,508960090515251217),(1751,1139529467276443801),(1752,8892375597402702774408),(1753,75264709109552351578308743),(1754,76472860125378542650794137),(1755,8302034753247350726816),(1756,77380144848956864553558185),(1757,1031445275444158612),(1758,1031445275242569881),(1759,139104932913377),(1760,990910679572709523),(1761,138554573168781),(1762,76473819464168312550514860),(1763,10847149441632870662150),(1764,3763397025106856566790),(1765,74357129233564152391417988),(1766,508967236401635369),(1767,562985691106394148),(1768,1139547611433148600),(1769,564565946697609663853907591316),(1770,1121517267924459673),(1771,1139543212245655733),(1772,9445872508951535820988),(1773,6936696432327499325573),(1774,1062977070777794597),(1775,77380144848956864486310063),(1776,65289927291495658212761735),(1777,6788910782514165637202),(1778,9076798003793396162710),(1779,131407076245681),(1780,8892375602351109079176),(1781,8560329682881567031432),(1782,972878685320454279),(1783,8302007711854148894868),(1784,238718270792957957),(1785,626467786025566774630070681732),(1786,968378385436033174),(1787,1139543209829204121),(1788,9335174032860353724600),(1789,123160269398222),(1790,563012082606809141),(1791,9335065929974743187652),(1792,1040432680939102358),(1793,7859141737249454194841),(1794,65289927187891973176606855),(1795,123160269275341),(1796,1108010315252285590),(1797,1139527816666587289),(1798,508967237945114662),(1799,16711983257),(1800,1139548160517439581),(1801,1139547611097522392),(1802,9445872497403911585886),(1803,8301863579623441465480),(1804,224308627095628),(1805,98967322140813),(1806,986386184996552851),(1807,609136625549358410577874706514),(1808,436871705521192977),(1809,4612122903329531928601),(1810,34155917801135631725821958),(1811,131957436039345),(1812,1040435979876712614),(1813,47834460635158),(1814,124807321944214),(1815,1837528577726980174),(1816,9335174032859749687509),(1817,71335183677961894102401192),(1818,9076599816268303679582),(1819,8560329672981129912402),(1820,1153060608063275196),(1821,10847149439983603220486),(1822,127008962560169),(1823,103907405889556),(1824,79171347292193),(1825,83569393803297),(1826,16711884896),(1827,108099036849946628),(1828,15101280465),(1829,77380587588826833874436300),(1830,6789122479188201341073),(1831,30831113673399250221842436),(1832,1013431976379072665),(1833,851279296895164548),(1834,563000534513369133),(1835,8214628457660128986473914811645958),(1836,8855513642700488827049),(1837,1121517267790217364),(1838,4612194981816908029993),(1839,9445818460808339382448),(1840,14832083004),(1841,527425932573054203882028343421),(1842,139102516584617),(1843,436900846270357521),(1844,66498779337617297264885796),(1845,130298906689572),(1846,60479448473622),(1847,7121298999747529801873),(1848,16980279383),(1849,184665178586120209),(1850,950360688592978068),(1851,247607655078599311672366743558),(1852,1080956828496298008),(1853,77380587593332633263112276),(1854,125908511531156),(1855,490917101146767368),(1856,121502545199184),(1857,27204004159657838140555282),(1858,131957435982001),(1859,563012082741289047),(1860,68726859505751),(1861,127006948868228),(1862,563003285574426644),(1863,8744801644812892143752),(1864,175378145067084),(1865,1153060609606820033),(1866,136904768684201),(1867,1044961022799421573),(1868,1324114368627269641),(1869,454892702778163205),(1870,2292152471876795013740459003682836),(1871,1044962122512343215),(1872,1139537712271237289),(1873,1130524467044843668),(1874,139105066983577),(1875,9445746396616225054880),(1876,1139516821416091817),(1877,12839492372788973043793),(1878,391830761445163027),(1879,436899747228819481),(1880,9445818456959310536864),(1881,436896998047211552),(1882,30527775292244086690578438),(1883,423386199231766535),(1884,1139529467276443669),(1885,68726725025845),(1886,1040449725516685462),(1887,139102651064468),(1888,1139534415213011092),(1889,62129319993438),(1890,1837521980522930254),(1891,463893304023654407),(1892,140754200363177),(1893,77380587593332631719485585),(1894,8214628457660128986473914811645977),(1895,140754468692149),(1896,140754200436917),(1897,9224480048822248685746),(1898,2990417),(1899,454892702778335252),(1900,140754200232117),(1901,9445746396616224669841),(1902,47833453633555),(1903,247613700556247612757293187076),(1904,140754200232089),(1905,131957436063921),(1906,9445872508950931742893),(1907,9445818456959444811989),(1908,25390246427772384673071110),(1909,423386199231766547),(1910,132506252386497),(1911,1153058409240379416),(1912,1819489986807169056),(1913,508962289807368260),(1914,8117526774614909821076),(1915,67294459451465666638263137759929139225),(1916,19646815654344777204285444),(1917,279794095546562823515847835652),(1918,88859811093664354722439204),(1920,117654254485536),(1921,1139548160517742780),(1922,9445818456959444689056),(1923,53332421533776),(1924,62127776063527),(1925,3984951630216428855321),(1926,1139543212245418148),(1927,563017029805154349),(1928,292766964148019217),(1929,7382720599),(1930,3763487110841554223108),(1931,3505273228957730586668),(1932,1022438075987951764),(1933,53332622811168),(1934,9335174024612069245012),(1935,9335174030110970544343),(1936,68725651284021),(1937,136904567357609),(1938,34156249973156439784472580),(1939,9482747966750479745108),(1940,131956831281231),(1941,139104932995241),(1942,83019436843090),(1943,37480131907821365780660300),(1944,16711876777),(1945,9335092949367242096724),(1946,16711999641),(1948,1121527164602867925),(1949,8412679160296561352741),(1950,8117549280517546090629),(1951,8892402627796626940069),(1952,68723436593188),(1953,1475820599486753849348),(1954,247606143699950350403966746630),(1955,2140029502325107515398),(1956,60478978646078),(1957,16711868585),(1960,60479649800254),(1961,9445602264933595480209),(1962,122060287959187),(1963,6308732987),(1964,8560118009301034123397),(1965,1153060608667254963),(1966,1067474069577007252),(1967,1107985025880760470),(1968,3542193746401240399948),(1969,9445800424966601416864),(1970,8707908163811694452869),(1971,67077793480783),(1973,9445818464106471358633),(1976,990909029164458132),(1977,120960574496901),(1978,1153058409308422328),(1979,130857387729065),(1980,117660562989153),(1981,68725987008574),(1983,3726656680787848798228),(1984,1085497267938148548),(1985,382835107062530056),(1987,2804215876716876439558),(1988,109408991109221),(1989,508967237542346769),(1990,589329282504707858800415850583),(1991,549493036447842323),(1992,121502545084448),(1997,55531914371117),(1998,33551012259561783922475052),(1999,1842007985816510510),(2000,4612122914324849532953),(2001,3579096234046903074820),(2002,37782252628212986168188974),(2003,436884902143983641),(2005,68726725238869),(2006,901257829432690471489281269780),(2008,563003285440045109),(2009,2398315446753254703125),(2011,563012082741321764),(2013,162179173105668),(2014,309518561313305554164793163820),(2015,90713736257556),(2016,4058747620857078947877),(2017,486445391383273513),(2018,14966177854),(2019,564567156877839405092045127845),(2020,34156176249234388490338350),(2021,116004651442196),(2022,549493033964593171),(2023,454892702778204165),(2025,67077122302031),(2027,454899299512557576),(2030,454917444138770437),(2031,463926292795170823),(2032,15101304956),(2033,382843355748802585),(2034,7382507579),(2036,1842007436194955310),(2038,269901456487025046810905485333),(2039,831924723608170158328480210953),(2041,62128782958640),(2042,8302034753247350358161),(2043,283753167957860360),(2044,490945691066671136),(2045,508942496182009897),(2046,68726725271643),(2047,15053106176229332729888),(2048,1842020078028251140),(2049,14646899455855209553926),(2050,68726724976693),(2051,309517654139239919536151314476),(2052,13429788191944442781740),(2053,27203708975711765798461486),(2057,8302034753247149424800),(2059,454899300049502253),(2060,563017031214809165),(2061,222105711403052),(2062,633901773564567414845756317716),(2063,391858250309730311),(2064,139104060448961),(2066,67627347927078),(2067,62129319952422),(2068,4575080794195117850668),(2069,9482743478550726713533),(2070,56631426015279),(2072,7932928706946014584982),(2073,4706083583113257583045430704406660),(2076,391835709247488007),(2077,319781964573900807),(2082,37480242588286357860892692),(2084,2398360480549229871108),(2089,139105066926284),(2093,1157564208629153856),(2094,68725315878991),(2100,33551491978487742350098473),(2101,283753167957860388),(2102,8389255239),(2104,4612176961917619044372),(2105,10847144905045612494854),(2106,68725651497020),(2107,68725584339004),(2108,1432205708694642746),(2110,123709890969806),(2111,15101305038),(2112,12818817134),(2116,9335115471767988977758),(2121,141304224292960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8454a8e311129 0x226c30a81771122 0x2274446888b112e 0x1002469ca5111a6) (w 0x170c70987410c96 0x1c8c0188d3494a3 0x2af42ef8df3046a 0x23d2391c3c9142a)) (q (w 0x5dc52887231d3a 0x5cc30486d90b86 0x34d60b98e9c952b 0x1b642e187231e65) (w 0x234c0bb8a950c12 0x3bfe2578424952b 0x177c3258d351239 0x23dc2e1860b0792))) (q (q (w 0xc46814d3582ee 0xf2450a85151be6 0x24346f9c5c30c16 0x2a540bb88f71a6a) (w 0x1824391490d91a6 0x231c45d87238db2 0x234c2e18177121a 0x236439188cc921b)) (q (w 0x234c2e18177121a 0x22743918890921b 0x5dc46985c3121a 0x1d141818d248e47) (w 0x12c44dd48d391ba 0x1d14452490d81ea 0x5dc4698abd152b 0x1c8e39186d90c2a)))) (q (q (q (w 0x232c468830315e5 0x15ec6be4af3919a 0x35f633a86b09a6b 0x1c8c4594f37972a) (w 0x3d3601884d88e47 0x3d3e1d9828b136d 0x24b47784f6986e6 0x3db63b585890efa)) (q (w 0x3dbe1cf81e705a1 0x3df63708611169d 0x3db27c2c5890ae1 0x4c45bc8069021e) (w 0x22844519039026e 0xa8c79b8b4e9edb 0x1b8445888710c22 0x38842c485a908da))) (q (q (w 0x129c3b78be8969f 0x16a42378f151432 0x1a40878f378b12 0x2d3c81c81370262) (w 0x2adc2a388a50bd2 0x2a325a7c8a11eda 0x3da44414a8d82ee 0x28b414683b29ed3)) (q (w 0x29243954f6d86e6 0x21c42c483731e9e 0x5c40b68c0b151a 0x212c4894a49969e) (w 0x9947784a8d91ae 0x2de43b58f6f0bde 0x43c45288a3169f 0x40e409b813100d2))))) (q (q (q (q (w 0x3acc2d44ef19142 0x43c79b88b09f27 0x40e409b813100d2 0x1ce27cac7490bd2) (w 0x3d5c35c89e120f2 0x5c3fd82d1059e 0xf42378f371cae 0x4c42d38f1b0b52)) (q (w 0x2b2c4628ead026e 0xe2c3a48f95116e 0x29242f484db1de2 0xb447ab8e249de3) (w 0x389415682ce9f2b 0x25342538be89c4b 0x3d5c434494d8b4a 0x318c34a84f116fe))) (q (q (w 0x203c429894d0b46 0x1d8c3af876f0eca 0xaac17a44f18b12 0x13ac6c38e6c8b47) (w 0x65c278494d8b12 0x4b47ca8191032a 0x13c62c48707021e 0x13ac73680691e49)) (q (w 0x29c4278813309ce 0x1d2481c88a31162 0x29242f484db1816 0x3e72278c8a11de2) (w 0x39b4253892f08a6 0x1df478d84e709d6 0x7642d14a498b12 0xdc45ca82cd15fa)))) (q (q (q (w 0x42222d1c6e10686 0x1da25bfc6310d06 0x278484487e90496 0x18c431b8f5706ae) (w 0x65c42582d1059e 0x13c444447e98e0e 0x302e5a788dc89e3 0x194c32c827b1519)) (q (w 0xbc41be8a7f073a 0x1b34367863105de 0x1b8471c872b0e5e 0x15ec4528f6f0686) (w 0xc740bb80691816 0x4dc088810f021a 0x416a605c8a10dca 0x3bec4584b4f969e))) (q (q (w 0x2d3e5a788a516f2 0x318e0cb8df311c5 0x4440878069169d 0xe725a7cc0b026e) (w 0x267680d8399133a 0x1c8c2788b4f1141 0x2a325a7c1311146 0x194c32c846d0eea)) (q (w 0xbc42c08a7f0b6e 0x18c436686cf0ae2 0x1b846a98e390e56 0x309417845718ada) (w 0x15c41a182cd0556 0x2294370816d1156 0x15c6372831d114e 0x2be415d896f0399)))))) (q (q (q (q (q (w 0x1d8c17582f10f7e 0x7bc0f681950382 0x22ac3a388b104f6 0x1b84372831d0bd2) (w 0x1dd60ca9072839b 0x416c4738c631c49 0x15c445381cd11c2 0x5dc2f4903909e2)) (q (w 0x4345a7812d021e 0x3b6a096c8a30e46 0x393c27441cd8a2a 0x15c635f82af066a) (w 0x1c8e048810702d5 0xb3c0cb8df31159 0x13c473888ab0ae2 0x4b409980692072))) (q (q (w 0x4b645088a30bd2 0x25be2e1860b1429 0x1cac4db81d91a79 0x13c445549b78766) (w 0x26de2d189b689e3 0x18c432c884b1159 0xe145ca82191aa6 0x15b408689b7070e)) (q (w 0x37cc43f49b78e96 0x15c41678197039a 0x26dc099806b00d2 0x40e43a5856d0bd2) (w 0x21c22b8c8a11146 0x62c09b88a100d6 0x39c4278857102da 0x764413412d825a)))) (q (q (q (w 0x4b609688888317 0xc1c0b98a790735 0x23dc47788dd1e56 0x185c764439b82ee) (w 0x185c1838ac089e3 0xe6c45985718dc2 0x15dc212439b825a 0x389c10149b78aca)) (q (w 0x29fe128821894f3 0x13c25a7c26b1d69 0x25f42124c0b8e86 0x22ca612c6cd0dfe) (w 0x252c2ff4c639816 0x4b4631839a9297 0x318e3a284f08737 0x2bf439482350401))) (q (q (w 0x380417586cf0746 0xe8e15881d505fe 0x4b41cd8c631165 0x20c41c0881e8737) (w 0x1adc253892f059a 0x38dc3be8f1b0d7e 0x237440fc1730b12 0x318e0bb88cd11de)) (q (w 0x318c700c57b1ef9 0x98c66a4e2583aa 0x22aa66ac39f026e 0xb440c78cd502e6) (w 0x38da727c1d51c4f 0x3b6e46588e11436 0xd0c76d8e4f1145 0x1cea712c1d51c4a))))) (q (q (q (q (w 0x34f40868131071e 0x2c943308b1b04ba 0x1cac71c86f30bfe 0x318c0ea86e10af6) (w 0x318e0ea8e2703aa 0x75463183431c4d 0x389e13b901a98c7 0x318e7128c631145)) (q (w 0x17fc5f48e811c71 0x88c330866b0fa6 0x1adc25382cf0e72 0x162471b8f570d7e) (w 0x232c47086e11db6 0x393c1a18eda9c9f 0x7547128c6311ce 0x207e0ea881e98c7))) (q (q (w 0x22aa66acfbf19a9 0x129c510481f903e 0x162478d8e370d6e 0x1a0440f88d102e6) (w 0x2b0a40fc1d50bd2 0x1d72510c5c30362 0xe6c63186e5103e 0x24ec553439b825a)) (q (w 0x1ce41be86611396 0x162471b86b7125e 0xe6c470881f8dc2 0xe221cdc12d03aa) (w 0x1c0469e85ff04ba 0x754370872b1c72 0x119453c4aa78aea 0x24ec1678b25031e)))) (q (q (q (w 0x29e60ea82ab0da6 0x1a1c3428559086d 0x3c5c2c680190026 0x278441e876b0e76) (w 0xb3c4ce826b0d72 0x98c101818f1162 0x29e417a837d073a 0xd2c1a28aa70e8e)) (q (w 0x4440308cd50686 0x4c409b810d021e 0x7542cd81770e0e 0xff42db40138dc2) (w 0xf5c27585810b6a 0x2a9c71c810d164a 0x1a8477145598aea 0xf5c10185b71396))) (q (q (w 0xcd427480610b02 0x22b22dbc6bf0266 0x27c12e8eb51eee 0xdf41998389072e) (w 0x16dc086811105ea 0xb4415586b9031e 0x15d42ac8343059a 0x3c5a2acc6e103aa)) (q (w 0xa5c2ea85d30862 0x1ae435e82c313c2 0x3d247898bea8b6f 0x1d943e6866b1546) (w 0xd142db8e9b2002 0x16de088810f03c6 0x4442db8b4f072d 0x2ec365894a8b6f))))))) (q (q (q (q (q (q (w 0x80c11a82330e5a 0x2ee14981d50dc2 0x29e45ae8081001d 0xa4e37086d3057a) (w 0x59a350ce591eed 0x306419c865b088a 0x6fc10182510712 0x2832101caf90e46)) (q (w 0xd0c1b382d104a2 0x16dc09980610406 0x229c1be86a1115a 0x80e45881d502ee) (w 0x10f409280530165 0x7ec32d80cf02b2 0x86460c87010682 0x1b840ea82f50176))) (q (q (w 0x2ee14390328167 0xbd457f80b30426 0x2172059c6e103aa 0x97c74f849702b6) (w 0x38f47bb80ab00b6 0xdec05d83668157 0x4cc03080ab0166 0x80c17a810d15fe)) (q (w 0x1d1c14988a710e2 0x4c0b6816f0ab2 0x1b840ea857509b6 0x3c52009c8a302ee) (w 0x4c45240ab8082 0x3ad2009c39b025a 0xe3c75a40b38bde 0x389c1cf40bb8702)))) (q (q (q (w 0x186400941258732 0x168c1d14013825a 0xac40b68131021a 0x56e3a588a302b3) (w 0x1841498b430265 0x5643a483a5040e 0x56617f81d50dc2 0x7540ac881f11a1)) (q (w 0x4b4009861902b6 0x4b600c85d48027 0x2674092820b0bdd 0x395a0adc76b02b3) (w 0x80e2c4815908de 0xb32009c0131111 0x1b4c7144287855a 0xf5c330837d0c0a))) (q (q (w 0x139c2758e6d125e 0x2cf427242938dc2 0xd0639f892f0cc2 0xdee6a686cd1ac9) (w 0xd2c168821d073d 0xe8e30a8ac08737 0x156636c86151579 0x14545d145a38e8a)) (q (w 0x1c8e28a8dba8b6f 0x15b4773856d0b6e 0x252e2c0801301ae 0x3c624cec57b1741) (w 0x28b454086d11dea 0x15ec370861303a2 0x252e4a588aa83a3 0x1b3c3798c311f19))))) (q (q (q (q (w 0x272e3798ca10d96 0x25ea2dbc0d70b6d 0x38f47bb83d70cc2 0x15b43668d4c92f7) (w 0x186424f8e1e941b 0x2e7422084d71e32 0x25ec53cc57b0e4e 0x1b840ea89cb03a2)) (q (w 0x7464a5801301ae 0x35aa4a5c1971495 0x434149497b8306 0x2a9e1e784249497) (w 0x28b22dbcdf30b6d 0x2a045164b3d83b2 0x145430889bb0da2 0x16dc2b6801301ae))) (q (q (w 0x229c0e888ab0026 0x3bdc0ac41d182ee 0x207c3068a788b6f 0x162437081d51396) (w 0x184c0ea881e945b 0x4c06b8a2d14f3 0x3c6c2db4a2d83a2 0x22c42dbc58902e6)) (q (w 0x17a40b98eaf0b52 0x16a25a1c8a50b12 0x5cc2c48eaf0b6e 0x22940b983988b6f) (w 0x2cfc395837d0686 0x15ec2c48b3d1396 0x744516831d1686 0x56a0e8c177114e)))) (q (q (q (w 0x36406f81110252 0xfb43688b2482b7 0x145430c885d1376 0x7443ae80d7145b) (w 0x2b6c4ef4b3f8026 0x17a401c81db1e2a 0x35c42e4adb893e 0x10942248ada9687)) (q (w 0x2e441e184af1686 0x37c06b851509b2 0x4c3ae857501b2 0x39c459f81d1063a) (w 0x2b6c3a388aa95b7 0x114c0554adb83a2 0x37c09584eb1cda 0x1d72055c58901b2))) (q (q (w 0x22b253cc59b14f2 0x2284318864b14aa 0x4447c288030e5a 0x5cc7578135021a) (w 0xd9c2f480ab01b2 0x207c0ec857b114a 0x1ea409a48038c22 0x114e2758e6d08a6)) (q (w 0x29e42cd88030eb9 0x2b6c53c831d114e 0x746009817703a2 0x2e8a3d4ca9d0561) (w 0x241a401c5151be6 0x135c65783b914aa 0x34d439586310d9a 0x200c45f83730af6)))))) (q (q (q (q (q (w 0x74400980d70f52 0x1ea41b98e008f53 0xfe42fe47a983a2 0x4440948f369007) (w 0x200a53cc0d901be 0x26ec39c8661080a 0x1cac36686f309ae 0x1b841b9857b1c72)) (q (w 0x7443d4858901ae 0x1ea60bb88a70026 0x3d740178afd1e9d 0x1ea2017c37302d6) (w 0x1cb2401c1d12126 0x32bc0fd84051962 0x19840b684d71376 0x39b409a849f07ae))) (q (q (w 0x29e405584e709d6 0x15ec2c480d70bd2 0xdcc3a486e11162 0x101624f84e68157) (w 0x5dc40180ab114d 0x2ae0e887a90026 0x228a0e8c11104cd 0xbc75140ab8156)) (q (w 0x1d2c0c290210e56 0x272a017c57b06e6 0x35c017426783b2 0x139c24f8e5a805f) (w 0x15c62b880aa8f53 0x200e486885109b1 0x23ba428c51b1c25 0x15c460581d5103e)))) (q (q (q (w 0x15c6055861702ee 0x1d0c28b8d9d1745 0x2cfe7d981ee95b7 0x13a400780391e29) (w 0x243426c849f0796 0x17a42c7851b1376 0x35c06f80d90af6 0x1ea606b857b0f52)) (q (w 0x23843d4815b0025 0x4c06b8adb1216 0x1ea605588510156 0x36406f817308a5) (w 0x15ec40144538b12 0x185428d881f03b6 0xfb442a480381ae 0x146c209841509a6))) (q (q (w 0x2d7400748518c2a 0x136401586d10962 0x185428d885109a6 0x200c00948518db2) (w 0x2ac2d187a90156 0x1ea60bb8f1c8b47 0x17a43d4815b08a5 0x56e0bb88f51176)) (q (w 0x3cca229c61511a5 0xd9c73d47a982ee 0x1d040bb881f03b2 0x56c3d480ab0c1e) (w 0x1b940bb85a308a6 0x56e2b880130156 0x114e28b8e1315b5 0xf0c69484610849))))) (q (q (q (q (w 0x185442886d1095e 0x1b944aa89bb09b2 0x23342bd845311a2 0x2ac00980d702ee) (w 0xdfc49640ab82b6 0x139a0adc39f0732 0x15c62c68453894e 0x3a63af878b01d1)) (q (w 0x25322d1c0ab1111 0x12a4273478b9c8e 0x168a074c0e91c8e 0x9fc43947a981fa) (w 0x3dcc007480384f6 0x217242ac11b10a3 0x15b442a817f0f6e 0x5dc4b18b910962))) (q (q (w 0x17a3dbc7a90b46 0x36ec4ce405f88d6 0x258c3db875d0af6 0x168c0bb838b0f52) (w 0xfc402f86048f6f 0x76c03a83c3084a 0x340c2b688510dc2 0x2e4425784b10da2)) (q (w 0x36d4452405f8a32 0x17c08684e70b02 0x14643d48b91093e 0x17e3db85a30ada) (w 0xf0e0788101001d 0x264202fc05f1155 0x17c0bf87470ada 0x18c44a5405f8b46)))) (q (q (q (w 0x1ea66828727120e 0x213c3dbc0d71779 0x65c2e9485193b2 0x213c57082d091a7) (w 0x1f4c386494d832e 0x25560be8df68e1b 0x22aa02fc05f1155 0x5dc453805f1b7e)) (q (w 0x3f42bd8a9280bf 0x1cac0c589ca92c7 0x1e2a0c5c5890af6 0x7a415789b3007e) (w 0x9ec16582d103de 0xb441578c648f17 0x159425784d09323 0x6e00d81a2933b))) (q (q (w 0x29524e5c6071a55 0x1aec73447b78f6e 0xc2c1d74a93893e 0x1afc50c430b853e) (w 0x2b863138abc95b7 0x2a9a5a1c23d18b9 0x190e68286430dfe 0x1ea25a7cfc31211)) (q (w 0x29523d4c8510d9a 0x18c426b8ba18772 0x1cac3978bbd8d9a 0x276406b87a90686) (w 0x2fae1c38f6c8f53 0x1b3435e8e6b1a01 0x65c2b688511422 0x354c5de872a9817)))))))) (q (q (q (q (q (q (q (w 0x276406b8c0b0686 0x1b342684bbd8ada 0x135c06b901c9817 0x2e440b68c949833) (w 0x30c62b685151d62 0x347468180351c05 0x40c28c82b505f6 0x1c7e5ca871e98bb)) (q (w 0x6ac4d78ddf0431 0x187c32586cb0e02 0xa7c31584bc8357 0x26be2b6871f0426) (w 0x25f20d5c1ab0c85 0x10e42124c638a3a 0x14640c485bb10be 0x61401244398ada))) (q (q (w 0x9648989d901ae 0x9442fc1f511ad 0x3a9a012c56d118a 0xdea64ac5190312) (w 0x11fc2d8437b8ada 0x32c60e08a2a9943 0x10e62b68c950871 0x1bb636e83030dd9)) (q (w 0x38c264ac6cd1bfd 0x25146ca4cd58d86 0x26724a2c5170ada 0x32525cdc6ff1736) (w 0x15b46a9872b0bb6 0x1b344a384248bb7 0x33524a3caa71bfe 0x145c2b6872b0bb6)))) (q (q (q (w 0x32567728b448bb7 0x335636e83031ba1 0x84496901f0ed5 0xb4435f82ad055e) (w 0x34060cb8a11109e 0x1afc68ed0171e8d 0x15ec3d44d2b98b2 0x7d445b4d3d917e)) (q (w 0x36560fa88a29ad7 0xe72468c1f511a1 0x12c467b4db584ca 0x36126ddc4d3027e) (w 0x3c6c2d38c650a8e 0x31945694d8582ee 0x139c80f80bd1b0a 0x151c4ec80d71526))) (q (q (w 0x65c0bb8f1b0b4e 0x14747b98dba95a7 0x5b45f5871e9b0b 0x2fae2c48ad30af6) (w 0x4340948d85111d 0x276406b8a9309ce 0x2fac2bd816d032e 0x232a549c58915a6)) (q (w 0x2a4c6ca4beb83ea 0x241a549c8ad1142 0x2a4c4688a931a7a 0x243442a813e9527) (w 0x147404180fd0af6 0x2b4c0b68e411c86 0x320242ac5891142 0xe7c75a8c0d058e))))) (q (q (q (q (w 0x3a64d980e8858f 0x28f44d9c0691fad 0x21546ca4ad398da 0x234242ac8ad1526) (w 0x215448388bf0f52 0x21563088e5e8f53 0x1ea2549c3811b69 0x34d445c47a98af6)) (q (w 0x1b341e48c18981b 0x187452c4d3d9a0a 0x2654325836d06e2 0x29641bc88ca94b3) (w 0x1ea42bd89951a7a 0x36d613180b894b3 0xe7c23682630d5d 0x12244384dbb8b52))) (q (q (w 0x209c14788708913 0x36ec0ba84890d5e 0x2a9c2c487390cc2 0x1bcc366864b1832) (w 0x26541a18d050dfe 0x22344ae8dae851f 0x1ce43308dbb02e6 0x341437986cd0c96)) (q (w 0xa3c2c489950686 0x29642bd81f502ee 0x34f43d4428f8f52 0xa3e2bd828f11a2) (w 0x238a244c3731171 0xd0c4a587a986e6 0x7bc74c81e8904f 0x1224413898091a3)))) (q (q (q (w 0x318c2d144898c62 0x109457888c3104f 0x21443d4494b918a 0x209c5d547a98686) (w 0x1ce44a587a9084a 0x1b3437986ff0b12 0xa3c1bc84890e4e 0x1ea469a88ca8913)) (q (w 0x2e7439086cd181a 0xa3c2448379083e 0x8480f8ce88913 0x1afc15783350252) (w 0x213c0cb8a1105a2 0x12262bd84888e43 0x258a0c3c1871e9d 0x61c4398a6302da))) (q (q (w 0x7d42d147a9918a 0xdf446187a9104f 0x1cac379873d15e2 0x15ec26d8acb118a) (w 0x1edc4ec47a99172 0x21fc0c385a28f6f 0x244c5788a631222 0x214639586f30b12)) (q (w 0x298c2d1818710e9 0x21443db88d71756 0x1ce4366872f0c62 0x1bcc2c4873d06fa) (w 0x2bc448841878e56 0x4c5d587b7151a 0x135c26880d70276 0x1fcc7b1865b087e)))))) (q (q (q (q (q (w 0x1ce41be818702da 0x1cbc31885890e7a 0x7d439586f30d9a 0x15ec14784890f52) (w 0x1b343db8bea8277 0x238c397872b0c62 0x12243d4813b0af6 0x26d4206413b851e)) (q (w 0x318c28e8083093e 0x244c68088d6830f 0x3c4c40b443f84f6 0xe7c09286870913) (w 0x23140fa843e824b 0x16a478d8eb3024a 0x22b2092c589073e 0x10fe2c48d950e42))) (q (q (w 0x4ec1a188a1024a 0x129c4fc465b851e 0x292480d89971cae 0x3e340ec82190436) (w 0x2bc41be86611186 0x1bcc380873d0e72 0x1cac71c8aa30d9e 0x3c6c2a38b7f1d66)) (q (w 0x1a1e3be85a70b52 0x5b40b989631115 0x136c4628acb0d0e 0x244c3db885e8d0f) (w 0x2fe43e28bfa8d9f 0x139c02382031cae 0x2bc479784a71432 0x1bcc39e838d0d9e)))) (q (q (q (w 0x1cbc39586310d9a 0x16a478d85471d66 0x1c1c0928a930b4e 0x16243be868702ee) (w 0x1cf41c7843e824b 0x15ec2c4872b0de6 0x4ec32d8687024a 0x35c1684125851e)) (q (w 0x80e1bc89808277 0x10fe4dc8c2915e1 0x378a32dc6f318d5 0x2292343caf10d6e) (w 0x127c79646cf86e6 0x147400988c28f53 0x32bc2688af101ae 0x151c39586cd0de6))) (q (q (w 0x16241e482c10b4e 0x1342009c8c51ad6 0x1b343dbc3c90a3a 0x169c2a387c58e56) (w 0x38846198f688fe7 0x1b3457e8caf01ae 0x151c397872b0cb2 0x1fcc44d85890b4e)) (q (w 0x49436780130b12 0x209c4574013851e 0x1cac3798af10f8a 0x49400985a70a8e) (w 0x226a009c6cf0b12 0x35fa3e2c8d71c16 0x1fce0b683010af6 0x2202413cc0b0e55))))) (q (q (q (q (w 0x22641be81711e9e 0x1cac3798af10e7a 0x1ff421f485182da 0x15ec42847fd97d2) (w 0x1fcc0fa85890b46 0x4c367828f1162 0x86413388e48027 0x1964379870115e2)) (q (w 0x15ec2c4872f0e56 0xa3c367801311ce 0x3acc63e4013824a 0xe642d48f1b2036) (w 0x16241cf826f04f2 0xa3e14788b084cf 0x3c20683e70849 0x3dcc0418187133a))) (q (q (w 0x11b41e4851d1b1e 0x200c2d385a90a8e 0x20e1a18589073e 0x9dc813837f1e8d) (w 0x198c1cc89a304d6 0x162445b85b7073e 0x20c0fa8bcd1116 0xa3c1a18013024a)) (q (w 0x2cbc80486928107 0x25bc45741878cc6 0x6443e9885b030e 0x171c383878b031e) (w 0x4941c085890efa 0x5cc450827b072e 0x4c1a1828f0106 0x35e2009c1f51146)))) (q (q (q (w 0x8443fc40838a3a 0x198c0c588ae8423 0xa3c2bd85891c2a 0x2cba009c1250026) (w 0x22aa092caf10cb6 0x138473640138026 0x62e3318c211bc6 0x5f40fd8ea51249)) (q (w 0xa3e1b9857b01fa 0x7ec5cf8a911249 0x274c08483ab02d6 0x1e2e6158c8e8cb7) (w 0x5cc2f7882b0ed6 0x139c08789dd0702 0x324460a47f3894e 0x4c3a488a49007))) (q (q (w 0x1ea46c248518b36 0x213a3d4c51d09a6 0x213e0cb8a111322 0x4c372828f0eb9) (w 0x400242fc8510b36 0x1a4562487380d2 0x23161ec8952916f 0x4245f8494b8cca)) (q (w 0x16940b88c5e92bb 0x25724b1cc150b4e 0x3ca4462495d8af6 0x220c4ae85a31232) (w 0x226c7c9816d02e2 0x28ec2188c809303 0x168c46b8919032e 0x5b40b8888312ba))))))) (q (q (q (q (q (q (w 0x217c44d88a11e36 0x2eec515495d90a2 0x16fc64085f10d82 0x168c46b8919032e) (w 0x3c4c50c824b1782 0x258c25386fb13ba 0x1c1c44d898112ba 0x2144450885f02ee)) (q (w 0xdcc2bd865a92bb 0x198c5c284f28cb7 0xdcc32d85a31132 0x37c64449638af6) (w 0x13cc46a87e914aa 0x168c2bd837316fe 0x1694400865b02ee 0x5dc3838c150fc6))) (q (q (w 0x214442f895d12c6 0x26062cd80131142 0x9cc37e87691069 0x1a4c39c855d04d2) (w 0x260423786690b4a 0x257445081770e0e 0xdcc53c87e8906b 0x3c4c2d18bab0af6)) (q (w 0x1bec57884a709ce 0x217c4ae89630cb6 0x166c00988a110a2 0x11c0878d868fd3) (w 0x174435d8a1909ce 0x1a2c401842f0332 0x105c23a86350b4a 0x25744b187e9106a)))) (q (q (q (w 0x228442f81770e0e 0x1d74428859b0026 0x21442cd80130dca 0x308c0e287fc8fd3) (w 0x244433190271e26 0x15ec1b9865b0b46 0x217c3f4891311c6 0x166c00988a110a2)) (q (w 0xfc074465b8b12 0x65c7d68a2b03de 0x16940ba8c5e81d3 0x5dc3838c150b4e) (w 0x3a623f4c6810cb6 0x3f5c43381e90f8e 0x1f1e53b86710326 0x7a406281991479))) (q (q (w 0x1f1c2df85f10d82 0x11c1c8838f0e42 0x1c861c084e709ca 0x17bc1c690691cad) (w 0x16a42d3838104ce 0x1f1e67f88a284cf 0x2774789872104ce 0x139c023877d0df6)) (q (w 0x196c3f484a709ca 0x29da3fec6811142 0x200e0c986b50b7e 0x10cc648842f0ba2) (w 0x174440185d6906b 0x20d42d2842d0852 0x1a04450865b0ffa 0x24b407487c68ffb))))) (q (q (q (q (w 0x157441d883d10ae 0x22840bb87070b4a 0x106c20b8681024e 0x3a632d87fd0efa) (w 0x112c22789791431 0x1b943ae87fd01d2 0x196c1c5859b0026 0x2bbc2d240e98b12)) (q (w 0x1df4390444b8b4e 0x169429887390e7a 0x22222aec4a70b52 0x3b3461647fd81d2) (w 0x99c56986c10b7e 0x1df44ee8f131526 0x169c29887fd021e 0x129c27284e7008e))) (q (q (w 0x196c34087e90aba 0x1c8478942679142 0x99c3be86fb13ba 0x228432d87e9094e) (w 0x15767c982678d02 0x15ec0848379179d 0x226433688c48e43 0x5b40b987210b46)) (q (w 0x3a432d82670aba 0x10b42148a5484cf 0x20d439085a5111a 0x105c78d816d02e6) (w 0x3a4450865b04ce 0xe2c3ae85890d02 0x166c00986e50cb6 0x16247c940e9915a)))) (q (q (q (w 0x26e4122843e84cf 0x92c338443fa04e 0x3f426c455d8e72 0x1fa61e4865b8a3a) (w 0x1ea23fec2af0225 0x3a4421f47a981fa 0x200e33189231e26 0x3a43f4c57b0fd1)) (q (w 0x2bc435b8802906b 0x11d461148038b12 0x200e2c486631006 0x20ee2cd8bcb0025) (w 0x200c5e085a3115d 0x15ec41a883b06e6 0x33dc2064803914a 0x1edc24f84e507ae))) (q (q (w 0x16a42a3846d1ee6 0x363c28e83c90b4e 0x30523dbc0e90b12 0x3c6c0bb87071f26) (w 0x4dc168888c9077 0x1cb406b834305ae 0x63c3658f1900c2 0x187478685df081e)) (q (w 0x129c27283d70792 0x169c2a3864b1076 0x1b943ae85a908da 0xe2c074859b0026) (w 0x4e2c488030f6e 0x390a074c3c91ee1 0x4e4018013106a 0x1e4216bc2fb1711)))))) (q (q (q (q (q (w 0x3c4a18ac013062a 0xc5414747918cc6 0x17bc66c8c8e851f 0x1e743b687c91052) (w 0x17ac53b43158f32 0x2f4062839b0d82 0xe0402383150226 0x277478984e709ca)) (q (w 0x1df460a84a70df6 0x3e4c3408127114a 0x2f678d85a70b52 0x2704062c9d31145) (w 0x77c0bb8707017a 0x1ea205ec28f0026 0x2f605e816d0af6 0x3f4089c84d0285))) (q (q (w 0x39e4182851d1ee6 0x14746c1428f824e 0x305425384e7021a 0x16a4147846f01fa) (w 0x1c1c2d385471e36 0x2f605e801302ee 0x434273849f1b5d 0x4c28e8087027e)) (q (w 0x2f605e816d01fa 0x1052147c7491b71 0xf2428e80870c4a 0x2f63f480bc8f3b) (w 0x11b42308f910c85 0x1d2414f828f0d56 0x1b02321c64b0c3e 0x1b4451a46ab89ba)))) (q (q (q (w 0x2f62c480bc8f53 0x1ede06f80d90edd 0x18ac38f89f10979 0x12f63218749053e) (w 0x12f4321c6871135 0x16a42d3846d0a8e 0x162416085a31132 0x4c0ef8971111e)) (q (w 0x27ec3e247e9817a 0x74c175804d0316 0x226462a800f112e 0xdb47548baf01ee) (w 0x162444687dd1d42 0x4c0ef8971111e 0x341c321418b817a 0x1fa42d1816d1132))) (q (q (w 0x223c2c4818b0582 0x2f400981df12e2 0x18941e4840e8317 0xc543fe86c08c87) (w 0x13941c085eb008e 0x14c44ee8f1309ce 0x169c2d48f2f094e 0xc563be8f931e36)) (q (w 0xc540ac86630911 0x168c44c8f1b1f26 0x2f40bb87070582 0x399400943158316) (w 0xc5605e8315111a 0x122635d84dd0be5 0x62c72185890629 0x37c7a1418b817a))))) (q (q (q (q (w 0x139c09881350952 0x324a18ac4eb07b6 0x139c09884a701be 0x1e2a3e2cf1b0b4e) (w 0x1fd43fc87631052 0x43c36082ad0706 0x139412585eb0222 0x14c44ee8f1309ce)) (q (w 0x3c6c7c98f2f094e 0x1c1c0bb85a90b4e 0x3c4c3f245eb8316 0x1e2e21f86630fea) (w 0x16a478d85eb08de 0x11b42a384bc8bd7 0x12f600985a90b4e 0xbfc25e868711ad))) (q (q (w 0x22bc00985eb1196 0x1f1225ec0bd0b46 0x4d427584710082 0x3cba18ac5a9062a) (w 0x17ae35d84a7190e 0x16fc1c082c70d81 0x22b43be89dd0fe6 0x2b140cf812c8f8b)) (q (w 0x3c6c3e285a8825b 0x38223e2c5a70a62 0x177c0fc81f30d8a 0x192c1e486430bce) (w 0x434236862b0f8a 0x3cbc27083d70222 0x3c6c00981df062a 0xf640c585a70b52)))) (q (q (q (w 0x7ce458870702ee 0x7cc797853115e1 0x1c1c2f5892309ca 0x169c2d48f1b02ee) (w 0x19c20f9c4bd1146 0x3cbc4ee8f130702 0x99c2db8ecd10ca 0x169c78d81f311aa)) (q (w 0x5dc38384bd0b52 0x162405e85a30316 0x3aa43a4830a83e7 0x39940f9430b86da) (w 0x276c45841f38026 0x22940b682ff06e6 0x62c0f981730026 0x12f617f8686862b))) (q (q (w 0x1fe402287c30391 0x10fc8138e6d17ae 0x1d742bd8663024a 0x1b9418a8681097a) (w 0x5cc00981df0b36 0x1624457818b03e6 0x4c73280bd0b46 0xf2474584108027)) (q (w 0x288428e80871b1e 0x10943d48c62817b 0x1e744ce841108ba 0x62e1e4851d010e) (w 0x1b1471681f105e9 0x35c71f41f18da6 0x7ce3658f190e5a 0x25bc05e81af0b45))))))))) (q (q (q (q (q (q (q (q (w 0xc563a381f4817b 0x3b9c2c084051861 0x4c45544058ada 0x22b45de88a2897b) (w 0x14c625e87471142 0x192c1e4861d18dd 0x16dc0fa85308b6f 0x12f43a38515092a)) (q (w 0x9cc108453189b6 0x49421f81c50dfa 0x2e8a108d02715e2 0x315a21fc1030a32) (w 0x2a40f745b79fca 0x89c112847b073e 0x35b43f28c05104a 0x3c4c5978dcd085a))) (q (q (w 0x6ea054c66304f6 0x2eb423d402d805a 0x205c3f2901b104a 0x1a3434986370c6a) (w 0x302419486aa8bd7 0x18d462b878b0dfa 0x30845878f130c6e 0x252c2df866309e6)) (q (w 0x20947f781ee8653 0x35b460287e5044a 0x3c4c5978693085a 0x1d2c21c46718cc6) (w 0x1aae26d88e71136 0x136c4718439112d 0x136c21c88888f17 0x223c21f88ca8873)))) (q (q (q (w 0x35c3c589d90872 0x10e628a856d1746 0x3024190884f1195 0x2c3c7898c5718ba) (w 0x18dc31a8fdf1842 0x223c471866309e6 0x5dc35584390e96 0x28ec1dc865a8873)) (q (w 0x244c44d8c5d11ae 0x392420a443f8ada 0x18dc31a85b689e7 0x2cbc6108b0f1e26) (w 0x16de450827b0cc6 0x3f40bf884d1b09 0x10fc2db88971ee6 0x12f42b688a10872))) (q (q (w 0x9447344398a62 0x4946d38692804b 0x138c10841258cc6 0x2c3c09281e50266) (w 0x15b445086631842 0x9428a8ba301ae 0x22b429884bd0872 0x239c19488e2804b)) (q (w 0x228429880250e96 0x1442054025897a 0x14c445841e5882a 0x198c78985ea8423) (w 0x9ec21c80131296 0x2a445080250422 0x4c38380250422 0x1d2c1bd40259142))))) (q (q (q (q (w 0x3f04092421191ce 0x198c16882cd0d7a 0xf2441383430406 0x15b439180d70a2a) (w 0x1d2c45241258422 0x196c44d4125824a 0x4c38380a90792 0x2a6092856d0b8e)) (q (w 0x2a4458827b0ce1 0x12f401285c7024a 0x14c400987071142 0xe8466d4025915e) (w 0x209c36a86c7172a 0x49616089ae8153 0x94092806d1145 0x2294009905b097a))) (q (q (w 0x1efc157876280db 0x40b439a81c90d82 0x2ccc7538e4a824b 0x1d2c28a856d030a) (w 0x1b6452806d097a 0x3c400789d70f3d 0xc140438f730226 0x80e2b680130a32)) (q (w 0x3d1c7e48277165d 0x252c5878f1307b6 0xe041bf86631842 0x9410188888423) (w 0x1ae468e4203897a 0x2c3c4a9873907b6 0x1392194c38106fe 0xdee2f884eb1a56)))) (q (q (q (w 0x78a1d0c0d91d59 0xf6c0928f4701be 0x1cdc58789530912 0x4961c0837f0b7e) (w 0x405c62c810f1449 0x1df44f089f30cde 0x10e64f08fcf0e7e 0xcd425490172091)) (q (w 0x10c4163443f89ce 0x67409485d51902 0x1b0480d85ef0166 0x10fc08784e10ed6) (w 0x1ccc1bd85f707b6 0xe041bf85bf0652 0x4b406f80ba8167 0x5b409680b28177))) (q (q (w 0x1a047738eb10b02 0x25ec43842c78b7e 0x1b0426f81308653 0x2ea437982c30592) (w 0x31cc1a183450e56 0xb0e2df839d0732 0x1634161816f0651 0x15b421c85810b1e)) (q (w 0x1d1c38382c70e8e 0x27445a242c38ada 0x27c4451810d05f2 0x15b4202862b092a) (w 0x3daa163c37d0e8e 0x1cfc1ce866104c6 0x3b9c758858102da 0x15b40ef82c3058e)))))) (q (q (q (q (q (w 0x80c01284bd0e8e 0x13aa161c8ad00da 0x3baa163c11107b6 0x60c7fa43298952) (w 0x2cc16380ba86f7 0x2ce10885bf024a 0x405c2f58c731e8d 0x2c3c60483db0d72)) (q (w 0x22c43318c21127a 0x2cc21c858f0b1a 0x2ce0ef80130e0e 0x2ee0ef82111161) (w 0x3452092ce6511ad 0x30241ed85eb18e6 0x252c6108f13161e 0x2cc05d81250cc6))) (q (q (w 0xb0c45681df0026 0x1b6012806d0406 0x2ce2b681ab0fc1 0x9403686250315) (w 0x2ce3a380b28177 0x9dc3f2863d165d 0x62e0e48f470f7e 0x16d205dc0bb1111)) (q (w 0x14541e48d4d0152 0x1d2c17f86870b02 0x2cc45888a50ada 0x2a6012806d097a) (w 0x61a0d5c2ad1ced 0x1da47a28853071a 0x9d459741878356 0x61c0e4c2770696)))) (q (q (q (w 0x17d435e86b5127a 0x61e33181ab0316 0xb341a983250299 0xc15780d90192) (w 0x9ac3d18aa28193 0x61e0c3814d8416 0x39b41ec84dd0192 0x268c0ef85c715da)) (q (w 0x61a064c6631e26 0x61e3318f1307b2 0x163c101c3810315 0x17cc35a8ec3127a) (w 0x43c0d581870bf2 0x198c4d18f130192 0x171c0ef87071162 0x9403684bd0166))) (q (q (w 0x190a064c0bb0152 0x5bc0848875092e 0x4cc09883d700c2 0x62a0c3c0d715da) (w 0x138c0a690270efa 0x5363318f1307b2 0x24f42c7837f0405 0x17e42f986b51d86)) (q (w 0x3c4c3918187029a 0x32409286631346 0x15b42e381df0e0e 0x9403684bd0166) (w 0x9645780bb0152 0x92036c3851565 0xe5a009c01300be 0x2f6416f405f8702))))) (q (q (q (q (w 0xc5425e40a98e5a 0x2e2c5a240b38026 0x7d42d787208177 0x2ea064c4bd0026) (w 0x110439640bb86f2 0x1b3436a83790152 0x4c2b68b911a06 0x42425e80b30192)) (q (w 0x85c64a40b38026 0x2cc0848a2c8193 0x2ce25e80250026 0x1792092c5dd05bd) (w 0x102a0a6c1b907a6 0x3dc0078e4907da 0x15b428a8ce7133a 0x196400981b9097a))) (q (q (w 0xf2430585df017a 0x9405985c312de 0x249422080a88027 0x307c26c86cd0daa) (w 0x4244e983790dce 0x47c75e40258af6 0x2ce0ba8adc8153 0xbac69f837d1f89)) (q (w 0x61e3259020817b 0x1bb20c5c673172d 0x286c26141ab8ea2 0x80e071813083eb) (w 0x33aa108c6150bf9 0x19fc79f42758606 0x9de109841f091a 0x243c47c886b122d)))) (q (q (q (w 0xc563628a268587 0x1bfc24a8d4d0bd9 0x2402192c4af0ac2 0x10845ce43d3955e) (w 0x15141e943db8dfe 0x1bfc395834302aa 0x16c424a817702da 0x237a1e9c5610b6a)) (q (w 0x5dc2b085b5030a 0x15140aa872a880b 0x16d437f83d3080a 0x309c39743d38ac2) (w 0x198c23685b502aa 0x125424b88831102 0x21ec2a28b010b62 0x15842d8849707a6))) (q (q (w 0xb9c2ff415582ee 0xc9619288a687a7 0x101646e801311bd 0x5542b083250b61) (w 0xc960b7887082ab 0x17417a4439914a 0x1bfc2b08d6480bb 0x18c4810443f8e96)) (q (w 0x122647981971902 0x12f615882f7178d 0x2334579801311b1 0x137e3a58e9289bb) (w 0xdb40da8afd0761 0x23d21d8cc8305ee 0xecc1318ca90ce2 0xac445d85c70e0e))))))) (q (q (q (q (q (q (w 0x2d6c39d837d06e6 0x2834448818711e6 0x1d2c2cd83b10b46 0x23c20c3c4df0de6) (w 0x168c15888bb0912 0x1d2c0c384bd09ba 0x30920c3c59b0716 0x61c2b685151d4e)) (q (w 0x61e0c2874b09be 0x29ac17686c316a1 0x2bf41d78ca9054e 0xad41b6874b036a) (w 0x34e417b8bb91906 0x2f12153c74b05ee 0x2b546d58be3197a 0xac621f84ad0a02))) (q (q (w 0x22f447e802f13b1 0x1d2c2b682b1119e 0x10942ca82b2805f 0x6140b581fb088a) (w 0x276406b83732042 0x23342ba88f10e96 0xa9c01788ed1176 0xb2017c43f030e)) (q (w 0x111c3978b6706e2 0x1d2c24583c50cae 0x7ee2ca8ca0805b 0x14243a5802d084a) (w 0xa9c476843f0aea 0x372a016c02f030e 0x2b544a385951eaa 0x22a437184ad0a02)))) (q (q (q (w 0xbc016874b087e 0x1cea016c1fd030e 0x8cc719402fa04a 0x5dc45441878bc2) (w 0x3314007402d805a 0xf8c6648f5503fb 0xa9e2ca850908fe 0xac6284859519dd)) (q (w 0x1d2c0c28b33084a 0xb60168509087e 0x2ccc2ba8ea70849 0x62421f874b0a46) (w 0x1b4427a402d805a 0x198c13e86928313 0x5562c981548567 0x110a1b8c6c317e9))) (q (q (w 0x165a158c2b106b6 0xd6e27b84fb0a7a 0xec62c586690e7d 0x10fe1a783471e2d) (w 0x4c409b803d17a5 0xd444fe444599be 0x12262a5841c88ff 0x4d401f80410bed)) (q (w 0x4244d6448b98b2 0xaf409080d4897b 0x163c7b044dd896a 0x1c46f44df8b1a) (w 0x1f4c42d864889c3 0x14c623a8bf28a03 0x312a29ec6090bc5 0x84c0ec87ff04ba))))) (q (q (q (q (w 0x14943a68ee08ac3 0x16de1a683968b5f 0xdd438e899f001d 0xbf45c782ed03b2) (w 0x2b722eec6dd056a 0x185c6f545eb82de 0x2dec2f345ed860e 0xb44166818f0d72)) (q (w 0x4c477463d869a 0x1d346cd465782ee 0x320411081e88cb3 0x10cc7b041938326) (w 0x19fe42085908ce3 0x265a355c5731b6d 0x1294261472188a2 0xd5a06ec0dd0e67))) (q (q (w 0x1e2e762874b8fe2 0x17ca3d1cc5b0501 0x330a3d4c5f5199e 0x154454547c38a96) (w 0x1f761be8e228f8b 0x1f860cf8ae51d35 0x33c23f4c2fd0ddd 0x15bc26c47f38b02)) (q (w 0x251c0ae8ea68ff3 0x12f62b784bc8ffb 0x3ada3ffc51509a5 0x155c3b584a70b1a) (w 0x20f406f80e301b2 0x209601f81329007 0x1daa413c581157d 0x19f206dc0db01c2)))) (q (q (q (w 0x20a630085fd04b2 0x1ea241ac0652005 0x289a41dc81b1022 0x18cc42548418c42) (w 0x215e2a38c9e90a3 0x1fe242fc51b09a1 0x164c6cf47f98a32 0x6ec014840e90cb)) (q (w 0x289c2ef8235087a 0x3fcc334897690d7 0x220e08182da90eb 0x1d8a07dc0fb1c2d) (w 0xf94663488d81b2 0x294c50848c58c2a 0x145c4a28ba29197 0xade15b875a919b))) (q (q (w 0x16aa1d1c6d90745 0xfbc0c548cf8aa6 0x235601a8f4c8317 0x1b74181874f1a59) (w 0xa2e145835e91af 0x2cea2dbc27b0b6d 0x119c27b48d98d72 0x8841cf44f788ca)) (q (w 0x170c5734923844e 0x32c0678160925b 0x24f62588cca82c3 0x38124a2c56f0e45) (w 0x164c6f249478602 0x12143a685b092bb 0x14f62e1853c92c7 0x1fe24bcc56709a5)))))) (q (q (q (q (q (w 0x15bc80947f981fa 0x12c407b84d29303 0x143c3138f1e9323 0x87c10e82d0933b) (w 0x134c0158bb2935b 0x15bc3fc8d19028e 0x2842d5402b82fe 0x19545e849af8aa2)) (q (w 0x107c23088c48cab 0x16a2108c2111052 0x2d7c1db48c582e6 0x1bd431984ef04c6) (w 0x26d607c8d7489df 0x2d8a4e0c75109dd 0x3b41b049d18cd2 0x275e12e821893a7))) (q (q (w 0x1f9465a86fb15e1 0x20ea4edc80f1022 0x2b8241dcbd5190e 0x162481349e18e82) (w 0x158458d8c4a93e3 0x124421244ed89da 0x60c2dd4485890a 0x3c143e785b48923)) (q (w 0x164c24247cf966a 0x41f2242c5b50b76 0x2cd43e784850b26 0x8dc4eb4485830a) (w 0x16d619986b30d62 0x12123e7c4510cfd 0x87464044858a12 0xeca10ec637165e)))) (q (q (q (w 0x276c3d449d786be 0x1d44290876693e7 0x2cb41458b528ecf 0x1d442908f748517) (w 0xa345ca8ca893f3 0x35615f80d493fb 0x346a0c5c6df0315 0x3d426b42bf8c9a)) (q (w 0x28363718d0c89af 0x193c68d4a1b8a22 0xf2436888409443 0x1caa512c51b1af2) (w 0x35c4366872d0d2e 0x1d244fe4a2d8da2 0x1b5417484fe93fb 0x182c12c860085d3))) (q (q (w 0x19f436f83e90b86 0x2f6c41d42598cf6 0x20ee20f8e068cf7 0x25e1e38097088d) (w 0xf1e24c862b1b51 0x62a223c2a31ea5 0x157439e418b8c0e 0x1c443aa89768abb)) (q (w 0x1bd44948a070642 0x14cc0618e828eab 0x14ce1f98d768187 0xbc23aac1730ea9) (w 0x28f637182bd0242 0x190e03b83e70c85 0x135e1e484b109ad 0x322a524c107127d))))) (q (q (q (q (w 0x1cea1cacda3072a 0x1d542d34a53a05a 0x265c1a783828eab 0x1cf44bb824b1eae) (w 0x1fee40b87fb0dea 0x32e20b2c35f02c9 0x12b42828033072a 0x295612e867c872b)) (q (w 0x29661e5809318e1 0x29fa446c0df1119 0x11fa116c333045a 0x257a535ca5f0d72) (w 0x257e0f6868d0382 0x247a53bc019077d 0x15bc0e642c38586 0xfb411741cd8306))) (q (q (w 0x34842124a798dc2 0x285e25b8a1694ff 0xb6c1728a550bfd 0x2a2e15a86e117fa) (w 0xad416d82e70ee1 0x2c7c12e82f4951b 0x2a2a12ec6e103b2 0x119419984251726)) (q (w 0x170c3708ae705ea 0x12d425886cd056a 0x2a2e25b80d1019a 0xad419982e505b5) (w 0x110453f865c85cb 0xb4c199c5e30bc2 0x1b845fe8b7506ca 0x12c436682150b86)))) (q (q (q (w 0xb4e25b80d1096a 0xb4c1728a8b0bfd 0xb4e2e186e1019a 0x119458d8b930849) (w 0x1b5c3818ae70bfe 0x1b842e182b505a6 0xb5419942e5842e 0xb9454680cb16ea)) (q (w 0x1c0419b87030676 0x85416986d7067a 0xb4e15a85c30dc2 0x178411b80f305bd) (w 0x170c0ec8219036a 0x2952172c2d3056a 0x86416a85e10c9e 0x32c12e82f505e2))) (q (q (w 0x2b9c23282d3056a 0x1b842e182e50bfe 0x178411b82de85ab 0x28d48294333836a) (w 0xcee5388976866f 0x38ac482433d9156 0xfe42d8833d11f2 0x14fc6608a2707ee)) (q (w 0x1d5c382853b0842 0x48406886d7066e 0x97417b82fd021a 0xccc10c878d16de) (w 0xf5c232866105aa 0xb4c1728ae70bfe 0xad42e186e1001a 0xb4e2e18a7884bb)))))))) (q (q (q (q (q (q (q (w 0x23ba16ac36f114d 0xb4c00742e5800e 0x9762e18e9704ba 0x8be37083f3045d) (w 0x972169c4b3149d 0x108c33e425d8c16 0x15dc39643338e0a 0x2a3c0da8bf6866f)) (q (w 0x46c5b2433d95fa 0xfce0918b6486cb 0x224a1fbc6612101 0x22f225bc89102ee) (w 0x2e6229dc8bb02ee 0x2a9c2ef453f96fa 0x23dc0bb89028aef 0x2c6c10b87048e03))) (q (q (w 0x115c2968a1e8e07 0x1cf439d82430d0a 0x1bd46708433072e 0x27123c6c34d140e) (w 0x1b4426a49c58576 0x1a7404480271a52 0x184420584110932 0xf2451040898a36)) (q (w 0x1a76246841489ab 0x1c6c11f842d132d 0x2c1c63f839f0732 0x1cc619087308e37) (w 0x1c4c19784331439 0x1c5429686f5140e 0x260c49484570dea 0x6e468b82da865f)))) (q (q (q (w 0x18742f04a1d85c2 0x8843894a218c96 0x25da527c34f072e 0x343a52ac9290496) (w 0x15d44bd4a7f8dba 0x176e3a185da92f7 0x7ea4ccc7511331 0x12cc43241fb8a12)) (q (w 0x23363a188cc90cb 0x376219ec3870679 0x1d2438f4a8b8e92 0x2a362b28b9a8e3f) (w 0x251a2dac22d0b69 0x1b0c6e249478236 0x2a9e06c83b49523 0x2632108c6d90421))) (q (q (w 0x14d40074aaf81ea 0xbfc63a4ab3857a 0xf1415f4abf95fa 0x2b1615e8e1c857f) (w 0x1b024f6c9ed14b5 0x16342ae468f8d1e 0x219e70c8867083a 0x14b637b852d0e29)) (q (w 0x1bde47e817711e1 0x2b4e316851b1d29 0x2b562ba837902d5 0x2b7617b8afd05d9) (w 0x23a4270c4e111b9 0x182c1e685e295cb 0x170c305897295cf 0x3d46e049738dbe))))) (q (q (q (q (w 0x186e30d8da495db 0x2da52bc30314ad 0x4c47940b78936 0x2ce42434aef82ee) (w 0x60c2ba84878b76 0x2c1e280868a95e7 0x25da58fcd5b0cfd 0x1072227c44f089a)) (q (w 0x85c1524b2d8fe2 0x4c45d4217842a 0x92c2fc42a59192 0x189c6d245f9848a) (w 0x2c21084b89667 0x18843688d7b1082 0x21062b78d688017 0x353259ac2fd1645))) (q (q (w 0x221a2afc4af0abe 0x262c4b34b3b82e2 0xc1c36982bb1d2a 0x19e42bf81649317) (w 0x295a0b2c41f0846 0x13f40ee46798e9e 0x6543b744fd8bf6 0x295e2b38cae8edf)) (q (w 0x170c4b783c910d5 0x4742888da0968b 0x27de15a89f696a3 0x21ce0988873026d) (w 0x2d4e137834f073d 0x160c20e8be9119d 0x51a467cfff0b0e 0x1d4c2424b5f81fa)))) (q (q (q (w 0x19047cd8a08890b 0x2dd62c48a5496cf 0x15625bfc7e31791 0x185422d45598eb6) (w 0x2e160b98c3888b7 0x3ba4439880b14ed 0x5225c5c1d118ca 0xa450a4b938a8e)) (q (w 0x36725cbc6d11af6 0x248c5044b998eb6 0x52439887149247 0x24ec17a47318dea) (w 0x2e6e28a88409277 0x1c4238dc71b0b55 0x2e7e2a985a5085a 0x35c25a2c60b1689))) (q (q (w 0x8843d141898312 0x326a3d1c68b0d26 0xa7c1b689fd162e 0x2c5e4ca8be093fb) (w 0x29ea5d1ca8f1145 0x10c45c54a7b885e 0x30022e9c5d50ba6 0x845bf445988b2)) (q (w 0x2eae00388f09717 0x14240c44bad8026 0xb5a0c4c6df07d2 0x1a8471442d78d8e) (w 0x296420846a183aa 0x14ce299800e94b3 0x380a3fbc7f715e1 0x228a5d7c2b505f6)))))) (q (q (q (q (q (w 0xc443f64bb386d6 0x149c18c817d1bda 0x2ee6509800e8623 0x5f46f68311022e) (w 0xeda188c5270632 0x1ba218cc36d13fa 0x3a3445a49fd8c42 0x3a5ddc0e302ee)) (q (w 0x25225decd6915da 0x19e44584949820e 0x38c7468a9c8cf3 0x23ec2a88f00978f) (w 0x22d4453816d178e 0xc0c13a8ae90a1e 0x9d633c8cd50c4e 0x9d43a783031309))) (q (q (w 0x3b4213ac3111112 0x9d613a88a30e9e 0x10c466946799162 0x1c3c5d084d8930b) (w 0x15ac4c64ba18a8e 0x26361f3840a8ad7 0x211a222ccab0889 0x3c15e8119096a)) (q (w 0x211e5a89031168e 0x3e3a5a8c2f71145 0x14244204bc7855e 0xbdc4fb4841801e) (w 0x2f2e00388a69793 0x22a214cc2990ca9 0x12145cd86559796 0xee46ee4bcb9162)))) (q (q (q (w 0x13c02682ea979f 0x22c4776865497a3 0x2f664ae842497a7 0x484582895d1979) (w 0x10925f0c6e30a12 0x142409188650886 0x2f8400748658dc6 0x164c6b3486590ca)) (q (w 0x2f2c4328bd297d7 0x14240c28b3690cb 0x15aa59bc4950ea6 0x614782456b8a2a) (w 0x27ee17f89fa9797 0x107c3a985991795 0x22c44328b370842 0x21965e088a28b33))) (q (q (w 0xbdc185836d162d 0xbfc4d2430b8e92 0x282411282d086db 0x249c00749a586a2) (w 0xad44cd8a290242 0x3b543224b1785ee 0x21c223ec42d08fa 0x16ac0b683ad0546)) (q (w 0x524710822708fa 0xd0c63380d7067a 0x228404687150b8e 0x162437a82f71162) (w 0xffc27f43ad8b16 0x3d5425a812113de 0x249c58b800f15fa 0x29c4371899b06d6))))) (q (q (q (q (w 0x18ac2c082b505ee 0x228c3aa88b1075a 0xeb65e088a686d7 0x11f64c888d5001d) (w 0x228c1b585510759 0x2edc503436b916a 0x24dc44443ad9252 0xdae45182b506d6)) (q (w 0x22aa3aac547195d 0xc2a1b5c59906d6 0x1d2461a831902be 0x22c445182f706d6) (w 0xbde65e84fe82bf 0x1aba185ce711151 0x1bcc37f8ca51786 0xe1464d837d0e52))) (q (q (w 0xc663a48afd0ca6 0x299c45081971159 0xc64458436b81c6 0x228218cc387172a) (w 0x22b41c2cc81032e 0x23562a3872f0c62 0x26464458fc3112d 0x2356458874911a9)) (q (w 0xdac453857b0e3d 0xdb40af88d51112 0x22c454587490632 0x3c6c60a48d5915e) (w 0x299e57788fe93df 0x3e1a32bc65711f5 0x3b1c6408e210862 0x3cec449887b1476)))) (q (q (q (w 0x174a577c8bd11fa 0x16fc0cb8171154e 0x2eb4152889110f2 0x195c577801302ee) (w 0x4ca2e9c70714ce 0xc06f8aef822a 0x1e5c40483bf14ee 0x3e6c323885310b2)) (q (w 0x3b1c6408431109e 0x10c62df81971476 0x65c4ec85471509 0x1e5e0718e2110fe) (w 0x213e458895511a9 0x12dc45e879711d9 0xa8c34d8d710cae 0xb042d186110e92))) (q (q (w 0x222c46988968547 0x234c478469b86d6 0xa8c2de869b1176 0xdb454581570766) (w 0x18c42a389550e92 0x1c7c3a4857b0e52 0x2794397406d80da 0x86442a86530532)) (q (w 0x18443a4806d1936 0x348414c842480db 0x1b436586ff1522 0x166442786110dc2) (w 0x22c43a4831902be 0x14c24c80a280db 0x1b4c13086b105ea 0x2a0433a81d910aa))))))) (q (q (q (w 0x22ba029c6110dc2 0xdac45088ad0862 0x55e4c888988147 0x22c43a48319088d) (w 0x55c38380a284c3 0x120433b86af0c62 0x22c414687491472 0x9842e984db0a8e)) (q (w 0xebc180815f0b32 0xdb4036828d00a6 0x22c454587490632 0x32f4581800e8147) (w 0x140c3d2803317c6 0x23c436186cd0dfe 0x35c3d242618e56 0x230c3cb89d911e6))) (q (w 0x2d3c45f4299870a 0x1e5c13042998532 0x174c14c89071182 0x18c43288157088e) (w 0xc0402980a30e5e 0x2a2c036828d075e 0x1d240af859906da 0x29c3191162))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,8120885333),(5,41875732781496597018722297416554807464),(9,139102516093015),(10,11342110805),(13,10773348923201055662093),(18,77682819084269485421142197),(21,8302007727799147896980),(22,16980385985),(23,60480052248614),(25,990910679573217413),(41,1139516821214273648),(44,999917878961823879),(46,9076694405056497369223),(47,35738154827823),(60,65288783476248604302254213),(65,1031441426750316692),(68,349851650304726253107701333222988580962401),(70,8412530502476195242009),(71,1107989973883478039),(73,14429642884),(75,1062970472298815621),(78,5476443726140886613743508215889926),(79,8187682863),(80,68725181653069),(82,828744802392399966),(84,127008023134361),(85,9335092931777203462169),(89,436884902009708561),(91,72846082454832482526281868),(93,9445872497403442348197),(94,7969961814928622010478),(95,33853944789827131569438764),(96,136904567431352),(97,28715161434176124608938005),(98,139102516609076),(100,9445872508950931792053),(106,7748474768760792842387),(109,1824004580007124998),(110,50583239565331),(115,16711950505),(116,1031445275242340500),(117,4501496501875354517541),(125,8301863595016805597320),(127,125906229338245),(137,7969822186296535220356),(140,127008022667411),(146,71637304308265030409142420),(150,3726683684792017559557),(157,81917643235364),(164,8389492828),(166,8707894651364685815941),(170,9445872500154771898583),(172,1819516376227160096),(173,1819489987612450848),(175,106110993170484),(176,846764701010518156),(177,8117549265121833009292),(178,41875529935116128563797190518393487508),(187,16979255381),(195,71335183677961894102368397),(196,8781695141207990845655),(197,1085494519158989007),(201,463926289976598566),(208,74357793388417197140197542),(213,136904298922177),(217,101167217877125),(225,92914571714612),(228,4169428067157662908461),(230,140752589594769),(232,391835709717291015),(235,1040432680804884615),(240,463926292661289037),(241,454899300049461268),(242,1044953874766004359),(248,1022421580360491158),(249,626468994877572400713564594212),(250,414377898989232148),(253,1153045214430683343),(254,8560262142083242016902),(257,382835107532316694),(264,5050914272654343878450337447313606),(267,1080969476235993256),(270,62129320009773),(276,136904701190294),(278,12819341489),(279,1044962122311327879),(300,1080995317578129614),(302,15504023733),(307,53332153065504),(312,1139536064882180192),(314,136905372475504),(315,8892375605099149762725),(321,68723839295520),(323,32989308690452),(325,1153027619828269201),(327,76473450484245892672528553),(329,8523224515651023069206),(331,67077793103919),(333,508967235126427693),(336,436884899660726280),(338,6198664521646495924264),(339,127558450077903),(344,9445746393866840514580),(345,508963388110741521),(347,5213173547064266558391782328311956),(351,132506655170765),(353,76167344708617620161298516),(355,463922444504342535),(361,9335160511064878801074),(362,16644735063),(363,7785390789749957116052),(364,31133160660864922755940356),(370,1008922872884494423),(372,9076798001593164652711),(373,104465954029718),(377,1107989974287294614),(379,74357129242571351646634134),(389,16980295892),(390,7121289988698641997972),(391,9187347846801680384148),(392,16711688345),(394,76171440408285519812329668),(401,1819522976518250549),(402,79169199546393),(403,33853944789827131770781740),(404,51682885181459),(407,4612190477665109000252),(409,9298289548613519884462),(410,51682885394454),(411,9335178530960543686844),(413,117656133681249),(414,125907034955957),(415,563017031214342189),(416,74357461319966529617059902),(425,722987208486467894123423760388),(426,563000534983155748),(428,722987208043732520057752944644),(429,74357203020540446961614998),(430,3468379737510098706453),(431,12953559214),(432,9187491959788853706900),(434,1040432680938971271),(435,16980091054),(439,16643711061),(440,1130522268155822230),(442,12685058222),(445,1013431976714764433),(458,1121518367771648213),(461,292763115857379348),(464,391842306787057683),(465,136904701550776),(466,9482734445509794406566),(470,58337459990946486531375196),(472,62128917176382),(474,29139474219027),(481,117108257235078),(483,1153054011731288209),(489,74357719601440902302081175),(493,9445872508401713119451),(505,1040449723772059783),(507,16040583293),(509,959367887847833774),(512,5192913425520880274340168823373992),(514,9335016377178527531072),(526,224306412503116),(540,105562780213273),(543,37782437136186119910039598),(545,123709488226454),(546,30528956027997583424299028),(549,831929559901816493596499083329),(551,8389271631),(553,51683154124822),(554,4058707082415199346758),(556,25389360857959355314749446),(557,1121523315238371524),(561,9076770979996205965462),(571,563003284902903825),(574,8117540287061851152518),(575,562979093835259945),(578,132506252402881),(579,77379554481080116186448017),(580,15053106167432971141196),(581,3800484196624749502471),(583,139103590523025),(584,9445746396616225063057),(597,14351972260597132320786),(603,1139528367697231896),(606,123709488275637),(618,1085494519158972589),(619,125908847075475),(622,118207835963539),(623,3542202755249963958348),(624,963886881375723584),(630,594281345077893341827520987302),(631,633883637574033570398586331237),(632,140754200354985),(633,8560302679978654859400),(635,1076479072627450006),(638,591805464962388550286618984615),(640,37480722248663321169739820),(643,122060220833945),(655,9187559531922454118424),(660,27203708975707367282163756),(662,68725852823612),(664,508967237811183693),(665,69823436044574056038678660),(666,127008962322565),(669,1139528367697362984),(670,1121523316177797284),(671,1080969473349263401),(673,117661972979867),(674,1139534415481462938),(684,76171514195261264559251648),(686,13503566162689428013134),(687,125909182669013),(688,1044962119492427926),(692,436900846203306001),(693,123709353992340),(696,6107619350),(699,71335183677961896652873934),(716,123708011126896),(721,1139537711398584407),(727,136905372737689),(730,9445818460806795747517),(731,4612194960923569856553),(732,495452588557590569),(736,213861857525859),(740,67074571862063),(749,9335174023513430991036),(750,136904701362357),(757,292766963879583761),(758,1121523312151003272),(759,1819489987679658030),(764,56629546967087),(765,131404995559591),(769,1071984270166909094),(781,1121528813736173783),(798,70126147029208501911461908),(801,8449568166842706763911),(810,14363033721),(811,1139533865389334624),(812,1121528813870391512),(813,120960574849177),(819,34156250045217882449068076),(824,4021822604766240997454),(828,16711688304),(829,279807698139006029709242441760),(831,3542202753600629358668),(835,828724460756123735),(836,1639378441399312433),(839,302088200883787143912926838834),(846,8892375597402568556680),(848,8855477612800938229929),(849,62129655119919),(853,1013431976446238880),(868,1107986675550830740),(871,16980090944),(886,140754200232129),(891,1139536064413335652),(892,9445854485756329459865),(896,1139547059529613432),(897,9298289548613520146631),(900,508960090381033489),(901,722987208043732522256977526788),(902,33854018585804027250196524),(907,68726725247036),(908,2662693),(909,309514329667076999896604573728),(910,846777897163571333),(912,28715308972093318854197292),(913,1031448024491663508),(920,4612100384781706362926),(921,50583239294995),(933,15089995133836673368108),(938,1031441426750275677),(943,213856219611140),(944,1135044007711178816),(945,216055242866692),(946,218254266122244),(947,136904701649089),(948,213858904293420),(949,222652312633348),(950,3318039),(951,15089675365617135403014),(952,7748447747163028619411),(953,563003285574426656),(954,88859811116179601865359365),(955,3252489),(956,3318025),(957,136905372737705),(958,6308765755),(959,3219725),(960,563009333827764284),(961,53332421550148),(962,3186959),(964,3318031),(965,2515258979331090100191407926362156),(966,563006032876912693),(967,8855247886883912065045),(968,62129319927895),(969,140754200355041),(970,1040445326530781329),(973,3252503),(974,1031441426616230041),(975,1013411081966788743),(976,3350807),(977,279807697290302658488111005712),(978,120960709206164),(980,12027772588649064611918),(983,10805780496),(985,3219749),(986,3252517),(987,1842001386330562566),(989,3350821),(990,3186983),(992,3252519),(993,68726725288027),(994,563009333559468052),(995,16979796020),(996,216057927548972),(997,1787960941393371154),(998,217707194990636),(999,3542202753600629342279),(1000,222105241501740),(1001,224854020571180),(1004,3285297),(1006,7047219239441146486809),(1007,30225285519868054475153412),(1008,486444288650149893),(1009,213861052039244),(1010,216060075294796),(1011,220458121805900),(1012,1121531562716496053),(1013,563017030409134125),(1014,7969862722541807911060),(1016,3350845),(1017,122603936030823),(1019,62129319952454),(1020,123709353918617),(1021,4612109406275619094589),(1022,42540427881791579993145869290943520917),(1023,1013430876733325460),(1025,1002760449472315026431040233493),(1026,3252549),(1027,53332488675408),(1028,3318085),(1030,3187015),(1032,3252551),(1033,3318087),(1035,222657145061452),(1036,14647120165776485146642),(1037,217709342736460),(1038,14757800630218742456338),(1039,1044962118283829335),(1040,224307217989731),(1041,563012082606833700),(1042,175654130839355399),(1043,122609573044256),(1044,74357793388417197140459718),(1045,3318097),(1047,222108194734179),(1048,67076719501344),(1049,8388993063),(1050,1787951593732325385),(1051,292756517445337105),(1053,15034212557),(1054,3318109),(1056,1013428127953731718),(1058,3318111),(1059,7969961814928219381910),(1061,486444288650321940),(1062,10268893316),(1064,4612194980714175078420),(1067,959382182505652317),(1070,1139534415078260870),(1071,1121517267790217412),(1073,18135842856281024290144260),(1074,14295769140),(1075,15053047623386191741004),(1076,18135842856281025699545094),(1077,41875550220003123967781196619742249125),(1078,68915560935102388437680265),(1081,15089828488004130512916),(1082,68727060684848),(1089,7859159753297432559769),(1094,1769943792292634630),(1115,238713322386694149),(1122,436900846270685209),(1125,4612140932571314167849),(1126,9335174029560744943764),(1127,15053106176229332672544),(1128,10847144908894574551076),(1131,136905372770497),(1132,563012082606768179),(1133,9076667380160198443158),(1158,139102718173331),(1169,562985691576115232),(1170,1139548160517644476),(1171,846777897163497605),(1172,8389378110),(1173,508958990064410672),(1174,1044962122512515238),(1175,6308913214),(1176,144128933447737351),(1177,10268852361),(1178,382838957635182617),(1179,106115020243097),(1180,563003286044123168),(1181,74357719601440899886006422),(1182,972894630655205523),(1183,117107988676740),(1184,1121523314164293729),(1185,1130524467246309524),(1186,125909182619796),(1187,7969961819876021706887),(1188,118761551708293),(1189,508963389520404559),(1190,66498890031566697129222185),(1191,1157562001754161216),(1192,62129319837744),(1193,60480052568134),(1195,977386680309416000),(1196,119305065365528),(1197,119305065463832),(1198,9076811514592278274198),(1199,4990047236500343860770863308939272),(1200,1842018978516606982),(1201,75264524615086170844102863),(1202,7932847631706153353351),(1203,8523413694878959665321),(1204,67077793480751),(1205,977386682524008512),(1206,1062975421309026473),(1207,127008962683044),(1208,101709120864280),(1209,127008962699430),(1210,1040450275608510614),(1211,8389509214),(1212,986407079945846932),(1213,1139543211977195665),(1214,1139529467276443853),(1215,37783101318059662709833774),(1216,1013431976244936864),(1217,8389509182),(1218,4132561619850535206916),(1219,10268876852),(1220,62129655373872),(1221,9187523510827453145257),(1222,8560262142083846406279),(1223,56630687973455),(1225,7382745139),(1226,9445872508951536042172),(1227,3320765255823988736044),(1228,136904298913985),(1229,968375086901174407),(1230,139104932995287),(1231,103366442524819),(1232,959370087072440467),(1233,495452589698260999),(1234,68723033874452),(1235,118210855846020),(1236,7895891064022731325464),(1237,132506520756388),(1238,29140346839060),(1239,563003285440143392),(1240,8892362091552226476165),(1241,3726535061606871801861),(1242,972865490711134341),(1243,139103053717710),(1244,62129319952446),(1245,1139529467276443796),(1246,121510666346702),(1247,14832804046),(1248,5050877122664404275556220410847333),(1249,1841985443277717510),(1250,105015374389413),(1251,1153060609002676412),(1252,12013584516),(1253,72846488535441619373424808),(1254,1071984270166769833),(1255,139100570427540),(1256,309519166071345247860969291820),(1257,9187491959788853706899),(1258,139103322218702),(1259,9445602264932790157472),(1260,77380587498685011130130452),(1261,12064679587595298652236),(1262,6510305342),(1263,116010826121366),(1264,1139547611433148629),(1265,84122639843460),(1267,46733808001044),(1268,3726683693039764267029),(1269,131407076188334),(1270,633901471333153050184327495877),(1271,307038449662306733038871625760),(1272,508963389251969062),(1273,279807698139006029709242384460),(1274,84122774044758),(1275,968375087102476438),(1276,1121523315909337272),(1277,1085473624411127944),(1278,1153058410315161816),(1279,454896551270359060),(1280,118761551667348),(1281,10268876934),(1282,7932820611758193541265),(1283,8389361724),(1284,8389492796),(1285,138555311251642),(1286,999917878962176153),(1287,136901613223960),(1288,454896551270432809),(1289,972878685320454277),(1290,1044961022799683748),(1291,9076816018189959184531),(1292,53332153090118),(1293,122060220809369),(1294,8449455563656137965702),(1295,33854018585810625662386222),(1296,1139543212245663908),(1297,3320765255821304053764),(1298,76171514195260164309352596),(1299,76171182117838041390874820),(1300,968380035508904086),(1301,454892702644117542),(1302,626470506219363903182596628668),(1303,3689754181594427990020),(1304,68726255132717),(1305,101167217803412),(1306,1139538264443338957),(1307,9335160511064274591891),(1309,463926291520200745),(1310,118209849376915),(1311,12147925126),(1312,140754200354997),(1313,53332153114694),(1314,8560262142083107790981),(1315,139100570427539),(1316,14295408774),(1317,8523224515654848331863),(1318,139100570427525),(1319,563017027993190445),(1320,76473745654668521815572648),(1321,549499634591744047),(1322,8389378095),(1323,1031444725486993556),(1324,70126220906306277253628040),(1325,633901471333153050184327495884),(1326,4612122903328927907865),(1327,563017031214440493),(1328,4612194960922965778464),(1329,508960090515308561),(1330,67626139820052),(1331,1139537163924217958),(1332,563003285440184340),(1333,4612194960922965811241),(1334,633901471333153050184327233708),(1335,436871705521209361),(1336,14362091615),(1337,9076816018191838306482),(1338,10805780544),(1339,1459212463857246217),(1340,127558852821127),(1341,68727664648261),(1342,103366442524836),(1343,139104932790465),(1344,1085495069049110703),(1345,7969822190145161461892),(1346,414377898519330841),(1347,4538191810746502094868),(1348,4612100396326712680473),(1350,77380587557302186171629781),(1351,106115557138606),(1352,9335183037310225408172),(1353,35737282355232),(1354,141304224751680),(1355,136901815607429),(1356,828761849185280148),(1357,382835108740366361),(1358,12953329760),(1359,136901815607460),(1360,140754200363189),(1361,62129655259183),(1362,4612122915425703338009),(1363,29139474259987),(1364,563017031214735452),(1365,68727060865116),(1366,288265014660677676),(1367,990910679573176467),(1368,436884899660742676),(1369,1040457420017836166),(1370,68727060881470),(1371,53332488675360),(1372,121502545141792),(1373,1121513967375269952),(1374,1153058410315186389),(1375,1040437628741451945),(1376,1121531562716471480),(1377,8560320698775009263749),(1378,120406590783635),(1379,563000534983155732),(1380,1031445275444158597),(1381,963862685744357416),(1382,130300517253180),(1383,136904701313177),(1384,136904768659609),(1385,16711852201),(1386,9335065910729732423820),(1387,136904768684185),(1388,3136216737647807332357),(1389,53332152991795),(1390,9076667378510931001510),(1391,1121523864994226360),(1392,1153058410315260117),(1393,130299712094256),(1394,1117010369560707136),(1395,1040457423171911813),(1396,136905372737720),(1397,60480052420678),(1398,120960776315027),(1399,84023517415798392693522438),(1400,67077793439838),(1401,9445872500154570563729),(1402,9187586557925043740856),(1403,1080969476504428712),(1404,12886466733),(1405,1121523316177813670),(1406,12953575596),(1407,117657945956485),(1408,127008694296791),(1410,118761685827731),(1411,2515298598550835377058386100469804),(1412,563009333827960868),(1413,68726255394893),(1414,141304224555120),(1415,60480052568102),(1416,995413179688255574),(1417,1121531562515169464),(1418,1121531562515243192),(1420,1107994922089595015),(1421,131957435981998),(1422,4095641104608263618604),(1423,29017724939481407440912404),(1424,136904701567160),(1425,136904701649080),(1426,1044962122311188649),(1427,62129320009766),(1428,65288783476258500376731781),(1429,62129319985222),(1430,174278633439308),(1431,62129655570480),(1432,9076694401757962453124),(1433,136905372737751),(1434,136904701649077),(1436,9445746396066469306528),(1437,9297807599672186118169),(1438,9445872508951670259879),(1439,19647000139804861551255560),(1440,12818817118),(1441,33852284393686771089858576),(1442,623994323872435739779399057576),(1443,7969822190145161576581),(1444,1121523316177961144),(1445,62128715710511),(1446,1040435979876712623),(1448,12953526324),(1449,562985690569449504),(1450,108308674134052),(1451,846777897163235461),(1452,139104060399804),(1453,1080990368634101844),(1454,9076843046387410083975),(1455,7969952807728964640904),(1456,8302021240249378193558),(1457,37782363340203724858834988),(1458,1040432680938946695),(1459,68726255534125),(1460,8301827554674377605256),(1461,9187505474987661525142),(1462,8449437547608159715461),(1463,1108016912322150575),(1464,1107986675551035542),(1465,9335183005970720981142),(1466,68725987008559),(1467,8560329700476370092167),(1468,292763115857453076),(1469,1067421839351357493),(1470,1080943079768596521),(1471,3320792278522472734724),(1472,8117414159882596286597),(1473,56631627399206),(1474,4612122914325856264217),(1475,8855301943827497287845),(1476,9076662876560772219028),(1477,3320792278522472734741),(1478,6494006103054195196039),(1479,136901949825159),(1480,9335065929974743187604),(1481,14832083052),(1483,574473397090852727759310225545),(1484,623997044287580282018906964160),(1485,15101239429),(1486,77380587633869427754893516),(1487,563017030140936269),(1488,4381527881580363850244113905917993),(1489,106115557081140),(1490,9187586560124268249257),(1491,32946549349750620708782124),(1492,250093509938992619872183500836),(1493,1026937271394009175),(1494,1139536058171293783),(1495,117110136406169),(1496,3726688205987186515988),(1497,12953559092),(1498,508929300297359377),(1500,7969822190145161543814),(1501,436896998315434009),(1502,120960776315014),(1503,4612194980714644938793),(1506,972895730300665988),(1507,549493036447866899),(1508,968380034904801430),(1510,508942496047636512),(1511,1062977070776754213),(1512,104465953792135),(1514,508960089911697440),(1515,6308634671),(1516,74357239914028594380767382),(1517,53332421550112),(1518,382843355748802580),(1519,31131979875570177766735876),(1520,123709488201875),(1521,118761685926023),(1522,28413077526199610064093228),(1523,140754200338601),(1524,1837530776884428881),(1525,9445818456959310586071),(1526,7382769755),(1527,15053052131384536842321),(1532,4575067281746565644332),(1535,387322213545590788),(1537,302086689357514680561196957728),(1538,37480722248671019093557292),(1539,14905478169996619653173),(1540,7382483003),(1543,120960709206197),(1544,68725584339012),(1545,108312969494662),(1546,4575211414528975290444),(1547,4575220423377497473100),(1549,7969930302377627287687),(1550,990910679573217461),(1551,1139529467276443829),(1552,62129320009798),(1559,127008492937429),(1562,139101174407316),(1563,75264192600716634483335255),(1565,68727060865084),(1566,1139547610023649464),(1567,81915763957768),(1568,3542180230654153293840),(1569,4612194980717128228900),(1570,56631425687559),(1571,68725651243067),(1572,67103352950408152362049574),(1574,103366241058964),(1575,4575080794195117850661),(1576,9335137992514435580052),(1577,130857387729111),(1578,125906699329705),(1580,56631627014151),(1583,4132476041012858945552),(1584,127005741097110),(1586,3099395315889445421062),(1588,454889953395154949),(1590,2324523968508660645906),(1592,127008023158934),(1594,1040435979876712617),(1595,35737349513248),(1596,382828510462550021),(1597,68726255427661),(1599,68725651284027),(1600,59380540940324),(1602,36876037950913222093053996),(1603,463924644199129120),(1606,59380540940356),(1608,55531578957860),(1611,90712930852872),(1612,14966300734),(1614,67076719501374),(1617,8560329700476840444040),(1618,16175022289),(1619,7674638256168252850309),(1622,9187505472788638302376),(1623,1031445275242807444),(1624,752156666665238569),(1625,222657614962764),(1626,217709812637772),(1627,441403896880578610),(1628,1121517267924459668),(1629,563003286044188704),(1630,119861197504711),(1631,486444291670548557),(1634,1044953874766020741),(1635,70126110225840185393381574),(1636,122060287959175),(1638,8523395679932774531204),(1640,1643868844672458756),(1643,56631426162767),(1646,4575080795294830805029),(1648,563017030878896181),(1649,981902380739747991),(1650,33853944789819433645621292),(1654,141304224751712),(1656,68727060881502),(1657,1139547611433017528),(1658,563012083211083824),(1660,68726725025851),(1661,118759605141657),(1662,127008090284179),(1668,7969961819876021706900),(1669,74356907728499735010640007),(1672,7969961822626411495577),(1673,139104395993241),(1676,7969822190145161560199),(1677,1085497268072390852),(1679,68915560935102388437680260),(1680,1108018014988288207),(1681,990912328840544404),(1682,1153058409375654072),(1683,1153058409979633848),(1684,9187550532977523703905),(1686,9445854497302611009720),(1687,1121526065091354820),(1688,9482761497897642754240),(1689,9076770979996407218326),(1691,1121523316177813639),(1693,74357424264358696855126184),(1696,1153058409308528824),(1697,62128715882575),(1698,125908847091925),(1699,1121531562716487864),(1700,136904567349432),(1701,1031445275444158674),(1703,557139516457641665558668968084),(1704,1035925232349929606),(1705,9445872506202488479932),(1706,9445818463007429894320),(1707,1031425481885761669),(1708,563003285842878496),(1709,52232909922324),(1710,391859901389250585),(1711,9224493560170953719986),(1712,4612194980714980483113),(1713,508960090515578897),(1716,120960776315013),(1719,1013430876867518624),(1721,1071984270167023831),(1724,1031443076219551892),(1725,70126147096801536703266948),(1726,77380144830941916288123055),(1728,7969862735735947427976),(1732,8560329700476840345736),(1733,14647165178680061501444),(1734,1139548161390158005),(1735,125908376821907),(1736,16711622680),(1737,140754200355032),(1738,140754468642868),(1739,7969952822025636069509),(1740,436884902143926289),(1741,1153058409979633880),(1742,1153058409308528856),(1750,508960090515251217),(1751,1139529467276443801),(1752,8892375597402702774408),(1753,75264709109552351578308743),(1754,7674566190327676338225),(1758,1031445275242569881),(1759,139104932913377),(1761,138554573168781),(1763,10847149441632870662150),(1764,3763397025106856566790),(1766,508967236401635369),(1767,562985691106394148),(1768,1139547611433148600),(1769,564565946697609663853907591316),(1770,1121517267924459673),(1771,1139543212245655733),(1773,6936696432327499325573),(1776,65289927291495658212761735),(1779,131407076245681),(1780,8892375602351109079176),(1783,8302007711854148894868),(1784,238718270792957957),(1786,968378385436033174),(1788,9335174032860353724600),(1789,123160269398222),(1790,563012082606809141),(1798,508967237945114662),(1799,16711983257),(1800,1139548160517439581),(1805,98967322140813),(1808,436871705521192977),(1809,4612122903329531928601),(1812,1040435979876712614),(1814,124807321944214),(1815,1837528577726980174),(1816,9335174032859749687509),(1817,71335183677961894102401192),(1818,9076599816268303679582),(1821,10847149439983603220486),(1822,127008962560169),(1824,79171347292193),(1825,83569393803297),(1826,16711884896),(1828,15101280465),(1830,6789122479188201341073),(1832,1013431976379072665),(1833,851279296895164548),(1834,563000534513369133),(1838,4612194981816908029993),(1840,14832083004),(1841,527425932573054203882028343421),(1843,436900846270357521),(1846,60479448473622),(1847,7121298999747529801873),(1848,16980279383),(1849,184665178586120209),(1850,950360688592978068),(1854,125908511531156),(1855,490917101146767368),(1858,131957435982001),(1859,563012082741289047),(1860,68726859505751),(1862,563003285574426644),(1863,8744801644812892143752),(1866,136904768684201),(1867,1044961022799421573),(1869,454892702778163205),(1870,2292152471876795013740459003682836),(1871,1044962122512343215),(1877,12839492372788973043793),(1878,391830761445163027),(1879,436899747228819481),(1884,1139529467276443669),(1885,68726725025845),(1887,139102651064468),(1888,1139534415213011092),(1890,1837521980522930254),(1891,463893304023654407),(1892,140754200363177),(1893,77380587593332631719485585),(1895,140754468692149),(1897,9224480048822248685746),(1899,454892702778335252),(1900,140754200232117),(1902,47833453633555),(1903,247613700556247612757293187076),(1911,1153058409240379416),(1913,508962289807368260),(1916,19646815654344777204285444),(1918,88859811093664354722439204),(1919,117112150016204),(1921,1139548160517742780),(1923,53332421533776),(1924,62127776063527),(1925,3984951630216428855321),(1926,1139543212245418148),(1927,563017029805154349),(1928,292766964148019217),(1929,7382720599),(1931,3505273228957730586668),(1932,1022438075987951764),(1933,53332622811168),(1936,68725651284021),(1937,136904567357609),(1939,9482747966750479745108),(1944,16711876777),(1946,16711999641),(1948,1121527164602867925),(1949,8412679160296561352741),(1950,8117549280517546090629),(1951,8892402627796626940069),(1952,68723436593188),(1953,1475820599486753849348),(1954,247606143699950350403966746630),(1955,2140029502325107515398),(1957,16711868585),(1960,60479649800254),(1962,122060287959187),(1963,6308732987),(1964,8560118009301034123397),(1965,1153060608667254963),(1967,1107985025880760470),(1968,3542193746401240399948),(1970,8707908163811694452869),(1971,67077793480783),(1977,120960574496901),(1979,130857387729065),(1980,117660562989153),(1981,68725987008574),(1983,3726656680787848798228),(1984,1085497267938148548),(1985,382835107062530056),(1988,109408991109221),(1989,508967237542346769),(1997,55531914371117),(1999,1842007985816510510),(2000,4612122914324849532953),(2001,3579096234046903074820),(2002,37782252628212986168188974),(2003,436884902143983641),(2005,68726725238869),(2008,563003285440045109),(2011,563012082741321764),(2013,162179173105668),(2014,309518561313305554164793163820),(2019,564567156877839405092045127845),(2020,34156176249234388490338350),(2021,116004651442196),(2022,549493033964593171),(2025,67077122302031),(2030,454917444138770437),(2031,463926292795170823),(2032,15101304956),(2033,382843355748802585),(2034,7382507579),(2036,1842007436194955310),(2038,269901456487025046810905485333),(2041,62128782958640),(2043,283753167957860360),(2044,490945691066671136),(2045,508942496182009897),(2046,68726725271643),(2048,1842020078028251140),(2050,68726724976693),(2051,309517654139239919536151314476),(2053,27203708975711765798461486),(2060,563017031214809165),(2061,222105711403052),(2062,633901773564567414845756317716),(2066,67627347927078),(2068,4575080794195117850668),(2069,9482743478550726713533),(2070,56631426015279),(2076,391835709247488007),(2077,319781964573900807),(2082,37480242588286357860892692),(2094,68725315878991),(2101,283753167957860388),(2102,8389255239),(2104,4612176961917619044372),(2106,68725651497020),(2107,68725584339004),(2111,15101305038),(2116,9335115471767988977758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a036cbad11f9 0x154c7de405386e6 0x55e3a7867c8147 0x228c1a68acd1c65) (w 0xa361a2893484c3 0x56e54985ef02b5 0x259a14cc50f19f9 0x170c1838be70d3e)) (q (w 0x228c1558dce8547 0x36ca18cc18f04ba 0x133c0b4436b8db2 0x33e06580cf114e) (w 0x3c06787dd05dd 0x61c01a831906d6 0x1b9c2ef85e11396 0x34a415186d90d2e))) (q (q (w 0x228c7d086090b86 0xa8c20040cf84ba 0x18242e18d2904ba 0xdae50b84248633) (w 0x8641b583cd001d 0x1b6418c864f0c9a 0x170c69486731502 0x18242e18a790c12)) (q (w 0x18c475d4319819e 0x97445183191a5e 0x86432784008633 0x2a0406783190576) (w 0x18242e18d290546 0x182461b40cf84ba 0x143c44943198b86 0x22d4067831906d7)))) (q (q (q (w 0xd341aa40cf9c1e 0x12bc09d84d28633 0x154444885770277 0x228c1a683190a8e) (w 0x170c2f0818f04ba 0xdb61e488ec8633 0x12d46af8a0b09f1 0x8bc0498c13057a)) (q (w 0xc647d08e8906da 0x17847198035042a 0x2b5c6ce86970bbe 0x19cc45a80cf1e46) (w 0x198412e88a30db2 0x33e30485c31a52 0xc6616680d91e89 0x33c1c5859b1731))) (q (q (w 0xdce32e8e3286db 0x8de6e1823702d1 0x17840c3823102d1 0xf142bf8373046e) (w 0x170c069800b019a 0x13c41b6851b0c12 0xe2c2cd80cf0eb6 0x107c1b9400b84ba)) (q (w 0x1c1438182151052 0x97436c800b0dae 0xaf430485c31a52 0x166c067875b09e2) (w 0xfe4513400b8716 0x2c21184211052 0x170c36c8a79001e 0x143c1b680cf0c12))))) (q (q (q (q (w 0x3e8447a400b86da 0x9820b4c89b123e 0x9ec52e41878aa2 0x61c44888bb046f) (w 0x2b9c0b488b5036e 0x2c293851b0a6a 0x18242e180cf06da 0x3622005c25d1146)) (q (w 0x182445480cf8a1e 0x168c1e68ae70052 0x5a612e85c30016 0xa6412e85a31151) (w 0x29e40058169001e 0x13b2005c5c30c12 0xb9c27b41698bf6 0x61e6a4897304b2))) (q (q (w 0x357a005ce0f0015 0x8bc60982bd096a 0x3c8a130c6090b86 0xb9c27d42998546) (w 0x35244b983e90966 0x237a151c6d90a1e 0x23ac21282a31d12 0x19cc14c8a51057e)) (q (w 0x34a4330825d11ae 0xa8e00586090b86 0x49c2d1859b0ab1 0x2a9446e42bf84ba) (w 0x49c2d188eb057e 0x1d6a15fc25d1146 0x2b444538d4102ee 0x182415f888f0612)))) (q (q (q (w 0x144c56b42bf8b36 0xafc28788de86db 0x237c2e18d29030e 0x2c30482a3057e) (w 0x61e18183a28017 0x2a6c45d8a6f10f1 0x14f41ff818f016a 0x434220843d1b86)) (q (w 0x38cc1b98afb0556 0x76412f8b6f0ac2 0x2d2436c82131d3e 0x228c1818d410e8a) (w 0x170c694818704ba 0xe9c0b240b58c12 0x34c066c0cd05de 0x3c15e86d701a2))) (q (q (w 0x1d142cd86d9079a 0x170c69483031a82 0x289c10a83330c12 0x2c6c20f8d3706e6) (w 0x9740c380b502ae 0xa8c30485c31a52 0x2c1818d410e8a 0x18244c586a0816b)) (q (w 0xdb444440d18606 0x150c06640d38c12 0x1b5c06984b919c6 0x108c1b982150666) (w 0x1b645b78157083e 0x3440c3859b04ba 0x35043a285c31a52 0x21aa066c6090606)))))) (q (q (q (q (q (w 0x290c1e68ae707ae 0x383c53c8893001e 0x344304825d0b86 0xaf41818d410e8a) (w 0x119c17440d3819a 0x34c0b486011052 0x61c05a80cd114e 0x2c1818b4901a2)) (q (w 0x170c36c8d290546 0x1d44455400b8c12 0x33a05ac3031a82 0x34bc11a81bb0052) (w 0x336304853d04ba 0x3463a1850b02a9 0xb4c58d821306e5 0xb9c57d83ef084a))) (q (q (w 0x170c36c8b4905c6 0x22aa069c25d0c12 0x34c1e941558a16 0x24c1e881551692) (w 0x33430485c30db2 0x5563048d7281a7 0x9841098b1b06e1 0x18242e185e11c66)) (q (w 0x84c58d415784ba 0x22ac3a183731052 0x367427b81570882 0x33406981550a1e) (w 0x97430485c30db2 0x1ae467040cd8016 0x170c7478a2681a7 0x8d40dd80290c12)))) (q (q (q (w 0x55629e825d1a5e 0x55e2d1874311f5 0xf244448d5d114d 0x55445483b91146) (w 0x182456b8d9d02ae 0x2c0668e4504ba 0x55612e8a50819b 0x18c44528ebb1145)) (q (w 0x22d405a825d1a5e 0x35744ad415782aa 0x148447786e511f6 0x228c0ab83b90a36) (w 0x33320abc50f04ba 0xd413080931416 0x85432785df0bc2 0x10920b2c5c30c12))) (q (q (w 0x86432682bb14e6 0x1b640c581651c66 0x170c3048a8104ba 0x38ca0b2c15702aa) (w 0x228c47085c316f6 0x4ec212416984ba 0x2bb40078d3707e2 0xd46ae88ef079e)) (q (w 0x177c2f083b9031e 0x23ec37a81690c9e 0xd342e1889502ca 0x2b5c0aa88b511c2) (w 0x97445180b50c12 0x398201ac1570cb2 0x238401a88b5069a 0x3340aa81570cb2))))) (q (q (q (q (w 0x2c12e88a3016a 0x1a8453c8ab28017 0x2c1838f770532 0x259a005c5c30c12) (w 0x1b6459285ff1d0a 0xd60ea83070c2e 0x2d63698af918e9 0xaa457f83d50f29)) (q (w 0x107c0ea83a5016a 0x2d63698b6f0cfa 0x33655f82b7037d 0x8cc11883a702c1) (w 0x3c06580cd15f2 0x2d47ac820103ae 0x1b6456081d516de 0x8a47648b23159e))) (q (q (w 0xd43698c751e96 0x2d618386171d2a 0x32c11582510199 0x2bfc00785ed040e) (w 0x2d44e683ed07fe 0x8a401a86d318ea 0x3b245678b231e96 0x75418386171d2a)) (q (w 0x32cc0ac40358016 0x212c06b8ba0816b 0x16ea066c1971612 0x297c4cb413b8926) (w 0x33d467c86690cd6 0x1554319827b0dea 0x5560bb88b50a9a 0x55e1848303111d)))) (q (q (q (w 0x59601a8d611141 0x2c8a0b4c34f0fa5 0x274a0b2c165141e 0x61e509800f109a) (w 0x59456789f9111d 0x75e5b588a28317 0x5960b281570315 0x2c0b28f35112d)) (q (w 0x34e06982cc82cb 0x238a0c5cdfd1159 0x22e20ecc18b0ece 0x18cc0c58f0b0ece) (w 0x594005803503b2 0x18cc0668bbe82cb 0x237428b81d9042b 0x766005818b02ca))) (q (q (w 0x762114cbb510ed 0xc0c57a41d98ece 0x5940ec88b91176 0xd400586d90316) (w 0x59459a88a282cb 0x62e28b81aa82cb 0x5960b28dbf1169 0x7664a685471195)) (q (w 0x2d320b2c1651161 0x1d6c520425f870e 0xa66049853284c3 0xa8e2bd890d0066) (w 0x1092154c505095a 0x3ce46cb853908ce 0x141401983e9185e 0x24c4ba42ab895a))))))) (q (q (q (q (q (q (w 0x141425682ab056f 0xafe3688a788557 0x224c6b085a3113d 0x22ea171c89702ae) (w 0x2ac4648fa10ab2 0xd444588b9117a 0x228c181830902ca 0x2ac45a42e785fa)) (q (w 0xcce4518d6105d3 0x146c5de82bf09a5 0xccc48288ed0af6 0x35c30a83091ac2) (w 0xafe17e88a301c6 0x23f40558a61122d 0x228c0b98309057e 0xc2417442bf85fa))) (q (q (w 0x5cc4518a6105fa 0xed45ff42e985fa 0x19403481730262 0xba479d83338542) (w 0x22c401a800b057e 0xafe17382fd1146 0x2ac458885111d5 0x2c47183091576)) (q (w 0xc0c17382fd1146 0x156446e42e9857e 0x2aec05582e901c6 0xc0c1848165057e) (w 0xb9c17182fd1146 0x228c18488b10016 0x15ec65c40ab85fa 0x143c1f48210857f)))) (q (q (q (w 0x117c21242118c2a 0x1b641f4845b09ea 0x1cb4373857d0da2 0x8445ac86cb0e52) (w 0x18c435e85d50772 0x27fc42583431dae 0xbf4451800b032e 0x228400588ad0156)) (q (w 0x20ec24e42e3806a 0x13d4007807b08be 0x2f8c067845b160a 0x1b6430a850f07d2) (w 0x16f45aa40cf8da2 0x23c40cb8211019e 0xb8c07188bb01c6 0x228c0b280350016))) (q (q (w 0xaa46c880ab05fa 0x143c6c940cf8156 0x33c0b2875b0156 0x76c4ef40ab8606) (w 0x228a067c299001e 0x97c547408d811a 0x2c82108c2b5152e 0xd1450842998156)) (q (w 0x2b3c44b42a9855a 0x23c40bb8917154a 0x229a171c3a311fa 0x168a173c1971886) (w 0xb9c45a82e9959e 0xa6417183a30582 0xb9e00588b10156 0x1d14071833311bd))))) (q (q (q (q (w 0x18545678d251126 0x23b400582e3032e 0xcce14c80ab0746 0x23b41998c431169) (w 0xb8c0cb83a305ce 0x2c45880ab0532 0xb9e17488bc85c7 0x222a174c0ab0745)) (q (w 0xba445d8aa5159e 0xb8c45e82e71192 0xa6405580350582 0x98625b826085c7) (w 0x4dc03480651df1 0x3ab41bc8cad0436 0x5cc13d89cf01ae 0x2a843ad817711ba))) (q (q (w 0x22a456782610c2a 0x229a130c8a10746 0x2a843a288b51d1a 0x84468f80d70c2a) (w 0xad41d188a904c2 0x2ac14c82e31146 0x22c40b280350016 0xd40b288aa806b)) (q (w 0x22d41a682d0806b 0x5962f588708157 0x22ac01a874d0f25 0x98607188a68423) (w 0x3e840718e8d11bd 0xb8e07181368533 0x19d449d42e782e6 0x1cac1b385b5167a)))) (q (q (q (w 0x80c08684450a8e 0x21ec24c8ecb1522 0x38c0b982e700d6 0x14ec47e88ed1576) (w 0x143c45a85a3096e 0x84400586d915c2 0x13c43078aa11146 0xd469383091b36)) (q (w 0x3e8457088ec8407 0x349c10886d91576 0x183c55088a30406 0xd46cd850f006a) (w 0x349c1848d9b06d6 0x15441aa42e7806a 0x55c0cb834d12b2 0x2c372888b112e))) (q (q (w 0x183c55088a30422 0x349c1848d9b09e2 0xa62174c203006a 0x20c4386429989b6) (w 0x65c74487eb1e82 0x228c37a81731526 0xccc57088f08667 0x1b642f486e512ae)) (q (w 0xba414c86810016 0x349c181820305ce 0x84455088a31b36 0x22ea005c0350c1e) (w 0xa6427886d915c2 0xc0c10182e705d2 0x84455088a31a4e 0x2e00580350c1e)))))) (q (q (q (q (q (w 0x80e30781db103d 0xd4005874f1149 0x29c472185a68533 0x2d042ee42e78aa2) (w 0x22d417388ed0b12 0xbf459083a3159e 0xd400587410422 0x3ec410842e78532)) (q (w 0x2c3a088b50532 0x229c17388a3006a 0xb9c15588a885cf 0xaac10180348557) (w 0x183c40f42038422 0xba610882ab006a 0x5cc2588ab909a5 0xf2c00782ab0532))) (q (q (w 0x2b4410183070112 0x250400586d91582 0xd4307821105d2 0x3c07a82e70a36) (w 0xba44a080890796 0xc1c568800b0406 0xd430782e71582 0x2b4444482110db2)) (q (w 0x2e01a860f05ce 0x124201ac0a1132d 0x160c22940898aea 0x12b428284d08143) (w 0x2434083800e8407 0xcfc8034211857e 0xaae25789788533 0x16a215fcb5d16ed)))) (q (q (q (w 0x392466242e7982e 0x1b54266812485d3 0x4ee0c1813a824b 0x19fa199c183090d) (w 0x115c33f43678df6 0xdb61ba88a286d7 0x228a1b9c66912fd 0x256c79843138626)) (q (w 0x33c447243758dca 0xb3425f8716870b 0x10ac33343a38f02 0x35521d2c68d0d2a) (w 0x27ac12982130cbe 0x94e24a8cc714b6 0x2a0a1bac59b06e9 0x2c45743a79426))) (q (q (w 0x18cc46c83a2875f 0xece3a186e88747 0xed61e4855f09e5 0x27ca1e7cb631555) (w 0x16fc7e98aab0aa6 0x32021e8c6630dea 0x4ea1e9c637033a 0x15ec6b4413b8ae6)) (q (w 0x9d6340827487db 0xf6a1f7c7ef06ad 0x352c5ce43db8aca 0x15e42818aae87e3) (w 0x100642b88a287f3 0x180a210c71d1145 0x173c263442b8c22 0x145472485b28863))))) (q (q (q (q (w 0xfe45f044458abe 0x111e1f18de087f3 0x2a6a174cb0105d1 0x38c35e86bb1762) (w 0x116e491901a88a7 0xf7a152c0070549 0x303c45144878892 0x42608488a28923)) (q (w 0x258a249c4bd1145 0xd34563449d8b2a 0xae615c88a2896f 0xb3225cc3091a15) (w 0xe7c11f839b0a52 0x152c2d344bd8732 0x133654b88a2897f 0x133e335809f0d25))) (q (q (w 0xd241568c3b0631 0xe72269c6f5067e 0x89459744ed9256 0x69e0d388a289e3) (w 0x228a279c9371145 0x6cc45142dd85ba 0xbce17988a28367 0x228a16dc2db1145)) (q (w 0xda445142fd85fa 0x40e08188a286d3 0x228a16fc2df1145 0x249c45142e185c2) (w 0x41608288a289eb 0x228a079c0f31145 0x3dc45140ef81de 0x42e08588a281ef)))) (q (q (q (w 0x228a0d6c1ad1145 0xbec45142f985f2 0xad615a88a285f7 0x228a1b1c3631145) (w 0x6d445141af835e 0x6e60dc88a2836b 0x6ea18ec2c10639 0xb040df41bb8582)) (q (w 0xde61bc88a2837f 0x228a1bbc3771145 0x2a7c451452994fa 0x14d652688a28a67) (w 0x228a29ccaa11145 0x2a64451453b96ae 0x150e5c488a28a7b 0x228a2accb711145))) (q (q (w 0x2db445145619652 0x15fe60f88a28aef 0x228a2c1c86d1145 0x30d445145b59452) (w 0x175662688a28ba7 0x228a2eeccad1145 0x2e3c45143fb87f6 0x17b66de88a28bd7)) (q (w 0x228a2fdcd4f1145 0x3634451430f861e 0x183e6ab88a28c13 0x228a30ace631145) (w 0x1dc445146179ba6 0x19461608d7a8c6f 0x228a32cca331145 0x3b3c451465f9bae)))))))) (q (q (q (q (q (q (q (w 0x1e603c88a28ccf 0x228a339cf5f1145 0x2dcc45140ff81fe 0x19de62888a28ceb) (w 0x228a34bc6c91145 0x3184451469b947e 0x1a86160878e8d3f 0x228a357cc551145)) (q (w 0x291c45146c9933e 0x1b6674b88a28daf 0x228a05dc0bb1145 0x324451414d829a) (w 0x1b9e76c88a28193 0x228a2d1c2c10b45 0xc344514025804a 0x3ee07d88a2861b))) (q (q (w 0x394a37fc8831145 0x347c45147038582 0x1c7649e88a28e2f 0x386a38fc9a11145) (w 0xcf445147298582 0x1cae50e88a2867b 0x228a12ec25d1145 0x2b54451474595ba)) (q (w 0x1d3e4fb88a28e93 0x2e5a3b3c2c11689 0x39d445142c18582 0x1e065d788a28ee3) (w 0x228a3c7c7e91145 0x11f445142d785ae 0x1e4e5e488a288fb 0x228a092c1251145)))) (q (q (q (w 0x279c74d4795983a 0x1afc54d43bd877a 0x6400b8797898a 0x23dc00588f28fbb) (w 0x16fc33187a88fd3 0x3eac4b48298903f 0x31ec37a86331ece 0x1cec1b589289053)) (q (w 0x2b64168436b8dea 0x644168484f81ca 0x215606f8df090a7 0x402a42bc38b1575) (w 0x1a347fe8321013e 0x25dc4c18a091ece 0x39c2435c6f52032 0x5dc47f486d8026))) (q (q (w 0x142465148778fd2 0xe8e1a683a29107 0x5a2015c5190055 0x6747db4169868e) (w 0x222e6b4893e833b 0x1792451c2fb05e5 0x136436881010e06 0x2f8c420410189a2)) (q (w 0xfe61fc8509095a 0x14242218b610849 0x14b4338470387d6 0x2fa296ca071412) (w 0x1c4c7e985530a96 0x206a420c6f50e2a 0x37c09487651e36 0x22ac01688a49177))))) (q (q (q (q (w 0x22d2461c8b51183 0xe04461417782ee 0x232612e808c9187 0x1082465c25918a5) (w 0x234e15a82f906f2 0x3e0246ac1911cfd 0x4fa326c3c50c9a 0x235e03a8511023a)) (q (w 0x191c1ab87f110b5 0x1fc61a68b108c8f 0x191242dc34d03b1 0x1940f746458866) (w 0x18940d785e691b3 0x187465284149247 0x24ae07f89f4924f 0x197249bc39303d1))) (q (q (w 0xad416d47258e4a 0x196249dc343130e 0x7b249ec1af130e 0xbac0e080fb00c2) (w 0x2cc1cb88fb06fa 0x5ec72640fb84f2 0x24ac07d887b130e 0x3ee49d893d117a)) (q (w 0x3c03a89f50279 0x2ecc15c830d0372 0x3ec46f898709e6 0x3ee07d88df02fa) (w 0x3d0480281970c89 0x11b4733420d841a 0x18ac1e386b110f6 0x20e07e808284f3)))) (q (q (q (w 0x6dc2f28239006d 0x22e479082a4806f 0x1af459541b7917a 0xd5416582c31236) (w 0x286432e85e5031e 0x8e625d85c70026 0xe0421681c90a01 0x37347f286bd165e)) (q (w 0x17cc13d8ffb140e 0x23fc48088df0cc6 0x237a0e4c5c70472 0x15bc48742398fe2) (w 0x1fe447042a5869a 0x8e40098a19054a 0x151c0db85470392 0xf5c30e849f1166))) (q (q (w 0x1b4401b80e9083e 0x182c1f383c3001e 0xf2420684150c42 0x12b46c789330f3a) (w 0xc046c041b78a3a 0x10341f383c3036e 0xf246c789330a3a 0x53439282de836f)) (q (w 0x3a401b81b70372 0x107c1f383c3001e 0x187420686d10daa 0x363c499851d082a) (w 0x196c25789bd0792 0x117421240378792 0x53629f895081d3 0x21f20dbca710b49)))))) (q (q (q (q (q (w 0x22fc484890b0566 0x120c22e8767036e 0x151c21d84250902 0xdc724846d095a) (w 0x6de1e4865b095e 0x25b4208843d01d1 0x1b4428e83c90c4a 0xdc6c78933095e)) (q (w 0x104451a80e88393 0x40419b40e98da2 0x1b3421289b7087a 0x4043964239895e) (w 0x1a52080c6cd0af6 0x240443d82a584fa 0x2212159c013117a 0xacc463891d054a))) (q (q (w 0x8e424181010c62 0x6dc07486210c3a 0x24cc256851d0792 0x363c257803708da) (w 0x53448540e98392 0x13cc40388bf1212 0x182c454854708da 0x1204241845d0822)) (q (w 0x3a42f6843b084a 0x24cc01b8e490392 0xf2436a84af095a 0x306a01bc51d1b1e) (w 0xdc04140e98906 0x20e2b68656806f 0x20401382c11af1 0x36c421240278792)))) (q (q (q (w 0x1944007864d00ee 0x2b2457686d1095e 0x40630e83c909a2 0x194400784810c85) (w 0x18741e484b1084a 0x1094240898c829b 0x53449f8d78836f 0x4042bc8567036e)) (q (w 0x249a0e4c3c90c3a 0x4042b381c9004e 0x3a013c61d0792 0xaac36881b70db2) (w 0x18740848a011af2 0x9e1e480270e3a 0x4060b8880710f5 0x40608088071125))) (q (q (w 0x1094257810914ad 0xdc08085aa836f 0x1fec43441018a06 0x1bd47e98b75134a) (w 0x12bc2a98caf01ae 0x109444382c70a56 0x167c0b8887b1102 0x7262818547036e)) (q (w 0x3f4c4d287fb1081 0x12bc65780d70dea 0x109444c85530a96 0x167c0db81c9113e) (w 0x1a0401b85c71142 0x123424081010a8e 0x726013846d0932 0x2b2c710858910f5))))) (q (q (q (q (w 0x12bc65780d70b52 0x4040e489a90a8e 0x9c281846d0932 0x12042468425006e) (w 0x5c461f8cae8203 0x21ec368806b0aca 0x177c44988bd084a 0xf24080864b0026)) (q (w 0x9c281861d006e 0x406240848d0932 0x32bc0db80310375 0x17f436381490a8e) (w 0x18c43258699116a 0x170c4b78d1b09aa 0x123430e83c90202 0x40601383fd0902))) (q (q (w 0x40401383fd1c79 0xedc21c888e836f 0x11b453885a902da 0x338435286a70932) (w 0x18c450483430dea 0x9e482e87fa8393 0x162417f88de8473 0x25c416786bf0472)) (q (w 0x152c65780d70392 0x282467085470aa6 0x140c0ef80370292 0x4040d7818f004e) (w 0x1a6435386310dea 0x269405141c98d4a 0x3c640b880d71102 0x162474485470b52)))) (q (q (q (w 0x8e67a088a9100e 0x28c78c80d71349 0x22644038e890ace 0x10947a082391126) (w 0x187401b81c90bbe 0x123424c846d0a06 0x9c0db83c90902 0x6de08081af031e)) (q (w 0x7261aa80d70ea9 0x8e61e4834d0c7a 0x32ba0e4c1c905a1 0x25c213ccb930212) (w 0x18f42d482ff0872 0x159c65780d714e2 0x18c4353820904f2 0x18740db85e7084a))) (q (q (w 0x1204246849908da 0xf2408081df0812 0x227a0dbc0270a06 0x5c443d42799676) (w 0x9e613c80131126 0x248c2ef818f03e5 0x18741e4864b1e1a 0xa942c48904854b)) (q (w 0x11b42d585a90a8e 0x12640db82790202 0x22ac01b80270a06 0x145424684811dfe) (w 0x14544554101804e 0xd340e441b7804e 0x9e61d482ec8393 0x103c027804d05e9))))))) (q (q (q (q (q (q (w 0x16e02d805c854b 0x17632781b50bcd 0x179a0a6c4af0299 0x7241a6818f159a) (w 0x13242a3861d0792 0x140c4498013113e 0xeb20dac037004e 0xa7c2c485a702da)) (q (w 0x227c0da888f12e2 0x140c01b88930026 0x77c2a381b7004e 0x726330833a836b) (w 0xa7c0a486310d5a 0x9c281861d116a 0xaae2a381b70202 0x1874155864b051d))) (q (q (w 0x27ac207428f8202 0x1acc35481f70512 0x187468d85e70eb2 0x15ec1e481010a2a) (w 0x7de013851b051e 0xaae4828eaf11d5 0x9c2a385030292 0xa3c0db857b036a)) (q (w 0x22d20dac1f70c62 0x3c342f386311726 0x9e20fbc61d0792 0x1b4c6a8875915fa) (w 0x177c35686a90d8a 0x18c40a488b484f3 0x241f2846504f2 0xf240dd8029081e)))) (q (q (q (w 0x146c0da81010c3a 0x9c28a81f70a8e 0x3d444544279937e 0x584007428f86fa) (w 0x34ec17a83ab009a 0x27ac3ac840f051e 0x1acc33086c50da6 0x3cfc11884fd0bbe)) (q (w 0x13543278f650456 0x18741e482790426 0x6dc08085150a06 0x7dc39480270a36) (w 0x1fea026c57b036a 0x7243544161973e 0x6d62a381490c62 0x151c0da82ab113d))) (q (q (w 0x4c45441b58eb2 0xdc0af81b50393 0x145428d85030d02 0x13401381b70202) (w 0x16c152404d8c3a 0x7de56d82ce836b 0x187450a8031127d 0x8e44fd88de8457)) (q (w 0x103c1eb81f7120a 0x6ec11581d300ee 0x63c018864b0c9e 0x18741e48a150bbe) (w 0x132c06b81b70202 0x6d20fbc0270a06 0x3d607a800f1ef2 0x1b14080861d120a))))) (q (q (q (q (w 0x6dc0f980310da6 0xf240c780270a06 0x6d60fb85d9009a 0x43479f81f10375) (w 0x1cf419a866106fa 0x1ae40da85890e72 0x35c080861d059e 0x6dc018818f03ee)) (q (w 0x41c07a88b48063 0x1b1436980311e1a 0x140c30e83c903ee 0xc60db8101004e) (w 0x107405185b90fa5 0x28242a5855306a2 0x23fc45e90050292 0x103c1eb8a19120a))) (q (q (w 0x192c2248d210052 0x3bfc0a681b10c62 0x177c32686c7093e 0xc478c8caf142a) (w 0x9c281861d0792 0xc602681b70202 0x1c404c818d02c5 0x3bfc00783e7081e)) (q (w 0x348c32686d90962 0x145401b8f19195e 0x187402e804d0202 0xc4340815f0792) (w 0xc60188109004e 0x9e013851b1166 0x3a2026c34d01a5 0x24c2da405d80e2)))) (q (q (q (w 0x21cc0e887b68133 0x2bac27240d3919e 0x3a62c3866507b2 0x39b207ac069026d) (w 0xdea080c5890cc6 0x116c1cc41078a2a 0x58e7f48866829b 0x152c11082831805)) (q (w 0x5cc2e4839f0aa6 0x1bd41a68a0719c2 0x6d62c284be831b 0x2bc20f8c6bd13d1) (w 0x1b7457041f38b1e 0x88617e80c483ef 0x1e3a115c6dd13c1 0x1247a342318dba))) (q (q (w 0x8e61a282868093 0x9e64cb8b6320e9 0x9e2147c3811695 0x5aa152ca090c76) (w 0x2a12155c091020a 0x1e5a159c0e320e2 0x177c2f083b9031e 0x3c2481242b981c6)) (q (w 0x1ea2160c663099e 0x1cec3e486b5101e 0x8f481242c39812 0x19bc4c1423d813e) (w 0xcde80d87d1061b 0x1b8c25a812109fd 0x10a40708a2e8677 0x41fa1a2c4c10986)))))) (q (q (q (q (q (w 0x1b6c1d942a7854e 0xb7a1aac5090c42 0x198c33d439781ae 0x2a8c7b383ce8753) (w 0x18cc37a8a5f19f2 0x39607283bc8757 0xeb63a383790e5d 0x185a1dbc5991205)) (q (w 0xef608182b505f6 0x22dc1e3c76b02b5 0x3f941c08f1687cb 0x198c55a8cf12032) (w 0x11521f3c6f514be 0xff6227866d0b1e 0x3832204c7eb2035 0xc0c06044118cc6))) (q (q (w 0x62630881888183 0x2282214c50906f5 0x3b1c1f244398d5e 0x406c60388528877) (w 0x11bc2ce88170e7e 0x198c2a785491b9a 0x2d42d3445581c6 0x9ec349847502e6)) (q (w 0x454001806e88b7 0x5a404f8c7688bb 0x6d440b841d029a 0x53637a817508ee) (w 0x2282232cca50819 0xcf404c42098412 0x110421e840c8133 0x6be0d788a0881b)))) (q (q (q (w 0x19ca21ec551114d 0x2e944504477823e 0x120e15a84f28903 0xd92039c0731141) (w 0x2efc4504365856a 0x3f4015437586ea 0x81610288a08057 0x3e6a246c3211811)) (q (w 0x313c81482cf0d7a 0xdfc13787d2895f 0x2a4c7cf8399073e 0x130622b870c84df) (w 0xd9a264c8c3052d 0x10b42804367885a 0xe3459786930997 0x198c2088b0f0702))) (q (q (w 0x65c77e8a2a89ab 0xbb40e7836c89e7 0xdaa27ec2f9056a 0x1c503854d0aaa) (w 0x390c4554565916a 0x160c16a80fa8acf 0x143428c82fb056a 0x229c0e188a881f7)) (q (w 0x261c0a0850d0a32 0x50407d82fb02da 0x261c17d816d06c2 0xad42b0800e81f7) (w 0x46c08b813905f6 0x195207dc16d01f6 0x51c28c813d023e 0xbec4c3816d01f6))))) (q (q (q (q (w 0x3ec0a385251166 0x3ee17d816d130e 0x22aa09cc5271165 0x304c30a413d9c82) (w 0x139c453849f0f02 0x29c443688b5000e 0x1e409c88ab1152 0x46c08b800f027a)) (q (w 0x5b415a810d023e 0x1a5a03cc0fb05f6 0xbec726411b8dba 0x3ec0b68987027a) (w 0x1044586407980f2 0x15640e0837d0176 0x1b8c457874f05e6 0x3c18583f30246))) (q (q (w 0x14d406283790a52 0xad445a8fe10dae 0x2d8c06d8fca8177 0x115c33787d109fe) (w 0x260c527831f0b02 0x15641be83891252 0x48c58c88af05e6 0xe2c15a803907e6)) (q (w 0x62445840fb8dea 0x77412e88ad0756 0x18da09cc0071152 0x13d400780f3096a) (w 0x22a405d874f0272 0x4146ed4139800e 0xce409c8121001e 0xc940b6838b0712)))) (q (q (q (w 0x15941a180071152 0x260c33087070b36 0x2ec1be89290b02 0x2c209cc0791112) (w 0x48400780910a76 0x4e42ac825b04a2 0x5b41be85650686 0x3ec38383250b36)) (q (w 0x222405d80071152 0xeac45840b180f2 0x2de4568257016e 0x151c0c78937140d) (w 0x13d415582e11142 0x15dc04880b706da 0x4840e0800f020a 0x3ec05882f305da))) (q (q (w 0x5b415a80071152 0x1e444480bb064a 0x15bc27e85fa8123 0x229c08482b505b6) (w 0x137c49440b18122 0x282421980b106fa 0xb6c4548343140e 0x24445381090926)) (q (w 0x24605d859b056a 0x229c2b781090ffd 0x1b1c37188a9000e 0x5cc43e40918122) (w 0x5d444a40b190de 0x1e42b340b782de 0x329a048c09101f7 0x2c542ee4139892e))))))))) (q (q (q (q (q (q (q (q (w 0x2be4073813d8dba 0x22cc364800f0bd6 0xdb407d80910716 0x22a400a813c81cf) (w 0x4241098123114e 0xb6c36480e7001e 0x3ec45982b5099a 0x2ba445840158122)) (q (w 0x2c457837d156a 0x32c58a871681cf 0x4e436e82b5001e 0xbb427e824f04ae) (w 0xde445a80e70bd6 0x1b7415a801506da 0x2440b680fb1166 0x32e03c8888802b))) (q (q (w 0x5600a80e7864a 0x1540e98b8716d1 0x5b41c5800f009e 0xdb429980f3020a) (w 0x1dec69681d6809f 0xbc42ac804f0e9a 0xe2c15a86dd0236 0x22cc073801501f6)) (q (w 0x29ec64640158122 0x10fc296404f8c7e 0x1cec494866f0cda 0xca43b240558dea) (w 0xdfc78b87cd18d2 0x13c02a83810722 0x15637a8fdf0fd6 0x2462ba86530759)))) (q (q (q (w 0x35c0978c970ba9 0x160421440e79142 0x3ee00388a91252 0x10ac0ed83e91789) (w 0x109433088af012e 0x16042c98739190a 0x18c422485090852 0xdfc504907704f2)) (q (w 0x126c07d8381071e 0x1fac00388a9064a 0x304208dcc7b0dea 0x24a41b58b1f1fda) (w 0x10941c783930892 0x158c2b98a070292 0x1c63d811b0a8e 0x4e66ad85908237))) (q (q (w 0x112449480e7108a 0xd0c1c78393066e 0x281c63f8f0f084a 0x390c2a385630ae6) (w 0x159c45980070dea 0x26c40498df481cf 0x7a403081c10a12 0x1554672822503de)) (q (w 0xe441bf8a071412 0x3ec1be8381071e 0x22b412e88af01ce 0xad400388a90236) (w 0x22cc72182f91142 0x159c458801505fa 0x39e065832500f2 0x3ee45881b71159))))) (q (q (q (q (w 0x20f4433841b0aad 0x1543f5901b0fa6 0x281c504843301f6 0x1bd41c0838f06fe) (w 0x16040834055914e 0x124c45480551252 0x228407388a70ade 0xc942b38e4305f2)) (q (w 0x15603c80150196 0x32c19281cd0acd 0x154340875700f2 0xe2c383801505fa) (w 0xdfc31c82a481cf 0x2ad45978381071e 0xeac456825d115e 0x9ec43a80e7114e))) (q (q (w 0x5417c88a100aa 0x16544e3842480ab 0x39e4bd87470b26 0x3ee7f085930851) (w 0xce410b8b8d05e9 0x59c079869b02a6 0x41e1bc82b50e92 0x41c04a8d6f0849)) (q (w 0x1b8c073809301f6 0xde443682ab1152 0xc9402a88b51fc2 0xbf42b388b30196) (w 0x5b403c801505f2 0x15d46b740158716 0x2e202ac183116a 0x14402d82f915ee)))) (q (q (q (w 0x16b405d800f00ae 0x12cc4ae815109fe 0xad42c985450cce 0xaac04986e30716) (w 0x22d41bc85750306 0x1a6c17c899a80a3 0x109404a8749020e 0xaac049805500a2)) (q (w 0x1a041c582b50306 0x22d42ba83790dc6 0x234c36b800e80a3 0x15615a82f91336) (w 0x4d40f6837d011d 0x154450806b073a 0xad4028887104fe 0x14637188b5002a))) (q (q (w 0x228446980930d3d 0x104202ac4db1192 0x1d3c17981c106fa 0x15e37188d30126) (w 0x10841be809305e5 0x2f3413d83431f4e 0x15445780571142 0x1563718015056a)) (q (w 0xc840f4822309a9 0xe5a02bc27b1f4e 0x43404981310372 0xdf402b81c11bea) (w 0x22bc5e683431f4e 0x228413d808d1192 0x144455805505f2 0x22d400a82b509b6)))))) (q (q (q (q (q (w 0x21b411088b280a3 0x22d402888a90616 0x1b7417e8dd080a3 0x6e41bc82de80ab) (w 0x15e06b886d011a 0x199c33b80c91e79 0x22ac3a383790aea 0x48c090800f00ae)) (q (w 0x228443688a9056a 0x15e06b80551166 0x199c33b80c91f8d 0xde42ba865f0122) (w 0xbda02dc0d70e8e 0x16142c58345093e 0x169c2d588a70b02 0x22a42a3857d0af6))) (q (q (w 0x160417b407990da 0x3b1420e85a7084e 0x23e454896117b6 0x3f4c0478027114d) (w 0x1e439686cd0de6 0x2d642ea818f1d8e 0x171c06b88a106f2 0x21b402d88ab0c96)) (q (w 0x23446488af1166 0x5402b805b1156 0x228443688a90dc6 0x103a02bc0551166) (w 0x2d6424783b9197a 0x31c45384c506f2 0x21c401884990c3a 0x194034806b17fe)))) (q (q (q (w 0x192c09b813100c2 0xc643688a9011a 0xde40738e7310e1 0xc4455886d1152) (w 0x22cc00a88a100ae 0x22d402888b100aa 0x171451b82188063 0xde429486af034e)) (q (w 0x48425a85590d3e 0xbe44cd88d3001e 0x21b445486e30062 0x14445880551166) (w 0x7da018c2b5116a 0x6d45f240518e9a 0x2b4c45040559062 0x16e31588a080af))) (q (q (w 0x21da03cc2c90989 0xbec1b2408f94ce 0x25605b80b08123 0xb5a058c77302ed) (w 0x144422340b78906 0x2ee65d81768173 0xa2a012c0251b29 0x9c51240c98302)) (q (w 0x39e15a87448197 0x12e207dc5050421 0xf3449341078dba 0x4f6121823c8237) (w 0x191a0a3c66b06e5 0xdc1de4151844e 0x33e04980ce82a7 0xff20b3c6f50b91))))) (q (q (q (q (w 0x3843ee417587b2 0x6262df848a81c3 0x2282066c0cd03b1 0x22820dac6f10636) (w 0xa4445041b78c52 0x70e14a88a08373 0x22820d4c1a91141 0xa1445041a7834e)) (q (w 0x75e14e88a0839b 0x22820fbc29f1141 0x18b445042118c46 0x85e30f88a08427) (w 0x2282110c60d1141 0x184c45042238c4a 0x8f630c88a0844b 0x2282121c3071141))) (q (q (w 0xbfc450424f862e 0x95e14488a084a3 0x2282042c0851141 0x1f44504087810e) (w 0x1de03b88a080fb 0x22820d6c1ad1141 0xbe4450425b860a 0x73e0e788a084f3)) (q (w 0x22820eac1d51141 0x20445041b18362 0x7e60fc88a08103 0x22820e9c1d31141) (w 0x80445042858626 0x7fe0ff88a08403 0x772103c2071141 0x77c0de41dd83be)))) (q (q (q (w 0x6ee0ef81ba837b 0xc72144c1df0c5d 0x235450441df83be 0x8d40dd428b86a2) (w 0x81a11ac5e30bbe 0x754300429183ee 0xa763378a52852b 0xa7e15a82fb0dfd)) (q (w 0x1bc214ac6e10529 0x28c45a142a58486 0x2ab20f5c1ef03d6 0x146c0ec42ab934a) (w 0xb5e0b980b085ab 0x37c0998017059d 0x7e451e800e802f 0x94414841f98052))) (q (q (w 0xbce35f8ede8523 0xbde262842f0781 0x220a17cc087040d 0x6a457e42ff892a) (w 0x6a612882051c52 0xc1662c803f1f05 0x1daa183c1d503fd 0x265a189c0db0e66)) (q (w 0x154c2c5859d099e 0xc4447243178dea 0x86218dc00b1132 0x34420e1c1c304ae) (w 0x50c50183eb03a6 0x96c0438511023e 0x26ec5f1888a8287 0xc76256857b0a06))))))) (q (q (q (q (q (q (w 0xbb218fc50b0939 0x3c43f6432184a2 0x3c642f240f1822e 0x227c0098890866f) (w 0x168c009808e8673 0x1b4c1a0434589b6 0x43417582f106fa 0xa4e37081d50526)) (q (w 0x34245a3894713c5 0xd0608f830102fa 0x96423082bf03f9 0x1b7c629860b0b86) (w 0x11c09941fd87d2 0x26fc6b442598082 0x3560a780d4857f 0x23ba02cc05903b9))) (q (q (w 0x53e06b80e31cfa 0x1b542588107001d 0xd860d68780820f 0x8842e181b11585) (w 0x8f41f48a5886cb 0x84c14286ee86d7 0x16040e08c48850b 0x29633180a5017a)) (q (w 0x6a205ec2770375 0x7340df82190576 0x75410382050372 0x187434e41a9847a) (w 0x4640fe41bb878a 0x1b6c7c48d32837f 0xdce368823484ef 0x7721c8c2fb0d2d)))) (q (q (q (w 0x48451e82ef04aa 0x271410341dd857a 0x86212ac2eb05e2 0x6bc32c4219839e) (w 0x7541128206872f 0x33d41238a2a8757 0xd24143424784d2 0x13a422884e6850f)) (q (w 0x3d043b7841c875b 0x24b21dec97f0c72 0x37e21ecc1d50442 0x95410243fd836e) (w 0xc3212ac1d300ee 0xdcc42f430d8702 0x1c821b9c6210792 0x1cec4a98977205a))) (q (q (w 0x104637a85bf163a 0x39a213c589058d 0xda61b48ba3039e 0x1dc02d81d30521) (w 0x10ae01688dc8853 0x40741a183b91fc5 0x275a223c0e3132a 0x1f40074457830a)) (q (w 0x69c294407380e6 0x45c077854280fb 0x74c091874e81df 0xddc03e412384f2) (w 0x14bc65b407d84f2 0x118613f8f8a86ef 0x122e1e087190345 0x123e1438ce50099))))) (q (q (q (q (w 0x5fc043825b074d 0xf7c71d43a78a46 0x3bca249c5bf0312 0xd434a44998776) (w 0x39ba01acfab1312 0x38c3e241d783ae 0xb3c5e784c68937 0xcec1ff8f54893b)) (q (w 0xcee03d8071001e 0x1e0a1ffc98908f5 0x89c602864919a2 0x12c6349868d08de) (w 0x4160828b8105bd 0x12e65d9869b0e55 0x29ac1a780151799 0x16dc00a839c899b))) (q (q (w 0x137e1e084c489ab 0x1f12273c11f1145 0x3392218c5510862 0x13a638a87130aaa) (w 0x82227ac349188d 0x6c604082230362 0x13f67b08e55132d 0x1cfa173c2e70b55)) (q (w 0x40a2291c739150e 0x1cdc230448d891a 0x3392230cd631b32 0xb3a23fc47f1422) (w 0x862292c2cd19ba 0xbbc175821b0576 0xaee08f88888433 0x1b8c10982431a8d)))) (q (q (q (w 0x11bc40b815885d7 0x14b405a88c48a5b 0x14b60b9854f0a92 0x14b417581431139) (w 0x14b4175891c8a5b 0x78c0118a2e8a5b 0x22ca297cbdd05a2 0x23da296c52d133a)) (q (w 0x14b6175852d063a 0x8661be82192035 0x22cc2a88057114d 0x22b2296c52d116a) (w 0x35141dc88af1476 0x22cc453800b0406 0x14ce2a3852d0aa2 0x170c303864b0571))) (q (q (w 0x15163088a2c8a6b 0x211a0bdc17b1409 0x3ea289c5130612 0x3ee256850f17c6) (w 0x28aa2a7c3af1165 0x9ec15483d317be 0x32e45f18a488ab3 0x15862a384ad0a0a)) (q (w 0x144a2b1c8b3114e 0x2fa46e64513823e 0xf4c51581c50fa6 0x159613d86630552) (w 0x22b222ac4551111 0x15242b284551c1e 0x22cc29685631162 0x375445344558a9e)))))) (q (q (q (q (q (w 0x11544ce88b48a5b 0x22aa22ac5331166 0xd54478453387f2 0x21e22b1c53311de) (w 0x142c3a18af3176a 0x14cc47a88ef1122 0x14b62968563032e 0x22aa2b1c3f9120d)) (q (w 0x141436d82110766 0x242c04982768acb 0xcc2b283f90ac6 0x2c45784ad0a0a) (w 0x142c10983b28067 0x14b436d803311de 0xce22a8547133a 0x9de455861b1159))) (q (q (w 0x9dc51d8b331211 0x80e00582030772 0x229a13bc74d17d5 0x90c56f42038406) (w 0x80e10188a7036e 0x16044588cf1115d 0x22d400583950a0b 0x151c0198203114e)) (q (w 0x18c4597403388aa 0xe5622a88aa8407 0xd5422ac9d91225 0x22b2296c7430d42) (w 0x39242d8456386aa 0x3d6c0498e348acb 0x7047248631012e 0x10940cb8a2b1902)))) (q (q (q (w 0x15942c085950ac6 0x2df436d80d10cc6 0x14b43a1850b0666 0x25c72486f8812f) (w 0x84c04bc74301a2 0x26741ca850b0766 0x1b6c0058547115e 0x340ee40d18066)) (q (w 0x2222006c6db0016 0x109409d834d02ca 0x151c18f874d04ee 0x2c282413b8a16) (w 0x2df4192839e82cb 0x142c1a6888906f6 0x22d42a3813b02ca 0x144a09dc39501a2))) (q (q (w 0x4ee1ca813b02fe 0x142c0db874d0549 0x12041d188ac82cb 0x142c36d88b10486) (w 0x22d41ca813b02ca 0xce459803301a2 0x34634086791149 0x29fa09dc24f0de1)) (q (w 0x59601988a50a1e 0x1a4a127c43d1169 0x93c455426d84da 0x32f20b2c1650ac2) (w 0x594459424f958a 0x9de33589d082cb 0x6142dd8b391c91 0x151c459850b0ea2))))) (q (q (q (q (w 0x38c4ec416582ca 0xfe41aa88dd11c6 0x223c2cd88b5129e 0xa457185e6854b) (w 0x1a4a014c3cd082a 0x142c310802908da 0xcc0b288a48053 0xd241a887cc8067)) (q (w 0x108c1f1846482cb 0xafe15f80810796 0x1c4435f88551309 0x299407184c3098e) (w 0x110c5ec431f81c6 0x304c6f443338a12 0x16c00780810412 0xba61f482e88413))) (q (q (w 0x6ec4d5807f0179 0x1b4469040bd8c3a 0x144408f80a906b6 0x1ca0ddc3e90dbe) (w 0x5060a2814101da 0x5160e2813d03d9 0x225a1bdc2430901 0xbac459439587a2)) (q (w 0xe8e79088b485d7 0x225a1d9c2130766 0xdd61ba8243162a 0x24421e5ca491cf9) (w 0xc0c48d8d491556 0x143c00588e514fe 0x245c53f88e287c7 0x344a4800e882b)))) (q (q (q (w 0x3ec475830317c6 0x27f2006c50f095a 0x1d8436d850f152a 0x3dfc46e40fb9a92) (w 0x108c53f88b48847 0x2372211c50f082a 0x108c07188f914fe 0x36287800d01f6)) (q (w 0x35244fe83030eb5 0x1c1c2cd850f0db6 0x3ec55488ac81f7 0x3600688b10dea) (w 0xc0c44f8d490729 0x136c287888f14fe 0x3645883e3001a 0x1bb447085750549))) (q (q (w 0x3428788b5129e 0x304554891081f7 0xa96005890911ca 0xa429f84971489) (w 0xa6310850f079a 0x8d436887f309f1 0xa40498333078a 0x3524310830311c2)) (q (w 0x22c4331850f0db6 0x2aa44cc89068053 0xe560c289c0846b 0x238a11ac6f50469) (w 0xa9401482351552 0x3407d86f51162 0x3617588b30066 0xebc444866308b5)))))))) (q (q (q (q (q (q (q (w 0x22cc17580331162 0x33b44fe4029801a 0x3ee1d186db0a1e 0x241c4788271012d) (w 0x25e459800b115e 0x1564010806915dd 0x1f243cc8aa71476 0xf4c51581c5038e)) (q (w 0x22bc04b81970552 0x9ec26d800b0a66 0xbac006802901f6 0xcc1d180331166) (w 0x22d2010c889001a 0x25e4858355096e 0xfe447a85750a59 0x25c48981970156))) (q (q (w 0x242c1fc88f50d42 0xbac00680330042 0x292006c0291166 0xebc2878309023e) (w 0x3645888b3001a 0x246a010cec70ed5 0x32014c8f31f42 0x23ba04bc8b301a2)) (q (w 0xe8c04b40a59512 0x22cc006899d0066 0xce401882e801b 0x25da04bc6f50531) (w 0x2722055c6690b1e 0xe1c0e68b4d0362 0x8f42e18a790342 0xe92068c6e103aa)))) (q (q (q (w 0x25c107820b04d2 0xabc0ca8764812f 0x25c38782cd05a2 0x153440d80e32072) (w 0x14bc80d40978aaa 0x205c071834d156a 0x686128868681f7 0x16344948a551559)) (q (w 0x75411085fe8363 0x5c449841c78b86 0x1d4c6be8456839b 0x281c33887128443) (w 0x6426242358dea 0x38c17181312002 0x2a242aa841d0942 0x9c6033876a8033))) (q (q (w 0xa4a14cc2d909d5 0x45c03942a584b6 0x23a2039c14116be 0xfc208bc921005a) (w 0x2af436186c712fa 0x225c18888e28283 0x149c10981b485b3 0x84c09d41b58eb6)) (q (w 0xa8603482a08277 0xb8e47383111135 0x4ea175c6dd06f5 0x50209dc5210ea2) (w 0x146c53f41418426 0x84e45288b51166 0x23c2c483030d0d 0x23e447788dd0016))))) (q (q (q (q (w 0x22cc45481770426 0x205a109c8b1001a 0x15c45943038df6 0x1dac06f82a08613) (w 0x2a9c4a68589180e 0xdcc01c8911032e 0x2c28d83ed177a 0x2cfa150c1010af6)) (q (w 0x9ec0b98e9d0256 0x3445482a10257 0xa8610983091166 0x22a400581011235) (w 0xdca188c8b3001a 0x4ac18843559ad2 0xc2400688a90542 0x1e447e4412b8426))) (q (q (w 0x252c5158c81038a 0xd5448381970552 0x2424454827b0a36 0x22d42bd800d0016) (w 0x84c184812b1166 0x3f40838dae8257 0x5dc4ac83ed1112 0x4ac00688b31152)) (q (w 0x27bc2d34107916a 0x5dc08388a68257 0x10ea083c00d1152 0xa860cb8213954e) (w 0x502083c1071161 0x50628b87430aea 0x5041aa89d90829 0x35c28b87430aea)))) (q (q (q (w 0x22cc08388b5119a 0x176c54687fc8553 0xc4628b87430aea 0x16ec0ae82031aa5) (w 0x38c418883db1c92 0x15d4154827b0dba 0x145c3a1800b115e 0x41c45a8141119a)) (q (w 0xc4422a415d9166 0x5040ae86dd1c62 0x1d0c2ba88cd01ae 0x229c08388b3116a) (w 0x41e00688a902ee 0x5061e483d111f9 0x15e41e8831511f9 0x576363870709a2))) (q (q (w 0x3a101c54b09e9 0x2c4a154c08100ee 0x2c47f862102ba 0x23f20aec51b10ae) (w 0x41c0a0815d042a 0x22cc28d800b11fe 0x8dc46f4141801a 0x506083800d0282)) (q (w 0xc240a08e87075d 0x22c445588b3020e 0x1624678831a8283 0x34455815d9152) (w 0x8de45981070282 0x2924530805d0129 0xd544df85790196 0x146c38388970792)))))) (q (q (q (q (q (w 0xdc456405d9ac2 0x8dc6b0805d012b 0x50408388b30612 0x244c0ec81b480bb) (w 0x147c1c5834d006e 0x50402e82e31136 0x12ec08387071166 0xe041bf8048806f)) (q (w 0x6746108ab5164e 0x2c0c588e480bb 0x62c72e88e28197 0xc241aa81070196) (w 0x22cc01b85170ade 0x32c6b088ac8197 0x145c083830906aa 0x22c401b856f1166))) (q (q (w 0x32e5dd88f2806f 0x22a2014c0291211 0x2c0654141801a 0x41c01b88b31d0e) (w 0x3c5c57840cb8282 0x130a0c5c6f50aaa 0x128437a81f3012e 0x32e06588aa812f)) (q (w 0x22cc083800d02b9 0x3ea0aec0cb1156 0x15342aa86f503e6 0x1c1c0da40fb9512) (w 0x383c488419d8716 0x22640ce8d61036b 0x5744598e870016 0x32c00688ab1152)))) (q (q (q (w 0x229a065c8b1020e 0x4ec452415d806e 0x23f209dc0cb1166 0x215c3a880c109de) (w 0x3447f88df030a 0x32c08388b30016 0x3044288910830b 0x25a060c00b11ca)) (q (w 0x41c07180c101c6 0x32c459813b02ba 0xe5418d4097830a 0x1e7c0c340c182ae) (w 0xb64060888f02fe 0x25c36e8157162a 0x32c08388b30a42 0x30843e78cf0812f))) (q (q (w 0xecc47e85550a9a 0x23b429086dd05d6 0x22cc005800d11fe 0x25c065859b006e) (w 0x17447840c1820e 0x148400588f305d6 0x2444319804c80bb 0x3ec290800b05d6)) (q (w 0xdd202ec05d01c6 0x1741a686dd074e 0x32c01b88b30182 0x229a02ec107012e) (w 0xdc0a0854f01f6 0x2262060c097020e 0x32e6b0800b036a 0xe0437a8a5f0315))))) (q (q (q (q (w 0x32c5038ab506fe 0x304454834d114e 0x22cc006809700ba 0xde4588037020e) (w 0x17645288b304ea 0x25e06f80d90531 0x6dc36e82430dd5 0x22d2060c8b3006e)) (q (w 0x22cc01b80c10e82 0x2c02b80288197 0x12fc04b8ab08053 0x25e2c48ab70aa6) (w 0x1dac15e8011001d 0x44412a821905de 0xdf404b810d021e 0x90c36e81b71c46))) (q (q (w 0x1d3401480cb0282 0x17401b80c10e82 0x5d400c40119166 0x15c47780a50a9a) (w 0x1d0402e80290022 0xdc45980c10e9a 0x49c2b380cb0282 0xdc060874d00ba)) (q (w 0x59c43440119166 0x1b744f080368033 0x4441e340299166 0x5cc04b88b7021e) (w 0x9c1508916812f 0x4401b80970052 0x1740a081730a9e 0x241c3a68ae0812f)))) (q (q (q (w 0xd3416a40a5804e 0x1b74052801100ba 0x25c01488b5006e 0xe841f240299166) (w 0x229a04bc17303a2 0x65416840298052 0x28bc26240a5869a 0x2b1c2a685550942)) (q (w 0x2940bb80e3069a 0xd34250898f13fe 0x153c008817701c6 0x460a0802900ba) (w 0x229a014c027112d 0x8ac44f405d8612 0x29645980370022 0x294060c62715a1))) (q (q (w 0x223a052c0371166 0x32e34086790182 0x32c1a681d90051 0x30445980370022) (w 0x256401b88b3014a 0xa6453805d0022 0x33ea02ec0111111 0x2c40b6852702ae)) (q (w 0x3445488ab0052 0x3ec4459801100ba 0x22a401481771156 0x22cc02e85af001a) (w 0x7941fa400d806e 0x3d9c40b40118816 0x18cc3e885530a96 0xa637a83491556))))))) (q (q (q (w 0x12aa01bc21f0535 0x1ec42e086c11e0e 0x162c39c405d8346 0x1b840e340a58cd2) (w 0x9a47fb82968183 0x3ee533891a8197 0xb42083c02d11bd 0x23e209dc9ad09e2)) (q (w 0x1f7c16841418856 0x2ab439d4157926a 0x123416686b9055a 0x17cc02485f482bb) (w 0xb3435e82ad0093 0x205c1f74185891a 0x41e0838904830f 0x21a209dc0370275))) (q (q (w 0x198c09d418b891a 0x1f043ba87648277 0x26942fc8aac833b 0x134a0dac287156a) (w 0xcfc2b881b10222 0x11b46da41b78dea 0x23d20f2c68b0d1a 0x7ce06b80e31d82)) (w 0x2ab449484c11305 0x433 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,8120885333),(5,2040039),(6,983093),(8,70126184012817579743232196),(9,139102516093015),(10,4362502177),(11,238718269719232517),(12,309504657079761810266274299910),(13,10773348923201055662093),(16,122407539449927765715992580),(18,9335174029560946270260),(19,16175112405),(20,309519165702428367590812663852),(21,123709353820313),(22,16980385985),(23,60480052248614),(24,68174083424281),(25,16949685432359187976228232936479203349),(26,309519165960628739777614954540),(27,62129789444141),(36,33249260510066138878935080),(38,563009331411722260),(39,563017030543646797),(40,136905372737749),(41,139101173915760),(42,2535603287145963891630405574819872),(43,16711852072),(44,69521425955105633276846121),(45,16175145000),(46,11145087458782325215402816682407229950603907186692),(47,35738154827823),(54,1139536064412590180),(57,7969952807728964640808),(59,9195020328),(60,3136315825087557574693),(62,139099831173160),(64,9195003944),(65,9335047914476721348704),(66,9731907624),(67,10268778536),(68,9445872500154570506385),(70,8412152194057900466201),(71,1139537163924963430),(72,127003861770292),(73,14429642884),(74,14295441508),(75,3579060199204919255065),(76,1031442525120921652),(78,5476443726140886613743508215889926),(79,8187682863),(80,53332421566486),(81,37783027504065619404734508),(82,67077793390671),(84,127008023134361),(85,68727060750415),(88,53332153114656),(89,436884902009708561),(90,34155733500347324243025952),(91,950343644082241588),(92,968387732492722311),(93,436900846740611104),(94,596756620619762809667620085801),(95,33853944789827131569438764),(96,130857387728936),(97,28715161434176124608938005),(98,139102516609076),(100,140750441873553),(101,549501280100622344),(102,65289853135174709530763305),(103,8523368657783174086788),(104,8855477612801542258728),(105,309519165554809374606010613785),(106,945858736152543379),(109,1824004580007124998),(110,50583239565331),(112,382835107062423557),(114,55531041890309),(115,1107991622749306932),(116,508963389251969103),(117,4501496501875354517541),(119,9076662876558893146164),(120,7969952812676766965907),(121,10000425012),(122,184665178586120197),(123,117107988783156),(125,1035945570361876582),(127,125904350126132),(128,508963389251969046),(129,117108257234996),(130,8117414167029421744180),(131,1013427572224737344),(132,14295408692),(133,117107988668468),(137,7969822186296535220356),(139,1117016410968490048),(140,127008022667411),(141,8892362087703935778949),(145,118206560108584),(146,71637304380335269904613428),(149,37480279499791652702765088),(150,3726683684792017559557),(156,105784551419031454325784596),(157,508963386298834964),(158,6912614447),(160,1013426472713093184),(161,14429659176),(162,56628003282952),(163,4612194986215491715130),(164,8389492828),(166,563003284970283025),(167,69219268282609242130817045),(168,37480832969660160476160058),(169,972894627769270324),(170,34155881065298763320926249),(171,16617074100696583481937785751116873732),(172,1819516376227160096),(173,1819489987142688800),(174,37480758980009236814462996),(175,106110993170484),(176,37783433305411993782042685),(177,2271882441674015916060615085867054),(178,1783494176009527342),(179,68723839303727),(180,1842040971433844782),(186,68726389661775),(187,8322211925),(189,968358042591723665),(194,2515291168793651193264145009278996),(195,307036333451750021590250111020),(196,463926289104052231),(197,2515291157006218592125591841046534),(198,563003284097769497),(201,463926289976598566),(206,119989650971256303785148422),(208,7120952175840937566248),(211,95118829191208),(212,69823878667338338674319400),(213,136904298922177),(214,90718635196456),(215,125905154768936),(216,4612095893826529869868),(217,101166680678452),(218,37783101291027068889767956),(219,309519165333448451769615319065),(220,106114751766568),(221,1085494518823444633),(222,1026915284114505769),(223,8855477612803086016665),(225,132503634845736),(227,1108016365720870952),(228,139102583955577),(230,436862909226819591),(231,11745419304),(232,391835709717291015),(233,11208286248),(234,15503515688),(235,7121298999747529547816),(236,65289853135170858488602665),(238,74357424376948685458685993),(239,9150449853403419287593),(240,463926292661289037),(241,454899300049461268),(242,48362382979952464219717740),(245,2535578529552997117917126090424328),(248,454900949316952085),(249,626470203729582465514830241813),(250,414377898989232148),(251,132504104607784),(252,7932847639952155000872),(253,1153045214430683343),(254,8855477612803086016658),(255,6789194543930004275240),(256,8560118009300832780328),(257,563003285842649141),(258,8560118003803140194344),(259,8560118009300832550952),(260,596755108982728814333239803944),(262,110016861775403971802210345),(264,136904835899432),(265,31132238170519606145581081),(266,65289853135177458309832745),(267,132506789388328),(268,37783064393032022905700396),(270,62129320009773),(272,596757225156500127325644898480),(273,15638241320),(274,132506789404712),(276,58033752512737373753475097),(278,12819341489),(279,1044962122311327879),(280,136904768684084),(282,4612118413475276505148),(284,35738087759892),(286,15638257704),(289,16711622696),(291,4612194980714175127593),(295,7933018795430565281939),(296,12953526312),(297,42540407629094653273488819960795529420),(299,132503030849576),(300,39034340671495),(301,12416393256),(302,15504023604),(303,1040437629144154287),(304,116551789518869),(307,53332153065504),(310,508967236401487889),(311,1842007985279541280),(312,14941975299592166645766),(315,37783101327068511701778476),(316,12415565864),(321,68723839295520),(322,1121531561641410600),(323,68723436593172),(324,9150666052579048063017),(325,562979093499682824),(326,382841706414252057),(327,62128715735087),(328,8892375584755567099944),(329,1040432675301285928),(330,1044962122311188520),(331,67077793103919),(334,67077122310191),(335,117110606078004),(337,9335092951572641652946),(338,1040415632871055400),(339,127558450127063),(340,9799016488),(341,37781293329957262450868244),(344,9445746393866840514580),(345,4612176957519572533273),(346,1466420),(347,1040450275608510596),(348,71335183677961887726084121),(349,14429642776),(351,8892303539259311169576),(352,62129319837743),(353,33249260456033939540525100),(355,463922444504342535),(361,9335160511064878801074),(363,436896998315532313),(365,846777896961998900),(366,828760198978109492),(367,846774597487591476),(368,846777896022474804),(370,1008922872884494423),(371,37480279454750158468251680),(372,8560329705424709935237),(377,30226281675577079130800132),(379,97926681156481205154250756),(380,8560118009300832690216),(381,12416393268),(382,16711622708),(383,8892375605650248097928),(385,222659359653964),(386,31133566480214698580189191),(387,8523224521153279229992),(389,16980295892),(390,68726389481519),(391,9187347846801478811700),(393,14942277077601376845828),(395,309519165554845425396550680620),(396,247606143699950350403966803974),(398,16980304085),(399,2535578529251798802285384077484057),(400,9076667383458733277224),(401,1819522976518250549),(402,79169199546393),(403,33853944789827131770781740),(404,51682885181459),(407,4612190477665109000252),(409,1108009217821343894),(410,51682885394454),(411,71335072956957909446852756),(412,5608368711287790272536),(413,122060220276873),(414,125907034955828),(415,563017031214342189),(416,118761685786777),(418,9334737114967692730421),(425,722987208486467894123423760388),(428,722987208043732520057752944644),(429,74357203020540446961614998),(430,3468379737510098706453),(431,12953559214),(432,959350842195345448),(433,12685107252),(434,1040457422299242536),(435,37178490775755712606380110),(436,1107991623889223720),(437,8523368657785120161832),(438,12685000756),(439,16643711061),(440,1130522268155822230),(443,53882311630898),(444,16980090932),(450,8486367033761909686336),(456,1107969631040208948),(459,1031425479670136872),(461,292763115857379348),(467,15100747816),(468,34155954874798553921396768),(469,8892371076208808493096),(470,47834259382294),(472,62128917176382),(474,8560320698225455177864),(475,9150598488136793063510),(478,20771479616322655425964912011175411718),(481,117108257235078),(485,125908511531142),(487,309519165702374333741468598316),(492,127008962560040),(498,19647000108274715887550470),(499,563012082741207105),(502,139102718173317),(505,1040449723772059783),(507,16040583293),(508,15101255893),(509,959367887646474292),(510,9335174032860353331240),(511,831929862539108768027209236496),(512,959382182504931380),(514,9335016377178527531072),(516,14905532228587726839871),(518,1067471872701546632),(520,37782732347149391365619756),(526,224306412503116),(528,846777896961876020),(531,463924093771784199),(532,132504104263720),(536,4612140935321770827796),(540,125906698272808),(543,37782437136186119910039598),(546,8449622217735689380000),(547,633901773564567414838307233817),(549,831929559901816493596499083329),(551,8389271631),(553,454917993894682649),(556,25389360857959355314749446),(558,688374454119786135678038908934),(560,508960088569225233),(561,9076770979996205965462),(571,1108003717578432564),(574,8117540287060777156660),(575,20771459333908819869865572055300554793),(577,12953264180),(578,132506252402881),(579,1468287283748200454),(580,15053106167432971141196),(581,30225949706237499448532996),(582,4575287961427445661740),(583,2535578529251208416403032958664724),(584,120960709206068),(585,6612793470667110846540486774358041),(588,508962289807433805),(589,4612172460519162552345),(590,584377824689260301902013677588),(599,307039657481177570463130697748),(600,20605326119328444036092139734431039492),(603,563000535318700052),(604,1031430429889052724),(606,222852783929048800919285923860),(608,33854018585813373099032620),(612,558513431587323951),(613,37480722248666069948809260),(614,563012080190726185),(615,67077793251375),(617,37783101092859337825787910),(618,4612194960923569815593),(619,125908847075475),(622,118207835963539),(623,97926681120450758465191940),(624,963886881375723584),(627,1108003718585065524),(628,2535603291679657116643798167175212),(630,4169392046607786442784),(633,88859811332358983733592105),(634,68725651234869),(635,1076479072627450006),(638,20771134768315858466097421907279626286),(640,37480722248663321169739820),(643,122060220833945),(657,4058707070318759125012),(658,37479061875050856176795668),(660,103366442385460),(664,508967237811183693),(665,14430150752),(666,76473450461726237012697113),(668,140754200363060),(669,846777894210412596),(670,828760199582089268),(671,1080969473349263401),(673,9076662876558691827764),(674,76473450461721297935818940),(686,13503566162689428013134),(687,125909182669013),(692,436900846203306001),(693,123709353992340),(696,6107619350),(703,1139529467276443700),(716,123708011126896),(721,1139537709519003701),(736,213861857525859),(745,139101174136884),(757,136901949448244),(759,1819489987679658030),(764,56629546967087),(769,1071984270166909094),(772,1139548161390157876),(775,1031425481684066356),(811,1139533865389334624),(819,140754468692020),(824,4021822604766240997454),(826,9335183005970116821044),(828,16711688304),(831,3542202753600629358668),(835,828724460756123735),(836,1639378441399312433),(839,302088200883787143912926838834),(845,10000318516),(849,62129655119919),(853,1013431976446238880),(871,16980090944),(883,140754200231988),(891,1139536064413335652),(896,1139547059529613432),(897,1013428127349784711),(900,508960090381033489),(901,722987208043732522256977526788),(902,33854018585804027250196524),(909,309514329667076999896604573728),(911,959370087072161844),(913,1031448024491663508),(920,4612100384781706362926),(933,15089995133836673368108),(935,968375086095712308),(943,213856219611140),(945,216055242866692),(946,218254266122244),(948,213858904293420),(949,222652312633348),(950,3318039),(952,950360687451996212),(955,3252489),(956,3318025),(958,6308765755),(959,3219725),(960,117108995465268),(962,3186959),(964,3318031),(965,2515258979331090100191407926362156),(966,563006032876912693),(968,62129319927895),(969,968380033898037300),(970,990910679573217332),(973,3252503),(976,3350807),(977,279807697290302658488111005712),(978,120960709206164),(980,12027772588649064611918),(983,10805780496),(985,3219749),(986,3252517),(987,1842001386330562566),(989,3350821),(990,3186983),(992,3252519),(993,68726725288027),(995,16979796020),(996,216057927548972),(997,1787960941393371154),(998,217707194990636),(1000,222105241501740),(1001,224854020571180),(1004,3285297),(1008,486444288650149893),(1009,213861052039244),(1010,216060075294796),(1011,220458121805900),(1012,116556286443604),(1013,563017030409134125),(1019,62129319952454),(1021,4612109406275619094589),(1025,1002760449472315026431040233493),(1026,3252549),(1028,3318085),(1030,3187015),(1032,3252551),(1033,3318087),(1035,222657145061452),(1036,14647120165776485146642),(1037,217709342736460),(1038,14757800630218742456338),(1039,12027786099448148049998),(1040,224307217989731),(1041,563012082606833700),(1042,175654130839355399),(1043,122609573044256),(1044,563012082606972981),(1045,3318097),(1048,67076719501344),(1049,8388993063),(1050,1787951593732325385),(1051,292756517445337105),(1053,15034212557),(1054,3318109),(1058,3318111),(1061,486444288650321940),(1062,10268893316),(1063,46733271146501),(1064,4612194980714175078420),(1069,65289853135170858824146985),(1070,1139534415078260870),(1073,18135842856281024290144260),(1074,14295769140),(1076,18135842856281025699545094),(1077,68727060938860),(1078,16979533911),(1082,68727060684848),(1089,8560329705424642769032),(1094,1769943792292634630),(1115,238713322386694149),(1117,16118796218247631296296920847959080966),(1120,16979329088),(1121,68176163889199),(1125,1080990919531618510),(1128,10847144908894574551076),(1131,968361891083747463),(1132,216195324518277127),(1133,9076667380160198443158),(1158,139102718173331),(1170,1139548160517644476),(1172,8389378110),(1175,6308913214),(1177,10268852361),(1178,382838957635182617),(1180,563003286044123168),(1185,1130524467246309524),(1186,125909182619796),(1188,118761551708293),(1198,9076811514592278274198),(1199,4990047236500343860770863308939272),(1202,7932847631706153353351),(1204,67077793480751),(1205,977386682524008512),(1211,8389509214),(1215,37783101318059662709833774),(1216,1013431976244936864),(1217,8389509182),(1218,4132561619850535206916),(1219,10268876852),(1225,7382745139),(1227,3320765255823988736044),(1233,495452589698260999),(1234,68723033874452),(1235,118210855846020),(1239,563003285440143392),(1241,3726535061606871801861),(1242,972865490711134341),(1243,139103053717710),(1244,62129319952446),(1245,1139529467276443796),(1249,1841985443277717510),(1251,1153060609002676412),(1258,139103322218702),(1261,12064679587595298652236),(1262,6510305342),(1267,46733808001044),(1270,633901471333153050184327495877),(1272,508963389251969062),(1280,118761551667348),(1283,8389361724),(1284,8389492796),(1286,999917878962176153),(1292,53332153090118),(1293,122060220809369),(1295,33854018585810625662386222),(1296,1139543212245663908),(1297,3320765255821304053764),(1301,454892702644117542),(1303,3689754181594427990020),(1309,463926291520200745),(1310,118209849376915),(1317,8523224515654848331863),(1322,8389378095),(1327,563017031214440493),(1329,508960090515308561),(1332,563003285440184340),(1334,633901471333153050184327233708),(1338,10805780544),(1339,1459212463857246217),(1340,127558852821127),(1341,68727664648261),(1346,414377898519330841),(1353,35737282355232),(1357,382835108740366361),(1358,12953329760),(1361,62129655259183),(1363,29139474259987),(1365,68727060865116),(1366,288265014660677676),(1370,68727060881470),(1371,53332488675360),(1393,130299712094256),(1394,1117010369560707136),(1400,67077793439838),(1406,12953575596),(1408,127008694296791),(1410,118761685827731),(1411,2515298598550835377058386100469804),(1413,68726255394893),(1415,60480052568102),(1418,1121531562515243192),(1421,131957435981998),(1423,29017724939481407440912404),(1427,62129320009766),(1430,174278633439308),(1431,62129655570480),(1432,9076694401757962453124),(1448,12953526324),(1449,562985690569449504),(1453,1080990368634101844),(1457,37782363340203724858834988),(1458,1040432680938946695),(1459,68726255534125),(1463,1108016912322150575),(1466,68725987008559),(1468,292763115857453076),(1471,3320792278522472734724),(1473,56631627399206),(1474,4612122914325856264217),(1477,3320792278522472734741),(1480,9335065929974743187604),(1485,15101239429),(1487,563017030140936269),(1491,32946549349750620708782124),(1492,250093509938992619872183500836),(1493,1026937271394009175),(1497,12953559092),(1500,7969822190145161543814),(1503,4612194980714644938793),(1507,549493036447866899),(1510,508942496047636512),(1512,104465953792135),(1514,508960089911697440),(1515,6308634671),(1517,53332421550112),(1518,382843355748802580),(1521,118761685926023),(1524,1837530776884428881),(1526,7382769755),(1527,15053052131384536842321),(1532,4575067281746565644332),(1535,387322213545590788),(1546,4575211414528975290444),(1559,127008492937429),(1565,68727060865084),(1566,1139547610023649464),(1568,3542180230654153293840),(1570,56631425687559),(1577,130857387729111),(1580,56631627014151),(1583,4132476041012858945552),(1586,3099395315889445421062),(1588,454889953395154949),(1590,2324523968508660645906),(1592,127008023158934),(1596,382828510462550021),(1597,68726255427661),(1600,59380540940324),(1602,36876037950913222093053996),(1603,463924644199129120),(1608,55531578957860),(1612,14966300734),(1614,67076719501374),(1624,752156666665238569),(1625,222657614962764),(1626,217709812637772),(1629,563003286044188704),(1631,486444291670548557),(1634,1044953874766020741),(1636,122060287959175),(1643,56631426162767),(1648,563017030878896181),(1650,33853944789819433645621292),(1656,68727060881502),(1657,1139547611433017528),(1673,139104395993241),(1676,7969822190145161560199),(1686,9445854497302611009720),(1688,9482761497897642754240),(1689,9076770979996407218326),(1697,62128715882575),(1706,9445818463007429894320),(1708,563003285842878496),(1709,52232909922324),(1712,4612194980714980483113),(1733,14647165178680061501444),(1738,140754468642868),(1740,436884902143926289),(1750,508960090515251217),(1763,10847149441632870662150),(1764,3763397025106856566790),(1779,131407076245681),(1783,8302007711854148894868),(1789,123160269398222),(1800,1139548160517439581),(1808,436871705521192977),(1814,124807321944214),(1815,1837528577726980174),(1821,10847149439983603220486),(1828,15101280465),(1832,1013431976379072665),(1854,125908511531156),(1859,563012082741289047),(1860,68726859505751),(1862,563003285574426644),(1869,454892702778163205),(1877,12839492372788973043793),(1879,436899747228819481),(1884,1139529467276443669),(1887,139102651064468),(1888,1139534415213011092),(1891,463893304023654407),(1897,9224480048822248685746),(1899,454892702778335252),(1902,47833453633555),(1911,1153058409240379416),(1919,117112150016204),(1921,1139548160517742780),(1924,62127776063527),(1926,1139543212245418148),(1928,292766964148019217),(1929,7382720599),(1931,3505273228957730586668),(1933,53332622811168),(1939,9482747966750479745108),(1952,68723436593188),(1953,1475820599486753849348),(1960,60479649800254),(1963,6308732987),(1968,3542193746401240399948),(1971,67077793480783),(1977,120960574496901),(1981,68725987008574),(1983,3726656680787848798228),(2001,3579096234046903074820),(2002,37782252628212986168188974),(2003,436884902143983641),(2013,162179173105668),(2020,34156176249234388490338350),(2022,549493033964593171),(2025,67077122302031),(2030,454917444138770437),(2031,463926292795170823),(2033,382843355748802585),(2034,7382507579),(2041,62128782958640),(2044,490945691066671136),(2050,68726724976693),(2060,563017031214809165),(2061,222105711403052),(2066,67627347927078),(2068,4575080794195117850668),(2069,9482743478550726713533),(2070,56631426015279),(2076,391835709247488007),(2077,319781964573900807),(2082,37480242588286357860892692),(2094,68725315878991),(2101,283753167957860388),(2102,8389255239),(2116,9335115471767988977758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696166 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x834219880310b1 0x10cc401420da00a 0x281c1458a092036 0xce2115c34d0f1a) (w 0x1b4c1f94237800e 0xa4410081f9045e 0x75411281f704a2 0xd443208a0883f3)) (q (w 0x218465a855c84ab 0x27c41981ec84eb 0xfdc11041ed8dea 0x862110c7530d62) (w 0x13d2145c9a5050e 0x22aa148d0050ce2 0x19b409c4299831a 0x1f444c18929108a))) (q (q (w 0xe047d34139955a 0x4c453429b827a 0x8be117800e8543 0x1b8c09082bd11b5) (w 0x27c4198a2a85ab 0x314c43f42d98dea 0x322171c87b1102 0x1b9412881d72056)) (q (w 0x2774171837d0b36 0x1a543468be90cc2 0x14046598dad0502 0x1f4c3e8800d0d02) (w 0x1c22064c7c90fae 0x1e8c39f868b1c5e 0x1b840e388ac83af 0x75c175c661038f)))) (q (q (q (w 0x105c23a8aad115e 0x12a064c7d30192 0x169c0ebc12f0252 0x32cc0e583dd06ee) (w 0x20342e08be90136 0x11e423a87850f7a 0x1743d887b90f76 0xc6400f80d90346)) (q (w 0xab449a82cb059a 0x22ba00fc6fd014a 0x32400f848d05d6 0x14041ff8694803f) (w 0x241c016891680bb 0x32406888ae8193 0x7e00f868104a2 0x71c58d83d91159))) (q (q (w 0x7c11d8681115e 0x34608a8016803f 0xbae7e48be90d29 0x1744140842f0e11) (w 0x1f4c4cb8fc905d6 0x2772184c7c90fae 0x1af418483118706 0x1f2481487f5059a)) (q (w 0xb9c22986c08613 0x1bc08a8479018e 0x3a6c0988137007a 0x31c0378132862b) (w 0x16360881d000a 0x1a542e785cb098e 0x5c42cf85a10502 0x1ddc3cd87d5062a))))) (q (q (q (q (w 0x3a6c40d87e30fce 0x9441834315859e 0x12183c13700c2 0x22c21b83bb0b9a) (w 0x1f6c3ec877f0ef2 0x5c42cf82810fae 0x18d434a8263060e 0x63c4ee831508ea)) (q (w 0xb3c29288af1eae 0xab437e8e9b059a 0x16334801f0612 0x73421a80430159) (w 0xa040b8870900c6 0x1f4c4cb8be905d6 0x1fd418887c90fae 0x18e3e887c90ed6))) (q (q (w 0x52c2eb82c90661 0x2dfc17387a70d06 0x802045c2ad0fce 0x63c12881d5047a) (w 0x16ac34a8c9104c6 0x22e04584750c6a 0x72c1ee809b0095 0x20443b287870137)) (q (w 0x2b640d87e50f82 0x1e143de880d0135 0x1f5c3ea888d0137 0x52e31a86950502) (w 0x4a40b885a1015a 0x38c39e808b025e 0x36403188af0dfa 0x7c334800501be)))) (q (q (q (w 0x2b423a814a8117 0x36b4095812f0252 0x364071808b0e6e 0x7c334800501be) (w 0x1b8411e85fe8117 0x2b61bb85bd03aa 0xefc632809b1001 0x4a434186bb0ba2)) (q (w 0x169c2d28537025e 0x27746d6832b015a 0x22bc04584190b0a 0x36403182ad0dfa) (w 0x19a400280e301be 0xc22002c01f0cc2 0xb3435c82ad014a 0xa042e5868c8117))) (q (q (w 0x30543ed86c10e12 0x1ce42c28cb30186 0x18c15686fd0596 0x36406f80e30a62) (w 0x1e8a031c48d0116 0xec40528dad065a 0x14031858b08de 0xf409b4005803e)) (q (w 0x22e07582ce80c7 0x180a031c0630261 0xb447d809b847a 0x2b633081d5116a) (w 0x23ea061c0eb0595 0x2b445740eb820e 0x50447740ad800a 0x140c4dd890e8297)))))) (q (q (q (q (q (w 0x38c0a583f9095a 0x3ac056815d01ae 0x11e41364005800a 0x5760018114815b) (w 0x1ae43f783570599 0xec414b89dd102e 0x16840964171841e 0x3a6c35c86bd0e72)) (q (w 0x4dc031806e825b 0x1be65a85a10eee 0x1bec166874b17d1 0x4b403787390d72) (w 0x83c0b8823f0d26 0x4b633580ad0a62 0x10e02280430499 0x4d401f803b0499))) (q (q (w 0xee17386890086 0x3c2434982410095 0xec09781290b42 0x21643db881107ba) (w 0x205c20e881b0ba2 0x277439f8b8b0d6a 0x19ac29883b1052e 0x75c095403b81c6)) (q (w 0xd5c1ee80c30e6a 0x1edc408881903e2 0x107440d8b8b0fde 0x2fb406c80e3102e) (w 0x8fc346869308de 0x4b401d82450492 0xee335820f0a62 0x10e0a58c2f115d)))) (q (q (q (w 0x113434585cf098a 0x1a2a022c58101d6 0x61a025c635197e 0x7c16682cf008a) (w 0x1140718042808b 0x1bec39f85810096 0x3ac35c86b50d6e 0x19ac01d84c91186)) (q (w 0x229400f8005041e 0x298c23c84ec800b 0x18c22e401f84fe 0x2d6a01dc131026e) (w 0x71c07d89111cfa 0x1bec5f440438cc2 0x2d45f7868a808b 0x30e7f287d30a02))) (q (q (w 0x30c23a8ff90d15 0x10e340800d0086 0x22bc0ea809b1151 0x16a2096c6610137) (w 0x1f4c05a8739008a 0x10c0968fe50a62 0x7c01d80d701c6 0x5cc0ac87790eda)) (q (w 0x2c047248882803f 0x30447e8907047a 0x10c04282e28087 0x22c23983028087) (w 0x1a3434983530c6a 0x9fc03382af018e 0x1db43bc803b022a 0x1ed403181370262))))) (q (q (q (q (w 0x23ec0418444808b 0x22d44538c2f11fa 0x105c2268b068107 0x340418d5b0b22) (w 0x30bc45440838b02 0xe4c0fa408b914e 0x356c40b855b1fe6 0x20c04584530932)) (q (w 0x1140b685230b02 0x1f3441f8849025a 0x22bc11c87d30fa2 0x2b8c844401f803e) (w 0x11639f8343071a 0x18c4393885d0eb9 0x68c02583bf0ba2 0x1bcc35a80450596))) (q (q (w 0x119c39c89b71326 0x22d404588a70b02 0x341c586810dca 0x1dac01c87b50cc2) (w 0x1f4c3e887cd1016 0x36404d86611fca 0x7c06b80e301be 0xc068401f915e)) (q (w 0xd9426b800e808b 0xa5c7d383668097 0xa3c1c086931fe6 0x20e1358aa30cd6) (w 0x2392002c005003e 0x7e006891b00a6 0x22e48281f911d5 0x3404dc0531149)))) (q (q (q (w 0x14458801f0116 0x22e0fc88e0803f 0x17bc4cb8cb30ad1 0x35c2a387a4816b) (w 0x4342c081310b4e 0x13fa060cc71185e 0xee42a2840f104e 0xb3426285470686)) (q (w 0x2ffc15780c701ba 0x18c03080e1021a 0x229c07181370262 0x22d41f482250182) (w 0x22c445788a90dc6 0xc9409b40c182e6 0x39244418061010a 0x242c11e81f31602))) (q (q (w 0xaa2042c91f1202 0x22ac28482ff160a 0x22a404283e9044a 0x7c00280c1115e) (w 0x7e02988dc800b 0x23c2042c6b90a49 0x2c140fe40c187b2 0x170c53c804a81a3)) (q (w 0x141a288b48097 0x1841b54005801a 0x31c408685030266 0x12b42818eb901bb) (w 0x229457e8320825b 0x86c0ea82950da6 0x22bc1f4823d0dbe 0x156c402883882b3))))))) (q (q (q (q (q (q (w 0x1ce421783c11ab6 0x66c0fa8bdd0cc2 0x5cc06080430d72 0xe6c0f182cd05a2) (w 0xd2c78884db115e 0xfa4096815904c2 0x1645a8005115e 0x10e07d85a31151)) (q (w 0x1645a800d000a 0x30625685030545 0x1ae415680a50f15 0xcec0f2412d85a2) (w 0x11ac15c84670c62 0x314c30588cb0cc2 0x2cb20acc6810b86 0xab42a48357014a))) (q (q (w 0x3dfc24c82d10d72 0x22b40cb84531dae 0x21c40c088a702b2 0x3402982611c42) (w 0x56606088c1114a 0x3c6c2d384df1d55 0x1b0437d87350b52 0x3b5c0f388211f4e)) (q (w 0xf941578aa7018e 0x22dc0988137007a 0x56c41e880904de 0x564060826102e6) (w 0x18a0c0c8af000a 0x24bc1668765071e 0x164482286bf094a 0x1740ca84170832)))) (q (q (q (w 0x21143e084f311a2 0x20c3e887cd1056 0x20e11c883704f6 0x2c0472487470111) (w 0x22ac43888b10a12 0x136c41b88a70106 0x3040c082610182 0x20e00288af02b2)) (q (w 0x234446c80691f75 0x644105827303de 0x56602988e28113 0x14d416882271096) (w 0x224458801f01c6 0x6440068aa70182 0x2de406082608113 0x20c00288af0112))) (q (q (w 0x10c0064005916a 0x4b45424005800a 0x22d2021c0e3059e 0x4ec0c24005800a) (w 0x9641ef40838cc6 0x11bc0b889db0bf2 0x4ec04182c108ea 0x3842044c00504c2)) (q (w 0x38c166849d0686 0x213a060c2b90d96 0x1524517872d0686 0x1314261842f0a8e) (w 0x30435c86bf1fa6 0x56432582b90d96 0x4b607188b1001a 0x3418e80890135))))) (q (q (q (q (w 0x68400f40899152 0x5dc00984050b12 0x34002808909b6 0x4c18e88a88113) (w 0x6064538171801a 0x1af40f384b10599 0x198c1d48bd5026e 0x6160ca819701c6)) (q (w 0x9a416084750961 0x2bc20c3c663091a 0xb340fa86b90b3e 0x65c0ca8185030e) (w 0x10e071813b0086 0x1404484db0302 0x4b430e81588303 0x542096c8b1001a))) (q (q (w 0x212c16883bb055a 0x4b40cb8a3b1dae 0x340c0801f01c6 0x7e002808902e2) (w 0x212021c04311d9 0xca445d8af1038a 0x40407487911ea2 0x10c2c4842713e2)) (q (w 0x7c27080530cc6 0x14006808902e2 0x16fc6438492803f 0x45403382af06a6) (w 0x204c3da87c10076 0x1f443e687790eda 0xe6c098813700c6 0x3afa01dc1730472)))) (q (q (q (w 0x136c14d803b01ae 0xea021c005003e 0x10c26d829b04c2 0x3201dc005003e) (w 0xee01d830b0392 0x11d4237881f0185 0x198c5e686930696 0x10e0ad881304f6)) (q (w 0x38b44568a211161 0x4340f3839d06fa 0x63c0b98131026e 0x84c18e8261032e) (w 0x1b941c581df0086 0x7c00281731526 0x14e26d800d0076 0xee406080e313cd))) (q (q (w 0x3c3430e864b11da 0x63c0cb806d004e 0x25c02182131202 0x14c00681731526) (w 0x7e01d801f000a 0x38c17983591535 0xc4c06382f68077 0x1ec43dc875f1012)) (q (w 0x2c7a01dc0e30076 0x1cfc35a8cd7085a 0x230c26482c10d46 0x26c3318083027a) (w 0x2e0a021c4db001a 0x14e0718259060a 0x14cc0a580e30085 0x1c00981408087)))))) (q (q (q (q (q (w 0x10c033c65701d6 0x105c1e04043801a 0x1f4455688090586 0x71481284c88107) (w 0x1a40a2818a810b 0x22609d86630002 0x20e24680831fc5 0x20a042c6630109)) (q (w 0x224042848d126a 0x38c04d86630276 0x136c02185330296 0xba041c00d00ce) (w 0xbe33781c51186 0x3b5c16882ad095d 0x52c0718083032e 0x10c01780670a66))) (q (q (w 0x3fcc1614043801a 0xf7a033c6631372 0x1260248e3b0cda 0x408a80170d7a) (w 0x1f44409876d0006 0x20e11c87c90f7e 0x96462288250bed 0x1af4157876b010b)) (q (w 0x1da43d8808306a6 0x4ca041c2390fa2 0x66c0428bff1e86 0xb3416886bd055e) (w 0x20c1cd834b02de 0x1f4440980488107 0x20a024c7c90f7e 0x241a042c04309b6)))) (q (q (q (w 0x3b044534089829e 0x21406b80890137 0x4cc01f8b82810b 0xfe0248c5904b2) (w 0x10c26d823903c6 0x35c04d40c18b7e 0x7c04280c11156 0x20444214085800a)) (q (w 0x17cc22887a90b22 0x1cec39f86b50df6 0x12204dc66f0702 0x16fc029804983c6) (w 0x38c041c28d0106 0x10c26d809b010a 0xed2042c005003e 0x122060c5150446))) (q (q (w 0x371a024c5bf0472 0x1efc4078eff090e 0x35c4468b911402 0xe406088fd0092) (w 0x24345cd82a9001e 0x3432b88ed0a2a 0x43c13840498086 0x306098813700c6)) (q (w 0x12600682a10091 0x10c02482a10135 0x26c0414049801a 0x214024800701c6) (w 0x1400f8043001a 0x38401e803a8093 0xee0718131026e 0x2f8c4a481dd001d))))) (q (q (q (q (w 0x23bc28184ad0dc6 0xfe445340838bd2 0x172041c083010b 0x198c5978693085a) (w 0x111c456405d84f6 0x22c43a382b113aa 0x22ac3e8882b00ba 0x38c41b828d16f2)) (q (w 0x176021802f0106 0x3f740298aa70ed5 0x1f4402e81970b7e 0x20c071828d16f2) (w 0x22a2029c043005e 0x17600680530542 0x174041c0071151 0x1b9402481df00a6))) (q (q (w 0x1400f80430716 0xf2a002c8b5001a 0x7e28184ad17c6 0x10e45780dd1151) (w 0x27740a383170291 0x572024c9831252 0x1bc03181310f36 0x25dc05685a1196a)) (q (w 0x2ab433584cf2032 0x269414386f50092 0x26142c58d4280a7 0x10c453d8023145e) (w 0x126c15984a3098e 0x10c4538a690aa2 0x8e00286f5134a 0x31c41b580810125)))) (q (q (q (w 0x17645788a90a06 0x8e01180e3114e 0x3d02031c2870555 0x2ab440d8c3b1b16) (w 0xcfc05281b70ff6 0x18c06f86f5173e 0x1be5ba85891252 0x1624836835d04cd)) (q (w 0x287c10181628103 0x2e7c031806f0102 0x16245ba8e891252 0x63400286f50046) (w 0xa7401f4023800a 0x22c401388ad0b7e 0x1bd44d2828700a6 0x4d201fc0050046))) (q (q (w 0x17e42d080470082 0x68c7a08aad0582 0x32d431987b90eca 0xcfc80c886b1966) (w 0x1bd43318ab515e2 0x2c14090824e8083 0x140c15f8a01001e 0x22c445284291152)) (q (w 0x35c06f80d90082 0xfe0028023007e 0x131c2518a7b017d 0x154424d82b30862) (w 0x269402988a714d2 0x1437a8fd304c2 0x140c68023007e 0x5942a58a06807f)))))))) (q (q (q (q (q (q (q (w 0x37c3db8765083a 0xca44948b9f00c6 0x3f4c5ba8589031a 0x1222020c6f5084e) (w 0x10401f40538aa6 0x229a011c0050046 0xabc7e6403f96c6 0xec070845317fe)) (q (w 0x4dc01e8043114e 0xf600286f50262 0x1a44057801b0565 0x9246ad8591089e) (w 0x19ac14b817912ee 0x1f2442487ad013e 0x1e643d0879b0f66 0x3940708133022a))) (q (q (w 0x269437a80030002 0x19f40e34003850e 0x19fc03184490476 0x9dc2aa898312ee) (w 0x20a414389a50a9a 0x122a00dc681115e 0x52454284c70c72 0x229c00188290036)) (q (w 0x8c00289a500ba 0xedc46f4003807a 0x7dc110401b91f6 0x8940458495114a) (w 0xc45888af0036 0x3401180050dca 0xf604288a88007 0x21445540439156)))) (q (q (q (w 0x10a037c01b00bb 0xe00180e30046 0x1ecc3d080450345 0x1af44078815059e) (w 0x41b412c902d07be 0x2ad44d281b500c6 0x10e331886b0c66 0x125428482a70b65)) (q (w 0xec0b688ab00b6 0x25dc1228581161e 0x17409c866f1306 0x1b9400d89a5050e) (w 0x6e02188b1001a 0x98445483f90111 0x6c331886b0c66 0x1bc00180050046))) (q (q (w 0x1b94001801b01c6 0xe0118005001a 0x8f4456856f0095 0x43c3b2401b915e) (w 0x30405381330222 0x2c2c3ea86950502 0x3d843e887cd0ed2 0x2aac3f08f6712d2)) (q (w 0x1bd414389a50c66 0xec00d88a68077 0x1c4d282870362 0x229200dc8ab001a) (w 0x10e455803b8b32 0x260200dc01b001a 0x6a426c85810806 0x9442b7804b0526))))) (q (q (q (q (w 0x145454e88af047a 0x35c45588a7114a 0x8c001801b01c6 0x5c385401b800a) (w 0x6d481684e30d7a 0x134c3da87b70fa6 0x268c319881b083a 0x33c419f886b2032)) (q (w 0x1bd455a87910cc6 0x166446e401782ea 0x3400b8042808b 0x8c00280030036) (w 0x139408883e08007 0x106c2c684a70ae2 0x38c4278156802f 0x204c41e80170aae))) (q (q (w 0x2824191833f0c72 0x1bd40b38a071876 0x102200dc3e7069a 0x1bd4456878d1006) (w 0xd345038a090866 0xd3450385470e46 0x1c453804381ae 0x5c2ab404b801a)) (q (w 0x26943e98815107e 0x59c003804b0472 0xd345038a090866 0x8c0018299001a) (w 0x7c41bb404b800a 0xd3445682350b7e 0x145439184d90772 0x229c02ec0d70a8e)))) (q (q (q (w 0x1c1a68a0702ea 0xb1c431406f801a 0x33940cf89970b1a 0xc3411c89a505a2) (w 0x281c504843302ea 0x1bc4554089869a 0x8c025801b0112 0x22a200dc0050006)) (q (w 0x38c01e404b87f2 0x1be01188ab0036 0xb442e7816702ad 0x213c4d2804d17ba) (w 0x1bc00d803d069a 0x8c45580050006 0x2d8c13d88748007 0xb440b38197091e))) (q (q (w 0x12dc2aa89a50472 0x6e453834d01c6 0x32011c3e901a1 0x9a47f9403b8076) (w 0x33c409c9019163e 0xa1c4d286f50cc6 0x22b401188ae807b 0x20a401e86810a12)) (q (w 0x6c454859b0076 0xc02588a701c6 0x20d40b2401b800a 0xb640ec8aa703d6) (w 0x22ac71088ad032e 0x22c401388a90a06 0x1a3a011c2870532 0xf7c15780c7036a)))))) (q (q (q (q (q (w 0x168440887650262 0x25dc80c8585196a 0x19ac267806900ca 0x26940248aad03da) (w 0x1bd40528851050e 0xa6401188ab0077 0x1f4401082188047 0x65c16c82551e82)) (q (w 0x327440b402191fa 0x2ab43e8863f13ba 0x65c16c80cd1e82 0xf628186f5115a) (w 0x22ac01e82551159 0xa6445880270042 0x8601180d901be 0xcfc5df82470051))) (q (q (w 0x2ab402440298dea 0x63c31883368093 0x13d47a090050a8e 0x25dc80c8fa28097) (w 0x1240f6866b00ca 0xa447e83c90096 0xa637a833f11f6 0xa473e803d1155)) (q (w 0x37c06c8021067e 0xa6437a802301ae 0x32044ee8ba68043 0x8645568fd31476) (w 0x65c16c82551e82 0x269418f40238dea 0x8c45380e30aa2 0x98401d4023831a)))) (q (q (q (w 0x84455818d0046 0x6e00d80050006 0x8640d8863f0821 0xb6412a80cd1e82) (w 0x62010c19710b6 0x16644714019869a 0x123a011c8b1004e 0x5d402e4029934a)) (q (w 0x59c21980290086 0x8c1a68a0719c2 0x1c2cd86f50042 0x672010c515001a) (w 0x20845e3876b00d2 0x1f443e987cd156a 0x40e400c828700c6 0x3102011c6f5067e))) (q (q (w 0x133c2c7806b2032 0x8c52a80cb0cd6 0x40e414380190362 0x10a011c6f5067e) (w 0xa5a014c59b07ce 0x25fc164826920d6 0x6c42248a070292 0x1c8c02584250a8e)) (q (w 0xa445683c90abe 0x85401180d70ad6 0x166c37a8021067e 0x269400c40218a2a) (w 0x417411a4029a072 0x11fc09486bf0ae2 0x200c106803b82b6 0x33840b384330052))))) (q (q (q (q (w 0x1bd4022834d140e 0xf600680070b36 0x13f2011c8510045 0xb146488f670362) (w 0x91c3198aab0692 0x166c6b08bbf032e 0x1bd4006833f000e 0x2f34097822a8087)) (q (w 0x257a022c34d07ce 0x170c305817904fa 0x51c03281d10dc2 0x260c3d5876516b6) (w 0x6c455687690f9a 0x12e34080070b36 0x18e43c8803306ed 0xab427a90050522))) (q (q (w 0x3405580070b36 0x19480c8a228067 0x6c402580cb0cd6 0x10c47880450066) (w 0x166c01180df01b2 0x2ac37a833f000e 0x860068021007a 0x83421988030075)) (q (w 0xd345038ce102ce 0x8400d40238dea 0x862010c0050006 0xb64425863f0822) (w 0xb92019c287134a 0xee0068907004e 0xec5ba80410515 0xa40d888b10066)))) (q (q (q (w 0x1d92014c9a5050e 0x3d0410c87cd1fbe 0x241c0cb82d904aa 0x242c01188ef004e) (w 0x8e06c80df01c6 0x9d450f8811002d 0x16240208081173e 0x8c37a8b751d12)) (q (w 0x1a1481d40238052 0x401405084eb077a 0x1241948129025e 0x162404b8f7b00c6) (w 0x22ac0698b751d12 0x8c05586f5067e 0xc002801b0042 0x344c48240039112))) (q (q (w 0xe9c45540059156 0x8603980028037 0x3dcc25e80d70225 0x147438d85470aa6) (w 0x1eba011c34d0006 0x8c2c385a908e2 0x840b680871ab2 0x8e001825b0a3a)) (q (w 0x34014c0131169 0x840118a748067 0x6c001825b0a3a 0x229c45480330006) (w 0x6e454800d000e 0x6e00d81430005 0x35417781cf0711 0x1b8c15e84b5147a))))))) (q (q (q (q (q (q (w 0x3dcc26e89a68043 0x141c2cb8dfb0a82 0x118c6998be30786 0x1b8c001811f095a) (w 0x7a403c88a68047 0x22c2019c01b073e 0x18740e0803304f6 0x104c1dc83d512ca)) (q (w 0xd6c22f80b908d2 0xfac24f883b02da 0x1d45f18cc911ae 0x47c371801b0012) (w 0xd2c05a40098006 0x21c40598f1b0067 0x5b40bd801b1526 0x1374007807f027e))) (q (q (w 0x165c3be852b0a82 0x1b8c50684630b02 0x8c0048003023e 0xcc0f088ac8077) (w 0x2cc458837f0236 0x21c45ed84611b32 0x6c54988a7115e 0x3c09f816d02f6)) (q (w 0x127c25984b51266 0xc08f80090076 0x131445340098046 0xd6c24f80b90772) (w 0x3e44d3800f09f6 0x2406b800301da 0x8c001811f0dc6 0x9ec65886048013)))) (q (q (q (w 0x6fc45884f7115a 0x1b8c00d81bb06b6 0x2a436883e9023e 0x22ac45280090006) (w 0x6c132805e8013 0x8e00d8b7910d2 0x2600185110011 0x1d5c38280bd1da5)) (q (w 0x6c00686e50006 0x22bc3fb88b08067 0x3541eb80331a26 0x2c1408c82bd096a) (w 0x15cc00785bb0b02 0x1d44da8e490d56 0x143409f895d0666 0x1b8c001811f02fe))) (q (q (w 0x3c0c45a40338012 0x269c3818371081a 0x3c08e850d00ea 0x6401183430006) (w 0xe406b801b16f2 0x3b407c800f0012 0x2645280030066 0xc00485110681)) (q (w 0x3401488a88013 0x270c02940198012 0xcd450c905d008e 0x51c23f86bf055e) (w 0x28245cf837f0a96 0x3dec7448589140e 0xc0938b750dea 0x22a2011c34d0036))))) (q (q (q (q (w 0x8c45540098012 0x252011c0190012 0x6c001851910b6 0x2ee200cc0230032) (w 0x3f428e80f11a32 0xc452817d0602 0x2400388a70032 0x47c1c84003801a)) (q (w 0xc1bc89248013 0x15fc36a82de801b 0x66001810906f2 0x6e2bd89430019) (w 0x4c00fc01f1151 0xc6ca4023916a 0x8e01188b28053 0x6e00181090035))) (q (q (w 0x26ec006812509b1 0xc2bd810906f2 0xc2bd81091286 0x3645a80230a36) (w 0x22011c00308b1 0x2600186e30206 0xce00181091289 0x804102822d17a1)) (q (w 0xe600181d304f2 0x9c45783e71161 0xc006801f04ba 0x22c474388e08077) (w 0xec47280270066 0x3400f825d10ca 0x15bc3ca400d8006 0x120c46f401f8006)))) (q (q (q (w 0xc9a013c0031126 0x20c42d385ab0b0a 0xee0bb88a88067 0xf6038807b001d) (w 0xb72020c0031765 0xc0d940438006 0x11e00182da808b 0xb82024c00316a1)) (q (w 0xc084404b8006 0x14e00180f6809b 0xad202ec0030215 0xc1b1405f8006) (w 0x19600181a480c7 0x14a2034c00306f1 0xc1b6406b8006 0x1c6001853880df))) (q (q (w 0x14f2039c0030a75 0xc3e540758006 0x1ee00185d280f3 0x2fe203fc00318d9) (w 0xc04640818006 0x22600183fa810f 0x1082045c0030bd5 0xc248408d8006)) (q (w 0x25e001830e812b 0x183a04dc0030c11 0xc333409f8006 0x29600180fe8143) (w 0x1f1a053c0030ce9 0xc34d40a98006 0x2b600186e68157 0x1002012c0030049)))))) (q (q (q (q (q (w 0xc38f40af8006 0x2d6001833c8167 0x97205cc0030a85 0xc07340bd8006) (w 0x306001874e817f 0x1dc2061c0030e61 0xc3c040c78006 0x33600182308197)) (q (w 0x2da068c00302bd 0xc23e40b78006 0x356001879281a7 0x31206cc00310c9) (w 0xc07940c58006 0x37e00182fa81bb 0x261a070c00305f9 0xc08140e38006))) (q (q (w 0x39e00181ae81cb 0xc2074c0030905 0xc04840318006 0x3ae00181ac8123) (w 0x9e200ac0030029 0xc0a940ed8006 0x3ce00181a681e3 0x10e207bc00308ed)) (q (w 0xc1cb40f98006 0x266001809881fb 0x3ba07fc003053d 0xc03e40ef8006) (w 0x406001828480fb 0x48a081c00305bd 0xc1b441098006 0x44600183608217)))) (q (q (q (w 0x412089c0030971 0xc27341058006 0xd1c1a784c08007 0x45619789291306) (w 0x2aa04bc0d7012d 0x35e07680fd0212 0x17c04f80dd001d 0xe601c80ed01fa)) (q (w 0x22c407c80e7042e 0x3f603480f881bb 0x23cc06b83e711d9 0x37407e88f9017a) (w 0x35c04140dd801a 0xe2041c8b301ba 0x39c04180398422 0x104572408381f2))) (q (q (w 0x35c04180f9001a 0xe607380f90072 0x132a041c00d114d 0x3f943498b2f006e) (w 0x542e38bcd1526 0xde331803904f6 0x2222019c0330291 0xc445a80d78152)) (q (w 0x1bd42a8803281bb 0x37c07180b88067 0x171c15d8033112a 0x20c5a986e30716) (w 0x2252019c039002a 0xdf44bf800317b6 0x9ec26a8875006a 0xa0c5a986e30066))))) (q (q (q (q (w 0xe400a80831526 0x12942aa84de8067 0xd606d876b0626 0x2f42e389091d8e) (w 0x32cc65d40db8072 0x31e403280db135e 0x1f443da88050066 0x2d4c1418a930f9a)) (q (w 0xe404180150b8e 0x37c5988e508067 0x3264371805f014a 0x37c00180ef06fa) (w 0xcc1c588890dc6 0xd62e380348067 0x3b1c46c838d0229 0x19440287d1006a))) (q (q (w 0x13a463c87cd0f6a 0xa0c5a986f50b8e 0x5404180331526 0x236401a40a58072) (w 0x201403280a504f6 0x31e43e687d10f6a 0xcc5a982831526 0xe404180150b8e)) (q (w 0x20a019c8a901ba 0xdbc0194035800e 0x2c445540398106 0x1b7400a8d2d0e9a) (w 0xcc041803901c2 0x2c458a890a80cb 0x38436e801500ca 0x19601980830072)))) (q (q (q (w 0x23cc03283e7006d 0x3601980bd001a 0x2c436e8b151155 0x3400a803901c2) (w 0x3a4448400d8066 0x34452403391ba 0xde06888a4801b 0x34024809f0131)) (q (w 0x22ca01cc05f1152 0x44a01ac039006a 0x3405a808b01c2 0x24444400d806a) (w 0x2cc046800e806b 0x281c2a380948073 0x42401c83430062 0x17c01a808701da))) (q (q (w 0x10a01ac8a7001a 0x22a201cc05d01d6 0x48405c4035806a 0x42401c800f00a6) (w 0xe6371805f01da 0x223a01ac0351155 0x237c0048039010e 0x3401a88dd11c2)) (q (w 0x2f5c10f80808013 0xe741cc877d1252 0x17c15d82ef06fa 0x222201ac0150dc6) (w 0xd601a805381be 0x286a02ec00d1159 0x160444480e3016e 0xc201ac2bb006a))))))))) (q (q (q (q (q (q (q (w 0x317a032c0151976 0x2e144d7814d1556 0x162c01888ad0aa2 0x3400a8bdb00ca) (w 0x22944558009006a 0x3cc0ff40099152 0x3a01ac2510372 0x94407980eb05aa)) (q (w 0x2ac02540658212 0x944020810900ca 0x21c44440658012 0x194455800d01d2) (w 0x8da004c8a90012 0x2272032c8b50152 0x2445a80650152 0x95c02d82f88103))) (q (q (w 0x96c02f8089039e 0x28c415844a8107 0x19b45b38b9f2036 0x16fc494897706fe) (w 0x23c2043c6f50b12 0x244c00388970106 0x3a043c00d010e 0x244370811101de)) (q (w 0x24612d80831232 0xa942c480bb11e5 0x22240488589002a 0x21340784087810e) (w 0x1c270896b0222 0x21e043888f09b6 0x227404180b111ed 0x21c48e88e9002a)))) (q (q (q (w 0x23aa040c0090102 0x5dc45380130062 0x1c0407680c48107 0x20c490800909b6) (w 0x317a041c0090102 0x3abc2d4814d0a96 0x16240b98b9f1062 0x29b2043c6f50012)) (q (w 0x134044807504ae 0x16244bb805b0cc2 0x34076805f0e0e 0x21c47384e10012) (w 0x1d64004808109b6 0x2ba043c0830e0e 0x1dc36380d3080e 0x16c536820716de))) (q (q (w 0x17c02180750e0e 0x151c12b81cf01da 0x1340448ab7001a 0x10e076805f0012) (w 0x5cc0218cbb11ed 0x1d64043891d11d2 0x162404080830e0e 0x9448f40438012)) (q (w 0x15e02b804280b7 0x22d447a86dd07f9 0x2426d803b00ae 0x169a02bc0430486) (w 0x229c2a88589002a 0x3416b88f080ef 0x20e7bd80088103 0x2ac0e7806f008d))))) (q (q (q (q (w 0x20c1be808b05da 0x15c36e805f0486 0x194c0de40438086 0x341f6801b0032) (w 0x24009891d0a3a 0x6e03480fe8033 0x22d400980191139 0x1fa00cc0090086)) (q (w 0xddc27285f10326 0x162425389dd1e26 0x5dc09540578b7e 0x26cc3b2406f82e6) (w 0x3c4c02b82750e1a 0x3c6c03780578df6 0xca43be82671d5e 0x162448b8a9303a2))) (q (q (w 0x22ca03fc00d02e6 0x2403f80090026 0x23a400988ea80ff 0x2400c807f0027) (w 0x2a445a40198086 0x3c6c02b812a80ff 0xca47578a9304ce 0x1fc448817303a2)) (q (w 0x22d437b88dd0efa 0x162426d81770032 0x6600680090086 0x2e7c5ba8b5300a9) (w 0x5402ac5890dea 0x3dcc0de40578012 0x17c06f80cb00ea 0x25dc12580c30a8e)))) (q (q (q (w 0x15c44780e51252 0x6400480430b12 0x1540044075801a 0x10c03a88a502e6) (w 0x15c57240558032 0x2426d801900aa 0x189c06640198086 0x64006805b0a36)) (q (w 0x2b469880cc8087 0x10c00c87070a36 0x3c9c31380708087 0x1dc26d803b11ea) (w 0x6600480190086 0x1fa42d3854b1909 0x20449c87eb0162 0x1b94004858902e6))) (q (q (w 0x6445240438dea 0x15611b889c8033 0x19e400c80d11165 0x1b448b40198032) (w 0x3ea02bc00d122a 0x136c49086870526 0x1d742c4802901da 0xa600480190d02)) (q (w 0x6e02a801b1169 0x1bc4078791002d 0x31a419482670ec6 0x9ec26d805703a2) (w 0x54014801b0b12 0x229c00480190026 0x582009c00902ee 0x16247b38c3b0f86)))))) (q (q (q (q (q (w 0x17400bc6330dea 0x4e00980190012 0x5c0068bab1229 0x1a0401288b4802f) (w 0x6e00680130032 0x1c1c3ad851b0159 0x4c00c86810036 0x1fa407086868037)) (q (w 0x242c484db0076 0x6c00986e50032 0x2c7438eee804b 0xa402183848053) (w 0x6c01287070eb6 0x242c480130016 0x364009c0190d02 0x76c5258b648037))) (q (q (w 0x1a1c04780ab00be 0x22d42c4804900f6 0x4c00c800909b6 0x6c00b80258036) (w 0x25a00bc0090032 0x1fa4746805f0082 0x9400b86e519e2 0x162400c80130036)) (q (w 0x2ea2004c8ab0012 0x66463486c1094e 0xf82009c76b00f2 0x43c2548edd075a) (w 0x8c07a401783a2 0x6e1fc80088033 0x1092002c0051125 0x1a405089c703f6)))) (q (q (q (w 0x8e44d87470aea 0x8a002c0051201 0x166c45a80050152 0x50c45440058012) (w 0x16042f480588047 0xbc41be8929022a 0x37c549800301ee 0x17c00a86e3023e)) (q (w 0x8c00280090a1a 0x37ba001c8891152 0x143408f80df01c6 0xc01380058012) (w 0x15541fc88908007 0x8e004863f0292 0x3b4a001c0031111 0x48451e80a703aa))) (q (q (w 0x1f4046800f096a 0x17c37180ed0212 0xc40014025801a 0xa60428008804f) (w 0x70c07580630095 0x3e0558209001e 0x2ac00781210041 0x42407680090a12)) (q (w 0x1534189400f8716 0x8663d81890822 0xadc58286d1045d 0x142430882e907d2) (w 0xec01088ae8077 0xa0c5498c790fa2 0x1fac0048029002a 0x174001800f0dea))))) (q (q (q (q (w 0x1b3c0124003804e 0xc452400f91d6 0xc24280088007 0x98c1d540039152) (w 0x5409a839d00c2 0xbb41be82f1021a 0x17c07686e103aa 0xe00188b08043)) (q (w 0x9644483a70011 0x129c19480790d81 0x5d44cb8f170f9a 0x22bc2df804f061a) (w 0x1fac00a80210506 0xc402e80030dea 0x11a010c025006e 0x844594025809a))) (q (q (w 0xc403280028043 0x240158888804f 0xc00388a700a6 0x3c5c19480128057) (w 0x1742df804f02ea 0x1f443e680030dea 0x6600c87648027 0x205400980171b92)) (q (w 0x62009c7d30f9a 0x1f346e48815002e 0x4a00bc1d10fa6 0x540e88a930506) (w 0x9c37a87eb0056 0xc02e8021000e 0x40c11981bc8027 0x34026816b020a)))) (q (q (q (w 0x22cc00980368033 0x8600480510027 0x1ba4361809b1169 0x24290874d0c4e) (w 0x379c6aa40278026 0x107c008844113da 0x189c013870704a6 0xc26d8521092a)) (q (w 0x24009874d0016 0xe458800d0042 0x153433586691f49 0x5244358a091122) (w 0x225c31980230036 0x35c45a88a9000a 0x16018800d0006 0x2aac7b38aa3007d))) (q (q (w 0xa0c52f805d0c66 0x54001838b0072 0x22b2008c0050dea 0x133443a8029079e) (w 0x2a4c13d839f068e 0xc0088005002a 0x238a002c8a9001a 0x46006859b0192)) (q (w 0x42c05f80730069 0x1b8c0608093001e 0x2c9c001400f81da 0x2294016891a8027) (w 0x3c0e081d50026 0x1400481070022 0x14fc1be8066801f 0x2c14049803d05ea))))))) (q (q (q (q (q (w 0x14247248413198a 0x17c00186810012 0x17c47582d30dc6 0x166c01781070dc6) (w 0x17a414485c5043a 0xf5c00186810dca 0x1400880130382 0x24a00dc00d0012)) (q (w 0x35402480bf008a 0x17cc00981c10036 0x41c37186630b7e 0x140088003001e) (w 0x234067400f8012 0x2428483e9160a 0x97c1af801180be 0x229401680491236))) (q (q (w 0x24083805f001e 0x38461e400f800a 0x41c00788b5022e 0x22ba007c0050012) (w 0x198c45280490022 0x18cc504886b0686 0xc007800500ba 0x21b445a40059152)) (q (w 0x7404e400f800a 0x11ec1df8a770002 0x1e24494838d0d2a 0x1f4421f880b105a) (w 0x166c4118c9102d2 0xd3c1a38009000e 0x3c31986f512d2 0x1aa000c003000a)))) (q (q (q (w 0x3d9c1a18001031e 0x17431981491412 0x3c37a800301da 0x1340814001802a) (w 0x63c03580df1122 0x1f3400b87c111a2 0xd0c1a38a9307ce 0x413d84cd073e)) (q (w 0x1c001805f002a 0x223a000c00f000a 0x17c012401181b2 0x28241a188a701da) (w 0x1c001805d0c66 0x42009c00f000a 0x8a2008c03301fe 0x640818183031e))) (q (q (w 0xc00480d9009a 0x1c00888a700be 0x151c61d83430002 0x14009805d1556) (w 0x208a000c003001e 0x136406383b9031e 0xc2b7804d003e 0x22ca003c0090a2e)) (q (w 0x33cc45a40018002 0x436e80e10012 0x242908100801f 0x22b2008c0010dba) (w 0xdf417681c1164e 0x1b74070805f156a 0x3400780030002 0x244407080068027))))) (q (q (w 0x3c000800b0026 0x5543884007801a 0x2444319800711e6 0x400580050026) (w 0x44001800f0dea 0x14840d54003801a 0x2392002c0010012 0x2c00180050026)) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h63 h64 h78 h79 h91 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1037,(R u100 Z1855 100),Z2644⟩,⟨⟨(R u100 Z183 100),Z3911,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1203,(R u100 Z2043 100),Z2859⟩,⟨⟨Z500,Z4129,Z500,Z500⟩,(R u91 Z1426 91),Z2250,(R u121 Z3138 121)⟩,⟨(R u78 Z817 78),(R u63 Z1562 63),Z2382,Z3376⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),(R u101 Z1891 101),(R u100 Z2687 100)⟩,⟨⟨Z333,(R (R Z3963 u15 15) u79 79),Z333,Z333⟩,Z1227,(R u57 Z2067 57),Z2895⟩,⟨⟨(R u91 Z554 91),Z4165,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u21 Z1449 21),(R u100 Z2266 100),Z3193⟩,⟨(R Z904 u17 17),Z1635,Z2444,Z3430⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3752,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1132 21),(R u101 Z1937 101),Z2771⟩,⟨⟨(R u1 Z414 1),Z4026,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1288,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z614,Z1496,(R u101 Z2317 101),Z3301⟩,⟨Z936,(R (R Z1735 u33 33) u36 36),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3501⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,Z1180,(R u101 Z1987 101),Z2806⟩,⟨⟨Z474,Z4070,Z474,Z474⟩,(R Z1340 u122 122),Z2185,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u78 Z718 78),Z1530,Z2358,Z3318⟩,⟨Z990,(R (R Z1788 u33 33) u36 36),(R Z2589 u122 122),Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1041,(R u100 Z1862 100),Z2675⟩,⟨⟨Z188,(R (R Z3919 u15 15) u79 79),Z188,Z188⟩,Z1215,Z2047,Z2875⟩,⟨⟨(R u78 Z504 78),Z4134,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u91 Z1430 91),(R u100 Z2254 100),Z3166⟩,⟨Z822,(R (R Z1603 u79 79) u127 127),(R u63 Z2388 63),Z3388⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3692,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1102 u150 150),(R u37 Z1906 37),Z2691⟩,⟨⟨Z371,(R (R Z3971 u15 15) u79 79),Z371,Z371⟩,Z1232,(R u57 Z2080 57),Z2906⟩,⟨Z566,(R u21 Z1458 21),Z2272,(R Z3206 u122 122)⟩,⟨Z921,Z1650,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3449⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3757,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1143 21),Z1958,(R Z2778 u53 53)⟩,⟨⟨(R Z429 u137 137),Z4032,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1305,Z2144,(R u121 Z2938 121)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1507,Z2330,Z3305⟩,⟨(R (R Z957 u17 17) u27 27),(R u100 Z1752 100),Z2547,Z3517⟩⟩,⟨⟨⟨Z155,Z3854,Z155,Z155⟩,Z1189,(R u101 Z1999 101),(R u63 Z2814 63)⟩,⟨⟨(R Z481 u14 14),Z4076,(R Z481 u14 14),(R Z481 u14 14)⟩,(R u91 Z1381 91),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3099 u122 122)⟩,⟨(R u78 Z722 78),Z1537,(R u78 Z2365 78),Z3323⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z1799 100),Z2594,Z3598⟩⟩⟩,⟨⟨⟨⟨Z35,Z3645,Z35,Z35⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z1868 100),(R u100 Z2679 100)⟩,⟨⟨(R u78 Z284 78),Z3929,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1219,Z2051,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z521,Z4141,Z521,Z521⟩,Z1434,(R u100 Z2258 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z894,Z1614,(R Z2404 u15 15),Z3417⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3701,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1107 85),(R u37 Z1911 37),Z2753⟩,⟨⟨Z400,(R (R Z3977 u15 15) u79 79),Z400,Z400⟩,(R u57 Z1254 57),(R u121 Z2100 121),Z2910⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1470 u157 157),(R u37 Z2284 37),(R u63 Z3225 63)⟩,⟨Z925,Z1655,Z2482,Z3488⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),(R u37 Z1969 37),Z2793⟩,⟨⟨(R u65 Z447 65),Z4041,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2164 u122 122),(R u121 Z2942 121)⟩,⟨(R u78 Z651 78),Z1518,Z2341,Z3309⟩,⟨Z969,Z1757,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3524⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z3897 u15 15) u79 79),(R u100 Z174 100),(R u100 Z174 100)⟩,Z1194,Z2020,(R Z2829 u53 53)⟩,⟨⟨Z489,Z4116,Z489,Z489⟩,(R u91 Z1391 91),Z2209,(R Z3104 u122 122)⟩,⟨Z795,Z1541,Z2369,Z3328⟩,⟨Z1017,Z1810,Z2613,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1875 37),(R u100 Z2683 100)⟩,⟨⟨(R Z296 u69 69),Z3933,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1223,(R u100 Z2056 100),Z2888⟩,⟨⟨Z542,Z4150,Z542,Z542⟩,Z1439,Z2262,(R (R Z3183 u58 58) u190 190)⟩,⟨Z899,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2434 u79 79) u127 127),Z3424⟩⟩,⟨⟨⟨Z88,Z3745,Z88,Z88⟩,(R u85 Z1112 85),(R u101 Z1932 101),Z2767⟩,⟨⟨Z404,Z4019,Z404,Z404⟩,(R u121 Z1271 121),(R Z2112 u97 97),(R u57 Z2925 57)⟩,⟨Z600,(R u85 Z1487 85),(R u101 Z2304 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z929,Z1712,Z2486,Z3495⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),(R u37 Z1974 37),Z2797⟩,⟨⟨Z462,Z4047,Z462,Z462⟩,(R Z1336 u122 122),(R Z2169 u122 122),(R u121 Z3027 121)⟩,⟨(R u78 Z702 78),(R Z1525 u14 14),(R Z2352 u14 14),(R Z3313 u127 127)⟩,⟨(R u91 Z980 91),Z1782,Z2574,Z3548⟩⟩,⟨⟨⟨Z178,Z3907,Z178,Z178⟩,Z1199,Z2031,Z2851⟩,⟨⟨(R u78 Z496 78),Z4122,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u91 Z1422 91),Z2219,(R u57 Z3112 57)⟩,⟨(R (R Z801 u14 14) u15 15),(R u78 Z1545 78),(R u78 Z2373 78),Z3357⟩,⟨Z1029,(R u100 Z1846 100),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1038,(R u100 Z1857 100),Z2645⟩,⟨⟨(R u100 Z185 100),Z3914,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1206,(R u100 Z2044 100),Z2862⟩,⟨⟨Z501,Z4130,Z501,Z501⟩,(R u91 Z1427 91),(R u100 Z2251 100),(R u121 Z3150 121)⟩,⟨(R u78 Z818 78),(R (R Z1574 u15 15) u27 27),Z2383,Z3380⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),(R u101 Z1895 101),Z2688⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R (R Z3964 u15 15) u79 79),(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,Z1228,(R u57 Z2070 57),Z2896⟩,⟨(R u91 Z558 91),(R u21 Z1452 21),(R u100 Z2267 100),Z3198⟩,⟨(R Z906 u17 17),Z1640,Z2450,Z3441⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3753,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R Z2774 u53 53)⟩,⟨⟨(R u1 Z415 1),Z4027,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1293,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨Z615,Z1500,(R u101 Z2320 101),Z3302⟩,⟨Z942,(R u100 Z1749 100),(R u121 Z2516 121),Z3503⟩⟩,⟨⟨⟨Z146,Z3823,Z146,Z146⟩,Z1182,(R u101 Z1995 101),(R u63 Z2811 63)⟩,⟨⟨Z475,Z4071,Z475,Z475⟩,(R u91 Z1370 91),Z2188,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u78 Z719 78),(R u78 Z1532 78),(R u78 Z2359 78),Z3319⟩,⟨Z992,(R u100 Z1796 100),(R Z2591 u122 122),Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1044 21),(R u100 Z1865 100),(R u100 Z2676 100)⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z3922,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,Z1216,(R u100 Z2048 100),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z505,Z4137,Z505,Z505⟩,Z1431,Z2255,Z3167⟩,⟨Z823,Z1606,(R u63 Z2390 63),Z3412⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1103 85),(R u37 Z1907 37),(R u100 Z2692 100)⟩,⟨⟨(R Z374 u136 136),(R (R Z3972 u15 15) u79 79),(R Z374 u136 136),(R Z374 u136 136)⟩,Z1235,(R Z2086 u33 33),Z2907⟩,⟨Z567,(R u21 Z1461 21),Z2276,(R Z3207 u122 122)⟩,⟨Z922,Z1651,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3469⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3765,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1144 21),(R u37 Z1959 37),Z2790⟩,⟨⟨(R u65 Z434 65),Z4035,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2147,(R u121 Z2939 121)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1511,Z2332,Z3306⟩,⟨(R (R Z958 u17 17) u27 27),(R u100 Z1753 100),Z2548,Z3519⟩⟩,⟨⟨⟨Z158,Z3866,Z158,Z158⟩,Z1191,(R u101 Z2000 101),(R u63 Z2815 63)⟩,⟨⟨(R Z484 u14 14),Z4077,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u91 Z1388 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3100 u122 122)⟩,⟨(R u78 Z723 78),(R u78 Z1538 78),Z2366,Z3325⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u100 Z1800 100),Z2606,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1060 85),(R u100 Z1869 100),Z2680⟩,⟨⟨(R u78 Z287 78),Z3930,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1220,Z2052,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z533 u15 15) u27 27),Z4144,(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,Z1435,Z2259,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z896,Z1620,Z2409,Z3418⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3703,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1108 85),(R u37 Z1913 37),Z2764⟩,⟨⟨Z401,(R (R Z3978 u15 15) u79 79),Z401,Z401⟩,(R (R Z1256 u17 17) u27 27),(R u121 Z2102 121),Z2911⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1475 85),(R u37 Z2287 37),(R u63 Z3226 63)⟩,⟨Z926,Z1656,Z2483,Z3489⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1159 85),(R u37 Z1970 37),Z2794⟩,⟨⟨(R u65 Z450 65),Z4042,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1325,(R Z2166 u122 122),(R u121 Z2943 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1521 u14 14),Z2343,Z3310⟩,⟨(R u91 Z970 91),Z1758,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3525⟩⟩,⟨⟨⟨Z175,Z3900,Z175,Z175⟩,Z1195,Z2021,Z2838⟩,⟨⟨(R u78 Z491 78),Z4117,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u91 Z1392 91),Z2211,Z3105⟩,⟨Z796,(R u78 Z1542 78),(R u78 Z2370 78),Z3351⟩,⟨Z1018,Z1811,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3665,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1076,(R u37 Z1879 37),Z2684⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z3936,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,Z1224,Z2057,Z2889⟩,⟨⟨(R u91 Z546 91),Z4152,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1440,(R u100 Z2263 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z900,(R (R Z1630 u64 64) u160 160),Z2435,Z3425⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3746,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1129,(R u101 Z1933 101),Z2768⟩,⟨⟨Z405,Z4023,Z405,Z405⟩,(R u121 (R u91 Z1274 91) 121),Z2117,(R u57 Z2926 57)⟩,⟨Z607,(R u85 Z1488 85),(R u101 Z2310 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z930 u81 81),Z1729,Z2487,Z3496⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1169 85),(R Z1983 u167 167),(R Z2802 u117 117)⟩,⟨⟨Z463,Z4048,Z463,Z463⟩,(R Z1337 u122 122),Z2170,(R u121 Z3028 121)⟩,⟨(R u78 Z708 78),(R Z1526 u14 14),(R Z2353 u14 14),(R Z3314 u127 127)⟩,⟨(R u91 Z982 91),Z1785,Z2579,Z3550⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3908,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1200,(R Z2033 u36 36),(R (R Z2853 u117 117) u127 127)⟩,⟨⟨(R u78 Z497 78),Z4124,(R u78 Z497 78),(R u78 Z497 78)⟩,(R u91 Z1423 91),Z2220,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u78 Z814 78),(R u78 Z1546 78),(R u78 Z2374 78),Z3359⟩,⟨Z1030,(R u100 Z1847 100),Z2639,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1039,(R u100 Z1858 100),Z2646⟩,⟨⟨(R u100 Z186 100),Z3915,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1213,Z2045,Z2863⟩,⟨⟨(R u78 Z502 78),Z4131,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u91 Z1428 91),Z2252,(R (R Z3155 u117 117) u127 127)⟩,⟨(R u78 Z819 78),(R u91 Z1580 91),(R u63 Z2385 63),Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1083 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u100 Z2689 100)⟩,⟨⟨Z353,(R (R Z3966 u15 15) u79 79),Z353,Z353⟩,Z1230,(R u57 Z2074 57),Z2899⟩,⟨(R Z560 u79 79),(R u21 Z1455 21),Z2268,Z3204⟩,⟨(R Z908 u17 17),Z1641,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3443⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3755,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1140 21),(R u101 Z1941 101),(R Z2776 u53 53)⟩,⟨⟨(R u1 Z420 1),Z4030,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1294,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨Z616,Z1501,Z2325,Z3303⟩,⟨Z943,(R u100 Z1750 100),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3505⟩⟩,⟨⟨⟨Z149,Z3824,Z149,Z149⟩,Z1187,(R u101 Z1996 101),Z2812⟩,⟨⟨Z479,Z4072,Z479,Z479⟩,(R u91 Z1372 91),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3052⟩,⟨(R u78 Z720 78),Z1533,Z2361,Z3321⟩,⟨Z995,(R u100 Z1797 100),(R Z2592 u122 122),Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1046 21),(R u100 Z1866 100),Z2677⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z3923,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1217,(R u100 Z2049 100),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,Z1432,Z2256,Z3168⟩,⟨(R Z828 u79 79),Z1608,(R u63 Z2394 63),Z3413⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),(R u37 Z1908 37),(R u100 Z2693 100)⟩,⟨⟨(R Z375 u136 136),(R (R Z3973 u15 15) u79 79),(R Z375 u136 136),(R Z375 u136 136)⟩,(R u57 Z1242 57),(R u121 Z2093 121),Z2908⟩,⟨Z570,(R u21 Z1462 21),(R u37 Z2278 37),(R Z3209 u122 122)⟩,⟨Z923,Z1653,Z2478,Z3471⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3769,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1154 u151 151),(R u37 Z1960 37),Z2791⟩,⟨⟨(R u65 Z441 65),Z4039,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2152,(R u121 Z2940 121)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1513,Z2335,Z3307⟩,⟨(R (R Z962 u17 17) u27 27),(R u100 Z1754 100),Z2551,Z3521⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3868,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1192,Z2011,(R u63 Z2823 63)⟩,⟨⟨(R u78 Z486 78),Z4114,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u91 Z1389 91),Z2205,(R Z3101 u122 122)⟩,⟨Z777,Z1539,Z2367,Z3326⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u100 Z1801 100),Z2607,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1062 85),(R u100 Z1870 100),(R u100 Z2681 100)⟩,⟨⟨(R u78 Z288 78),Z3931,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1221,(R u100 Z2054 100),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4145,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,Z1437,(R u100 Z2260 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z897,(R (R Z1627 u28 28) u160 160),Z2413,Z3420⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3742,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),(R u37 Z1914 37),Z2765⟩,⟨⟨Z402,(R (R Z3979 u15 15) u79 79),Z402,Z402⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2106 121),(R u57 Z2923 57)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1481 85),(R u37 Z2290 37),(R u63 Z3227 63)⟩,⟨Z927,Z1657,Z2484,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),(R u37 Z1971 37),Z2795⟩,⟨⟨Z455,Z4043,Z455,Z455⟩,Z1328,(R Z2167 u122 122),(R u121 Z2944 121)⟩,⟨(R u78 Z700 78),(R Z1523 u14 14),Z2346,(R Z3311 u127 127)⟩,⟨(R u91 Z971 91),(R Z1763 u97 97),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3545⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3901,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1196,Z2025,Z2839⟩,⟨⟨(R u78 Z492 78),Z4120,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u91 Z1393 91),Z2217,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z797,(R u78 Z1543 78),(R u78 Z2371 78),Z3352⟩,⟨Z1026,(R Z1817 u97 97),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3666,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1077 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u100 Z2685 100)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3937,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1225,Z2061,Z2893⟩,⟨⟨Z547,Z4162,Z547,Z547⟩,Z1446,(R u100 Z2264 100),Z3188⟩,⟨Z901,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2437,Z3427⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3747,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1130 21),(R u101 Z1934 101),Z2769⟩,⟨⟨(R u1 Z408 1),Z4024,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 (R u91 Z1277 91) 121),Z2124,(R u57 Z2927 57)⟩,⟨Z612,(R u85 Z1490 85),(R u101 Z2313 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z932 u81 81),Z1732,Z2488,Z3498⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3818,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R u101 Z1985 101),(R Z2803 u117 117)⟩,⟨⟨Z469,Z4068,Z469,Z469⟩,(R Z1338 u122 122),Z2181,(R u121 (R u91 Z3029 91) 121)⟩,⟨(R u78 Z709 78),Z1527,(R Z2354 u14 14),(R Z3315 u127 127)⟩,⟨(R Z985 u81 81),(R (R Z1786 u33 33) u36 36),Z2586,Z3551⟩⟩,⟨⟨⟨Z181,Z3909,Z181,Z181⟩,Z1201,(R Z2034 u36 36),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R u78 Z498 78),Z4125,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u91 Z1424 91),Z2221,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u78 Z815 78),Z1553,(R u78 Z2375 78),Z3372⟩,⟨Z1031,(R u100 Z1849 100),Z2641,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3637,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1040,(R u100 Z1859 100),Z2674⟩,⟨⟨(R u100 Z187 100),Z3916,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1214,Z2046,Z2869⟩,⟨⟨(R u78 Z503 78),Z4133,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u91 Z1429 91),Z2253,Z3158⟩,⟨Z820,(R u91 Z1584 91),Z2387,Z3384⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1085 21),Z1905,(R u100 Z2690 100)⟩,⟨⟨Z370,(R (R Z3970 u15 15) u79 79),Z370,Z370⟩,Z1231,(R u57 Z2076 57),Z2901⟩,⟨Z565,(R u21 Z1456 21),(R u100 Z2269 100),(R Z3205 u122 122)⟩,⟨Z920,Z1642,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3446⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),Z1957,(R Z2777 u53 53)⟩,⟨⟨(R u1 Z421 1),Z4031,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1296,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨Z617,Z1504,Z2329,Z3304⟩,⟨Z946,(R u100 Z1751 100),Z2541,Z3506⟩⟩,⟨⟨⟨Z152,Z3825,Z152,Z152⟩,Z1188,(R u101 Z1998 101),Z2813⟩,⟨⟨(R Z480 u14 14),Z4075,(R Z480 u14 14),(R Z480 u14 14)⟩,(R u91 Z1375 91),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3097⟩,⟨(R u78 Z721 78),(R u78 Z1536 78),(R u78 Z2362 78),Z3322⟩,⟨Z1001,(R u100 Z1798 100),(R Z2593 u122 122),Z3561⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3644,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1050 21),(R u100 Z1867 100),Z2678⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z3925,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1218,(R u100 Z2050 100),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z516,Z4139,Z516,Z516⟩,Z1433,(R u100 Z2257 100),Z3178⟩,⟨Z883,Z1609,(R u63 Z2399 63),Z3415⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3697,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),(R u37 Z1910 37),Z2695⟩,⟨⟨(R Z376 u136 136),(R (R Z3974 u15 15) u79 79),(R Z376 u136 136),(R Z376 u136 136)⟩,(R u57 Z1245 57),(R u121 Z2096 121),Z2909⟩,⟨Z576,(R u21 Z1464 21),(R u37 Z2281 37),(R Z3210 u122 122)⟩,⟨Z924,Z1654,Z2480,Z3475⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),(R u37 Z1961 37),Z2792⟩,⟨⟨(R u65 Z443 65),Z4040,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2154,(R u121 Z2941 121)⟩,⟨(R u78 Z650 78),Z1515,Z2340,Z3308⟩,⟨(R u91 Z967 91),Z1755,Z2560,Z3522⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3895,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1193,Z2019,(R u63 Z2824 63)⟩,⟨⟨Z488,Z4115,Z488,Z488⟩,(R u91 Z1390 91),Z2207,(R Z3102 u122 122)⟩,⟨Z794,(R u78 Z1540 78),(R u78 Z2368 78),Z3327⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1808,Z2610,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),(R u37 Z1873 37),Z2682⟩,⟨⟨(R u78 Z291 78),Z3932,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1222,(R u100 Z2055 100),Z2887⟩,⟨⟨(R u91 Z541 91),Z4146,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1438,Z2261,(R (R Z3182 u64 64) u190 190)⟩,⟨Z898,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2432 u79 79) u127 127),Z3422⟩⟩,⟨⟨⟨Z87,Z3743,Z87,Z87⟩,(R u85 Z1111 85),(R Z1931 u166 166),Z2766⟩,⟨⟨Z403,Z4017,Z403,Z403⟩,(R u121 Z1268 121),(R u121 Z2109 121),(R u57 Z2924 57)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1482 85),(R Z2299 u173 173),(R u63 Z3231 63)⟩,⟨Z928,Z1658,Z2485,Z3493⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3814,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1167 85),(R u37 Z1972 37),Z2796⟩,⟨⟨Z459,Z4046,Z459,Z459⟩,Z1331,(R Z2168 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u78 Z701 78),(R Z1524 u14 14),(R Z2351 u14 14),(R Z3312 u127 127)⟩,⟨Z972,Z1765,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3546⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3903,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1197,Z2026,Z2842⟩,⟨⟨Z495,Z4121,Z495,Z495⟩,(R u91 Z1421 91),Z2218,(R u57 Z3111 57)⟩,⟨(R (R Z799 u14 14) u15 15),Z1544,Z2372,Z3353⟩,⟨Z1027,(R u100 Z1845 100),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3668,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u101 Z1889 101),Z2686⟩,⟨⟨Z332,Z3938,Z332,Z332⟩,Z1226,Z2064,Z2894⟩,⟨⟨(R u91 Z548 91),Z4163,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1447,Z2265,Z3192⟩,⟨Z903,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2439,Z3428⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3749,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1131 21),(R u101 Z1936 101),Z2770⟩,⟨⟨(R u1 Z411 1),Z4025,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1280 121),Z2135,(R u57 Z2928 57)⟩,⟨Z613,(R u85 Z1493 85),(R u101 Z2316 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z934 u81 81),(R (R Z1734 u33 33) u36 36),(R u57 Z2490 57),Z3500⟩⟩,⟨⟨⟨Z139,Z3820,Z139,Z139⟩,(R u85 Z1171 85),(R u101 Z1986 101),(R Z2804 u117 117)⟩,⟨⟨Z473,Z4069,Z473,Z473⟩,(R Z1339 u122 122),Z2183,(R u121 Z3039 121)⟩,⟨(R u78 Z710 78),(R u78 Z1529 78),Z2356,Z3317⟩,⟨Z989,(R (R Z1787 u33 33) u36 36),(R Z2588 u122 122),Z3553⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3910,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1202,(R u100 Z2042 100),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z499,Z4126,Z499,Z499⟩,(R u91 Z1425 91),Z2222,(R u121 Z3137 121)⟩,⟨(R u78 Z816 78),(R u63 Z1557 63),Z2376,Z3373⟩,⟨Z1036,(R u100 Z1853 100),Z2642,Z3613⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
