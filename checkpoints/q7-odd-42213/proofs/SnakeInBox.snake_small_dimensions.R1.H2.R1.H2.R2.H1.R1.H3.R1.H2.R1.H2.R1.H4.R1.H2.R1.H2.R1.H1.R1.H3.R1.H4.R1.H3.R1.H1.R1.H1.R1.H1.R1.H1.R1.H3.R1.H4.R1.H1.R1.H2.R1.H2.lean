import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2637238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16912769148) (lf 57349) (lf 57349)) (lf 123705863938201) (lf 647245) (lf 2056315)) (node (node (lf 756688309946753156) (lf 15302656096) (lf 756688309946753156) (lf 756688309946753156)) (lf 1417261) (lf 14698602707) (lf 3326211)) (node (lf 86321931657349) (lf 846776247694688404) (lf 15101305051) (lf 3522881)) (node (lf 14698127515) (lf 139100906021021) (lf 130307497435301) (lf 117657408552976))) (node (node (node (lf 872488965) (lf 100067638165556) (lf 872488965) (lf 872488965)) (lf 125905692598437) (lf 7315496973) (lf 1711436586065559612)) (node (node (lf 113809185431687) (lf 17047535742) (lf 113809185431687) (lf 113809185431687)) (lf 1433647) (lf 52232641470487) (lf 3277079)) (node (lf 47832446984211) (lf 828762948696850582) (lf 53332690034775) (lf 3473751)) (node (lf 103914386186389) (lf 69823216705591) (lf 876643) (lf 123155503644696))) (node (node (node (lf 1543577607) (lf 15302311990) (lf 1543577607) (lf 1543577607)) (lf 127004935774343) (lf 14027448519) (lf 1720444884831944766)) (node (lf 7674638247921714299016) (lf 1450033) (lf 16711885015) (lf 3309861)) (node (lf 12282159239) (lf 1116994424494424216) (lf 17114603743) (lf 3285391)) (node (lf 14966841505) (lf 175926021586976) (lf 1957999) (lf 15302098972))) (node (node (node (lf 1122313) (lf 1925187) (lf 1122313) (lf 1122313)) (lf 828759099802173576) (lf 794705) (lf 141304359002337)) (node (lf 7748434236364146507923) (lf 12550856883) (lf 16846135515) (lf 3359031)) (node (lf 101715094446217) (lf 9224227824150620029082) (lf 123710025212121) (lf 3441021)) (node (lf 2214830105) (lf 1026932878448541828) (lf 1007667) (lf 1597603)))) (node (node (node (node (lf 9518817198302440767492) (lf 12215189558) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 303139) (lf 1679555) (lf 8523833435)) (node (node (lf 86321394720901) (lf 16644833376) (lf 86321394720901) (lf 86321394720901)) (lf 7315234829) (lf 14564352149) (lf 3514795)) (node (lf 12147957909) (lf 1396149973036711974) (lf 139103053766813) (lf 3424585)) (node (lf 14698111123) (lf 139100905906333) (lf 1062975421309026468) (lf 16644177936))) (node (node (node (lf 2483200005) (lf 123157382692916) (lf 2483200005) (lf 2483200005)) (lf 125906229502117) (lf 15906513101) (lf 139105067180221)) (node (node (lf 11745222791) (lf 16913358972) (lf 11745222791) (lf 11745222791)) (lf 7449468967) (lf 1540278906820018198) (lf 3473689)) (node (lf 10268893331) (lf 101717107974297) (lf 69825498701903) (lf 3277149)) (node (lf 121508719730829) (lf 140200551866551) (lf 1925347) (lf 15771828248))) (node (node (node (lf 2617368583) (lf 16644489270) (lf 2617368583) (lf 2617368583)) (lf 6715398561535624495238) (lf 14966972615) (lf 141304358985919)) (node (lf 1204243) (lf 97318524493969) (lf 136903762043033) (lf 3326247)) (node (lf 7896026202252887867526) (lf 4228341787) (lf 140202699579599) (lf 3482023)) (node (lf 14966546575) (lf 581699) (lf 140203773452495) (lf 16644276252))) (node (node (node (lf 1140924421) (lf 16912449603) (lf 1140924421) (lf 1140924421)) (lf 385059) (lf 123709085573265) (lf 141304291885280)) (node (lf 29139004465171) (lf 1482805) (lf 14698569883) (lf 3522871)) (node (lf 6789122479188201341064) (lf 8389107771) (lf 141302345474257) (lf 3359103)) (node (lf 6509830173) (lf 127008023109831) (lf 2056403) (lf 15033720928)))) (node (node (node (node (lf 1597573) (lf 15033761888) (lf 1597573) (lf 1597573)) (lf 1351843) (lf 1794255) (lf 16980598971)) (node (node (lf 112710479126669) (lf 1867883) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 14832836757) (lf 3293453)) (node (lf 12147925125) (lf 11437260579116744491030) (lf 123709890863261) (lf 3244363)) (node (lf 51129237020685) (lf 1135011022429847708) (lf 131407143297191) (lf 10200834072))) (node (node (node (lf 13221568645) (lf 15772057652) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 13758931085) (lf 1153060609606910172)) (node (node (lf 1187857) (lf 17047683198) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 122609976631495) (lf 3195163)) (node (lf 12282175639) (lf 136901614297241) (lf 123710025195735) (lf 3375457)) (node (lf 8117414157133615939724) (lf 17114325175) (lf 8389500973) (lf 10469269532))) (node (node (node (lf 10134560903) (lf 14362894422) (lf 10134560903) (lf 10134560903)) (lf 101716705222823) (lf 16040714383) (lf 140204578824383)) (node (lf 10134659219) (lf 3691421747) (lf 136904298930329) (lf 3260715)) (node (lf 1261025489527685140) (lf 12685107379) (lf 9371954918371161194702) (lf 3539315)) (node (lf 14966841487) (lf 1630403) (lf 1076488969238724782) (lf 1376419))) (node (node (node (lf 92918464454791) (lf 123159664394326) (lf 92918464454791) (lf 92918464454791)) (lf 1433773) (lf 123159329751184) (lf 3187075)) (node (lf 29139004465157) (lf 1387137825643986964) (lf 53332555816989) (lf 3277119)) (node (lf 7969822190145161576584) (lf 8389107765) (lf 9445746397716005191840) (lf 3473791)) (node (lf 6509830161) (lf 1035945575865442498) (lf 1728691) (lf 1884323)))) (node (node (node (node (lf 1335443) (lf 1925288) (lf 1335443) (lf 1335443)) (lf 1351717) (lf 1679437) (lf 9372081034554964132026)) (node (node (lf 112711552966797) (lf 1884267) (lf 112711552966797) (lf 112711552966797)) (lf 12684992653) (lf 118761350267028) (lf 3277077)) (node (lf 47830433718291) (lf 101717107859607) (lf 16980353181) (lf 3457357)) (node (lf 85837127663781805736230924) (lf 8523341883) (lf 130857387475110) (lf 100065759117336))) (node (node (node (lf 13221666949) (lf 12214362166) (lf 13221666949) (lf 13221666949)) (lf 96218610196615) (lf 1695823) (lf 1153060608667254972)) (node (lf 114908697059469) (lf 12819226767) (lf 972895731106496662) (lf 3490077)) (node (lf 118209782161559) (lf 136901614182553) (lf 140202833862871) (lf 3490145)) (node (lf 10805764239) (lf 4228358177) (lf 139104127393965) (lf 100066027552796))) (node (node (node (lf 11208417415) (lf 1867971) (lf 11208417415) (lf 11208417415)) (lf 6789194545579406164104) (lf 663631) (lf 1153061709118423230)) (node (lf 10403111059) (lf 3691405331) (lf 6376087579) (lf 3391797)) (node (lf 101715094462613) (lf 12819325083) (lf 1585320401457348640) (lf 3219847)) (node (lf 999903581619568782) (lf 15369609413) (lf 909361) (lf 12215148598))) (node (node (node (lf 92919001325701) (lf 15772336214) (lf 92919001325701) (lf 92919001325701)) (lf 1532079) (lf 5839151123) (lf 3252619)) (node (lf 10268876947) (lf 101716973625493) (lf 68725987057693) (lf 3408193)) (node (lf 1270064576834273307) (lf 68723570810925) (lf 1859683) (lf 85771570872336)) (node (lf 10805780625) (lf 4765294601) (lf 17181909176) (lf 1925283))))) (node (node (node (node (node (lf 155653) (lf 17046683683) (lf 155653) (lf 155653)) (lf 123705863938193) (lf 745549) (lf 8523849851)) (node (node (lf 1155085) (lf 15436873824) (lf 1155085) (lf 1155085)) (lf 3288703013) (lf 14430134419) (lf 3350935)) (node (lf 99516339658901) (lf 846777897163456660) (lf 123709890977949) (lf 3547567)) (node (lf 120407060603027) (lf 103915996946589) (lf 129757741859012) (lf 123154966773776))) (node (node (node (lf 1409359877) (lf 12080144436) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 100344827939109294114897932) (lf 1711436585126035516)) (node (node (lf 11745239183) (lf 2031723) (lf 11745239183) (lf 11745239183)) (lf 3288719399) (lf 52232641372183) (lf 3375385)) (node (lf 47832446984199) (lf 855785096552431766) (lf 69825498701915) (lf 3490135)) (node (lf 121508719730843) (lf 69823216672815) (lf 1007723) (lf 15302066200))) (node (node (node (lf 2617319431) (lf 15436529718) (lf 2617319431) (lf 2617319431)) (lf 127005875364007) (lf 14966989007) (lf 1720444884026638398)) (node (lf 7674638256168252850316) (lf 401455) (lf 14564384921) (lf 3211559)) (node (lf 14429642887) (lf 1531963) (lf 140202699612375) (lf 3342703)) (node (lf 10403111055) (lf 175925887369248) (lf 8523735119) (lf 15436316700))) (node (node (node (lf 13745036271623) (lf 1597547) (lf 13745036271623) (lf 13745036271623)) (lf 828759099802157192) (lf 6510223377) (lf 141304358969569)) (node (lf 1220629) (lf 12282388627) (lf 14832853147) (lf 3408183)) (node (lf 119307280490633) (lf 1548349) (lf 141302345490649) (lf 3473789)) (node (lf 53328528777241) (lf 1630279) (lf 679987) (lf 14362001443)))) (node (node (node (node (lf 1106053) (lf 1376323) (lf 1106053) (lf 1106053)) (lf 319523) (lf 1794253) (lf 8523833403)) (node (node (lf 95117487743109) (lf 138553498501216) (lf 95117487743109) (lf 95117487743109)) (lf 11879686309) (lf 14832787653) (lf 3547567)) (node (lf 99516339626117) (lf 1396149973036711958) (lf 15101305037) (lf 3457353)) (node (lf 981886983818403986) (lf 851282596235411612) (lf 129757741613220) (lf 138548129792016))) (node (node (node (lf 9463472261) (lf 15302295604) (lf 9463472261) (lf 9463472261)) (lf 125906229436549) (lf 14027432077) (lf 141304224653533)) (node (node (lf 13892706439) (lf 17046683755) (lf 13892706439) (lf 13892706439)) (lf 11879702695) (lf 1540282755446259734) (lf 3490073)) (node (lf 100615582834835) (lf 136901614297269) (lf 69825364451415) (lf 3211615)) (node (lf 6936696433977169445004) (lf 17114325179) (lf 2056427) (lf 16644243480))) (node (node (node (lf 2617434119) (lf 138550679928886) (lf 2617434119) (lf 2617434119)) (lf 8486322024707295297670) (lf 16040714439) (lf 141304358887647)) (node (lf 1543675923) (lf 97318390276241) (lf 16711950553) (lf 3162411)) (node (lf 1253401) (lf 8254873627) (lf 14967038159) (lf 3539313)) (node (lf 14966841499) (lf 680003) (lf 140203773452463) (lf 138548935098396))) (node (node (node (lf 1677795333) (lf 16913031292) (lf 1677795333) (lf 1677795333)) (lf 876591) (lf 123709085556881) (lf 141304291852512)) (node (lf 15944596496389) (lf 33538661834789) (lf 9224371956933029675162) (lf 3359035)) (node (lf 7969714099905612644488) (lf 68723570860085) (lf 141302345474209) (lf 3383707)) (node (lf 2214797329) (lf 118211393151111) (lf 2056371) (lf 1867811)))) (node (node (node (node (lf 1204359) (lf 1867944) (lf 1204359) (lf 1204359)) (lf 1368227) (lf 1925327) (lf 17114816731)) (node (node (lf 112711552868493) (lf 1925348) (lf 112711552868493) (lf 112711552868493)) (lf 12684992677) (lf 14564237461) (lf 3457297)) (node (lf 6641530511650192507012) (lf 101717107957927) (lf 139103322218653) (lf 3260747)) (node (lf 51131384569877) (lf 1135011022027194524) (lf 130857387704518) (lf 10939990040))) (node (node (node (lf 11074117765) (lf 16644472884) (lf 11074117765) (lf 11074117765)) (lf 30239724199943) (lf 15906611405) (lf 1153060609606910140)) (node (node (lf 44533509398537) (lf 139654889193596) (lf 44533509398537) (lf 44533509398537)) (lf 12819226791) (lf 122609976533143) (lf 3277083)) (node (lf 14429659287) (lf 101716973658265) (lf 140202833862875) (lf 3408225)) (node (lf 8117414155484147122316) (lf 17114325167) (lf 139104127590605) (lf 10940022812))) (node (node (node (lf 11208302727) (lf 15033172035) (lf 11208302727) (lf 11208302727)) (lf 101716168335497) (lf 8781650092566125265038) (lf 140203773386943)) (node (lf 10403094675) (lf 3959857203) (lf 1117015867454570648) (lf 3309867)) (node (lf 1261021641035644936) (lf 12685107355) (lf 1843297) (lf 3252619)) (node (lf 855771900466610318) (lf 1728707) (lf 1144045712696787118) (lf 12080021539))) (node (node (node (lf 92919001325703) (lf 15302574166) (lf 92919001325703) (lf 92919001325703)) (lf 1532077) (lf 123159329734800) (lf 3195139)) (node (lf 10182728842672787832836) (lf 1387141674136010772) (lf 68725718605853) (lf 3326271)) (node (lf 7969822190145161560200) (lf 4094009373) (lf 9445746397716005126304) (lf 3506559)) (node (lf 10805813401) (lf 963883583311200390) (lf 137454121795762) (lf 876579)))) (node (node (node (node (lf 1597587) (lf 2031784) (lf 1597587) (lf 1597587)) (lf 1315075282931302404) (lf 6241787981) (lf 2072701)) (node (node (lf 918828891648401540) (lf 1925350) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906349229) (lf 120960373522580) (lf 3293461)) (node (lf 30238247673863) (lf 105015642841255) (lf 139103053652125) (lf 3457359)) (node (lf 88521223397525) (lf 4228309039) (lf 1071983720075411622) (lf 10201096216))) (node (node (node (lf 13221798021) (lf 13087719478) (lf 13221798021) (lf 13221798021)) (lf 127005338443943) (lf 6375989319) (lf 2089087)) (node (lf 114910844559503) (lf 16040583343) (lf 999917878962077846) (lf 3522845)) (node (lf 12282159251) (lf 833265998702641304) (lf 15101321431) (lf 3514795)) (node (lf 12819112087) (lf 4228259873) (lf 1135037413930598572) (lf 13087506460))) (node (node (node (lf 13355901063) (lf 1884227) (lf 13355901063) (lf 13355901063)) (lf 828759099802173604) (lf 6510223439) (lf 1153061708313116862)) (node (lf 12013723795) (lf 12282405043) (lf 8255135771) (lf 3424565)) (node (lf 119307280507017) (lf 16845889723) (lf 12986944728738600452128) (lf 3375485)) (node (lf 999903581619536014) (lf 13758931077) (lf 7449747505) (lf 548899))) (node (node (node (lf 92919001391241) (lf 16644751446) (lf 92919001391241) (lf 92919001391241)) (lf 1925295) (lf 1761491) (lf 3260675)) (node (lf 99516339626131) (lf 846777897163571364) (lf 68725718491165) (lf 3440961)) (node (lf 1270064576834265106) (lf 68723570810909) (lf 1594332548849745954) (lf 11275468816)) (node (lf 15100813465) (lf 581641) (lf 140754200232120) (lf 2031651))))) (node (node (node (node (node (lf 155655) (lf 17046986878) (lf 155655) (lf 155655)) (lf 1008894837687255184) (lf 12175328519692063703106) (lf 8389615707)) (node (node (lf 9887652997286160605188) (lf 15033262176) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 4094042157) (lf 14698569875) (lf 3416479)) (node (lf 10537345173) (lf 1499191) (lf 16980353243) (lf 3375433)) (node (lf 120409073885339) (lf 139100905971885) (lf 129757741858980) (lf 15436218384))) (node (node (node (lf 2483101701) (lf 13087703092) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 14027432133) (lf 141304224768237)) (node (node (lf 13892722831) (lf 2031851) (lf 13892722831) (lf 13892722831)) (lf 4228259887) (lf 1540282755446358086) (lf 3408153)) (node (lf 10256777027746147745798) (lf 855784546461073558) (lf 53332690001999) (lf 3539287)) (node (lf 88521223348365) (lf 11732696719070832541742) (lf 1941739) (lf 15436283928))) (node (node (node (lf 4764803079) (lf 12214689846) (lf 4764803079) (lf 4764803079)) (lf 127005338427527) (lf 16040730831) (lf 141304358985967)) (node (lf 7674638256168252850312) (lf 401453) (lf 136904298930391) (lf 3227943)) (node (lf 14429905047) (lf 4228358203) (lf 14967070935) (lf 3375473)) (node (lf 12819062935) (lf 1597507) (lf 8523735087) (lf 10469859356))) (node (node (node (lf 1140924423) (lf 2031683) (lf 1140924423) (lf 1140924423)) (lf 385069) (lf 663569) (lf 141304224751841)) (node (lf 15944596496403) (lf 12550824083) (lf 16846151899) (lf 3424567)) (node (lf 119309428007061) (lf 4094124085) (lf 123710025179297) (lf 3506557)) (node (lf 2214830097) (lf 5839118407) (lf 1666398938913718322) (lf 14362632278)))) (node (node (node (node (lf 1204357) (lf 1597608) (lf 1204357) (lf 1204357)) (lf 417827) (lf 1925325) (lf 17114833147)) (node (node (lf 112709673787525) (lf 139653010145376) (lf 112709673787525) (lf 112709673787525)) (lf 12685025453) (lf 14161584277) (lf 3383707)) (node (lf 10537312389) (lf 1396146124410372118) (lf 16980386013) (lf 3162443)) (node (lf 1286173) (lf 1135011022429913260) (lf 131407143526567) (lf 139647641436176))) (node (node (node (lf 10000343173) (lf 15436513332) (lf 10000343173) (lf 10000343173)) (lf 6641602578041397330052) (lf 14832738501) (lf 141304224653501)) (node (node (lf 13892968591) (lf 17047576702) (lf 13892968591) (lf 13892968591)) (lf 12819243183) (lf 122610110881991) (lf 3522841)) (node (lf 118207768879251) (lf 101717107875993) (lf 69825364418639) (lf 3293535)) (node (lf 8117288054694580748428) (lf 12819292335) (lf 1941613) (lf 138548666662936))) (node (node (node (lf 4764917767) (lf 139650191573046) (lf 4764917767) (lf 4764917767)) (lf 97318121824421) (lf 13893165199) (lf 141304358887615)) (node (lf 1812127763) (lf 97318457409704) (lf 15101272217) (lf 3195179)) (node (lf 18143619768341) (lf 94905178124558541550665754) (lf 17114587351) (lf 3359091)) (node (lf 12819030159) (lf 811075) (lf 131407143362735) (lf 139648446742556))) (node (node (node (lf 1677860873) (lf 17046683715) (lf 1677860873) (lf 1677860873)) (lf 483363) (lf 123159329751244) (lf 141304157634784)) (node (lf 29139004497941) (lf 1387141674136125476) (lf 1810525) (lf 3440955)) (node (lf 7969822190145161576596) (lf 4094074925) (lf 141302345441489) (lf 3408255)) (node (lf 53328528744465) (lf 127007486173319) (lf 1859795) (lf 1867939)))) (node (node (node (node (lf 1335431) (lf 1884328) (lf 1335431) (lf 1335431)) (lf 1466531) (lf 1794243) (lf 17114816699)) (node (node (lf 95118293049477) (lf 2031844) (lf 95118293049477) (lf 95118293049477)) (lf 11611185293) (lf 120960776290500) (lf 3358995)) (node (lf 1237015) (lf 105015777091751) (lf 16980353229) (lf 3293515)) (node (lf 85835946946058649289785356) (lf 1564735) (lf 130857387704486) (lf 11275534360))) (node (node (node (lf 13221601413) (lf 138550545711156) (lf 13221601413) (lf 13221601413)) (lf 1324083581831888902) (lf 15906480269) (lf 1153060609606779068)) (node (lf 82209907429036952849072136) (lf 11745419407) (lf 999917878962176198) (lf 3293467)) (node (lf 100615582834823) (lf 136901614280873) (lf 15101321435) (lf 3440993)) (node (lf 8117414157133615890572) (lf 1144019321196298414) (lf 139104127590573) (lf 11275567132))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (lf 101716705222821) (lf 1712209) (lf 1153061709118554334)) (node (lf 12013707411) (lf 3557187603) (lf 1794139) (lf 3326251)) (node (lf 1261025489527685128) (lf 16845873339) (lf 53332690051105) (lf 3449251)) (node (lf 999887088542466190) (lf 1859779) (lf 7449976913) (lf 12080930868))) (node (node (node (lf 84122371432581) (lf 15436791894) (lf 84122371432581) (lf 84122371432581)) (lf 1925293) (lf 1728595) (lf 3219847)) (node (lf 10182836931262867980292) (lf 101716973740197) (lf 68725987057741) (lf 3350935)) (node (lf 1269787) (lf 8389107757) (lf 9445746397715736690848) (lf 3539327)) (node (lf 10805813393) (lf 1035941177349128326) (lf 141303956054201) (lf 1925155)))) (node (node (node (node (lf 873787397950718084) (lf 16912810108) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413531813) (lf 6241755205) (lf 1711436586065690716)) (node (node (lf 918828892453707908) (lf 2031846) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218125) (lf 120960776175764) (lf 3326229)) (node (lf 47830433718279) (lf 855785096552530086) (lf 9298167940976811278492) (lf 3359063)) (node (lf 103914654638235) (lf 8523341879) (lf 893035) (lf 13087473688))) (node (node (node (lf 7231862348606289805445) (lf 117659958689846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100616656707719) (lf 7449862223) (lf 1720444884832075870)) (node (lf 6493974569610265067656) (lf 16040452239) (lf 999917328870719638) (lf 3178789)) (node (lf 14429642899) (lf 1116994424628740264) (lf 140202833862863) (lf 3539297)) (node (lf 14966595735) (lf 175926021685296) (lf 1067481769849749676) (lf 117658213859356))) (node (node (node (lf 13356032135) (lf 1884355) (lf 13356032135) (lf 13356032135)) (lf 792726454291169416) (lf 6510223437) (lf 1148555359906676926)) (node (lf 12013756563) (lf 12550840499) (lf 14967087323) (lf 3506485)) (node (lf 119309428007063) (lf 12550824091) (lf 1585320401457250336) (lf 3391869)) (node (lf 999903581216882830) (lf 125907840311429) (lf 1657385143260282928) (lf 1597475))) (node (node (node (lf 756688309476966532) (lf 138552827412566) (lf 756688309476966532) (lf 756688309476966532)) (lf 1925307) (lf 1794259) (lf 3293443)) (node (lf 10537312403) (lf 846777897163571348) (lf 12839366271999406604316) (lf 3473729)) (node (lf 10537361555) (lf 103916399665309) (lf 15504023779) (lf 98965710602256)) (node (lf 15100813457) (lf 565257) (lf 16711876792) (lf 2031779))))) (node (node (node (node (node (lf 548871) (lf 12080971828) (lf 548871) (lf 548871)) (lf 1335331) (lf 1695949) (lf 8389615675)) (node (node (lf 9887797121270329483268) (lf 15772418144) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094009381) (lf 14564352197) (lf 3449251)) (node (lf 10268876933) (lf 34638307581975) (lf 14832853149) (lf 3408201)) (node (lf 12550627475) (lf 139100905971869) (lf 125909249589412) (lf 15771762704))) (node (node (node (lf 2483134469) (lf 117659824472116) (lf 2483134469) (lf 2483134469)) (lf 125905424130181) (lf 14832771277) (lf 141304224768221)) (node (node (lf 113811198713999) (lf 16912449643) (lf 113811198713999) (lf 113811198713999)) (lf 4228243495) (lf 1540282755446358038) (lf 3424537)) (node (lf 10256777044238822162438) (lf 101717107974313) (lf 69825498701911) (lf 3178845)) (node (lf 121508719763613) (lf 12819325111) (lf 1958123) (lf 10201423896))) (node (node (node (lf 1543626759) (lf 15772074038) (lf 1543626759) (lf 1543626759)) (lf 127005875298439) (lf 14027448463) (lf 141304358985951)) (node (lf 7674638256168252833928) (lf 401425) (lf 123709622509721) (lf 3309863)) (node (lf 118209782145159) (lf 4094124083) (lf 17114587355) (lf 3457393)) (node (lf 14966546583) (lf 565315) (lf 13503584176538449985582) (lf 15771861020))) (node (node (node (lf 1677795335) (lf 2031811) (lf 1677795335) (lf 1677795335)) (lf 876589) (lf 6510223377) (lf 141304291885304)) (node (lf 29138736029715) (lf 6863008549520194945170) (lf 14967070875) (lf 3506487)) (node (lf 119309428007049) (lf 4094124061) (lf 141302345490641) (lf 3539325)) (node (lf 53328528777233) (lf 5839052807) (lf 2056419) (lf 15033172003)))) (node (node (node (node (lf 1335429) (lf 14362673238) (lf 1335429) (lf 1335429)) (lf 811043) (lf 1695939) (lf 16980599003)) (node (node (lf 95118293082253) (lf 1884388) (lf 95118293082253) (lf 95118293082253)) (lf 11879686285) (lf 14832836805) (lf 3178765)) (node (lf 12147990677) (lf 1396149973036613654) (lf 15101304989) (lf 3195211)) (node (lf 51129505521685) (lf 1135011022429913244) (lf 127008828350631) (lf 85772107743256))) (node (node (node (lf 11074084997) (lf 12080472116) (lf 11074084997) (lf 11074084997)) (lf 8412526040113556504708) (lf 15906480325) (lf 141304224522429)) (node (node (lf 927837190414786694) (lf 16913465468) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879702671) (lf 119311441649815) (lf 3162395)) (node (lf 10268893319) (lf 136901614297257) (lf 12913288357932669026382) (lf 3318163)) (node (lf 8117414157133615939732) (lf 140200551833775) (lf 8389501005) (lf 139648178307096))) (node (node (node (lf 4765048839) (lf 14362001475) (lf 4765048839) (lf 4765048839)) (lf 101716168335525) (lf 16040845519) (lf 140204578824415)) (node (lf 82814444134824463330082835) (lf 1466419) (lf 16711884953) (lf 3244331)) (node (lf 13745439023113) (lf 12819341499) (lf 17114587343) (lf 3391859)) (node (lf 14966513807) (lf 1614019) (lf 140203773255855) (lf 1376291))) (node (node (node (lf 84122371432583) (lf 17047249022) (lf 84122371432583) (lf 84122371432583)) (lf 10994736881380318609442) (lf 114912791199888) (lf 3162371)) (node (lf 29138736029701) (lf 1387141674136125460) (lf 68725987057755) (lf 3244351)) (node (lf 7969822186296669536392) (lf 4094074909) (lf 8302034753247350751392) (lf 3441023)) (node (lf 6509830169) (lf 127008023044231) (lf 1859763) (lf 1884195)))) (node (node (node (node (lf 1597575) (lf 1376363) (lf 1597575) (lf 1597575)) (lf 1859747) (lf 1053962173398220994) (lf 16846119099)) (node (node (lf 112711552835717) (lf 17047519358) (lf 112711552835717) (lf 112711552835717)) (lf 15906218149) (lf 120960776290452) (lf 3178773)) (node (lf 30238247673875) (lf 105015777091735) (lf 14832738461) (lf 3342667)) (node (lf 85837127663781805736280084) (lf 4228341815) (lf 127008761233574) (lf 98966247473176))) (node (node (node (lf 11074183301) (lf 139650057355316) (lf 11074183301) (lf 11074183301)) (lf 100617059377319) (lf 8707854109071898083468) (lf 1139548160517701820)) (node (lf 82209907429036952849055752) (lf 16040452263) (lf 999917878962176150) (lf 3391773)) (node (lf 118207768879239) (lf 136901614280857) (lf 123710025162959) (lf 3473761)) (node (lf 12819112091) (lf 4228358193) (lf 130307497500845) (lf 98966515908636))) (node (node (node (lf 13355835527) (lf 1867843) (lf 13355835527) (lf 13355835527)) (lf 101716168319113) (lf 6510223439) (lf 1153061709118554302)) (node (lf 14161191059) (lf 3959873587) (lf 6376104027) (lf 3375413)) (node (lf 1261025489527668744) (lf 12819325107) (lf 1585320401457348688) (lf 3187075)) (node (lf 999903581619568790) (lf 1613893) (lf 7449976881) (lf 12214255651))) (node (node (node (lf 92918464454789) (lf 14362173526) (lf 92918464454789) (lf 92918464454789)) (lf 1433763) (lf 6107619411) (lf 3227907)) (node (lf 86321931657363) (lf 101716973740181) (lf 53332555702301) (lf 3375425)) (node (lf 1270064574820999186) (lf 8389107741) (lf 9445746396616225063072) (lf 83572547584016)) (node (lf 15100813469) (lf 1035945575395639430) (lf 17181909208) (lf 1335403)))) (node (node (node (node (lf 1089541) (lf 17047027838) (lf 1089541) (lf 1089541)) (lf 95119098552453) (lf 7315628109) (lf 1711436586065690684)) (node (node (lf 9731956871) (lf 16913318012) (lf 9731956871) (lf 9731956871)) (lf 8707709976289488437388) (lf 1761367) (lf 3211543)) (node (lf 47832447000599) (lf 855785096552530070) (lf 1826911) (lf 3424599)) (node (lf 121506840682651) (lf 8523341871) (lf 909419) (lf 117657945423896))) (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 100949364644900102929432590) (lf 1720444884832075838)) (node (lf 7674566190327676371080) (lf 8781505959783715618958) (lf 15101272279) (lf 3227941)) (node (lf 118209782145171) (lf 1116994424628740248) (lf 15101321423) (lf 3228003)) (node (lf 14966595727) (lf 175926021685280) (lf 1135037413930401964) (lf 123155772080156))) (node (node (node (lf 7305658333200028598407) (lf 876611) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 828755251310133384) (lf 6510223437) (lf 141304359002361)) (node (lf 14161240211) (lf 12148170899) (lf 14832853203) (lf 3522869)) (node (lf 101715631349909) (lf 16845856923) (lf 1585320401323032608) (lf 3416479)) (node (lf 1318945) (lf 15369543813) (lf 1007699) (lf 1335363))) (node (node (node (lf 756688309946753158) (lf 139652339056726) (lf 756688309946753158) (lf 756688309946753158)) (lf 1053944579064430754) (lf 1728659) (lf 3318163)) (node (lf 12147925139) (lf 828761849185206420) (lf 12839492372788972978204) (lf 3506497)) (node (lf 12550643867) (lf 139100906021045) (lf 8634112179769926238370) (lf 100065222246416)) (node (lf 88521223381137) (lf 1477224662940811272) (lf 140754200232120) (lf 16912449571))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d609081230011 0xdbc31b85190f91 0x1d5439a48b786c6 0xb6c18f48b98d4e) (w 0x42c11183029177 0x22fe3018640917b 0x230614982950355 0x114a461c5df0c81)) (q (w 0xac429f81db00b6 0x1c7425548c5855a 0x554463c6a30d1a 0x232e218809a9193) (w 0x1b82466c76b0e39 0xc2c35188cf8ed6 0x1d72468c2d102a2 0x235639988d38ebe))) (q (q (w 0x17bc2ca461d8c3a 0x236608f815091af 0x105c04e80a10181 0x129c46686a291b7) (w 0x237e036815511bb 0x1b9c32085e10615 0x1c8c34386890ede 0x14d420b48e18e3e)) (q (w 0x178c25348e38a7e 0xe407e801c91cb 0x125a473c495092e 0x23ae31888e98bd2) (w 0x12da476c60d0c61 0x1dac3b448ef8266 0x72479c75b11e3 0xbba47ac129025e)))) (q (q (q (w 0x178c1b788f781da 0xb8c170818a91f3 0x23f632f88ec91f7 0x23fe4198835106e) (w 0x5c2480c3350bf9 0x1d7c35b490383f6 0x241e0848496920b 0x18d2484c75f0df1)) (q (w 0x1dac398490b8c1a 0x1574487c769121b 0x1a343a685e49223 0xccc19b881a8e9b) (w 0x244e0fd816a8667 0x1b6a48ac65f0bed 0x153425b49178eaa 0x209c41b847b1233))) (q (q (w 0x247646786d69237 0xc7a48fc3b10645 0x248e3d789218762 0x1ce2486c90d0e39) (w 0x249e37f89258e76 0x242436c49298aba 0x136c1a5817a9257 0x136e49187988697)) (q (w 0x248e34286d905e1 0x18f2496c53b096d 0x1d7c399492f8bbe 0x201c19c88329263) (w 0x183431943338666 0x24d61ce86409267 0x242a49bc76b0ded 0x1d6435849398cc2))))) (q (q (q (q (w 0x24ee46786f68d63 0x1ed249ec3c10612 0x9fa49fc7c90672 0x1a7c0924941843a) (w 0x250e0f981d4824b 0x1ae24a2c1091065 0x1cc42ae49478d12 0x1c524a5c68d1293)) (q (w 0x9bc20286d30e5e 0x253e06a801c929b 0x3fc4a8c2df05f9 0x255607f801c92a7) (w 0x1b524abc3630c69 0x125a36ac26f0d06 0x230c252495988f6 0x257611e832292b7))) (q (q (w 0x9fa4afc3870c69 0x153447749618c22 0x258e0f9816a91df 0x105a4b2c519092d) (w 0x9fa4b3c5070a2e 0x1d7c36c49698516 0x1ff4433801c92d7 0x25b639d86dc90cf)) (q (w 0x16624b7c17d0039 0xea413f4971847e 0x24de49b87688753 0x17e24b9c65f0bf1) (w 0x8040b54975866a 0x25e62f8832092ef 0x9ba4bdc60f09d5 0xa0433f86d38da6)))) (q (q (q (w 0x24e628689388cff 0x25f60fd85410ae9 0x25fe40883391111 0x105a4c0c24104c1) (w 0x13aa4c1c4dd085a 0x129a242c4850306 0x214447a49859186 0x66247ac1330fca)) (q (w 0x24ec1df498789f2 0x1a34370830c9313 0x263648b87609317 0xdec310898f85de) (w 0x239a4c8c0ed09f2 0x2634310496792ce 0x25524cac2f31327 0x13e431049558222))) (q (q (w 0x41c07c801c932f 0x266e49582ee9333 0x14724cec58510e5 0x125c4b383db09c2) (w 0x260c24b499f8932 0x26664cc89838932 0x9e427286470c31 0x23cc30f49a184f6)) (q (w 0x268e467875a91e7 0x266623d8999096d 0x153447785e90cb9 0x18844d18308934b) (w 0x1e624d3c603073a 0x20824d4c7970656 0x26a64d48331066e 0x125c17386270be5)))))) (q (q (q (q (q (w 0x11ec4cc8159025a 0x26ae1ce83089333 0x77c34686f7077d 0x26be4c48308935b) (w 0x16143d149b1873a 0x267c00e49b38b5a 0x38c25b865d027a 0x156c17783950a3e)) (q (w 0x1be439986db077e 0x1d743b086850d0e 0x13e423089b30c46 0x26c43d7865f0f5a) (w 0x1e5c0f4836f05a2 0xcd4127878f0f32 0x1ea43ca8967047e 0x11ec11882130aa6))) (q (q (w 0x24243ae455b8bfa 0x16fa4dac3bf1213 0x139c2a849b7885e 0x76c0e9844909cf) (w 0x17cc31384969373 0x266e4cd83c29377 0xbb24dec68b0ecd 0x7a44d849bf9326)) (q (w 0x149c32e87ae9383 0x197c4e087ae9387 0x125c01c894e9383 0x1e644e0851d092a) (w 0x154c2f982cf0626 0x253e0c682310426 0xc2425283951385 0x26ca4e1c6e10e3a)))) (q (q (q (w 0x1d6c17686230432 0x13e44e1868d0dae 0x27062fb89c10f5a 0x27024e2c32f0f29) (w 0x11d44e2879905a2 0x8c41f183d1129e 0x253e2fb85fd00ba 0x1a1410c86d905e5)) (q (w 0x15741f087330b0a 0x7a429384610072 0x189c3d780e3092a 0xdbc32f89bb0c4a) (w 0x27062f585e90bee 0xb443cc831503b9 0x34406986db05de 0x38c3b0801d0d0e))) (q (q (w 0x125424b86210072 0x27043d6851d09f2 0x11244a785e90c02 0x127c1f98411089a) (w 0x174109855307a2 0x253e1b7818d0bfa 0x253c3cf83e90ab5 0x163c2c8805d07a2)) (q (w 0xfca4a7c7970bee 0xf444a784070ab6 0x17dc2c7859100ba 0x4540ef81da8ab7) (w 0x1ccc230830d0abe 0x192434686850dc2 0x18843d7875b0eba 0x1e641688371134e))))) (q (q (q (q (w 0x1e5c3d686010462 0x11242768519138a 0x17a44b388e7089a 0x1ea402e821307a2) (w 0x156c3c785f70bfa 0xfcc23d8966929f 0x270602e821307a2 0x1a243b7872312b5)) (q (w 0xc2437286e70d0e 0x1dda4adc39d0a4e 0xefc16381df018a 0x1b8434686f7077a) (w 0x1eb41ca83710612 0x256c3d7865f0cba 0x8fc128879905a2 0x11243cf879504a6))) (q (q (w 0x2704226844107d2 0x1e5c2ad878f129e 0x1ea42c8823107c6 0x1e522adc5f70bfa) (w 0x1c7a4a7c5fd066a 0x12943b789c78eaa 0x256c2f085e3126a 0x253c2ad495b8a4e)) (q (w 0x253e3aa87088ab7 0x8c44ad89c50f31 0x1ba44de861e938b 0xb4418489b3137b) (w 0xcd4127879706e2 0xacc3d687990492 0x18043068395062a 0x27143d786550cb6)))) (q (q (q (w 0x19524e2c2310426 0x1d5437249c98c1a 0xc244e5c76f0dcb 0x17d44e249cd8c82) (w 0x161c14b85be938b 0xa5c13149cf8b06 0xc0a4e8c5bf0522 0x16142c3862d0926)) (q (w 0xe1413f49d3844a 0x8fc4ad879893ab 0x27524ebc23107c6 0x275c3ca49d586fe) (w 0x275e2ad84c10f3e 0x76c0ee81f511f5 0x18742ab48fb863e 0x18762ef85af09ea))) (q (q (w 0x136c1d885eb0cb9 0x1e6c3c888b50f32 0xc7a26dc1150f5e 0x22d617185f30c92) (w 0x2766342875d0c41 0x1e3c39984f906ee 0x7740ef817d0aba 0x26ba4edc5df03b6)) (q (w 0x1e5c0ea837103be 0x19242f982df01ba 0x22d43cc89db072a 0x19dc26d801f003a) (w 0x187420287110cf2 0x1e6c3d381150942 0x11dc2f184750f5e 0x1b841b889ac89b7))))))) (q (q (q (q (q (q (w 0x374188879703aa 0x19742f9839505be 0x188230ec7990462 0x26be2af89ad91aa) (w 0x5f43c784f906ee 0x177c0ed81dd03be 0x11d445a861d0c92 0x268c186461d8bc6)) (q (w 0x1e5c4d983710c3e 0x67424d82fd0076 0x7740c5819b033e 0x192418f879903b6) (w 0x187a0cec5eb0c2a 0x1b841b1868d0eb6 0xc444aa89b30606 0x9243cc82e70446))) (q (q (w 0xe54159831b06ae 0x740ce865d0be6 0x11d411882130c3a 0x220cec5e30bbe) (w 0x1ddc032867700d2 0x1c440fa83ff0cf2 0x126c202878f07ae 0x157c27684f509f2)) (q (w 0x1e9c3c887050e62 0xbfa034c1df0f36 0x262c03443119282 0x3642f9864903b2) (w 0xc140a480d101b6 0xf7c4e740698462 0x187609d801c8637 0x1a43cc823f0f29)))) (q (q (q (w 0x11dc23c84db033a 0xf8c1e884750bc6 0x164402e82310426 0x1eb43d7879f0b1e) (w 0x4ec45a406988c2 0x136e16882ec833b 0x864112879706e2 0x1843ca89d10b0a)) (q (w 0x1eb436b870507fe 0x1c163d489cf07ae 0x9fc16886151385 0x1ea411282210f2e) (w 0x18043ae861e916b 0xb4438389c30d0a 0x1843cb83ff06e2 0x16fc14d89d10606))) (q (q (w 0x8ec45a89b30b0a 0xf5c3d682310426 0x1c1434687a9139e 0x6743cc879508c2) (w 0xc6c2498487003a 0x84c1f183d1139e 0x1ea42c7859100ba 0x1c1616d82fe833b)) (q (w 0x197c034819d0f45 0x27142fc89d70f5e 0x104421c844d0892 0x13043cf83f3080e) (w 0x1741f183d10ab6 0x1292034c58f0b22 0xe7449e419d8a4e 0x60428484ea8ab7))))) (q (q (q (q (w 0x22d616e827e8e0f 0x161249ec39d0781 0xb4418449418b66 0x26ce0fa81da8613) (w 0x270e1c0838904fd 0xed2487c90f0c81 0xed60ed81d506b2 0x382340c6830d01)) (q (w 0xa444db468385be 0x8942c282630b0e 0xa4c13f49b7866a 0x22ec17f82fd074e) (w 0x3ec00e49c585b6 0x276e17085f293af 0x1c8a4eec7330ab1 0x277e37387238e76))) (q (q (w 0x25424f0c0d90291 0xb8413f40fb81f6 0x278e1ce830892a3 0x1b624f2c60f0be5) (w 0x11842ae49319262 0x27a646a855e93cf 0xefa4f5c75b0c41 0x27be2ac89ed924e)) (q (w 0xbba4f8c37105dd 0x26d431049319262 0x27ce49583be936b 0x11842af49f585de) (w 0x15624fcc1ef13ef 0x24342ac49ad935a 0x196c25685f693f7 0x27fe26085f693fb)))) (q (q (q (w 0x1d7430f85ad1339 0xdc41df86f90d0a 0xcd412781ef104e 0xe5415983150492) (w 0x112432a865b0c02 0xf444ff85f907e6 0x21024cec05d0426 0x187c2d685850612)) (q (w 0x1a3434286e10eba 0xdc41df86f70df2 0x280e04780c09403 0x1b41bb877d0f6e) (w 0x1a8c37b8155077e 0x47c18786e10d1a 0x94c0f78a011042 0x92419a824f04a2))) (q (q (w 0xe54159831504fe 0x195432d86010c2a 0x104c22684410892 0x8c410983d107e6) (w 0x17e44ce849f00ba 0x28060fa80c4933b 0x26762c8858f1339 0x922502c44907e5)) (q (w 0x196a503c2ab04a2 0x185413f4a09940a 0x26764ce80689417 0xf0c506c9090c3d) (w 0xdc44d84a0f86e2 0xcd441382d103de 0x8c4109883d0492 0x284411f880e9423)))))) (q (q (q (q (q (w 0x284411d880e9423 0xc32508c05d10fe 0xb4425589df93be 0x28562938a13823e) (w 0x8c41f1895b1011 0x187c2ea855c942f 0x1da43ae87390c7a 0x1bfc34686850d12)) (q (w 0x175630186f70df2 0xdc450cc5b10c3d 0xd7c22681dc9437 0x129423a85f30c32) (w 0x1124398868d0e3a 0xfcc2ae84110826 0xf8c1e881ef08c2 0xf0a50ec5270c36))) (q (q (w 0xc4c50e4a1f8582 0x17450b83150632 0x287640f8a110b1e 0x18f4510c5d70c3d) (w 0x1a3434287690eba 0x15741e187310e66 0x20841b884610baa 0x149c30181ef12b6)) (q (w 0x1e3450087cc8bab 0x54403680ed1447 0x1b8434686a302aa 0xfcc186844d0882) (w 0x20dc0f7811f05a2 0x94412985d5109a 0x284450e823f066a 0x17411883e307a2)))) (q (q (q (w 0x284634586ac8bab 0x12da2eac9ff0ba9 0x17540344a1d8a8a 0x4540aa45d5933a) (w 0x2896233855c933b 0x222eac5d50bf1 0x75a513c6790cee 0x254418f4a2982fe)) (q (w 0x1dfa515c2130486 0xb6c17d49b39366 0xb841ad85f2945b 0x90c109827f1456) (w 0x1ba634586e8945f 0x22f4518c2df0039 0x8ec13f48bd85fa 0x28d62a986689467))) (q (q (w 0x1a2c36f4a378c36 0x1b7e19587048d17 0x101251cc6cf04dd 0xdf413f4a3b8e22) (w 0xcd445e837d8706 0xbf41118a308707 0x242431148bd8606 0x17ac1aa83109463)) (q (w 0x1d243a343118b56 0x28f60c084ea8e8f 0x55a51fc6130a8e 0x16dc2c24a4180c2) (w 0x93c20b827f1487 0x195412486130c2a 0x27f425682b3062a 0x84c1e885f70bf2))))) (q (q (q (q (w 0x1d7c3524a4580ba 0xdc17e4a478db2 0x1f6017807c9493 0x1c2a525c29305f9) (w 0x374173470b8e92 0x29360e480bc81bb 0x1da44d585e11269 0x1cc4527c68d0dc2)) (q (w 0x1184528c1ef0aba 0x76c0fa877a94a7 0x295e04481b494ab 0xf0252cc32b1459) (w 0x16144094a5b8df6 0xd860bf836094bb 0x297e0ab88b90abd 0x1612530c32b1175))) (q (q (w 0x17843204a638b6a 0x19c4337800894cb 0xbf401b89d68cdf 0xb6c195837d14b2) (w 0x277e4ef84a893af 0x12aa533c11f05a2 0xec432e4a69822a 0x1a1439989f694d7)) (q (w 0xe545304a6d8eba 0x16ac5054a6f822a 0x1a1428f89dc9417 0x84c12189d693bb) (w 0x84c1c1824893af 0x27864f081ae8707 0x105a538c23f103d 0x1d543534a738302)))) (q (q (q (w 0x54453ac6fb0eab 0x267253cc3c114ef 0x27ec0ce499d80c2 0x183432b49fb8a4e) (w 0x281e1098a0694f7 0x203a53ec3d107e5 0x27fc53e4a7f87d2 0x29fe02e8a7f1503)) (q (w 0x29ec53f8a17103d 0x1644159823b0486 0x29fe14d838a942f 0x55a541c73113cd) (w 0x2a1e0778a8580d6 0x19dc34380090d4e 0x1b3c2ae86790e6a 0x1f3c403826f08c2))) (q (q (w 0x18442cf827f0502 0x18f41cc839f0b56 0x11e4461811d0be6 0x12ac1e584750bbe) (w 0x1a3438e8769094a 0x163c1f185271506 0x84c12483130656 0x1a40f785f900ba)) (q (w 0x92418a8a7b103e 0x17e402e8213142e 0x1b451146cf8b22 0x1a8c36b815511f2) (w 0xb4418686e10d1a 0x20dc0f7811f14ce 0x1b41ff4a23909a 0x7d424d877f07ae)))))))) (q (q (q (q (q (q (q (w 0x77428c8a898336 0x4541ca87b9076a 0x12ac46188f908ea 0x1da436c8709094a) (w 0x1a3434286870e3a 0x157439887330e6a 0x256c0f7882108c2 0x11244e48a230a4e)) (q (w 0xf441f9844d0882 0x944129849f07c6 0x8c4367823f066a 0x17e4034859100ba) (w 0x28043de46cf942e 0x26c4163836f0f02 0xb444e4887f0ab6 0x7bc22684410892))) (q (q (w 0x130453e883d104e 0x1a42c8805d0462 0xcd411f85f70d9e 0x285e2fc825304a2) (w 0x285c511c4c1101d 0x230a367c5f70d9e 0x1da40ce84ab14de 0x31250bc5270e3a)) (q (w 0x1a8c0fa83b5133a 0xb1c34687bd0f02 0x8ec370836f0582 0x203c18489b10ab6) (w 0x1134220839d05a2 0xfcc413883d03de 0x147c02e823107a2 0x13b424b455b8a4e)))) (q (q (q (w 0x5442af899d81c6 0x105a537c6a30e62 0x1414545c2e704fa 0x26ec24b842d01b6) (w 0x2a2c2f949bb8932 0x125431385150a0a 0x26ec068801d0072 0xfa4260847b096e)) (q (w 0x163c02e821307a2 0x147c32f855b1377 0x2a2e23d84b68ab7 0x8fc2fe8319101e) (w 0x156c11f8a23151b 0xffa2adc51f0a4e 0x66c036849b07ae 0x23ec0ee85190ef6))) (q (q (w 0x4541ca89b90f6a 0x12ac461847511f2 0x1da436c8709033a 0x1a3434286870e3a) (w 0x157439887330e6a 0x154c1f18461100e 0x1134208823f03de 0x1741e883f30892)) (q (w 0x197c2fa84c1101e 0x8fc03486cf0ab6 0x2a3e28c88e691f7 0x67447c84750f6a) (w 0x1a34342871d0db2 0x11842ae87310e66 0xf441f181ef100e 0x12541ec88129523))))) (q (q (q (q (w 0x16ac3078627082e 0x203c22484b10be6 0x84c1e88a91151a 0x1b3c2ad858f00ba) (w 0x17f4189823f00d2 0x256c43c44b191f6 0x176c2ae48fb908e 0x1a1437c87330786)) (q (w 0x177c47c863d0db2 0xdbc38e8769033a 0x2a3652987b88bb7 0x21c09380cd0329) (w 0x19d420c868f0d3e 0x1b2c36684170ce2 0xe7c162826f0a8a 0x94020806d0732))) (q (q (w 0x5440ab83bf0786 0x1b6435386ff05e6 0x1a1434386890d6e 0x157439987350e72) (w 0x26ec1b780ed08c2 0x2114423882107d2 0xf44529883d0fae 0x8c42ad8a8d03de)) (q (w 0x11ec529883c8ce3 0xf44338851911ce 0x156c02e82310426 0x1ee423a8a8e8ceb) (w 0x1a3438e85db033a 0x2084230855d0e62 0xf4433a81ef12b6 0x174118821307c6)))) (q (q (q (w 0x1a436784b10ab6 0x26e454481dc8ceb 0x11d44618115072a 0x1da4384819d0956) (w 0x1cd434686870e3a 0x20f4230855d0e62 0x7bc529855307c6 0x252c2ed469f8a32)) (q (w 0x19c4529882108c2 0x11240f7869f151a 0x19d426083f3089a 0xf8c1e8855b0962) (w 0x197c034805d0462 0x24c42ae44b18d9e 0xdbc16881ef08c2 0x27043e6855b81da))) (q (q (w 0x284c43f83e90982 0x176e456823107c6 0x7d44e189e10769 0x113440f878d0476) (w 0x1f3428c83f300da 0x5440aa88f901c6 0x1b8434686a30dae 0x21fc08f8a67061a)) (q (w 0xb442ed851f1376 0x84c1f183d1109a 0x22b441b805d0462 0x1b3c25881ef0cbe) (w 0x197c2588a7100d2 0x275445e44b18d9e 0x176e109823b066a 0x255432f88ad103e)))))) (q (q (q (q (q (w 0x19c61e8821300ba 0x125c2168505082d 0xfcc260847b0932 0x1dac50b467587a2) (w 0x29442ae88090e62 0x11841f4880f0a4e 0xf8c40c81ef0cea 0x84c02e89550462)) (q (w 0x130447d469f87a2 0x8fc19a85db0bfa 0x12c44aa86710d3e 0x84c1f183d10d9e) (w 0x12c6034805d0462 0xb7c24d80310039 0xa3417f82630be2 0x176e4aa88bd043a))) (q (q (w 0x17cc111847f0039 0x176c45a895505fe 0x104420983830a3a 0xc4426083f3080e) (w 0x8ec19a88bd0bfa 0x1744aa858f047e 0x207a188c3d10426 0x17cc32e847513f6)) (q (w 0x13e413f8355069e 0xbf43da829303c6 0x92416d89d70dbe 0x17410983e307a2) (w 0xe0e40c858f0b22 0x1c7c343876f1269 0x1b4500877a8bb7 0x19c634686a302aa)))) (q (q (q (w 0x1b8234fc11f0e3a 0x12a42f1830d0ce2 0x1f41c881ef0d3e 0xf444aa83e305fe) (w 0x12aa338c809023e 0x207c30185270bb6 0xf8c33885eb0cba 0x1124220844d103a)) (q (w 0x202408f83d107e6 0x1cc42ac45db901e 0x1c740f6868d0ce3 0x30425584ed0ef6) (w 0xec01985270936 0x1f432e801d103e 0xc0c2f585f105be 0x202408f85db05fa))) (q (q (w 0x9e415982ab0486 0x1104224838304e2 0x130440783f3089a 0x164411883e30bfa) (w 0x84c02e895500d2 0x154c188881d07a2 0x178c18643838962 0x1a7c37085db8952)) (q (w 0x29bc28e807d0d1a 0x17ac23084970602 0x112440f865d0bd2 0x256c20384110882) (w 0xf4440783f3023e 0x1f60f7855307c6 0x197416789b1103d 0xddc20b84e10be6))))) (q (q (q (q (w 0x125c24c87b5085a 0xfa423d89671306 0x174118821307a2 0x1a7e40c858f0b22) (w 0x125c0d381a303b1 0xe4440f865d0bd2 0xfcc03e895b0892 0xacc0f7869f101e)) (q (w 0x20241388279056a 0x17d41958249140e 0xf8c40e85d50706 0x255403485910462) (w 0xc441e8821300ba 0x161a03ec5530962 0x178c25441a387be 0x1b8438e85da834f))) (q (q (w 0xf0c53a81548707 0x180c1ce89b48bb7 0x1ade1b8861e8d3f 0x12da367c9890611) (w 0x156436fc1150a3e 0x21f450a884a8e13 0x1da60be81ae8e3f 0x28d245ac05d14f9)) (q (w 0x26ca45ec4b10c76 0xefc1e18395058e 0x1ce408a86890dfe 0x210247dc55d0956) (w 0x7740be801d0636 0x2a1c0044931908e 0x101438886790cee 0x1a9c39c855f09ea)))) (q (q (q (w 0x1bec37f86870d12 0x4744988395077e 0x1f5c41c81150232 0x212c1b881ef108a) (w 0xb2c063467788c2 0x1b43bf81f5011e 0x1a1c353815500c2 0xeac1df827f0df6)) (q (w 0x176a33cc847072a 0x7d43bf806d058e 0x24c40a480d903b2 0x23ec29086770cf2) (w 0xdc40f783e307a2 0x366230883d1096 0x7d40a4c08f0185 0xb1c32e877f1416))) (q (q (w 0xefc1e183950582 0x36438e868d0dee 0x366425837103de 0x19de17785e10c41) (w 0x19e634286d90eba 0x13e42af86a78e66 0x8ec06c87b901da 0xfa422484611012)) (q (w 0x101c21c844d0882 0x163c2c8805d0426 0x366425837103de 0x1a141ca86f9077d) (w 0xbbc30086d90cba 0x3b41b881ef1322 0x20c060877e8e23 0x18405982c108aa))))))) (q (q (q (q (q (q (w 0x55c1e1855f130e 0x1a9437c87330d72 0x1d743b286850d12 0x1b62041c4f903de) (w 0x7bc177871113ba 0x1c4627c80ed06e2 0x5ec34787570d5d 0xb1422f84d9010e)) (q (w 0xbcc4c38197004a 0x55c1e1855f0ab2 0x1ccc36d86b90162 0xad405786a50df2) (w 0x20c34286870d12 0x18843ae87610eca 0x1c442f082d505a6 0xdc40f780ed09f2))) (q (q (w 0x22d426089c08107 0x36404187b9015f 0x1744258847109a 0x22f425880690b22) (w 0x3f41f084988107 0x93c1738585001a 0x130423d85fd0be6 0x17410983d107e6)) (q (w 0x10342d285ab0492 0x84c057827b04fa 0x1b3a058c58f00ba 0x29b431040d986e2) (w 0x16b41318a5c84fb 0x187c03082190582 0x1d6c0aa82ed0786 0x1a3435186d70dee)))) (q (q (q (w 0x7bc168811f0706 0x19fc505440d86e2 0x203c202823b0e2a 0x103442787e310ee) (w 0x13d427788e70bea 0x17a4300827d09da 0xe541cd83970cba 0x84c1f183d101b2)) (q (w 0x163c2c8805d0462 0x10e41b8806903de 0x2c4334844907d2 0x20c03e84b10aa6) (w 0x1a342fa8a6e8163 0x11d42ef8383081a 0x1ef4533811f08c2 0x163c11883e307d2))) (q (q (w 0xfca13ec06903de 0x1572206c3d1093e 0x11ec3988a6f0dbe 0x19fe08a891889b3) (w 0xf6c14f84330929 0x7420b838f012e 0x4f430986151416 0xe542a684b70cba)) (q (w 0x1a34370867f061e 0xcec11d824f09b2 0x11ec2fe8461140e 0x9f420687bd0982) (w 0x84c1e887c70f9a 0x12c42c8805d0462 0x7bc04188bd00fa 0xc3204bc0b100d2))))) (q (q (q (q (w 0x1ccc260847b0e12 0x1a34342887f0dc2 0x177c36b86d914ce 0x13e4388899105de) (w 0xf8c1b8809701da 0xb4445e85910462 0x25e03481ef0106 0x544355896d05dd)) (q (w 0x147c25b81150163 0x1f2c1b780ed0ab6 0xfa4260847b015e 0x22a403481ef05a2) (w 0x16141f0427d8962 0x31405f824d0112 0x13b40fa89d10936 0x157c40e878b0bea))) (q (q (w 0x1104230806d14de 0x1f2c0578407089a 0x55447c80e300c2 0x1a8c36b873102a2) (w 0x47c23a83830d1a 0x22a413e887d14ce 0xf8c1e881ef012e 0x12c4034858f0462)) (q (w 0x2244b740838106 0x124c24781b5035e 0x12ac486855c812f 0x10361ef849c84fb) (w 0x20c11f84b11039 0x26b427c87b489b3 0x147c2d58601015e 0xc6418984b70be6)))) (q (q (q (w 0xfa4260847b0bfa 0x7bc041823f0b1e 0x156e26c837100d2 0x112432384e50aa1) (w 0x7406981dc8c8f 0x84c1e884970072 0x2cc52a40d380ba 0x1ccc0ab83c30abe)) (q (w 0x1d7434286a50df2 0x154c276851d0c42 0x1252343c37103de 0xc6418a868701a6) (w 0x192430c40d38bfa 0x16ac517831f04e6 0x203a324c5eb0bd2 0x1b6417785e30952))) (q (q (w 0x1a9434686850e3a 0x192408a81510d46 0x163c1f180d30bea 0x18042f4837103de) (w 0x104420385530c8e 0x13642ad88b5089a 0x1a42588083047e 0x204c1ef861c81a7)) (q (w 0x17a4276849b07a2 0x204a30ec6010c42 0x13b44fb468787be 0x4ec00e86870936) (w 0x18743ae86850e66 0x17a41b881ef07a2 0x7740cf81da8c3b 0x17d418a84970a3a)))))) (q (q (q (q (q (w 0x34c071861d0c92 0x22d42038411089a 0x84c2a985e90c8e 0x8fc258858f00ba) (w 0x156c26c80690106 0x154c535866881a7 0x1124258859101a6 0x149c40f40d38106)) (q (w 0xb8c2f9419f901e 0x5f407044d988fe 0x11fc17180e181fa 0x1f406988068c3b) (w 0x191e1d5865c81a7 0x2fc0478a0b04fe 0x157c27c87b703ea 0x184036877d08c2))) (q (q (w 0x7bc4ad8155106e 0xe0c3b586a30e62 0x209c41a8821023e 0x34c11f823b0106) (w 0x16441f182130462 0x104c03e84b100d2 0xfa422684410892 0x34e197881c8107)) (q (w 0x1f2c0368a030f15 0x94c0f788f902aa 0x9fc12486a30dae 0xe0c30a82b30ed6) (w 0x47c53386550cb6 0x1c7c4258a071166 0x34c43e82130462 0x20c2ea85f9106a)))) (q (q (q (w 0x1124220844d07d2 0x164402e83e30826 0x20e03e84b100d2 0x267a069c32f100d) (w 0x19740a8801d01c6 0x246c2a68115027a 0x1bfc35683bf072a 0x1ce439e873b0e06)) (q (w 0x1a7c41b84610abe 0x127c2a9821306ee 0x78c41884c108f6 0x34c410883509f2) (w 0x156c41880af0f6e 0xf441f984c10bfa 0x1f425880690b22 0x1a602e80831502))) (q (q (w 0x1f63b286dd0ced 0x256c41383e91331 0x92432f8279106e 0xcdc19c88351062) (w 0x17f42fb83311352 0xf8c1098231099e 0x52c2c7805d07a2 0x244236408380d2)) (q (w 0x34e0ff80bd018a 0x1a2258c9270abd 0x13242fe455b8666 0x192603a80be8bab) (w 0xcc433bc4cf0bf9 0x11b2343c0690d0b 0x1a2606280bd0856 0x2662346c481082d))))) (q (q (q (q (w 0xce4124827904f6 0x13241f485fd0bee 0x163c02e83d10426 0x1a1c04182e900d2) (w 0x20244ad880e8107 0x1ab619c86768d1f 0x8c434786af80d2 0x1a1e041868707c6)) (q (w 0x1a3e32f86af103d 0x2724357c339103d 0x1124343868f0bf2 0x1741e8808307e6) (w 0x6ba041c0690b22 0xce440e46878302 0x133c04180690bfa 0x27cc176408380d2))) (q (q (w 0x1ae651b80828d1f 0xd7e1af835d0be5 0x12ce1e884b31409 0x191a367c3530719) (w 0x1bfc1e146478c2a 0x157c36dc7390e76 0x57c28e84968dbf 0x13b44f546e183e6)) (q (w 0x5641c184970ed6 0x1b840ed4159822a 0x184c0ac83f3080e 0xacc32e85e90c02) (w 0xce42fa8249056a 0xf441f182130462 0x1a42a9859100ba 0x20c1b886b90c36)))) (q (q (q (w 0x20e0348677060a 0x20220acc67700d1 0x20c0ac83310672 0xce4407408380d2) (w 0x281403480830cee 0x2692041c05d07a2 0xcc419c82490566 0x17426482130bfa)) (q (w 0x1a42c886b90106 0x56619b85fc8107 0x1a433b80830ab5 0xe3c13983928107) (w 0xe4e3018934871f 0x133c2fb455b8a4e 0x1b864fe8a088d73 0x20c35c470987a2))) (q (q (w 0x13442fb406980d2 0xce41244083911a 0x1c2415985f90662 0x20e02e82130106) (w 0x84c12482b30dc1 0x2202384c05d07a2 0x1d6c30f85ad0b0a 0x47c1b883830ed6)) (q (w 0x1e8441f88711052 0x17dc1f184cb0e23 0x1c74265888a8e3b 0x8c4300860d0bee) (w 0x1c7e48e82ee8e3b 0x1ce61e0893b061d 0x93c38e85410ca9 0x163c034870912ea))))))))) (q (q (q (q (q (q (q (q (w 0x284c414475d8b22 0x1d743d0883f10e2 0x8c438e86550a3e 0x1c24127897507c6) (w 0x1c262c7859100d2 0x220238ec98f0c3d 0x16ac52285f7098a 0x17da32ac54d0caa)) (q (w 0xfa432a475d898a 0x1a42c8858f0e12 0x195418a86e08cab 0x17e42c8805d07a2) (w 0x195626585f6862b 0x1a40418315111a 0x113453940838b22 0xf4447181db03ae))) (q (q (w 0x11d4533887e862b 0x143c057849707d2 0xbbc07180ed0f9a 0xdc445683e30462) (w 0x1a444686651166 0x8fc42682d10106 0x1a3425b46e1903e 0x47c43f88e307d2)) (q (w 0x1d7c371830d022a 0xf4411886e10db2 0xb44034888d115a 0x1a3640f823f109a) (w 0xc3408a853b1515 0x1b641f9875f0dc6 0x132c34686e1080e 0x207c11f884d05a2)))) (q (q (q (w 0x223402e83d10462 0x10bc2c243f380d2 0x134435785fc8d1b 0x1a444683f30f5e) (w 0x1abe28787cc87e7 0x1b862fe8335103d 0x223426583f3106e 0x2bc3df43f380d2)) (q (w 0x2be034888701da 0x1262384ca770785 0x7841e1476188f6 0x25fc33b48bd86ee) (w 0x1a404183f30cc6 0x177c10c871091c7 0xdc41688a6705da 0xe0c3b586d71052))) (q (q (w 0x20fc43887a1023e 0xf8c11888e30622 0x8fc32f888b0b1e 0x20c1f986631022) (w 0x197c188438380d2 0x20c1f986631022 0x19fc0a8431180d2 0x270423d87bf03c2)) (q (w 0x1a9433188870982 0x2bc17786d90ebe 0xc44414837105a2 0x8fc41f865f1116) (w 0x198c1c183e91022 0x2be034808307e6 0x2bc3d0897f0ba9 0xfcc33180690706))))) (q (q (q (q (w 0x13042fe40838106 0xc4605180c4815f 0x9fa1c1c57d0b2d 0x14dc25a43f38b96) (w 0xb6c5248a588b1f 0x1b6609f88668cff 0xc82388c6031161 0x174a471c05b00ba)) (q (w 0xa540da48e78896 0x24662be859491f7 0x166a48dc51f0ae9 0x5b248ec5c107c6) (w 0xc0a498c171005a 0x90c18e41038206 0x252e25f8a8a926b 0x25a24aac17f035d))) (q (q (w 0x1542cb495b855a 0x25a6084849892cf 0x195a4b6c0310b0d 0x17bc17d496f8bce) (w 0x260e2f782fe92ff 0x2724b4c47b12d1 0x1a04004498f886a 0x266629c84ba8d03)) (q (w 0xea24cfc0a303b5 0x9e41c843a9875e 0xebe11582fe8723 0xb6c45d82b30641) (w 0x269649b86429177 0x1c024d4ca4b05fd 0xad40ed47018e06 0xb3215ac3ad0646)))) (q (q (q (w 0x22ec4e249b38516 0x26d630186209177 0xc724ddc0d70be5 0x11943bb49c180b2) (w 0x2716286849688cb 0x164a4e8c59b1139 0xa442c249d78afa 0x23ce47988be93bb)) (q (w 0x282c13f83ab0cb1 0x232e01a88ca93c3 0x1862173c21505cd 0x169c2e846198b56) (w 0xfc61e883f08ba3 0x15fa1fac3d107e9 0xf3c1f0457f87aa 0x926109824887c3))) (q (q (w 0xfda125c2130495 0x169c2e943f787a2 0x16f62d285bc8ba7 0x16ea2dfc5a50b7d) (w 0x84411645bb8b4a 0x8be108822e845b 0x25a206ec35d01b9 0x8444ad435d8986)) (q (w 0x239e2d388e692b7 0x171a11ac20b0469 0x16842bd45c78b3e 0x86e104821a8af7) (w 0xc522d0c32b0cfd 0xabc462431583ee 0x25e1e78096855f 0x2233fc01711b5)))))) (q (q (q (q (q (w 0x19cc004467d8cfa 0x2633d80088ce7 0x9ba067c695019d 0x1b34137467b8d96) (w 0x9be368826e8d2b 0xd32365c6eb0699 0x1c34202434d8dda 0x1b4638784048d9b)) (q (w 0x1012375c7130809 0x1c5c20246ed8e2a 0x108e38c8422880b 0x15ea21fc71b087d) (w 0x1d3c2f2457b8e7e 0x17963a885e48e1b 0x1b2a067c76b019d 0x1d7c38646cb8ed6))) (q (q (w 0x1a4e3a486928e1b 0x10fa211c7490845 0x1cec355443f8e92 0x1aee38186ba8d57) (w 0x1b3233dc7570cf5 0x1d6433946cd8eae 0x1a563ac86948ce7 0x1afa368c7590da1)) (q (w 0x1d4c36246bf8ea6 0x15ee3a9857a8d8b 0x9ba004c7410011 0x1d04375426f8e82) (w 0x1a4639786908dd7 0x1ad234dc72f0d35 0x1cbc39646b58e5e 0x19f6397867c8e07)))) (q (q (q (w 0x1bca376c72f0dd9 0x1bd436446f38dea 0x1a7637a869c8d93 0x72207c40f0039) (w 0xf3c00e43d387a6 0x1bd63ee801c879f 0x72387c8630039 0xf4400e43c5878a)) (q (w 0xf561ea801c87a3 0x72204c4090039 0x203400e4415882a 0x1c5642c801c8e27) (w 0x7238bc86b0039 0x214400e471990de 0x1cb641d801c8e37 0x72397c85d0039))) (q (q (w 0x215400e473b8f3a 0x1d06412801c8e7f 0x105a00ec7bb0039 0x1f8420b401b8036) (w 0x4600884168e93 0x1d2200bc017082d 0x85c2bf44178ff2 0x37610a80dc8aff)) (q (w 0x1c3a37ac2070de9 0x1f7c1e2470f8fee 0xf5610b83d4878b 0x1c4a107c20f0af5) (w 0x1fb438a457b8fa2 0x1c5640087168e27 0x1c6a38bc8050e31 0x1f6439647198fca))))) (q (q (q (q (w 0x1cb63f8872e8e37 0x1cfa397c7930e75 0x1f543a0473b8fd2 0x763d9801c8e7f) (w 0x25a3a0ca2b0645 0x2c33f409783ea 0xdbc1b887ca8cff 0x5c00d88668e93)) (q (w 0xf3a3a7c8a50022 0x219a3a8c1350256 0x165a095c1350256 0x1ba41854753847e) (w 0xa6c31a47578eea 0x17a43afc5bd0eb3 0x23ac24b849d085e 0xb7c17f476b8a1a))) (q (q (w 0xea418f479d844a 0x11e41f38a268f77 0x1eda3eec4a70956 0x18c23f0c37106ee) (w 0x11fc1e7475f8ebe 0x1fde11f85948fdb 0x2f23fcc5ad116d 0x2582406c2ad0572)) (q (w 0x209631c86350522 0x289a41dc60d0cb1 0x117c2024851822e 0x17a425c445f88b6) (w 0x24350812690ab 0x1a8616e8360824f 0x183c2a284810e0d 0x216616c830a8e0f)))) (q (q (q (w 0x148c2ac485d822e 0x21ae2a6883a90c7 0x76a2a1c5430e9d 0x2434c486f813e) (w 0x218e2788862918b 0xf8246dc4310139 0x125a475c42f0076 0x18d24b0c519021e)) (q (w 0x44424b49698866 0x152c2a2874e93d7 0x27ee072867c93e7 0x22b400880170e2d) (w 0x280604780bc93fb 0x46c4284a03813e 0x168c30f88a690a3 0x38c24b4a058b3a))) (q (q (w 0x28262a584ba940f 0x219a509c6070c41 0x1b6250ac13d0286 0xec441d4147828e) (w 0x169c15b89d48db3 0xa8c1874a178426 0xda45094a2b854a 0x231646280f49427)) (q (w 0x28ea517c54d1165 0x17ac31a4a3588ae 0x167c31e4a378602 0x11ec24d459f8b46) (w 0x292601d83ce948b 0x1c4a525c2430649 0x294e008801b002e 0x291252ac66d0cb1))))))) (q (q (q (q (q (q (w 0x1aac0a84a5987ae 0x29261088a4894bb 0x1c62536c60b0c7d 0x21e400d8011002e) (w 0x1bc637883a494df 0xefa0a3c147096d 0x11ec25e4a718e02 0x1d5437d83be94e7)) (q (w 0x2a261d3827e94ef 0xf0253aca7502ad 0x14243a749a5934a 0x184431b45098a36) (w 0x126421683e0951b 0x3407f8a8f892e 0x2a4e00883e09523 0x2a5624b8499085a))) (q (q (w 0x1bb2506ca0d077d 0x28ea54bc5290a46 0x27f2291c5290a46 0x125a294c8ad0036) (w 0x24ca4fec47b0982 0x84417d49338cbe 0x22e42ae4a99842a 0x233c1854a9b82ae)) (q (w 0x28c41e14a9d8dee 0x922518c3750b62 0x2a7e2cb8593056e 0x15fa52dc75514b5) (w 0x25a4499457f8b52 0x25a627086189267 0x18f2550c48307a5 0x2440da4aa38c06)))) (q (q (q (w 0x2a9e05180c2954b 0x2f249ac3ad1269 0x11142e94aa9813e 0x2ab621783e09557) (w 0x1652557c4250e9d 0x18ec2c98ab18106 0x34400883d09567 0x125424c850b0a02)) (q (w 0x16c2594ab580b6 0x2ade26485fa8967 0x12722fdc6630bf5 0x4cc4964ab98a1a) (w 0x14c4b3492d898e 0x17ee26885fa92cf 0x1564486c90d094d 0x180c4ec876c9577))) (q (q (w 0x13e41bd88bf13b3 0x4e44bc84b8957b 0x12dc22483f4957f 0x2b0e2418ac18972) (w 0x1bc0fc812f02e1 0x5b40288172958b 0x27a64f48622958f 0x2b262c980690b29)) (q (w 0x160a565c57d0b09 0x11ec25c4acd8afa 0x2b461238382959f 0x270616d89c114c1) (w 0x2b22487c90f0ab1 0x71c0d64ad38afa 0x11dc55d41bd837a 0x11de2778521038f))))) (q (q (q (q (w 0x16bc4fb88d50c45 0x47c2544ad589ea 0x2b662be85f295af 0x1b7256dc2d105dd) (w 0xe424b4a5d94ba 0xcd44054039892a 0xbf416f8a4895bb 0x3b40a84adf8606)) (q (w 0x2b8e0f7815095c3 0x2382572cadf0935 0x18fa573c527073a 0x1db43ad83bd1442) (w 0xdc4386874d0df2 0x180c1e683cb05a2 0x1704569470d873a 0x216c32188571443))) (q (q (w 0x2b5a574c7230ee6 0x76a575c3cb0792 0x13344834aed857a 0xb141b683c2920f) (w 0x11ec26188ee95df 0x2bc614b822c91df 0x126a579c5c90b35 0x146431b4af58b02)) (q (w 0x2be619c880a95ef 0x2bee25b84490971 0x20ea57ec4c1096d 0x10b424c4aff8cbe) (w 0xb0412e4b01892e 0xf0c1188b038432 0xb441b88a6705da 0x202c56e8823160b)))) (q (q (q (w 0x18434587010bfa 0x2b5c3928a1102aa 0x47c0f783c90796 0x1a2c3808b0495bb) (w 0x1c94508815500c2 0x47c1e483cb15ae 0x2c1e54e83be960b 0x198c2fb4b0986e2)) (q (w 0x2c3626885fc9617 0x1272587c39d0c7d 0x16c25b4b118a16 0x10bc2de4b13896a) (w 0x11ec2608b12962b 0x2c6622785d2962f 0x2c6e2cb8593048a 0x12f258ec2410705))) (q (q (w 0x2c6c25d4b1f8286 0x165c02c84c51332 0x16425c499987de 0x2c8e2db822c9643) (w 0xc2a592c1f70ae1 0x2782593c2d1073a 0x9f434a851f0502 0x8d436181ef072e)) (q (w 0x21843ef85cb08c2 0xa9c003885f0fb6 0x2b5c39286e90616 0x1e08f83c90796) (w 0x240a3efc5e71565 0x1b40aa485f80e6 0x2ca637489aa9207 0x208c3cd81ef1609)))))) (q (q (q (q (q (w 0xfae1f584bc960b 0x130c595c10512c9 0x138c24b4b2d88f6 0xabc06244e389d2) (w 0x2c761f78b1c855f 0x16fa597c47f092d 0x14d42754b31853a 0x2cd62be85869667)) (q (w 0x196a59bc1e102a1 0x18c259cc443088a 0x109421484950bd2 0x21b438688689677) (w 0x6c2386c6630cca 0xdd450c4b3d8122 0x2cfe08f8b269433 0x17da5a0c29b0b7d))) (q (q (w 0x17dc4324b438cca 0x1c344808822968b 0x202c4328839168a 0x21b2386c8650996) (w 0x7bc003827d0a4e 0x1e6c1688a67023e 0x17e44ba83391046 0x118442b885b15a6)) (q (w 0x214c41c83cb0792 0x213a003c80b0e1a 0x188a003c00713fe 0x2ba42524a6786e2) (w 0xe7429383cb0792 0x2ba641c870d10a6 0x1e6a5a2c37105d9 0x21a441c8add15f2)))) (q (q (q (w 0x214c2fe80070cbe 0x2b76574886d0e1a 0x133c57ccaf90bf9 0x2bae41c8aeb0f36) (w 0x15f426789b71609 0x216c405885715ba 0x1c8438583ff00c2 0x197c434846115d6)) (q (w 0x21841e48ae910da 0x1c344298839078e 0x3441e24721800e 0x12dc58989fd0072) (w 0x15744fc851f09da 0x1a45814add88f6 0xdc425a83c305da 0x2b4c411864b05a2))) (q (q (w 0x202c42d8857066a 0x1a2c4a783ff00c2 0x2b7439e87350e02 0xf240f7847b015e) (w 0x186c3348839078e 0x1c8442784c1000e 0x1e6a1e3c70d10a6 0x213c26083c715f2)) (q (w 0x1c3442984610e42 0x2b7619a80ae878f 0x2c4c07183e90ce9 0x190c28f8ae3096a) (w 0x1b9c37486ab0eea 0x11ec260839d0616 0x2446488864295d3 0x2ba408a84b70a3e))))) (q (q (q (q (w 0x2bc19c879b03de 0x208c16884c108f6 0x215c56985c115ba 0xe74230885b1016) (w 0xf1c434865f10da 0x1c34429883910c2 0x2194390884f000e 0xf1e0f483be800f)) (q (w 0x2562386c2251595 0x2872390c1090986 0xcc42fe48398902 0x214e24084b6909f) (w 0xefa42bc33110c9 0x8fc12f486186de 0x25661d8832490d3 0x23b250ec50d0929))) (q (q (w 0x2bae2868ae98cc2 0xbfa57cc23f0641 0x7ec0b64b038212 0x14c02a8abe960b) (w 0x2d1e16782ee957f 0x1c42b867710c9 0xa5614a822c90af 0x2d2619382250e09)) (q (w 0xefa5a5c4930b0d 0x23941864b4d86e2 0x1a861d586a0969f 0x12ec25b83ef1541) (w 0x144404881ac9543 0x2d4615885d28a23 0x2d4e11282dd05f5 0x2d5620f84d70809)))) (q (q (q (w 0x2d5e1d083a31299 0x1d4a5acc03b0459 0x270c5464b5b8afa 0x6c3974a8d84fe) (w 0x2d763d48011002e 0x29ea1acc3590315 0x23941854b5f8752 0x2d8646688cf023e)) (q (w 0xa6c5b1c34f04fd 0xb9a5b2c6350c62 0x258a5b3c0d505ee 0xd640ea4963825e) (w 0x180c1bd899686b3 0x87c165825c932f 0x1afc10d4b6980ee 0x11442e84b6b9472))) (q (q (w 0x149c4c24b6d857a 0x2d125b8c39d16df 0x1f3a5a2c209041a 0x133c2fe8b738672) (w 0x1e43ce86f496eb 0xf8c255479d80e6 0xbf406886f496ef 0xc7411b89d50b42)) (q (w 0x1fd41038a611382 0x1bd25bcc32b05b6 0xb6c17e80d10282 0xeb44ea85a10656) (w 0x26ea5bdc2070fea 0x9fc37a857f06b6 0x81c10e823d047e 0xc843e782db0fea)))))))) (q (q (q (q (q (q (q (w 0xbec2d082fd16f6 0x81c3fa83ad13aa 0x2a222bfc32b05b6 0x275417d857f0452) (w 0xb6c3fa8207075a 0x2de43e742078656 0x42c37a4207840e 0x7843d8810b8282)) (q (w 0x344085457f81a2 0x168653b81508217 0xddc2bf80e3022a 0x81c3ff810b0f62) (w 0x42e19589c1072a 0x34408581110de9 0x1fac5a487ce8217 0x8fc3f7410b8216))) (q (q (w 0xcac16d810b0642 0x694060410b8f9e 0xcac33b41a5818a 0x2462085c10b0f22) (w 0x42c3fd42078486 0x15fe49784a68217 0x1fea48cc5f105fd 0xcd43e7492f8cca)) (q (w 0x24bc53bc5f91377 0x47c186492f8ff6 0x2d261148a629513 0x1e4253bca770ff5) (w 0x1f8c2678b71023e 0x1f9c19a85fd15ba 0x1dd43738723125e 0x82c10689ab0dd2)))) (q (q (q (w 0x1fec3e7810b0fae 0x197c3fd492f9006 0x2ada497ca77125e 0x272c31f4a77866e) (w 0x26ec0574ab7873a 0x19742f484bc95bb 0x2dee26585fc96f3 0x82c54449bb9376)) (q (w 0x260c4db4b7d841a 0x2b8c0aa80e300c2 0x2df40f786e70d56 0x89419a892f0fea) (w 0x1f8c08f89bb0fce 0x42e08587d715ba 0x26ee31e8a210fdd 0x180c56ec5270c79))) (q (q (w 0x1e440b1879c96ff 0x42c2be85fd136e 0x1f3c3f787eb066a 0x157a085c92f0fea) (w 0x42c3fd416389f2 0x1e762258a7c8217 0x25ac5a2492f8b2a 0x1f3a4dbc10b0fa6)) (q (w 0x2e063fd8b45865e 0x82c5c08a890fad 0x2a264db86e3041a 0x2a243c88b730ff5) (w 0x149437984049513 0x157456a84ef074a 0x2df40f789f9077e 0x2b4c2e08b7f06e2))))) (q (q (q (q (w 0x132c3f384610fd6 0x1f6c13682690bfa 0x1be408587d30fe6 0x26dc3b687330dc6) (w 0x9a63f787fb1512 0x1fec13486770f21 0xcbc2fe42699512 0x10d414e85bc84db)) (q (w 0x1f6e4ab82ec8de7 0x8fc5ad857d125d 0x255e19785f88fe7 0x1ffc544c6650ca9) (w 0xd8c1764b7384d2 0x200c30687da9703 0x3b43d8851916e2 0x1aac391877515c6))) (q (q (w 0x1b8c37386e912d6 0x8241068b7d023e 0x9a43ff810b0fa6 0x1ec45a287d68f63) (w 0x1f9c2fc86b90f22 0x17a424d47b196e6 0x177c1f1819c8fb7 0x1fbc3f589bb16b6)) (q (w 0x1cc446688f10f9e 0x1184528855d0fae 0x197c40185270416 0x7bc13487ff0f62) (w 0x1b8a134cb730fce 0x83410589ab1246 0x82608587d30412 0x9a43c8cb750f21)))) (q (q (q (w 0x1ec628c863484d3 0x1fea188c2c90621 0x110c2bb426984d2 0x26ee17083609247) (w 0x2946255891d0afd 0x164c11d864b1631 0x130423d8383096a 0x1ffa58cc57d13fe)) (q (w 0x273407186030cea 0x834105839d0412 0x192c55942098fea 0x27fc28f82091006) (w 0x9a43f183e907de 0x1bd427680388413 0x7bc39980db13ee 0x19143f389b70be6))) (q (q (w 0x197c55986630ffe 0x82425b83ef13fe 0x1fbc3f5857d1632 0x13043e7826d0fae) (w 0x83613487e308f6 0x19d43f380e315c5 0x26dc35587ff0cca 0x200c4f186e30dce)) (q (w 0x82425b8115041a 0x15f458c83ef07d2 0x9b43eb87eb0fde 0x1f4c3fa820b13fe) (w 0x1f8c260847b0216 0x1fec3c887cf04d2 0x11ec25f89c48217 0x82e42b879a8413)))))) (q (q (q (q (q (w 0x2cc2106c3cd041d 0xcac4e0420f886a 0xf3623d8afc84d3 0x144233ac4271675) (w 0x16745aa45118406 0x1e4619b86768deb 0x24ca3cdc0131585 0xb1451847cf8c1a)) (q (w 0x1fc00580808fa7 0x11cc203847080ff 0x11c623f8a908103 0x27ea239c65f0f9d) (w 0x2bd2075c10b01d6 0x18d431c8a370bd2 0x1f3e08783870a32 0x18e42f488eb0935))) (q (q (w 0x43c1c3895f146e 0x1bcc0da47d78a32 0x27223f1c6390de7 0x23345a747e78cc2) (w 0x46425447eb919e 0x224c52947ef88f2 0x1fee08c84a68feb 0x1ffe039823d04bd)) (q (w 0x1b46368872b0a5d 0xb6609082d90619 0x1662154c2a90b8d 0x19142f948038b96) (w 0x23ae2e5865c90af 0xfca499c2251101 0x15c21f9c59b0b4e 0x197c4e449239246)))) (q (q (q (w 0x26de289863692bf 0xef24e0c4bf1439 0xe7416889cd953a 0xae414c8b6293f7) (w 0x75c4a181ad035e 0x14ec09e8aa08573 0x18f2006c019001a 0x752304c6090a56)) (q (w 0x11a400841d583fa 0x198436c494388d6 0x28c62f6849a943b 0x106e2ae841b0ab1) (w 0x22337c10b0cdd 0x42c33940098216 0x1a0608586808ce7 0x19f2513c10b144d))) (q (q (w 0x42c369467d8216 0x1b5608586d48da7 0x19ea51cc10b1471 0x42c34a467b8216) (w 0x9be085826e8d2b 0x49a3eec10b0fb9 0x42c4a641278216 0x231608588c4929b)) (q (w 0x2d5a428c10b10a1 0x42c5b54a538216 0x2a461b889b48217 0x2a763d584c310f5) (w 0x2a7426084cf0f3d 0x3dc0808866953b 0x19f436382349587 0x1bae375872895eb))))) (q (q (q (q (w 0x1b4a394c92b05d9 0x235c1904afd8cfa 0x1fde2be87f69633 0x1b02538ca710ee9) (w 0x212a598c21b0cfa 0x1cea59dc84d12be 0x221c00d8011002e 0x984017825a968b)) (q (w 0x2d562f58630969f 0x2d5e14e829b0369 0x1664519c2131465 0x37c274818a96c7) (w 0x13a609c8a8a81bf 0x13f6366872709f9 0xbb417780291661 0x1c9e1f284a48d9b))) (q (q (w 0x2a2e13882790715 0x28b2378c26f0de1 0xfbc2cb4a2d864e 0x28ea5b5c2411663) (w 0x25425b9c5250a42 0xc8c18f8951846e 0x25443dd4b75865e 0x47c18549518646)) (q (w 0x15453e4b7d85a2 0x165402e85929707 0x2e1e2d485a7170b 0x5ca58fc3ef163d) (w 0x18ca5c4c17101a2 0x2532319c5a50b56 0x195c4564b8b8b62 0x2e3e0838172971b)))) (q (q (q (w 0x29a25c8c11f0955 0x1612534c32507c6 0x178c56b4b938432 0x2d642c14b95861a) (w 0x169413a8b598b0a 0x4842534b978b52 0x2e6e07c816c9733 0xb32496c47b1259)) (q (w 0x15ca13ac27b04ea 0x2b24452427b8a1e 0x2e7644385a90b4e 0x9442fe84c514f9) (w 0x22942ca8b870b26 0x9d42d484130b4e 0x11ec4e04275973a 0x143423d80388827))) (q (q (w 0x249e49389e69383 0xef213ac2751135 0x19cc0924b879256 0xe5408a8324824b) (w 0x2e7e0f783c0973b 0x12f25d0c2cf05d9 0x2c824bcc14512f2 0x16942c24b2180ba)) (q (w 0xcbc40c4ba38b52 0x2e9e2ca889a974b 0x1f1c0b381a90179 0x7c40f487a90f0e) (w 0x7040e889ef03de 0x147c2b08395110e 0x9d44af86570bee 0x13b431983630b4e))))))) (q (q (q (q (q (q (w 0x59e2d585a50c62 0x221a0d4c3391031 0x1bfc49289f70a1a 0x13b43198363077e) (w 0xe742d585a50c62 0x59c4568ba5108e 0x144c3e341679152 0x1ea40f781e1110e)) (q (w 0x22a431881670352 0x2df20b3c5a50b56 0xe745c641a99312 0x9d62d385ab072a) (w 0x7bc0d489ff10f1 0xce43d4884704ea 0x59c19a883106e2 0x19544434167974a))) (q (q (w 0x59e2fc881902ce 0x2b9c47287570c85 0x9d6293811f073a 0x16a42d38ac91135) (w 0x15860b38665110e 0x17f22d2c3351031 0x2acc44d45ab8672 0x19a2319c5a90b4e)) (q (w 0x17f42b081670996 0x15862d281678c66 0x15845cb824f174d 0x169c0b388931746) (w 0x86417941678b52 0x118429385568ac3 0x1264082851c8b4b 0x29d41e1451d892a)))) (q (q (q (w 0x238447287568b4f 0xe7408f85a98726 0x1d5e1ca8b7c8c67 0x2e423c3c36305dd) (w 0x12fc2b747a98a4e 0x206628787c78a76 0x11fc171813b01c1 0x14ac2968a3a81c3)) (q (w 0x211e23085569063 0x15642ae84ef08bd 0x46408e868090f3 0x181c1b5861e910f) (w 0xdd416283bc86d7 0x226e0f78b4c9127 0x47c02280431729 0x8d434a86c2808b))) (q (q (w 0x22b60a2894a9153 0xe661cf83990da5 0x59c45248e1952e 0x2296086840c82cf) (w 0x289a4b1c06f12c5 0xe5c51c49898246 0x28762a08a1c94eb 0x29ea54bc6070c3d)) (q (w 0x2a5a5c6c5cb0766 0x91c2cb4a9786d2 0x2e5604f805e9723 0x65214ac0330529) (w 0x172c3f34b97810e 0x216609088588fcf 0x64e0c9818f077d 0x19fa13fc16704fd))))) (q (q (q (q (w 0x59c18d467f82ce 0x1d060b387408637 0x270a45dc1671175 0x59c1be49c382ce) (w 0x273e0b389ce86fb 0x256a18ac1670629 0x59c1d4495b82ce 0x27560b389d48753)) (q (w 0x1eea4f0c16713c1 0x59c00847bb82ce 0x20960b388248023 0x6a00bc167002d) (w 0x59c54a401b82ce 0x2a4e0b38a92952b 0x2d9255ac1671569 0x59c5af4b6582ce))) (q (q (w 0x2a360b38a8c96bf 0xae24a1c1671285 0x59c5ba42b982ce 0x2d8e0b38b6296eb) (w 0x2542519c1671465 0x4439f416782ce 0x2e8e1cd86d292a3 0x1c6a529ca530da1)) (q (w 0x1c525d2c0110036 0xf8c2544ba78036 0x6c00b89509753 0x85410882fe92a3) (w 0x59e1d881668423 0x100620084030a5d 0x100e008801b0af5 0x76a297c3b304fd)))) (q (q (q (w 0xd6609780ab06b2 0xbb25d5c0890079 0x5c5d34bad8bc2 0xa0c1de4ba78022) (w 0x1b4a5d7c2ed0d9a 0x18825d8c36506da 0xf9c2544bad975a 0xecc4754bb38246)) (q (w 0x7cc0fc877891d7 0x2ede1128b34976b 0x70c4e182c90179 0x2ee604481ad036a) (w 0x5525ddc0a30179 0x4d44ae406380c6 0x2ef60bf827e92bb 0x270c0da81af011e))) (q (q (w 0x2efe35e821a835f 0x9fa516c2251459 0x17a1d3c3ad074e 0x18da11cc2390152) (w 0x5c00e4bc196ae 0x28925e1c0110036 0xa4c31c4a2583e2 0xae60be82b8978b)) (q (w 0xc225e3c9d50c69 0xaa62e382a90736 0x2e92201c0170805 0x255413f45c7802e) (w 0xa9c11a49559386 0xb6616c8859174b 0xae25e4c0d10e7d 0x50439d42b98252)))))) (q (q (q (q (w 0x171431f4bcb8276 0xae600c82b8979b 0x1fde5ad88e70fed 0x2f3e1d38a2904fd) (w 0xeb41d389c31781 0x2f062f385ef064a 0x165447383ad15d9 0xa1c10d4aed8ea6)) (q (w 0x2c12143c2f105de 0x4ec4334bd18262 0x24bc2cb4bd38282 0x2f564738594925f) (w 0x239a5ebc1ef13cd 0x197c4854bd98576 0x2f6e5c182609217 0xc8c46b8bd90ea5))) (q (q (w 0x20b25ecc3210bde 0x298a510c63d1442 0x1b43c44bdd8442 0x2f86097886697bf) (w 0x11ac3a74be38252 0x282c3504be588d2 0x14fc3a746a184fe 0x2fa62a3874e97cf)) (q (w 0x280a5f5c2c70f11 0xe1c0814a0380e2 0x2fb62da827e8207 0x1a825f7c5cb1565) (w 0x1c043a546a186fa 0x2fce2e0859497e3 0x18b42c24bf58c7e 0x8ec164825a97ef)))) (q (q (w 0x2fee371830a97f3 0x9fa5fec65f12e9 0xbf418182dd043a 0x19f2600c37d17ff) (w 0x280a601c73b007e 0x1140aa4a038596 0x2e2e2d78b8a980b 0x1d3a603c967125d)) (q (w 0x296c0aa4c098302 0xf0252dc06d058e 0x173c32e4c0b8586 0x28fc3a7854f181b) (w 0x7ac52d4c0f8be2 0x30462e4874e94b7 0x14ce299853d0e9d 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1491011),(4,1805979735667294212),(6,1040455223477985427),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(28,120960776290437),(34,103374594950219900188172295),(49,10330320810210796642311),(52,1121523314164293729),(62,15790975927630359339028),(63,92369178460297),(64,15034097808),(65,1121523314164293758),(75,65591494578024475215929478),(87,16711868600),(88,18135842874288826065534996),(103,124824616366432827151122451),(105,554659403773521579766935830664),(108,4611965271844411719712),(110,100067639189659),(111,116010960257179),(112,12282208403),(117,14942159953224739758086),(125,846777897163399315),(129,9334881263145278742681),(133,3910970977696532963332),(146,25994340200031293565616132),(147,25994340335139282386731012),(149,1116993323170717828),(163,74961592143371466979074180),(164,62870636653085369849487502),(172,136903694655641),(177,12987070831176628568093),(179,77075810226505036154028182),(201,1441203012210237461),(206,12618144956902162448454),(207,1144031964371361887),(209,125909249327237),(210,62870636581021727692275848),(211,1540278906014556182),(212,26296424243129542303285273),(215,626464157218677832465591206033),(222,8228238735114278961292),(227,29319919527921814218211350),(234,8302034716959037333646),(259,1071983720276615343),(260,139103322169492),(261,548888),(262,3252323),(263,16913375373),(264,101167217795220),(269,160531650748420),(278,810742502202318980),(279,1026919682631049348),(282,161631296610310),(284,7305698876042572267655),(292,819750800968704134),(293,1035927981531652230),(308,1121500773102297223),(310,136903694672041),(311,1806001728584532012),(314,4685968444013389733913),(317,9445746397715199426717),(318,29319919505397767626555414),(319,102266259734690),(323,11364509429636689723396),(330,98967322140813),(340,110628150043578850586583093),(343,4564057206446336809721012212007047),(346,8191183131675536392342),(348,67103500276666613709832339),(364,11438305431822815879174),(371,837769598330101906),(388,1396149973036736550),(392,7674633757517434462344),(394,8301953676907440742550),(397,1135033015347019909),(409,12416393268),(421,155039394127890),(422,126941712344346214680379418),(428,549711271537550547573542109319),(430,118210654806169),(431,124258908332187),(432,9224227824150620029085),(437,1711436585125765173),(446,851279847053607069),(449,127008962560166),(455,138551150149788),(456,1135011021691650204),(457,1720444885033271351),(460,1819524075560099884),(467,105015642783906),(468,1148522920622260386),(471,8449437547608159715461),(474,76774980719648480066453646),(482,80273342496835),(483,1441205211233746973),(486,136904097587350),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(490,124804368744580),(496,125358017388676),(501,8191322758109539254407),(504,126458200178887),(505,631419243840446821342454792354),(506,126457663250566),(507,126458200121478),(512,1576329145255452749),(513,119860593524904),(514,15053020595190753755202),(516,923326993851793540),(518,1031445275443626117),(519,932334193106534532),(521,139103322169540),(522,986377388634980484),(523,119860593524899),(525,1585320401457225760),(529,128452353245149422426816524),(543,128452427041132916653998094),(559,15053020599039849799746),(562,83572548050968),(568,125358822563987),(569,1148557009912176828),(571,4612122917624860639254),(578,9224371956933029240979),(600,1445708812874547232),(601,14966907031),(620,137454121574547),(621,1387141674270367780),(625,120411020026004),(627,9371954918370892693659),(628,999917878961954969),(638,262472305979671133941301526556),(644,1139547059999326365),(648,8301958157414907936913),(654,623989487689483386902231416985),(657,119688342092277903713206338),(660,1144034165945630846),(663,1148522920823586978),(665,1148554259522642124),(673,9408956492909435797708),(685,14093884498192760496183),(688,1387199398966370324),(701,92368775725188),(703,115465033918161135642271766),(711,8302007728900404797638),(719,210015244607582),(720,2287666498711490576404),(722,1585336894333091927),(723,2213825479221123907592),(724,38388006882169101574660118),(725,136903694557337),(733,138554371768492),(734,130307430383788),(735,138554371571884),(739,981897982156128310),(744,131407076245678),(745,139654017433774),(746,136903627571353),(749,2213825479221123923976),(754,1945622115810689074),(765,1148554809278136473),(772,1720444884026613847),(780,1144052860663316666),(782,100615851262099),(793,4686035996358532849689),(803,140203706269883),(804,62870046267194771252543621),(810,17181909217),(823,1751936540138848260),(824,1855536379099578400),(825,1769950938648330244),(826,1153060607324987597),(827,16711614617),(828,15385147558008749203476),(829,1751958533056086060),(830,1823994134176776196),(831,4422080338314117699579800034803847),(832,1842008532686258180),(833,7748447747163028619411),(834,16711606425),(835,8117553784115428565140),(836,67707446749699107198189704),(837,3547445),(838,1031448573240713380),(839,2287666510258040504352),(840,3318029),(841,3481873),(842,1769972931565568044),(845,3318037),(846,3350805),(847,4686035995257209282592),(848,9408654724793481052317),(851,13023964316573926596628),(853,3514649),(854,16711491737),(855,1144038015242321948),(856,3219739),(858,3318043),(859,1711436586065690677),(860,17181909145),(861,3547421),(863,3252517),(866,3252519),(868,3350823),(869,124826092160020613624643610),(870,762591013689665897835383635974),(871,1135011022027194523),(872,311992929976338370547801489474),(873,1819512527466643500),(874,1842030525603495980),(876,1153061709319749815),(877,194067829227552),(879,3579082725449863135264),(880,1144051209046761598),(882,3449143),(884,3547447),(885,12876304794493026664514),(886,14942340130748496445506),(888,38085074311363111413989420),(889,71637267518359673010102420),(890,15053034108739421585474),(896,3547457),(897,3318111),(898,828762948898160788),(899,139102919516317),(900,2213825479221123923988),(901,3481929),(902,1062976521021857961),(903,80273342496875),(904,139654620749947),(905,125354124558468),(906,1134987379439861884),(907,1143994578694602878),(908,963850593599782998),(909,819735405523927094),(910,37783433354932895502188564),(911,1400652473018236948),(912,120960708944025),(913,3514711),(915,1540282755446358095),(916,1445688469291941924),(918,126453636186244),(919,684627416702812184),(924,2287643989510319243286),(925,1008886589873487968),(927,810728206269186100),(928,8523251547150365327510),(931,3481969),(932,138548934582325),(934,1860053722890649650),(935,136354073264332),(936,7268841412844082880644),(937,1040455772025577641),(938,3449113),(939,11437841561061196996633),(940,9445872513899875238061),(942,140754200305879),(943,9445872513899271258316),(944,118761685811348),(948,8117414157133615890579),(949,9445872501804441993364),(963,1387212592636117012),(968,16711590041),(973,1035946675980648595),(974,131406002446470),(980,103367843486942513972305945),(984,1153060609606516893),(989,77075810226508334890238102),(995,1013430876867526816),(999,1153060608197173405),(1001,68725651120160),(1003,1153060608130064541),(1005,138003474841748),(1006,119998505593084561080893444),(1007,1148555910400819431),(1008,98966516506685),(1009,633901773084911518938060529812),(1011,9408979015306290380975),(1013,15237433991081509568534),(1014,950367834143244420),(1015,1540278906014343187),(1017,8523427204028507168902),(1018,125358956986572),(1019,9371986446864738533545),(1020,9335178537550632951861),(1021,12617996332616565071891),(1023,6789226070776663449735),(1025,1148544911861473446),(1030,7047444454062500708488),(1036,1013428127618302109),(1042,77380587498732848208527522),(1048,119688342092276803664707650),(1052,120411020517526),(1053,1153061709319749822),(1059,193520556818524),(1063,136903694672025),(1064,14647012062339038109700),(1065,999919528296767638),(1066,1130522268155822230),(1067,9482775003198496850098),(1068,1396163717401862163),(1070,1396149973036507155),(1071,68010047175517984041123975),(1072,1441185969176051741),(1073,12987079838376621506589),(1075,136349240836228),(1076,8523224525001905701000),(1077,1153061709319692478),(1079,8191210140627239051399),(1084,1010265462141159845005571407904),(1091,15089828501747556081668),(1097,175930249560109),(1101,11806479210458009477145),(1106,1031445275443699845),(1108,3910970977696532979718),(1110,123709958054071),(1114,117661570228391),(1115,9335178537559155777589),(1116,2892057),(1117,6789226077373598974100),(1118,1441220603456757785),(1119,1720444885033271358),(1120,6383316631413488566420),(1121,1720444882952806462),(1122,19949194611137382822494212),(1123,1265563178176659478),(1124,28412966809682178847457288),(1125,108313439240333),(1126,3383639),(1127,3383607),(1128,18740379584583234373206036),(1129,3416445),(1130,3121505),(1131,130857387319462),(1132,10330568524683647590420),(1133,887303695062114436),(1134,1265563178176757782),(1135,28412966863725374375903249),(1136,314468810091802611547632033836),(1137,896317493198864519),(1138,1540282755446104086),(1139,139654017376430),(1140,138003475005588),(1141,1148555359436914863),(1142,1153061709319864540),(1143,17114521753),(1144,3383679),(1145,38388007008281438160666684),(1146,84122774044758),(1147,11363464594523139842073),(1148,1387154318519672857),(1149,66497856833789775383339156),(1150,1148557009912430812),(1151,8707854093673433104436),(1152,136903694655657),(1153,1261025489527685137),(1154,3416349),(1155,1013430876531761305),(1156,3121473),(1157,1148557009912299708),(1158,1589822351347433494),(1159,38387896215219308503482400),(1160,38387453493361538668937248),(1161,8302007694811517321352),(1162,140204713124056),(1163,3449141),(1164,950360688592978068),(1165,9445746394416664543327),(1166,1040455769877504071),(1167,1148519072331514006),(1168,1148519072331612310),(1169,9445746396616225054880),(1170,3514721),(1171,176478126587936),(1172,1445708813008764960),(1173,2629941),(1174,15101255833),(1175,1040455773099180166),(1176,7969822190145161576581),(1177,1008905833676054624),(1178,1040432681274720431),(1179,3137857),(1180,140204712927420),(1181,2629943),(1182,1441221703438303264),(1183,101715295805468),(1184,1139536614974398628),(1185,1013429776952729733),(1186,136349710721076),(1187,3514653),(1188,1855536379099480096),(1189,123709958054038),(1190,262470492037476332793191841836),(1191,3449161),(1192,981897982156111924),(1193,103366442524819),(1194,626464157218722869561577939092),(1195,140754199961769),(1196,1148518522240155798),(1197,105015844151461),(1198,7010591510957722378375),(1199,1148557009912447198),(1200,1139529467074879645),(1201,7969700589106596290695),(1202,1139529467074683028),(1203,127008760733831),(1204,1144052860663341242),(1205,3416373),(1206,1031448570488758405),(1207,1153061708313157822),(1208,1071983718196240553),(1209,140204713124024),(1210,140754199945385),(1211,68010047053911997807755400),(1212,8191322751510926254246),(1213,9335052421375286984858),(1214,9445881507353825247385),(1215,1022420481855627428),(1216,8523224521153614774407),(1217,1022418282630906004),(1218,115465033918152339079282710),(1219,703187724824897537175839735820),(1220,119989097627488584571437060),(1221,1860016886029533206),(1222,3121461),(1223,1067447680156934276),(1224,37783433305389451108917273),(1225,1391681012522254396),(1226,37783433282875301464145940),(1227,14020097521897922011165),(1228,9187519004481194483847),(1229,2213848007116409012244),(1230,118761349423125),(1231,8191210148874247389329),(1232,1157563659545469103),(1233,3121463),(1234,4685968442362444513312),(1235,38388006873147058443141158),(1236,828761849185280148),(1237,1396185707164614694),(1238,37783433305411993916112928),(1239,37783433305410893599178784),(1240,4685743240939793858592),(1241,97318457376933),(1242,1711437685778513980),(1243,9335178530961348853917),(1244,628941247698974383220416757902),(1245,9224227824150620070045),(1246,1400688211777126460),(1247,37783433282875301464260644),(1248,1139534415280136325),(1249,1139514621251829917),(1250,1139534415280095380),(1251,3449175),(1252,1153061709319880926),(1253,3137847),(1254,2287666511357552230422),(1255,1135033015347019972),(1256,1117023564639813798),(1257,636377653200402805177571516585),(1258,1139514621721690274),(1259,130857387729094),(1260,1724948484660625468),(1261,1126024165750956215),(1262,1031448571361468580),(1263,26297162157928486757777430),(1264,9445881505701738938530),(1265,1396185707164639270),(1266,1139534965237235890),(1267,193520556818464),(1268,37782916796576829731733536),(1269,990910679371653253),(1270,194067963543584),(1271,3579091739246321958944),(1272,1387177408264028180),(1273,136354408882380),(1274,2287666510258040471572),(1275,193520556802080),(1276,193520556802073),(1277,4685743240939995267094),(1278,136903963369620),(1279,17181909207),(1280,53199119357155448965939336),(1281,6383334645811997974663),(1282,208924121587772),(1283,120960776290325),(1284,972895730905170070),(1285,1148555905367113890),(1286,4612235516959716245536),(1287,4612235516959112167456),(1288,3547417),(1289,208915598639163),(1290,136353871487108),(1291,1139542110049312935),(1292,208915598884909),(1293,1711436586065240109),(1294,140204712927415),(1295,175933739204640),(1296,7748497031952146794153034841309236),(1297,136903761657942),(1298,193520556818449),(1299,1787965337157812228),(1300,8191210155471317213334),(1301,1396146124343336982),(1302,1031427681043259561),(1303,1135029716073300092),(1304,124809335308436),(1305,1040433780048076967),(1306,119687567288490562035482690),(1307,77380587498732848476881044),(1308,1783483730447679532),(1309,14610298737421724516418),(1310,9224371956933029675165),(1311,1148538865957093533),(1312,1261083214357930004),(1313,1031448573240516772),(1314,120960709066900),(1315,2531609),(1316,108312969494662),(1317,8523251546600273993878),(1318,67404108418090684514402440),(1319,1860056471401062438),(1320,7748727289405614060789395989651478),(1321,17614218290707897049534109230584750124),(1322,77078319285482020820205758),(1323,66497856775238581375606917),(1324,120960708673605),(1325,34086538362897),(1326,1391629878721429524),(1327,29319845686869884097691656),(1328,1121500773102297238),(1329,1139536614974136484),(1330,1720444882952634419),(1331,1711436585126035509),(1332,846811137941312940441556729943),(1333,1148555359906676919),(1334,1720444884026376251),(1335,981902380337037398),(1336,210560637960224),(1337,122060220711062),(1338,14610298722576773791788),(1339,1153058408234393753),(1340,2287612455515962130452),(1341,1153061709319880894),(1342,117661570228358),(1343,1067457028019355804),(1344,1153058407630561414),(1345,226505905651744),(1346,1261025489527668741),(1347,1261037034869563397),(1348,16980582625),(1349,103915929854108),(1350,76473265944715673285705885),(1351,1026939476390346884),(1352,1711437685778513973),(1353,1026940575633998021),(1354,8412697201091672653972),(1355,208915598770235),(1356,103366442524835),(1357,29319919473846178935898120),(1358,14563328024),(1359,8523413684433464918150),(1360,69823657410009289765077124),(1361,1720444885033402462),(1362,66498484090639526938181777),(1363,7674638264415596716172),(1364,6493974569610130817159),(1365,139654017458350),(1366,130307430326404),(1367,1117012568382750917),(1368,9187550532427432124542),(1369,1148554810150936802),(1370,557138307421240675575851663511),(1371,1400689311288770615),(1372,1139534415279980692),(1373,29319919527919614859411478),(1374,38388006895683748747452445),(1375,65289927187904617560219783),(1376,8486475169637499846790),(1377,1116979029519540358),(1378,972878684850626695),(1379,7969822190145161560199),(1380,1121527164602957921),(1381,129757876101284),(1382,129757876101316),(1383,118761685827734),(1384,1040457421293019271),(1385,1121527164602982497),(1386,563003284903133216),(1387,12617964804669589348377),(1388,1126026915805282482),(1389,1387141674270367764),(1390,14093884496544365551703),(1391,7268863942938726662278),(1392,10330415389651731947542),(1393,1261061223655587860),(1394,66498668558093459783843974),(1395,12655038445049581330454),(1396,1148557009039925468),(1397,140204713017569),(1398,5152304035938174120216532316586134),(1399,175925417582624),(1400,1067452079008948356),(1401,9408879933364501004454),(1402,2435177404754204606468),(1403,1139548160517439645),(1404,8523224525002509721750),(1405,972895731106570390),(1406,262463237744553761983627837444),(1407,1148557009912316094),(1408,118761350340756),(1409,828761849185206425),(1410,8302007711854148894868),(1411,2287666511357552099350),(1412,37781219506949421613187094),(1413,140204444491992),(1414,136904298659993),(1415,1720444884832075831),(1416,1013428677173084308),(1417,999917878962176135),(1418,130307430326444),(1419,136904097587335),(1420,8781690611767021191318),(1421,9371986445218155643015),(1422,1040457422433755271),(1423,1040453574143393927),(1424,972895731106242695),(1425,71637304344289428509073540),(1426,9445746397716005191837),(1427,1396185707164639254),(1428,1950128461331185702),(1429,1139529467074683033),(1430,139102650605721),(1431,120960775782547),(1432,1040455773166289031),(1433,9224385467731911786650),(1434,127008962543780),(1435,1261023840260243476),(1436,1153061706366836926),(1437,75264413921088933163139126),(1438,66498484090639526938230929),(1439,11437553330685045284889),(1440,138554371571901),(1441,139104932864216),(1442,1008926177124515936),(1443,1387207095547764756),(1444,1139536614974202029),(1445,1031448574045749397),(1446,1441220604396478496),(1447,828759099802173573),(1448,139654017433777),(1449,8449455565305607004329),(1450,1153060608667254963),(1451,8744747577974843482260),(1452,8707894651362471149736),(1453,1040457421293019305),(1454,981897982155882520),(1455,77380661434355418943291554),(1456,15237433991081979469849),(1457,8781690619463803961513),(1458,77380587633858430155210914),(1459,837771247731761301),(1460,779215655408902277),(1461,1040455773166313607),(1462,16040902799),(1463,115465033918153988346724374),(1464,115465033918153988346667030),(1465,119687567288493311217205314),(1466,75262642858011976906588310),(1467,1540340480276619286),(1468,77077802650529023699435670),(1469,16711950520),(1470,11437373172956055117849),(1471,14093884498193632993367),(1472,1387212592636117028),(1473,117661570228361),(1474,130857387704455),(1475,169878707732528),(1476,7969822190145161552008),(1477,309517956961044677848063229998),(1478,1153061709319823535),(1479,7969822190145161461893),(1480,1040455772025577607),(1481,129757741858853),(1482,7305658333200229924999),(1483,386605299501656585157741767432309592686596),(1484,12617996332616565317651),(1485,7969822190145161576595),(1486,824256599484260375),(1487,1441205211233648665),(1488,1387207095547764772),(1489,14905446627756328017964),(1490,161632437460998),(1491,1135026966690889852),(1492,1540340479806816278),(1493,59243416400319521383055493),(1494,114859316620739711664037924),(1495,6491133664182298020064097695055878),(1496,1819512527668027438),(1497,1540278906819895303),(1498,88520953921552),(1499,1040457421158785193),(1500,344402312522002174164126464620489035808901),(1501,6494042131851214160008),(1502,783720904035377307),(1503,213308208881668),(1504,42041440018426925176632528130437988500),(1505,981897982155915292),(1506,9445872506202152607909),(1507,77380587633858429484122274),(1508,6641507992001781465140),(1509,1008906931979452512),(1510,1720444884831682607),(1511,549700692219197857197966205078),(1512,8302007711856162185364),(1513,136351724003460),(1514,9371986445216544833702),(1515,193520556818457),(1516,76775312770053954499559574),(1517,64685132304258521911074982),(1518,1139536614974136489),(1519,136349105725449),(1520,1116976830362042500),(1521,136349710737540),(1522,1117016417277452433),(1523,1117016417613070540),(1524,1148554259388285132),(1525,16644177969),(1526,9335119980315284979874),(1527,1148554809681133743),(1528,3023169),(1529,127008760971375),(1530,115460939186863923771949118),(1531,9482765990501683798180),(1532,8523224520603859189905),(1533,1873531533537984534),(1534,1148557009911980201),(1535,56826302738953897734586516),(1536,55617266207346879662104724),(1537,1002799137054100239357063610372),(1538,6937351691901245574968838457573383),(1539,1040455773099180169),(1540,1117005970977038491),(1541,175926021578784),(1542,9408965499558397722799),(1543,5172633493912336950582229276680349),(1544,9408956501706602660044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2637238,get4 s2637238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2637238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fa229ec2dd04fd 0x19c0a94be98a9e 0x30562e085989827 0x197260bc5d70d6d) (w 0x97260cc1db16da 0xbba4eec22113ba 0x1a2c5d748e591ca 0x8fc4974baf8e02)) (q (w 0x2d6c02d87f29837 0x2dd61d38b748fe7 0x2be4191864d11ad 0x238c1e84c1d847e) (w 0x308614885be983f 0x28a25d7cbaf0ee9 0xb1c2d34a298756 0xc92611c1eb00da))) (q (q (w 0x50460d4c25875a 0x2c962a08b24984f 0x2dca614c1810359 0xf8c60a4c2b8d8a) (w 0x7c416383c0982b 0xb2c164827e985b 0x7c44948c2c985f 0x19f41cc4c3188ce)) (q (w 0x30d616283c29867 0x30de1cb839b15f9 0x2e8a61cca1d1111 0x941794ba3872e) (w 0x149c36c88b0804b 0x153c2e346d98a3e 0x270c31a4c3b8a8e 0x8c41f189de987b)))) (q (q (q (w 0xed24efc5950b26 0xed62e6844f08a2 0xaec15e89b90705 0x20ea61fc5d3056e) (w 0x195e3068657089e 0x2a7a61fc3b5187d 0x13744a8479d8f3a 0x23060be88c09883)) (q (w 0x9fa621c2930459 0x1642cb40a98152 0x311e2e58594988b 0x165a624c2b1040d) (w 0x16f431b4c4b97aa 0x9fc5198c46989b 0x26ee4dd827e988f 0x1efa532c93714c9))) (q (q (w 0x2c1164c4f83c2 0x314e1188c1498a3 0x76a297c3ab0a5d 0x2e344e14c55874e) (w 0x172c5af4c578c6a 0x29ee2e88a7a96bf 0x2ec262cc3a70e81 0x18445f64c5b8cfa)) (q (w 0x16d41d389ba97db 0x146c31849bb8c6e 0x2b4c3d24c5d8b66 0x30fc5694c5f8b82) (w 0x17045698842987f 0x11cc620863498c3 0xe541b18aff0cae 0x7bc3068b9f0786))))) (q (q (q (q (w 0x318e005879c9883 0x18e2632c4290ebd 0x18e64e1863517da 0x18c253dc65714f5) (w 0x90c6124bed98ca 0x164c1238a7c984b 0x298a632c5d30b2a 0x2ec25e2c5b5178a)) (q (w 0x144c31c4c678586 0x31ae2e5820698d3 0xf0a535c5c914d5 0x2a32636c1f11252) (w 0x295a525c3a71496 0x29944fa4a578202 0xe745c382ee94cb 0xd446d4b8785a2))) (q (q (w 0x13a626184e891b7 0x25724e0c4bf1381 0xcb43ff495d865a 0x20660fb88188fff) (w 0x3002637c32f1839 0x2a645ff4c018422 0x84610888ba9533 0xed21acc01306b1)) (q (w 0x16745c543b58b92 0xb6600282d89177 0x2ee25c5c5eb181d 0xe1c07d4bb9801e) (w 0x2b940058aac81f7 0x18dc2f8849b0b02 0xc0c28c82fd0bd6 0x17fa556c387021e)))) (q (q (q (w 0x1f5a2ffc6650996 0x7d450147cf8f9e 0xd6620883588faf 0x2e2a15cc0f70571) (w 0x270c4dd4a038766 0x2b9610b8bc09377 0x2d925c5c1f51771 0x2e7a5dcc83b0fce)) (q (w 0x2f7413f4bc18586 0x2ffe4dd85e70c22 0x1e62607c3fb15ad 0x2bb2638c339065e) (w 0x17ac1924aed847e 0x2f9e29a8be698e7 0x76c0eb80ad1811 0x31cc4db85b317ce))) (q (q (w 0x7dc5ff8237075a 0xd8c1b787c90a26 0x2142114bff8ffa 0xe9c4cf8bce810b) (w 0x267e0c081d68847 0x1e3a532ca65077d 0x15725e7c1e903de 0x12c4616490d921a)) (q (w 0x3032258c1f108ce 0x23aa604c54f0766 0x1d40b54c0d8a3e 0x15f42e48ab2985b) (w 0x31de234857298eb 0x15ca2e2c5c51349 0x301263cc1f717ce 0x301646788cd0eaa)))))) (q (q (q (q (q (w 0x1b5263dc6f70df6 0x2a6263ec2c50586 0x173453e4c7f93aa 0x320e10985949903) (w 0x190a0b3c32d02cd 0x17bc2e08325072a 0xf8c08a85970b32 0x2334478819d094e)) (q (w 0x50438b4c858a4e 0x32262f38634990f 0x45446ec8dd02a1 0x297652e82f09917) (w 0x1b4a646c2d50232 0x23722e2c3990b8a 0x171246ec4790232 0x5421b2c36506da))) (q (q (w 0x319c1b245c5918e 0x2254544888086cb 0x323e5448810918f 0x197c62b4c919036) (w 0x11f44ed4c578c1a 0x25542f889349927 0x2f4c1ef810d0936 0xbba62cc7fd18b2)) (q (w 0x17841cf867d1762 0x18f4321811d00d6 0x1a2c478815102ae 0x237439e87311422) (w 0x127c40f819f0aba 0xe7e0f788171016 0x325628285150805 0x16cc13f8c930805)))) (q (q (q (w 0x197c64a8631178a 0xe7c3068c6b18ea 0x324456485c108c2 0x15f440d87d11012) (w 0xe7e3ca88071026 0x100e07e847f12c9 0x157445cc8b902a1 0x324e01b849c9923)) (q (w 0x23b264ac3df0346 0x19723acc60d0eb2 0x218441b48ed8b92 0xc92430c3950762) (w 0x1ec43c74c97859e 0x141428a8b5c8f63 0xefc63383c09933 0x6d264dc39918cf))) (q (q (w 0x76a64ec089021a 0x328629f8c9f814a 0x2940ed84430189 0xe408984969947) (w 0x183c23e84d9194b 0x325e1ca8c96994f 0x1b641b789ef05de 0x32a611f89570f92)) (q (w 0x8fc1978c6f17b1 0xbbc64b83be9957 0x8fc3808cab116e 0x1d3c53588b0992f) (w 0x156428f85271956 0x189c3158c970e7a 0x141427681151952 0x325e28c81ef0a2a))))) (q (q (q (q (w 0x23b236cc9570db1 0x27e2430c8b110c2 0x325c0a88a110e7a 0x279a476c4ed03de) (w 0x7bc3208773124a 0x2be41ca832f1162 0x17ac11f811518e6 0x2942320c60d0c02)) (q (w 0x54435188cd11e2 0x19044ab88b103de 0x322431a86d90c1a 0xa5c1174641847e) (w 0x2e7a528c25b169e 0x325e0a886ab0dfe 0xc745288291074d 0x17bc10b857d0c6e))) (q (q (w 0xcbc6558c270bce 0x3042528c23f093e 0x19ac5f4865d147e 0x280c3354c118b72) (w 0x304413f88951282 0xbbc10c836f0f92 0x17c4170863705e2 0xc9463982cf0bde)) (q (w 0xec43354a038ffa 0x190411f81151406 0xfcc28f8b769407 0x304413f866b11d6) (w 0x17c42f78c730ffa 0xdbc3e4832505c2 0x31cc167863705de 0x2334320823f064a)))) (q (q (q (w 0xfce0f781510d46 0xe541d88b6f1161 0x54435188f1119a 0x7d45f54b6f83de) (w 0x26ec2e086f30bba 0x157428f88eb0cba 0x18343fe810d08c2 0x1bc25bbcbd30b5a)) (q (w 0xb4c5f5c2830586 0xbbc17987090b42 0x228c5bb87c906de 0x284439e86a90e8e) (w 0x18dc31d81ef02a2 0x2dbc1f9866b0c1a 0x23b43208a511406 0x14543a743f3873e))) (q (q (w 0x299445848ed8a0a 0x322c1928959072a 0x280e17782cf0bc6 0x8fc36c895703de) (w 0x2996156827e94a3 0x17bc10b831d069e 0x32ac12d8c27051a 0x16825b7c23f065e)) (q (w 0x256408a870917d6 0xb3c16985271162 0xbcc11f82ef1406 0x29445b781ef1146) (w 0xfcc1b182f30432 0xc421f9c39f093e 0xa6c13f838b03ea 0x1e2419282e116aa))))))) (q (q (q (q (q (q (w 0xf0c1df80b3072a 0x13b422a864106c6 0x15642ae8061022a 0x1ff40f7815702a2) (w 0x2ce11f86d912ae 0x1906655811515c5 0x1f2428f852710c1 0x146431388ed0ab2)) (q (w 0x134c65346d989da 0x16e660885b90e9e 0x18dc1c484d31949 0xb8c13f85c90b72) (w 0x19742f785f105c2 0x18341d8895911d6 0x279c28f85271162 0x7bc0a881150db2))) (q (q (w 0x1be405986410ffa 0x1b744b586ab124a 0xe7c11f849f07e6 0x2f2c5b483a68167) (w 0xe5452d87830fd2 0x309c08a85ef063a 0x2224197897317b2 0xe7c11f849f0166)) (q (w 0x11842938c908167 0x2f6441b811507e7 0x20a419781ef12e6 0xe7c11f80b31066) (w 0x23c42e0857e8167 0xf8c3988599119a 0x16e6293827d0aba 0x19f464d83651869)))) (q (q (q (w 0x2a6c39e806b0e02 0xd960f784610aba 0x14542e346418a4e 0x20ec2e48b650a0a) (w 0x18343ec861b1676 0x16cc42046d9909a 0x1b6461d85150c62 0x1904426860d171a)) (q (w 0x20840038119023a 0x147c4f34641908a 0x279a36cc6d910c3 0x1b62475c73d0a4e) (w 0x1cf4475884d171a 0x7bc32081511422 0x1c08e83648c83 0x149c0f788dd108a))) (q (q (w 0x197c42683f3109a 0x208441f81ef0c82 0x255a059c0b31092 0x309447343658cca) (w 0x32242f585950ea6 0x280a1f9c23f0c6a 0x30ca320c365047e 0xf0c1df806b058a)) (q (w 0x25ac35586f902ae 0x11ac3af46d98dba 0x2bb42b985e70afa 0x190246ec1fd143a) (w 0x46443288a30db2 0xd9450e88b1023a 0x2441648aa68c83 0x1b660f087c91386))))) (q (q (q (q (w 0x147c5f3846b0c82 0x308c3c481fd11ba 0x14343fe83f306c6 0xd9450e81151066) (w 0x1a944b58a0291d7 0x11ac36c8a0382a2 0x7f446e851f17ce 0xfcc1b18c230f12)) (q (w 0x287428687fd047e 0x15f444a43f386ca 0x23760a08c1b0db3 0xd94419849f07e6) (w 0x2b9460d43f391d6 0x23ae11f800b021a 0xd944198bff1129 0x17bc1888c6494a3))) (q (q (w 0x108c1928ca10ace 0x219c3eb8071074e 0x1ff411f861d11d6 0x18760fe86610a1a) (w 0x190428f86d915d9 0x7f430e87c903c2 0x4545288c230f12 0xd944198661093e)) (q (w 0x15f437988b68c83 0x7dc60d810d0bce 0x29443e4814117a6 0x14341b2883306de) (w 0xc942f78aec8db3 0x168450183950a3e 0x127c30e87c903c2 0x1e240fe8661047e)))) (q (q (q (w 0x1662475c3651846 0x101c18885d314fa 0x18dc01c85bd0ada 0x1dc2f385ed0afa) (w 0x5045e98c1b16d2 0x308c3c481fd11d6 0x8fc24f86410db2 0xd9433088330a1a)) (q (w 0x2a2c3fb88948c83 0x308c3c4849f0c3a 0xd9432083630cc2 0x18761b2849f11ba) (w 0x6d431b80350fb5 0x14340fb810d0de6 0xfce30e83f28c83 0x2cc1f98a891091))) (q (q (w 0x14545e140b3873e 0x2e741df43f38a0a 0xe6230ec1e1166e 0x2d1c30e46d9858a) (w 0x1dc5c5461d86de 0x15f411381a291bb 0x166446b8a6891d7 0x230c31e83950b82)) (q (w 0x23342938c850bbe 0xf443a9463d91e2 0x87c4344a0387aa 0x4ec5018317074e) (w 0x68424d43178282 0xaf418a81d3085e 0x17c446b8b550ea6 0x270c1d38c250bde)))))) (q (q (q (q (q (w 0x143411f81f70712 0xd9c1b986d28343 0xefc36c83c294a3 0x29a621283e08db3) (w 0x178416a8bcd18b5 0xee617982f10772 0x183433085411771 0x18941ca8360954f)) (q (w 0x31a413f89c3077a 0x2fe416782eb058a 0x864143821b0b0a 0x2f7433783b90d7a) (w 0x9945d842878afa 0x19f4132cc9b0db2 0x5e6358817885d7 0xc921b0c0711729))) (q (q (w 0x18f21dcc3a905c2 0x17bc18e463d847e 0xf8c2e083950b36 0x129c255857f1186) (w 0x1cba35ec8cd11e2 0x50409d877700ee 0x16e418e81f1062e 0x1ebc08a84610bde)) (q (w 0x25cc65587a1184e 0x1eac638895706ca 0x2cc3cc8793047e 0x2bd2059c49f073e) (w 0x314c2bf436588f2 0x1cfa1cfc7a90fd6 0x2cf42de46d981fa 0xb2413f8a8d02fe)))) (q (q (q (w 0x3f43b445bd8596 0x219c06482868ed3 0x97c13182410b7a 0xbc41b18219193a) (w 0x143445181df05de 0x1e243e48a890ffa 0x1bdc3ba8a89067e 0x1b8c46786e912d6)) (q (w 0xc140038b27166e 0x5440a9806105a2 0x1ac03680b3023e 0x2cc08f815300ce) (w 0x1a8c4678b26850f 0x2cc08f82870f53 0x15f45ea8382850f 0x90412e82c90b7a))) (q (q (w 0x86464e87690e76 0x1fa417782f106c6 0x1e0c3df896b0a32 0x2c9c5718b370dc6) (w 0x54c030863b05a2 0xbc608f815103be 0x1fac25383a306c9 0xc1400388cd16c2)) (q (w 0x1b41784365823e 0xa1c3d4811f02a6 0x22c2143c0b3023e 0x2a24178c7fd154e) (w 0x146462b43a38a1a 0x22243f4888d0b7b 0x47c59b8ae30f7e 0xedc2b0825a8f53))))) (q (q (q (q (w 0x1fe42ee45618582 0x19742e085610786 0x1834230855d0a3e 0xcfc44488b103de) (w 0x1d1c352896b060a 0x1cf435586ff0d52 0x8c45be83951422 0x1ea435188cf061a)) (q (w 0xb4408f82870746 0x1e1c23945618166 0x2bfc32b8547168a 0xffa3c3c88d0cbe) (w 0x8d42af83e7083a 0x28e44a686c508ba 0xf0a20ec5210a4a 0x1fe61b682f30506))) (q (q (w 0x4022841d0fb9 0x1c51c86c5046a 0x2bfa20ec11f060a 0x1fe420e88ab10c2) (w 0xb4408f830d03de 0x2df41cd8397072a 0x2df41ca82d10f0e 0x1bfc39e85610f0f)) (q (w 0x25ac46788cd0e16 0x1a8c35486ab1422 0xa1c1d187a90d4a 0x23c41cf42878166) (w 0xe7e293811f119a 0x110c15f8bbd03b1 0xa1420e43a3888a 0xc2c18785a105ae)))) (q (q (q (w 0x1aa438588cd03de 0x233c5158a110e7a 0xa1608f8ae30d46 0xa141ca88611075) (w 0x1cf441b865f1882 0x1aac508839f0dfe 0x20a40f78ae30d46 0xa1c419882f1512)) (q (w 0x1e1a142c0b3023e 0x1c2c46686a512d6 0x1cf435586ff0d52 0x1a8c4678b271422) (w 0x17fc408811f15c6 0x2cc182833b1036 0xa161428807050a 0x1eaa143c7430551))) (q (q (w 0x13c2554561850a 0x19f436282d88bff 0xdbc3d847879472 0x317c3d147a986c6) (w 0x1ec61ce85270c86 0x15740ef8c3f0f45 0x4543d0846110c3 0x1dcc3748925164e)) (q (w 0xc1424f87b10eea 0x1e5c3d085270c76 0xa1405985611512 0x172464c8b648f63) (w 0x147c57f895f0766 0x28ae32f860d0f26 0x279a572c5191879 0x2e34572878f03d2)))))))) (q (q (q (q (q (q (q (w 0x18343c986dd124a 0x1e5c16887a905de 0x1ebc515865f0c1a 0x2cc54487a10f62) (w 0xf82059c2850ac2 0x1094220846f1286 0x179c3008bf4850b 0x16665c185988ac3)) (q (w 0x28cc54984450b35 0x15cc1c48425050a 0x17a4307849b0fc6 0x1f8c5f683810bce) (w 0xa160fb850d0ae6 0x1fda2b9c01714f9 0x6823d8c7b91516 0x21243fe88eb17a6))) (q (q (w 0x306c02d8aec8343 0x15ca3fbc57d16b6 0xf642cb85950896 0x1844307849b1466) (w 0x2f4a2b9c57d0bd2 0x1ff45f38a4b07b6 0x126c42485eb0a1a 0xe2428685e90c52)) (q (w 0x72c19288489287 0x126c0de81ad0be2 0x18c43af842f086a 0xe241c08a331286) (w 0x143414285650fc6 0x3b43e080e30ed6 0x1ec42b986348397 0xa16286857d178a)))) (q (q (q (w 0x2f142b981a10c69 0x72c142850d0afa 0x2cc071863b01da 0x1f220d0c889093e) (w 0x6c1e741cb81da 0xf7c1ec8417002e 0x14340fb8c58850b 0x21243fe8c6904e2)) (q (w 0x126a1c0c1cb112a 0x44549801b07a6 0xe022b2c417002e 0x68444480b30682) (w 0xe060f78a828343 0x68429388490c7a 0x53417541a19036 0xbae07380ef023a))) (q (q (w 0x1f6a2b9c0670cf9 0x6d404c89b707c2 0x270c4aa86410de6 0x4ec501464183ee) (w 0xf241e584a48ebf 0x14d4142849c8793 0x1fdc60d83ed0ac6 0x7dc44a857d16b6)) (q (w 0x1f24286863b093e 0x23221e5c0e301da 0x21223d8c06707ce 0x18ec33580b30796) (w 0x32042cb43cb8342 0xad42f788d70282 0x17a3f1c243126a 0xfb405582470282))))) (q (q (q (q (w 0x23c14283cf00fe 0x6d43b4849b012a 0x270c4aa85e90c1e 0xf7c1e7405f9376) (w 0x17c417181410936 0x17e02f8935056a 0x7dc02f87e30c81 0xa1449a864080bf)) (q (w 0x14d44b2849d0be2 0x127c02f85630a7e 0x1f243fe850d01c6 0xf2c1a0884901da) (w 0x2cc0d0863b0cd6 0x4743d8405f9066 0x183c23e8a3c80ff 0x2e043b440958a32))) (q (q (w 0x2fe4038821910ce 0x23ac5ee89550622 0x1ff416888950afa 0x7dc371896b0a32) (w 0x2c9c28f809517ca 0x47c52d87890f92 0xe744c28889073a 0x1ba43ba86e70e46)) (q (w 0x1dd45b8811f164e 0x2c9c37386e90e46 0x3b4071881b023e 0xc14059833f1066) (w 0x17fc1b2405f80be 0x2ae466811f0fd6 0x6863dc863d0f7d 0x28c418e8031062d)))) (q (q (q (w 0x2f2c0a0892f0bde 0x255c655832f047e 0x2a2424f883f0fd2 0x15fc6308840856b) (w 0x233415a85270c7a 0x32ac4ab42b591e2 0xbac293892686cb 0xd940038845107e)) (q (w 0x38c15a8115029a 0x15f446342b59512 0x2a2441f8365184e 0xf2c2938bd68797) (w 0x2cc24f82b50e62 0x149c33842b580be 0x1efc0f781a10797 0x2a2415a84ed0a32))) (q (q (w 0x68602f80b301da 0xad60d08c8f00bd 0x17042b1cad31025 0x23c446685270afe) (w 0x202c49382ea8bff 0x23c42cf814d0a4e 0xe02175c5ff0a4e 0x17c05982eb0a4e)) (q (w 0x2ea20d0c2b50342 0x220431f83830bbe 0x1da460142b58bb2 0x22141b18bb1193a) (w 0xad44fd42eb83ea 0x6bc150823b05d6 0x38c52d878303ea 0xc1400380e701de)))))) (q (q (q (q (q (w 0x3b43df85190fd2 0x1b9c39186e90eea 0x204408f839d164e 0x17c54480b30342) (w 0xbae4e58984856b 0x149c1ce8b2715ce 0x68408f82b50703 0xad60f589028343)) (q (w 0x129c2ef8a211055 0x157439888f1119a 0x201a2cfc52708c2 0x7bc2cf811506ca) (w 0x167a2ecca891052 0x47c544882903de 0x68402f85d91042 0x68628c82f080bf))) (q (q (w 0x2a9a178c23f0681 0x1f343d987bf0a1a 0x167c0d088888b3f 0x68605980ed00be) (w 0x167e3068b8d15c9 0x14643ac8b5f15c9 0x121400d45d98c1a 0x17fe02f88b0890b)) (q (w 0xf6c0de8a6b0ac9 0x12745e98035114a 0x2564178831e8c83 0x17c430683b10c82) (w 0x127c269896508fa 0x72c28c80e30aa6 0xbc605981a10bfe 0xb2405183b3057d)))) (q (q (q (w 0x7d40d785cb0476 0x22542e482848c83 0x237c1ca851f0cba 0x190440d467194b6) (w 0x47c0f786710f12 0x11f417887fd1092 0x134c4b2849d08ea 0x18342a980e3093e)) (q (w 0x2cc0d081cb0a32 0x24d40d741a18bfe 0xec01888688397 0x309c0a087171462) (w 0x207c19783650276 0x3b43e68519093e 0x17c05981a101c6 0xe541d1846c85e3))) (q (q (w 0x2ec405e81a90122 0xa8416483110476 0x7d40d780a304e2 0x19c036867d0f1a) (w 0x21b4455880500c2 0x1072150c88d03de 0xc341cb839b15de 0x1c2c37f873d16fa)) (q (w 0x1aac50888cf119a 0xa840aa86a30d52 0x7bc168811f1156 0x207c28c8a89111a) (w 0x38c0d080e701de 0x213405980ed0f9a 0x1ed2150c05f05e2 0x1f442ec42f181da))))) (q (q (q (q (w 0xbc632f895705e2 0xe8e3df87e90b3d 0xe6c3988af50fd5 0x147c0d487b10aba) (w 0x1d6431a89e106c6 0x257a20ec11f0c1a 0x10722ecc5c90a9e 0x1ee423083f303de)) (q (w 0x39c07780ed0f66 0x24ba1f9cb8d000e 0x107600a8213042e 0xe8c24f83f30b3e) (w 0x17640768a890cbe 0x68405982a105e2 0xa8628a89508343 0x20aa178c1a11065))) (q (q (w 0x27842a389510b66 0x1f5430d88ff0eb2 0x141415043a3906e 0x197c2ec8b8d0746) (w 0x17c0d082f1106e 0xd401880be80bf 0xa8602f87aa806b 0x82c337869701e5)) (q (w 0x218c22d86ec85e3 0x7a4132841b0aba 0xfce23c8b988747 0x28d20d7c1f5035d) (w 0x106e20d855d10c6 0x1ddc3c784ed0395 0x28941d185a503be 0x1bdc39885b90bde)))) (q (q (q (w 0x8fc31e8115184e 0x82c24f8c7106ca 0x118429387a70f26 0x1e541828a890f42) (w 0xa843d7879701c6 0x6720e5c05f0166 0x230c3218231182a 0x233c46688f11356)) (q (w 0x21821d1c39d0a4e 0xe0408a83a30e62 0x11843d78527093e 0x1e641688a890f42) (w 0xa8402f87970396 0x197c4ab87948397 0x289c09187dc8747 0xe5c1cd82c51472))) (q (q (w 0x1c0446683bf0786 0x7a42ae873d0e62 0x16f43c780f101d2 0x1e9c3c9820b0f52) (w 0x28ac1d187990c1a 0x2a243d084610f2e 0xa840e5865f0166 0x77c4fa405f80be)) (q (w 0x1cc167839502e2 0x4ac4338af90646 0x1292059c23f065a 0x2cc40d41cb923a) (w 0x3e408384cd06de 0x222408287c901c6 0xcb45e840b380be 0x1dea150c4cd1036))))))) (q (q (q (q (q (q (w 0xb8453f43a3858e 0x31cc19286350c62 0x17c150888888b7 0x72c32140b38166) (w 0x2cc41941cb9186 0xa8604f80be8167 0x2cca2cfcadb1091 0x2f940ba860f08fa)) (q (w 0x27c062860b069a 0xb1436187890d2a 0xa8c11a82c1058e 0x233c37c89e3077a) (w 0x167c36b896b122e 0xb4401f88a30a1a 0xdbc4588849073a 0x5840af8867127e))) (q (q (w 0x38c07c8107020a 0x84c497415f80be 0x5d62f6849f07a6 0xa8e26680791225) (w 0xa8c0ba80731225 0x17c26689c508fe 0x2ce059833d02be 0x41c433885f1035)) (q (w 0x2cc58284cd01f2 0x2ce419805f099a 0x57e07c810717c1 0x22520bac4450b25) (w 0x11fc55c886707be 0x17c266815f138a 0x2224059805f025e 0x2a242d588108167)))) (q (q (q (w 0x2ce02f80b3099e 0x125a0afc4d11685 0x11f424a42a388fa 0x167e013821a869b) (w 0x16960a88a4715b5 0x16e60f180ed0161 0x1a8c4b588cd11c9 0x76a2dec1510d4a)) (q (w 0x28c65181d309ce 0x176623e85f289cf 0x5c1e981130935 0xa1420b801b0022) (w 0x35417345ff8b66 0x16f2305c5f30936 0x178c0ce463181da 0xb441b785b88c7b))) (q (q (w 0x190608f85a48b73 0x2bf21fbc3f708a5 0xfb42cd466f85ae 0x44a338c5cd048a) (w 0x1c7c5be469781a2 0x105e20b83d28e17 0x1c7e3e181e30f49 0x1dee22e84f70abd)) (q (w 0x2e8a3d4c1e311b1 0x1ec61e183bf058a 0x5a227fc6eb09fd 0x1bcc57b46eb80de) (w 0x115c2ae47b38a32 0x84619482108fa3 0x1ec4528839b1815 0x4844c447e38dda))))) (q (q (q (q (w 0x1fde52887b08fd7 0x2b82405c77b0fc5 0x39c340485f823e 0x4ec643486181de) (w 0x21a602f87a490c7 0x230e21484250b05 0x3b430e48df88da 0x239623e8a3e8c3b)) (q (w 0x1fea47fc1410649 0x3ac3fb47fb88f2 0x2a12489c1e1166e 0x1b0c363867301d6) (w 0x164c45a8594922f 0x24763f587dc916b 0x249e0758a850cf9 0xbc247fc24711fd))) (q (q (w 0xf6424d49358196 0x250e2c08300927f 0x1c224afc2b104b9 0x78446c49858582) (w 0xdbc0f4868e91b3 0x26ae37f87e29313 0x1de60f481f10ef1 0x26de40f839d1011)) (q (w 0xadc2c8844b0ba1 0x196c2f48c73097a 0x31bc2fc49bb8cb2 0x19342fc49cb865e) (w 0x2c2a510c8d70646 0x4441d74a2b898a 0x11ec25f84b4875f 0x13e41bd89ac946b)))) (q (q (q (w 0x28ec27982f0947f 0x18fa178c20b144e 0x1a2c4788767182e 0xb441778b870dae) (w 0x15f45c94a4b8c06 0x63c2d688130d1e 0x294630189b50d6e 0x278c5e6804b15e9)) (q (w 0x1d6c37488f1164e 0x3a40788a510ece 0x207c30188151496 0x20743da88110cc6) (w 0x1d2419c814b0416 0x2042105c33305a2 0xce410589b71616 0xce440483310bea))) (q (q (w 0x1084043420b8662 0x164c02e8248810f 0x2fc42ee44218b2a 0x294602e8324936f) (w 0x164a472c50711c9 0x1b32535c5c907d2 0x8c0a84a7f8b62 0x21743408a8582aa)) (q (w 0x1bdc37d88cf0eaa 0x27365d189cc954f 0x2ae6142850b0929 0x68a570c5f11601) (w 0x12d2572c22b1306 0x2c62576c3d107a6 0x9c412187410576 0x2bbe1b883bc8e83)))))) (q (q (q (q (q (w 0x165a385c2d10e15 0x15ea109c213042e 0x3c00a85d50672 0xa457a400f8032) (w 0x29ea065c04b0196 0x10743f845d58cbe 0x3e3c987fd001e 0x1bca3c9c41f09f9)) (q (w 0x146e28d86370b66 0x76c226845116f1 0x1bce10b8c82889b 0x27fc23d885711cd) (w 0x1fc4379841d0426 0x9dc10b82150ffa 0x8561d08a6c8427 0x127210bc93b173d))) (q (q (w 0x14e44a542778a1e 0x165458588e68743 0x14042b846f38706 0xb1c0f583c28fe3) (w 0x29b60a284229277 0x1cb257ec4c50969 0x219a2cdc2310b36 0xf4c1e8853b15fa)) (q (w 0x13244334b058426 0xf4c1e884b91667 0x7bc5ae88f50426 0x103c20a8b05168a) (w 0x23d624f82130812 0x2e8a582cb3316b9 0x27fa599c7b106ea 0xd5c4354b3b8cbe)))) (q (q (q (w 0x25d42f9895705ce 0xf542bd874f0cbe 0x1054204840f07a6 0x2c22435c60d0426) (w 0x273c3fa4b0985a2 0x1054204840f07aa 0x21ae4358213079e 0x15ec1098a030e59)) (q (w 0x293c2e0859a9407 0x84c1e883d5134a 0x166e1ce83c10dee 0x217418580670cdd) (w 0x1d543728155150a 0x147c2608aec8cdf 0x164c3964a4f8426 0xf441ea86430b82))) (q (q (w 0x45433746438426 0x13144f38b44967b 0x1dcc4928b3d0972 0xb1416186430ede) (w 0x1c6c1ce8a4f0b36 0x10541e2870f1406 0xf4c204840f07a2 0x21ac38b88f50426)) (q (w 0x102458283c590ce 0x166e1098415081e 0xf4c1e881330971 0x103c20483c516ba) (w 0xf162cd8213082a 0x165c2c982b70ba5 0x190e26084988b37 0x2532387c4bf0929))))) (q (q (q (q (w 0x1dce27a84ef0a4a 0x15ea435c6631649 0x105439687f5176e 0x84c204840f079e) (w 0x162414988fa8feb 0x273c38948f596ae 0x84c1e784090c36 0x1ab402f471387aa)) (q (w 0x29bc3fa872d11f7 0x1054204840f078a 0x15ec38987150426 0x1476267851c882b) (w 0x219a13bc4cd04ed 0x7ec1ac4415882a 0x14dc589457b8a7e 0x1cb62988b128e27))) (q (q (w 0x1762254c5df0951 0x284448945d98c26 0x39c33947f58e02 0x244e4698bac8ce7) (w 0x279e39e87330d16 0x14a2489c96b1225 0x1dca501c46908d6 0x157c2ae82a5072e)) (q (w 0xfca3b9c3c3077e 0x1fda527c2d91856 0x218c5ba47f7924e 0x1c44c04863900a) (w 0x20dc11288969303 0x2cf60f086ae960b 0x207a5a3c4f50abd 0xec6494b05960a)))) (q (q (q (w 0x31c22380bc96ab 0x279e4f389f6888f 0x47c26d8a4702a9 0x1a3e1b8868e948f) (w 0x2d7e40f86ad1161 0x27fc43f811f14b9 0x29763d7821905a2 0x9f25b4c9571099)) (q (w 0x262a22bc52508ae 0xe6c03386d715ea 0xdc43478a4709b6 0x47c450805f1166) (w 0x39c07789ff10fe 0x21b45b482d114ba 0x262e3d782e90432 0x14d450181eb0f19))) (q (q (w 0x132c0ef85710aee 0x223459e81ef111a 0x262e3d7898b03de 0x1f5c38b80fd1181) (w 0x29765bd888c9183 0xc4402d846b0629 0x15f41c186f3125e 0x74424f888d1142)) (q (w 0x1f1c062856f10fe 0xc5644684cb0a1e 0x1cb40ec875710fd 0x125c07e8717013e) (w 0x159c501847d0302 0x93c12b8255062a 0x136c36b88cf14ba 0xdc4431822f109a))))))))) (q (q (q (q (q (q (q (q (w 0x19945aa88b31182 0x1f343c684cb0a1e 0x7bc0f081eb111a 0x8be174821903be) (w 0xc5609e81430e2d 0x11ec01d80370c85 0x39c0228af48c87 0xc340a88155150a)) (q (w 0x233c46686ab0eaf 0xe6c26d86d70dba 0x45418a887f0352 0x1f1e16887af10da) (w 0x233c168811f0ead 0x1b7435586d7119a 0x1be41df83c3054a 0x152c294475792d6))) (q (q (w 0x27f41e68b0109ba 0x136a460c4c108f6 0x1d5e3d7886d0eae 0x10cc0898acd0f35) (w 0x14a414284950a2e 0xf34460854b0a8a 0x1d5c43f84c108f6 0x8bc17482190f8e)) (q (w 0x21345af87af1316 0x225c113822110c6 0x8be4588b05103e 0x1c1c24a854b0509) (w 0x130423d8315079a 0x17c45043158a32 0x22cc3e6831510fe 0x89c117837106de)))) (q (q (q (w 0x207c17488b1112e 0xa12117cb0516be 0x2a8425c84dd0892 0x113c25a431588f6) (w 0x113c25d44498b26 0x12c0aa44bb8896 0x311454f452980ce 0x145c28380108a8b)) (q (w 0x163e1f4858e8eaf 0x6d215cc1f30571 0xf0a367c1ad0d9e 0x214a3cdc37703ca) (w 0xf7c5d547c78a62 0x9de08282768f9b 0x26e427382ab1729 0x3fc24b44e7813e))) (q (q (w 0x2ac44eb485388fe 0x3b44fa48638afa 0x18fa436c2d103c2 0x23c41788393087a) (w 0x1bdc01480e90096 0x1a3c4fa8b0709f6 0xb444d8869f077e 0xddc1ce886d0c06)) (q (w 0x125c01887ec85e3 0x143c13b8ac702e6 0x14ec43e443d8402 0x236c21a858a8fdb) (w 0x4b425c458b813a 0x147c09e83cc825b 0x20dc410839d1222 0x2dac59d826d0e7e))))) (q (q (q (q (w 0x170441381ef0982 0x2b4c2be88eb00be 0x20ac4038833105a 0x68a460c79708c2) (w 0x190c415882d0afa 0x26e61ec8b109317 0xe4a52ec50112a1 0x25424ecc7e113b2)) (q (w 0x17f2558c46b08d2 0x2a7a582c4d10666 0x23ec4164b1194fa 0x230247dc835100e) (w 0x16aa460c8350296 0x23043cb45ab8992 0x16ae47d88270b56 0x12bc3a088e71631))) (q (q (w 0x50c09e8aec8e83 0x16ac40348c19542 0x44e00581128b57 0x17c3aec75d104d) (w 0x20a45828665105a 0x2b222d5c8350b56 0x6040ec48fb92de 0x2bb60bf81aa92df)) (q (w 0x17ca55ccab912a1 0x34406a84b709ca 0xc5406d85f2896f 0x12dc24b849909c2) (w 0x157a18ac57d08f6 0xe45e444e19172 0x14043e3872d092e 0x139623d858f1572)))) (q (q (q (w 0x139245cc0dd09d5 0x51425e44e5897e 0x1ac0338a269573 0x130423d84b4967b) (w 0x2da6136880696bf 0xa825b7c54d106d 0x7d45364b7180de 0xa6614c809c94db)) (q (w 0xc825bac3ef0971 0x25da5bbc2e3027e 0x14ec3344977820a 0x16ac31d861b13fe) (w 0xf84068840896f3 0x102623d803913fa 0x2ad4204842d14b9 0x2de457e8b17079a))) (q (q (w 0x11ec3ea84e50b1e 0x16ac30d89ff0cd2 0x1b62204c82d0c76 0x3441e844e5821a) (w 0x1b665af8b17079a 0x28f252ec14316e9 0x4c0894a3d8a0e 0x102620488328227)) (q (w 0x240a57ec5071851 0x148c20d490383da 0x102426088328837 0x2de604f80c28813) (w 0x2dba5c0c3df1489 0xaec4e44b878812 0x2726306865916ca 0x130401c86d913f9)))))) (q (q (q (q (q (w 0x80c2b746d988f6 0x2e1c36c883296cb 0xfaa5c3c7d509da 0x36c42b43eb8286) (w 0x20b439f8ad30afa 0x11ec2fb898b1056 0x20a42608409106e 0x20cc58b83cd1456)) (q (w 0x28fa39fc409106e 0x12b432e498b8c06 0x2e2e15d85d2947f 0x1eb25c6c57d17b9) (w 0x9725c9c81d0672 0x107c3764b999842 0x187c310852d0732 0x1d9c3048aa30c7e))) (q (q (w 0x180c36b868b11e2 0x19ce07786728c13 0xd3e1a7828d14c9 0x209c3cf80ed0f79) (w 0xf6c046843694cb 0xbf418c8682973b 0xaec192431985b6 0x29f2103c243040e)) (q (w 0x1654192844b027e 0x17cc1ad80130b2e 0x4fe2be82db08fe 0xd5409f80ff0631) (w 0x15f423f85f306be 0x3fc180413f85b6 0x8a42c2829b0633 0xb6c2be824304fe)))) (q (q (q (w 0x2e2a1aac13f0032 0x35c19285f30ca2 0x165c22582db01a2 0x3462be83550b2a) (w 0x8a42c2829b0601 0x9fc09d820681af 0x6409f80d101ae 0xf3a00cc2db0afa)) (q (w 0x8ac068c5870346 0x16542c9824707a2 0x4fe20e80190afa 0x346068822b0829) (w 0x8a406b848d0b0d 0x239c32883a90be6 0x165c02d8207064a 0xb6c2be80d1048e))) (q (q (w 0x4fe09f841d0032 0x84c2be801901a1 0x8a61f78b908033 0x662be813f0032) (w 0x75209fc48113c9 0xf420eac1810a6a 0x10442e9422b8276 0x145431b43558c32)) (q (w 0xb0c16286f086b7 0x17242ec801687a3 0x29423480c08bb3 0x1a0e56884148ca3) (w 0x9fa4f2c2850b05 0x2cd463582210772 0xee41a0891e8773 0x91c02d8019050a))))) (q (q (q (q (w 0x105434182130996 0x2cd45788acc8683 0xd042698365050a 0x1a0c02d83ef0032) (w 0x28844714341882a 0x206c02d82470662 0x105434183410663 0x59c11087fe8773)) (q (w 0x16c1a083b90fff 0xee620a82130d06 0x84c02d87ff0661 0x145c0894331882a) (w 0x1a0e2f88ae1092a 0xc941d485b71599 0x84c00c82850d06 0x16c1dc8017048e))) (q (q (w 0x2bca192c331082a 0x2cd2198c24707da 0x15f414289e51646 0x10d42188acc8773) (w 0x10d6170895a8863 0x1546203840b0aa1 0x18562f38615188d 0x2eca341c12f0dd5)) (q (w 0xc32375c30b0bc6 0x1d3a3ffc30b174a 0x762471c5010a16 0xa240434a2182fe) (w 0xa2629d88ac810f 0x295a272c10f09c9 0x7f465048ad83fe 0x2b860888ae494af)))) (q (q (q (w 0x4b2396c4810e59 0x13344bb412d8906 0x28f623e8a3c92ef 0x1f32226c54f0899) (w 0xfa422447cd821a 0x108e0fa84228893 0x146a379c57d0de5 0xf9422b451b8c1a)) (q (w 0xf261e487dc88af 0x202a3eec0e71919 0xa4c0da480b83d2 0x1b3a14ac2950d9e) (w 0x1052572c20f16ae 0x6040be8af18022 0xe46138839095e7 0x2c8e30284d70c41))) (q (q (w 0x1b3c0da82930079 0x23da5c8c427084a 0xd1418548f786f6 0x132c4354345868e) (w 0x14e458943478a1e 0xe745388b0e8a73 0x3f45974a7183c2 0x129c21d8a529753)) (q (w 0x233c4668ad716fa 0x2cf451c4a53823e 0x2bde4e18af69757 0x1b623f8c5350fe1) (w 0x2cfc3f64bad8a76 0x1c8c28f82ea8fdb 0x1fb408f839d0dce 0x15d2175c7ad106a))))))) (q (q (q (q (q (q (w 0x2c1a2bac571084e 0x143c3e5874903c2 0x20041e686d9022a 0xcd441a853b05a2) (w 0x28ac459839d1726 0x20745bd832f1096 0x7ac163893c8fdb 0x11f450381509003)) (q (w 0x15bc2358469174e 0x1d2428782030996 0xcd441a82d1160e 0x1fb443e8b93023e) (w 0x20745bd832f1096 0x227c51985608e93 0xe430b87150fae 0x11a45d3847d147a))) (q (q (w 0x143c2b78ba908d6 0x77c37487750996 0x1e2c3a481e10f96 0x1aac46786f71002) (w 0xbac41a8b3f0dce 0x1fb443e8339066a 0x2e4c197884b073a 0x1952175c81d16f6)) (q (w 0xbac45985618cc6 0x16542e08b0e85d7 0x1fb62a283b48e93 0x140e0c0850309d5) (w 0x200630985470cb1 0x22ba41ac337115d 0x22ba41ac8350bfa 0x1a0a41ac835099e)))) (q (q (q (w 0x117c5a3468383f2 0x21e42928521080a 0x1e6e163879a88bf 0x2c1a43cc5270c65) (w 0x117a16bc36905ae 0x8cc49ec925154e 0xb0c5cf87390dfe 0x1bfa119c1ef023e)) (q (w 0x1cd249ec11f127a 0x224c36a845f0cde 0x8cc08f81ef05ae 0x20bc41185ab1042) (w 0x1bec602893c8cdf 0x20bc0f7866f0dee 0x208408f85ab1046 0x281e08f8c7a8cdf))) (q (q (w 0x1408f80f502a1 0x233437540018002 0x1a6400086a3119e 0xefc161837704de) (w 0xb5c50388930782 0xb0c4544001823e 0x224c07ac3c1000b 0x1aac46786ff061e)) (q (w 0x16ac16b882f0d46 0x9bc1fd815484df 0x208408f882f0002 0x69c18546998b56) (w 0x3d20d3c8cf119a 0xb5c34c81a70dee 0x208408f882f0002 0x2ac207ac5ab06ea))))) (q (q (q (q (w 0x143c24b856f08fa 0x289c3fd851f0996 0x1df451c87230406 0xc3c16382c30dce) (w 0x1f841ba80f50e72 0x38c54282d71046 0x20bc000826f02a2 0x47c2d5866f1052)) (q (w 0x2c8c20240f59042 0x69c46985af0876 0x1be45538a0d16c2 0x2c1c1df85e10dee) (w 0x208c417800101ea 0x6410811f0b56 0x164416838307c1 0x2ac40ea834d00b6))) (q (q (w 0x132c287856f08d6 0x2ac202cc09f0016 0x1642b784e50546 0x18ca02cc50f0996) (w 0xd1c41b80590a3e 0x7ac0f0877d0f6e 0x19bc414800103be 0x20aa000c5ab1042)) (q (w 0x20b402cc3650fe6 0x2c143cb8001100e 0x8845214001893e 0x31d44f0880112a2) (w 0x20dc5f785410cc6 0x2084415839d0afa 0x127c3ea882d00b2 0x64038001072a)))) (q (q (q (w 0x102441b40598eba 0x441380590cc6 0x16633485f68003 0x1cc4478839316dd) (w 0x7bc39f851f0ab2 0x16ac2fe83390f2e 0x20840008829170e 0x55207ac80704da)) (q (w 0x27dc39e8a1107fa 0xdd438441d583de 0x2534071826f858a 0x75427684f5093a) (w 0x11dc33783970736 0x20bc410811f08ae 0x20a40f785ab1046 0xf5c07a88270002))) (q (q (w 0x212151c80704da 0x188c34886ed06ea 0x1c043fa88d31666 0x27dc39e87330e6e) (w 0xe6c1cb88bb08c2 0x5540338a851206 0x293c462408583de 0x19c04284f509f2)) (q (w 0x1b945718155150a 0x208c41789c70eaa 0x16ac08f847708ae 0x216000882903de) (w 0x2ccc4fc84f50dd9 0xc2e0f786fb0e6a 0x47c22b8477010a 0x20bc5b488210cde)))))) (q (q (q (q (q (w 0x20a40f785ab1046 0xa8c07a88270002 0xa8e0f9817281eb 0x7a41bb84f90dbd) (w 0x3d41998796868f 0xe741e340f58bfa 0x208461389ca869b 0x133c07a43e1906e)) (q (w 0x13e43f788c487fb 0x5540ea83f900ce 0x1d540428ae3150a 0x115c23b830b138e) (w 0x20bc182811f0cde 0x20a40f785ab1046 0xf8440340858002 0x209c3cb863b010a))) (q (q (w 0x7566138364810b 0x20dc43c8821100e 0x1e5c2d58827010a 0x2d6a000c0011052) (w 0x2042c9cb095e 0x20aa000c0f50982 0x20b41fe80010afa 0x9fc50589da8003)) (q (w 0xd96306866c81eb 0x19ea1f0c1011859 0x293c34043f98736 0x102614e898e87fb) (w 0x304a125c0530495 0x143c5b2443b8236 0x6000883289cb 0x2cf40a783451471)))) (q (q (q (w 0x110c1ac434590ba 0x31405e842b08da 0x5a1acc09f00de 0x1962215c72d0e26) (w 0x2d2c18145ab8c26 0xe6c53a466f92fe 0x1afc34d80f310b2 0x86e014821b0d82)) (q (w 0x1a1a157c469055d 0xb0c4a6467b8a0e 0x7bc4f689f88d03 0x150e2a485428d0f) (w 0x27144e080f90829 0x4dc5ba454988f6 0xb6c1948b028d33 0x43407e84148653))) (q (q (w 0x1b0630188f28d37 0x243a291c8510a45 0x1b7e2938abb0bbe 0x1d82281c5350a05) (w 0x14419146eb95be 0x124c59a405380a6 0x7d40d847138bfa 0xd7c27c83510f72)) (q (w 0x311c4f3877f10ae 0x19a40f78c231592 0x132c2448799107e 0x273c1078433099e) (w 0x212c1b88493159a 0x17f43ec857d01c6 0x411082190bf2 0x17a391c713044a))))) (q (q (q (q (w 0x1c4c1128723099e 0xe92389c83d0bfa 0x2a5c59e82a50dde 0x2dfc0ab889b0786) (w 0x23c435586f90ece 0x1b5c36e896b0d16 0x7bc1b887dd05e6 0x86417c85c10002)) (q (w 0x2b3459a8ac90b5a 0x132c249883d107e 0x1c2be80e313fe 0x5960b287990bea) (w 0x159c2b486d914f9 0x7f432880c70b36 0x1d9c380893b0efe 0x1bcc35b824104a6))) (q (q (w 0x1f6442686690c06 0x83c1388c710bee 0x8842c282910b5a 0x15f45ee884b06e2) (w 0xe962fe83350002 0x118424b84ed13d1 0x7bc23e8ad916ce 0x2acc322883f0b8e)) (q (w 0xdc41d28b0b18ea 0x161442585ad085e 0x9cc1108bdd166a 0x463885f70afa) (w 0x16fa1d2c5fd066a 0x159e59a858507b2 0x6943bf45698afa 0x29f4611811300ae)))) (q (q (q (w 0x10cc24e86d901c6 0x1f642c085bf0852 0x696000884b06e2 0xd7c4f384ed09d5) (w 0xe0c0d289e508fa 0x864127825704aa 0x212c0f783710ad2 0x311c559864b107e)) (q (w 0x2c2c48a8c750c2a 0xce42fb87d90afa 0x17f419a800118e2 0x182441e41a5874a) (w 0x26843b386d91432 0x2d9c1798ad90d16 0x140423e849701c6 0x86442287d9000e))) (q (q (w 0x165447382790b82 0x19a412783830afa 0xcd400083710bee 0x213442586030bfa) (w 0x26341794255834a 0x26e42d680e30d6e 0x180c12a85c713ca 0x17dc425866906e2)) (q (w 0x69442683350002 0x16541c1844b0432 0x6962be85fd049e 0x171c4f284330bfd) (w 0x2dac20a83150806 0x112c0d2805f107a 0x15f412783830b2a 0x17f419a83390fb2)))))))) (q (q (q (q (q (q (w 0x3542f941a591d6 0x2dac23d89fd082a 0x1894315805f107a 0x23ac0d285850ad2) (w 0xcd419c85f70afa 0x15a206ac3a50bfa 0x35440441a5845a 0xfbc2a28b7481ab)) (q (w 0xd7e19a880884ab 0x26cc38d89670181 0x254c04e820516a6 0x11441da827f0cde) (w 0xadc50b8407088a 0x6741f185970b36 0x15fc56e81150bbe 0x157439888cd11e2))) (q (q (w 0x2ab4570884d0a4e 0x1f640f7835f12e6 0x1e6456485c10aa6 0x20f402f8b4908c2) (w 0x15f406a84cf0982 0x174c1388b58833b 0xd7e265883e840b 0x76a0cec0d5033a)) (q (w 0xd7c06a43a580b6 0x154c0ce866886bf 0x26dc1e1457f86be 0x11fc49f84848b03) (w 0xb1c3bf89810e36 0x13e43dc85810582 0x121647589e909da 0x123c24388b910ad)))) (q (q (q (w 0x12142d6858313ca 0x674425800106e2 0x133c3cc81ef0b82 0x192c63a84c10e26) (w 0x11842be8ac90c8a 0x3541af85f50afe 0x161414d8568890b 0x12141128a990537)) (q (w 0x17d4389857f17de 0x354260819d0afa 0x1dfc0fa8ae4890b 0x13b427c82c70f72) (w 0x7bc23089e90b02 0x16b4425800106e2 0x271c31e82ec8aff 0x2dfc3ba876f0d16))) (q (q (w 0x17641ab88008b8f 0x5c2e3884d188e 0xe0c49783e30896 0xf6410c8221049e) (w 0xdc42bf85830b0a 0x17e44ba81650002 0x13043cc883d090a 0x212c06a87d9099e)) (q (w 0xd7c56485c1033a 0x1e5206ac8090afa 0x10cc5664165899e 0x15f464a831b07be) (w 0xbbc07386cc833b 0x77408984e286af 0x15c02d832511ca 0x67426c841515a2))))) (q (q (q (q (w 0x19343258019109e 0x31d42be8ac90c8a 0x15e2a985f70cd2 0x15f426c819d0829) (w 0x5960b2805686bf 0x592242c6850f59 0x6a0b2c57d03aa 0xd543098c750772)) (q (w 0x9cc138857d09b2 0x16aa271c019034a 0xec448f85470bea 0xfb402d88e70682) (w 0x138c20a824715a2 0x5940a581a504e2 0x15f4564801903aa 0x16fc5ac416580ae))) (q (q (w 0x15c26081648683 0xc7c2fa865882cb 0x15fe260805689c7 0x283c1e185e10e51) (w 0x171e0f7881d06e2 0x11941b881f10b01 0xe8c2e384850eee 0x8642d68ac90b82)) (q (w 0x640008b35044e 0x15f41ee8acd099e 0x138a232c05702ca 0x31c06081b9037e) (w 0xea44d985f108ca 0x166c12180f51416 0xbc2bf8a7d0b2e 0x2b3459a85b7044e)))) (q (q (q (w 0x101c21883dd11be 0x15c10985530afa 0x15f418d81650016 0x31ac07a402f82ca) (w 0x754042874080af 0xcbc11f826d16b6 0x3d640780858afa 0x18ac26c8c950829)) (q (w 0x174c1388b590c4a 0x27fc114847b0892 0x15f400c80850982 0xbc02f80f482cb) (w 0x2cec0b240f58032 0x15f4564868501ea 0x2b62017c0d5005e 0x8a452482e30906))) (q (q (w 0x151c4cf40f58afa 0x6e6262881082cb 0x2b3414b86430459 0x19a20dfcb350032) (w 0xc4c142813f0f8e 0x5140df85f70bfa 0x164c1f48ab30b2a 0x239a09fc1b90afa)) (q (w 0x3d413888550c8a 0x642be858516b2 0x20e45a240f58bee 0x166c13888e68487) (w 0x90c3328b0b0682 0x17dc25d80f5085e 0x6fc0a2813f0372 0x35401780190afa)))))) (q (q (q (q (q (w 0xd54568835e81eb 0x4fe138827311ce 0x642be86650682 0x17c33441b98bee) (w 0x6e2121c871037f 0x4fc5ac41b9885e 0x15f412186650372 0x4fe00c884f0bee)) (q (w 0x20420dcc5e10d6d 0x4fe2fb813f0cc6 0x2b3414b819d0459 0x21c214bcb350032) (w 0xd7a189c05f0cca 0x10441a082730c32 0x2acc1238a7d080e 0xa5c09f85950b26))) (q (q (w 0x15f442785f70626 0x9cc30c413f8032 0xbac445424795b2 0xc6e2658810852f) (w 0x35401780f5027e 0x3d60fb86ce805f 0x4fe30b84df15b1 0xbe06a8085005d)) (q (w 0x17bc3a984af03a9 0x3074326831d010b 0x255c136823f065e 0xc74042832281ab) (w 0x216136823f065e 0x2e2c227823f12f1 0x35404282bb11ce 0x17c43941d5865e)))) (q (q (q (w 0xa2c62643418cd2 0xd0463f82fb0922 0x9b2145c2130cd2 0xd3c14582fb8996) (w 0x9b44ab832f0426 0x17bc2f38b8b080e 0x21415d88e70ea6 0x7560ea802f01aa)) (q (w 0x2d3c13080510ebd 0x2be411f821303aa 0xaec47387530bde 0x4c419780d5010a) (w 0x239c3a985ef15f2 0x21419780d50576 0x1e7c5328c9681ab 0x19a4121805f0ef2))) (q (q (w 0xac4d481ab05f6 0xe9c60f802d00ee 0x4ec0e281bb062e 0x255c10982c1069e) (w 0x12bc0988115072a 0xae197826d010a 0x84c0158b4f0455 0xae02d823f065e)) (q (w 0xb6146829304b5 0x2c6446b83b10055 0x8fc04280d512e2 0xbc420402b865e) (w 0x8ec401402b8056 0x32743b48414810b 0xac017881281ab 0x178c2ef871c8057))))) (q (q (q (q (w 0x6e4177402f86e2 0x2cf422b8a3a8357 0x27f20a7c0e7029e 0x1a425c41b98a32) (w 0x7163ab803880d3 0x75644d8937117d 0x1c5a115c0e31481 0xb444f8424392ce)) (q (w 0xa2e611878c84db 0x17f2149c2df0631 0x1a412e42fb8676 0x45408f82c110fe) (w 0x55c0a883c300c2 0x1b744b586ab0df2 0xac117837115b6 0x1ebc0f789010002))) (q (q (w 0x2e8c5e040698d5a 0x45c33e87b11762 0x284434581510ff2 0x1cf403580670e02) (w 0x1b6428f855d1536 0x22cc0d0846110fe 0x43d781ef00d2 0x123440f89010d5a)) (q (w 0xc1400380e30926 0x223445588050056 0x24040df85f680d3 0x1ab403489fd10fe) (w 0x6fe17481be862f 0x28ca121c0310485 0x90c12f8263051a 0xbfc18182dd05be)))) (q (q (q (w 0x17d40df80011306 0x53a0dfc6ad045e 0xb042ed870915aa 0xdc44558305000e) (w 0xc6608f81ef08ee 0xc1400386e50615 0xdc4583847708ae 0xd060f782d1023e)) (q (w 0x1cf44a6845d0ee5 0x1aac50882830dfe 0x1840aa85db148e 0xd04186823104ba) (w 0x2c1c1cd83970632 0xb44459837108ee 0x6fc4ba800100be 0x7bc08f8457062e))) (w 0x1c40f86ad0f5e 0xac11788ab060a 0x223403489fd10fe 0xd3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(2,3910970979345800421382),(3,1491011),(4,1805979735667294212),(6,1040455223477985427),(7,1335320),(8,119860593524869),(11,119860593524871),(12,127008962437301),(13,119860593524883),(14,702641815212294172),(18,11363464594521126412293),(21,16711999542),(22,851281496253997222),(23,563009332619681812),(26,7674732831760427630725),(28,120960776290437),(34,103374594950219900188172295),(41,855785096552194183),(43,631419243951253399769156255906),(44,1144052860529148120),(47,1139537711398584407),(49,10330320810210796642311),(52,76775977064532333941006462),(62,15790975927630359339028),(63,423386195876323335),(64,15034097808),(65,1121523314164293758),(66,1148544911861473449),(67,1207024624592855044),(74,139103120875677),(75,65591494578024475215929478),(84,837764099563708551),(85,124826276771591381934350340),(87,16711868600),(88,18135842874288826065534996),(89,9372085527155850346583),(101,2435177404755479814165),(103,124824616366432827151122451),(104,8449626698791435518086),(105,554659403773521579766935830664),(106,8117414157133615865990),(107,8449626698792509481108),(108,4611965271844411719712),(110,100067639189659),(111,116010960257179),(112,12282208403),(117,14942159953224739758086),(122,623989789994563116373902524556),(125,1139511872942481555),(129,9334881263145278742681),(133,3910970977696532963332),(137,810733705035423879),(146,25994340200031293565616132),(147,25994340335139282386731012),(149,1116993323170717828),(150,972895730300821651),(159,8523427207879213932722),(163,74961592143371466979074180),(164,62870636653085369849487502),(167,144295842289559089480941568138818778996745),(172,136903694655641),(175,139104932864153),(177,12987070831176628568093),(178,9408825870374608806038),(179,77075773283475643096572054),(186,1040455772763971782),(188,1769964135472398363),(201,1441203012210237461),(206,1135034115060072581),(207,1144031964371361887),(208,76473081297118850762317849),(209,125909249327237),(210,76170850062906974077780100),(211,15237402456538739040278),(212,26296424243129542303285273),(213,114859316620748507757060116),(215,76472675441733133644497041),(220,1139547609352085652),(222,8228238735114278961292),(226,972892982058655877),(227,29319919527921814218211350),(229,7748727289405614060789395989651518),(234,38388006895683748747452441),(258,628945781982589805106159845544),(259,8523427186985741443222),(260,139103322169492),(261,77682782190751096599945312),(262,3252323),(263,16913375373),(264,824258247879999636),(265,163),(266,1720444884026351671),(267,1400672814587314201),(269,6287809446716512248686945562198037),(276,1040455773166428295),(277,1261089818474184729),(278,810742502202318980),(279,17047003262),(281,2535563673064448460006931931979801),(282,161631296610310),(284,7305698876042572267655),(289,76775312959212833886773374),(291,628949710807036107516104032429),(292,819750800968704134),(293,1035927981531652233),(298,571996610428615742775113351303),(306,14906410433264178602016),(308,1121500773102297223),(310,1387177408398270484),(311,4611888698004483522580),(314,4685968444013389733913),(315,123708212748441),(317,9445746397715199426717),(318,29319919505397767626555414),(319,102266259734690),(322,125908712800453),(323,123321871149532456920997941),(324,15101255863),(325,9371594577064052858900),(329,103366241058963),(330,623988277361495025147052269716),(331,138555176222816),(332,918838238302544004),(333,9298199470572786131108),(336,7674566190327542120583),(337,7969822188495894118536),(340,110628150043578850586583093),(343,557135586046667262227242877063),(346,153933305790481),(348,999920074092650643),(363,4611965274043569143830),(364,1396277518533058579),(371,837769598330101906),(373,138555177050236),(376,38388006936194704312893469),(381,9187451426294507831448),(388,1396149973036736550),(389,69787005342381147886644387433996017689),(392,7674633757517434462344),(393,636377653938295084474554318944),(394,571997517233665424536315781252),(397,136903761657952),(402,5172586446448372684998147017162884),(404,100617461989529),(408,9408879933364500881543),(409,12416393268),(418,421967748591700401673930221954524130746377),(419,563003285104361501),(421,155039394127890),(422,11806488217657130016797),(423,105016045478050),(427,762591013689665897835383693318),(428,67706339872994892100804743),(429,1139548160517578940),(430,118210654806169),(432,7305671852795540676743),(434,1157565308813115616),(437,1711436585125765173),(446,851279847053607069),(448,4685909891718528278550),(449,127008962560166),(455,138551150149788),(456,138551150108828),(457,1720444885033271351),(460,1819524075560099884),(463,124830113842983000930181145),(464,140202833797270),(465,11275468849),(466,8191250689517230866567),(467,105015642783906),(468,1148522920622260386),(471,1031425481885761669),(474,8818584112558756855958),(476,571997517196726894896272965764),(482,118207298977924),(483,1441205211233746973),(484,14648255077280829849604),(485,15200689127221835259936),(486,136904097587350),(487,887298196832829572),(488,4649056922773817311281),(489,950348591616016516),(490,124804368744580),(496,65287897924442826694860933),(501,999917328870793351),(504,126458200178887),(505,1540282755446136851),(506,126457663250566),(507,589328980125787105439928926342),(508,14352044305545041469484),(510,556758783067284581119655028985568495190020),(512,1576329145255452749),(513,139102717714579),(514,15053020595190753755202),(516,130302598029444),(518,1031445275443626117),(519,932334193106534532),(521,139103322169540),(522,9798992004),(523,65894242622850078675615876),(525,8032705751221024314995692940820509),(526,15503900835),(528,8781690634856698331304),(529,67102135271651103778979985),(533,8302007728900404772999),(536,127008962617485),(538,860288146155643045),(541,1261038133911388167),(542,68010047175514136018886804),(543,128452427041132916653998094),(547,7637744768020833730696),(548,8523413694331284504783),(550,9408807865323961450646),(555,436896997912608790),(557,5192923322692636696759908521181334),(559,1010265462141159845005101645856),(568,125358822563987),(569,1148557009912176828),(571,4612122917624860639254),(596,1540298698364862486),(600,53332488470545),(601,14966907031),(603,68312389455026564260602003),(621,1387141674270367780),(624,29319845686869884097708052),(626,8302034751047790207121),(627,42207532655818064186526375102639046791),(628,122060220588185),(638,262472305979671133941301526556),(639,307041169708493860410606764060),(641,1126023616599310493),(644,1139547059999326365),(648,8301958157414907936913),(653,77078355976275195363303572),(654,623997043697225914418342690969),(657,21103644608692608973194863281422131204),(660,1261029338288168967),(663,140200551743650),(665,1148554259522642124),(668,9408852906269715611783),(670,815249950523097250),(673,1148554259388358860),(674,8523413684433464918167),(676,9335065929974876938374),(680,1144037465621446861),(685,14093884498192760496183),(688,17114800353),(689,1121527164602482785),(690,8412706209390170570900),(691,9298199470572785991844),(692,1135034115059712164),(697,14942159951025246642180),(698,9445746397715736666272),(701,1013423726082072711),(704,4058770128960349405216),(709,8449383495065305981060),(711,8523409190731657134287),(716,8781690628261239111817),(717,1144041314113405126),(719,160531650748429),(720,2287666498711490576404),(722,18135916674775919785852948),(723,2213825479221123907592),(724,38388006882169101574660118),(725,1153061707239350462),(732,3578916077418162888726),(733,138554371768492),(734,232759023736076107084845989908),(735,138554371571884),(738,28412966809682178847457300),(744,131407076245678),(745,139654017433774),(746,9408979025202230313134),(748,77077839584555615481380999),(749,2213825479221123923976),(754,1945622115810689074),(765,1148554809278136473),(772,6267579042081335271672296522612780),(773,619038332069011620116506788020),(778,9408970008103478436002),(782,792374722761754633654071697433),(792,232759023736076107085114449942),(793,4686035996358532849689),(796,77380587539282836839481501),(800,26296350433634148407255060),(803,140203706269883),(804,62870046267194771252543621),(808,8301967175058919096456),(810,17181909217),(811,1153061709319626942),(823,8449586170244556562596),(824,1040455772629491847),(825,14499438108649850052614),(826,1153060607324987597),(827,16711614617),(828,15385147558008749203476),(829,986391683225854100),(830,1823994134176776196),(831,4422080338314117699579800034803847),(832,262470492037476332793191866412),(833,828746454008995975),(834,16711606425),(835,436899745551056921),(836,67707446749699107198189704),(837,3547445),(838,1031448573240713380),(839,4611965270744698748960),(840,3318029),(841,3481873),(842,1769972931565568044),(843,6641530511650326749316),(844,8523368657784918974599),(845,10537312390),(846,3350805),(847,4686035995257209282592),(848,9408654724793481052317),(851,13023964316573926596628),(853,3514649),(854,16711491737),(855,1144038015242321948),(856,3219739),(858,3318043),(859,1711436586065690677),(860,17181909145),(861,3547421),(862,8377207150223629689048501349703702),(863,3252517),(864,4686036004055584063548),(866,3252519),(868,3350823),(869,124826092160020613624643610),(870,762591013689665897835383635974),(871,623988277361513036796581281932),(872,311992929976338370547801489474),(873,1819512527466643500),(874,1842030525603495980),(876,1121518367771648162),(877,194067829227552),(879,38386973855493774584840214),(880,1144051209046761598),(884,3547447),(885,65289927205919567704653958),(886,14942340130748496445506),(888,38085074311363111413989420),(889,75264155698220744161214630),(890,15053034108739421585474),(896,3547457),(897,3318111),(898,828762948898160788),(899,139102919516317),(900,2213825479221123923988),(901,26296424243129542303227924),(902,1062976521021857961),(903,1013430876867543236),(904,139654620749947),(906,1134987379439861884),(908,963850593599782998),(911,1035913686403522593),(912,120960708944025),(915,1540282755446358095),(919,684627416702812184),(924,2287643989510319243286),(925,1008886589873487968),(931,3481969),(932,115460939186863923771949111),(934,1860053722890649650),(935,136354073264332),(936,7268841412844082880644),(938,3449113),(939,121509860581509),(940,1153061709319733421),(948,990895282853224595),(949,9445872501804441993364),(957,1585320400316006429),(963,551308944146907815804070701346494366138372),(968,16711590041),(969,269902968640626434001976442908),(973,175930249289745),(974,72241841135667322746634374),(980,84628386433217747979804692),(984,14906410421716219519008),(985,76473782489586229948162196),(989,77075810226508334890238102),(995,1013430327178879126),(998,8449347462419258081413),(999,140754468380829),(1000,1585320401457242144),(1001,68725651120160),(1003,779215654804922503),(1005,138003474841748),(1007,1148555910400819431),(1009,6490633543660572011995913401925661),(1011,9408979015306290380975),(1013,14647106643980540108804),(1014,591805162583355191540070023328),(1016,1153045214363582624),(1019,435607954788752547985361130181533546725382),(1020,11807303344999421444116),(1021,1540282755445891091),(1023,11438305414230294315014),(1024,140754602909886),(1029,7140200494150643926110192521371677),(1030,7047444454062500708488),(1036,123709488234653),(1042,77380587498732848208527522),(1048,119688342092276803664707650),(1050,138550613057660),(1052,120411020517526),(1053,1153061709319749822),(1059,193520556818524),(1063,136903694672025),(1064,14647012062339038109700),(1065,120960776052883),(1067,9482775003198496850098),(1070,1396149973036507155),(1071,84628017354219986402648089),(1072,15089733919008555704326),(1073,1121527164602982526),(1075,136349240836228),(1076,1139509671972495384),(1077,9408960997608910422173),(1078,2287666511357753401369),(1079,8191210140627239051399),(1084,4686035998007800291353),(1091,15089828501747556081668),(1097,175930249560109),(1101,11806479210458009477145),(1106,1031445275443699845),(1110,8117414155484079988869),(1114,1071983720075542734),(1115,9335178537559155777589),(1118,1441220603456757785),(1119,1720444885033271358),(1120,8523395679932774629508),(1121,125909249695949),(1122,19949194611137382822494212),(1123,16980410464),(1124,28412966809682178847457288),(1125,108313439240333),(1126,3383639),(1127,3383607),(1128,18740379584583234373206036),(1129,3416445),(1130,3121505),(1131,130857387319462),(1132,10330568524683446263828),(1133,108313439338637),(1134,626464157034187868781952508037),(1135,1031448574515880142),(1136,314468810091802611547632033836),(1137,136354543149262),(1138,17114554525),(1139,139654017376430),(1140,138003475005588),(1141,127008962322565),(1142,139104865722574),(1143,17114521753),(1144,3383679),(1146,567044850418962585529831628948),(1147,11363757328498918924313),(1148,1387154318519672857),(1149,77380661416341023655182433),(1150,1148557009912430812),(1151,1040435979809603719),(1152,136903694655657),(1153,1261061223655587857),(1154,3416349),(1155,1013430876531761305),(1156,3121473),(1157,1148557009912299708),(1158,29319919505398867809271830),(1160,38387453493361538668937248),(1161,15385147558008749203492),(1162,140204713124056),(1163,730469250420861735095045865478),(1164,950360688592978068),(1165,9445746394416664543327),(1166,119998505593084561081163780),(1167,1148519072331514006),(1168,1148519072331612310),(1169,9445746396616225054880),(1170,3514721),(1171,1002816059063645395572853194758),(1172,1445708813008764960),(1173,2629941),(1174,15101255833),(1175,1040455773099180166),(1176,7969822190145161576581),(1177,1008905833676054624),(1178,1033125767164584837124),(1179,3137857),(1180,140204712927420),(1181,175925887180817),(1182,436943330464094731048757372728776155406342),(1184,1139536614974398628),(1185,71637304308265030409142420),(1186,136349710721076),(1187,3514653),(1188,1855536379099480096),(1189,123709958054038),(1190,262470492037476332793191841836),(1191,3449161),(1194,626464157218722869561577939092),(1196,1148518522240155798),(1197,105015844151461),(1198,855784545856987271),(1199,8818331890087829471368),(1200,1139529467074879645),(1201,7969700589106596290695),(1202,1139529467074683028),(1203,127008760733831),(1204,1144052860663341242),(1205,3416373),(1206,1031448570488758405),(1207,8191340761509778399374),(1209,140204713124024),(1210,140754199945385),(1211,1013396238090027144),(1213,9335052421375286984858),(1214,9445881507353825247385),(1216,8523224521153614848135),(1217,1022418282630906004),(1218,6530417635664687448084),(1219,703187724824897537175839735820),(1220,3578947602616963858461),(1221,38388006895683748143300637),(1222,3121461),(1224,37783433305389451108917273),(1225,1391681012522254396),(1226,37783433282875301464145940),(1227,14020097521897922011165),(1228,9187519004481194483847),(1229,2213848007116409012244),(1230,118761349423125),(1233,3121463),(1234,4685968442362444513312),(1235,38388006873147058443141158),(1236,828761849185280148),(1237,8681133780854952417782216540815389),(1238,37783433305411993916112928),(1239,37783433305410893599178784),(1240,4685743240939793858592),(1241,97318457376933),(1242,1711437685778513980),(1244,1031448024223162516),(1245,77380661294731186580938902),(1246,1400688211777126460),(1247,37783433282875301464260644),(1248,139103322169477),(1249,1139514621251829917),(1250,1139534415280095380),(1251,3449175),(1252,9445881522747390787746),(1254,1000287590490664064107285938198),(1255,1135033015347019972),(1256,1117023564639813798),(1257,636377653200402805177571516585),(1258,1139514621721690274),(1259,130857387729094),(1260,54407417838835188703658039),(1262,8449626694393858932872),(1263,589329282504243935254789111830),(1265,1396185707164639270),(1266,1062975421309206734),(1267,37782510945671615986565152),(1268,37782916796576829731733536),(1269,990910679371653253),(1271,3579091739246321958944),(1273,136354408882380),(1274,2287666510258040471572),(1275,193520556802080),(1276,193520556802073),(1277,4685743240939995267094),(1278,136903963369620),(1279,17181909207),(1280,53199119357155448965939336),(1281,9371959419221404950654),(1282,208924121587772),(1283,11843201538727830822919),(1284,972895730905170070),(1286,4612235516959716245536),(1288,3547417),(1289,208915598639163),(1290,136353871487108),(1292,208915598884909),(1293,1711436586065240109),(1294,140204712927415),(1295,175933739204640),(1296,8191210155471317213326),(1297,136903761657942),(1298,193520556818449),(1299,1787965337157812228),(1300,9408839379524223475862),(1301,140204444491991),(1302,1031427681043259561),(1303,1135029716073300092),(1304,124809335308436),(1305,1040433780048076967),(1306,123709958054086),(1307,77380587498732848476881044),(1308,1783483730447679532),(1309,14610298737421724516418),(1310,137453853434013),(1311,77078245444445487419154622),(1314,120960709066900),(1315,215419702752330945951726510088),(1317,38388006738039069622050836),(1318,67404108418090684514402440),(1320,7342659925882862485639),(1321,4605248179172709738345306038479912446600773657),(1322,77078319285482020820205758),(1323,1013423728363749521),(1324,120960708673605),(1325,34086538362897),(1326,1040450275608510599),(1327,29319845686869884097691656),(1328,1121500773102297238),(1329,1139536614974136484),(1331,1711436585126035509),(1332,125358352932996),(1333,1148544913740849359),(1334,67103315912816914985099409),(1335,981902380337037398),(1336,38387896273747409478328345),(1337,122060220711062),(1339,1153058408234393753),(1340,2287612455515962130452),(1341,9445881522747927412910),(1342,117661570228358),(1343,6247291675880199660605970904662022),(1344,1153058407630561414),(1345,226505905651744),(1346,1261025489527685125),(1347,1261037034869563397),(1348,16980582625),(1349,103915929854108),(1350,76473265944715673285705885),(1351,1026939476390346884),(1352,1711437685778513973),(1353,1026940575633998021),(1354,8412697201091672653972),(1356,6936804533563708219540),(1357,29319919473846178935898120),(1358,14563328024),(1359,8523413684433464918150),(1360,69823657410009289765077124),(1361,1720444885033402462),(1362,66498484090639526938181777),(1364,6493974569610130817159),(1365,139654017458350),(1366,139100570427549),(1367,1117012568382750917),(1369,1148554810150936802),(1370,557138307421240675575851663511),(1371,1400689311288770615),(1372,999917328870719671),(1374,38388006895683748747452445),(1375,65289927187904617560219783),(1376,8486475169637499846790),(1377,1116979029519540358),(1378,972878684850626695),(1379,7969822190145161560199),(1380,1121527164602957921),(1381,129757876101284),(1382,129757876101316),(1383,118761685827734),(1385,1121527164602982497),(1386,563003284903133216),(1387,12617964804669589348377),(1388,1126026915805282482),(1389,1387141674270367764),(1392,125906430894213),(1393,1261061223655587860),(1394,76171071383303461140668564),(1395,12655038445049581330454),(1396,1148557009039925468),(1397,140204713017569),(1398,6936818032816577216652),(1399,1441220604396478512),(1400,981897982155833478),(1401,927853683961716870),(1402,2435177404754204606468),(1403,9335178530957926088861),(1405,972895731106570390),(1406,986376289861664908),(1407,1148557009912316094),(1408,118761350340756),(1411,2287666511357552099350),(1412,4611965271844411670550),(1413,140204444491992),(1414,136904298659993),(1415,1720444884832075831),(1416,69823804974949733726748806),(1417,999917878962176135),(1418,130307430326444),(1419,136904097587335),(1421,9371986445218155643015),(1422,1040457422433755271),(1423,1040453574143393927),(1424,972895731106242695),(1425,1711436584253612092),(1426,9445881507354093748381),(1427,1396185707164639254),(1428,1950128461331185702),(1429,1139529467074683033),(1430,139102650605721),(1431,120960775782547),(1432,1040455773166289031),(1434,127008962543780),(1435,1261023840260243476),(1436,1153061706366836926),(1437,140204713124055),(1438,1787965337627672585),(1439,11437553330685045284889),(1440,138554371571901),(1441,139104932864216),(1444,1139536614974202029),(1446,1441220604396478496),(1447,828759099802173573),(1448,139654017433777),(1450,120960775921797),(1451,8744747577974843482260),(1454,981897982155882520),(1455,136904097587398),(1457,8781690619463803961513),(1462,16040902799),(1464,7674566194725924208775),(1465,119687567288493311217205314),(1466,8523368657784918950023),(1467,968375087236694163),(1468,7674638256168252833927),(1470,11437373172956055117849),(1472,1031445275376517253),(1473,117661570228361),(1474,130857387704455),(1476,7969822190145161552008),(1477,139654017433791),(1478,1139537714687090857),(1479,7969822190145161461893),(1480,41874921398441836868142348497662836869),(1481,1135044007711178776),(1482,7305658333200229924999),(1483,386605299501656585157741767432309592686596),(1484,76171071311239820191498376),(1485,7969822190145161576595),(1486,8707854109071897665669),(1488,1387207095547764772),(1489,1819512527802261548),(1490,161632437460998),(1491,1135026966690889852),(1492,120960775856275),(1493,262463237744553761984097697801),(1494,1121520017039089826),(1495,948282019656291442212152164358),(1497,1540278906819895303),(1498,88520953921552),(1499,1040457421158785193),(1501,6494042131851214160008),(1503,213308208881668),(1505,981897982155915292),(1506,9445872502354264948909),(1507,77380587633858429484122274),(1510,1720444884831682607),(1511,85772108308513),(1512,8302007711856162185364),(1517,64685132304258521911074982),(1519,136349105725449),(1521,136349710737540),(1522,1117016417277452433),(1523,136354543165644),(1524,140204377366732),(1526,9445872513899271258321),(1527,1148554809681133743),(1529,127008760971375),(1531,9482765990501683798180),(1533,1873531533537984534),(1534,1148557009911980201),(1536,6789217066326523355284),(1539,1040455773099180169),(1540,140204511453359),(1542,1148555359436529759),(1543,12617964804668582469641),(1548,77078245408419437501218966),(1553,32987026718737),(1559,837766848812695697),(1560,53332622688273),(1563,262463237929061735117369688068),(1564,1148557009844887648),(1569,851279296895164548),(1572,1040457420286337199),(1573,1144041314113142950),(1575,1008892084880678937),(1576,810742502202318983),(1578,67102135271651103980306574),(1582,9445872513899338244253),(1585,72241841135667322746634373),(1587,14906410421716353720352),(1590,3579091732649117876241),(1593,1130507972356915350),(1594,1148554809681158351),(1595,77379554490089513927573649),(1596,77380403053827703516528797),(1598,224857241894961),(1610,1031448574247501957),(1615,8191286718314249896081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2637238 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ac1f0806f07a5 0x1a426586e0837f 0x1b0c5918178862f 0x8d423c83f3019e) (w 0xe5c035806715ea 0x54c1868b370736 0x2eb443f811f0e16 0x233c46686ab0ece)) (q (w 0xbbc36b86dd0d16 0x2a243d788b306e2 0x1c071881f0d5a 0xb440348805060a) (w 0x33e01583170002 0x15bc188853f0ba5 0x176a0bcca0303fa 0x1e3403682c703d6))) (q (q (w 0x1ebc08f89df02f2 0xac16886ad0486 0x17b423a89fd10fe 0xdc424b847d08fe) (w 0x2a2445983170002 0x207c03484cb019e 0xfa42a58b5e80d3 0x19a41bb86ae819f)) (q (w 0x30414541799166 0x1ab412987af02f2 0x174c1c18451103e 0x9c41488aab11ce) (w 0x1614315820f0b7e 0x225c2be88630bfa 0x1a4216848f045e 0x306034848f0bee)))) (q (q (q (w 0x433480ed0d5d 0x207c35689010f5e 0x225c2be85850c56 0x304034848f045e) (w 0x1a6034848f0bee 0x30623d84c10929 0x8bc0348b35112d 0x30044c18bee80d3)) (q (w 0x2d043374179821e 0x15f42c28b3507b2 0x90e3ef865c845f 0x117a145c1c5151d) (w 0xf0c14183178daa 0x249437b82ed140a 0x1b9c467896b11a6 0xc661b881ef0dc6))) (q (q (w 0x1b5435b86f50c41 0x234c4668a050952 0x1a9435182830a4a 0x55452385db1192) (w 0xc3457a8043009e 0x6a41cd83970632 0x47c182800706e2 0x3bc07382d103de)) (q (w 0x176c141810a8633 0x1c57a8043148e 0x3bc073811f060a 0xe5c1cd8319114e) (w 0x1ec2021c1ef0352 0x1aac37b81550ae6 0x10c18686e7119e 0xb4408f8305000e))))) (q (q (q (q (w 0xc6445380ef01ce 0x7bc0a582e90342 0x12405a40438056 0x19f44678693061a) (w 0x240c5d186a30d52 0xc14003806d14b6 0x352024c46103de 0x2e8c33e81f5007e)) (q (w 0x1b64538305000e 0x1e2a05ac21716f9 0x126453806d0092 0x1b62e4854f0485) (w 0x1b45d385170091 0x47c05a839511ca 0xba40d0802b05a2 0x7d455240498296))) (q (q (w 0x2e9c16385170f16 0x6ca05ac8e500da 0x145c04c81b5036e 0x7d40528a008133) (w 0x2645d382c70f16 0x84c47280b50a5e 0x1aac0aa80610582 0x1241db8b7d0dce)) (q (w 0x47c021836306da 0x3bc07380e303de 0xac03483190f96 0x52c17481a101da) (w 0x10644728ba68087 0x148447c86ed0f96 0x13c2e28ad70a4a 0x1a5403686c30ffe)))) (q (q (q (w 0xc1400388a71746 0x52c17481a103de 0xc3446686a512d6 0xe5c1cd839505a2) (w 0x2b8c35188cf16fa 0x1fe4136802b023e 0x1a94355896b0dfe 0xac08f804315c6)) (q (w 0xc5a021c1ef00d2 0x284439e8305000e 0x1bfc1df83970736 0x89411740498d56) (w 0x12405ac891009f 0x7bc19a89010056 0x126015811f15c6 0x117c36a839b0465))) (q (q (w 0x42e0f78305000e 0x300417e85ef17dd 0x42a0d4c335021e 0xddc1b481a90f8a) (w 0x1cf45fe804906c6 0xac08f8ae31422 0x7bc015811f04de 0x117c27a83fc8093)) (q (w 0x234c49286230367 0x281c01188cf119a 0x176c37b86f90dfe 0xdd416285b10786) (w 0x47c182800704ce 0x42a011c1ef0056 0x281c49e8925072e 0x7bc18280070dfe)))))) (q (q (q (q (q (w 0x85e1cb82d6836f 0x1c1198345077d 0x28440aa81b7060a 0x85c085873d0dd2) (w 0x2e8a0dbc11f03de 0x1140db839b0f0e 0x28444668155150a 0x42c39e87310dd2)) (q (w 0x7bc10b8305000e 0x2d44804045823e 0x2ff419a8023008a 0xbf2011c02b0002) (w 0x2ff45f783910bde 0x8c02440b5866a 0x303413e40238002 0x874042861507c6))) (q (q (w 0x84c0bc810f1802 0xcd4230802b023e 0x2a641b187b08093 0x38c03380b501d6) (w 0x1c045088ae302aa 0x7bc0158305000e 0x2a141fe4085866a 0x1bec50388cf0eaa)) (q (w 0x13c43f184050dee 0x1c9439e89f90ef6 0x115c02487cb010a 0x45fe8023114e) (w 0xc1400381ef0086 0x8e034802b023e 0x30bc05e82530b31 0x74461887770126)))) (q (q (q (w 0x194c1d5852f0382 0x151c5ae851f072a 0x3f451840498a9e 0xa7c4978415071e) (w 0x94c12b807100ee 0x2f421284270852 0x24c2fc89750186 0x30e1c187a2810b)) (q (w 0x6c41a88ad90f45 0x9fc367817f0912 0x182a075c1f50c36 0x30c24984890b1a) (w 0x1f5c0e48a81035a 0x3ac13982cb010a 0x127c18281f50122 0xac2fb89750c36))) (q (q (w 0xb1c63640858a2e 0x16b42be89e48187 0x2f3c27c89e90f46 0x30c3bb80850f1e) (w 0x12447d85cb0c9e 0x147c2a3854f16ba 0x41b8849f0426 0x1262fc846112ea)) (q (w 0xb14014891d1471 0xbbc176839b072e 0x1a2c46683bf0786 0x157439e87310e02) (w 0x11841688305000e 0x1ba4162821a810b 0x1854140821a81d7 0x3ac57783950cb2))))) (q (q (q (q (w 0x1ba434582ef05da 0xb443d382130e02 0x1244ba800106e2 0x12aa0dbc02b03d2) (w 0x27920e0c12307ce 0x2b943d1857d18ea 0x27943d141c981c6 0x17042f385dd0b5a)) (q (w 0xe5403688fb0cb2 0x1b2a0e8c46115de 0x1ac434a81770c0e 0xb0c18482350d86) (w 0x1be40e882c50776 0xbbc36b896b119e 0x13b427781c10392 0x1cf43a583f30aae))) (q (q (w 0x2f3c47281b70e4a 0x186c04281df03d2 0x41b882d10f4e 0x124015846112ea) (w 0x284c2d7868082ef 0x1faa0e4c2c50c46 0x1a3c58389f50052 0xdc41688305000e)) (q (w 0x15545b986ed1746 0x1c16281c909ea 0x14842928371060a 0x1a7416c80f28393) (w 0x16bc2ee40f38d92 0x3cc3a184050552 0x25ac17782ed0052 0x74437b86f9119e)))) (q (q (q (w 0xc14003818d11ca 0x124230837105a2 0x7243a585210a4a 0x25d400081770ece) (w 0xac03480230f4e 0x7441a3878e83a3 0x1e9c01587670392 0x5dc23089750002)) (q (w 0x2d720e8c0690046 0x1bb403685ab0832 0x6dc1df87b1072a 0x149429081d10e02) (w 0x41b8804902ee 0xac182800712ea 0x12601180690f4e 0x3cc3a382870bb9))) (q (q (w 0x299c0f4876301d6 0x1ba427a85af13d2 0x1a2c17782ed0052 0x3ca0bbc37105a2) (w 0x1bb420287b103d2 0x1c292852102ee 0xa43748701060a 0xb4434582ef05da)) (q (w 0x1e9c04240f386e2 0x1dc5c88b9c810b 0x6b43eb817d0e5e 0x145c0488ae50d9e) (w 0x5dc0368b5c82ef 0x3ac4728aef072a 0x2140ef81e9179e 0x186c07980c30eee))))))) (q (q (q (q (q (q (w 0xba438082ed0f4e 0xb4434582ef01c6 0xac034802306e2 0x2f3c0b1408588c2) (w 0x13ac28380f38f1e 0x89423e8ad901ba 0x16144f2864b0c8a 0x1e8c2be886318ea)) (q (w 0x1a401583050b5a 0x1e8a024c0490046 0x1c9c4a6416395a6 0x177c16282c30392) (w 0xdac35b85dd09de 0x1cf43a580490c46 0xac1828007010a 0x2edc3d1417788c2))) (q (q (w 0x5de1b88176836f 0x13d40bb85c102c5 0x1cf43b380490c46 0x1e9c1b880850e4a) (w 0x1c32024c4610c76 0x13e431187a30b5a 0x300454c878f06c6 0x58c2e581b70926)) (q (w 0x1e8a042c3351202 0x24940798179044a 0x419a80850eca 0x1b02024c4610092) (w 0x48c090868b14fe 0x16a43ba82d106e2 0x25d41ce855b0002 0xac18280070cd2)))) (q (q (q (w 0x1a4293861b0aa6 0x3ce112866e810b 0x1e7c024c0490109 0x17f426587a1015e) (w 0x16143168b40810b 0x2edc11280f307b2 0x17f42fc87a30afa 0x17c04287ac81e7)) (q (w 0x216057879f01e6 0x6e4201810d0829 0xa4074812481e7 0x2c1c025898913ea) (w 0x3cc3c78bcf1362 0xb44182800714ba 0xac1ce879f08f6 0x1e3c52e80f2824b))) (q (q (w 0x2cec034812506de 0x17c3cf8a9d08f6 0x153446041258002 0x58c47587a282c7) (w 0x1e7c54e89ff0cd2 0xce40928553001e 0x4945c98049066a 0x1d22024c339066a)) (q (w 0x269c3ad823111e2 0xbb2092c603136a 0x1a2c1de819301d6 0x20c2075c2d10e02) (w 0x187c1c9820d0b5e 0x3ac3b387750bca 0x1c23a85ed024a 0x292c30182d1060a))))) (q (q (q (q (w 0x2c9a075c371073a 0x15e4374874d0942 0x4944ec87670eb6 0x125c276850f136a) (w 0x38c30182d101d6 0x41b8839d1496 0x2c042808b5c81d7 0x1e7c23d858f13fa)) (q (w 0xe7452580e301d6 0x198c14b806906e2 0x1e8426586550cca 0xcd43d380010092) (w 0x19f2024c02b0672 0x1ab404240eb8052 0xb9456c40498092 0x257c2ca40858c22))) (q (q (w 0x1e520bbca3304fe 0xe7403441b78092 0x134458541c98056 0x6dc0e4881103a3) (w 0x12440841c98092 0x86e5858068841b 0x8760db8b0d0419 0x161410582010529)) (q (w 0x13b4409857d0bee 0x134435b86210b5a 0xcdc00083710c06 0x2f34065420b852e) (w 0x23c459389e305da 0x1d9c3ad86e90d16 0xdc452580e30416 0x87419b800105a2)))) (q (q (q (w 0xac18280070c06 0x724106815f052e 0x1a2065c049036e 0x6dc10680cb03a2) (w 0x3e434c83ce8197 0x11ec4fe80c10072 0x74637580008393 0x3142105c27305cd)) (q (w 0x273c58881590b6e 0x15f463a8acd166a 0x2822106c02b060a 0x102c1dc421d8266) (w 0x12dc1e7422f8bb2 0x325412a8449050a 0x2a7423d80c113fa 0x15f4024802b060a))) (q (q (w 0x8d6604837c8467 0x17c455985c90515 0x7e45b842438bde 0x82e10585d884a7) (w 0x1e4435c8669034a 0x154c024802b060a 0x4c0658ad30afa 0x99e3c8822c84af)) (q (w 0x215a12bc61b04ad 0x99a137c5cb0a7a 0x16dc4f242678092 0x102c203857d04ce) (w 0x9f63468b3484cf 0xc143ce825704ce 0x15f40db80490056 0x2b4c63180cb15a6)))))) (q (q (q (q (q (w 0x12401583050afa 0x1e7455942578196 0x204a133c02b060a 0x204a12bc04904ae) (w 0x6740b142838092 0x1644778256850f 0x1324065861b0aa6 0x95e024879504ae)) (q (w 0x13242fe89151725 0x4c105428b84ae 0x83413381a507b2 0xc140ac8915033a) (w 0x2b4c2be80490056 0xa2c40984cf0196 0x4fc5ae420b8092 0x2f1c13f847305ba))) (q (q (w 0x172c19d8b4913aa 0x31d4306865f12e6 0x1e8c3d6857d15a6 0x12401583050416) (w 0x4fe12b800f0196 0x26940cf84c90439 0xed40ef81f90746 0x32c09f8069073a)) (q (w 0x15f42a285c1036e 0x204c225802b060a 0x32c02485630092 0x18ac219851c833f) (w 0x8cc14289e508f6 0x15f400780cb0aa6 0x6dc26485f7093e 0xee2105c283033e)))) (q (q (q (w 0x2c00b84cf02b2 0xac182820b1622 0x15f40cf81b70092 0x564102419f8506) (w 0xb9c56c42058afa 0x183c2e9847d04f2 0x19a4208802b060a 0x4fc2a985f702b2)) (q (w 0x4c0658ad3036e 0x1044141857d1622 0xac1828049033e 0x7220acc1b7099e) (w 0x4fc00782050c56 0x32c569819f0822 0x56426485f70092 0x17dc3348283036e))) (q (q (w 0x4fc0db81590992 0x2722007c0cb0aa6 0xecc0ec40498cbe 0xe8c39c40cb8146) (w 0xddc538413f873a 0x67e008841682b3 0x1ec20dbc39d0dbd 0xe7c1e541c9902e)) (q (w 0x112c5648810840b 0x27ac2f6847b14fa 0x82e4298901082a 0xc144f585ed153d) (w 0x83610589010056 0x82c10683d5153d 0x214c480802b060a 0x203c022881c8417))))) (q (q (q (q (w 0x259c150420d902e 0x8ce4808812843b 0x2b642c286250cd1 0x125c17b82f910ae) (w 0x95e2be85fd0bee 0x99e2f8848d1285 0xa0e24e82f91669 0x19a41bf82670c6d)) (q (w 0xf6406b85d904fe 0x17a42f88283091a 0x275c1c1824504ae 0x17f42fb82330afa) (w 0xa0a00ac20b002a 0x11f411985fd050a 0x91600a820b07da 0x8cc2be82570b29))) (q (q (w 0x82c00a805d048a 0x125c17c8568802b 0xa14379847d04e2 0x15f406883ed00ba) (w 0x17f4141821310a6 0x91c2b4405d9686 0x17f424b82f905ee 0x180c0ac87bc8417)) (q (w 0x56408f813e82b3 0x35c16681f70cfe 0x77c10585f1091a 0x11142e082310ade) (w 0xe0c58d84110ce2 0x1a402e859b13ae 0x259c5a18b0b052e 0x17f414183d91332)))) (q (q (q (w 0x3c015857d01a2 0x84c480855310a6 0x44808813002a 0x1762208174802b) (w 0x108456c827912d1 0xc1420a879d05be 0x1fb206bc57d0056 0x163c06b8b8507da)) (q (w 0x6744e7848b050a 0x198c2b582330afa 0x1404480802b060a 0x27206bc50d0a16) (w 0x27606280bf051e 0x2bc205fc0d70bed 0xbd456c40d7802e 0x18ac56685850916))) (q (q (w 0x203a09fc57d0c4e 0xb140b1820d0f52 0x118439e83471422 0x204440e87b513f2) (w 0x17dc09f8669033a 0x2fc27682130466 0x17f40158901001e 0xa1209fc001002a)) (q (w 0x17dc4e7866918ea 0x8d418041598afa 0x17b454784990076 0x90c2e48ab30bce) (w 0x84c08785f70cd2 0x145c0ac847101ae 0x2fc09f85190a0e 0x35a00ac001002a)))))))) (q (q (q (q (q (q (q (w 0x224237403b8036 0x2fe0058af3035a 0x204209fc57d04f9 0x132c0008159866a) (w 0xc6c00a4175802a 0x8ce2be89d28417 0x5d41058975118e 0x22020bac0150002)) (q (w 0x24cc17f420b8706 0x1a8c467830d059e 0x1844998262846b 0x82c118823502aa) (w 0x1304438811f0002 0x132c00781e10056 0x6a43df4061802a 0x5e20d4c36306ee))) (q (q (w 0x5d44ba86691266 0x5e600080150996 0xb4146808300c1 0x260c48c8ab304de) (w 0x1efc05a8a991266 0x19a431d87e902f2 0x54265817512ea 0x7844c2402d8002)) (q (w 0x10543df87831302 0x44407f810f1846 0x19a40d4802d01c6 0x21c408f800112ea) (w 0x3c00a84cb0982 0x20440ba82970056 0x132c0ac80150996 0x1a2016c001002a)))) (q (q (q (w 0x129c28f85270cb2 0x47c01685e908ea 0x157a030c02b001e 0x233c18280070366) (w 0x1bb40e44083919a 0xb142d885dc816b 0x23ec230820d0b82 0x54440e887900d2)) (q (w 0x127c01686a30e8a 0x446015800f023e 0x2844140804502a1 0x2074041873d0d42) (w 0x40358067102e 0x204a022c461023e 0x147c24d85ab050a 0x1cf44fb855d09da))) (q (q (w 0x118402281551422 0x43e7810f023e 0x1a447d85cb0b92 0x18420e802b073e) (w 0x127c3e78111119a 0x116000802d001e 0x1c085830b1125 0x1aac37f8755060a)) (q (w 0x18640b8a110e7a 0xdd416286db0105 0x2a14106881700ce 0x1184030815102aa) (w 0x85c23b8457093e 0x3c0158aad023e 0x5402285f5005a 0x17d4556881d0002))))) (q (q (q (q (w 0x18600a8001008a 0x83420c83750169 0x32403688e501ae 0x11dc43c88c500d2) (w 0x2a1440b881d00ce 0x1bdc351815102aa 0x17d422b8aad00c2 0x41828007008a)) (q (w 0x127c015811f031a 0x1160168015001e 0x18655685f50f9d 0xb400781ef0089) (w 0x8c31d8668808b 0x154c007806112ea 0x1140008015005a 0x1145118014808b))) (q (q (w 0x1b61c3866880c3 0x19a41f780fb0829 0x2d3c2cb82611706 0x8ec15885cd0b96) (w 0x1b2041c10f1802 0x43c60082fd0b96 0xcd42a980830bde 0xb4030800112ea)) (q (w 0x2d6087800080db 0xe1c3348a3f10e5 0x26a417e827916c6 0x179c2f780b51802) (w 0x154c00a806d1592 0x25d419a8045005a 0x2b4a022c0610002 0xb42a9857d0106)))) (q (q (q (w 0x1840008975066a 0x43c6004045808a 0xecc33440618576 0x17bc60082fd070e) (w 0x25d40308ac9016a 0xb42a98001066a 0x158c0164061808a 0x26401d406d80c2)) (q (w 0x1724109852f11ca 0x43c407827500d2 0x18401680150982 0xdf42e0802b001e) (w 0x84c00080450576 0x5c0cf404580da 0xc14003880a802f 0x1cf435586ff102e))) (q (q (w 0xb6459e81551422 0x7bc1828007119e 0xac007811f005a 0x18636280450f6a) (w 0x23640aa80e51679 0x1c51d80610d46 0x47c01681ef060a 0x1ed440b802b001e)) (q (w 0x13c40e34061808a 0x178c607406d8a42 0x39403389170ffe 0x284446688d902aa) (w 0x1dec39e87310dd2 0x1ed422b806d00c2 0xac1828007023e 0xb4007804503de)))))) (q (q (q (q (q (w 0x18600a84c1101e 0x20e1cf85271505 0x1bdc351819302a1 0xe7408f839f040a) (w 0x20c3de409990e6 0x1a426081ef0132 0xac007802d008a 0x543348233002a)) (q (w 0x25d419a802d0aa6 0x52022c0610002 0x13e0008335009e 0x8c02784c110e5) (w 0x1145fe800f0c76 0x54016800100c2 0x9fc2e58068802b 0x17040158343042a))) (q (q (w 0x18d426e803a805b 0x116306865f08e6 0x21ca027c36f10d9 0x52c00a82e90342) (w 0x31441244061801e 0x17e4041c383049e 0x16d4315844b0b9a 0x14545668b3514de)) (q (w 0xac182848f0a0a 0x684265887115a6 0x3c0a5801505d2 0x1734041409980c2) (w 0xba401583050896 0x23ac5884083802a 0x176206bc57d0016 0x272402285b306a2)))) (q (q (q (w 0x2f1413f85d311fa 0x183c56c40e58afa 0x16cc53740fb88fa 0x42e17380fb13ca) (w 0x24bc00980e504f2 0x20c06b822d049e 0xac18285f9178a 0x5417481a10fca)) (q (w 0x20e2be800f0296 0x2d442cd82b717b5 0x11fc04240d78ba6 0x9fc120840f01cb) (w 0x35c22585cd0706 0x197c4078b8d044e 0x15f43f280830bea 0x184265887115a6))) (q (q (w 0x52c00a82e90342 0x203a041c099001e 0x9fc04283cf0482 0x1f9422585cd0706) (w 0x684265887115a6 0x3c0a5801505d2 0x121c2be8a630346 0x2160308083166a)) (q (w 0x5417481a1101d 0x174a06bc00f0296 0x43e13c8351008a 0x43c5198c0702ed) (w 0x3ec06e897b01ae 0x298c243808514de 0x264041813f166a 0x15f4265887115a6))))) (q (q (q (q (w 0xac18287e500c2 0x52c00a82e90342 0x17dc030c4c1001e 0x141428a803a8107) (w 0x26618a8284810b 0x2c7447580c10e76 0x17f4224833b010a 0xc4c440847b0afa)) (q (w 0xac18280830cca 0x54174800f0296 0x5206bc0610426 0x3c015839d009e) (w 0x2dd408a88d0809f 0x1f040dc80f301c6 0x21cc23d8061009e 0x52c00a82e90342))) (q (q (w 0xe7400780d703de 0x20c32f80690056 0x9e4009810a81f7 0x15f42cd85d314fa) (w 0x90407287188217 0x42c2e68c4b04fe 0xba40d0802b060a 0x84c007814b002a)) (q (w 0x3964758b8d0afa 0x21420a80990181 0x39423d8449163a 0x17f4569833b11d6) (w 0x20c32f80fb0afa 0x52c015830501ae 0x84c00a82e9001e 0x784178406180c2)))) (q (q (q (w 0x26617489d88107 0x2c9a021c3810085 0x264206bc603156e 0x8400486b30696) (w 0x261c0cb81170236 0x1aac4a3815702a2 0x23dc1bd84f90dba 0xac1688305000e)) (q (w 0x3c0f1801501da 0x142c1428a928013 0x252c36c8ab50a02 0x11ec2c78213146a) (w 0x21dc04140218a76 0x54007802b0042 0xa1c44040e58436 0x1a207dc7e900c2))) (q (q (w 0x221443880fb0106 0x54007802b01ca 0x21c2041c061052e 0x20e04184cb0982) (w 0x20c030800910f9 0xf3406d83c481cb 0x17dc42b864b162e 0x1842be819d15a6)) (q (w 0xf3206dc47b0982 0xac2dc8115145e 0x3c0308009002a 0x2604180e5009e) (w 0x11ec26080cf0389 0x3f452e8714809f 0x11ec2608061151e 0x36c3344083809e))))))) (q (q (q (q (q (q (w 0x18426080830bee 0x20e03087cb0aa6 0xc545d485170035 0x10cc060401b882a) (w 0xc541428bc313ca 0x1124109801b003a 0x15f4260847b11d6 0xcec057401d963a)) (q (w 0xba40a58305003a 0x24007802b002a 0x1f040278162819f 0xe7403482130982) (w 0x13c3e040db8056 0x36c4fa80e3151e 0xdc406784c108f6 0x3c01582d103de))) (q (q (w 0x20e00a80090106 0x8644084c50041 0x13c00e82550035 0xac18284c108f6) (w 0x1fa40108c750afa 0x2c741e7401b8f7e 0x2bc0608ba90676 0x49427684c1009e)) (q (w 0x1efc1b8801b00d2 0xba40a583050fd2 0xa5c007802b05a2 0x842be801500c2) (w 0x266400684148037 0x1d9a006c4c50afa 0x2e6430f82311652 0x4fc2c280310b5a)))) (q (q (q (w 0xdc40068227166a 0x54030802b05a2 0x28ac03486030afa 0x6c26285fd0676) (w 0xc1404182970042 0xba4007814b0056 0x360048061002a 0x292c31f80e7175d)) (q (w 0x2e14301839d0b82 0x2c2c38c8069007e 0x2ea4439857d114a 0x1c1b8850f0996) (w 0x3c01582d1060a 0x3443e80090f7a 0x226a00dc01500c2 0x180c1ce8b0f126e))) (q (q (w 0x31c1158ae4803b 0x1b743c086ab03ea 0x160417682c1058e 0x10c428b85ad0432) (w 0x239453789e5027e 0x243de82d105d2 0x31d446f837103de 0x7403484610afa)) (q (w 0x18443e8ad30b82 0x21c4015800f002a 0x2b6a004c00d0036 0x21ca00dc61f131a) (w 0x52004c00d0012 0x14a457a400d86e2 0x39c3748a11061a 0x34502801b0ece))))) (q (q (q (q (w 0xc1400385a304d6 0xac08f806105a2 0x760078009002a 0x2c1a010c60514a5) (w 0x132c17d4031873a 0x3c0a5802b060a 0x8ba027c01505d2 0x9c41c18c4b0896)) (q (w 0x2c0d2827305ce 0x4c00a82e900c2 0x15f4004849f0f3a 0x2522041c02b060a) (w 0xac011839f0a4e 0x53a011c009001e 0x5540a889f709ea 0xc3437386ab124a))) (q (q (w 0x205c56980830462 0x118423b80231026 0x541688305000e 0x3c004802b023e) (w 0x13e02788108047 0x2b6c01683790d29 0x1a94351896b11e2 0x2774361867302a2)) (q (w 0x165401f89670ffe 0xc3411882a7125e 0xb44182800716fa 0x2408f849f002a) (w 0xb62be802b001e 0x136c14082190acd 0x19c073800d0d9a 0x25ac355815502a2)))) (q (q (q (w 0x1c01686e30dce 0x47c03082d1060a 0x3c00482130056 0x15f400a8023009e) (w 0x34077801a805b 0xac2ce85a3003a 0x1a2006c00f002a 0xb442658b0b0062)) (q (w 0x3c004811f002a 0xb444083710056 0x3600a8023001a 0x26f200ec00f03de) (w 0x27ec59f80d70bae 0x8e301811f06e2 0x24007802b002a 0xb42b08068805b))) (q (q (w 0x1cea016c01d1102 0x145c36780fd043a 0x279401d820f0b6e 0x1efc3c188eb11ca) (w 0x31d4027856111be 0x7840f5802300d2 0xac00e802d0afa 0x77c030801505d2)) (q (w 0x360078009001a 0x2b6c00d80210dad 0x6e1828007005e 0xac08f80430029) (w 0x3414b800f0012 0xcd4000400980c2 0x3e1ce8b08801b 0x56168839d13e9)))))) (q (q (q (q (q (w 0x205200ec39707f1 0xa1424a40218012 0xae2a78c9e8047 0x2e041ed8afd0ac9) (w 0x7d43ab8089148a 0x86010881a805b 0x2017c5250fa1 0x66c0ed403194c2)) (q (w 0xb7c000404383ba 0x181427789ac809f 0x7641a780bc80c3 0x78407687f880d3) (w 0x232c14e86368107 0x9dc0da85e9037e 0x133408282b91656 0x2060c50d03f6))) (q (q (w 0xbf400040cf85fe 0x36e195800081af 0x2072c1090001 0xc0c00040fb8602) (w 0x3fe07f80008213 0x2085c2230001 0xb6c000410f864e 0x496174838a8223)) (q (w 0x209fc2dd0001 0xba419f414f844a 0x566174833c82ab 0x20bac2e90719) (w 0xe140004177870e 0x37617480dc82f3 0x20c9c35d0001 0x260c000419b93aa)))) (q (q (q (w 0x67e4b08000833b 0x20d0ca370001 0x241c00041a584d2 0x6ce53b80008353) (w 0x20dcc7050001 0xba454541c58e42 0x7265168000838f 0x2081c1030001)) (q (w 0x2d2400041dd955a 0x82e174845a840b 0x21a2059c2e90165 0x2b84000420d85d2) (w 0x17e174805e842b 0x1b3a10dc2e90d2d 0xba4621421d85d2 0x34606880008447))) (q (q (w 0x44a112c2e91721 0xebc000411385d2 0x6600c80008457 0x2116c2e915c9) (w 0x2464000422f906a 0x8d619480008467 0x2108c2110001 0xa4c00042438cde)) (q (w 0x3d617480f4848b 0xea000c2670001 0x196a123c5070a2e 0x8a124c65d06ca) (w 0x161a127c4bf08f6 0x133421e4255833a 0x99e2a688b084af 0xd9c1b983e70009))))) (q (q (q (q (w 0xf1c18781a70782 0x1724124400583d2 0x141ca81a7913a 0x23b42a788891146) (w 0x1cf437487010e62 0x6dc45884610abe 0x1644484ed03d2 0x10320dbc2230b11)) (q (w 0x234c0d54223820e 0x6c43d41ab92d6 0xfd42c88b4e8037 0x12fc29c84b5142a) (w 0x55400d847b0742 0x1bc44a683050872 0x52c32e881b058a 0x22f415282c1072a))) (q (q (w 0x3b40d586f9077e 0x18142d1860103c2 0x150443284fb0c0e 0x13e444486031162) (w 0x23dc34587670c46 0xa1200dc36f0bc2 0x12fc2098afb0f8e 0xdbc58341ab88f6)) (q (w 0x1784538426985a2 0x21d2135c39d160e 0x9ce43d826f8012 0x197200ec01d177d) (w 0x11f400b42758562 0x16c528401788fe 0x2ae29380aa80b7 0x25ac0ca802705e5)))) (q (q (q (w 0x1d41124027920a 0x145c55241958122 0x18243b38a1a844b 0x25ea13ec6030d16) (w 0x31da0c2c481030a 0x2a2444a42838a7e 0x16cc29989c8850f 0xa2e286866115d6)) (q (w 0x2d5424e87510421 0x1daa108c23501ca 0x18da11ac6610516 0x2f9414c84090c1e) (w 0xa3e06280bd08d6 0x2cc12883f106c1 0x27c1458159051e 0xa1c2bd806f158a))) (q (q (w 0x22243c4850d099a 0x1ff40ef81e903ca 0x2f8c18280f910ce 0x41c08287c9128a) (w 0x544584251893e 0x4143e4836f01c6 0xa1a147c251128a 0x1572149c7fd0516)) (q (w 0x1cc4017880b0a42 0xd62017c4610dee 0xb1c3c4829583f2 0x25ac37c83c30582) (w 0x944147829305de 0x3e443380e305a2 0x4143e4836f020e 0x25740104251928a))))))))) (q (q (q (q (q (q (q (q (w 0x3152147c3bf072a 0x94c04e80930aa2 0x115403781f9013e 0x149c512855d0f12) (w 0x4ac3fe849f1162 0x59c409409d9112 0x257440d41678eb2 0x1bfc492809d0762)) (q (w 0x212407c8867020a 0x219c147810704a2 0x4143e4836f01f2 0x41c1288849128a) (w 0x2ce059889c813b 0x94e04e8553128a 0x94c330828b02cd 0x4ac3fe809d0a1a))) (q (q (w 0x27608382511092 0x7a44448a1d0165 0x1f241288849013a 0x84204ec945020a) (w 0x13342a987fd0166 0x5640bb412b8a1a 0x15ec0b580c100e6 0xf4c5638be317ce)) (q (w 0xa1c11189b9050a 0x143424e87fd0256 0x13344e2847d08fe 0x1ff42668235013a) (w 0x237440940c1813a 0x258c0df88670446 0x14643fe84970806 0x5c22082388257)))) (q (q (q (w 0x2f8c24d847f07a6 0x2f4044809114d2 0x204c03d82c90622 0x14643fe81af0146) (w 0x8e422080d282cf 0x6bc05182c90622 0x6fe03785190ffa 0x5dc220867b0e9d)) (q (w 0xab40ac8091018a 0x6bc05183ad101a 0x5da0acc5190ffa 0x146c2d9857d036e) (w 0x6045f483f1050a 0x74c27381db0056 0x1ff40d780a302b2 0x34a0acc00b0a32))) (q (q (w 0xacc15584e70056 0x1bc0df8159172a 0x1ff40d780a30d06 0x1be0b3849f0a32) (w 0x11b2069c2b910cd 0x24443382b90886 0xb2418880bd0112 0x28c037802100f6)) (q (w 0x1e2428c87fd035e 0x22240f487c903e2 0x1be04e81df0182 0x203445885e904e9) (w 0xe0424d81bd017a 0x77442483df0112 0x5740988be302b6 0x4ac0b3806f022a))))) (q (q (q (q (w 0x1e2428c81af0146 0x22240f481f10f92 0x2743fe81df0182 0x146446e802080df) (w 0xd2095cbe3013a 0x126c208840b08da 0xd613c80df0316 0x127424d815d0465)) (q (w 0x20341c088db0066 0x45406581d91162 0x1d40fc81311092 0x32e051827117c6) (w 0x13dc51d8ae70791 0x1b422b839d0dbe 0xac415589d081bf 0xf6c0468a31017a))) (q (q (w 0x12cc06f88b117d2 0x219401a80cb0a3e 0x454037809d1146 0x7c09888490252) (w 0x3044448be300ea 0x28c09587c903f2 0x4c44248115000a 0x4ac3e481f90182)) (q (w 0x7e40608004806b 0x236c00b849a800b 0x69a046c08b011a 0x9a445883950a9e) (w 0x126c0ae82330702 0x236c019808d093a 0x21245f181150116 0x2363e488890262)))) (q (q (q (w 0x42c32383811161 0x32e3fe89b3185e 0x2fb461786470cd5 0x32c01e83df1026) (w 0x37e44487fd0bd2 0x2c5431b835300d1 0x204c61782cb0c22 0x111406f849b07be)) (q (w 0x29432480bd0886 0x1a603a81f90ffa 0x19240e181cf12f5 0x126c1ed801108da) (w 0x165c2e8401183f2 0x32e4d980cb049a 0x23341868bb31749 0xb44134802f119e))) (q (q (w 0x31c214835b0336 0xf6c01e87fd0196 0x219420c86ed0d8e 0x115c3e4806d1146) (w 0x147c486402f9112 0x11d42f68017005e 0x1a453e80110bd2 0xd40028461011a)) (q (w 0x304444812b0f92 0x1bc04e81f900ea 0x127c0978be3022a 0x18d2002c1311092) (w 0x463068a7b038e 0x8403b807110cd 0xb2017c2c1017a 0x1443d402d821a)))))) (q (q (q (q (q (w 0x267431040058266 0x1a60e48020806b 0x1be23381e70abd 0x1dec03588510835) (w 0x1aac492815702a2 0xec62e812480eb 0x20041388279008a 0x242ea865715fe)) (q (w 0x1052022c65f0c1a 0xc60d280310276 0x82046c1f9193d 0x53c010409d84c6) (w 0x12e42f880d68183 0x32e09b816f00aa 0x35e4338be310dd 0x2b6a039c0730041))) (q (q (w 0xd64b588d3006a 0x8206fc10504ad 0xa449a410b84be 0x2f3c62787a0824b) (w 0x4be00487a48257 0x4de3e481e10f55 0x206a09dc0090f85 0xa0a06dc10f01b6)) (q (w 0x1304079410f83fa 0x5662668548829f 0x3420adc00914a9 0x7d406a40d18426) (w 0x29e05382ae81ab 0x9a0aec0090491 0xdc4525402781e2 0x30e23380c282cf)))) (q (q (q (w 0x820b7c2d11399 0xb2c01041818672 0x69610f80208317 0x820dbc32f0041) (w 0x1ec01041bd8592 0x1e603c802080f7 0x8203bc0770041 0xcb4010407180e2)) (q (w 0x70e11b8020837f 0x820e3c23b0041 0x8fc01041c98482 0x74e1108020839f) (w 0x820ecc2270041 0x3401041e7847a 0x84612d8020801b 0x8210fc2590041))) (q (q (w 0x974010422184c2 0x89e06085868043 0x8d626481810bf9 0x1a7a11bc1cf0b2d) (w 0x43405f423986e2 0x31c04f846b082a 0x2fe28780bd0ca2 0x6fc03c8b770829)) (q (w 0x62c03b80c68477 0x3b42d2423d8116 0xdc43d587c9026e 0xecc2e5815c847f) (w 0xc240268c3682bb 0x43424d404d861a 0x1424120c47b07b6 0x11ec3874249880e))))) (q (q (q (q (w 0x1adc1fd84a8849b 0x1aac3b380e302a6 0x1b7434580f5119a 0x47c26d823f0dae) (w 0x54e45783710f56 0x2e2c13e8ba100b5 0x170400983251162 0x212411b88b514fa)) (q (w 0x304457837102a6 0x83c2db821903b2 0x160c2c385ad0b66 0x228c20584070afa) (w 0x142c1ec824d10f6 0x227426584cd10ca 0x4d420a40138996 0x72a02dcb8902e2))) (q (q (w 0xc8c19083950bde 0x23340e786bd022a 0x3dc20a413591e2 0x4e40b8816d157e) (w 0x25040e98a8c82a7 0x2444141cb8b66 0x5ba128c889046f 0x16bc51d86ed0fd6)) (q (w 0xdc431086230c0a 0x15f40ec81a282df 0x94e01c821a8347 0x16a0c9c3df0325) (w 0x11ec560405b971e 0x14402a8ace84af 0x1560e7823a80a3 0xc8c19084350441)))) (q (q (q (w 0x70e0e1827e8443 0x1eec1d482e10646 0xb8c0f384148477 0x105212cc921123e) (w 0x76c0be817f0152 0x73c1c140a983ae 0x96e0388aa882ff 0x108c20a818b011e)) (q (w 0x42a12ec1f501c2 0xd3c10842218442 0xfd4539425f863a 0x98e0e9858484c3) (w 0x1e420a42698b6a 0x19f4633427580e6 0xec40a289ba84f3 0x31f420242838a9a))) (q (q (w 0xa6014801c8517 0xc14003885d04f1 0x11340b2803a84f3 0x244050803a82cb) (w 0xea050cb79018a 0x284147c46b08d2 0x62c118821e8143 0x84c1ca852f0612)) (q (w 0xa7c214846c843f 0xa4e04780c7088e 0x4e40df80550441 0xa662be8229039e) (w 0x4a60b9812904e9 0x7d4047818b018d 0x1c40a18b94853b 0xafa0a1c3ef0392))))))) (q (q (q (q (q (q (w 0x71c1d980a3037a 0x7fc552429f8b96 0xa9e2d98ae883ff 0x742154c371137d) (w 0x714072862f0196 0xfac06a40cb8986 0x183423d8c091386 0x1dc20a41d18a32)) (q (w 0x10c08942ab80e2 0x1054048825a8087 0x1f32156c02d0076 0x16cc4f242af83b2) (w 0x2b6406e897b0076 0x3762be860d010a 0x1dc045818b0179 0x4f422984150102))) (q (q (w 0xfac0dd81cd0a5e 0x84c1f484bd0b92 0x4f60e48b3080ef 0x7fa0ddc10d1701) (w 0x41c20a41ff820a 0xac61428a44820f 0xade0db81bf0f55 0xc8c14082e10385)) (q (w 0x14bc05441c3863e 0x2a61098089011e 0xaee380868b0ff1 0x150c53581850075) (w 0x18e40e5827f0cd6 0x616109857d04d2 0x1c412d895b043d 0x2441308c191452)))) (q (q (q (w 0x7d4016803b142a 0x21240aa854d03a2 0xb6109860d165a 0xa7c58f869b035d) (w 0x1c6109847b0a9a 0xac40c184ad12f5 0xfbc34d8415092e 0x6140e3859707d2)) (q (w 0x225444e81a30afa 0x5562a984ed08f6 0xe7438086e904f1 0x2264421873d00d6) (w 0x7bc230855d1536 0x228428f8b2d0f4a 0x3cc07181b7007e 0x13044fe80af1676))) (q (q (w 0x13b40aa80090db2 0x1d437f40af8426 0x187203ac1e9069a 0x3ce3808a110d16) (w 0xb4c59e828b0b4d 0x2e5a0aaca3b05aa 0x5444938691019a 0x284435d82bb04ca)) (q (w 0x1cf4033806b0e02 0x308c0f4855d1536 0x19e230836f01da 0x1d428f81471091) (w 0xdbc43288a300ce 0x29ac02b80dc8307 0x84c2be847b0a9a 0xe9c0e7820a80af))))) (q (q (q (q (w 0x19ac03a8849142a 0x15f413480571162 0x3b444e88950346 0x228c2a9849f153a) (w 0x84c3e4836f10ca 0x3e434c841480af 0x60c133407588f6 0x1d43d5821b1542)) (q (w 0xe424b80e3113a 0x1f2427b847b00ae 0x15e10980af09da 0x37610d811304ad) (w 0x374089c1810ced 0x11ec26089fd0072 0x13b405780570012 0x2a74082849680af))) (q (q (w 0x2be23d849f0f56 0x3c0ea80ef0a45 0x7bc1b8839d002a 0x376120874e801f) (w 0x17240c1c2b11129 0x1dc0c141858cb6 0x154c58f869b030a 0x1de2a688e508f6)) (q (w 0x22720c1ca7f06d5 0x50c20a407780ee 0x27cc06182410f12 0x37420a41858a3e) (w 0x2ae458f8a3d07d2 0x38423d8c73030a 0x98a06ec1cf028a 0x28342d688950afa)))) (q (q (q (w 0x84c06e8395074e 0x180c0078849113a 0x2bc0f780771162 0x19b41b888651146) (w 0x22bc27c84f50f92 0x3e02b855309da 0x154c2a6866913fd 0x3c27682130db2)) (q (w 0x2444f400f80ae 0xe540e1839880af 0x4143d240778426 0x14ec11b40af8f86) (w 0x3c27682130db2 0x105401b829281bb 0x6c412d817d0556 0xe2413881f5035e))) (q (q (w 0xde109808f0316 0x10aa0c2c1b70bf9 0x2ea4126841507b2 0x11ec2768895114a) (w 0x3740078889097e 0x7644b680208363 0x8a462584151892 0x10520e1c1cf0afa)) (q (w 0x80c22380a10112 0x24401d40a18556 0x80c5f280a1018e 0xadc0a940a18556) (w 0xadc09c89310296 0x94c24b41398296 0xb8c1038c4a82a7 0x22740e781c30afa)))))) (q (q (q (q (q (w 0x21240a2863b112a 0x4dc3e4836f002a 0x6c43e487ab01da 0x54c1d0401581ba) (w 0x54458847b097e 0x6c4007888909da 0x1a6444e401581ba 0x54263847b02b2)) (q (w 0x54e00780dd1112 0x15c442481df05e1 0x22bc333853b09d2 0x228c276863b02a6) (w 0x5426381b10f92 0x3e00780dd1112 0x3c0a9c8ef1161 0x2eea007c0dd002a))) (q (q (w 0x68c20a4015837a 0x14c429b824e81bb 0x12fc0dd814682b3 0x264c56d414788f6) (w 0x2f7c2318a5e8363 0x28443fb41bb8f12 0xe6c08d81170e02 0x27e434384e10e7a)) (q (w 0xdbc07681ef08c2 0x1eac43288a3001e 0x19f45d18c668387 0x55c21d811700d6) (w 0x11840f784e10576 0x27e439e8a110e02 0x2c9c08d8278822f 0xdb4026411b873a)))) (q (q (q (w 0xad449d83ff060e 0xb443c48bdf0962 0x2844374870108c2 0x27e439a894f0e7a) (w 0x219408b80e701de 0x1c4016404d9146 0x132016c5190e0e 0xc14016851914b2)) (q (w 0x3bc08d88b101c6 0x27e439e87010dd2 0x2194444811703de 0x226a016c00f1146) (w 0xdc43e989e7003a 0x45c077802d115e 0x3c4fc873d0e02 0x22240f788651146))) (q (q (w 0x22243d581c30f92 0xd240668baa805b 0xf0c2708157054a 0x3b41e38083032e) (w 0x2092026c1ef06de 0x152c15681bd1386 0x1464383803714da 0x22ba038c21303ea)) (q (w 0x19f406480711522 0x228c31d82650cd6 0x1cf438081ef10ca 0x22244fc873311a6) (w 0x9243364071801e 0x7d4141816504ba 0x33610983b10a9a 0x10403580711162))))) (q (q (q (q (w 0x6ec2708157022a 0x1aec02687c903de 0x1cf43808a110d16 0x2194444846113f2) (w 0x2272020c00f1146 0xfc070889501ba 0x3344818788807f 0x219424f8145024e)) (q (w 0x99445888491112 0x3bc073803f0cfa 0x1f2442481ef0082 0x284434586bb009a) (w 0x11844fc873d0e02 0x3c45188651112 0x2382016c7ab005a 0x20c1e385590ef6))) (q (q (w 0x28444b586ff0e7a 0xdbc0f786a50d56 0x106109827e807f 0x25a035c2131385) (w 0x84c0cd40718426 0x25e10989548107 0x14ba066c213035d 0x84c1a740dd8426)) (q (w 0x49e1098af68237 0x37a0a2c21302c5 0x84c02440df8426 0x55e109825e8093) (w 0x6aa0b1c2130475 0xb410489c10436 0x21c001834a82cb 0x1afc2cf89950036)))) (q (q (q (w 0x1b4c51c86910d6a 0x22f41df82c30692 0x1be40cb81990f36 0x1f433c87d3128e) (w 0x228c0078165115e 0xdbc3d580ed026e 0x1a6a001c8950f92 0x12fc10481591626)) (q (w 0xc016851308f6 0x104c53488188037 0x6c001802d1382 0x14e438881b08037) (w 0x51c071869b1092 0xdc40078159092e 0xb428784bf08f6 0xc00d88af112a))) (q (q (w 0x20e404280228007 0x1d200dc47b15f6 0x20e40428a950072 0x52c54e847b15f6) (w 0x9d2011c133093e 0x6c011402d81f2 0xbc44578133153a 0xc0a588a3093e)) (q (w 0x1f24001815303d2 0x225200dc89d1112 0xc00d88490532 0x24b4001401b913a) (w 0x9d200dc01b0047 0xe60b8816d01ee 0x540358aed0081 0x62c0d2829280eb)))))))) (q (q (q (q (q (w 0x22400a807500d6 0x21241ce84b080d7 0x1cc03d80550f12 0x15644e8003001e) (w 0x1e22039c4c30005 0x2b0c1ce84b10286 0x15409c816b1092 0x3c458807303e6)) (q (w 0x222444e801b0006 0x65421380d280ab 0x2a414e844708da 0x5aa03ecac30316) (w 0x7cc0a2810100f2 0x6c001805500e6 0x8c0018133113a 0x88200dc4c10007))) (q (q (w 0x13844218115036e 0x38c0288b21022e 0x11ec0f78965029e 0x216c380804d0f86) (w 0x1a2c35d84611422 0x2444c89f90e7a 0xc007855300b2 0xc00487a50036)) (q (w 0x6c48a80028047 0x744f340238046 0xdc43e980ef0d0e 0x210c44f81ef022e) (w 0x17f40db80071132 0xc00d800f0012 0x2444740238046 0x244c01483be809b)))) (q (q (q (w 0x1cf439987010cf2 0xa61b887d30abe 0xc00480230f49 0x245a188828047) (w 0x146001801b0046 0x6c401a814d17f5 0xb443018239073a 0x11ec00488a106e2)) (q (w 0x220c1448842806b 0x1e9414b8009006a 0x2c2c12840358012 0x6c0118051006a) (w 0xa007c003001e 0xd32001c00f046a 0x92c04e400f86de 0xe9453e401b8422))) (q (q (w 0x166c5c585d3057a 0x2f9a011c05d116a 0xd62bb85711186 0x1d3c07e817d0a21) (w 0x17c44e40518142 0x156001887b115e 0x784076815511ed 0x24ac132405986e2)) (q (w 0x1bb427e81e100b2 0x8e2f3802280b3 0x43c5f280170a06 0x31e4380893b0f12) (w 0x1adc3e4876703ee 0x16420c841f09f6 0x147c26b85271112 0x180c27688a310ca))))) (q (q (q (w 0x22c41b8861b0cce 0x99200bc00310f6 0x16423081ef1252 0x2e405f40598dda) (w 0x2f94155896f0176 0x24ec45f8789072a 0x38463c870111e2 0x1d9c3ad8be703ee)) (q (w 0x13ec35b88890f92 0x13b420c841f09ea 0x18cc42483710c06 0x1d3a02ec00310f6) (w 0x219c01a83ed0026 0x73c2be81a30706 0x7dc30d8667112a 0x22c4319884901c2))) (q (q (w 0x23d4019821c806b 0x105411683df0b12 0xd43e440338d36 0x135427784f31112) (w 0x219400b805d00b2 0xc43d84ed1146 0x186c333889d0f56 0xd5a00bc8b100aa)) (q (w 0x12ac25280470bc6 0x21941f28459087e 0x271c50c800310f6 0x1db43b7877111a6) (w 0x170c296827d1546 0x1541b88603002e 0x22c43d588a310ca 0xbc00310f6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8744788131264694026292),(1,1761333),(2,1139547055435473041),(3,1491011),(4,2040039),(6,16711622708),(7,11806488217656794456093),(8,633902378470203583528598470709),(9,125909182652621),(10,788217905451991176),(11,1144050654995259445),(12,127008962437172),(13,8486331036305200627876),(14,3910993500642472140804),(16,96768164659336),(17,76776050851507528865030304),(18,11363464594521126412293),(19,126032730542822310992363525),(20,309517049934647581847438401568),(21,9408771827179080302737),(22,10268876937),(23,74959304431815865608011825),(24,1121500773101895732),(25,5111734264970639747281853537632309),(27,9335061428571454283921),(28,7969822190145430036630),(29,14631420108),(31,5699671567436211178224427930460185),(32,12483674284),(33,549702807027626357215965798453),(34,9408979025202163204149),(36,1148557009912316124),(38,2040036),(39,12013690932),(40,74961702832838158406885521),(41,855785096552194183),(42,136349643407413),(43,16913473660),(45,7969822202790015082632),(47,1139537709519003701),(48,4612122919274396745760),(49,10330320810210796642311),(51,2576128492272010100310053530869785),(52,125906699345972),(53,626465365627966088434886443141),(54,3579078225696647258134),(55,1585320401322614801),(56,8006774240481167679622),(58,626449649592311098255615295624),(59,122108297007137875464896575),(60,10268778629),(61,10268844169),(62,190836675186307981229779366290361209145351007835832373),(63,423386195876323335),(64,15034097808),(65,139100905914420),(66,16980353230),(70,8191286718313780134033),(74,139103120875677),(75,76472675441738631404036244),(76,47152793000966896681934901),(83,68009715093587312283549831),(84,77077212075463599038013581),(85,124826276785102180816461828),(87,126453836644376),(88,18135842874288826065534996),(89,9372085536496061964341),(90,10537312308),(96,15369281588),(97,53332622671889),(101,9482765982802283536436),(102,9335043388883103547537),(103,828760198978109492),(104,1031448569280774196),(106,990895282651799686),(107,614085361879020636341609308292),(108,4611965271844411719712),(109,12416639028),(110,17114325164),(111,123707407442073),(112,12282208403),(114,10268876852),(117,14942159957622517809158),(121,15975704617827302613017),(122,623989789994527079329942306869),(125,846774597487591476),(127,10000425012),(129,9334881253798960111668),(131,84122639941766),(132,846777896022474804),(133,101166211170440),(136,12282388532),(137,2039961),(141,12819341489),(146,1365185175439756402694),(147,1139548160517324957),(148,7969822190145161584788),(149,123155772538913),(150,972895730300821651),(151,16711352344),(154,124830114099735461374967895),(155,136349912072225),(157,16711385116),(158,127008761372807),(159,12550823988),(164,62870636653085369849487502),(171,6973698022810907361444),(173,77078319285472674971369662),(174,1148544913606688943),(175,139104932864153),(177,1148519072331563158),(179,4686035978764199305236),(183,4237311746518416007382332753117949216875184132),(186,1135011022429847605),(187,139100905775156),(188,139100905906228),(191,127008962560183),(192,16711622809),(193,63144577091446387988665151586450948102),(194,16711876791),(197,11879686289),(201,1031442522436575284),(206,1022418281489924148),(207,1139529467074682932),(208,77380587498732847335899188),(209,15504023685),(210,11611185285),(211,9408956493459661381822),(212,1013430876531531828),(217,1153058408234164276),(219,16711622839),(220,828762947757178932),(222,11879702673),(223,12416639129),(224,1540282755446136839),(226,120960708714548),(227,15503581351),(228,15503515783),(231,15503646887),(233,15369347237),(236,15369281669),(238,139100570230836),(243,12282290311),(255,8117490733720444018833),(258,1139536614974136372),(262,1139494274447351832),(263,16913375373),(264,101166882275492),(266,125906430500916),(267,562982392705581078),(270,623988277066311086771828523061),(273,1031445275443667077),(274,7564011834922329342097),(275,125909249589300),(277,1031425481684066356),(279,138548733771828),(281,950360687451996212),(283,16711942240),(286,936843840987472005),(287,74959156884873872740360214),(289,8449586170244556423220),(290,103365100068916),(291,14832746653),(296,1835104),(298,8449491592452016078900),(300,1148519072331382916),(301,792721505079361671),(306,14906410433264178602016),(309,314470017652382996545465950230),(310,1387177408398270484),(311,16711860310),(313,1753174),(314,10268852361),(315,123708212748441),(317,9445746397715199426717),(322,125908712800453),(323,16980410593),(325,32039854985043497655418929),(327,123709689569425),(330,8264934064328472141959),(331,138555176222816),(333,9298199470572786131108),(336,7674566190327542120583),(337,7969822188495894118536),(339,9408979014206778736845),(340,4612235508163019161636),(341,9799082121),(343,1031410636062523525),(348,999920074092650643),(373,138555177050236),(376,38388006936194704312893469),(388,1396149973036736550),(408,9408879933364500881543),(409,12416393268),(419,563003285104361501),(448,4685909891718528278550),(456,138551150108828),(463,124830113842983000930181145),(483,1441205211233746973),(488,4649056922773817311281),(505,1540282755446136851),(507,589328980125787105439928926342),(512,1576329145255452749),(513,139102717714579),(514,15053020595190753755202),(522,9798992004),(547,7637744768020833730696),(555,436896997912608790),(571,4612122917624860639254),(621,1387141674270367780),(624,29319845686869884097708052),(626,8302034751047790207121),(639,307041169708493860410606764060),(653,77078355976275195363303572),(665,1148554259522642124),(685,14093884498192760496183),(698,9445746397715736666272),(701,1013423726082072711),(709,8449383495065305981060),(719,160531650748429),(720,2287666498711490576404),(722,18135916674775919785852948),(733,138554371768492),(734,232759023736076107084845989908),(735,138554371571884),(749,2213825479221123923976),(765,1148554809278136473),(792,232759023736076107085114449942),(793,4686035996358532849689),(800,26296350433634148407255060),(803,140203706269883),(811,1153061709319626942),(825,14499438108649850052614),(826,1153060607324987597),(828,15385147558008749203476),(829,986391683225854100),(830,1823994134176776196),(834,16711606425),(836,67707446749699107198189704),(837,3547445),(841,3481873),(844,8523368657784918974599),(845,10537312390),(851,13023964316573926596628),(853,3514649),(858,3318043),(860,17181909145),(861,3547421),(863,3252517),(870,762591013689665897835383635974),(872,311992929976338370547801489474),(884,3547447),(886,14942340130748496445506),(888,38085074311363111413989420),(896,3547457),(897,3318111),(900,2213825479221123923988),(911,1035913686403522593),(935,136354073264332),(938,3449113),(948,990895282853224595),(957,1585320400316006429),(969,269902968640626434001976442908),(973,175930249289745),(980,84628386433217747979804692),(984,14906410421716219519008),(985,76473782489586229948162196),(1001,68725651120160),(1005,138003474841748),(1011,9408979015306290380975),(1016,1153045214363582624),(1021,1540282755445891091),(1023,11438305414230294315014),(1053,1153061709319749822),(1059,193520556818524),(1063,136903694672025),(1071,84628017354219986402648089),(1072,15089733919008555704326),(1075,136349240836228),(1077,9408960997608910422173),(1091,15089828501747556081668),(1101,11806479210458009477145),(1106,1031445275443699845),(1110,8117414155484079988869),(1115,9335178537559155777589),(1126,3383639),(1127,3383607),(1128,18740379584583234373206036),(1129,3416445),(1130,3121505),(1131,130857387319462),(1137,136354543149262),(1138,17114554525),(1140,138003475005588),(1142,139104865722574),(1151,1040435979809603719),(1156,3121473),(1157,1148557009912299708),(1160,38387453493361538668937248),(1165,9445746394416664543327),(1167,1148519072331514006),(1169,9445746396616225054880),(1170,3514721),(1171,1002816059063645395572853194758),(1172,1445708813008764960),(1180,140204712927420),(1181,175925887180817),(1184,1139536614974398628),(1191,3449161),(1196,1148518522240155798),(1203,127008760733831),(1205,3416373),(1211,1013396238090027144),(1214,9445881507353825247385),(1221,38388006895683748143300637),(1227,14020097521897922011165),(1229,2213848007116409012244),(1233,3121463),(1237,8681133780854952417782216540815389),(1239,37783433305410893599178784),(1242,1711437685778513980),(1244,1031448024223162516),(1250,1139534415280095380),(1267,37782510945671615986565152),(1268,37782916796576829731733536),(1271,3579091739246321958944),(1274,2287666510258040471572),(1275,193520556802080),(1276,193520556802073),(1283,11843201538727830822919),(1288,3547417),(1295,175933739204640),(1296,8191210155471317213326),(1298,193520556818449),(1299,1787965337157812228),(1308,1783483730447679532),(1309,14610298737421724516418),(1310,137453853434013),(1318,67404108418090684514402440),(1323,1013423728363749521),(1325,34086538362897),(1332,125358352932996),(1340,2287612455515962130452),(1342,117661570228358),(1345,226505905651744),(1346,1261025489527685125),(1347,1261037034869563397),(1348,16980582625),(1367,1117012568382750917),(1374,38388006895683748747452445),(1378,972878684850626695),(1381,129757876101284),(1386,563003284903133216),(1388,1126026915805282482),(1411,2287666511357552099350),(1412,4611965271844411670550),(1426,9445881507354093748381),(1431,120960775782547),(1436,1153061706366836926),(1438,1787965337627672585),(1439,11437553330685045284889),(1440,138554371571901),(1446,1441220604396478496),(1451,8744747577974843482260),(1462,16040902799),(1465,119687567288493311217205314),(1482,7305658333200229924999),(1485,7969822190145161576595),(1489,1819512527802261548),(1498,88520953921552),(1512,8302007711856162185364),(1521,136349710737540),(1522,1117016417277452433),(1523,136354543165644),(1524,140204377366732),(1529,127008760971375),(1531,9482765990501683798180),(1553,32987026718737),(1560,53332622688273),(1564,1148557009844887648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2637238 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x9ec14780231479 0x199c0e780f30f92 0x1ba459f88490c36 0x24944fc888903fa) (w 0x1c0449d87890eca 0x21ec1b889b50ece 0x2252011c8b10006 0x2f9447185770026)) (q (w 0x8c29a853f17ce 0x22240fe861b0cce 0x1e243b2892513f2 0x26d43b387011276) (w 0x5c44e88b106e2 0x26e200bc7ab00aa 0x2cf42ed40238026 0x2b5422b828b1476))) (q (q (w 0x1694073811f03de 0x22bc1b8821708ee 0x7bc451886500be 0x21ec3d58849023e) (w 0x1a6a01ac89d0006 0x19642f588e911fe 0x16f2023c51f0762 0x1fc22b840510c2)) (q (w 0xb3c0c186f080ab 0xf0c4ac82a5058a 0x1c0434588d31136 0x1cf439981150232) (w 0x11c03f855d00aa 0x13bc27c87c9039e 0x18ec451886509da 0x1184182800310f6)))) (q (q (q (w 0x11e0f7837115aa 0x225410c85ad1595 0x118402389e713d2 0xd40f7801709a6) (w 0x22bc1b885530cda 0x1eac001887b00be 0xdbc3184035913a 0x1f4c00e404783de)) (q (w 0x1b4430284d70552 0x2254011874f0872 0xb4444488a310ca 0x19cc50387b0803b) (w 0x7202cc72b0e06 0x3bc0718b090802 0xb4408f80b100b2 0xc43d884906e2))) (q (q (w 0x1ffa00ec8651146 0x1b1c3d886f7119e 0x39c00e807f0cfa 0x228c43280b101de) (w 0x21ec424811f05a2 0x10da00ec3710006 0x62c07a85bb0926 0x1d3c048801300a2)) (q (w 0x522009c28f0a1e 0xfb406a8175051a 0x1724052864708a6 0x1e2414784e50026) (w 0x227431d801d03d6 0x222428781f70a82 0x5c11f88af11ca 0x17c457811f006a))))) (q (q (q (q (w 0x21ec42487ab113a 0xd461c40138006 0xf4200ec0170026 0x2c42d0870905a6) (w 0xcc198874e80a3 0x8e287857d0046 0x3840fb88e5112a 0x14407180ed0f92)) (q (w 0xc14444863b1146 0x10a028c8af06e2 0xcc0118141013e 0x15041d8801d0afa) (w 0xd4444850f03be 0x4dc472801301c2 0x1eac0f58789002e 0x1eac00b8051112a))) (q (q (w 0x227400e8013006a 0x27c53e817e8067 0x1e240fe8a5703b6 0xdc400187ab1846) (w 0x4c1d8801d115e 0xd444480170a82 0x7dc47280228087 0x38c07687c901c2)) (q (w 0x222400b87ab0086 0x225400e8013006a 0x4e44e8033022a 0x187a00bc1ed00c5) (w 0x7630189b50f26 0x13e44cb88d5108d 0xce08281688047 0xd62d985b50135)))) (q (q (q (w 0x10e15c88ad01ad 0x3a028c24703fd 0x1052007c1e91252 0x11042218b950572) (w 0x6f40e380c50d12 0x28c0fc807b00d6 0x1f2428c8105019a 0x227408a8789001e)) (q (w 0x4c23083811862 0x22bc458839d0a4e 0x1662a9800310f6 0x9b417681230249) (w 0x2af43ba868b0702 0xe7402c83710ab6 0x149c009814b05a2 0x166001887b1162))) (q (q (w 0x1cc402ec1bf0269 0x118429381e90aba 0x1ec098803280bf 0x1cc45128789176a) (w 0x227429381bf00ba 0x227402f87c910f6 0x16442488b10026 0x41a019c00310f6)) (q (w 0xb1c4cd405981f2 0x2124168836f03d2 0x2dc0328a2680bb 0x1bc3bd819116e6) (w 0x1bf437f8693124a 0x1741e180e901e2 0x21ec4518865058e 0x118c1b781e90006)))))) (q (q (q (q (q (w 0x76c0c580dc80bb 0x17e0fc809f052a 0x18e44e81a31129 0x111c01e83db08d9) (w 0x62c11e808b034a 0x62c04980c680cb 0x1043a7828514d2 0x28c0c381890936)) (q (w 0x2340ed81d711da 0x1ae23f807b03f2 0xf5c078802507fd 0x13b45b9849b144e) (w 0x253c492855f0ef6 0x1be437d86ff12d6 0x2c1c1df81230946 0x32423f806b072a))) (q (q (w 0x17c02c806310ce 0xcc451886508c2 0xdbc0f4818d0aa6 0x4c002851f05a2) (w 0x21ec424805d0f12 0x118401440258006 0x82014c4f903d2 0xa4457405d8462)) (q (w 0x9642488a3004a 0x167c0bd84f10331 0x3c401386bf05e6 0xe5c162867d1472) (w 0xfcc0e086b50736 0x23343d883c70786 0x1cc4380868b0d76 0x11842ae873d0e66)))) (q (q (q (w 0x2194012836f03d2 0xc43d88491146 0x247c0e7889c804b 0x94013c131037e) (w 0xaa012c0130066 0x10643c4874f000a 0x1ec41e186ed058e 0xae0f988a310ca)) (q (w 0x13fc20c81a70e9d 0x219437f89250abe 0x147c23085531146 0xfda02fc5250a42) (w 0x2c0d180ad0b9e 0xd43a78081012e 0x1ecc28d804316ae 0xac1b188b7036a))) (q (q (w 0x14840f9855300be 0x25428c861b0a4a 0xcc306887b0a3e 0x943e48003020a) (w 0x2d5c093400b8026 0x41400580dd0766 0x7cc01985190c1a 0x2e00980250f92)) (q (w 0x1d3c24d83d91129 0x17a44728105048e 0x196c44e815b0b92 0x943e480330026) (w 0xae2a9866d0a3e 0x12c090896b0d99 0x36458482810df2 0xac1ca80dd169a))))) (q (q (q (q (w 0x219400588af06e2 0x21ec42482d10066 0x2a403a400b8006 0x14640028037020a) (w 0x102002c07b03e6 0x2f8c0328089002a 0x1ec0f98a2103b6 0xf6c20a4015820a)) (q (w 0x1d3c0ad82b90fb6 0x27c0528b6d048e 0x196c4728105002a 0x1f2400ac0050cda) (w 0x4c2a98033004a 0x2f40e6807c8057 0x374047818b04b6 0x1ec002802b0087))) (q (q (w 0x147c00581f10f12 0x1f240f980330aa6 0xd2005c013004a 0x6d43d9867d003e) (w 0xd8c1b688b71746 0x21943c480c31862 0x7041f981f31146 0xcc306851910f6)) (q (w 0x943e48003020a 0x24403a401f8026 0x1401b802b97d2 0x1464082801f00f6) (w 0x21240f980330aa6 0x2c00980250f92 0x136c07587b0803f 0x7c457837104da)))) (q (q (q (w 0x1a2c46683f30382 0x157439e87310e02 0xc43d88a310ca 0x2e005884908c2) (w 0x1401b81050055 0x1603d81f30a32 0x2c0f880150f11 0x154c01980250f92)) (q (w 0x1ec0f980430026 0x2c0f88789000a 0x154c01980250f92 0xa3452640158026) (w 0x145c02881ad043a 0x153c04881f3020a 0x1ec002801517d2 0x4c00581f10f12))) (q (q (w 0x943e485530066 0x160198013004e 0x2e562805902e5 0xdc41e1890902dd) (w 0x19d45f2846e802b 0x7e28685771246 0x1e2404c828f1235 0xbc40b381e5031e)) (q (w 0x228c3f8801f115e 0x13341ce87c903f6 0x9600980051112 0x21ec01280b30ccd) (w 0x212445880050006 0x1f4c0788014804b 0x794163839513ea 0x22bc3c484391672))))))) (q (q (q (q (q (q (w 0x7c5f2874f09da 0x1fc42ba857112fa 0xdbc16888a310ca 0x21ec266854103f6) (w 0x4c00288890006 0x62c0e9805c803f 0x76c1ca80dd0612 0x1be43cd8789013e)) (q (w 0x9b436b896b119e 0x21240b580e300b2 0x7ec2a08661115e 0x2224266822317c6) (w 0x2cba013c013000a 0x1334013827502c2 0xae00980051112 0x126410785ed0b05))) (q (q (w 0x2f8c1ef81d9007a 0x3c433c403382d6 0x1e6c3e986f9002a 0x1ec3c481e5058e) (w 0x10e42bd80590066 0x219401584ed11c6 0x13340fd836f1146 0x1984457801310f6)) (q (w 0x212400187c9003e 0x560028889004a 0x9c5f18b9b04e9 0x222426681fb0446) (w 0x2f8a013c013000a 0x164019816d00f2 0x5401388e30af6 0x133400f8661112a)))) (q (q (q (w 0x4c42487c903f6 0x5601280051112 0x1fc42bb8923155d 0x9d45f18976803f) (w 0x199c1438403114a 0x143c2668201003e 0x14444801504ee 0xcc44a401f8026)) (q (w 0x150433082b904ea 0x143c2668201164a 0x4c08280051112 0x16a00ac015003e) (w 0x6fc0fd8bd1005a 0x144448015099a 0x79417840058026 0xdec27c89ae8027))) (q (q (w 0x21fc01187bc802b 0x27bc4938076803f 0x19c0db84f7007e 0xdbc004885b1132) (w 0x11c08e8119022a 0x8e00487a50a4e 0x243e1898b1141 0x118400a4025800a)) (q (w 0x7c29386030f7a 0x227a00ac87f10fa 0x140048527004a 0x564508003002a) (w 0x284442f80231085 0x1184106855d0e7a 0xc13785270012 0x243e1871f000a))))) (q (q (q (q (w 0x1400488a1000a 0x8e11b8004803f 0x140048015003e 0x8dc00280090e3e) (w 0x1a144214015800a 0x140048461001e 0x228400182730a4e 0x94400280090f86)) (q (w 0xe54022400f802a 0x47c4688015911e 0x210c004820d01da 0xc002826f0012) (w 0x4432b8084803f 0x1432f80090762 0x460f4800f003e 0x4400fc13b0009))) (q (q (w 0x3c32f86b88023 0x3e12880050022 0x461bd84f90d4d 0x227a012c00304e5) (w 0x1400488990052 0x604267800a804f 0x3c013400b80f6 0x9e00280091086)) (q (w 0x3b427c801113ed 0x7a400487a5113e 0x9c342800f000a 0x1400487c3000a) (w 0x1904421400f8046 0xdbc0028009004a 0x612008c1e101da 0x3c00880050996)))) (q (q (q (w 0x240af87a48023 0x8e2a98005052e 0x17ec3c280131141 0x210c0c081fb0016) (w 0x8c00488990f4a 0x2e008800f000a 0x243d284d1109d 0x44007800b000a)) (q (w 0x2a1c33e400b803e 0x284446682650ff6 0x157439e87310e02 0x11840f7852700fe) (w 0x1c0400a83be801f 0xd8c28f855d0e7a 0x3c450890b0092 0x2444c885b08c2))) (q (q (w 0x9d4151401183de 0x2bc0c084cf0806 0x227c28c80110f4a 0x2c0c680091106) (w 0xe001800504de 0x6040f981290071 0xc54482ea8023 0x4340324003800a)) (q (w 0x1ec450388608027 0x5a00ac3710c82 0x218437d88870eaa 0x5e611893b01de) (w 0x7e12c81410829 0xaac00f82af111d 0x6dc07080170f0a 0x1bb420280151086)))))) (q (q (q (q (q (w 0x216c44c88a115aa 0xdc400580050012 0x149429081ef0006 0x4a00ac0250a4e) (w 0x58c12c81f50556 0x228442181b701c2 0x1540078115023e 0x2442d88990f0a)) (q (w 0x2b54012800b000a 0x7bc00a80610186 0x24441800306e2 0x133c008400f800a) (w 0x63400487a5015e 0x3e005800f000a 0x14b459f89a30039 0x21ac45086330a56))) (q (q (w 0x154c0c680091132 0x143c182800706e2 0x2c00780250996 0x210a001c003000a) (w 0xc2658009030a 0x37a001c005001e 0x2400187a50302 0xe007800b000a)) (q (w 0x1633d82250075 0x1a641f4812d0829 0x6cc19980ca800f 0x1c44e400b8006) (w 0x11ec0e280850326 0x8bc001800b0986 0x71c46b40078006 0xe74488889d0b82)))) (q (q (q (w 0x20ea005c4610a4e 0x30406e8be917ee 0x2c458800302f2 0x40c3e4808303d2) (w 0x2e00183330182 0x2c444850d0351 0x6744a081131092 0x6e411980cf0212)) (q (w 0xc07280c10666 0xc117800704e6 0x7244b38020800f 0x9143148ad88017) (w 0x342007c003009e 0x15f4565800f027a 0x67c2f880fa801f 0x4600180b502ee))) (q (q (w 0x4e001800d0bf9 0x5e45780158982 0x11ec00780151139 0x3e00180170182) (w 0x64424839f1505 0xc29381ef113a 0x25c15580a6802f 0x443b48071000a)) (q (w 0xc0fe850d02ee 0x27142b682a0800b 0x68400082ab10ce 0x7f428680c1048a) (w 0x71c5f940018006 0x41b1808304d6 0x2b2c00287c90b16 0x6442481a30182))))) (q (q (q (q (w 0xc2be8205044e 0x219c04f802e8003 0x2d407f8a790b16 0x68c060800101c6) (w 0x1e240fe857d040a 0x64424839d14b6 0x2d400240018006 0x296c3c48001026e)) (q (w 0x89c102811f073a 0x22742be80191092 0x1c3d580171112 0x304457800f10f6) (w 0x13dc4d540018006 0x47c3d484e10d56 0x4fc07d400583de 0x38c0ae80830082))) (q (q (w 0x115c036800517d2 0x25044248205023e 0x118444e857d0032 0x7bc26980110f92) (w 0x1eac43288a30aa6 0x22bc007887b000e 0xc00088b10182 0x14cc3f3889c800b)) (q (w 0x143449c82a70106 0x445880051112 0x15c000c003115e 0x4003812e800b) (w 0x20c1598156800f 0x30408880690062 0x2aa008c003001a 0x1cf43988a11150a)))) (q (q (q (w 0x210c08f84610aba 0x220c29387c303c6 0x340ee82150022 0x3c13780070012) (w 0xc00280011512 0xc00685f8800f 0x1400388a10cbe 0xa6a000c0010012)) (q (w 0xc06080010c36 0x13c07f80ce800b 0xa440058866800f 0x89c21785bf048a) (w 0x15f456581a3000a 0x304000861b113a 0xc00340058006 0x42c08d8052800f))) (q (q (w 0xc0f380db0422 0x1a4003822b082a 0xc08880c101b6 0x2e00a8004800f) (w 0x3e2c283d91681 0x3a008c0130009 0x430d8255033a 0xb0400d400f8006)) (q (w 0x21d2009c391068e 0x2e00280090016 0x118405a80130f1d 0x430d8251001e) (w 0x30412181130012 0x1400884cb001a 0x2d400740138006 0x3406081130256)))))))) (q (q (w 0x287a00ac003000a 0xe44355801b0dfe 0x3c07180b502a2 0x24000861b023e) (w 0x5400983630016 0x4406082430996 0x210c0018005001a 0x600380050012)) (w 0x40264003912a 0x6 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h36 h44 h52 h56 h58 h59 h64 h79 h100 h106 h120 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u56 (R u52 (R u36 Z2653 36) 52) 56)
  have u50 := (R u56 (R u52 (R u36 Z2659 36) 52) 56)
  have u60 := (R u56 (R u52 (R u36 Z2664 36) 52) 56)
  have u20 := (R u56 (R u52 (R u36 Z2666 36) 52) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2637238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4014,(R u1 Z3 1),(R u1 Z3 1)⟩,Z816,(R u37 Z1873 37),Z3105⟩,⟨⟨(R Z193 u100 100),(R Z4133 u50 50),(R Z193 u100 100),(R Z193 u100 100)⟩,Z1076,(R u121 Z2102 121),Z3327⟩,⟨Z496,(R Z1339 u122 122),(R u106 Z2356 106),Z3619⟩,⟨(R u79 Z648 79),Z1536,Z2586,Z3908⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4034,(R u1 Z36 1),(R u1 Z36 1)⟩,Z922,(R u37 Z1915 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z333,(R Z4153 u51 51),Z333,Z333⟩,Z1129,Z2183,Z3427⟩,⟨Z528,(R Z1391 u123 123),Z2383,Z3721⟩,⟨Z703,Z1566,(R u37 (R u21 Z2719 21) 37),Z3931⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4057 u50 50),(R u1 Z90 1),(R u1 Z90 1)⟩,Z972,(R u101 Z1985 101),(R (R Z3234 u59 59) u64 64)⟩,⟨Z402,Z1182,(R u106 Z2252 106),Z3495⟩,⟨(R u79 Z555 79),(R Z1446 u96 96),(R u79 Z2418 79),Z3823⟩,⟨(R u79 Z760 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2806,(R Z3953 u50 50)⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,(R Z1040 u116 116),(R u56 (R u36 Z2028 36) 56),Z3293⟩,⟨Z455,(R u121 Z1274 121),(R u101 Z2310 101),Z3572⟩,⟨Z605,Z1496,Z2462,Z3876⟩,⟨(R u32 Z789 32),(R Z1761 u100 100),(R u57 Z2925 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4018 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),(R u57 Z3117 57)⟩,⟨⟨Z284,(R Z4138 u60 60),Z284,Z284⟩,(R u21 Z1086 21),(R u106 Z2147 106),Z3337⟩,⟨(R u106 Z501 106),(R (R Z1363 u28 28) u59 59),Z2365,Z3654⟩,⟨(R u79 Z657 79),Z1546,(R Z2592 u122 122),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4041,(R u1 Z43 1),(R u1 Z43 1)⟩,Z927,(R u101 Z1934 101),Z3193⟩,⟨⟨(R u79 Z343 79),Z4159,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),Z3436⟩,⟨(R u79 Z539 79),Z1423,Z2390,Z3746⟩,⟨Z717,Z1592,(R u101 (R u85 Z2745 85) 101),Z3935⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4062 u60 60),(R u1 Z100 1),(R u1 Z100 1)⟩,Z983,(R u101 Z1995 101),Z3241⟩,⟨Z406,Z1214,Z2259,Z3506⟩,⟨Z562,(R u21 Z1461 21),Z2425,Z3830⟩,⟨(R u79 Z765 79),(R u37 (R u1 Z1672 1) 37),Z2849,(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4099,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1049 21),Z2046,(R (R Z3314 u96 96) u120 120)⟩,⟨Z465,Z1288,(R u101 Z2320 101),Z3579⟩,⟨Z612,(R u32 Z1504 32),Z2475,Z3880⟩,⟨(R u32 Z793 32),Z1808,(R u121 Z2940 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4025 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z862 65) 85),(R u101 Z1895 101),(R u121 Z3138 121)⟩,⟨⟨Z288,(R Z4142 u50 50),Z288,Z288⟩,(R u85 Z1106 85),(R u106 Z2156 106),Z3378⟩,⟨(R u106 Z505 106),(R Z1367 u59 59),Z2370,Z3665⟩,⟨Z689,(R Z1550 u96 96),Z2639,Z3920⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4045,(R u65 Z65 65),(R u65 Z65 65)⟩,Z936,(R u101 Z1938 101),(R Z3205 u122 122)⟩,⟨⟨Z353,(R Z4166 u60 60),Z353,Z353⟩,(R u85 Z1159 85),Z2207,Z3443⟩,⟨(R u79 Z544 79),Z1430,Z2409,Z3758⟩,⟨Z721,(R u79 Z1598 79),(R u56 Z2768 56),Z3941⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4084,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1020,(R u101 Z2000 101),Z3252⟩,⟨(R u65 Z434 65),(R u57 Z1239 57),Z2268,Z3522⟩,⟨(R (R Z588 u28 28) u44 44),(R u85 Z1478 85),Z2429,Z3841⟩,⟨(R u79 Z770 79),(R u101 (R u65 Z1698 65) 101),(R Z2855 u120 120),(R Z3982 u20 20)⟩⟩,⟨⟨⟨Z173,Z4124,Z173,Z173⟩,(R u85 Z1060 85),(R (R Z2062 u100 100) u120 120),Z3318⟩,⟨Z476,(R (R Z1312 u28 28) u58 58),Z2333,Z3610⟩,⟨Z616,(R u32 Z1513 32),Z2484,Z3884⟩,⟨(R u32 Z797 32),(R Z1812 u100 100),(R u121 Z2944 121),(R Z4004 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4029 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,Z883,Z1905,Z3155⟩,⟨⟨Z293,(R Z4148 u51 51),Z293,Z293⟩,(R u85 Z1110 85),(R (R u106 Z2167 106) u122 122),Z3417⟩,⟨Z516,Z1375,(R u106 Z2374 106),Z3675⟩,⟨Z697,(R u32 Z1557 32),(R (R Z2645 u116 116) u123 123),Z3924⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4051,(R u65 Z70 65),(R u65 Z70 65)⟩,Z968,Z1958,(R Z3210 u122 122)⟩,⟨Z383,(R u85 Z1169 85),(R Z2220 u123 123),Z3456⟩,⟨Z548,Z1440,Z2414,Z3762⟩,⟨(R u79 Z755 79),(R u32 Z1609 32),Z2799,Z3945⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4088 u50 50),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1036,(R u56 (R u36 Z2017 36) 56),(R Z3260 u123 123)⟩,⟨(R u65 Z443 65),(R u57 Z1251 57),(R u37 Z2291 37),Z3564⟩,⟨Z594,(R u85 Z1487 85),(R (R Z2458 u44 44) u64 64),Z3868⟩,⟨(R u79 Z774 79),(R u106 Z1755 106),(R u56 (R u52 Z2866 52) 56),Z3986⟩⟩,⟨⟨⟨Z181,Z4128,Z181,Z181⟩,(R u85 Z1066 85),(R u57 Z2080 57),Z3322⟩,⟨(R u106 Z489 106),Z1328,Z2345,Z3615⟩,⟨(R (R Z642 u5 5) u15 15),Z1518,Z2488,Z3896⟩,⟨(R u79 Z808 79),(R u36 Z1822 36),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4015,(R u1 Z5 1),(R u1 Z5 1)⟩,Z818,(R u37 Z1875 37),(R u57 Z3106 57)⟩,⟨⟨Z247,(R Z4134 u51 51),Z247,Z247⟩,(R u21 Z1077 21),(R u121 Z2106 121),Z3328⟩,⟨Z497,(R Z1340 u122 122),Z2359,Z3620⟩,⟨Z651,Z1543,(R (R Z2588 u116 116) u122 122),Z3909⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4036,(R u1 Z37 1),(R u1 Z37 1)⟩,Z923,Z1931,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z334 79),(R Z4156 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1130 21),Z2188,Z3432⟩,⟨Z532,(R Z1392 u123 123),Z2385,Z3722⟩,⟨Z707,Z1571,(R u37 (R u21 Z2720 21) 37),(R Z3932 u50 50)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4058 u51 51),(R u1 Z91 1),(R u1 Z91 1)⟩,Z980,(R u101 Z1986 101),(R (R Z3236 u59 59) u64 64)⟩,⟨Z403,(R u56 (R u32 Z1191 32) 56),(R u106 Z2253 106),Z3500⟩,⟨(R u79 Z556 79),Z1447,Z2420,Z3825⟩,⟨(R u79 Z761 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u56 Z2814 56),(R Z3954 u51 51)⟩⟩,⟨⟨⟨Z146,Z4093,Z146,Z146⟩,(R Z1041 u116 116),(R u36 Z2029 36),Z3296⟩,⟨Z459,(R u121 Z1277 121),(R u101 Z2311 101),Z3574⟩,⟨Z606,Z1500,Z2467,Z3877⟩,⟨Z790,Z1765,(R u57 Z2928 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4020 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),(R u57 Z3118 57)⟩,⟨⟨Z285,Z4139,Z285,Z285⟩,(R u85 Z1103 85),(R u106 Z2148 106),Z3339⟩,⟨Z502,(R (R Z1364 u28 28) u59 59),(R u106 Z2366 106),Z3656⟩,⟨(R Z669 u69 69),(R Z1547 u96 96),(R (R Z2593 u116 116) u122 122),Z3916⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4042 u50 50),(R u65 Z62 65),(R u65 Z62 65)⟩,Z929,(R u101 Z1935 101),Z3198⟩,⟨⟨(R u79 Z344 79),Z4160,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1156 85),(R (R Z2195 u44 44) u59 59),Z3437⟩,⟨Z541,Z1424,Z2394,Z3752⟩,⟨Z718,(R u79 Z1595 79),(R u101 (R u85 Z2746 85) 101),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4063,(R u1 Z102 1),(R u1 Z102 1)⟩,Z988,(R u101 Z1996 101),Z3245⟩,⟨(R u1 Z408 1),Z1220,(R u106 Z2261 106),Z3517⟩,⟨Z565,(R u21 Z1467 21),(R u79 Z2426 79),Z3832⟩,⟨(R u79 Z766 79),(R u37 (R u1 Z1677 1) 37),Z2850,Z3959⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4100,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1052 21),Z2052,(R (R Z3315 u96 96) u120 120)⟩,⟨Z470,Z1293,Z2325,Z3589⟩,⟨Z613,Z1507,Z2477,Z3881⟩,⟨(R u32 Z794 32),Z1809,(R u121 Z2941 121),(R Z4001 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4026 u20 20) u50 50),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R u65 Z868 65) 85),(R u101 Z1896 101),(R u121 Z3143 121)⟩,⟨⟨Z289,(R Z4143 u50 50),Z289,Z289⟩,(R u85 Z1107 85),(R u106 Z2158 106),Z3395⟩,⟨Z506,Z1369,Z2371,Z3666⟩,⟨Z690,(R Z1552 u96 96),(R (R Z2641 u116 116) u123 123),Z3921⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4047 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,Z953,(R u101 Z1939 101),(R Z3206 u122 122)⟩,⟨⟨Z372,Z4167,Z372,Z372⟩,(R u85 Z1166 85),Z2214,Z3446⟩,⟨(R u79 Z545 79),Z1434,Z2411,Z3759⟩,⟨Z722,(R u79 Z1599 79),Z2796,Z3942⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4085,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,Z2009,Z3257⟩,⟨(R u65 Z437 65),(R u57 Z1242 57),(R Z2274 u100 100),Z3524⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1481 85),Z2435,Z3854⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1703 65) 101),(R Z2856 u120 120),Z3983⟩⟩,⟨⟨⟨Z175,(R Z4125 u50 50),Z175,Z175⟩,(R u85 Z1062 85),(R (R Z2063 u100 100) u120 120),Z3319⟩,⟨(R Z481 u42 42),(R (R Z1314 u28 28) u58 58),Z2339,Z3612⟩,⟨Z617,(R u32 Z1514 32),Z2485,Z3885⟩,⟨(R u79 Z804 79),(R Z1813 u100 100),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4031 u20 20) u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z906 u20 20) u50 50),(R u37 Z1907 37),Z3158⟩,⟨⟨(R Z296 u69 69),(R Z4149 u51 51),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1111 85),(R (R u106 Z2168 106) u122 122),Z3418⟩,⟨Z520,Z1378,Z2375,Z3684⟩,⟨Z698,(R u32 Z1558 32),(R Z2646 u123 123),Z3926⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4052,(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,(R u37 Z1969 37),Z3211⟩,⟨Z389,(R u85 Z1170 85),(R Z2221 u123 123),Z3458⟩,⟨(R u79 Z550 79),(R Z1441 u96 96),(R u79 Z2415 79),Z3763⟩,⟨(R u79 Z756 79),(R u32 Z1614 32),(R Z2801 u120 120),Z3948⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4089 u51 51),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1037 u116 116),(R u56 Z2019 56),(R Z3262 u123 123)⟩,⟨(R u65 Z446 65),(R u121 Z1265 121),(R u37 Z2296 37),Z3566⟩,⟨Z600,(R u85 Z1488 85),(R Z2459 u64 64),Z3873⟩,⟨(R u79 Z775 79),(R u106 Z1756 106),(R u56 Z2869 56),Z3989⟩⟩,⟨⟨⟨Z184,(R Z4130 u60 60),Z184,Z184⟩,(R u85 Z1068 85),(R u121 (R u106 Z2093 106) 121),Z3323⟩,⟨Z491,(R Z1336 u122 122),Z2349,Z3616⟩,⟨(R (R Z644 u5 5) u15 15),Z1519,(R (R Z2511 u50 50) u51 51),(R Z3900 u20 20)⟩,⟨(R u79 Z810 79),(R u52 (R u36 Z1828 36) 52),(R (R Z3101 u122 122) u123 123),(R Z4011 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4016,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z829 u96 96),(R u37 (R Z1888 u5 5) 37),(R u57 Z3111 57)⟩,⟨⟨(R Z268 u5 5),Z4135,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u21 Z1078 21),(R u121 Z2109 121),Z3331⟩,⟨(R u106 Z498 106),Z1341,(R u106 Z2361 106),Z3652⟩,⟨Z654,Z1544,(R (R Z2589 u116 116) u122 122),(R Z3911 u51 51)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4037,(R u1 Z38 1),(R u1 Z38 1)⟩,Z924,(R u101 Z1932 101),Z3186⟩,⟨⟨(R u79 Z335 79),(R Z4157 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1131 21),(R (R Z2191 u44 44) u59 59),Z3433⟩,⟨(R Z534 u15 15),(R Z1393 u123 123),Z2387,Z3724⟩,⟨Z708,(R Z1579 u15 15),(R u101 (R u85 Z2736 85) 101),(R Z3933 u51 51)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4059,(R u1 Z92 1),(R u1 Z92 1)⟩,Z981,(R u101 Z1987 101),Z3239⟩,⟨Z404,(R u56 (R u32 Z1197 32) 56),Z2255,Z3501⟩,⟨(R u79 Z557 79),(R u21 Z1449 21),(R u79 Z2421 79),Z3826⟩,⟨(R u79 Z762 79),Z1659,(R u56 Z2815 56),Z3955⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4097 u60 60),(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1044 21),(R u56 (R u36 Z2030 36) 56),Z3302⟩,⟨Z460,(R u121 Z1280 121),(R u101 Z2316 101),Z3575⟩,⟨Z607,(R u32 Z1501 32),Z2468,Z3878⟩,⟨(R u32 Z791 32),(R u36 Z1770 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4021 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z847 1) 21),(R u101 Z1892 101),(R u121 Z3132 121)⟩,⟨⟨Z286,Z4140,Z286,Z286⟩,(R u85 Z1104 85),(R u106 Z2152 106),Z3341⟩,⟨(R u106 Z503 106),(R (R Z1365 u28 28) u59 59),(R u106 Z2367 106),Z3661⟩,⟨Z671,(R Z1548 u96 96),Z2633,Z3917⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4043 u51 51),(R u65 Z63 65),(R u65 Z63 65)⟩,Z930,(R u101 Z1936 101),Z3199⟩,⟨⟨(R u79 Z346 79),Z4161,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1157 85),Z2201,Z3439⟩,⟨Z542,Z1428,Z2399,Z3755⟩,⟨Z719,(R u79 Z1596 79),Z2753,Z3938⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4064,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1016,(R u101 Z1997 101),Z3246⟩,⟨(R u1 Z417 1),(R (R Z1230 u96 96) u120 120),(R u106 Z2262 106),Z3519⟩,⟨Z566,Z1470,(R u79 Z2427 79),Z3833⟩,⟨(R u79 Z767 79),(R u37 (R u1 Z1678 1) 37),Z2851,Z3960⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4101,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1053 21),(R (R Z2058 u100 100) u120 120),(R (R Z3316 u96 96) u120 120)⟩,⟨Z471,(R (R Z1310 u28 28) u58 58),Z2329,Z3593⟩,⟨Z614,(R u32 Z1511 32),Z2478,Z3882⟩,⟨Z795,Z1810,(R u121 Z2942 121),(R Z4002 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4027 u20 20) u51 51),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R u65 Z873 65) 85),(R u101 Z1898 101),(R u121 Z3144 121)⟩,⟨⟨Z290,(R (R Z4145 u50 50) u60 60),Z290,Z290⟩,(R u85 Z1108 85),(R (R u106 Z2164 106) u122 122),Z3401⟩,⟨Z512,Z1372,(R u106 Z2372 106),Z3668⟩,⟨Z692,Z1553,(R (R Z2642 u116 116) u123 123),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4048,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z959 u20 20) u51 51),(R u101 Z1941 101),(R Z3207 u122 122)⟩,⟨Z378,(R u85 Z1167 85),(R Z2217 u123 123),Z3447⟩,⟨Z546,Z1435,(R u79 Z2412 79),Z3760⟩,⟨Z723,(R Z1601 u96 96),Z2797,(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1026,Z2011,(R Z3258 u123 123)⟩,⟨(R u65 Z440 65),(R u57 Z1245 57),Z2276,Z3525⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1482 85),Z2439,Z3861⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1704 65) 101),(R u56 Z2862 56),Z3984⟩⟩,⟨⟨⟨Z178,(R Z4126 u51 51),Z178,Z178⟩,(R u85 Z1064 85),Z2064,Z3320⟩,⟨(R Z484 u42 42),Z1316,Z2343,Z3613⟩,⟨Z618,(R u32 Z1515 32),Z2486,Z3886⟩,⟨(R u79 Z805 79),(R Z1814 u100 100),Z3097,Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4032 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z920,(R u37 Z1910 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z298 u69 69),(R (R Z4151 u51 51) u60 60),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1112 85),(R (R u106 Z2169 106) u122 122),Z3420⟩,⟨Z521,(R Z1389 u123 123),Z2379,Z3716⟩,⟨Z700,(R u32 Z1560 32),(R u37 (R u21 Z2710 21) 37),Z3927⟩⟩,⟨⟨⟨Z87,Z4055,Z87,Z87⟩,Z970,(R u37 Z1972 37),(R (R Z3232 u59 59) u64 64)⟩,⟨Z400,(R u85 Z1171 85),(R Z2222 u123 123),Z3488⟩,⟨(R u79 Z551 79),(R Z1442 u96 96),Z2416,Z3764⟩,⟨(R u79 Z757 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2802 u120 120),Z3951⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4090 u51 51),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1038 u116 116),(R u36 Z2022 36),(R Z3263 u123 123)⟩,⟨(R u65 Z449 65),(R u121 Z1268 121),(R u101 Z2304 101),Z3569⟩,⟨Z601,(R u85 Z1490 85),(R (R Z2460 u44 44) u64 64),Z3874⟩,⟨(R u79 Z776 79),Z1757,(R (R u56 Z2883 56) u64 64),Z3990⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4131,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1073 85),(R u121 (R u106 Z2096 106) 121),Z3325⟩,⟨(R u106 Z492 106),(R Z1337 u122 122),(R Z2351 u42 42),Z3617⟩,⟨(R u79 Z645 79),Z1532,(R u121 Z2516 121),Z3901⟩,⟨(R u79 Z812 79),(R u52 (R u36 Z1834 36) 52),(R (R (R Z3102 u116 116) u122 122) u123 123),(R Z4012 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4017 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,Z830,(R u101 Z1889 101),(R u57 Z3112 57)⟩,⟨⟨(R Z270 u5 5),Z4136,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1081 21),(R u106 Z2145 106),Z3333⟩,⟨(R u106 Z500 106),Z1358,(R u106 Z2362 106),Z3653⟩,⟨(R u79 Z656 79),Z1545,(R (R Z2591 u116 116) u122 122),Z3913⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4040,(R u1 Z41 1),(R u1 Z41 1)⟩,Z925,(R u101 Z1933 101),Z3187⟩,⟨⟨Z336,Z4158,Z336,Z336⟩,(R u21 Z1140 21),(R (R Z2193 u44 44) u59 59),Z3434⟩,⟨(R Z538 u15 15),Z1422,Z2388,Z3742⟩,⟨Z713,(R u79 Z1591 79),(R u101 (R u85 Z2742 85) 101),Z3934⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4060,(R u1 Z99 1),(R u1 Z99 1)⟩,Z982,(R u101 Z1988 101),Z3240⟩,⟨Z405,(R u56 (R u32 Z1202 32) 56),Z2256,Z3505⟩,⟨Z558,(R u21 Z1452 21),(R u79 Z2424 79),Z3829⟩,⟨(R u79 Z763 79),(R u37 (R u1 Z1666 1) 37),(R Z2832 u51 51),Z3956⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4098 u60 60),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1048 21),(R u56 Z2031 56),(R (R Z3312 u96 96) u120 120)⟩,⟨Z462,Z1282,(R u101 Z2317 101),Z3578⟩,⟨Z611,(R u32 Z1503 32),Z2469,Z3879⟩,⟨Z792,(R u36 Z1774 36),(R u121 Z2939 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4024 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),(R u121 Z3137 121)⟩,⟨⟨Z287,(R (R Z4141 u50 50) u51 51),Z287,Z287⟩,(R u85 Z1105 85),(R u106 Z2154 106),Z3372⟩,⟨(R u106 Z504 106),(R (R Z1366 u28 28) u59 59),(R u106 Z2368 106),Z3663⟩,⟨Z684,(R Z1549 u96 96),Z2636,Z3918⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4044,(R u65 Z64 65),(R u65 Z64 65)⟩,Z934,(R u101 Z1937 101),Z3200⟩,⟨⟨(R Z349 u69 69),(R Z4165 u60 60),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1158 85),Z2205,Z3441⟩,⟨(R u79 Z543 79),Z1429,(R Z2406 u15 15),Z3756⟩,⟨Z720,Z1597,(R u56 Z2767 56),Z3939⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4083,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1017,(R u101 Z1998 101),Z3251⟩,⟨Z429,Z1235,(R u106 Z2265 106),Z3521⟩,⟨Z567,(R u85 Z1475 85),(R u79 Z2428 79),Z3835⟩,⟨(R u79 Z768 79),(R u101 (R u65 Z1692 65) 101),Z2852,(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z172,Z4102,Z172,Z172⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z2060 u100 100) u120 120),Z3317⟩,⟨Z473,(R (R Z1311 u28 28) u58 58),Z2332,Z3609⟩,⟨Z615,(R u32 Z1512 32),Z2483,Z3883⟩,⟨(R u32 Z796 32),Z1811,(R u121 Z2943 121),(R Z4003 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4028 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z875 65) 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z3150 121)⟩,⟨⟨Z292,(R Z4147 u50 50),Z292,Z292⟩,(R u85 Z1109 85),(R (R u106 Z2166 106) u122 122),Z3412⟩,⟨Z515,Z1373,(R u106 Z2373 106),Z3670⟩,⟨Z694,(R u32 Z1554 32),(R (R Z2644 u116 116) u123 123),Z3923⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4049,(R u65 Z69 65),(R u65 Z69 65)⟩,Z967,Z1957,(R Z3209 u122 122)⟩,⟨Z379,(R u85 Z1168 85),(R Z2219 u123 123),Z3452⟩,⟨Z547,Z1436,Z2413,Z3761⟩,⟨(R u79 Z753 79),(R u32 Z1608 32),Z2798,Z3944⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4087 u50 50),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1029,(R u36 Z2016 36),(R Z3259 u123 123)⟩,⟨(R u65 Z441 65),(R u57 Z1248 57),(R u37 Z2278 37),Z3563⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1484 85),(R (R Z2456 u44 44) u64 64),Z3866⟩,⟨(R u79 Z773 79),Z1712,(R u56 Z2863 56),Z3985⟩⟩,⟨⟨⟨Z179,Z4127,Z179,Z179⟩,(R u85 Z1065 85),(R u57 Z2076 57),Z3321⟩,⟨Z486,Z1317,Z2344,Z3614⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1516 32),Z2487,Z3895⟩,⟨(R u79 Z807 79),(R Z1815 u100 100),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4007⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4033 u20 20),Z35,Z35⟩,Z921,(R u37 Z1913 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z331 79),(R Z4152 u51 51),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1128,Z2170,Z3424⟩,⟨Z522,(R Z1390 u123 123),Z2382,Z3719⟩,⟨Z701,(R u32 Z1562 32),(R u37 (R u21 Z2716 21) 37),Z3930⟩⟩,⟨⟨⟨Z88,Z4056,Z88,Z88⟩,Z971,Z1983,(R (R Z3233 u59 59) u64 64)⟩,⟨Z401,Z1180,(R u106 Z2250 106),Z3491⟩,⟨Z554,(R Z1443 u96 96),(R u79 Z2417 79),Z3769⟩,⟨(R u79 Z759 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R Z2803 u120 120),Z3952⟩⟩,⟨⟨⟨Z139,Z4091,Z139,Z139⟩,(R Z1039 u116 116),(R u56 Z2025 56),Z3291⟩,⟨(R u65 Z450 65),(R u121 Z1271 121),(R u101 Z2307 101),Z3570⟩,⟨Z603,(R u85 Z1493 85),(R (R Z2461 u44 44) u64 64),Z3875⟩,⟨Z777,(R u106 Z1758 106),(R u57 Z2924 57),Z3991⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4132,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 (R u106 Z2100 106) 121),Z3326⟩,⟨(R u106 Z495 106),(R Z1338 u122 122),(R Z2354 u42 42),Z3618⟩,⟨(R u79 Z647 79),Z1533,Z2537,Z3902⟩,⟨Z814,(R (R u36 Z1840 36) u44 44),(R (R Z3104 u116 116) u122 122),Z4013⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
