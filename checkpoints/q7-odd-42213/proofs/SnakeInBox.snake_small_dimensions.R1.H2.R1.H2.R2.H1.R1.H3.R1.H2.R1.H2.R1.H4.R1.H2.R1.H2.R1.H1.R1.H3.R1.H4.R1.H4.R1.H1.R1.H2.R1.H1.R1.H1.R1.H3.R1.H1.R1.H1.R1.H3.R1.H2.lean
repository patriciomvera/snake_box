import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2503408 : Store4 := (node (node (node (node (node (lf 155653) (lf 132504104607919) (lf 68725718605909) (lf 3318163)) (node (lf 7674638247921714299016) (lf 105565801365676) (lf 59380406698052) (lf 3342701)) (node (lf 53330676293657) (lf 14564253893) (lf 69826438291535) (lf 139650862661696)) (node (lf 8560118009301034123428) (lf 15101206733) (lf 16577781943) (lf 8560118009301034123428))) (node (node (lf 1543577607) (lf 3691405331) (lf 1826911) (lf 3326241)) (node (lf 30238247673863) (lf 140200551833775) (lf 56631426072614) (lf 139647641436176)) (node (lf 55528088969221) (lf 1679437) (lf 1144045712428351662) (lf 138553498501216)) (node (lf 7315234853) (lf 14430134419) (lf 68727732019293) (lf 7315234853))) (node (node (lf 22541666164741) (lf 9076653869361651925158) (lf 15101321423) (lf 3350935)) (node (lf 12282159251) (lf 141300197695649) (lf 132506789388457) (lf 1753174)) (node (lf 56628540203047) (lf 6376005711) (lf 9445818464106941382832) (lf 56628540203047)) (node (lf 7449485359) (lf 51682885648454) (lf 69827176546398) (lf 7449485359))) (node (node (lf 1207006482650996740) (lf 12819341499) (lf 53332622934048) (lf 3293521)) (node (lf 972878685320454280) (lf 15369543813) (lf 132507057823949) (lf 105565330604086)) (node (lf 1384489) (lf 16040845519) (lf 2023635) (lf 1384489)) (node (lf 62126769446959) (lf 15101272277) (lf 141304358772929) (lf 62126769446959)))) (node (node (node (lf 73733) (lf 106114751766673) (lf 68725718556749) (lf 3178765)) (node (lf 188435) (lf 12953575611) (lf 130307497681061) (lf 3342703)) (node (lf 1297089473536073752) (lf 972891882010476680) (lf 13503584176538181550126) (lf 131955623329876)) (node (lf 385069) (lf 16175079633) (lf 8389615707) (lf 385069))) (node (node (lf 4764917767) (lf 499763) (lf 69825498701911) (lf 3211559)) (node (lf 47832446984199) (lf 35738221944865) (lf 9076870068535266394278) (lf 105563317338136)) (node (lf 95119098552453) (lf 6241755205) (lf 62129856716849) (lf 139653278580836)) (node (lf 11879686309) (lf 50583239802948) (lf 68727664902236) (lf 11879686309))) (node (node (lf 9740061028098481635332) (lf 9076653868811560468630) (lf 17114587355) (lf 3342661)) (node (lf 14429642887) (lf 9445602264933595480224) (lf 1941613) (lf 1966192)) (node (lf 10847144912193109417990) (lf 5302181903) (lf 1007667) (lf 10847144912193109417990)) (node (lf 11879702695) (lf 9076798002144061571270) (lf 141304358887615) (lf 11879702695))) (node (node (lf 9731956871) (lf 9224227824150620029082) (lf 9445746397716005191888) (lf 3293533)) (node (lf 119859250946194) (lf 56630687948871) (lf 132507057627309) (lf 125356540198966)) (node (lf 26391030841380) (lf 62128917192783) (lf 2056371) (lf 26391030841380)) (node (lf 62125695672361) (lf 6376104027) (lf 141303419248833) (lf 62125695672361)))) (node (node (node (lf 4630814725) (lf 132503030800529) (lf 123709890978005) (lf 3277079)) (node (lf 696339) (lf 140200686117047) (lf 9003056068993060733092) (lf 3342715)) (node (lf 12953329809) (lf 1044953874766004360) (lf 140203907735759) (lf 125358687682646)) (node (lf 1433773) (lf 5839167571) (lf 8255135803) (lf 1433773))) (node (node (lf 11208417415) (lf 1499191) (lf 12913288357932669026382) (lf 3195179)) (node (lf 100615582834835) (lf 4362469408) (lf 9076870067985174806694) (lf 125354526933016)) (node (lf 94569275629700) (lf 6241755149) (lf 508967238280806448) (lf 139654083887216)) (node (lf 12684992677) (lf 1098999269854716114) (lf 68726725247036) (lf 12684992677))) (node (node (lf 84122371432581) (lf 106115288604825) (lf 17114587343) (lf 3162443)) (node (lf 1677910025) (lf 55531042086981) (lf 68727060930637) (lf 105564391079976)) (node (lf 100616656707719) (lf 4058707078566841466894) (lf 67076786634802) (lf 100616656707719)) (node (lf 11745419407) (lf 9076798002144061472918) (lf 9445881521099197104318) (lf 11745419407))) (node (node (lf 11745222791) (lf 8389107771) (lf 9445746396616225063072) (lf 3342687)) (node (lf 14966595735) (lf 15503843527) (lf 1135039063399170220) (lf 139650191573046)) (node (lf 97318121824421) (lf 62128917192721) (lf 9224480056518695862450) (lf 97318121824421)) (node (lf 62125695639569) (lf 4501428942933745877018) (lf 1157563658807279808) (lf 62125695639569)))) (node (node (node (lf 11074117765) (lf 450611) (lf 139103322218709) (lf 3293467)) (node (lf 1243039678253383684) (lf 12819325111) (lf 56631493189671) (lf 100065222246416)) (node (lf 1351717) (lf 181425459019852) (lf 140203773452463) (lf 139652339056726)) (node (lf 1417261) (lf 14430150867) (lf 16980598971) (lf 1417261))) (node (node (lf 1122313) (lf 3691298838) (lf 123710025162959) (lf 3178801)) (node (lf 14429659287) (lf 106115691389105) (lf 16175145191) (lf 1376296)) (node (lf 56628003282983) (lf 15906480325) (lf 9445818464107210014928) (lf 56628003282983)) (node (lf 15906349229) (lf 1761367) (lf 9445872513899808129212) (lf 15906349229))) (node (node (lf 92919001391241) (lf 105565532782744) (lf 53332689952801) (lf 3293515)) (node (lf 972865490711134344) (lf 14295867589) (lf 13429734148748914294828) (lf 126455112319016)) (node (lf 127005875298439) (lf 14027448463) (lf 2007251) (lf 127005875298439)) (node (lf 1450033) (lf 119311441764505) (lf 141304359002337) (lf 1450033))) (node (node (lf 2951623176328392572936) (lf 8389107757) (lf 1876069) (lf 3342691)) (node (lf 999903581216882830) (lf 15503777927) (lf 62129856897103) (lf 125357211287616)) (node (lf 101716705222821) (lf 15101206735) (lf 17114783975) (lf 101716705222821)) (node (lf 106114751783081) (lf 9224371956933029675162) (lf 3227907) (lf 106114751783081))))) (node (node (node (node (lf 141838207991812) (lf 132503030849681) (lf 53332555767885) (lf 3326211)) (node (lf 7674638256168252850316) (lf 138551351550138) (lf 59380406698020) (lf 3211631)) (node (lf 53330676293649) (lf 14564253833) (lf 69826438291503) (lf 117661971955796)) (node (lf 8560118005452542083208) (lf 16174948557) (lf 16577650871) (lf 8560118005452542083208))) (node (node (lf 2617319431) (lf 12550856883) (lf 53332690034775) (lf 3178789)) (node (lf 47830433718279) (lf 17114325175) (lf 60480052314150) (lf 1245208)) (node (lf 6778363941) (lf 5436448837) (lf 1974385) (lf 139653010145376)) (node (lf 4094009357) (lf 1744981) (lf 68727732019261) (lf 4094009357))) (node (node (lf 22541666230281) (lf 9076653869361651925142) (lf 17114603743) (lf 3178821)) (node (lf 14429642899) (lf 7121298999747529801888) (lf 15638241449) (lf 1835104)) (node (lf 56628540137479) (lf 7449747535) (lf 9445818463007429755056) (lf 56628540137479)) (node (lf 3154436111) (lf 51682885648406) (lf 8523825262) (lf 3154436111))) (node (node (lf 1207006484530044932) (lf 12685107355) (lf 53332622835744) (lf 3342673)) (node (lf 155035032051730) (lf 125908377247941) (lf 132507057823917) (lf 116560447045686)) (node (lf 26940786663461) (lf 16040714383) (lf 2023603) (lf 26940786663461)) (node (lf 62125695688721) (lf 123709622493337) (lf 141304224686305) (lf 62125695688721)))) (node (node (node (lf 4630585349) (lf 132504104607917) (lf 12839366271999406669900) (lf 3244301)) (node (lf 10403111059) (lf 140200686117051) (lf 9003074085041039229124) (lf 3252619)) (node (lf 10805780625) (lf 1044949476048404616) (lf 140203907735783) (lf 138552693194836)) (node (lf 483373) (lf 15101206673) (lf 8389615675) (lf 483373))) (node (node (lf 4765048839) (lf 417829) (lf 69825498701903) (lf 3227943)) (node (lf 10256632912558071889926) (lf 4362567728) (lf 8781695141208057757862) (lf 116558433779736)) (node (lf 125905692598437) (lf 7315497029) (lf 62129722499121) (lf 131956831289446)) (node (lf 12685025453) (lf 121510599237843) (lf 68727664902204) (lf 12685025453))) (node (node (lf 92919001325703) (lf 106115288719529) (lf 140202699579599) (lf 3227975)) (node (lf 14429905047) (lf 9445602264933327044768) (lf 68727060930661) (lf 2064508)) (node (lf 100617059377319) (lf 7449862223) (lf 811091) (lf 100617059377319)) (node (lf 12819243183) (lf 8191327264458147414166) (lf 9445881521099734106334) (lf 12819243183))) (node (node (lf 11745239183) (lf 1548349) (lf 8302034753247350751392) (lf 3342685)) (node (lf 10805797015) (lf 56630687883271) (lf 139104127590605) (lf 126456051843126)) (node (lf 22542538801160) (lf 53331750412305) (lf 1859795) (lf 22542538801160)) (node (lf 62126769446957) (lf 6241869907) (lf 1157564759124345024) (lf 62126769446957)))) (node (node (node (lf 9463472261) (lf 132504104607889) (lf 139103322218715) (lf 3293463)) (node (lf 204805) (lf 12953575599) (lf 9003074083391570215076) (lf 83572547584016)) (node (lf 15100813457) (lf 647245) (lf 140203907735727) (lf 126458199326806)) (node (lf 1532077) (lf 6107603027) (lf 13946306041455445753914) (lf 1532077))) (node (node (lf 13355901063) (lf 3691397158) (lf 123710025195735) (lf 3244331)) (node (lf 118207768879251) (lf 35738154827808) (lf 132506789404901) (lf 131951596797976)) (node (lf 125355869642884) (lf 14027432133) (lf 62129789599792) (lf 139654889193596)) (node (lf 11611185293) (lf 1098997070630109380) (lf 9445872513900345131228) (lf 11611185293))) (node (node (lf 92919001325701) (lf 105565532897448) (lf 1843297) (lf 3195211)) (node (lf 2214797321) (lf 55531042021381) (lf 68727060930605) (lf 116559507521576)) (node (lf 127005875314855) (lf 14027448519) (lf 2023669) (lf 127005875314855)) (node (lf 16040452263) (lf 9076798001593970114710) (lf 9445881518900173848766) (lf 16040452263))) (node (node (lf 13892968591) (lf 4362575917) (lf 6913040483) (lf 3162467)) (node (lf 14966841505) (lf 13893165191) (lf 1135037413527748780) (lf 116561118134336)) (node (lf 101716168335525) (lf 12396716473473078771788) (lf 16980549861) (lf 101716168335525)) (node (lf 62126769446929) (lf 14967087323) (lf 3162371) (lf 62126769446929)))) (node (node (node (lf 13221798021) (lf 483379) (lf 139103322218701) (lf 3178785)) (node (lf 1237015) (lf 140200551866551) (lf 61029808136231) (lf 123154966773776)) (node (lf 3020234789) (lf 1695949) (lf 140203773255855) (lf 125359358771296)) (node (lf 3288703013) (lf 14698586323) (lf 17114816731) (lf 3288703013))) (node (node (lf 13745036271623) (lf 101717107957927) (lf 140202833862871) (lf 3244337)) (node (lf 100615582834823) (lf 106115557171377) (lf 132506789404841) (lf 1490998)) (node (lf 30239321546759) (lf 15906611405) (lf 9445818464107210014896) (lf 30239321546759)) (node (lf 15906218125) (lf 52232641470535) (lf 9335178535360133824700) (lf 15906218125))) (node (node (lf 10268844169) (lf 4094124083) (lf 53332555735073) (lf 3342667)) (node (lf 972878685320454294) (lf 15369609413) (lf 13429788193594314162220) (lf 131952670539816)) (node (lf 819750800968704134) (lf 14966972615) (lf 2007219) (lf 819750800968704134)) (node (lf 35737416622121) (lf 15101272279) (lf 141304359002305) (lf 35737416622121))) (node (node (lf 2951695233922430500872) (lf 11658900736126696767532) (lf 59930162520133) (lf 3178861)) (node (lf 1318945) (lf 127008023109831) (lf 62129856897071) (lf 126456722931776)) (node (lf 97318121808009) (lf 16174948559) (lf 17114783959) (lf 97318121808009)) (node (lf 97318524493969) (lf 1810525) (lf 3252619) (lf 97318524493969))))) (node (node (node (node (lf 1106053) (lf 106114751766697) (lf 68725987057749) (lf 3350935)) (node (lf 7674638256168252850312) (lf 138551351550124) (lf 55531914428452) (lf 3244399)) (node (lf 1297071879269580816) (lf 14027366537) (lf 13503521126143398363182) (lf 123159530176596)) (node (lf 8560118009301034123400) (lf 14027432081) (lf 2056315) (lf 8560118009301034123400))) (node (node (lf 4764803079) (lf 12282388627) (lf 69825498701915) (lf 3227941)) (node (lf 47832447000599) (lf 17114325167) (lf 131407143297191) (lf 92369177608216)) (node (lf 6778298373) (lf 6241787981) (lf 62129856946257) (lf 131956697071716)) (node (lf 7315365933) (lf 5704933445) (lf 68727731888189) (lf 7315365933))) (node (node (lf 9739988966106397196292) (lf 9076626847213796245654) (lf 140202699612375) (lf 3227973)) (node (lf 118209782145171) (lf 9445602264933595545776) (lf 16175145129) (lf 1867876)) (node (lf 10846928735012546469894) (lf 6375989319) (lf 1007715) (lf 10846928735012546469894)) (node (lf 7449468967) (lf 47834259308566) (lf 8523825246) (lf 7449468967))) (node (node (lf 112161729912964) (lf 12819325083) (lf 53332488618016) (lf 3178845)) (node (lf 155037179535378) (lf 1026937276964839556) (lf 139104396091597) (lf 117659958689846)) (node (lf 22542605918217) (lf 8781650092566125265038) (lf 2056419) (lf 22542605918217)) (node (lf 35737416605737) (lf 14564368537) (lf 141304224686273) (lf 35737416605737)))) (node (node (node (lf 303109) (lf 132503030833297) (lf 12839492374438441861196) (lf 3211535)) (node (lf 204819) (lf 106115691372719) (lf 9003074085041039229092) (lf 3187075)) (node (lf 12953329817) (lf 1044953874094915720) (lf 132507192058063) (lf 139652204838996)) (node (lf 483375) (lf 16174948497) (lf 8523833435) (lf 483375))) (node (node (lf 10134560903) (lf 499749) (lf 69825364451415) (lf 3309863)) (node (lf 10256777027746147745798) (lf 4362567712) (lf 9076843046387410583718) (lf 117657945423896)) (node (lf 125905424130181) (lf 5167947789) (lf 62129789829200) (lf 138553901154406)) (node (lf 11879686285) (lf 9003002018649834406084) (lf 68727664771132) (lf 11879686285))) (node (node (lf 10268778631) (lf 106115288719513) (lf 14967038159) (lf 3293511)) (node (lf 1253401) (lf 9445602263833815416992) (lf 62129722662989) (lf 2080894)) (node (lf 96218610196615) (lf 6375989263) (lf 811059) (lf 96218610196615)) (node (lf 16040468655) (lf 9076798002144061571222) (lf 9445881521099734106302) (lf 16040468655))) (node (node (lf 13892722831) (lf 4362575931) (lf 9445746397716005191840) (lf 3211615)) (node (lf 10805764239) (lf 1468229558850871302) (lf 139104127590573) (lf 131953610063926)) (node (lf 26391030841352) (lf 62128917192781) (lf 1859763) (lf 26391030841352)) (node (lf 35737416572945) (lf 8255152219) (lf 1157564759124213952) (lf 35737416572945)))) (node (node (node (lf 11074084997) (lf 8855301943827497320616) (lf 139103053766869) (lf 3244315)) (node (lf 696345) (lf 140200686117039) (lf 9003074085041038983332) (lf 1179664)) (node (lf 15101075617) (lf 745549) (lf 132507191861423) (lf 131955757547606)) (node (lf 1532079) (lf 6107619411) (lf 17114833147) (lf 1532079))) (node (node (lf 13356032135) (lf 3691397142) (lf 140202833862875) (lf 3309867)) (node (lf 10268893319) (lf 106115691421873) (lf 15638257893) (lf 138548666662936)) (node (lf 1368103) (lf 14832771277) (lf 62129655382064) (lf 1368103)) (node (lf 15906218149) (lf 1098999269653364932) (lf 9445872513900345131196) (lf 15906218149))) (node (node (lf 10268778629) (lf 105565532897432) (lf 53332690051153) (lf 3244363)) (node (lf 17593863946248) (lf 1459212463857246212) (lf 68726792429645) (lf 117659019165736)) (node (lf 127004935774343) (lf 14966989007) (lf 2056437) (lf 127004935774343)) (node (lf 16040452239) (lf 123709622509781) (lf 9408965512754617893054) (lf 16040452239))) (node (node (lf 927837190414786694) (lf 8389140541) (lf 194620404039779) (lf 3228003)) (node (lf 855771900466610318) (lf 15503909063) (lf 1957999) (lf 117660629778496)) (node (lf 92919941079177) (lf 12396644407632502292496) (lf 16980549845) (lf 92919941079177)) (node (lf 91880723694654925561987088) (lf 16846135515) (lf 3187075) (lf 91880723694654925561987088)))) (node (node (node (lf 882795696314450053) (lf 417811) (lf 139103053717709) (lf 3244321)) (node (lf 30238247673875) (lf 17114325179) (lf 60480052543558) (lf 125353990062096)) (node (lf 2751766533) (lf 1794255) (lf 1080995317645164718) (lf 126458870415456)) (node (lf 4094042157) (lf 14295916691) (lf 17114816699) (lf 4094042157))) (node (node (lf 22541129293831) (lf 100617327796375) (lf 15101321431) (lf 3178813)) (node (lf 118207768879239) (lf 106115557105825) (lf 15638257833) (lf 1572928)) (node (lf 56628540153895) (lf 1695823) (lf 8892402629997261095088) (lf 56628540153895)) (node (lf 1433647) (lf 47834326425623) (lf 9445872510601273245884) (lf 1433647))) (node (node (lf 11342585993) (lf 8254890043) (lf 53332622934096) (lf 3178833)) (node (lf 972878684850667656) (lf 15369674949) (lf 13429788191944442740780) (lf 138549740404776)) (node (lf 1035923583082487942) (lf 16040714439) (lf 2056439) (lf 1035923583082487942)) (node (lf 26941189333009) (lf 123709622509721) (lf 141304358904033) (lf 26941189333009))) (node (node (lf 2951695242168969052172) (lf 139101174472891) (lf 55531981545509) (lf 3244397)) (node (lf 35736342700049) (lf 127008023044231) (lf 69826572574799) (lf 131954281152576)) (node (lf 101716168319113) (lf 14027448465) (lf 17114783927) (lf 101716168319113)) (node (lf 132503030849705) (lf 53332555817045) (lf 3260675) (lf 132503030849705))))) (node (node (node (node (lf 9798992004) (lf 132503030833321) (lf 68725987057741) (lf 3178761)) (node (lf 7674638256168252833928) (lf 106115691405495) (lf 59380406452260) (lf 3285391)) (node (lf 1297089471455625232) (lf 1044953874766020804) (lf 13503584177088541343790) (lf 126458065109076)) (node (lf 8560118009301034107016) (lf 132506252353741) (lf 8523849851) (lf 8560118009301034107016))) (node (node (lf 2617434119) (lf 4094058533) (lf 53332690001999) (lf 3309861)) (node (lf 47832446984211) (lf 1581121) (lf 9076870068535266394310) (lf 100065759117336)) (node (lf 10773348923201055662084) (lf 7315529805) (lf 62129856946225) (lf 138553766936676)) (node (lf 3984766962290204639244) (lf 6241820741) (lf 68726792364093) (lf 3984766962290204639244))) (node (node (lf 9740061023700435124228) (lf 9076653869361651826838) (lf 14967070935) (lf 3293509)) (node (lf 12282159239) (lf 9445602264933595545760) (lf 1080992019110461608) (lf 1884262)) (node (lf 10847144907794660253702) (lf 7449731143) (lf 1007699) (lf 10847144907794660253702)) (node (lf 495422350444249102) (lf 51682885550102) (lf 8523726942) (lf 495422350444249102))) (node (node (lf 1216014783430647814) (lf 16845889723) (lf 141302345474257) (lf 3277149)) (node (lf 14698373275) (lf 1630279) (lf 139104396091565) (lf 123157516910646)) (node (lf 26940786663433) (lf 1712209) (lf 2056403) (lf 26940786663433)) (node (lf 26941055115281) (lf 15101272217) (lf 141304224555201) (lf 26941055115281)))) (node (node (node (lf 565253) (lf 132504104607913) (lf 12839492372788973043788) (lf 3178773)) (node (lf 5704458259) (lf 12953575607) (lf 8707908163813707907236) (lf 3219847)) (node (lf 15100813465) (lf 1044953874766020744) (lf 132507192058031) (lf 123159664394326)) (node (lf 163831125229612) (lf 1728595) (lf 8523833403) (lf 163831125229612))) (node (node (lf 11208351879) (lf 4026941476) (lf 69825364418639) (lf 3162411)) (node (lf 10268893331) (lf 35738154827808) (lf 9076870068535266164902) (lf 123155503644696)) (node (lf 125905692565637) (lf 7315628109) (lf 62129789829168) (lf 138554572243056)) (node (lf 15906250925) (lf 990910679573217476) (lf 563017030879117372) (lf 15906250925))) (node (node (lf 11342520455) (lf 101717107875993) (lf 17114587351) (lf 3342663)) (node (lf 2214797335) (lf 1613893) (lf 62129722662957) (lf 100066832859176)) (node (lf 127005338443943) (lf 7449731087) (lf 679987) (lf 127005338443943)) (node (lf 12819226791) (lf 9076770979996205891734) (lf 9445881521099733975230) (lf 12819226791))) (node (node (lf 113811198713999) (lf 68723839311931) (lf 9445746397715736690848) (lf 3318163)) (node (lf 12819112087) (lf 14430101703) (lf 1080994217999302828) (lf 138550679928886)) (node (lf 26391030824968) (lf 53331750395921) (lf 1728691) (lf 26391030824968)) (node (lf 62126769446953) (lf 8255168603) (lf 1157564758318907584) (lf 62126769446953)))) (node (node (node (lf 13221568645) (lf 1466419) (lf 123709890928845) (lf 3277083)) (node (lf 696325) (lf 17114341567) (lf 1892455) (lf 92368640737296)) (node (lf 123708011454617) (lf 745551) (lf 140203773452495) (lf 138552827412566)) (node (lf 12483674284) (lf 5839151123) (lf 16980599003) (lf 12483674284))) (node (node (lf 7305658333200028598407) (lf 30239925518358) (lf 15101321435) (lf 3326251)) (node (lf 12282175639) (lf 141300197744829) (lf 128108608659625) (lf 139648178307096)) (node (lf 30239724216359) (lf 15906513101) (lf 141303419347121) (lf 30239724216359)) (node (lf 12684992653) (lf 1098999269854716100) (lf 9445872513900345000124) (lf 12684992653))) (node (node (lf 11342520453) (lf 101717040758936) (lf 53332690051105) (lf 3260747)) (node (lf 828750302635278472) (lf 1459221259950268420) (lf 68726792429613) (lf 123156577386536)) (node (lf 127005875364007) (lf 16040730831) (lf 2007267) (lf 127005875364007)) (node (lf 8781505959783715618958) (lf 14564384981) (lf 141304359002353) (lf 8781505959783715618958))) (node (node (lf 44532435656713) (lf 68723839311917) (lf 15504023779) (lf 3309923)) (node (lf 999903581619536014) (lf 14430036103) (lf 69826572574823) (lf 123158187999296)) (node (lf 128104984289447) (lf 12396716465226540220432) (lf 16443547861) (lf 128104984289447)) (node (lf 91882494649641645491191824) (lf 14832853147) (lf 3195139) (lf 91882494649641645491191824)))) (node (node (node (lf 1105927) (lf 3959873587) (lf 1135030266232520908) (lf 3293473)) (node (lf 47830433718291) (lf 12819292335) (lf 60480052543526) (lf 138548129792016)) (node (lf 6778331173) (lf 14631420108) (lf 1144046262788145326) (lf 131956428636256)) (node (lf 7315267629) (lf 14698602707) (lf 2072701) (lf 7315267629))) (node (node (lf 22541666164743) (lf 7010591510958326464662) (lf 140202833862863) (lf 3244349)) (node (lf 118209782161559) (lf 141300197728433) (lf 16175145189) (lf 1736788)) (node (lf 56627600613383) (lf 5436465223) (lf 9445818464107209818288) (lf 56627600613383)) (node (lf 3288719399) (lf 52232641372183) (lf 2089087) (lf 3288719399))) (node (node (lf 11342651529) (lf 549472143847866394) (lf 436900847076114464) (lf 3211601)) (node (lf 7969822190145161576584) (lf 14295801989) (lf 139104396091621) (lf 139649252048936)) (node (lf 1035927981531652230) (lf 13893165199) (lf 2023651) (lf 1035927981531652230)) (node (lf 62125695688745) (lf 14564384921) (lf 141304358904001) (lf 62125695688745))) (node (node (lf 7674566190327676371080) (lf 139101174472877) (lf 59930162274341) (lf 3309933)) (node (lf 53328528744465) (lf 1035945575865442438) (lf 69826572574767) (lf 138551351017536)) (node (lf 6789194545579406164104) (lf 132506252353743) (lf 16577781975) (lf 6789194545579406164104)) (node (lf 106114751783057) (lf 68725987057755) (lf 3293443) (lf 106114751783057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd617484270781 0x8fe11f8563048d 0xf0a123c5870b89 0x151c1d447378722) (w 0xa540cb47398b52 0x151c2e2428b8516 0x16f42aa85b88e77 0x12842a682368b73)) (q (w 0x123c2ab84948b7b 0x125609b8232891f 0x188c3198127031e 0x17cc2fc85f50bf6) (w 0x75403a46238006 0x1cfe27b85c28e7b 0x1d061cd85750761 0xc7a3a1c5490469))) (q (q (w 0xf0a3a2c441086e 0x15641d747478a9e 0x159c1d843af876e 0x8d21dbc5750b66) (w 0x16542d947498432 0x15ec1e6474b8aea 0x161c2d6474d8172 0x2bc05a80068e9f)) (q (w 0xf2c2b083d08ea3 0xf4621c82ef0797 0x1d4e39081150dfd 0xa261448293032d) (w 0x1272149c10d01bd 0x176c2db475588e6 0x1a3c32947578b2a 0x1d6e2ca85b68eb3)))) (q (q (q (w 0x8fa3aec2a5032d 0xa8c121475f8546 0xf9437947618afa 0x1b4412786e08ec7) (w 0x93412886ce8ecb 0x92c35447658eca 0x1a963b286a70d4a 0xf3a3b3c2f50959)) (q (w 0x161c2e0476985ea 0x1db62a385c08ed7 0xb641d6476f8782 0x1dce1f387228ee3) (w 0x16d23bac5870b85 0xbdc1e547778b2a 0x1de61f286e285ef 0x1af23bdc5d90eb5))) (q (q (w 0x8140cb477d8526 0x1e0612886b88eff 0xeba0e1c1c30465 0xf9c361478385b2) (w 0x180630086128f0b 0x1962309c5850b89 0x63c18c86350cde 0x1e2628981968f0f)) (q (w 0xd3e1a4834f0edd 0x1dbe08682970595 0x18de0c786050c6d 0x12123c5c57d0485) (w 0x16640cb478d8a9a 0x1d36227874c8f1f 0x1e4635c824f0d75 0x1e4e1868333061d))))) (q (q (q (q (w 0x16e23cac1a9032d 0x894003479789ca 0xa6e14d81968f33 0x16e23cdc4730909) (w 0x16342e2479d8992 0x15842b782448f3f 0x1e8e2cb83f88f43 0x171a31ac635031d)) (q (w 0xd7429047a589ee 0x1ea627b849c8f4f 0x83c16547ab88e6 0x1ebe39d83c28f5b) (w 0xaca3d8c05b01b1 0xb7424847b383e6 0xc643ac86828f6b 0x15242e247598a0a))) (q (q (w 0x1ee62ca85ca8f6f 0x18cc3ddc68b0bf1 0x1eec32a47bd8006 0x8ba3ddc3190006) (w 0x1a2c32a47bf8432 0x1f0e2a284828f83 0x8ca3e2c4290781 0x181430147c78432)) (q (w 0xea42a584808c07 0x1f2611185708c0b 0x65a3e5c11f02d1 0x161c2d447cd8446) (w 0x1f4608f84848f9f 0x1f4e37484cb0dd9 0x14ec1a984e9063d 0x6bc29c47d58a82)))) (q (q (q (w 0x13ce29c84f30a82 0xaca3ebc59d032d 0xdc423147d984ea 0x1f761b384648fb7) (w 0x17e62fd85f90005 0x1a222fdc04301a9 0xcac2d447df8c6e 0x1f8e3e682428fc3)) (q (w 0x99c2b847e582ae 0x55c0cb87e50446 0x53e0a7819684cf 0x63a3dec7bd031d) (w 0x153411946338c66 0x1f9e2a284808fcb 0x16b232ac6550631 0x1f2a3f4c3a90a8e))) (q (q (w 0x13b424647eb83de 0x1fbe08086bc8fdb 0x17ce2fa85f30005 0x11822fac09b078d) (w 0x88c13447f18842 0x1fce2ca85cc84d3 0x16a23fac219046d 0xa8c2ea47f78996)) (q (w 0x1fee2a485ac8ff3 0x1b423fec29d0ba9 0x2123ffc6e102a6 0xe641e6480180b2) (w 0x134c13c85aa9007 0x1ff62ce87fc900b 0x38203ac1d100e9 0x26c1e2480780be)))))) (q (q (q (q (q (w 0x202e0f682b29013 0xa12108c2111001 0xeba141c2830326 0x15342414285859e) (w 0x150419b853a9003 0x203e2a5849c901b 0x1ac0424811878a 0x205627b85c09027)) (q (w 0x205e1cf84330791 0x147a40cc473093d 0x140c3c3481b86ba 0x152c250481d8a02) (w 0x208623b84a8903f 0x106c411c38108e1 0x209e21e846e904b 0x12c2414c4cb0b55))) (q (q (w 0x121a415c4f505ce 0x824144482d8996 0x75a417c2c7059a 0x82c0cb41d780d6) (w 0xb1c1668287051a 0x20ce0ab82409063 0x170240fc81f0789 0xb9c250483589ea)) (q (w 0x20e61438196906f 0x20ee2be82910481 0x12121eac3d51005 0x137c2da4803859e) (w 0x1e560e58794907b 0xa41fc421048d 0xa8414d46038c06 0x20ce2c088328537)))) (q (q (q (w 0x8fa420c4f70a5d 0x11cc25048438392 0x211e3eb85cc908b 0x212634f81f10e5d) (w 0x212e1c484b9061d 0xa2608a82890595 0xec2426c4f70945 0x9f40cb484f8832)) (q (w 0x7343f9485184fe 0x11dc253485390a2 0xa3442182ca90ab 0x215e17c884a9087) (w 0x174c2e785130fad 0xc643e0864490b3 0x1d7442c47c185ae 0x1d762bc850b0ffa))) (q (q (w 0x1f5c0cb829d0b9d 0x17442ae85d290b7 0x174e1b1873c8ba3 0xf4203ac02f00e9) (w 0x15dc3da43d187b6 0x1ed62b987ec8e7b 0xd3a3f6c111105d 0xafc429434f885e)) (q (w 0x99e2c08266857f 0xa2ffc5ff0005 0x17f400145f78bee 0x17f6317818e8007) (w 0xc620c7c631031d 0x194c18c462f8ca2 0x194632b83188c63 0xc62329c6590631))))) (q (q (q (q (w 0x19d423a43198cb6 0x196633c84748caf 0x11d232dc67708e9 0x1a442c944758ce6) (w 0x17f634685fc8b27 0x11d2317c68d0c5d 0x1a3c2fb44758d1a 0x63e347818e8bef)) (q (w 0x1892318c68f0c61 0x1a2c31546258d16 0x191634586448c57 0x195a325c68b0c95) (w 0x1a1c00146578d16 0x194634386508007 0x187a30cc66f0c31 0x19bc323461f8cde))) (q (q (w 0x1936337864c8c8f 0x19a2330c66f0cc1 0x19bc2ff46698cde 0x194e33786528bff) (w 0xafa310c6410c41 0x47c24342b5856a 0x47c3c6822e857f 0x10fe21f831e8c83)) (q (w 0xe74337c2df000d 0x15d420c83b1075e 0x19d613a86ca8ce7 0xe2425f82dd0621) (w 0x54c2c084ac8cef 0x166410382808cf3 0x137c2dc85b30a86 0x10fa343c4c10ae6)))) (q (q (q (w 0x6e42db443f886a 0x159c346c4ef0d17 0x15d41d883af0672 0x1e2a1dbc419076e) (w 0x7cc158468f8536 0x1a3634685b28d23 0xb2a3c6c11f045d 0xa5642882b5052a)) (q (w 0xb1c0ff82091071 0xa3416542b5859a 0x20e616783b4905f 0x1e3214ac295058d) (w 0x16a2429c8290a92 0x119242ec4830a8a 0x6bc3c7485f86da 0x1ef23c7c5b90b6e))) (q (q (w 0x173a430c139027e 0x7fc0cb48638b2a 0x2742fc48658412 0x1e7e212879e90cf) (w 0x21a61b4836d0631 0x16142db486b8c06 0x1842436c5c507f6 0x176c366486f8006)) (q (w 0x194c33f84dc90e3 0x21ce110823489bb 0x18ca43ac0e504bd 0x10942304877826e) (w 0x113c431487987fa 0x1b3243ec57b10f7 0x15ec431487f8eee 0x1e761fd879c9103))))))) (q (q (q (q (q (q (w 0x220e14782970de1 0x16dc442c5950d99 0x16d419d84ee910f 0x222e2a782349113) (w 0x1a42fc40310bd 0x2202446c0c90186 0x22062ed844f052e 0x223e3178665081d)) (q (w 0x8ca448c41d0ee1 0x4ec11b48938a92 0x225e2ed8862912b 0x1b3244cc2970591) (w 0xd2c296489b8eae 0x2860508866913b 0xf5c1e64867846e 0x32c227889f8732))) (q (q (w 0x32417b48a18b06 0xbde14782ca8193 0x228e265840510b9 0xf2a452c1010561) (w 0x162c2d648a7889a 0x22ae2ff86269153 0x170a456c57b0ba9 0x18c432f48af8382)) (q (w 0x19ec26d48b186ee 0x22ba459c19f0c5e 0x2262449c1bf1126 0x17f431c48b58bbe) (w 0x3c24348b783ee 0x15fc17a83c89173 0x22f60cf84da9177 0x192245fc2ef063d)))) (q (q (q (w 0x230600782d50c06 0x143c0ab829f03ad 0x230e2eb87b883af 0x22e2462c2a310c5) (w 0x153425048b98242 0x23260ce85b0918f 0x181626a82d10c09 0x22d2137c26f1151)) (q (w 0x1f9c2d448cb8222 0x1282466c4d50646 0x6fc40c48cf8052 0x11cc24148d18382) (w 0xd141a5849c91a7 0x233e01388ce91ab 0xa8c2bd844f0b9d 0x1bfc38086e10b2a))) (q (q (w 0x236619182d491af 0x1cca45ec3271179 0x11cc24048db889e 0xca4197848691bb) (w 0x199c047840e890f 0x23e32a86510bf2 0x171246fc0cb0491 0x9ac15648e18b1e)) (q (w 0x23962a285c491c7 0x239e2eb85db0df9 0x239c38085e50e61 0x23a61d388c091cf) (w 0x1cbc37f85df0e65 0xcbc24048e791ce 0x23b628585d091d7 0x129a477c5d70d91))))) (q (q (q (q (w 0x23c628584b905ea 0x21ea479c473119d 0x170243dc57b0bae 0x23d621584630686) (w 0x5aa3f3c7e70b55 0x67c46448f7801a 0x175428585f09193 0x1040b748f98b9e)) (q (w 0xf5c3b440418242 0x83429f41218732 0x23f621585c491f7 0x23ea47fc58f0b85) (w 0x175c3ad48fb89ea 0xc8c19387388eb7 0x240634485048e73 0x18d2481c5890b59))) (q (q (w 0x12a2482c1db03ca 0x1752483c50f02ae 0xa6c2e749098aca 0xe4e1c983a89217) (w 0x216214cc299032d 0x211a486c5df0516 0x177c10582010516 0x84c08882c8908f)) (q (w 0x12e4285880c921f 0x177c2858847101b 0xf5c1cc88ba9223 0x21c07680809227) (w 0x21e17383ca8103 0x16d2076c31d083d 0x159425349158b32 0xa9442c49178b96)))) (q (q (q (w 0x10ac21286529233 0x111c226831e9237 0xdbe1b78464923b 0x8061058201032d) (w 0xc1a105c2f50795 0xc1a48fc30f002e 0xe8400342e585ca 0x13ce28884f29243)) (q (w 0x248e272841d0e95 0x249610381fd032d 0x8ca46ac8d508c5 0x50c11b49278282) (w 0x18cc2ff80a11253 0xcfc24e492b8c6a 0x235646a892d8686 0x23c2497c2170aa1))) (q (q (w 0x13d424f48f18af6 0x16b42c285450baa 0x24ce13a85aa9263 0x24d600186110155) (w 0x20c042801300c9 0x11041bc846e8027 0x24de1ad82fe80cb 0x16ca49cc04d000d)) (q (w 0x10641d7493b8bc6 0x24fe26f85b2927b 0xa56148857d0529 0x9f44288201105d) (w 0x142c423482f9062 0x13842a148318af2 0x250605f83cc908f 0xa524a1c09b0785)))))) (q (q (q (q (q (w 0x176c3f942958bb6 0x20be2f2882e928b 0x1a4a3c37108c9 0x3ec3f84949815e) (w 0x36c01680e08fe3 0x17cc32182d6805b 0x174e2e985d49297 0xd1c27f858f0f0d)) (q (w 0x25361e085c70b8a 0x12322e9c5690ba5 0x31c003494f88ee 0xe641e749518182) (w 0xc6018815c92a7 0x17024aac1d90a5d 0x28c301495789fa 0xd3c1a84959813e))) (q (q (w 0x3a607480f8869f 0x3e61f082dd0759 0xd4613b88c90565 0xf124adc38908dd) (w 0x11dc2b8495d814a 0x258628985d092bf 0x258e2e881d501ed 0x172a4b2c2f1094d)) (q (w 0x11aa4b3c5790a16 0xdfc18f496986ce 0x25b60da813092d7 0x3824b7c20f0edd) (w 0x15fc3b44971821a 0x25ce16e83b28ed3 0x14444bac4510ba1 0xb9648f82e492ef)))) (q (q (q (w 0x15cc2ca827f0b69 0x15d4427497989da 0x25ee0808460909f 0x35a3d8c10b0f61) (w 0x11ba02cc10b00b2 0xcc1e6497d8226 0x10a4123497f8792 0x25ce2bb89729303)) (q (w 0xf5c448c5751121 0xb0406e49838732 0x15cc49f42c181b2 0x32621e80c8927f) (w 0x150a4c2c4f70ee9 0xb741d74987841e 0x262e08784709313 0x25ca48ac4df1229))) (q (q (w 0x10cc3d1498d873a 0x20f62b9883c8f47 0xcdc1d685670b65 0x11ba4c7c5750666) (w 0x110c4be4991822e 0x264e0f7853292fb 0x1da24cac275045d 0xdec2a049978742)) (q (w 0x266e1f289889333 0xf324cec4050751 0x111c1e6499f873e 0x15ac24549a1873e) (w 0x12444b6848a9347 0xc424b6c5590ad6 0xa8c12449a58712 0x26a6126882e934f))))) (q (q (q (q (w 0x165426f85d70b65 0x15f43fc49ab8ae6 0x26b6148823e8ff3 0x26be20c85d90e95) (w 0x37a4d8c56d0489 0x18ac0a449b380be 0x6ce0d981308293 0xab24d3c57d134d)) (q (w 0xdfc27949b584ea 0x2482279c5dd0636 0x15fc1e583cd05fa 0x1dfe0fc877e85fb) (w 0x129a490c5810481 0x15fc09049b78af2 0x1f262c087c88243 0x26e62858579095d))) (q (q (w 0x19e200dc01b0261 0x25c30149bb88ee 0x10143f449bd8122 0x6bc0dd80828fd3) (w 0x104c1cf87a2937f 0xde41c0831e8f47 0x6e413081968703 0x16b24e0c5b70b66)) (q (w 0xf9407049c384f2 0x16c06b49c580be 0x26ee25b89ba938f 0x49a3b8c4170ee1) (w 0x17fc31280a9112a 0x16c2312c6350c66 0xd8c28e49c98342 0x272411741d583aa)))) (q (q (q (w 0xac1e249c984f2 0xbb24e5c0a9046e 0x10a43d749cd867e 0xcce199853c8f5f) (w 0x20824e7c4cb10b9 0x192c342482182ae 0x1a163b683c28c97 0x27461cc83d712e5)) (q (w 0x274e28585790fe5 0x2756264826b0b75 0x119429a82b307f6 0x275e0f983710206) (w 0x27662ea856707a5 0x276e2c384290b81 0x173a4eec4d90b55 0xa443d649df8af2))) (q (q (w 0x2ec02580d68f5b 0x278e16e83b493c3 0x14444cc49e58aee 0x279e11182409333) (w 0x35a403c3e7100d 0x17c06b49e9816e 0x27b6082846293d7 0xed24f7c26b0589)) (q (w 0x7ec40949f18ace 0x204e02f80d883f7 0x103a1aac35508e1 0x10a44bd49f3864a) (w 0xe241f0847092f7 0xcfc2a387c493eb 0x160441048f591ea 0xf1c41586849043)))))))) (q (q (q (q (q (q (q (w 0x8fc120809b0ada 0x13ba415c4290b02 0x40415949f7835e 0x1e76135879c93f3) (w 0x1da2059c0b3132d 0x14ac45e499787be 0x3261ed80c8917b 0x274a4bcc5db12f1)) (q (w 0xf944c649d38bae 0x2ce1ef80b293f7 0x232a33bc3e10ced 0x15dc07c48cb8426) (w 0x263e19a898e81f3 0x278248ac5731229 0x10543a049e1849e 0x19ce1f086728e83))) (q (q (w 0x2442302c4090c09 0xc6c07649118af2 0x23e62bc88f881db 0x12ae255855f095d) (w 0x1ce2257c3251199 0x100c18c47398812 0x11cc3e848cd87fa 0x27f609e87c68fa3)) (q (w 0x27fe09f803f02d5 0x8da500c5d90f71 0x15f44624a03827a 0x96e12d8232918b) (w 0x7043f2c7e5093d 0x16542ed89de940b 0x104c20d831e93bf 0xe241f08468940f)))) (q (q (q (w 0x282e04f83c29413 0x10c2506c2e90f75 0xea2507c6310cda 0x252c508c3190802) (w 0x88411b4a138c06 0x1f841d44a15814e 0x71428447e18812 0x286608b80e0942f)) (q (w 0x112418f4a1b87c6 0x20a250fc451143b 0x68426d48298f86 0x11b2510c4850902) (w 0x714299435586aa 0x151c4ab4a23837e 0x14cc0cf84dc92af 0x9c056419f8a5a))) (q (q (w 0x1e1a056c2350466 0x1214241832b099e 0x15fc17a8816944b 0x163421685c0902f) (w 0x1d0e3a185c2944f 0x2312514c64f05d9 0x15ac1da4a2b8bb2 0xc9423045578aae)) (q (w 0x18b40a34a2d88c6 0x19443334a2f8bfe 0x12dc25449f393e6 0xc62518c47702a6) (w 0x6a429e4a33937a 0x17cc30341b5836a 0x49a023c047146b 0x18ac0a248ab9156))))) (q (q (q (q (w 0x3141e64a378c66 0x1afa51cc3a10b06 0x19942054a3b812a 0x34455440b8c5e) (w 0x6bc1644665845e 0xd0429648ab8372 0xa0251ec4fd0b82 0x8ba0cac191032a)) (q (w 0x108c32a4a3f8246 0x52c3e64a41884e 0x1752347c23f0d1e 0xf941d747cd8536) (w 0x29411a4a4385be 0x12cc2544a458432 0x292605f8244948f 0x128a525c0ff08c9))) (q (q (w 0x134c3c34087810e 0x904018824289a7 0x293602a8a1a8063 0x28a2527c5790b99) (w 0xb9c2fa4a298c06 0x12c62c084b10492 0x6e246801b0915 0x2512246c0a70785)) (q (w 0x24d41e245f58af2 0x29463db8232928b 0x222e052888b12b9 0x28fa529c7a10799) (w 0x200c1da4a3f84e6 0x4f446382329007 0x11651a8044918f 0x207e17580a9103d)))) (q (q (q (w 0x141a51ac0911269 0x5c424745078fbe 0x161c2d5417182ee 0x1f7e1ff881c82ef) (w 0x295626784cd0f0d 0x24aa52bc0b901b5 0x1eea52cc093011a 0x86c11747bb811a)) (q (w 0x87e10f823294b7 0x211609f82eb1089 0xf0252ec42f0631 0x17e24abc33f12ae) (w 0xaaa09dc6330276 0xfa42d44a5f83de 0xffc4344a618b12 0x16aa531c46108c6))) (q (q (w 0x26d2532c58b04e2 0x199c2064a678202 0x63c31446518ca2 0x29a619285348ccf) (w 0x13442d483250a59 0xf5606583d494d7 0xf52333c667028d 0x134429643d58b06)) (q (w 0xe443f04a6d90d2 0xbde12682f694df 0x127a538c1350945 0x18f413d4a738a8a) (w 0x101c1b74a758bfa 0x29de211831886df 0x1f1a53cc0a90bf1 0x50c40f4a7b82c6)))))) (q (q (q (q (q (w 0x1f1c0b1822e8287 0x29f610c82ab103f 0x1f1a437c86f0159 0x25c2fc4a7f826a) (w 0xd2c1a085329503 0x1a4607e86909507 0x218a515c4431455 0x252c1d44a858bb2)) (q (w 0x180c17583c4950f 0x134429a4a8992b2 0xfa41c94a8b8e72 0xe4e324831905ae) (w 0x23ae16888eb0751 0x284632482d71421 0xbfa546c3ed0aa1 0xc2c042835f00d2))) (q (q (w 0x142c2bc87b8951f 0x2a4e18b840c9523 0x2a5636682a313a5 0xea2481c4011205) (w 0xac0b54a9785a2 0x277e14b89de9533 0x16ee2dd85850b81 0x1e1c33d858b13b9)) (q (w 0x16aa4eec4010c5e 0xc541c94a9b8b16 0x2a7609e82388727 0x8e2005c00b1295) (w 0x29d211cc7430936 0x29bc18c4a9f833a 0x29be216842f0b0e 0x2a8608783e701b5)))) (q (q (q (w 0x2062551c0950d45 0xdd2552c8d302c6 0x9344d64aa783e2 0xba409c8786935b) (w 0x5260a486329553 0x65a555c1590959 0x23da143c287051a 0x340b748f78012)) (q (w 0x12e44dc4aad8012 0x2abe01489349373 0xaaa0eec1dd0c65 0xa7c14c4ab184e6) (w 0xf040148a348533 0x28d604b87370722 0xb1a45ec8bd02dd 0x1e743204ab3851e))) (q (q (w 0x171a3cec3a9057e 0x25c49a4ab589fe 0x1f603e8044956f 0x6740d18ab982de) (w 0x2aee4fe8a288347 0x47c10c811b0c45 0x171c1a38a28957b 0x28d4053809713fa)) (q (w 0xe441e08029012a 0x11dc4db4abf8e6e 0xc7a4dbc4b30a16 0x15f41244ac1870e) (w 0x2b1612680da9587 0x1c8c3788773022e 0x18ca3b9c6b70e02 0x19520f4c1e903be))))) (q (q (q (q (w 0x772200c4090802 0x12fc24741dd83ce 0x1140b541e789be 0x17e431981dd037e) (w 0x296e1388a5a958f 0x7da549c3131525 0x7de1b9807980f2 0x7de0fb8aa70a59)) (q (w 0x5a203ec07d02d9 0x5a2553c861158e 0x164c0ce85510932 0x18fc553827904f6) (w 0x169c5494ac98bf2 0xafc3e886411452 0x26f43358097074e 0x22404a8ab69597))) (q (q (w 0x1cdc1c883c10052 0x2b360448934956f 0x2a1a567c87702d1 0x164a543c3131526) (w 0x5a2568c3ed04ba 0x24145674ad3826e 0x864117827304da 0x180c3358a86959f)) (q (w 0x7de03181f6950f 0x2aee1c88a871575 0x2b560ce825b158d 0x14b455c816700f1) (w 0x1e612e855108f6 0x18c13d818d04b6 0xb441a383490346 0xea451489cd0212)))) (q (q (q (w 0x2b2c4fe822f159e 0xe4410c8abb023e 0x182c301864f0bfe 0x17e431f863b0c3a) (w 0x41c0f682aa8c77 0x187413a863f855a 0x162c43b807c9577 0xc4c1a4855100c6)) (q (w 0x17fc51489cd0cb6 0x17e430586030c9e 0x21de19585b080fb 0x17e42008a130752) (w 0xba453d807c9427 0x86408d822d1426 0x2a9c03e4ad78722 0x8bc1388279158e))) (q (q (w 0x86455d810915ae 0x1f62fc861d0722 0x4241a48ac71571 0x28a44e6806304e2) (w 0x18141178acf1392 0x1f408f8acb13fa 0x193c305861d0c76 0x25c30185f90bfe)) (q (w 0x2a405380950432 0xe4455b87370782 0x2b3c11682aa80fb 0x25c2ff85f9126a) (w 0xe441e080290112 0x29ec49a463b8e6e 0x241410d826d045e 0xa404480970bfe))))))) (q (q (q (q (q (q (w 0x1cdc31d83910782 0x59403d89ec8c77 0x62c11787c700c6 0x8642a8859315a2) (w 0xcfc1a4865b159a 0x187430585ff0e6a 0xf0401480890bf2 0x1544568881e82cb)) (q (w 0x59432d8acd0432 0x17fc31d88cd0e6a 0x100c0448097137a 0xe441e0802907fa) (w 0x79c37e41658e6e 0x252c191845c8693 0x5941d48089012e 0x1cdc1c883c10052))) (q (q (w 0x59604a8abf00fa 0x26f419f83231421 0x10141d4845d012e 0x1cdc1e0802902ca) (w 0x24d20b2c07d0722 0xa42ff85f9159e 0xff639b83910782 0x118c29981f10209)) (q (w 0xcfc1a381a509b6 0xe9c46682bf0c82 0x18744de86810806 0x25c04883fd0bf2) (w 0xe441e087370052 0x26e436344db823e 0x5a412d81dc8c77 0x1b2431d86cc84b7)))) (q (q (q (w 0x117c082825b026a 0x8644fe822f139a 0x193c1738abf155e 0xff42fc861d137a) (w 0x1cdc01480970122 0x1f426d811f0782 0x96e0b28391012a 0x273402288bd11a5)) (q (w 0x136c12d845d06e2 0x193c0488097023e 0x1f40b289bd0d02 0xe441e08029012a) (w 0x9c448140458e6e 0xcfc4e68aa70632 0x181442e845d09ae 0x2443278045080a))) (q (q (w 0xf040148097137a 0x2541c8811f0e6e 0x218a022c16500fa 0x1bb4276857d0536) (w 0x15cc2ca893f0b66 0x17642eb871e80fb 0x1c942eb88c482cb 0x23bc03e425b8dd2)) (q (w 0x1f621083fb04b6 0x21643dc82610f11 0x79c24581b10abe 0x20f426f8573097e) (w 0x10841fec5d70b2a 0xea412d86c9059e 0x1f6210839100fa 0x1b2a12dc3e712b5))))) (q (q (q (q (w 0xc7a03ec04500fa 0x1f4366445f8b2e 0x136e46286e680fb 0x136c2b9c10f04b5) (w 0x193e0128a988c77 0x108431d88c50d4d 0x18ec46286ec8c77 0x1baa0b2c42102ca)) (q (w 0x17e442288c51522 0x175c3ce82d11482 0x59436484210722 0x5aa0b2c091012e) (w 0x594365463b8042 0x18ea0b2c095008a 0x18ee32783c5004e 0x1f603e81650d99))) (q (q (w 0x96a0b2c22d0c7d 0x1a8c361810f0bc6 0x10a40228421012a 0x1b2c364807d008a) (w 0x18fe2be86ba80fb 0x117e1c3837f08bd 0x29a2327c32b0a69 0x1c8a32dc651065e)) (q (w 0x28ac35d44db89b6 0x6ca3cec4db0d9a 0x176436640198032 0x6ce210879d0d86) (w 0x196e54183e90cb5 0xc620d9c1b30d95 0x1372327c8690c9e 0xacc22c85350656)))) (q (q (q (w 0x26f431d811b045a 0xe440f78a830c9e 0x8b431d479d8846 0x233422b89bd0566) (w 0x7bc541879d0752 0x2ac426e479d8722 0x7bc54185350656 0x26f40b2863a903f)) (q (w 0x207c19183190c42 0x196c0d983a9085a 0xe440f78a830f3a 0x6ce03e8045012a) (w 0x1e762be8291112d 0x225a40fc5e70e45 0x176437b463f8c7e 0x207c38048458bb6))) (q (q (w 0x2314370481f908a 0x2114441863e908b 0x18fc2ed86bc8c7f 0x11436584210d9a) (w 0x10b43e0463f8366 0x271a44bc097085e 0xbdc2f3869b016e 0x7c435d810d049a)) (q (w 0xcac29a82f783b2 0x1a6e21488970646 0x1a6c1d482f70cb5 0x2541c886bd0d46) (w 0x18fc02284290366 0x21240b642f780fa 0x1c06b803900a2 0x5742c08243044a)))))) (q (q (q (q (q (w 0x3dc09a802f03a2 0x1d4c126828f047e 0x1bfc35a86ef016e 0x6cc31f842905ee) (w 0x148c0228421012a 0xd144a2402f80fa 0x6ce10d8aa680a3 0x234c1f78551099e)) (q (w 0xd14514831908e6 0x25c1688935078a 0x47c31d89bd0122 0x290420641d18722) (w 0x7441d4848707d2 0x2444de85f90cd6 0xbc08f863b012e 0x11404a839100fa))) (q (q (w 0x19c45438430805f 0x17fc0b28ace80fb 0x2442f9861b0bf2 0x25c1c882191396) (w 0x74618b839282cb 0xe4404889bd00fa 0x188c2c7825e85ef 0xe4e10c811b045a)) (q (w 0x9ec0c480670345 0x27f432c855104ba 0xc8c0c4c393045e 0x10b421780e50632) (w 0xe4410c810905ee 0x17cc31e861b137a 0x17dc30680030c2e 0xe4403e42f78122)))) (q (q (q (w 0x62203ec091137a 0xc9403e810901ca 0xea41f4840d1526 0x26f4335816505ee) (w 0x185c2f9863d0c36 0x2442fb860d0006 0x8644e58097008a 0x1f604a802f0722)) (q (w 0x8b43e381630555 0x2442fc85ff159e 0xe4410c89cb012e 0x6261a486f882cb) (w 0x79c39889df0e55 0x293a0c4c1890d8a 0x1cbc39682970a16 0x239c0c487330dfe))) (q (q (w 0x1f1c08c81630a62 0x63412e8509045e 0x19642a885850b26 0x5944fe86890432) (w 0xea416783230656 0x10a42118a41119a 0x26f42fc807d084e 0x25c02284210122)) (q (w 0xbc1c882191396 0x2ae40b381f680fb 0x18241b981a300c6 0x1b1a0b1c5f30c72) (w 0x7c429741658af2 0x19c0b1852d06ea 0x47c4fe8137142e 0x42416885f70c1a))))) (q (q (q (q (w 0x1f2a033c5f30c36 0x19a0b1c11f15aa 0xc641f7855108f6 0x58c16886890cc6) (w 0x9ea033c3910432 0xd2c0d1806300f2 0x4dc0338341069a 0x864168810902c6)) (q (w 0x18244de811f0722 0x17cc31e86390c36 0xfa420640638122 0x10b452e4067890e) (w 0x19c1d482d100c6 0x26f4335811f0722 0x29044668a9680c7 0x17e45678063084e))) (q (q (w 0x8bc04889bd0bfe 0x25c4e5807d023e 0x2541c8802f0432 0x2a0c26c402f808a) (w 0x4e425140638632 0x16bc195894a80cf 0x18ec1148549074e 0x24404b83910456)) (q (w 0x17e4028840080f3 0x24404b83910c76 0x8ac03c83a900a3 0xcac03140798722) (w 0x241448189c90b62 0x18e340827504de 0x291a03ec3ef0aa1 0x4262bc84770a16)))) (q (q (q (w 0x4e62be82910b9d 0x28a20b1c22d0b61 0xf1411682711592 0xc4c18a89351426) (w 0x1924537806305ae 0x24404b89bd0bfe 0x59e1d3839100f2 0x4e42e785790dd5)) (q (w 0x16c20c4c6bd1106 0x15442c581e909b2 0x191c32284750cfe 0x5b425182d70c86) (w 0xd2c1e28021004e 0xe9c04b8a0f068a 0xe4431d822d0236 0x8b43a7890310ee))) (q (q (w 0x1e41d381670c76 0x254022802f0722 0x16c419587c0831b 0x8b40c684270846) (w 0x25c1d381670c76 0xe4404a8045005e 0xd1405583c482cf 0x26f400183190c22)) (q (w 0xe04880970722 0x10240ed81ef13b9 0x41c15640ab8556 0x19f20c6c6350c3e) (w 0x15440d1c4d90cae 0x76c0c6858b1536 0x9c0b684a303da 0xd2c1e289930042))))))))) (q (q (q (q (q (q (q (q (w 0xe4405583450682 0x2132055c409080a 0x195c26c813f05d6 0x10c42c385510b56) (w 0x194c318867f0cda 0xfa420283910802 0x68c2d5413f8812 0x177c09c418d8aa2)) (q (w 0x6220d1c6e70dee 0x6342c281a30bba 0x21d431941898d92 0x16842a886570c2a) (w 0x128c0c4852d03be 0x84013877302da 0xd2c21783c50136 0x2ac09f83450682))) (q (q (w 0x14408d822d0006 0xea420283e90812 0x254048807902ce 0xe4401780450842) (w 0x154426b81b28043 0xf14514847311a6 0xc49a831707de 0x181431d80970122)) (q (w 0x2541c88021023e 0x128a001c02f008a 0x4dc3e34021827a 0x86408d862500a3) (w 0x1e42d2822e80f3 0x8432c85510b16 0x26f420083450696 0x8644e580910bf2)))) (q (q (q (w 0x742010c0970722 0x8644e589bd012e 0x2b4c31a40798722 0x414116827103ba) (w 0xcac23289c90b62 0x86418c84310646 0xc4c16b40ab8ce2 0xea403180790156)) (q (w 0x1924537861b0042 0x26f42f985ff0bf2 0xbc02280950122 0xe4410c89cb012e) (w 0x14431a40218006 0x24413882790bfe 0x272c010811f045e 0xbc0018219012e))) (q (q (w 0x191c31340038722 0x15cc364402185ae 0x15e428c8a00805f 0x18e259848a808b) (w 0x14d203cc0a710e5 0x11dc03140ab83de 0x4fe32682ec80c7 0x59e35b89e90de1)) (q (w 0xb6016894901b5 0x62608681150d5d 0x36a0c6c1170d85 0x58400141a38f0a) (w 0x6ce0e287748007 0x36a0e8c0b71589 0x242a0eec0b7021e 0x44434a41e98afa))))) (q (q (q (q (w 0x177c38f41f78d7a 0xb9c1e2425d8bc2 0xb5e4e58a3284f7 0x272a17bc0030d71) (w 0x2dc37683498432 0x290402f85f901ae 0xb4c1688091021a 0xe4447385df133a)) (q (w 0xd364b786c885a7 0x58c45142d385a6 0xd2437743738996 0x43402f80d7016e) (w 0xb4418c8373137a 0xe4417b82d30752 0xb4e21184271546 0x1b7410c860505ad))) (q (q (w 0xe4416982510d4a 0x109c55180cd0006 0x9741a642d38846 0x283c1a0889c84bb) (w 0x1c8216bc4cb14c2 0xea416882d7100e 0xc1c886b904ba 0x2a8c06682d30312)) (q (w 0xb5c12d86da84bb 0x1b7436b86050bc2 0x624210800304a2 0x2a8c169825d019a) (w 0xd244de41898d7a 0xc6402f816704b7 0x109c211899d05a2 0x1b7c12880cd0722)))) (q (q (q (w 0x201a0b3c10d0006 0x1c8c00186df04a2 0x1ccc380810d02ce 0x1f020b3caa30312) (w 0x454361418990be 0xb34102828a84bb 0x2a2c3e042c7858e 0x9443b742d3801e)) (q (w 0xbdc36485df041e 0x76416942d79546 0x94414b82c30d96 0xea4007818901f6) (w 0x78c08242c38722 0xcac18c87870c42 0x16b42d888c90b16 0xea4007818905a6))) (q (q (w 0x66c32741058722 0xd2411789bd0cca 0x24400183910432 0x9ac08286ca8313) (w 0x109c21180cd0586 0xb5c0b38aa305ee 0xb1c2f086c2820b 0x26c0d1416784a2)) (q (w 0xcac5078345078a 0xea42d685b107de 0xe440b3826b04a2 0xbdc082818d0d96) (w 0x138c24741059546 0x1b320b3c4c10256 0xa8c3474105820a 0x41435e418d816e)))))) (q (q (q (q (q (w 0x15f414d8858820b 0x1642e980f68347 0x278405b82a30ec2 0xc5421840598afa) (w 0x9f43bf41e38626 0x176c086876f058e 0x2a8c17b82c384a2 0x41635e86cd020a)) (q (w 0x1a9a163c2a512c1 0xe4412d42d3812a 0xb5e4da86ca84b7 0x16c218ac25b0d75) (w 0x1524117434d84ea 0x193c154818886e7 0x2a8436b418984b6 0x43c40343938006))) (q (q (w 0x11d61f38812881b 0x8bc332819b0555 0x9b413986348a13 0xdce1b985ac8a63) (w 0xd3413a857388fe 0x8bc01081268b27 0xcac2d685491392 0x3c2c9834d04ea)) (q (w 0x41400183910752 0x75407b40218d96 0x65c2bc829d0ba2 0xa944b1412790b6) (w 0x109c12d83188b27 0xea416885a18846 0x169635d86c50722 0x11940c483fd0d91)))) (q (q (q (w 0x169423c85a10646 0x108421384230d76 0x4141d482cf0042 0x87c31941898722) (w 0x1d540f081eb028e 0x87e1a2834b1506 0x7843e381c50a5d 0x8bc13682730c66)) (q (w 0xfbc2a8847b08fa 0xbc10c821f141e 0x1b0c0f1862d0bb2 0x19c42ff85f90d8a) (w 0xc12d83490122 0xea400780210842 0x6245518391020a 0x164c093402f8d76))) (q (q (w 0x49e08786c2820b 0x24433881e31295 0xbc23c825b0692 0xea400781890d76) (w 0x2312017c6cd0722 0x1a520c4c42111de 0x11941b8810b8216 0x16435c41e381f6)) (q (w 0x78c11884210f22 0x6260018aa30312 0x1b5c127812700b1 0x2a8c51584210006) (w 0x1b3401780210312 0xbe1c8895c8043 0xfa42028409141d 0x62601783450042))))) (q (q (q (q (w 0x1b0a0f1c03b01a9 0x233210fc021080a 0xc560108427062a 0x67a1f7c2c30d79) (w 0x54c27a86c71032 0x1d7c2ea86c9026a 0x231405b82a30bae 0x1ae436587910b2a)) (q (w 0x233412d83150afa 0xc21384550806 0x87c01083e90842 0xc74074419f9546) (w 0x54c11281d50a3a 0x1d842ea81910326 0xa8c0c685d70ebe 0x15f42ca84db016e))) (q (q (w 0x2a8c21086e7049e 0x67c39080030dae 0x26f433840e9843e 0x19aa0c9c3e90862) (w 0xd240c98a9304b6 0x67c07481938722 0x1af2074c021043e 0x108402c419f822e)) (q (w 0x1e4435c86bb021e 0x16655180e90006 0xd141e2809b08e9 0xe4422983e9141e) (w 0x624351819f0812 0xbdc074802100b2 0x1640c486a2833f 0x8c412983928313)))) (q (q (q (w 0x26c0c4812708ea 0x67c1a282a7078a 0x841f48409141e 0x1641c880e908a6) (w 0x3a422980210326 0x172a010c6cd00b2 0x16617f835b06ba 0x26c23080fb13d5)) (q (w 0x1b2a074c2510e6e 0xbdc07484050586 0x3a635e80211546 0x133c09181eb034d) (w 0x15442c8863304e6 0xddc493847300c2 0x28a418c82190c16 0x28d42fc894b0cc6))) (q (q (w 0x3c4de8323067e 0x11741d481030112 0xe441e0802908c2 0x1c401b40618e6e) (w 0x51c3e34071829a 0x1f6a0a6c53303c2 0x29fc4dc41898206 0x67e0d885b88327)) (q (w 0x2a8c06680211469 0x64c0a686c8834f 0x1cd419f83470d8e 0x26f42fb88cd0c52) (w 0x1840d380a7012e 0x1cdc1e082e70052 0xe4455180cd01d2 0x11d2030c0210006))))))) (q (q (q (q (q (q (w 0x1cdc074c09b021e 0x64e03086c2829b 0x69e332826d0c69 0x41a10fc4750d71) (w 0x285c3e3407b80f6 0xc093821e820f 0x2a8c01087370136 0x8636680610326)) (q (w 0x19e2030c1e10561 0x4fc3164193897a 0xd1c24d81c5028e 0xa400185c714a2) (w 0x8439b83910782 0x4fe0c986c68053 0x23aa0c9c4ff0b85 0x206c518421f88e6))) (q (q (w 0x103218ac5811376 0x49c06b431d849e 0x170c29382aa81af 0xd162c382750b56) (w 0x84214831d0d85 0xc35c8aa30d76 0x25c2fc8400863b 0x2ada1c9c3a90122)) (q (w 0x20bc364431d863a 0x1006220831e87fb 0x5160a2862b0ca9 0xac2201c3bf0469) (w 0x1ee44981c300f6 0x69e2848273034d 0x12403d8147043e 0xcc430e86070c52)))) (q (q (q (w 0x17cc2fb85ff064a 0xe4c04b86510bf2 0x10b41d382190f8e 0x100c1e280a7085e) (w 0xc01082190692 0xf1210fc31d0722 0xe4410c840301d2 0x3a6551814d063a)) (q (w 0x1bdc02f825101ad 0x87c357809b01af 0x10a4201802f078a 0xc7401083910432) (w 0xbe18e802901d2 0x1ee10c807b034d 0x2a8c093847501ad 0xc8c1e2809b00f6))) (q (q (w 0x100c02482d1065a 0x10a4216842f0632 0x25401082190006 0x18742ff825b0752) (w 0x25c2f986070bf2 0xe4401780910692 0xbdc18e8029063a 0x8640d84a88007)) (q (w 0x12a2014c0a30bfd 0x145429f402f8a1e 0x1ee2f1893e8093 0x262a06bc5f91481) (w 0x3a634685b3066e 0xb320a6c4d109a5 0x69e08a82890362 0x216a10fc51b0ba9))))) (q (q (q (q (w 0xb6c247425b9232 0xa74492428989c2 0x8ae115848485a3 0x175217bc4f50955) (w 0x12420eac0f703aa 0x128218ec5530abe 0x7240af43258046 0x1eca0afc1870306)) (q (w 0xe1c23840fd81fa 0xcb61758a0c8393 0x65a17bc2e705ed 0x9242b68223005e) (w 0x1a1a017c5810532 0x2a3a03dc07b08be 0xbac408433180ba 0x7ac51b43378146))) (q (q (w 0xe1e08e8abc83d7 0xe462dc84c9057d 0x17321c9c9790515 0x1b1c428828b0a32) (w 0x218a1d3c59504fe 0xd862ca85cd06c2 0x1e3a201c0ff0bf5 0x7fc10485991112)) (q (w 0x21920ffc2c910ca 0x44415a82cb04fa 0x74c11f4209851e 0xb2e0868ab2856b) (w 0x1b22204c5190be9 0x2dc421440d8bca 0x842564431821a 0x117e17884aa8043)))) (q (q (q (w 0x214413f828b0811 0x92c0a9882a8813 0x24541004475851e 0x16e4273819688f7) (w 0x16dc2b28599120e 0x1216286896488fb 0x253a248c13505ed 0x14743f944d18966)) (q (w 0x1106220846889a7 0x14c206fc0b701bd 0x1ec434e44db8bfe 0x145650f88c48a13) (w 0x1d122c8c03f01a9 0x134a2c9c46d104a 0x98414044d386c2 0x13b40cf87b484c3))) (q (q (w 0x7860f08530833f 0x8ba2d0c5191041 0xf6c40b45a58236 0xa2625f82888b5f) (w 0x241a2e6c32911d1 0x12e424245d38b02 0x17d62be87cc890b 0x6322fdc58314a5)) (q (w 0x177c3d6418d849e 0xe9e2ed83a68c0b 0x255a303c1411409 0x9400546098682) (w 0x181612586048017 0x11643180451381 0x182e21b841308d1 0xc2a1a9c353094d)))))) (q (q (q (q (q (w 0x104c074460d85e6 0x27dc16640e98b2e 0x15a412442cd8b6a 0xb442e846118aba) (w 0x147a168c5111332 0x1c418784ab06b2 0xde17c8155006e 0x1c627e84f71451)) (q (w 0x14121acc1a50a5d 0x40435145058c96 0x1144152821e8c2f 0x72e0e585d0843f) (w 0x1f1452884910b8d 0x182c18f44918852 0x186e2eb86cc8c17 0x18762af856d0485))) (q (q (w 0x11dc26881b10035 0x12ac27a85c68037 0x6c621487c505ce 0xacc0ec87dd0a85) (w 0x27341f583c08957 0xf0a268c64d0ca6 0x194c26883eb0146 0x263c18f44d186d2)) (q (w 0xb741f0893c8c3f 0x105420e831e8c43 0x189614883608c47 0x1d5a104c2090d29) (w 0x143c2a044098812 0x12e423e8851057a 0x10642c0838913ea 0x12e423e42bd8bce)))) (q (q (q (w 0x1a2c3a5447d8b02 0x21aa287c5750b2a 0xda451487c5072a 0x21422a0c42908c6) (w 0x1b2410982c903ae 0xc1a0ebc28f0d2a 0x12d42cc87c90756 0x7fc432847705ba)) (q (w 0x4a109c5750592 0xdf4109827f0576 0xc7c036841d05e2 0x82420e84150d2a) (w 0xa3c0eb85230d7e 0x1c434242098006 0x16ea038c429078e 0x24d2109c4c90a4a))) (q (q (w 0x76c15842bb8c76 0xab40f082b08b77 0x1b0c51586cc83c3 0x18ae00186be8c4f) (w 0x18b623b84b50e79 0x3c64fa80f11411 0x1b3231ec56f0761 0x18fe1fd86c312f6)) (q (w 0x6c6214873b0361 0x24ea323c4190d7d 0x139627288910ace 0x15e42ec84430089) (w 0x17fc0f040458b2a 0x31c02780368c97 0xe2c1884037897a 0x1a12326c3e105ba))))) (q (q (q (q (w 0x1cec24842f785ee 0xac1e344918852 0x1aea327c0a9046e 0xf841db465182a6) (w 0x108423c8a09076f 0x65418a46558832 0xc7a18ac5b70d76 0xb8c25684a906ba)) (q (w 0x16642cb83b5029e 0x11dc2ba855d0ace 0x12dc0cf8315096e 0x15d42df86c508ee) (w 0x1ec362414f8832 0x262203dc419029e 0x195403d419f87c2 0x19e418083b480f7))) (q (q (w 0x1ee03d86c285c7 0x15a42c288350961 0x88c25843018aca 0xce4140851f0aae) (w 0x1a340dc81950636 0x16fc18085b70b66 0x16144e043018aea 0x54c180829f0b8a)) (q (w 0x106423c85750d76 0xbdc1e3414f829e 0x16cc273802f0136 0x12ec32886bb0c26) (w 0x1b0c2ba8419029e 0x18841db402f80f6 0x3cc0ac823e80f7 0x28244fa867301e2)))) (q (q (q (w 0x96403d84190d76 0x34c01f864a81e3 0x1b0a079c08d0126 0xc35f802f01e2) (w 0x28b426881e0805f 0x1fbc364897b08c6 0x3c624b84290d7a 0x1aec0a7c1530361)) (q (w 0xbc07881e18976 0x241401487ae853f 0x238423e826b0566 0x1ae435e87ef0c7e) (w 0x15d422985bf0d76 0x40415640298852 0xa7c01480f085ef 0x1afc017808d0126))) (q (q (w 0xdc33940298006 0x17bc35d85bf07c2 0x1e82017c0290b7e 0x7c0ac8a291012) (w 0xc7c19e838f092e 0x213c16c839b0ce6 0x23404983e1075e 0xc2df85ef0c8e)) (q (w 0x1884374401f84b2 0x7bc079816f023e 0x7c37086ed0d9e 0xbc01485bf0bde) (w 0x178c361401f8c56 0x28a200fc029003e 0xf1c3428347004a 0x10a4046809301a2)))))))) (q (q (q (q (q (q (q (w 0x114c0f085ee805f 0x241445240378b7e 0x238406a80a30bfe 0x10a435c86bd0fde) (w 0x2340498497005e 0x7e014801f006e 0x1b0a014c07b0d85 0x7c0148575057a)) (q (w 0x11d435d40298d76 0x5ac08f86c4806f 0x1c41c7802b13ca 0x1ee21483c3078e) (w 0x24c05180cf0a81 0x3ec10440d1811a 0x34406a840300f6 0x125c35c86c9005e))) (q (q (w 0xdc35d808d0126 0x214201bc01f0052 0x12e423e81b102ae 0x3fc0eb40f18aea) (w 0x3c41fd846101f6 0xdc29184290d76 0xc35f801f0052 0xa42f386c28053)) (q (w 0x14a422e4037803e 0x1ec01583fb02da 0xbc03883c70d0a 0x1b2423a86b901a2) (w 0x23404984970d76 0xdc35f85e50852 0x7e00f80290006 0x7a014c0a30b21)))) (q (q (q (w 0x189c35d401f948a 0x1b0c20c8044805f 0x1afc00f85750d9a 0xb8c31e40378006) (w 0x12f44d3856d0ade 0x7c366404582a6 0xe3c13d813e80e3 0x1c16f83b50aae)) (q (w 0x11404d80c1018e 0x7bc4524045892e 0x1ee35e86c90d72 0x114060ca450d75) (w 0x1162ba840900f6 0x145c22887f90181 0x11420a841d063e 0x1afc03880370b2a))) (q (q (w 0x7c54a40378006 0x7e35180c1006e 0x26201bc3950785 0x8ba022c5f30c1e) (w 0x1232038c045001a 0xe5c1e1407b872e 0x77204cc045159a 0x5c00340c1849e)) (q (w 0x213c1ce893d01b2 0xf8c06c804d07c6 0x1a00bc01f021e 0x106405780b51486) (w 0x225200bc01f002e 0x5c36140b58152 0x31e1358640802f 0x11c41aa87411581))))) (q (q (q (q (w 0x43c2f183e30832 0x3c6400878c81a3 0x20e432040f3823e 0xa14320413f8aea) (w 0x75e31b890082b3 0x1afa0f0c10d1351 0xb2a104c003002e 0x8643c6427b849a)) (q (w 0xaf62be8624853f 0xb7425f89a312e5 0x2302165c57509be 0xe6c1d642e3843a) (w 0x1d7a180c575082a 0x10543ab4315816e 0x144c2888851063e 0x287c2e843b58aea))) (q (q (w 0xed64918297076a 0x16dc204c0e70501 0x158420a83f90a1e 0x15d44bb85cf063e) (w 0x11d62ca8923143e 0x1ddc0d5837b0a7d 0x65c18f84e70a22 0x11d44e0829d082a)) (q (w 0x15d41da8a1f058e 0x6a0d5c9230b2a 0x2a7200dc4df0966 0x152c401429d814a) (w 0xdc434e447d871e 0x165415289c0891b 0x1a3419c83ae854b 0xce62ca85750e96)))) (q (q (q (w 0xeb2258c2cf057d 0x80402443ad8ace 0x1452024c27d10a2 0x10d44b342019246) (w 0x134614b8976896f 0x25d228ac3e51121 0xf8c19c454189ea 0x3a430f43398832)) (q (w 0x15d41f1811708e2 0x45c1aa40e98832 0x14742e8435587c6 0x3a2238c19504c2) (w 0x1102074c41906aa 0x188c152435586fe 0x1b1c4b389d308a2 0x17fa1bfc5950aea))) (q (q (w 0x87400789050c76 0x1e34320854f0436 0x2a7c5564441823e 0x144470807b008a) (w 0x157610c80b50852 0x80e0c882030025 0xec406c839d1271 0x23041fd83908b23)) (q (w 0xe460018a2d08c2 0x3c22ccc1ab0d99 0x16dc3a5826b0992 0x3c62ca811f0aea) (w 0x2241c888c1018d 0xfec23e83c30c76 0x15d40018a2d08c2 0x29142ae40c7823e)))))) (q (q (q (q (q (w 0xc2cf82190f1a 0xf9452185908723 0x7860f086ba88fb 0x16462ba89f10b65) (w 0x3fc024890f0d29 0x1aec3518623051e 0x16441fd845d06ce 0x1f4446982cf0992)) (q (w 0x47c0f0801f0d8e 0xe4435e8429018e 0x1b0c36285990d72 0xe461cd831e83c3) (w 0x1b341bf89fd0d71 0x1b7c10086ce86ff 0x3c607886cc8403 0x1b342c8c8c50d75))) (q (q (w 0x183e31186cd08a2 0x3c61bf820101e2 0x7141a3850505d9 0x1edc11987c50936) (w 0x1ebc054873b0b8e 0xaa422042018852 0x8c556809885db 0xbb404cc7cb02de)) (q (w 0x1ae408f80c70202 0x148c10084290006 0xbb63cf89f2818f 0x1184516834791ea) (w 0xdfe001859f08c6 0x1b140f080c701e1 0x159c4f140c78d86 0xe1a078c575127e)))) (q (q (q (w 0x1ec11780b511c2 0x12431141e18432 0x13d423d853e8093 0x12441e85850b82) (w 0x4a024c42909be 0x3d2041c083036e 0x23ec2e040f584c6 0x20f448a8585032e)) (q (w 0xd9c02486bc836f 0x10a407883fb08ba 0x183a024c0c70b32 0x6c35c86c713fa) (w 0x15d443f80f10aea 0x2dc07a401b89be 0x83435d828104c2 0x6dc135808303c2))) (q (q (w 0x1a8c34a806d0406 0x3ec08186b90c46 0x25ec22e846106ce 0xa9c26f801b0852) (w 0x124078841d07f6 0x1b1200dc6c3018e 0x1ae4264826b01e6 0x20e12684308093)) (q (w 0x31e394813f0dbd 0x205436c8515003d 0x1b12078c6db063e 0x3c4079c26b027e) (w 0x16142cb80c70852 0x1243a585b30ace 0x2a92024c26b0aea 0x122063c84109ee))))) (q (q (q (q (w 0x3cc35c40498036 0x15d418d868d0ace 0x4a024c01b0092 0x1742037c86500de) (w 0x9fc428828b0a36 0x86c0de8a2481e3 0x47c3c688510a9a 0xc7c07887290e62)) (q (w 0x86442240f384d6 0x3cc37c87010f1a 0x108421484270846 0x114407840f384d6) (w 0x3d618f86cd01e3 0x1d1c067800f0575 0x47c3c6854f043a 0x2142007c1e10c82))) (q (q (w 0x123413f827d00de 0x3d418f800f0e4a 0x117407d83670d7a 0x1ae413580f308c2) (w 0x1241fd8415083a 0x3ec44c400f8036 0x1be15c80848093 0x22aa079c5751135)) (q (w 0x15d43bb84ef052e 0x3d623086cd01f6 0xc8c520864511b1 0xb2209fc2bf1172) (w 0xb120dbc297021a 0xa5c0dec1b704ae 0x1ddc3ce84ef035e 0xe403742038842)))) (q (q (q (w 0x1b4088816f03fe 0x4fc350852b0fda 0x1cc418f811f06e2 0xc1b382030e52) (w 0x95c0d781b680df 0x1ddc3ce82cd09de 0x119436680fb0b2a 0x15d407a842100de)) (q (w 0x3cc20e841507f6 0x1712037c6bd0d72 0x15d42db85850852 0x3ce00d800f00de) (w 0x253207ac11f0905 0x66407a872506da 0x15142da84c909de 0x17143cf873b0b0a))) (q (q (w 0x13dc36440f58852 0x117209fc01f0d8e 0xfec20e842901ea 0x1bc35c857501e6) (w 0x1b22007c01b001e 0x6c00786b914be 0x15d4443406f84d6 0x3d60f782b081e7)) (q (w 0x6de35c81af8d92 0x13bc0368367137d 0xcec34a86230156 0x16543bb85b70992) (w 0x3ec08186c90d9a 0x6de35c8575036e 0x10a42ba886d08c1 0x26c3d741ff836e))))))) (q (q (q (q (q (q (w 0x1a8c1f2805b01b2 0x3ec08081030d2a 0x3c03781b703fe 0x6c364400f8036) (w 0x1b8450f81e880df 0x4f450a8044836f 0x7fe10c80b5053a 0x59635e8165074d)) (q (w 0x59409e88f703fd 0xaf450e41658006 0x143c2ca86bb03d2 0x143c2ca8165036e) (w 0x596366874b09d6 0x1b3435e80f10c45 0x3c635c800f02ca 0x44427a89550591))) (q (q (w 0xdc421086970ba2 0x14ba0b2c46508c2 0x1240dbc1d90a82 0x13241fd862302ca) (w 0x1b7c1c987770eae 0x1262ba86db0da2 0x13d429781d90379 0x118421082970ba2)) (q (w 0x10840f486c90d7a 0x280a0b2c59508c2 0x41410c872b0136 0xd84376857908a2) (w 0x1bf418f8393057a 0x6dc164410581f6 0x1ddc26486230726 0x3ec2ba85950b6e)))) (q (q (q (w 0x1240b281050d7a 0x13ac27684c90036 0x10541fd800f0eee 0x3c42ba85950b6e) (w 0x205436340498d9a 0x27cc041858d003e 0x784001859f0d76 0x23d4516846104d6)) (q (w 0x1b24428842908c6 0x55c41540f18d72 0x214404186ba820b 0x33c08e8acc8107) (w 0x15242a288cf045e 0x7c36385c10d0a 0x9ac2148083027e 0x1ae4135842903c2))) (q (q (w 0x1af400d804901e2 0x3c61c789428107 0x55e214855d03c1 0x5962ba83ad0b6d) (w 0xb9c4b9838f0f89 0x1a5c0dbc05b0612 0xfec22e836706e2 0x10a416e83e502ca)) (q (w 0xdc40db8698837b 0x5941fd845d06ce 0x10a4001877905ba 0x167c0de815704f6) (w 0x1b1a0b2c0cd0006 0x10a40dbc01f0f4a 0x3c00d86c902ca 0x1aa2024c0830092))))) (q (q (q (q (w 0x12435e40838fde 0x1ae41358a5e8093 0x72a0b2c04900de 0x4a0dec215039a) (w 0x13b40de80ab06ce 0x1b43bb84510992 0x107431186950d9a 0x40c07982a70aea)) (q (w 0x6c35c80f501f6 0x1bc0b28049001e 0x36407889728027 0x1a5435183e500b6) (w 0x62407a80fb0202 0x1bc00984290d72 0x3e361800f0092 0x4e15b810510a1))) (q (q (w 0x1af200dc487111d 0x126229800f0bca 0xf941d880f108f9 0x1e34171864080df) (w 0x3ce10d878c81e3 0x84c15f83e50509 0x15d4230846307f6 0x1be2ba806e820b)) (q (w 0x1a541f2805b01c1 0x1bc1fd845d06e2 0x1b1c009810501f6 0x55c35d824d0f4a) (w 0x1b3406680030b3e 0x3c35e86c90bb6 0x4e02486b908a6 0x10a4082c8710d79)))) (q (q (q (w 0x3c362801302af 0xfc047401388a6 0x1d5201fc95901aa 0x3a0b2c4f905d2) (w 0x22c20c4c45310e2 0x223c230845d01fe 0x72e47a8462837b 0x171a0e6c0490d91)) (q (w 0x1240098189027e 0x114c00781570d7a 0x12608f80988027 0x118422e81031161) (w 0x4c001859f111e 0x1e7c30d40998a46 0x266229800f0132 0xca409fc8e50901))) (q (q (w 0xc8c09f41e1865e 0x186c0f0845d064e 0x266229800f0132 0x19a448282010091) (w 0xc2cf845d081e 0xc4c29180cd0d72 0x175c36688e1062e 0x4c04c8453001e)) (q (w 0xd0c3b687c48093 0x2643668049067e 0x126229800f0bae 0xfec23180fb00dd) (w 0x116c158409988ba 0x2dc129413f83de 0x16c1f287b101c2 0x1b241b8810b0d2a)))))) (q (q (q (q (q (w 0x4c02482a70132 0x266214861a8093 0x288c52a853101e5 0x194c36480ab0fd6) (w 0x12404c8423084e 0x1ae40098453001e 0x2ae26680aa81e7 0x12404c80f30d92)) (q (w 0x114c00780130d72 0x1ae404c81ae81e7 0x114c00780130133 0x12602480f308b2) (w 0xdda01fc03f0631 0x19744ac84650806 0xfe3178319007e 0xc2cf81bd0d45))) (q (q (w 0x1b32079c5230092 0x3c2eb80f30f3e 0x23d436640f388a6 0x114c00785d708c6) (w 0x124009861701e6 0x3cc30b8a2c81e7 0x22e2079c0490026 0xfe01f80411166)) (q (w 0x3cc020c4290d99 0x3ce229800f0bae 0x4fc23141af8d92 0x1240d7861708c2) (w 0x2aa09fc0130d72 0x40401f40ab86da 0x109c02480f50d66 0x108c35c801301e6)))) (q (q (q (w 0x12430b859f027e 0x2ac364403f8026 0x4c35c80f3007e 0x72c17640138d8a) (w 0x11842318105007f 0x114c00780030b3e 0x126229800f02ae 0x3c02481571459)) (q (w 0x1034007404988a6 0x151c40a40ab88a6 0x12d417386c70f8a 0x16c1be83110612) (w 0xb744cd86950c46 0xfec4cd40f387ca 0x734079837108ba 0x114c00785db0d9a))) (q (q (w 0x176c36684290026 0x3ce35e8453001e 0x622082c01f0d8d 0x10407980ab036e) (w 0x20c229800f0bb6 0x122a024c04901e6 0x137c16e84bf0aae 0x1b2423083fb0aea)) (q (w 0x3d435c40838026 0x3c04c80490106 0xb2a041c04908a6 0x266364801307ca) (w 0x87a055c99b0025 0x25cc0d682150ac2 0x16c1f2808500fe 0x188c34a806d06fa))))) (q (q (q (q (w 0x148c2f785950156 0x4c229800f0132 0x20c08180fb054e 0x20c08086a30092) (w 0x17941da400f8092 0x94408689c48027 0x16e27b8a268093 0x1c2024c049001d)) (q (w 0x1c02038c5b704d6 0x9ac443407f8356 0xfec2ba807f055a 0x20e30d804908c2) (w 0x8642ba800300e1 0x1b410840718b2a 0x1c4311869506f6 0x1b3407d80cd001e))) (q (q (w 0x1ec024807f0206 0x186c10c864f0106 0x1aea024c5230402 0x175c307850f031a) (w 0x1b6024800f0d9a 0x1b8402f80b701b9 0xdfc03640718ec6 0x2dc1f289b280db)) (q (w 0x3ec03fc6bb049e 0x126007804900da 0x1b241b8810b00dd 0x11841fd84630092) (w 0xecc16f87508093 0x36404d83c3071e 0x3c2ba83e500be 0x261a024c04901f6)))) (q (q (q (w 0x130c188406d8bca 0x1be16e83e500be 0xe14180837d063d 0x1a5416e83e500de) (w 0x175c15284748107 0x29c53c40858aea 0x15d4471875a8133 0xfec13584aa814f)) (q (w 0x16544d585d7107a 0x175c2c840ab89be 0x2ae26080aa81e7 0x3a009c0130109) (w 0x1e42fb408587de 0x11cc1a481070d06 0x6c24081250a96 0x1b144478329065e))) (w 0x1b24447832f0a5a 0x10a4001859f014e 0x2140248423084e 0xdc46507f6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712789),(5,3689691127350883926025),(7,1139527814988177495),(9,1148557009375428821),(11,1139537713612718167),(12,11275640973),(13,42374274379838956180594576611667796000),(15,139103724306519),(16,628947897750361596845895303334),(20,391835709717291015),(22,972878685320454276),(23,139096677417014),(24,609136019573626447386241253544),(27,51683154124822),(31,21104009692065173099091480719628271648),(32,139644487065687),(34,378315564046663684),(35,1475820599486753849348),(36,9335011852136812888151),(40,3691372585),(44,633902378359595182179548192902),(45,572019281995980887),(48,62126769430560),(49,9003096605238333579460),(50,1153045214162182304),(51,495452588557590569),(54,76473450484245892672528553),(55,1031441426616230041),(56,58035228504513780803698742),(58,113260906021007),(60,5838921747),(61,51682885427219),(62,441404996392206386),(63,959359640101134390),(64,7674638251220450508936),(65,9335083942721031970832),(66,77078356012284746700349504),(67,67103352950408152362049574),(71,307037240588845604125068541956),(76,1787976884513071108),(80,1787959290313760772),(83,77078356138422377690701856),(85,631425893485996626251767881760),(86,10256777044790389964818),(89,127008022667411),(90,391843407506776071),(96,1013428675696468121),(99,4685981960860659916841),(100,15101255815),(104,1139543211977121945),(107,29319956398883712532529156),(111,7969822202790015082632),(116,633901773527669425848630911129),(118,138553499295951),(120,3726620647043497271302),(121,1148557009375445046),(124,1031448024491663570),(126,508942496047505425),(130,139098422296663),(132,1148550411634647206),(133,10805780496),(144,127008023158934),(147,10805780576),(156,9445881521098123124919),(157,143617668984422448746939432964),(161,56630687752199),(162,222852783928999253625931096070),(164,30829748465705265861550086),(166,37783101318059662709833774),(167,70126220757662195010773079),(172,8117540287056481583145),(175,574473698252265855907775185030),(177,68726725247013),(178,508963389520404559),(179,1085493417432424617),(184,8707894634869595381927),(187,69827377856572),(199,216057927548972),(201,69827176570927),(202,12886450351),(207,125909182677205),(209,9445881516150320717996),(211,9445746381770670342309),(216,8560329672983143260247),(217,69827377356839),(218,8892402627796626940069),(225,30239925592079),(228,77380144799410672119685280),(232,972883634666340505),(234,5172633493308612027649046307143830),(235,33854018585804027250196524),(238,1013428675763691673),(241,144128933447737351),(243,1139543212245418148),(245,2292073234949162710815533139550214),(251,10805051408),(253,7674633757517434462344),(260,139103723847767),(261,1040453574210543766),(277,55531914428467),(284,572013782290063382),(287,855785096552431766),(291,8523849822),(301,9445881518900375175340),(302,12953329760),(304,105565935607980),(307,4949479939901214698630587385962646),(308,9224227824150620070042),(311,68725651284027),(321,16913006781),(323,106115691372716),(324,132506520756388),(329,7969862735735947444360),(330,9408978994412817670304),(332,12819292332),(333,140200551833772),(335,55529364185129),(346,8818399452329718177942),(352,9482599337519362523272),(353,1148557006153785497),(355,1153061708514443439),(357,1139543212245582037),(360,77380661380308927497494697),(361,100065759371318),(363,16911966240),(370,70126110225840185393381574),(379,53330676514841),(382,8523395679932774531204),(384,1139531116745236676),(394,1148519072331514009),(396,224306412503116),(398,1112516666678870180),(402,463924642386616327),(406,31133160660864922755940356),(408,4706088545150464891001835246321809),(409,72846562344937562689806512),(411,495452589698260999),(412,633902378470248623925267964057),(418,69827377897537),(419,2576173058113387530061295865397280),(422,68726725247041),(423,38387453479846891496267846),(424,563000535318634528),(425,74357719601440902302277839),(426,9445818456959310561487),(428,508967235126427693),(439,563003284902903825),(441,68725651243044),(448,15101280465),(456,117112150016204),(471,120960776315076),(475,9445872508401713160405),(485,999917878962077846),(488,123709488226454),(490,1013431976379195575),(510,9334921797192467611760),(512,123710025187532),(513,436871705521209361),(516,986393884195389595),(517,3542193746401240399948),(543,140202833862860),(559,1071984270166843558),(568,5192928280498898851534731619049644),(578,1108018014988288207),(579,55531578957860),(583,1062977070777794724),(584,8560329651540653170743),(586,30239925592105),(599,68726255394893),(600,108309143920681),(603,77380661420846272550281435),(616,1153061708514320577),(617,633902378470275652120437309614),(621,2398351474449486757892),(622,37480722248671019093557292),(626,626471413245742985883552489677),(633,77078319244940828349309135),(643,38085295888475773427105836),(644,8412688159253774237712),(647,9445881522747256512685),(664,222105711386670),(683,124809335447748),(697,4612176966318283071548),(713,9445872500154839007392),(720,9408884439714383716527),(722,32988704645161),(727,127008694296791),(732,1153060608667254972),(733,35737282355232),(734,463909248217432086),(742,51131921350662),(744,1153061708313116862),(745,8892375605650314944687),(761,213856219611140),(762,9408965508355497320620),(764,218254266122244),(765,67103352950426848959185046),(766,213858904293420),(767,222652312633348),(768,3318039),(769,224851335888900),(770,9408924951217222000800),(771,56628540219439),(772,572019280922157135),(773,77380587521266241588805836),(774,8560226112736332939399),(776,1130507972356915350),(780,3318043),(782,1022421581367271574),(784,139103590686933),(785,139103053717710),(789,1736791),(790,127008962683044),(792,216060075294796),(793,217707194990636),(794,222105241501740),(795,224854020571180),(797,391858250309730311),(802,3252549),(806,8560320698225253294216),(809,222657145061452),(816,3318097),(819,30829748429675369062522886),(823,117111210000518),(826,16911966269),(827,1085493419378909320),(838,633901773896676373164203933900),(840,62126769250321),(850,833201119059836952),(922,463924093772251215),(924,68725181653069),(926,1044961022799683748),(927,69827176570983),(929,69826370789398),(931,51682885394454),(932,450582),(934,1148536666665402521),(935,69827377725500),(936,10268893316),(938,60480052568134),(939,9408979022452780179644),(940,33854018585810625662386222),(941,9408979022454189686972),(942,9445881516150925017260),(944,1148519072331612310),(946,833250047998476328),(947,9076843046387410722982),(948,1040450275608510614),(949,69827377872990),(952,9003024536647971258573),(954,8523849838),(957,9408979022453115945148),(958,7969822186296669438016),(959,106115355779241),(960,106115288473640),(961,120960776315085),(963,3320765255823988736044),(964,1148550412171165868),(965,9408695262688423854230),(966,55529364144169),(969,1044953874564694152),(970,105015844151461),(971,9445872508950931939516),(972,100617327526020),(973,56631627382820),(975,8523620443),(977,1139534415481462938),(978,69826572509278),(979,1144045712428294318),(980,572019281996038214),(981,572019281996062790),(984,118757524684945),(988,9445881522749001547998),(989,3320765255821773815812),(990,2140029502323630850052),(991,4026982436),(993,67627213692964),(994,572010484829143110),(995,450598),(996,75566866777478066511241399),(997,55528558764070),(999,69827377856604),(1000,56631627382825),(1001,8855464076159572877366),(1002,633898146676441616215547707565),(1003,140204578291884),(1004,68723839205408),(1007,2576175538225075449395465706487852),(1008,563017029335531597),(1009,74355948497810652302508182),(1010,60480052191270),(1011,563009333827764284),(1012,563003285440069692),(1015,105559626096665),(1016,122606351818844),(1018,3691298838),(1019,563017031214735452),(1020,1148555359906676919),(1021,68725651243059),(1022,1148553160883421371),(1023,8523260544995784310824),(1026,68727664943149),(1029,292766963879641105),(1030,9445881516150924878000),(1031,60480052420678),(1032,495452589698629654),(1034,572024230469492830),(1036,60480052568102),(1038,38387490413869084560539692),(1039,1157564200911634496),(1041,9445746396616225038496),(1043,9445746394417134698656),(1044,4612194984565687156772),(1046,563012082606833700),(1048,1148550411634352305),(1049,8523251547150365376687),(1051,109408319979558),(1053,9408708773487305965734),(1054,9445872513900143747260),(1055,14966317181),(1056,572019282331623472),(1059,77380144830940816776732848),(1061,8892371098751481725064),(1064,139101174472878),(1065,563012082606768169),(1066,9076870068535266418886),(1067,8892371098751481217159),(1070,563009333827960868),(1072,31131979875570177766735876),(1075,14646962519995230396420),(1076,1837530776884428881),(1079,25993934488755812022927364),(1084,572010485097603104),(1085,1148557009375387838),(1086,1153061709319692478),(1088,140204712845505),(1089,106115690905654),(1090,16980598910),(1093,47833453879321),(1094,14429642884),(1095,4575211414528975290444),(1103,1108007568553975958),(1104,140202162692279),(1107,972895730905170070),(1108,68725651243067),(1110,9408965508355497582782),(1111,69827176046639),(1112,4132476041012858945552),(1114,9408924951217557602464),(1115,33852284393686771224117264),(1117,1040453574210543826),(1119,119861197504711),(1120,378344154771636230),(1121,9408979023553701462238),(1122,1153061709319749815),(1123,56629546901545),(1124,68725651152941),(1125,1148550409084174481),(1127,56631425687559),(1128,56631627227183),(1129,59380540940324),(1130,463924644199129120),(1131,77379185420048368298098742),(1132,1459212464192790532),(1133,1135029716073300092),(1134,59380540940356),(1135,9076766462650871070886),(1136,8523595835),(1139,1157494381789184064),(1142,9445881516150925017278),(1144,1148550411634622679),(1145,56631627014151),(1148,631425591586592153365460287678),(1150,69827176439887),(1151,8523726907),(1154,1819489987478298665),(1156,9408947493957323702462),(1158,9408947495606255362220),(1160,1148550411634450625),(1161,127008492937429),(1163,633902378211985201893505482950),(1165,1824027674583752780),(1166,14967038156),(1167,1044953874766020741),(1168,8523251547150365376678),(1169,9445881522748665798861),(1171,56628540227631),(1172,463901001544548359),(1173,2089231806845254059076751080964100),(1174,56631426162767),(1175,98414478770258),(1176,5172623582532897679568312717508646),(1177,68727664902209),(1179,1035950524204638342),(1180,84122438541444),(1184,74357129233564152391721113),(1187,508960090381090833),(1192,12282159236),(1193,9076770979996407218326),(1196,1842020078028251140),(1199,75566940623003906559590578),(1203,9445881521099398504670),(1204,8302034753247350358097),(1205,1085491219885859020),(1206,8560320690527531237508),(1208,972883634733392008),(1209,125908578640082),(1213,4685909894469454929945),(1214,9445881507353825247377),(1215,9076798002144061571207),(1216,69827377766487),(1217,139102651064525),(1218,69827377897575),(1222,125908578640019),(1224,77379554490087314971697305),(1225,508967236401635369),(1226,68723839221796),(1227,1040449725516685462),(1228,9445881516150992003248),(1229,125908847075481),(1231,9076798003793396162710),(1232,1108005919353659542),(1234,8892375602351109079176),(1238,9408708772936409096342),(1239,1148557009039925461),(1240,9076820502547864535190),(1242,8389140512),(1243,1148550411634647238),(1249,68727664771117),(1252,68725651161133),(1255,563012082607030308),(1256,15369691349),(1258,9335178535359059173437),(1259,76473782561602588071436305),(1260,631423777755100336306609701014),(1261,572025879535558743),(1266,125908847075538),(1267,9076653871010986516646),(1271,9445602264933327044669),(1273,37480131907821365780660300),(1274,9445818456959310536864),(1276,436884902009765913),(1277,125908376821907),(1278,6912663593),(1279,463893304023654407),(1280,9408979023553500029150),(1283,139103322218702),(1284,9445818456959444811989),(1285,423386199231766547),(1287,4649011904371877331020),(1292,8302007716804031619208),(1293,8301994206005149507720),(1296,110016824881920225047052356),(1297,62127776063527),(1299,69826371084375),(1302,53332622811168),(1303,30829305680793252013326340),(1308,999917878961954963),(1309,1736729),(1310,572024230469533775),(1311,55529699688493),(1313,120960574496901),(1314,5838921753),(1316,74356870835014338048475289),(1317,436899746758729745),(1318,8301994206005149507717),(1319,9445881521099197178046),(1323,972895729361354905),(1324,31131979925114721940111385),(1325,8389091364),(1327,62126769537065),(1329,15053106176229332729888),(1330,8389492795),(1331,68725986828313),(1333,563017031214809165),(1334,123315045795677840750624845),(1336,91816603738182),(1337,67627347927078),(1338,4575080794195117850668),(1339,15052980065543490486348),(1342,35738154885161),(1343,1368119),(1344,218258762514438),(1346,9408979023552627589310),(1348,123616465476733266517180420),(1350,441403896880578610),(1358,56628540153878),(1361,1245269),(1364,2089311044680134223620899460161575),(1365,74357498236005667501957255),(1366,3221561349),(1370,69826572435503),(1377,9408695262138332397718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2503408,get4 s2503408 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2503408 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac36489d70105 0x165400785750036 0x1314168401b810a 0x3c2eb80a70c46) (w 0x20e04280490842 0x194c053c5310559 0x20c364836d00c2 0x12421184270036)) (q (w 0x26c06c401b810a 0x8641f2805f046a 0x1b34007801b01f6 0x1c200dc0490852) (w 0x1860b087650586 0xfe4073850f032d 0xb4418f84150736 0x175c49184c5058e))) (q (q (w 0x42c03f40718b2a 0x15d403886c913ae 0x108400d80610b2a 0x1b34001800f0092) (w 0x214200dc0490852 0x1d5c088805d03f6 0x14b4197888e8093 0x24c046860280c3)) (q (w 0x1fe00d86a280e3 0x1842324083948a 0x12644978ac280c3 0xb741854085826a) (w 0x89c46940ab8986 0x39e29485250566 0x3d62a583bb0939 0x1a62009c0130d91)))) (q (q (q (w 0x11a024c6e10092 0xf0c06a83970126 0xa52023c3c705d6 0x7dc083c6bd0496) (w 0xfec00983710092 0x15d4231846106ce 0x23a009c083001e 0x11841e183950126)) (q (w 0xfc3664049945a 0xc2318461145a 0xbda009c0130b3e 0x1fc2ba875b04d6) (w 0xdac0128048807f 0x118c02380d5078e 0xe5446a89f28093 0xfc364408f8a96))) (q (q (w 0xfe009846107f6 0x42e1e0839513e5 0x1542088c0830d75 0x39e239881901ce) (w 0x1b14055805d0d29 0x27cc1f6808501ce 0x167c17383bd0546 0x275c1b3800f0006)) (q (w 0x26c1b485750b2a 0x4441b48a2d0216 0x11842ba89d7008e 0x3c0b0807f08c6) (w 0xfc2ca859f0006 0xd1c37840138026 0xc2318461145a 0x2364510403f8b3e))))) (q (q (q (q (w 0x24c30186490d02 0x157c4d8404788e6 0x123c245817d02ea 0x1b1426f82dd0156) (w 0x26c1b38575098a 0xb9c0518047007e 0x5840418049013e 0x1fc2318a2d001e)) (q (w 0xfe364859f0006 0x27cc1f688150d99 0x23c39a83c1007e 0x118c51680030b3e) (w 0x7c363801308c2 0x109c03040138036 0x234544403f8846 0x21a401f40478126))) (q (q (w 0xfe07a80470846 0x4c210808301e5 0x10400940478d92 0x1fe435d4047808e) (w 0xfc27a85950842 0x20c03f8013008e 0x4c020859f0006 0x4e00d801f0d8e)) (q (w 0x40407d8107001d 0xfe088807f0026 0x1af412580fb07f9 0x1fc0098101001e) (w 0x1e9436640478222 0x41a01fc03f008e 0x11e21486cd01f6 0x7c023803f0d8d)))) (q (q (q (w 0x4c080801b001e 0x922007c11100fe 0x15b42af861d02e6 0x6e00786c28027) (w 0xf8420c857509c9 0x7c1aa860a803f 0x10642f183e10712 0x2aa201fc01b003f)) (q (w 0x1dc0b7404791fe 0x6940d083750566 0x182431884dd0cbe 0x289c4208993064e) (w 0xce2024c4f703de 0x1a441ba40618bb2 0x14cc26686310cbe 0x133402340778a5e))) (q (q (w 0x1eac40c8a27099e 0x3a2023c4f7018e 0x1fe37e86b30bce 0x11e40f80470df1) (w 0x3c03f83b70bce 0xfc1db801a80ff 0xc041c083108107 0x1f440b782cf0072)) (q (w 0x7bc00d83e1023e 0x1fc36486c50d72 0xfc263801b0d72 0x179c02386fc8073) (w 0x1ae401f800f0106 0xfc36440478036 0x13dc513807680ff 0x176400781650d9a)))))) (q (q (q (q (q (w 0x6c01f8039076e 0x1ae4023807f03de 0xe402487288073 0x11c1db85d900fe) (w 0x1ae401f800f0b3e 0x6c20c819f0036 0x4544fa40398d8e 0xf8408a8592808f)) (q (w 0x6c024c4190bce 0x288c266814480ff 0x1fc35e40838a5a 0x21609a883680ff) (w 0x23e3d583bf0f49 0x34436687490d92 0x27e00d80d100c2 0x171c2a283bf0939))) (q (q (w 0x1ca427b87430b86 0x27c06880610e4a 0xc6c238409f8036 0x1dec28784430d1a) (w 0x10642ba85950bb2 0x1adc0478748818f 0x1acc35882a7018e 0x1fc00d809f003e)) (q (w 0x6c06886a2803f 0x93c1f181dc811f 0xe403086f1013f 0x186047801f0036) (w 0x143c14d819509a5 0x1adc2ec857d0ef6 0xa9c2ba80610d4e 0x7c00d841900fe)))) (q (q (q (w 0x66c4204061811e 0x10844b48082818f 0x43c40c8a2705d6 0x13dc3d587a502ca) (w 0xf8c0b0809f0dda 0x304374409f8832 0x210204fc3e3013e 0x1a4c0f982af13aa)) (q (w 0x108423580fb0226 0xd9c39f87a50b0a 0x206451382eb0106 0x5842ba87ab02ca) (w 0x1acc1f084f70832 0x23c030809f0d62 0x6c03f8039003e 0x29411c888a803f))) (q (q (w 0xdec1c1831e80c3 0x23e1cb8a0a8107 0x1ec110807d141d 0xb5432185f3072e) (w 0x234c46e83210022 0x26bc2ec84c90d1a 0x11cc00785750006 0x1b340b281430832)) (q (w 0xfc00d88850d92 0x44007802e8023 0x23440f540118d8a 0x206447f82eb00ee) (w 0x13dc0b287ab144e 0x1840b0800f0d92 0x1fc00880390d8a 0x6a008c01f007e))))) (q (q (q (q (w 0x4636380110c42 0x3e008800f002d 0x1a52008c0890089 0x9b411740178206) (w 0x28bc3148125031e 0x8d40548a3f028e 0x6e10c87c700f2 0x129400fc35d0a39)) (q (w 0x159c30883d303a6 0xbe2be85cf0ba2 0x65a01cc0bf132d 0x16742e984a70faa) (w 0x20c452785650b36 0xfe14885df0a16 0x16b2022c05501b9 0x40c4054061880a))) (q (q (w 0x17ec21085c680ef 0x1f6286885480f7 0x4ea03fc5590791 0x1044235409f826e) (w 0x19dc39340a5886e 0x1362054c7210e16 0x152c1e040c18656 0x14ba068c92d0682)) (q (w 0x27c43340e78996 0x3a610c808d0126 0xc079c00f0d7d 0x11b408a840881eb) (w 0x104c2db85b30372 0x1e8c36041038b2e 0x1b02081c0f50206 0x15641fc80eb079a)))) (q (q (q (w 0x165c07a81030aa6 0x1b02075c41308da 0xc36040f381e6 0xf6c17783c88207) (w 0x21840b641078872 0x4462bd8a008217 0x1fa092c43301d5 0x2406a407f8aa6)) (q (w 0xd441378632826f 0x15ec21d8a848277 0x26dc01a8108827f 0x50e13c85a4806b) (w 0xc620a2c4c90b61 0x94250414787fe 0x8e47980d50046 0x96216842f0815))) (q (q (w 0x55e37280030dc5 0x1c120b2c0030de9 0xaaa0b6c003001e 0xcbc205417384ea) (w 0x44621d811082eb 0x11fc1d783fb0b61 0x175c41e417d859e 0x25c43741898b2a)) (q (w 0x27620c6c2190122 0x3dc2bd835f06c6 0x6960488a80831f 0x209a0d5c4171045) (w 0x104423641ad822a 0x129c0e9851e835f 0x161c3fb41b7895a 0x72e21c897e837b))))))) (q (q (q (q (q (q (w 0xf120e6c43312fd 0x176407541d38a8e 0x7863fd878c81d7 0x1f20f4c40708c9) (w 0xb744b6407d85f6 0x7bc0b941eb92e6 0x7ce32282d483df 0x141a0fdc2191329)) (q (w 0x11cc2508755038a 0x72620b81c883ff 0x27a100ca7708c1 0x50c046809304e2) (w 0x80e10c82370f7e 0x1194230834106ed 0x101439c8464841b 0x111c45f83ce8423))) (q (q (w 0x32c1cc8983113e 0x85644682fc8427 0x1f210dc383108d 0x1384031407d8afe) (w 0x87e18283ae843b 0x2432110c5831281 0xde420f42278afa 0x18a11bc335063e)) (q (w 0x233c494423989c6 0x94605c87b08493 0x95e2b7823d07a5 0x230a131c0551271) (w 0x1444225827b8af6 0x1f6259807c84fb 0x160c11280c50489 0x13c17980aa818b)))) (q (q (q (w 0x9fe2bf83cc8157 0x248a140c5df11d9 0x1e242fa42858bae 0x234401187bc8517) (w 0x2e4149402388e6 0x34619f80d08527 0x15bc1738a7111bd 0xa5606583cd0796)) (q (w 0x2aaa054c0a90e5d 0x1c3214ec58105f2 0xabe38c82a58006 0x1afa158c0030e29) (w 0x19d435e42b78206 0xeca15dc22f0573 0xfa43ac42bd8736 0x170c0e085270696))) (q (q (w 0x24cc19782ab0b8a 0xafe13a874f0b0e 0x112161c2230f29 0xb7411c404587ca) (w 0x43c05242398aee 0xb641c18310858b 0xb262bb895e858f 0x1342166c0cf0559)) (q (w 0x10f41ea42d18bbe 0x3ae21a80ea85ab 0x732171c3e10ee1 0x12fc10d41cd873e) (w 0xfe2be803e8437 0x8720c7c451031d 0x166c25b42ed85b6 0xa6c4f342f78bba))))) (q (q (q (q (w 0x1adc4cc831e85f3 0x5dc0d087be85f7 0xe040d642fd84f2 0x5960b286f28603) (w 0x15fc23b84b50ecd 0xc0078706860b 0xc5e2c186ea8627 0x1daa189c3130e25)) (q (w 0x1b4a191c3430682 0x6ba193c6dd001e 0x4f42de41af886e 0xe6c20880f88673) (w 0xcee07f869e81f3 0x942105c3df0415 0x11242e7425187be 0xe0448f433f8b36))) (q (q (w 0xc6443481e88687 0x7a653184270846 0x17a41c483db0359 0xd1e14b8280835b) (w 0x172a1a4c5dd1411 0x5439e4351889e 0x11a1aac56b12da 0x1f5c3e440478bd2)) (q (w 0x32c017435f832e 0x6fc0e084a2805f 0x16b43bf89ee86c3 0xa4409c85850b3a) (w 0xa46270853c8273 0x25aa1b1c42708b9 0x3c36543698822 0x27604e892a86db)))) (q (q (q (w 0x72e0e681cb063d 0x71a064c0c9000d 0x70c28181410c0e 0x70e13888a88283) (w 0x7820e3c11f0405 0x12c41d741cd87f6 0x1da2101c3fb0b4e 0x105c3c143718172)) (q (w 0x30e06183d086eb 0x84a1bbc10d14ad 0x6b415b421387ae 0xde420b804686f3) (w 0xf842f4806486f3 0x19615b831f022a 0xadc0328411008d 0x11e36481ad0d92))) (q (q (w 0x11a032c3e106e9 0x4e2023c6c906f2 0x92c2ef86050fe2 0xdd61fd89e48273) (w 0x84a0b6c16d0e1d 0x2a8c35542138b06 0xdf607a86c086f3 0x1f7a195c32b1181)) (q (w 0x24c3dd437f880e 0x29e2dd80a6870b 0x80e08f820310b9 0x20a20acc1cd02b1) (w 0x108c01b41cd8996 0x1f1c013818c806f 0x2e4453418d8e92 0x1f9c0be81cc870f)))))) (q (q (q (q (q (w 0x1f0c499417d8996 0xe4e27e814c839b 0x8640a180e90c65 0xbbc1ef8386872f) (w 0xc9e001832685df 0x14ca12dc44f04b5 0x4821c3c4ff115e 0x7c40b740bd817a)) (q (w 0x72c33783ae8243 0x1941cc83b10aa6 0x22c1fc41cb87b6 0x72c18f8433133e) (w 0xec42a98555020e 0x22e1cc83db00ca 0x105c20880c3063d 0xb7c06440c38116))) (q (q (w 0x22fc21c807f0766 0x10441cc83db063e 0x1fe061808b082e 0x15ec2cd84450b95) (w 0x138425f848a8117 0xcbc26c40c385b6 0x62c52d8a65023e 0x1e6c046832a8193)) (q (w 0x41e23980950906 0x62e06e82c104a5 0xa5c077825301c1 0x6ec00e40ef8316) (w 0x3ba00ec12f0926 0x16602c85d50bea 0x3c18983390dc9 0x1fd409e86c681df)))) (q (q (q (w 0x1bac4c286ee825f 0x45c20f412f825e 0x1b34097809b01b2 0x3c360412f8736) (w 0x1ae4364812f0317 0x15842b3839900b2 0x266c2bb856b003a 0xd741ad82f3000e)) (q (w 0x12fc25a831b0612 0x98c03783e50622 0x1b52097c2dd13f6 0x43c076800f01de) (w 0x94c02280e10136 0x1c4cd82e7025e 0xc2418884b505e6 0x27ec131806f05ba))) (q (q (w 0x1d3a070c3e50732 0x1b4436f832704ea 0x15343d440ef8daa 0xdcc11780a90e5a) (w 0x1f1427884930232 0x15dc1d18479001e 0x1c5452f86f48153 0x3c15c40a98152)) (q (w 0x1b341fd80a90d82 0x12fc1c783fb01de 0x1644cd831b05ce 0x1c2bb856b003a) (w 0x12d41ae82f306b6 0x1bc16e83090622 0x159c1cc89fb04c6 0x3b200ec3e50ac2))))) (q (q (q (q (w 0x9343608a4d001e 0x266c1cc80e1003a 0xf9418482f3000e 0x7616e89fb04c6) (w 0x37406c810d04a5 0x93435e405987ca 0xb5c1f280dd00b2 0xcc20e80d901f6)) (q (w 0xc4425a839905fe 0x98c1f282dd0612 0x27ec1cd801d063e 0xe6c11b899b00de) (w 0xe640c5401d9336 0xf944b9401d803a 0x292c34a401d803a 0xe3436180338d46))) (q (q (w 0xb7418383670712 0x1661fd84bf003a 0xbb420f839b12e5 0xee400780ed05fe) (w 0x16622980590aee 0x16602c89d10d81 0x1b0a037c41902d9 0x2634003405980b2)) (q (w 0x15c1aa89728153 0x16433b80a905ba 0x1fc3614059897e 0xc6c17682fe8153) (w 0x30c33b841e81c3 0xb2c0f5856b009e 0x16400282bd12e6 0xebc25f82dd0aee)))) (q (q (q (w 0xdec055405985ba 0xe7418f896d000e 0x1a8a055c4bf05ba 0x7401940ef803a) (w 0xfec1cd89e48067 0xc7c1b3838d0066 0xdca019c37b0706 0x1b02097c27506ea)) (q (w 0xcec35a40418082 0xf8401986c28377 0xf84361403380b2 0x13c30641cb80b2) (w 0x17d412a815e83d7 0x7ac185835b121a 0x177c10d415f8a22 0x1cc0cb41eb841e))) (q (q (w 0x144422883650ffa 0x1641eb86c080e7 0x86e2af890883e3 0x7c400e8a450d45) (w 0x2ae1cd80aa83e3 0x89c145828304d1 0xa6c2cd83f307ee 0x4640a2848e846f)) (q (w 0x12fc16e812f04ea 0x3c35a83ab07f6 0x7402c83d70d5a 0x177c0f582fa828b) (w 0x12fc00e85bf046e 0x93610782dd02ce 0x1aa412689810d6d 0x1a9c00786b5028a)))))))) (q (q (q (q (q (q (q (w 0x1641eb801d0d5a 0x1b020a2c1f10396 0x132429e84f513b6 0x6ea126c20f0f9e) (w 0x53c23080fb0662 0x93438b86ef0852 0x12fc00e86cd041e 0x72c019805907ae)) (q (w 0x1aea0a7c2dd03e2 0x8dc18f41398272 0x7ac4cc81390dde 0x72c25f814f0bbe) (w 0xb740b383fb03e2 0x137c0364139841e 0x1b601984bf0272 0x4e602c83d70315))) (q (q (w 0x5ec0fe87a70615 0x53e2f685430a72 0x4be377812f0dc1 0x5c60b881790481) (w 0xd04458803b01ad 0x119406a813708c2 0x1b043f78037011a 0x26c288831f0642)) (q (w 0x8dc0b880130a7a 0x4640a7812f0536 0x18c247855f0ada 0x12fc29185770916) (w 0x7c401983e107ae 0xb740b383ab07f6 0x1b40e58139028a 0xfd420f401380b2)))) (q (q (q (w 0x15c410b82ba8077 0x46401d84890aee 0x1b400984e10756 0xee02c83e10272) (w 0x1f3c38b897b0dfd 0x4bc01d857d0d9a 0xeac1fd81f107ae 0x72c09c814500b2)) (q (w 0x46400984c900da 0x57c18180728077 0x18e2b28237063e 0x18c3f7804108c1) (w 0x1b82020c3fb07ae 0x1cf402086ef069a 0x138401d831d0c5a 0x1b409c80130992))) (q (q (w 0x7416e8167028a 0x72c0198059097e 0x17d2009c3fb03e2 0x8dc18f851108a2) (w 0xfec3e786cd0aca 0x132427186bb0d96 0xa240f3873d091e 0xee0f884bf05ba)) (q (w 0x10602c83e101d9 0xb2411d823d04cd 0x1b0423b81b10b02 0x10418f82ff07ea) (w 0x3841d581cb0d9a 0x12fc16e80150616 0x1402c83d70066 0x15dc009803b0262))))) (q (q (q (q (w 0x1b74201869e8083 0x14dc04d80810b52 0x161424582430992 0x175410d82590ad2) (w 0xd741ad82270346 0xa6c2be8237063e 0x5418580e10082 0xb742bb8131000a)) (q (w 0x72c01983d7097e 0x6402c801d07f6 0x6607780130076 0x177c2e482590061) (w 0xc407685208063 0x122c2a1855f0ada 0x8e427181a9036a 0xb742bb80190322))) (q (q (w 0x7401983e1097e 0x62c009803b00b2 0x7c435d805907ae 0x660f886ba8027) (w 0xc641bf80670c6d 0x5dc1ff840704f2 0x1c4c36a8a650f9e 0x17d436687c50e2e)) (q (w 0xc2c173893706ba 0xcf42428005002a 0x4b426484df09c6 0x159c1c783910156) (w 0x1cf424580c30ac2 0xb742bb855713ca 0xcc02c83d7097e 0x1600c80130396)))) (q (q (q (w 0xf02009c02900e1 0x109c27c82e9101e 0x660cd87be802b 0x632018c3dd0441) (w 0x160c14a4033812a 0x1f1c01387488077 0x1062a489c8804f 0x9d41a685730fd1)) (q (w 0x106c3cb4059880a 0xf6c092830080c7 0x12602482b70bce 0xd4a033ca3b06f1) (w 0x6542db406d86ae 0x1f62039c59509a6 0x1acc38f872f0202 0x10bc1a740818dfa))) (q (q (w 0x16ca055c3230a02 0xdda061c5950bb2 0x61c35c40d787b2 0x3b6059800681c3) (w 0x1ae2077c3df0525 0x60c35c404b8096 0x4be2278346824b 0xd42098c11f0399)) (q (w 0x75a09bc5950af6 0x3400841398696 0x5163a480270023 0x1ae2031c5e300c5) (w 0x158c12b414f898a 0x59e1f081aa82bf 0xe4a0b8c57b04b5 0xba4055417989fe)))))) (q (q (q (q (q (w 0x5ee10181588157 0x1ae20c1c2050d71 0x4a435c4187840e 0x6560fc86b88253) (w 0x1ae20cdc20f0d71 0x12ec35c41a38986 0x6ae25e86b88353 0x1ae20d8c24b0d71)) (q (w 0x17435c41b583fa 0x17e02f86b880bb 0x1ae2029c0530d71 0x93c35c404f809e) (w 0x52e0a586b88377 0x1ae20aac1550d71 0x4ac35c415382a6 0x4b609686b88257))) (q (q (w 0x1ae202bc0570d71 0x60435c415182a2 0x5fe0bf86b88303 0x56a0c2c1850d71) (w 0x5840ae415b82c2 0x72e0b0825882bb 0xc320b0c16104a5 0x1a0e6c3df00be)) (q (w 0x56a0ebc6e102a2 0x6c411f415b839e 0x15dc24941cf82a6 0x3c42a7863a83cf) (w 0x32409d40f1845e 0x2342ff85f9120a 0x4c01480930d02 0x248409482868053)))) (q (q (q (w 0x2922064c1b1024a 0x1e1a09dc5830376 0x101c2158455070e 0xe943e841eb8b0e) (w 0x61c0da819683e3 0x3640b0805e836b 0x6c441d41f981b6 0x10f438141fd82a6)) (q (w 0x1a6034815c8407 0x79a102c0531435 0x4a40bf41e78aae 0x5fe265817a8253) (w 0x5720acc27502b1 0x894062878b0542 0x17c02680070166 0x31605f80dd00aa))) (q (q (w 0x57604a89d10e09 0x26b2103c56703a9 0x21a05dc0bb02a2 0x1e9403d8421026a) (w 0x88c064407b89ee 0x60c0ca8133032e 0x6ac0a98185024a 0x61411181b4810f)) (q (w 0x612064c1bb0276 0x4ce11f82450586 0x77c07381c50f95 0x60c029812881cf) (w 0x15bc112835f000e 0x2ec0a9855b0ada 0x12a205dc78103fa 0x54c28c856d0356))))) (q (q (q (q (w 0x2ee2bc80bb03fa 0x492094c57d05f1 0x20742e141258266 0x4bc38e41338b0e) (w 0x4be38f87230dee 0x4da09ac23111ad 0x236c1a341378a16 0x1e0402f80ee8277)) (q (w 0x4f609e87e481df 0x75a0a8c0490de5 0xf8c4c84183844a 0x7241b4846c83af) (w 0x75e1f1811703ae 0x1002034c06b00d1 0x75c0e4806b835e 0xe0208bc11707c6))) (q (q (w 0xf84237846d0822 0x1a0e4c443035f 0x894025c04b00a6 0x113c15181d480a7) (w 0xa8c01741d58afa 0xfac546402f889e 0x139c50385b883af 0x1e8a107c5dd04fa)) (q (w 0x144c18f819704ca 0x44413e8063041e 0xbc35d4063827e 0x1aec0dd80c48223) (w 0xee40c640c587be 0x31655180c5019a 0x148c2df88e70269 0xbe2f8802e826b)))) (q (q (q (w 0x1afc08180c50d7d 0x1e041f38a18818b 0xb84076413f80be 0x55417a81ab039a) (w 0x239c09b4155860a 0x4de29185bf0dfe 0x13e0278057000d 0x1f52107c579122d)) (q (w 0x1ff43ae820f036a 0x6a428585790886 0x17d20dac5dd05ee 0x6460c882a1056a) (w 0x1e2c456801f02bd 0x13d401d401f847e 0x1654151844f115a 0xee36386bb07be))) (q (q (w 0x32c2278191003d 0xec0e586bb0546 0x1b042ca82a7018a 0x17c4088401f8006) (w 0x7bc158403b854e 0x7c062803b0d96 0xee4fe86c6803f 0x1af200fc0c5003e)) (q (w 0x1bea088c01f1102 0x444360415f9102 0xbc37041118006 0xc088801f0dea) (w 0x2e4103874c805f 0x16fc441857b021a 0x1d20c8c44f07be 0x63c07b861100d2))))))) (q (q (q (q (q (q (w 0x7da034c0cb03aa 0x101403480fb128e 0x3142df88830d96 0x7c0c882d3089e) (w 0xc360802f0222 0xf2c17388c6803f 0x7c4fe80c4805f 0x7e36186c90d8e)) (q (w 0xc405f856703a9 0x10ec22981270d76 0xba018caa3003e 0xc454e809b07b6) (w 0x1b1c062801f0876 0x113c05c820b056e 0x9c42c58060803f 0x1b0400f8aa2805f))) (q (q (w 0x7a200fc6bf0006 0x21ec36540138026 0x1b82018c01f0d82 0x18600186c1026a) (w 0xe6478856b0071 0x16c2034c091013d 0x1d620287e90182 0xc15582750061)) (q (w 0x239c43e86ca813f 0x30600f85230b7e 0x21840b4822d1261 0x10140488097005e) (w 0x4462bd80c501ef 0x1bec285821b11e1 0x30400f86f70222 0x3dc3634111813e)))) (q (q (q (w 0x1b0c00f8281018a 0x27c060857b0222 0xbc034409f889e 0x27f4097802f8f8e) (w 0x23143744069812e 0x1b1c04b886081ef 0x259c04880f70f96 0x7c2ca85d70312)) (q (w 0x314155826d04d6 0x44615186ee81ef 0x3de04f844f01ee 0x16fc4418061003d) (w 0x3de04f80f700c3 0x16fc44182a30dc1 0x27e04f80f702e6 0x259c27a813d0d8d))) (q (q (w 0x175c2ca80c504f6 0x56a07bc44f003e 0x19d201ac109006a 0x3de04f82ab01ee) (w 0x3144fe815f0e59 0x1ee409d81368213 0x239c2bd81090a16 0x113c00f85230b7e)) (q (w 0x148c2df80690213 0x3dc04f80c5003e 0x5c2034c0030d82 0x1b2c360801f0bae) (w 0x66400182ab04ee 0x184060409f80d2 0x30600186c100c3 0x304202827906e5))))) (q (q (q (q (w 0x27c36180c50236 0x42436040c180d2 0x8640a140f78006 0x31404f806901ee) (w 0x18c36540698182 0x1a400f82ab04d6 0x1af2031c10302e6 0x7c291809f808e)) (q (w 0x18e03480630183 0x832018c0030061 0x19ec03a82a90422 0x9bc31a85fd0cc2) (w 0xf40b54069880a 0x8b40d286c710c2 0x22dc33d8075012e 0x7c29186330bfa))) (q (q (w 0x70c03188c90122 0x1b1a01ec405018a 0x1d620285ad14e6 0xea4116800b02d5) (w 0x29cc1b0854b0fc2 0x6fc2028091093e 0x70403a86c70382 0x314031803d037e)) (q (w 0x1aec15180308017 0x7b402c8068807b 0x1b0c02cc1e503b6 0x7c29180c5007a) (w 0x7c42a8403d80c6 0x168c11486c708e6 0x2c08f885d06e6 0x1843618405018a)))) (q (q (q (w 0x2e00186c1007a 0x2c01ec0030065 0x232404b802e8017 0x444018402f880a) (w 0x22c406831e8063 0x18c0ec85d704fa 0x2c018801f0a16 0xc7a018c03d056e)) (q (w 0xf62aa859b043a 0x117418f83670521 0xcca030c421088a 0x1f5c01e831f09c6) (w 0xfc2d088f90b36 0x1f4030859f0d76 0x2c28584050966 0xf600f806303b2))) (q (q (w 0x1b0401e82a30069 0x2c00180c50062 0xe43544035803e 0x12e429d40398dc2) (w 0x25426480390bbe 0x764362811f10ba 0x1b04202800b0a16 0x314031803100b2)) (q (w 0xd4001801f0a46 0xc403180c5005e 0x25f434a400b8d86 0x7c2ee838907b6) (w 0x2c03180c503da 0x1afc00580c10206 0x7e0ed80288017 0x3c2014c10113f2)))))) (q (q (q (q (q (w 0x9d453e402f823e 0xd60a281fa8063 0x227c04d87490d75 0x2c450800b0af6) (w 0x68c09680e08073 0x113c01c403d80ae 0x53c02f82c68073 0x16613a86bc807f)) (q (w 0xc341838335043d 0x18616c83d705ea 0x17e2031c0390d99 0x23fc53a40698112) (w 0x1f614c87e280eb 0x22613882790c65 0x268418f408b8142 0x25e23383108123))) (q (q (w 0x148427481870a79 0x6ec064814b00fa 0xbbc05c814f00be 0x1ec366407d8b06) (w 0x27fc2ff407b8172 0x20cc01e87988183 0xa74010828d032a 0x16040a981ab08ee)) (q (w 0xf621682468043 0x8940d8804f010d 0x3fc0f140c583fa 0x1d3c0ba85aa8193) (w 0x14c09240e18b0e 0x16040d48153048a 0x17840e440538376 0x3de28b845e81e3)))) (q (q (q (w 0x40e1f181bb03b9 0x17e2025c0b10095 0x16a40e980930146 0x115c0e18633029a) (w 0xc7a051c4230026 0x23c19640a5814a 0x2172058c40708ae 0x28f4329410982c6)) (q (w 0x132c31a840707fe 0x4462c38271037a 0x185208dc0270ccd 0x10943a480e50142) (w 0x342c788e104be 0x28610c808d0f7e 0x23449581a1018d 0x3610c87bf001a))) (q (q (w 0xe5a063c19d06b1 0x62c36540e58142 0x4b62bf8316824f 0x1aea024c0490de9) (w 0x544385412f85aa 0x1260248716826b 0x1af2082c1050d95 0x16602c869501fa)) (q (w 0x3f612381390ee9 0x5da09bc0630d81 0x1bd209cc27909ae 0x28209dc7010072) (w 0x86452c413d84e2 0xbf410c8141028b 0x136c166414b827a 0x8640a08235004e))))) (q (q (q (q (w 0x19a0a8c08d0126 0x249c04e412f825e 0x64155409d8432 0x6cc3e5401984e6) (w 0x14d20adc587115e 0x1534115415f90d2 0x126024870e82c7 0x13a0b4c1350e09)) (q (w 0x10f41e4830f0742 0x15fc1ed85af0702 0x1f1a0b8c2f50356 0x260c48e411b8236) (w 0x2540b441739226 0x1b2c0b98a3a82d3 0xc7a0b9c6c70d82 0x244c226844700c2))) (q (q (w 0x416082817280c3 0x65a030c1ab00c1 0x6c406281290b42 0x1aea094c1530356) (w 0x31c03a41738426 0x50427b88ff001a 0x3601c86cd0432 0x48c0a2822d0141)) (q (w 0x5042398249020e 0x1436686c50432 0x5cc01c800d0d92 0x3d43608067020a) (w 0xab4136809c801b 0x40404987490032 0x19c082800d02e6 0x2c157400d86fa)))) (q (q (q (w 0x276054816880eb 0x124001800f0269 0x544024c09d02da 0x2860ae871a813b) (w 0x27409780a90e09 0x27604a8105001a 0x27604e809501e5 0xe4391807f0e19)) (q (w 0x158413080728153 0x11a421f828505c6 0x3ac2ec81b90702 0xf8438c80c30ef6) (w 0x5b4007857500de 0x1b32037c0a900ea 0x27403783a30016 0x125c0068049054e))) (q (q (w 0x1aa006c6cb020a 0x1261f081af02ce 0x1ae36380610d81 0x1e7c0bc81eb0f9d) (w 0x19a037c775048e 0x1ae006898100d6 0x4ac3164073826e 0x1af403ac129018a)) (q (w 0x1b1c52286cd0d76 0x1c3204ec06b00e6 0xc04e80c38016 0x34533806b00e6) (w 0x1ce0a5813680d7 0x11cc11f808512a5 0xf5c2c1828f0362 0x1aec35e86c50196))))))))) (q (q (q (q (q (q (q (w 0x261436480050d82 0x19c006806b00e6 0x19e0068a67026e 0x38a039c407028d) (w 0xe542c483f1011e 0x5340af40858846 0x18e40fa8073010a 0x18dc31a85fd0c32)) (q (w 0xbac2a58324810b 0x25640388a8901aa 0x23e046809303d2 0xdc22b80b1078d) (w 0x1c4536832c813b 0x23404983371022 0x2c604780cf006e 0x2140a682790b61))) (q (q (w 0x2740e180b109f6 0x23c07f80cf006e 0x19c00a800d0126 0x344231401580d6) (w 0x143624085884e 0x3164968362811f 0x24c03889590191 0x31c0398200818f)) (q (w 0xc9406a40c786de 0x1c454489590a96 0x101c1ff8073065a 0x1c6042808d0126) (w 0x108c45884af011d 0x31c038846108ca 0xc4c080c3010a 0x135419640718d92)))) (q (q (q (w 0x1b2404781ff0212 0x1ce0e1808d0126 0x1ca020c0411385 0x1040478473018a) (w 0x1c40678037013a 0xc4c080c30126 0x19c00680150d92 0x560068a6700d6)) (q (w 0xde2f081150091 0x2a4061870f0e32 0x19e1a182148083 0x1c12035c1ad0de5) (w 0x18638e870f00c2 0xbd41ed820300cd 0x6ac360807f0b5e 0x25400a80610d8e))) (q (q (w 0x1b0c03f806a80c3 0x1ae03f80a080cf 0x18603089850019 0x1b02020c0410275) (w 0x10403086c900ce 0x2542020c015012a 0x73c010808700ae 0x2a010c28f0362)) (q (w 0x1bdc39186e700ea 0x8435d40578e3a 0x1af42df86c70043 0x1862918041148a) (w 0x1b1c02485e10041 0x291402b86bd04ba 0x25429180610186 0x1b0a010c0150082))))) (q (q (q (q (w 0x540108057813e 0x29ac19b83848043 0x2ac2c3805b09ee 0x3c4366405780ae) (w 0x30c36186bd04ba 0x10401080570006 0x292010c015001a 0x54c07b838b0226)) (q (w 0x1b3436380590356 0x1aec153806507c2 0xd1436180030186 0x1740d1864c8083) (w 0xf840be80590d8a 0xc4c280c30d86 0x291413a82a70082 0x1b1c0da86c88083))) (q (q (w 0x10415f86c30d9a 0x15e00680150042 0x384239816303ad 0x67c1d782cf0d8a) (w 0x1661fd827507c2 0x9d4055803d01c1 0x10441a4405b8006 0x1b342798443063e)) (q (w 0x194364814f000a 0x1b0c00180c30b3e 0x54020805700b6 0x1b02010c00d0042) (w 0x10604a86bf00fe 0x5600a86c30042 0x3f2010c0e90111 0x4e452d86350182)))) (q (q (q (w 0x15e388811f02b6 0x160c065883f113d 0x1e7c47e865280b7 0x5ec52d863509aa) (w 0x1b1202ec11f02b6 0x17437440618272 0x16e1eb858700b6 0x1402b86c300c2)) (q (w 0x15e04680930d92 0x201442980e70221 0x13240f3405d8b0e 0x296c53283fb0232) (w 0xb7403780618386 0x2014387805d0e22 0x16c361405d8b0e 0x15c402805d13a2))) (q (q (w 0x22c14f40578b0e 0x8202dc093038e 0x1c3a010c0e5027a 0x14402d802100d6) (w 0x5451d805705fa 0x4ca010c041001a 0x296c07e803d09aa 0x47c0ad813902f6)) (q (w 0x1402386f88083 0x2ac02c40478d92 0x11c13a874f057e 0xf8400184530082) (w 0x1f3c0c9814c8083 0xc7c1fd803d067a 0xb7407c819f00c2 0x1040bf80650d8a)))))) (q (q (q (q (q (w 0x8431583e10b0e 0x1b0a01ec00d002a 0x34010803d1302 0x7ca01ec1370043) (w 0x22408480930652 0x47c07384cb105a 0x1524402404190a6 0x56404f40478286)) (q (w 0x15e00180c307c2 0x15c36280050d91 0xba02bc0030186 0x16609881e1065e) (w 0x5401080570079 0x7bc00a4057801a 0x1af202bc00d00ae 0xc06186cd006e))) (q (q (w 0xde010803d00ae 0x1c6a02bc27500b1 0x7a014c2750052 0x1438f80810202) (w 0x167c15380570052 0xdc01e8015001a 0x121c017401f8746 0x1b1a014c11f03c2)) (q (w 0x2444049816f0046 0x1a5418f804301fe 0xa5c2ef88cb067e 0x47c35e86c305a2) (w 0x9e452286bb0afa 0x296c366802904d6 0x54006811f011a 0xe8c01b803d0042)))) (q (q (q (w 0x14362801f0d92 0x2c15240058d92 0x8401e8005003f 0x33c22b8746800b) (w 0x16c2011c22f06e6 0x33c058809d0a4e 0xa60098023023a 0x23406980610215)) (q (w 0x47431686c70052 0xb7400980230232 0x10436180470d8a 0xdc002801f0746) (w 0x3400a8021007a 0xf1c21380a2803f 0x77c43081490056 0x33c069816f02d6))) (q (q (w 0x4c049808d045a 0x7c5228271008e 0x1401e80370d86 0x16351800d002a) (w 0x15ac48f806d036d 0xbd42bf88bb042a 0x269442b866e801b 0x4e1f0814f009e)) (q (w 0x45a00ac0b700a5 0x5c4360401f8bd2 0x12010c6c30d8e 0xf8c162402381de) (w 0x212c01f82f1063e 0x141f1805f0712 0x40c37740298d86 0xa408186ec8057))))) (q (q (q (q (w 0x55a014c0050d86 0xee40148709002a 0x5601080050006 0xf8c00980af03f1) (w 0x1409f8005021e 0x1b2400a82310d86 0xafc10486ca8027 0x602017c0210053)) (q (w 0x66c2f481a714fe 0x6a401781650f02 0xee400a80130e12 0x8400286c30006) (w 0x5dc08187d28027 0x148c00286c304ea 0x84361800f0056 0x43c2374015800a))) (q (q (w 0x288c55a83670842 0xafc393801b0f8e 0x16fc15385eb002a 0x1b0c1f1800f0a46) (w 0xb200ac0050042 0x43c35e8781040a 0x5400286c307c6 0x841dc82b70026)) (q (w 0x290c16f80968027 0x1d4406c401587c6 0xf8c0878049002a 0x8436180030186) (w 0x4c0d5800500be 0x12009c005003a 0xa4386401581b6 0x8400180130016)))) (q (q (q (w 0x6c09f81648037 0x1436183b90026 0x492009c6c70042 0x6ec2c08153016e) (w 0x140d5805f0dca 0x73416f80ec8037 0x6c0d582f5017a 0x19d4159401b800a)) (q (w 0x37c0c280fb03b2 0x3c35d81bb02a6 0x1402f83e50036 0x33401a401b8356) (w 0x441174021800a 0x9fa008c005019a 0x108409383d90732 0x9b408d81c50b8e))) (q (q (w 0x6411980270022 0x125c00287490136 0xafc00d82190746 0x843654029892e) (w 0x6c1d18137001e 0xa635e801b8052 0x1411a809b0ef9 0xf9435e87810432)) (q (w 0xae00d800500be 0x1c043ff83150dc1 0x33400d802b0d4a 0x2ec366401b800a) (w 0x14015801b0d76 0x4c4c0836c8037 0x1b0200dc4970036 0xa43c0801b01ae))))))) (q (q (q (q (q (w 0xf944b8401b800a 0x1c0a015c05f0053 0x6ac1578491031a 0x125c0098005019a) (w 0xdc2009c01b0016 0x1e4c1728083073e 0xbd40aa83df00be 0x6c00981ab000a)) (q (w 0x2c48e800c805b 0x1e4c016800507be 0xf7c02f81ab05ea 0x2e00d80050026) (w 0x242006c01b056d 0x4e1ef80b905de 0x17c0d582f50f26 0x2c006812d07be))) (q (q (w 0x1af2005c005092e 0x3c36583a30042 0x3e3c08028801b 0x1b04002805f001a) (w 0x37c0258014801b 0x1140c14015800a 0x1a9405b83150ec2 0x3438086e1019a)) (q (w 0x3435d401b800a 0x5407d89b4801b 0x6c00281bb07ca 0xaa006c36d001a) (w 0x4dc002800d0f02 0x91c1978024801b 0x1af413a81770e9e 0x3c00689810746)))) (q (q (q (w 0x1b041b6800500be 0x3e031800d856e 0x1804056800100d1 0x1b1c0a085310c66) (w 0x1d24013801104da 0x3341d182190032 0x3c00586bd000a 0x635d800d0772)) (q (w 0x341dc80330d7d 0x1b12000c6bb0002 0x8c006400f803a 0xe0c03e40018002) (w 0x1b1c03d80130d92 0x160c0dd80390016 0x34000800507be 0x401d86ba8003))) (q (q (w 0x40b080dc8017 0x3600280b9000a 0x13400380b30015 0xf7c002800d00aa) (w 0x56434f4007800a 0x94433a80770d3a 0x14000801d0426 0x1a52006c6bd000e)) (q (w 0x21e4231865306d6 0x5c053891b0d7e 0xc8400080bf0f62 0x1c00285830026) (w 0x18c36186bd001a 0x341ef8004801b 0x43c13180d8801b 0x10f41ee80b91472))))) (q (q (q (q (w 0x1e0068007000a 0x98c003810d01b1 0x141ef80b30172 0xf7c08681d10016) (w 0x49c003c007000a 0x3600386c08017 0x2c35e80310001 0x9c00840138d76)) (q (w 0x12008c2190e92 0x1b3200ac6c5003a 0x26455681d9116a 0x12541358089046a) (w 0x140868015053e 0x344c080010432 0x7428440178d92 0x474004812107ca))) (q (q (w 0x22411a80990136 0x1400080170432 0x261d18011001a 0x1732008c0510001) (w 0x47c41689cf00f2 0x2d400b80110012 0x2600680010432 0x1b0c002801f0d91)) (q (w 0x5fc00740118012 0x1436183e30002 0x2c00980090022 0x1c15b40098d76) (w 0x15c00040078012 0x2c00a800d0006 0x4341f281d08003 0x435e8005000e)))) (q (w 0x680030d7e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h26 h28 h31 h36 h44 h52 h58 h59 h60 h64 h78 h79 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u100 := (R (R (R Z3949 u14 14) u36 36) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2503408 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1217,Z2335,Z3326⟩,⟨Z402,(R (R Z1547 u78 78) u90 90),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3817⟩,⟨Z796,(R u100 Z1846 100),Z2823,Z4078⟩,⟨Z1037,(R u100 Z2048 100),(R u121 Z3040 121),Z1037⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1251 57),Z2382,Z3475⟩,⟨Z520,Z1597,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3917⟩,⟨Z899,Z1905,(R Z2858 u117 117),Z4139⟩,⟨(R u21 Z1083 21),(R u121 Z2106 121),Z3166,(R u21 Z1083 21)⟩⟩,⟨⟨Z155,Z1389,(R u79 Z2417 79),Z3613⟩,⟨(R u79 Z550 79),Z1651,Z2686,(R (R Z3951 u14 14) u78 78)⟩,⟨Z954,(R u37 Z1960 37),Z2910,Z954⟩,⟨(R u21 Z1133 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1133 21)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u85 Z1475 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3694⟩,⟨(R Z617 u74 74),(R u100 Z1754 100),Z2791,Z4050⟩,⟨Z989,(R u101 Z1998 101),(R u121 Z2937 121),Z989⟩,⟨Z1191,(R u100 Z2260 100),Z3300,Z1191⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z1222,Z2346,Z3372⟩,⟨(R u10 (R u1 Z408 1) 10),(R u79 Z1582 79),Z2574,Z3825⟩,⟨(R (R Z800 u14 14) u15 15),(R u100 Z1866 100),(R Z2832 u53 53),Z4120⟩,⟨(R u21 Z1044 21),(R u100 Z2054 100),(R u57 Z3111 57),(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u26 (R u10 Z1294 10) 26),Z2388,Z3500⟩,⟨Z532,Z1620,Z2642,Z3925⟩,⟨Z921,(R u37 Z1910 37),Z2869,Z4147⟩,⟨(R u85 Z1103 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1103 85)⟩⟩,⟨⟨(R Z165 u36 36),Z1393,(R u79 Z2424 79),Z3641⟩,⟨(R u79 Z556 79),Z1656,Z2753,(R (R Z3957 u14 14) u78 78)⟩,⟨(R Z962 u17 17),(R u37 Z1971 37),(R u57 Z2925 57),(R Z962 u17 17)⟩,⟨(R u85 Z1156 85),Z2217,Z3246,(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1496,Z2482,Z3747⟩,⟨(R (R Z669 u69 69) u78 78),Z1782,Z2795,Z4057⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2019,(R u121 Z2941 121),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1195,(R u37 Z2278 37),Z3310,Z1195⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1227,Z2356,Z3427⟩,⟨(R u26 (R u10 Z469 10) 26),Z1586,Z2591,Z3872⟩,⟨(R u79 Z811 79),(R u100 Z1870 100),Z2840,Z4125⟩,⟨(R u85 Z1060 85),(R u57 Z2067 57),(R u57 Z3124 57),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1341,(R Z2406 u15 15),Z3519⟩,⟨Z541,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2646,Z3932⟩,⟨(R (R Z930 u81 81) u90 90),(R u37 Z1914 37),(R (R Z2882 u52 52) u184 184),Z4164⟩,⟨(R u85 Z1107 85),(R Z2166 u74 74),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1107 85)⟩⟩,⟨⟨Z178,Z1437,(R u79 Z2428 79),Z3661⟩,⟨(R u10 Z567 10),Z1729,Z2767,Z4019⟩,⟨Z970,(R Z1983 u167 167),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z970⟩,⟨(R u85 Z1167 85),Z2221,Z3261,(R u85 Z1167 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u26 Z1507 26),Z2487,Z3757⟩,⟨(R u79 Z757 79),(R u100 Z1797 100),(R Z2803 u117 117),Z4064⟩,⟨Z1016,Z2031,(R u121 Z2945 121),Z1016⟩,⟨Z1201,(R Z2299 u173 173),(R Z3316 u124 124),Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 (R u26 Z1239 26) 57),Z2367,Z3447⟩,⟨(R (R u10 Z481 10) u14 14),(R u79 Z1591 79),Z2610,Z3902⟩,⟨Z883,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2850,Z4132⟩,⟨Z1076,(R u121 Z2093 121),(R u121 Z3138 121),Z1076⟩⟩,⟨⟨Z141,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2413,Z3545⟩,⟨(R u79 Z545 79),Z1637,(R u100 Z2679 100),(R (R Z3943 u14 14) u78 78)⟩,⟨Z943,(R u101 Z1937 101),Z2906,Z943⟩,⟨(R u85 Z1111 85),Z2170,Z3208,(R u85 Z1111 85)⟩⟩,⟨⟨Z184,(R (R Z1446 u90 90) u124 124),Z2444,Z3668⟩,⟨(R Z613 u74 74),(R u100 Z1749 100),(R Z2776 u53 53),Z4027⟩,⟨Z982,(R u101 Z1988 101),(R u121 Z2933 121),Z982⟩,⟨Z1182,Z2253,Z3293,Z1182⟩⟩,⟨⟨(R Z375 u136 136),(R u26 Z1518 26),Z2541,Z3774⟩,⟨(R u79 Z776 79),(R u100 Z1801 100),Z2812,Z4071⟩,⟨Z1026,(R u100 Z2042 100),(R u121 Z3036 121),Z1026⟩,⟨Z1213,Z2325,Z3321,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1218,Z2340,Z3327⟩,⟨Z403,(R (R Z1549 u78 78) u90 90),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3820⟩,⟨Z797,(R u100 Z1853 100),Z2824,Z4114⟩,⟨Z1039,(R u100 Z2049 100),(R u121 Z3041 121),Z1039⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1274 121),Z2383,Z3488⟩,⟨Z521,(R u79 Z1598 79),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z3918 u14 14) u78 78)⟩,⟨(R u26 Z901 26),(R u37 Z1906 37),Z2859,Z4140⟩,⟨(R u21 Z1084 21),Z2117,Z3167,(R u21 Z1084 21)⟩⟩,⟨⟨Z158,Z1390,(R u79 Z2418 79),Z3632⟩,⟨(R u79 Z551 79),Z1653,(R u100 Z2689 100),(R (R Z3952 u14 14) u78 78)⟩,⟨Z956,(R u37 Z1961 37),Z2911,Z956⟩,⟨(R u21 Z1141 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),(R u21 Z1141 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u85 Z1481 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3696⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1755,Z2792,Z4054⟩,⟨Z990,(R u101 Z2000 101),(R u121 Z2938 121),Z990⟩,⟨Z1192,Z2262,Z3304,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1223,(R Z2351 u14 14),Z3375⟩,⟨(R u65 Z443 65),Z1583,Z2588,Z3854⟩,⟨(R u79 Z808 79),(R u100 Z1867 100),Z2837,Z4122⟩,⟨(R u21 Z1046 21),(R u100 Z2055 100),(R u57 Z3112 57),(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u26 (R u10 Z1296 10) 26),Z2390,Z3501⟩,⟨(R Z533 u15 15),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2643,Z3929⟩,⟨Z922,(R u37 Z1911 37),Z2875,Z4150⟩,⟨(R u85 Z1104 85),Z2144,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1104 85)⟩⟩,⟨⟨Z175,Z1425,Z2425,Z3645⟩,⟨(R u79 Z557 79),Z1657,Z2764,(R (R Z3959 u14 14) u78 78)⟩,⟨Z967,(R u37 Z1972 37),(R u57 Z2926 57),Z967⟩,⟨(R u85 Z1157 85),Z2218,Z3258,(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1500,Z2483,Z3749⟩,⟨(R u79 Z751 79),Z1785,Z2796,Z4058⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2020,(R u121 Z2942 121),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1197,(R u37 Z2281 37),(R Z3312 u124 124),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1228,Z2358,Z3428⟩,⟨(R u26 (R u10 Z473 10) 26),(R u79 Z1587 79),Z2592,Z3895⟩,⟨(R u79 Z812 79),(R u37 Z1873 37),Z2841,Z4126⟩,⟨(R u85 Z1062 85),(R u57 Z2070 57),(R Z3129 u53 53),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2409,Z3521⟩,⟨Z542,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2674,Z3936⟩,⟨(R (R Z934 u81 81) u90 90),(R u101 Z1932 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4167⟩,⟨(R u85 Z1108 85),(R Z2167 u74 74),Z3205,(R u85 Z1108 85)⟩⟩,⟨⟨Z181,(R (R Z1442 u90 90) u124 124),Z2435,Z3663⟩,⟨(R u10 Z576 10),Z1732,Z2768,Z4023⟩,⟨Z971,(R u101 Z1985 101),(R u121 Z2930 121),Z971⟩,⟨(R u85 Z1168 85),Z2222,Z3262,(R u85 Z1168 85)⟩⟩,⟨⟨(R u79 Z346 79),(R u26 Z1511 26),(R u57 Z2490 57),Z3765⟩,⟨(R u79 Z760 79),(R u100 Z1798 100),(R Z2804 u117 117),Z4068⟩,⟨Z1017,(R Z2032 u36 36),(R u121 Z2977 121),Z1017⟩,⟨Z1202,(R u101 Z2304 101),Z3317,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u57 (R u26 Z1242 26) 57),Z2369,Z3469⟩,⟨Z512,Z1592,Z2613,Z3909⟩,⟨(R u26 Z894 26),(R u101 Z1889 101),Z2852,Z4133⟩,⟨(R u21 Z1077 21),(R u121 Z2096 121),(R u121 Z3143 121),(R u21 Z1077 21)⟩⟩,⟨⟨Z146,Z1369,Z2414,Z3547⟩,⟨Z546,Z1643,Z2680,(R (R Z3945 u14 14) u78 78)⟩,⟨Z944,(R u101 Z1939 101),Z2907,Z944⟩,⟨(R u85 Z1112 85),Z2181,Z3209,(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 Z185 100),(R u21 Z1452 21),Z2450,Z3670⟩,⟨(R Z614 u74 74),(R u100 Z1750 100),(R Z2777 u53 53),Z4030⟩,⟨(R Z983 u81 81),(R u101 Z1995 101),(R u121 Z2934 121),(R Z983 u81 81)⟩,⟨Z1187,(R u100 Z2254 100),Z3294,Z1187⟩⟩,⟨⟨(R Z376 u136 136),(R Z1524 u14 14),Z2547,Z3810⟩,⟨Z777,Z1808,Z2813,Z4072⟩,⟨Z1027,(R u100 Z2043 100),(R u121 Z3037 121),Z1027⟩,⟨Z1214,Z2329,Z3322,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1219,Z2341,Z3328⟩,⟨Z404,(R (R Z1552 u78 78) u90 90),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3821⟩,⟨(R (R Z798 u14 14) u15 15),(R u100 Z1857 100),(R Z2829 u53 53),Z4115⟩,⟨Z1040,(R u100 Z2050 100),Z3105,Z1040⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1277 121),Z2385,Z3491⟩,⟨Z522,(R u79 Z1599 79),Z2639,Z3922⟩,⟨(R u26 Z903 26),(R u37 Z1907 37),Z2862,Z4144⟩,⟨(R u21 Z1085 21),(R u10 Z2126 10),Z3168,(R u21 Z1085 21)⟩⟩,⟨⟨(R Z163 u36 36),Z1391,Z2420,Z3635⟩,⟨Z554,Z1654,(R u100 Z2692 100),(R (R Z3953 u14 14) u78 78)⟩,⟨(R Z957 u17 17),(R u37 Z1969 37),(R u57 Z2923 57),(R Z957 u17 17)⟩,⟨(R u21 Z1142 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),(R u21 Z1142 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u85 Z1487 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3742⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1763 u97 97),Z2793,Z4055⟩,⟨Z992,Z2009,(R u121 Z2939 121),Z992⟩,⟨Z1193,(R u100 Z2264 100),Z3305,Z1193⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1224,(R Z2353 u14 14),Z3384⟩,⟨(R u26 (R u10 Z462 10) 26),Z1584,Z2589,Z3866⟩,⟨(R u79 Z809 79),(R u100 Z1868 100),Z2838,Z4123⟩,⟨(R u21 Z1050 21),(R u100 Z2056 100),(R u57 Z3117 57),(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u26 (R u10 Z1305 10) 26),Z2394,Z3505⟩,⟨(R Z534 u15 15),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2644,Z3930⟩,⟨Z925,(R u37 Z1912 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4152⟩,⟨(R u85 Z1105 85),Z2164,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1105 85)⟩⟩,⟨⟨(R u100 Z176 100),Z1426,(R u79 Z2426 79),Z3649⟩,⟨Z565,Z1658,Z2765,(R (R Z3960 u14 14) u78 78)⟩,⟨Z968,(R u37 Z1973 37),(R u57 Z2927 57),Z968⟩,⟨(R u85 Z1159 85),Z2219,Z3259,(R u85 Z1159 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u26 Z1501 26),Z2484,Z3752⟩,⟨(R u79 Z755 79),(R (R Z1788 u33 33) u36 36),Z2797,Z4061⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2025,(R u121 Z2943 121),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1199,(R u37 Z2284 37),(R Z3313 u124 124),Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1230,Z2361,Z3445⟩,⟨(R u26 (R u10 Z475 10) 26),Z1588,Z2593,(R (R Z3896 u14 14) u78 78)⟩,⟨(R u79 Z813 79),(R u37 Z1875 37),Z2842,Z4129⟩,⟨(R u85 Z1066 85),(R u57 Z2076 57),(R u121 Z3132 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2411,Z3524⟩,⟨(R u79 Z543 79),Z1634,(R u100 Z2676 100),Z3938⟩,⟨Z936,(R u101 Z1933 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z936⟩,⟨(R u85 Z1109 85),(R Z2168 u74 74),Z3206,(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z1443 u90 90) u124 124),Z2437,Z3665⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1734 u33 33) u36 36),Z2770,Z4024⟩,⟨Z972,(R u101 Z1986 101),(R u121 Z2931 121),Z972⟩,⟨(R u85 Z1171 85),Z2250,Z3263,(R u85 Z1171 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u26 Z1513 26),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3769⟩,⟨(R u79 Z771 79),(R u100 Z1799 100),Z2806,Z4069⟩,⟨Z1018,(R Z2033 u36 36),(R u121 Z2978 121),Z1018⟩,⟨Z1203,(R u101 Z2310 101),Z3318,Z1203⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R u57 (R u26 Z1245 26) 57),Z2372,Z3471⟩,⟨Z515,(R u79 Z1595 79),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3910⟩,⟨(R u26 Z897 26),(R u101 Z1895 101),(R Z2855 u117 117),Z4134⟩,⟨(R u21 Z1078 21),(R u121 Z2100 121),(R u121 Z3144 121),(R u21 Z1078 21)⟩⟩,⟨⟨Z147,Z1381,(R u79 Z2415 79),Z3598⟩,⟨Z547,Z1646,(R u100 Z2683 100),(R (R Z3946 u14 14) u78 78)⟩,⟨Z945,Z1958,Z2908,Z945⟩,⟨Z1129,Z2185,Z3210,Z1129⟩⟩,⟨⟨(R u100 Z186 100),(R u21 Z1456 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3689⟩,⟨(R Z615 u74 74),(R u100 Z1752 100),(R Z2778 u53 53),Z4032⟩,⟨(R Z985 u81 81),(R u101 Z1996 101),(R u121 Z2935 121),(R Z985 u81 81)⟩,⟨Z1188,Z2256,Z3298,Z1188⟩⟩,⟨⟨(R Z377 u136 136),Z1530,Z2551,Z3813⟩,⟨Z794,Z1811,Z2814,Z4075⟩,⟨Z1029,(R u100 Z2044 100),(R u121 Z3038 121),Z1029⟩,⟨Z1215,Z2330,Z3323,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1221,Z2343,Z3351⟩,⟨Z405,Z1580,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3823⟩,⟨(R (R Z799 u14 14) u15 15),(R u100 Z1865 100),(R Z2830 u53 53),Z4117⟩,⟨Z1041,Z2051,(R u57 Z3106 57),Z1041⟩⟩,⟨⟨(R u1 Z102 1),(R u26 Z1293 26),Z2387,Z3495⟩,⟨Z528,Z1606,Z2641,Z3924⟩,⟨(R Z906 u17 17),(R u37 Z1908 37),Z2863,Z4146⟩,⟨(R Z1102 u150 150),(R u10 Z2135 10),Z3178,(R Z1102 u150 150)⟩⟩,⟨⟨(R Z164 u36 36),Z1392,(R u79 Z2421 79),Z3639⟩,⟨(R u79 Z555 79),Z1655,(R Z2695 u124 124),(R (R Z3954 u14 14) u78 78)⟩,⟨(R Z959 u17 17),(R u37 Z1970 37),(R u57 Z2924 57),(R Z959 u17 17)⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u85 Z1488 85),Z2475,Z3746⟩,⟨(R u79 Z660 79),Z1765,Z2794,Z4056⟩,⟨Z995,Z2011,(R u121 Z2940 121),Z995⟩,⟨Z1194,(R u100 Z2267 100),Z3306,Z1194⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z1226,(R Z2354 u14 14),Z3412⟩,⟨(R u10 Z463 10),(R u79 Z1585 79),Z2590,Z3868⟩,⟨(R u79 Z810 79),(R u100 Z1869 100),Z2839,Z4124⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2064,(R u57 Z3118 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2399,Z3517⟩,⟨(R u79 Z539 79),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2645,Z3931⟩,⟨Z928,(R u37 Z1913 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4163⟩,⟨(R u85 Z1106 85),(R Z2165 u74 74),(R (R Z3183 u58 58) u190 190),(R u85 Z1106 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1428,(R u79 Z2427 79),Z3651⟩,⟨(R u10 Z566 10),Z1712,Z2766,Z4018⟩,⟨Z969,(R u37 Z1974 37),(R u57 Z2928 57),Z969⟩,⟨(R u85 Z1166 85),Z2220,Z3260,(R u85 Z1166 85)⟩⟩,⟨⟨Z336,Z1504,Z2486,Z3756⟩,⟨(R u79 Z756 79),(R u100 Z1796 100),(R Z2802 u117 117),Z4063⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2026,(R u121 Z2944 121),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1200,(R u37 Z2290 37),(R Z3315 u124 124),Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1235,Z2366,Z3446⟩,⟨(R u26 (R u10 Z479 10) 26),(R u79 Z1589 79),Z2594,Z3900⟩,⟨Z822,(R u37 Z1879 37),Z2849,Z4131⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2080 57),(R u121 Z3137 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z139,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2412 79),Z3525⟩,⟨(R u79 Z544 79),Z1636,Z2677,Z3939⟩,⟨Z941,(R u101 Z1934 101),Z2900,Z941⟩,⟨(R u85 Z1110 85),(R Z2169 u74 74),Z3207,(R u85 Z1110 85)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z1444 u90 90) u124 124),Z2439,Z3666⟩,⟨(R Z612 u74 74),(R (R Z1735 u33 33) u36 36),Z2771,Z4025⟩,⟨Z980,(R u101 Z1987 101),(R u121 Z2932 121),Z980⟩,⟨Z1180,(R u100 Z2251 100),Z3292,Z1180⟩⟩,⟨⟨Z371,Z1515,(R u121 Z2516 121),Z3773⟩,⟨(R u79 Z775 79),(R u100 Z1800 100),Z2811,Z4070⟩,⟨Z1022,(R Z2034 u36 36),(R u121 Z2980 121),Z1022⟩,⟨Z1206,(R u101 Z2311 101),Z3319,Z1206⟩⟩⟩,⟨⟨⟨Z88,(R u57 Z1248 57),(R Z2379 u78 78),Z3473⟩,⟨Z516,(R u79 Z1596 79),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3916⟩,⟨(R u26 Z898 26),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2856 u117 117),Z4137⟩,⟨(R u21 Z1080 21),(R u121 Z2102 121),Z3158,(R u21 Z1080 21)⟩⟩,⟨⟨Z149,Z1388,Z2416,Z3601⟩,⟨Z548,Z1647,(R u100 Z2685 100),(R (R Z3950 u14 14) u78 78)⟩,⟨Z946,(R u37 Z1959 37),Z2909,Z946⟩,⟨(R u21 Z1130 21),Z2188,Z3211,(R u21 Z1130 21)⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z1470 u31 31) u157 157),(R (R Z2457 u44 44) u176 176),Z3690⟩,⟨Z616,(R u100 Z1753 100),Z2790,Z4033⟩,⟨(R Z988 u81 81),(R u101 Z1997 101),(R u121 Z2936 121),(R Z988 u81 81)⟩,⟨Z1189,(R u100 Z2258 100),Z3299,Z1189⟩⟩,⟨⟨Z401,Z1541,Z2560,Z3816⟩,⟨Z795,(R Z1817 u97 97),Z2815,Z4077⟩,⟨Z1036,Z2045,(R u121 Z3039 121),Z1036⟩,⟨Z1216,Z2332,Z3325,Z1216⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
